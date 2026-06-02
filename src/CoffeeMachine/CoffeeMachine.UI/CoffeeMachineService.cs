using System.Numerics;
using Core;
using Machine = Core.CoffeeMachine;

namespace CoffeeMachine.UI;

internal enum OperationResultDto
{
    Success,
    InvalidState,
    DrinkNotFound,
    DrinkNotSelected,
    CupMissing,
    PaymentMissing,
    PaymentDeclined,
    PaymentCancelled,
    InsufficientResources,
    InvalidResources,
    InServiceMode,
    HardwareError
}

internal sealed record DrinkDto(
    int Id,
    string Name,
    int Price,
    int RequiredWater,
    int RequiredBeans,
    int RequiredMilk);

internal sealed record DrinkStatusDto(
    DrinkDto Drink,
    bool IsAvailable);

internal sealed record ResourcesDto(
    int Water,
    int Beans,
    int Milk);

internal sealed record MachineSnapshot(
    string State,
    bool HasCup,
    bool PaymentAccepted,
    DrinkDto? SelectedDrink,
    ResourcesDto Resources);

internal sealed class CoffeeMachineService
{
    private readonly Machine machine;
    private readonly IReadOnlyList<DrinkDto> menu;

    public CoffeeMachineService(
        IEnumerable<DrinkDto> drinks,
        ResourcesDto initialResources,
        Core.IPaymentTerminal paymentTerminal)
    {
        ArgumentNullException.ThrowIfNull(paymentTerminal);

        menu = drinks.ToArray();
        ValidateMenu(menu);
        ValidateResources(initialResources);

        machine = new Machine();
        machine.__ctor(
            Dafny.Sequence<Core._IRecipe>.FromArray(menu.Select(ToDafnyRecipe).ToArray()),
            ToDafnyResources(initialResources),
            paymentTerminal);
    }

    public IReadOnlyList<DrinkStatusDto> GetMenu()
    {
        return menu.Select(drink => new DrinkStatusDto(drink, HasEnoughResources(drink))).ToArray();
    }

    public MachineSnapshot GetSnapshot()
    {
        return new MachineSnapshot(
            ShortName(machine.state),
            machine.hasCup,
            machine.paymentAccepted,
            GetSelectedDrink(),
            FromDafnyResources(machine.resources));
    }

    public OperationResultDto StartOrder()
    {
        return Map(machine.TryBeginOrder());
    }

    public OperationResultDto SelectDrink(int drinkId)
    {
        var drink = menu.FirstOrDefault(item => item.Id == drinkId);
        if (drink is null)
        {
            return OperationResultDto.DrinkNotFound;
        }

        if (!HasEnoughResources(drink))
        {
            return OperationResultDto.InsufficientResources;
        }

        return Map(machine.TrySelectDrink(BI(drinkId)));
    }

    public OperationResultDto InsertCup()
    {
        return Map(machine.TryInsertCup());
    }

    public OperationResultDto ConfirmPayment()
    {
        return Map(machine.TryConfirmPayment());
    }

    public OperationResultDto StartBrewing()
    {
        return Map(machine.TryStartBrewing());
    }

    public OperationResultDto FinishBrewing()
    {
        return Map(machine.TryFinishBrewing());
    }

    public OperationResultDto ResetAfterCompleted()
    {
        return Map(machine.TryResetAfterCompleted());
    }

    public OperationResultDto CancelOrder()
    {
        return Map(machine.TryCancelOrder());
    }

    public OperationResultDto EnterServiceMode()
    {
        return Map(machine.TryEnterServiceMode());
    }

    public OperationResultDto RefillResources(ResourcesDto resources)
    {
        return Map(machine.TryRefillResources(ToDafnyResources(resources)));
    }

    public OperationResultDto ExitServiceMode()
    {
        return Map(machine.TryExitServiceMode());
    }

    public OperationResultDto TriggerHardwareError()
    {
        return Map(machine.TryTriggerHardwareError());
    }

    public OperationResultDto RecoverFromError()
    {
        return Map(machine.TryRecoverFromError());
    }

    private DrinkDto? GetSelectedDrink()
    {
        if (!machine.HasSelectedDrink())
        {
            return null;
        }

        var id = ToInt(machine.menu.Select(machine.selectedIndex).dtor_id);
        return menu.FirstOrDefault(drink => drink.Id == id);
    }

    private bool HasEnoughResources(DrinkDto drink)
    {
        var resources = FromDafnyResources(machine.resources);
        return resources.Water >= drink.RequiredWater &&
               resources.Beans >= drink.RequiredBeans &&
               resources.Milk >= drink.RequiredMilk;
    }

    private static Core._IRecipe ToDafnyRecipe(DrinkDto drink)
    {
        return Recipe.create(
            BI(drink.Id),
            Dafny.Sequence<Dafny.Rune>.UnicodeFromString(drink.Name),
            BI(drink.Price),
            BI(drink.RequiredWater),
            BI(drink.RequiredBeans),
            BI(drink.RequiredMilk));
    }

    private static Core._IResources ToDafnyResources(ResourcesDto resources)
    {
        return Resources.create(BI(resources.Water), BI(resources.Beans), BI(resources.Milk));
    }

    private static ResourcesDto FromDafnyResources(Core._IResources resources)
    {
        return new ResourcesDto(
            ToInt(resources.dtor_water),
            ToInt(resources.dtor_beans),
            ToInt(resources.dtor_milk));
    }

    private static OperationResultDto Map(Core._IOperationResult result)
    {
        if (result.is_Success) return OperationResultDto.Success;
        if (result.is_InvalidState) return OperationResultDto.InvalidState;
        if (result.is_DrinkNotFound) return OperationResultDto.DrinkNotFound;
        if (result.is_DrinkNotSelected) return OperationResultDto.DrinkNotSelected;
        if (result.is_CupMissing) return OperationResultDto.CupMissing;
        if (result.is_PaymentMissing) return OperationResultDto.PaymentMissing;
        if (result.is_PaymentDeclined) return OperationResultDto.PaymentDeclined;
        if (result.is_PaymentCancelled) return OperationResultDto.PaymentCancelled;
        if (result.is_InsufficientResources) return OperationResultDto.InsufficientResources;
        if (result.is_InvalidResources) return OperationResultDto.InvalidResources;
        if (result.is_InServiceMode) return OperationResultDto.InServiceMode;
        if (result.is_HardwareError) return OperationResultDto.HardwareError;

        return OperationResultDto.InvalidState;
    }

    private static void ValidateMenu(IReadOnlyList<DrinkDto> drinks)
    {
        if (drinks.Count == 0)
        {
            throw new ArgumentException("Menu must not be empty.", nameof(drinks));
        }

        if (drinks.Select(drink => drink.Id).Distinct().Count() != drinks.Count)
        {
            throw new ArgumentException("Drink ids must be unique.", nameof(drinks));
        }

        foreach (var drink in drinks)
        {
            if (drink.Id < 0 ||
                string.IsNullOrWhiteSpace(drink.Name) ||
                drink.Price <= 0 ||
                drink.RequiredWater < 0 ||
                drink.RequiredBeans < 0 ||
                drink.RequiredMilk < 0 ||
                drink.RequiredWater == 0 && drink.RequiredBeans == 0 && drink.RequiredMilk == 0)
            {
                throw new ArgumentException($"Invalid drink recipe: {drink.Name}.", nameof(drinks));
            }
        }
    }

    private static void ValidateResources(ResourcesDto resources)
    {
        if (resources.Water < 0 || resources.Beans < 0 || resources.Milk < 0)
        {
            throw new ArgumentException("Resources cannot be negative.", nameof(resources));
        }
    }

    private static string ShortName(object value)
    {
        var text = value.ToString() ?? string.Empty;
        var lastDot = text.LastIndexOf('.');
        return lastDot >= 0 ? text[(lastDot + 1)..] : text;
    }

    private static BigInteger BI(int value)
    {
        return new BigInteger(value);
    }

    private static int ToInt(BigInteger value)
    {
        return (int)value;
    }
}
