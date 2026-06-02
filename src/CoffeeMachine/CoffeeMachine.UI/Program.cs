namespace CoffeeMachine.UI;

internal static class Program
{
    private static readonly DrinkDto[] Drinks =
    [
        new(1, "Espresso", 40, 50, 18, 0),
        new(2, "Latte", 65, 40, 18, 100),
        new(3, "Cappuccino", 70, 45, 20, 100)
    ];

    private static void Main()
    {
        var machine = new CoffeeMachineService(
            Drinks,
            new ResourcesDto(500, 200, 100),
            new ConsoleBankTerminal());

        while (true)
        {
            ClearScreen();
            PrintMachineStatus(machine);

            Console.WriteLine("1. Start order");
            Console.WriteLine("2. Service mode");
            Console.WriteLine("0. Exit");
            Console.WriteLine();

            Console.Write("Choose an option: ");
            var command = Console.ReadLine()?.Trim();

            switch (command)
            {
                case "1":
                    RunOrderWorkflow(machine);
                    break;
                case "2":
                    RunServiceWorkflow(machine);
                    break;
                case "0":
                    return;
                default:
                    Console.WriteLine("Unknown command.");
                    Pause();
                    break;
            }
        }
    }

    private static void RunOrderWorkflow(CoffeeMachineService machine)
    {
        ClearScreen();
        PrintMachineStatus(machine);

        var startResult = machine.StartOrder();
        if (!IsSuccess(startResult))
        {
            PrintResult("Start order", startResult);
            Pause();
            return;
        }

        Console.WriteLine("Order started.");
        Console.WriteLine();

        var selectedDrink = PromptDrink(machine);
        if (selectedDrink is null)
        {
            machine.CancelOrder();
            Pause();
            return;
        }

        Console.WriteLine();
        Console.WriteLine("Insert a cup into the coffee machine.");
        WaitForEnter("Press Enter after inserting the cup...");

        var cupResult = machine.InsertCup();
        if (!IsSuccess(cupResult))
        {
            PrintResult("Insert cup", cupResult);
            Pause();
            return;
        }

        if (!RunPaymentWorkflow(machine))
        {
            Pause();
            return;
        }

        Console.WriteLine();
        Console.WriteLine("Payment accepted. Starting brewing.");

        var brewResult = machine.StartBrewing();
        if (!IsSuccess(brewResult))
        {
            PrintResult("Start brewing", brewResult);
            Pause();
            return;
        }

        PrintBrewingAnimation();

        var finishResult = machine.FinishBrewing();
        if (!IsSuccess(finishResult))
        {
            PrintResult("Finish brewing", finishResult);
            Pause();
            return;
        }

        Console.WriteLine();
        Console.WriteLine($"{selectedDrink.Name} is ready. Enjoy.");
        PrintResources(machine.GetSnapshot().Resources);

        WaitForEnter("Press Enter to take the drink and reset the machine...");
        PrintResult("Machine reset", machine.ResetAfterCompleted());
        Pause();
    }

    private static DrinkDto? PromptDrink(CoffeeMachineService machine)
    {
        while (true)
        {
            Console.WriteLine("Choose a drink:");
            PrintDrinkMenu(machine);
            Console.WriteLine("0. Cancel");
            Console.WriteLine();

            var drinkId = ReadInt("Drink number: ");
            if (drinkId == 0)
            {
                Console.WriteLine("Order cancelled.");
                return null;
            }

            var drinkStatus = machine.GetMenu().FirstOrDefault(item => item.Drink.Id == drinkId);
            if (drinkStatus is null)
            {
                Console.WriteLine("Drink not found.");
                Console.WriteLine();
                continue;
            }

            var result = machine.SelectDrink(drinkId);
            if (IsSuccess(result))
            {
                Console.WriteLine($"Selected drink: {drinkStatus.Drink.Name}.");
                return drinkStatus.Drink;
            }

            PrintResult("Select drink", result);
            Console.WriteLine();
        }
    }

    private static bool RunPaymentWorkflow(CoffeeMachineService machine)
    {
        var paymentResult = machine.ConfirmPayment();
        if (IsSuccess(paymentResult))
        {
            return true;
        }

        PrintResult("Payment", paymentResult);

        if (paymentResult == OperationResultDto.PaymentDeclined ||
            paymentResult == OperationResultDto.PaymentCancelled)
        {
            Console.WriteLine("Payment was not completed. The order will be cancelled.");
            PrintResult("Cancel order", machine.CancelOrder());
        }

        return false;
    }

    private static void RunServiceWorkflow(CoffeeMachineService machine)
    {
        ClearScreen();
        PrintMachineStatus(machine);
        Console.WriteLine("Service mode");
        Console.WriteLine("1. Enter service mode");
        Console.WriteLine("2. Refill resources");
        Console.WriteLine("3. Exit service mode");
        Console.WriteLine("4. Trigger hardware error");
        Console.WriteLine("5. Recover from error");
        Console.WriteLine("0. Back");
        Console.WriteLine();

        Console.Write("Choose an option: ");
        var command = Console.ReadLine()?.Trim();

        switch (command)
        {
            case "1":
                PrintResult("Enter service mode", machine.EnterServiceMode());
                break;
            case "2":
                Refill(machine);
                break;
            case "3":
                PrintResult("Exit service mode", machine.ExitServiceMode());
                break;
            case "4":
                PrintResult("Trigger hardware error", machine.TriggerHardwareError());
                break;
            case "5":
                PrintResult("Recover from error", machine.RecoverFromError());
                break;
            case "0":
                return;
            default:
                Console.WriteLine("Unknown command.");
                break;
        }

        Pause();
    }

    private static void Refill(CoffeeMachineService machine)
    {
        var water = ReadInt("Water: ");
        var beans = ReadInt("Beans: ");
        var milk = ReadInt("Milk: ");
        PrintResult("Refill resources", machine.RefillResources(new ResourcesDto(water, beans, milk)));
    }

    private static void PrintMachineStatus(CoffeeMachineService machine)
    {
        var snapshot = machine.GetSnapshot();
        Console.WriteLine("Coffee Machine");
        Console.WriteLine("==============");
        Console.WriteLine($"State: {snapshot.State}");
        Console.WriteLine($"Cup: {(snapshot.HasCup ? "inserted" : "missing")}");
        Console.WriteLine($"Payment: {(snapshot.PaymentAccepted ? "accepted" : "not accepted")}");
        Console.WriteLine($"Drink: {snapshot.SelectedDrink?.Name ?? "not selected"}");
        PrintResources(snapshot.Resources);
        Console.WriteLine();
    }

    private static void PrintResources(ResourcesDto resources)
    {
        Console.WriteLine($"Resources: water={resources.Water}, beans={resources.Beans}, milk={resources.Milk}");
    }

    private static void PrintDrinkMenu(CoffeeMachineService machine)
    {
        foreach (var item in machine.GetMenu())
        {
            var drink = item.Drink;
            var availability = item.IsAvailable ? "available" : "unavailable";
            Console.WriteLine(
                $"{drink.Id}. {drink.Name} - {drink.Price} credits ({availability}, water {drink.RequiredWater}, beans {drink.RequiredBeans}, milk {drink.RequiredMilk})");
        }
    }

    private static void PrintResult(string action, OperationResultDto result)
    {
        Console.WriteLine($"{action}: {result}");
    }

    private static bool IsSuccess(OperationResultDto result)
    {
        return result == OperationResultDto.Success;
    }

    private static int ReadInt(string prompt)
    {
        while (true)
        {
            Console.Write(prompt);
            if (int.TryParse(Console.ReadLine(), out var value))
            {
                return value;
            }

            Console.WriteLine("Enter a number.");
        }
    }

    private static void PrintBrewingAnimation()
    {
        Console.Write("Brewing");
        for (var i = 0; i < 3; i++)
        {
            Console.Write(".");
            Thread.Sleep(300);
        }

        Console.WriteLine();
    }

    private static void WaitForEnter(string message)
    {
        Console.Write(message);
        Console.ReadLine();
    }

    private static void Pause()
    {
        if (Console.IsInputRedirected)
        {
            return;
        }

        Console.WriteLine();
        Console.Write("Press Enter to continue...");
        Console.ReadLine();
    }

    private static void ClearScreen()
    {
        if (Console.IsOutputRedirected)
        {
            return;
        }

        Console.Clear();
    }
}
