module Core
{
  datatype MachineState =
    | Ready
    | WaitingForDrinkSelection
    | WaitingForCup
    | WaitingForPayment
    | PaymentConfirmed
    | Brewing
    | Completed
    | Error
    | ServiceMode

  datatype OperationResult =
    | Success
    | InvalidState
    | DrinkNotFound
    | DrinkNotSelected
    | CupMissing
    | PaymentMissing
    | PaymentDeclined
    | PaymentCancelled
    | InsufficientResources
    | InvalidResources
    | InServiceMode
    | HardwareError

  datatype PaymentResult =
    | Approved
    | Declined
    | Cancelled

  trait IPaymentTerminal
  {
    method Pay(amount: int) returns (result: PaymentResult)
      requires amount > 0
  }

  datatype Recipe = Recipe(
    id: int,
    name: string,
    price: int,
    requiredWater: int,
    requiredBeans: int,
    requiredMilk: int
  )

  datatype Resources = Resources(
    water: int,
    beans: int,
    milk: int
  )

  predicate ValidRecipe(recipe: Recipe)
  {
    recipe.id >= 0 &&
    |recipe.name| > 0 &&
    recipe.price > 0 &&
    recipe.requiredWater >= 0 &&
    recipe.requiredBeans >= 0 &&
    recipe.requiredMilk >= 0 &&
    (recipe.requiredWater > 0 ||
     recipe.requiredBeans > 0 ||
     recipe.requiredMilk > 0)
  }

  predicate UniqueDrinkIds(menu: seq<Recipe>)
  {
    forall i: int, j: int ::
      0 <= i < j < |menu| ==> menu[i].id != menu[j].id
  }

  predicate ValidMenu(menu: seq<Recipe>)
  {
    |menu| > 0 &&
    (forall i: int :: 0 <= i < |menu| ==> ValidRecipe(menu[i])) &&
    UniqueDrinkIds(menu)
  }

  predicate NonNegativeResources(resources: Resources)
  {
    resources.water >= 0 &&
    resources.beans >= 0 &&
    resources.milk >= 0
  }

  predicate HasEnoughResources(resources: Resources, recipe: Recipe)
  {
    resources.water >= recipe.requiredWater &&
    resources.beans >= recipe.requiredBeans &&
    resources.milk >= recipe.requiredMilk
  }

  function ConsumeResources(resources: Resources, recipe: Recipe): Resources
  {
    Resources(
      resources.water - recipe.requiredWater,
      resources.beans - recipe.requiredBeans,
      resources.milk - recipe.requiredMilk
    )
  }

  class CoffeeMachine
  {
    var menu: seq<Recipe>
    var resources: Resources
    var state: MachineState
    var selectedIndex: int
    var hasCup: bool
    var paymentAccepted: bool
    var paymentTerminal: IPaymentTerminal

    predicate HasSelectedDrink()
      reads this
    {
      0 <= selectedIndex < |menu|
    }

    predicate SelectedDrinkHasEnoughResources()
      reads this
    {
      HasSelectedDrink() && HasEnoughResources(resources, menu[selectedIndex])
    }

    predicate Valid()
      reads this
    {
      ValidMenu(menu) &&
      NonNegativeResources(resources) &&
      -1 <= selectedIndex < |menu| &&
      (selectedIndex == -1 ==> !paymentAccepted) &&

      (state == Ready ==>
        selectedIndex == -1 && !hasCup && !paymentAccepted) &&

      (state == WaitingForDrinkSelection ==>
        selectedIndex == -1 && !hasCup && !paymentAccepted) &&

      (state == WaitingForCup ==>
        HasSelectedDrink() && !hasCup && !paymentAccepted) &&

      (state == WaitingForPayment ==>
        HasSelectedDrink() && hasCup && !paymentAccepted) &&

      (state == PaymentConfirmed ==>
        HasSelectedDrink() && hasCup && paymentAccepted &&
        SelectedDrinkHasEnoughResources()) &&

      (state == Brewing ==>
        HasSelectedDrink() && hasCup && paymentAccepted &&
        SelectedDrinkHasEnoughResources()) &&

      (state == Completed ==>
        HasSelectedDrink() && hasCup && paymentAccepted) &&

      ((state == Error || state == ServiceMode) ==>
        selectedIndex == -1 && !hasCup && !paymentAccepted)
    }

    constructor(menu': seq<Recipe>, resources': Resources, paymentTerminal': IPaymentTerminal)
      requires ValidMenu(menu')
      requires NonNegativeResources(resources')
      ensures menu == menu'
      ensures resources == resources'
      ensures paymentTerminal == paymentTerminal'
      ensures state == Ready
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
      ensures Valid()
    {
      menu := menu';
      resources := resources';
      paymentTerminal := paymentTerminal';
      state := Ready;
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
    }

    method FindDrinkIndex(drinkId: int) returns (index: int)
      requires Valid()
      ensures index == -1 || 0 <= index < |menu|
      ensures index >= 0 ==> menu[index].id == drinkId
      ensures index == -1 ==> forall i: int :: 0 <= i < |menu| ==> menu[i].id != drinkId
    {
      index := -1;
      var i := 0;
      while i < |menu|
        invariant 0 <= i <= |menu|
        invariant index == -1 || 0 <= index < i
        invariant index >= 0 ==> menu[index].id == drinkId
        invariant index == -1 ==> forall j: int :: 0 <= j < i ==> menu[j].id != drinkId
        decreases |menu| - i
      {
        if menu[i].id == drinkId {
          index := i;
          return;
        }
        i := i + 1;
      }
    }

    method BeginOrder()
      requires Valid()
      requires state == Ready
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == WaitingForDrinkSelection
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      state := WaitingForDrinkSelection;
    }

    method SelectDrinkByIndex(index: int)
      requires Valid()
      requires state == WaitingForDrinkSelection
      requires 0 <= index < |menu|
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == WaitingForCup
      ensures selectedIndex == index
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := index;
      state := WaitingForCup;
    }

    method InsertCup()
      requires Valid()
      requires state == WaitingForCup
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == WaitingForPayment
      ensures hasCup
      ensures selectedIndex == old(selectedIndex)
      ensures !paymentAccepted
    {
      hasCup := true;
      state := WaitingForPayment;
    }

    method ConfirmApprovedPayment()
      requires Valid()
      requires state == WaitingForPayment
      requires HasSelectedDrink()
      requires hasCup
      requires HasEnoughResources(resources, menu[selectedIndex])
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == PaymentConfirmed
      ensures selectedIndex == old(selectedIndex)
      ensures hasCup
      ensures paymentAccepted
    {
      paymentAccepted := true;
      state := PaymentConfirmed;
    }

    method StartBrewing()
      requires Valid()
      requires state == PaymentConfirmed
      requires HasSelectedDrink()
      requires hasCup
      requires paymentAccepted
      requires HasEnoughResources(resources, menu[selectedIndex])
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == Brewing
      ensures selectedIndex == old(selectedIndex)
      ensures hasCup
      ensures paymentAccepted
    {
      state := Brewing;
    }

    method FinishBrewing()
      requires Valid()
      requires state == Brewing
      requires HasSelectedDrink()
      requires hasCup
      requires paymentAccepted
      requires HasEnoughResources(resources, menu[selectedIndex])
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures state == Completed
      ensures selectedIndex == old(selectedIndex)
      ensures hasCup
      ensures paymentAccepted
      ensures resources == ConsumeResources(old(resources), old(menu)[old(selectedIndex)])
      ensures NonNegativeResources(resources)
    {
      var recipe := menu[selectedIndex];
      assert HasEnoughResources(resources, recipe);
      resources := ConsumeResources(resources, recipe);
      assert NonNegativeResources(resources);
      state := Completed;
    }

    method ResetAfterCompleted()
      requires Valid()
      requires state == Completed
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures state == Ready
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
      state := Ready;
    }

    method CancelOrder()
      requires Valid()
      requires state == WaitingForDrinkSelection ||
               state == WaitingForCup ||
               state == WaitingForPayment
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == Ready
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
      state := Ready;
    }

    method EnterServiceMode()
      requires Valid()
      requires state == Ready || state == Error
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == ServiceMode
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
      state := ServiceMode;
    }

    method RefillResources(newResources: Resources)
      requires Valid()
      requires state == ServiceMode
      requires NonNegativeResources(newResources)
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures state == ServiceMode
      ensures resources == newResources
    {
      resources := newResources;
    }

    method ExitServiceMode()
      requires Valid()
      requires state == ServiceMode
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == Ready
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
      state := Ready;
    }

    method TriggerHardwareError()
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == Error
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
      state := Error;
    }

    method RecoverFromError()
      requires Valid()
      requires state == Error
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures state == Ready
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
    {
      selectedIndex := -1;
      hasCup := false;
      paymentAccepted := false;
      state := Ready;
    }

    method TryBeginOrder() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == WaitingForDrinkSelection
      ensures old(state) == Ready ==> result == Success
      ensures result == InServiceMode ==> state == old(state)
      ensures result == HardwareError ==> state == old(state)
      ensures result == InvalidState ==> state == old(state)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != Ready {
        result := InvalidState;
      } else {
        BeginOrder();
        result := Success;
      }
    }

    method TrySelectDrink(drinkId: int) returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == WaitingForCup && HasSelectedDrink() && menu[selectedIndex].id == drinkId
      ensures old(state) == WaitingForDrinkSelection &&
              (exists i: int :: 0 <= i < |old(menu)| && old(menu)[i].id == drinkId)
              ==> result == Success
      ensures result != Success ==> state == old(state) && selectedIndex == old(selectedIndex)
      ensures result != Success ==> resources == old(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != WaitingForDrinkSelection {
        result := InvalidState;
      } else {
        var index := FindDrinkIndex(drinkId);
        if index == -1 {
          result := DrinkNotFound;
        } else {
          assert 0 <= index < |menu|;
          assert menu[index].id == drinkId;
          SelectDrinkByIndex(index);
          assert selectedIndex == index;
          assert menu[selectedIndex].id == drinkId;
          result := Success;
        }
      }
    }

    method TryInsertCup() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == WaitingForPayment && hasCup
      ensures result == Success ==> selectedIndex == old(selectedIndex)
      ensures old(state) == WaitingForCup ==> result == Success
      ensures result != Success ==> state == old(state) && hasCup == old(hasCup)
      ensures result != Success ==> resources == old(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != WaitingForCup {
        result := InvalidState;
      } else {
        InsertCup();
        result := Success;
      }
    }

    method TryConfirmPayment() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == PaymentConfirmed && paymentAccepted
      ensures result == Success ==> selectedIndex == old(selectedIndex)
      ensures old(state) == WaitingForPayment &&
              old(HasSelectedDrink()) &&
              old(hasCup) &&
              HasEnoughResources(old(resources), old(menu)[old(selectedIndex)])
              ==> result == Success || result == PaymentDeclined || result == PaymentCancelled
      ensures result == PaymentDeclined ==> state == old(state) && selectedIndex == old(selectedIndex) && hasCup == old(hasCup) && paymentAccepted == old(paymentAccepted)
      ensures result == PaymentCancelled ==> state == old(state) && selectedIndex == old(selectedIndex) && hasCup == old(hasCup) && paymentAccepted == old(paymentAccepted)
      ensures result == PaymentDeclined ==> state != PaymentConfirmed
      ensures result == PaymentCancelled ==> state != PaymentConfirmed
      ensures result != Success ==> state == old(state) && paymentAccepted == old(paymentAccepted)
      ensures result != Success ==> resources == old(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != WaitingForPayment {
        result := InvalidState;
      } else if !HasSelectedDrink() {
        result := DrinkNotSelected;
      } else if !hasCup {
        result := CupMissing;
      } else if !HasEnoughResources(resources, menu[selectedIndex]) {
        result := InsufficientResources;
      } else {
        assert menu[selectedIndex].price > 0;
        var paymentResult := paymentTerminal.Pay(menu[selectedIndex].price);
        if paymentResult == Approved {
          ConfirmApprovedPayment();
          result := Success;
        } else if paymentResult == Declined {
          result := PaymentDeclined;
        } else {
          result := PaymentCancelled;
        }
      }
    }

    method TryStartBrewing() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == Brewing
      ensures result == Success ==> selectedIndex == old(selectedIndex)
      ensures old(state) == PaymentConfirmed &&
              old(HasSelectedDrink()) &&
              old(hasCup) &&
              old(paymentAccepted) &&
              HasEnoughResources(old(resources), old(menu)[old(selectedIndex)])
              ==> result == Success
      ensures result != Success ==> state == old(state)
      ensures result != Success ==> resources == old(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != PaymentConfirmed {
        result := InvalidState;
      } else if !HasSelectedDrink() {
        result := DrinkNotSelected;
      } else if !hasCup {
        result := CupMissing;
      } else if !paymentAccepted {
        result := PaymentMissing;
      } else if !HasEnoughResources(resources, menu[selectedIndex]) {
        result := InsufficientResources;
      } else {
        StartBrewing();
        result := Success;
      }
    }

    method TryFinishBrewing() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures result == Success ==> state == Completed
      ensures result == Success ==> selectedIndex == old(selectedIndex)
      ensures old(state) == Brewing &&
              old(HasSelectedDrink()) &&
              old(hasCup) &&
              old(paymentAccepted) &&
              HasEnoughResources(old(resources), old(menu)[old(selectedIndex)])
              ==> result == Success
      ensures result != Success ==> state == old(state) && resources == old(resources)
      ensures result == Success ==> old(0 <= selectedIndex < |menu|) && resources == ConsumeResources(old(resources), old(menu)[old(selectedIndex)])
      ensures result == Success ==> old(0 <= selectedIndex < |menu|) && resources.water == old(resources).water - old(menu)[old(selectedIndex)].requiredWater
      ensures result == Success ==> old(0 <= selectedIndex < |menu|) && resources.beans == old(resources).beans - old(menu)[old(selectedIndex)].requiredBeans
      ensures result == Success ==> old(0 <= selectedIndex < |menu|) && resources.milk == old(resources).milk - old(menu)[old(selectedIndex)].requiredMilk
      ensures NonNegativeResources(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != Brewing {
        result := InvalidState;
      } else if !HasSelectedDrink() {
        result := DrinkNotSelected;
      } else if !hasCup {
        result := CupMissing;
      } else if !paymentAccepted {
        result := PaymentMissing;
      } else if !HasEnoughResources(resources, menu[selectedIndex]) {
        result := InsufficientResources;
      } else {
        FinishBrewing();
        result := Success;
      }
    }

    method TryCancelOrder() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == Ready
      ensures old(state) == WaitingForDrinkSelection ||
              old(state) == WaitingForCup ||
              old(state) == WaitingForPayment
              ==> result == Success
      ensures old(state) == PaymentConfirmed ==> result == InvalidState
      ensures result != Success ==> state == old(state)
      ensures result != Success ==> resources == old(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state == WaitingForDrinkSelection ||
                state == WaitingForCup ||
                state == WaitingForPayment {
        CancelOrder();
        result := Success;
      } else {
        result := InvalidState;
      }
    }

    method TryEnterServiceMode() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == ServiceMode
      ensures old(state) == Ready || old(state) == Error ==> result == Success
      ensures result != Success ==> state == old(state)
      ensures result != Success ==> selectedIndex == old(selectedIndex)
      ensures result != Success ==> hasCup == old(hasCup)
      ensures result != Success ==> paymentAccepted == old(paymentAccepted)
      ensures result != Success ==> resources == old(resources)
    {
      if state == Ready || state == Error {
        EnterServiceMode();
        result := Success;
      } else {
        result := InvalidState;
      }
    }

    method TryRefillResources(newResources: Resources) returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures result == Success ==> state == ServiceMode && resources == newResources
      ensures old(state) == ServiceMode && NonNegativeResources(newResources) ==> result == Success
      ensures result != Success ==> state == old(state) && resources == old(resources)
    {
      if state != ServiceMode {
        result := InvalidState;
      } else if !NonNegativeResources(newResources) {
        result := InvalidResources;
      } else {
        RefillResources(newResources);
        result := Success;
      }
    }

    method TryExitServiceMode() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == Ready
      ensures old(state) == ServiceMode ==> result == Success
      ensures result != Success ==> state == old(state)
      ensures result != Success ==> resources == old(resources)
    {
      if state != ServiceMode {
        result := InvalidState;
      } else {
        ExitServiceMode();
        result := Success;
      }
    }

    method TryRecoverFromError() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures resources == old(resources)
      ensures result == Success ==> state == Ready
      ensures old(state) == Error ==> result == Success
      ensures result != Success ==> state == old(state)
      ensures result != Success ==> resources == old(resources)
    {
      if state != Error {
        result := InvalidState;
      } else {
        RecoverFromError();
        result := Success;
      }
    }

    method TryTriggerHardwareError() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures result == Success
      ensures state == Error
      ensures selectedIndex == -1
      ensures !hasCup
      ensures !paymentAccepted
      ensures resources == old(resources)
    {
      TriggerHardwareError();
      result := Success;
    }

    method TryResetAfterCompleted() returns (result: OperationResult)
      requires Valid()
      modifies this
      ensures Valid()
      ensures menu == old(menu)
      ensures result == Success ==> state == Ready
      ensures old(state) == Completed ==> result == Success
      ensures result != Success ==> state == old(state)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state != Completed {
        result := InvalidState;
      } else {
        ResetAfterCompleted();
        result := Success;
      }
    }
  }

  lemma BrewingRequiresSelectedDrink(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.HasSelectedDrink()
  {
  }

  lemma BrewingRequiresCup(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.hasCup
  {
  }

  lemma BrewingRequiresPayment(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.paymentAccepted
  {
  }

  lemma BrewingRequiresSufficientResources(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.SelectedDrinkHasEnoughResources()
  {
  }

  lemma ServiceModeCannotBeginOrder(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == ServiceMode
    ensures machine.state != Ready
  {
  }

  lemma ErrorIsNotBrewing(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Error
    ensures machine.state != Brewing
  {
  }

  class AlwaysApproveTerminal extends IPaymentTerminal
  {
    constructor()
    {
    }

    method Pay(amount: int) returns (result: PaymentResult)
      requires amount > 0
      ensures result == Approved
    {
      result := Approved;
    }
  }

  method DemonstrationScenario()
  {
    var espresso := Recipe(1, "Espresso", 40, 50, 18, 0);
    var latte := Recipe(2, "Latte", 65, 40, 18, 120);
    var initialResources := Resources(500, 200, 500);
    var demoMenu := [espresso, latte];
    assert |demoMenu| == 2;
    assert demoMenu[1] == latte;
    var terminal := new AlwaysApproveTerminal();
    var machine := new CoffeeMachine(demoMenu, initialResources, terminal);

    var r0 := machine.TryBeginOrder();
    assert r0 == Success;
    assert machine.menu == demoMenu;
    assert exists i: int :: 0 <= i < |machine.menu| && machine.menu[i].id == 2;

    var r1 := machine.TrySelectDrink(2);
    assert r1 == Success;
    assert machine.menu == demoMenu;
    assert machine.HasSelectedDrink();
    assert machine.menu[machine.selectedIndex].id == 2;
    assert 0 <= machine.selectedIndex < 2;
    assert machine.selectedIndex != 0;
    assert machine.selectedIndex == 1;

    var r2 := machine.TryInsertCup();
    assert r2 == Success;

    assert machine.menu[machine.selectedIndex] == latte;
    assert 65 >= machine.menu[machine.selectedIndex].price;
    assert HasEnoughResources(machine.resources, machine.menu[machine.selectedIndex]);

    var r3 := machine.TryConfirmPayment();
    if r3 != Success {
      assert r3 == PaymentDeclined || r3 == PaymentCancelled;
      assert machine.state == WaitingForPayment;
      assert !machine.paymentAccepted;
      assert machine.resources == initialResources;
      var cancel := machine.TryCancelOrder();
      assert cancel == Success;
      assert machine.state == Ready;
      return;
    }
    assert machine.state == PaymentConfirmed;
    assert machine.paymentAccepted;

    var r4 := machine.TryStartBrewing();
    assert r4 == Success;

    var before := machine.resources;
    assert machine.menu[machine.selectedIndex] == latte;

    var r5 := machine.TryFinishBrewing();
    assert r5 == Success;
    assert machine.resources == Resources(
      before.water - latte.requiredWater,
      before.beans - latte.requiredBeans,
      before.milk - latte.requiredMilk
    );
    assert machine.state == Completed;

    var r6 := machine.TryResetAfterCompleted();
    assert r6 == Success;
    assert machine.state == Ready;

    var r7 := machine.TryEnterServiceMode();
    assert r7 == Success;
    var r8 := machine.TryRefillResources(Resources(1000, 300, 800));
    assert r8 == Success;
    var r9 := machine.TryExitServiceMode();
    assert r9 == Success;

    var r10 := machine.TryTriggerHardwareError();
    assert r10 == Success;
    assert machine.state == Error;
    var r11 := machine.TryRecoverFromError();
    assert r11 == Success;
    assert machine.state == Ready;
  }
}
