// Dafny program CoffeeMachine.Core.dfy compiled into C#
// To recompile, you will need the libraries
//     System.Runtime.Numerics.dll System.Collections.Immutable.dll
// but the 'dotnet' tool in .NET should pick those up automatically.
// Optionally, you may want to include compiler switches like
//     /debug /nowarn:162,164,168,183,219,436,1717,1718

using System;
using System.Numerics;
using System.Collections;
[assembly: DafnyAssembly.DafnySourceAttribute(@"// dafny 4.11.0.0
// Command-line arguments: translate cs CoffeeMachine.Core\CoffeeMachine.Core.dfy --output CoffeeMachine.Core\CoffeeMachine.Core.cs --solver-path C:\Users\32200\.vscode\extensions\dafny-lang.ide-vscode-3.5.4\out\resources\4.11.0\github\dafny\z3\bin\z3-4.12.1.exe
// CoffeeMachine.Core.dfy


module Core {
  predicate ValidRecipe(recipe: Recipe)
    decreases recipe
  {
    recipe.id >= 0 &&
    |recipe.name| > 0 &&
    recipe.price > 0 &&
    recipe.requiredWater >= 0 &&
    recipe.requiredBeans >= 0 &&
    recipe.requiredMilk >= 0 &&
    (recipe.requiredWater > 0 || recipe.requiredBeans > 0 || recipe.requiredMilk > 0)
  }

  predicate UniqueDrinkIds(menu: seq<Recipe>)
    decreases menu
  {
    forall i: int, j: int {:trigger menu[j], menu[i]} :: 
      0 <= i < j < |menu| ==>
        menu[i].id != menu[j].id
  }

  predicate ValidMenu(menu: seq<Recipe>)
    decreases menu
  {
    |menu| > 0 &&
    (forall i: int {:trigger menu[i]} :: 
      0 <= i < |menu| ==>
        ValidRecipe(menu[i])) &&
    UniqueDrinkIds(menu)
  }

  predicate NonNegativeResources(resources: Resources)
    decreases resources
  {
    resources.water >= 0 &&
    resources.beans >= 0 &&
    resources.milk >= 0
  }

  predicate HasEnoughResources(resources: Resources, recipe: Recipe)
    decreases resources, recipe
  {
    resources.water >= recipe.requiredWater &&
    resources.beans >= recipe.requiredBeans &&
    resources.milk >= recipe.requiredMilk
  }

  function ConsumeResources(resources: Resources, recipe: Recipe): Resources
    decreases resources, recipe
  {
    Resources(resources.water - recipe.requiredWater, resources.beans - recipe.requiredBeans, resources.milk - recipe.requiredMilk)
  }

  lemma BrewingRequiresSelectedDrink(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.HasSelectedDrink()
    decreases machine
  {
  }

  lemma BrewingRequiresCup(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.hasCup
    decreases machine
  {
  }

  lemma BrewingRequiresPayment(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.paymentAccepted
    decreases machine
  {
  }

  lemma BrewingRequiresSufficientResources(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Brewing
    ensures machine.SelectedDrinkHasEnoughResources()
    decreases machine
  {
  }

  lemma ServiceModeCannotBeginOrder(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == ServiceMode
    ensures machine.state != Ready
    decreases machine
  {
  }

  lemma ErrorIsNotBrewing(machine: CoffeeMachine)
    requires machine.Valid()
    requires machine.state == Error
    ensures machine.state != Brewing
    decreases machine
  {
  }

  method DemonstrationScenario()
  {
    var espresso := Recipe(1, ""Espresso"", 40, 50, 18, 0);
    var latte := Recipe(2, ""Latte"", 65, 40, 18, 120);
    var initialResources := Resources(500, 200, 500);
    var demoMenu := [espresso, latte];
    assert |demoMenu| == 2;
    assert demoMenu[1] == latte;
    var terminal := new AlwaysApproveTerminal();
    var machine := new CoffeeMachine(demoMenu, initialResources, terminal);
    var r0 := machine.TryBeginOrder();
    assert r0 == Success;
    assert machine.menu == demoMenu;
    assert exists i: int {:trigger machine.menu[i]} :: 0 <= i < |machine.menu| && machine.menu[i].id == 2;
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
    assert machine.resources == Resources(before.water - latte.requiredWater, before.beans - latte.requiredBeans, before.milk - latte.requiredMilk);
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

  datatype MachineState = Ready | WaitingForDrinkSelection | WaitingForCup | WaitingForPayment | PaymentConfirmed | Brewing | Completed | Error | ServiceMode

  datatype OperationResult = Success | InvalidState | DrinkNotFound | DrinkNotSelected | CupMissing | PaymentMissing | PaymentDeclined | PaymentCancelled | InsufficientResources | InvalidResources | InServiceMode | HardwareError

  datatype PaymentResult = Approved | Declined | Cancelled

  trait IPaymentTerminal {
    method Pay(amount: int) returns (result: PaymentResult)
      requires amount > 0
      decreases amount
  }

  datatype Recipe = Recipe(id: int, name: string, price: int, requiredWater: int, requiredBeans: int, requiredMilk: int)

  datatype Resources = Resources(water: int, beans: int, milk: int)

  class CoffeeMachine {
    var menu: seq<Recipe>
    var resources: Resources
    var state: MachineState
    var selectedIndex: int
    var hasCup: bool
    var paymentAccepted: bool
    var paymentTerminal: IPaymentTerminal

    predicate HasSelectedDrink()
      reads this
      decreases {this}
    {
      0 <= selectedIndex < |menu|
    }

    predicate SelectedDrinkHasEnoughResources()
      reads this
      decreases {this}
    {
      HasSelectedDrink() &&
      HasEnoughResources(resources, menu[selectedIndex])
    }

    predicate Valid()
      reads this
      decreases {this}
    {
      ValidMenu(menu) &&
      NonNegativeResources(resources) &&
      -1 <= selectedIndex < |menu| &&
      (selectedIndex == -1 ==>
        !paymentAccepted) &&
      (state == Ready ==>
        selectedIndex == -1 &&
        !hasCup &&
        !paymentAccepted) &&
      (state == WaitingForDrinkSelection ==>
        selectedIndex == -1 &&
        !hasCup &&
        !paymentAccepted) &&
      (state == WaitingForCup ==>
        HasSelectedDrink() &&
        !hasCup &&
        !paymentAccepted) &&
      (state == WaitingForPayment ==>
        HasSelectedDrink() &&
        hasCup &&
        !paymentAccepted) &&
      (state == PaymentConfirmed ==>
        HasSelectedDrink() &&
        hasCup &&
        paymentAccepted &&
        SelectedDrinkHasEnoughResources()) &&
      (state == Brewing ==>
        HasSelectedDrink() &&
        hasCup &&
        paymentAccepted &&
        SelectedDrinkHasEnoughResources()) &&
      (state == Completed ==>
        HasSelectedDrink() &&
        hasCup &&
        paymentAccepted) &&
      (state == Error || state == ServiceMode ==>
        selectedIndex == -1 &&
        !hasCup &&
        !paymentAccepted)
    }

    constructor (menu': seq<Recipe>, resources': Resources, paymentTerminal': IPaymentTerminal)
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
      decreases menu', resources', paymentTerminal'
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
      ensures index == -1 ==> forall i: int {:trigger menu[i]} :: 0 <= i < |menu| ==> menu[i].id != drinkId
      decreases drinkId
    {
      index := -1;
      var i := 0;
      while i < |menu|
        invariant 0 <= i <= |menu|
        invariant index == -1 || 0 <= index < i
        invariant index >= 0 ==> menu[index].id == drinkId
        invariant index == -1 ==> forall j: int {:trigger menu[j]} :: 0 <= j < i ==> menu[j].id != drinkId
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
      decreases index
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
      requires state == WaitingForDrinkSelection || state == WaitingForCup || state == WaitingForPayment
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
      decreases newResources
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
      ensures old(state) == WaitingForDrinkSelection && (exists i: int {:trigger old(menu)[i]} :: 0 <= i < |old(menu)| && old(menu)[i].id == drinkId) ==> result == Success
      ensures result != Success ==> state == old(state) && selectedIndex == old(selectedIndex)
      ensures result != Success ==> resources == old(resources)
      decreases drinkId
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
      ensures old(state) == WaitingForPayment && old(HasSelectedDrink()) && old(hasCup) && HasEnoughResources(old(resources), old(menu)[old(selectedIndex)]) ==> result == Success || result == PaymentDeclined || result == PaymentCancelled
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
      ensures old(state) == PaymentConfirmed && old(HasSelectedDrink()) && old(hasCup) && old(paymentAccepted) && HasEnoughResources(old(resources), old(menu)[old(selectedIndex)]) ==> result == Success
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
      ensures old(state) == Brewing && old(HasSelectedDrink()) && old(hasCup) && old(paymentAccepted) && HasEnoughResources(old(resources), old(menu)[old(selectedIndex)]) ==> result == Success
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
      ensures old(state) == WaitingForDrinkSelection || old(state) == WaitingForCup || old(state) == WaitingForPayment ==> result == Success
      ensures old(state) == PaymentConfirmed ==> result == InvalidState
      ensures result != Success ==> state == old(state)
      ensures result != Success ==> resources == old(resources)
    {
      if state == ServiceMode {
        result := InServiceMode;
      } else if state == Error {
        result := HardwareError;
      } else if state == WaitingForDrinkSelection || state == WaitingForCup || state == WaitingForPayment {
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
      decreases newResources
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

  class AlwaysApproveTerminal extends IPaymentTerminal {
    constructor ()
    {
    }

    method Pay(amount: int) returns (result: PaymentResult)
      requires amount > 0
      ensures result == Approved
      decreases amount
    {
      result := Approved;
    }
  }
}
")]

namespace Dafny {
  internal class ArrayHelpers {
    public static T[] InitNewArray1<T>(T z, BigInteger size0) {
      int s0 = (int)size0;
      T[] a = new T[s0];
      for (int i0 = 0; i0 < s0; i0++) {
        a[i0] = z;
      }
      return a;
    }
  }
} // end of namespace Dafny
internal static class FuncExtensions {
  public static Func<UResult> DowncastClone<TResult, UResult>(this Func<TResult> F, Func<TResult, UResult> ResConv) {
    return () => ResConv(F());
  }
  public static Func<U, UResult> DowncastClone<T, TResult, U, UResult>(this Func<T, TResult> F, Func<U, T> ArgConv, Func<TResult, UResult> ResConv) {
    return arg => ResConv(F(ArgConv(arg)));
  }
  public static Func<U1, U2, UResult> DowncastClone<T1, T2, TResult, U1, U2, UResult>(this Func<T1, T2, TResult> F, Func<U1, T1> ArgConv1, Func<U2, T2> ArgConv2, Func<TResult, UResult> ResConv) {
    return (arg1, arg2) => ResConv(F(ArgConv1(arg1), ArgConv2(arg2)));
  }
}
// end of class FuncExtensions
namespace Core {

  public partial class __default {
    public static bool ValidRecipe(Core._IRecipe recipe) {
      return ((((((((recipe).dtor_id).Sign != -1) && ((new BigInteger(((recipe).dtor_name).Count)).Sign == 1)) && (((recipe).dtor_price).Sign == 1)) && (((recipe).dtor_requiredWater).Sign != -1)) && (((recipe).dtor_requiredBeans).Sign != -1)) && (((recipe).dtor_requiredMilk).Sign != -1)) && (((((recipe).dtor_requiredWater).Sign == 1) || (((recipe).dtor_requiredBeans).Sign == 1)) || (((recipe).dtor_requiredMilk).Sign == 1));
    }
    public static bool UniqueDrinkIds(Dafny.ISequence<Core._IRecipe> menu) {
      return Dafny.Helpers.Id<Func<Dafny.ISequence<Core._IRecipe>, bool>>((_0_menu) => Dafny.Helpers.Quantifier<BigInteger>(Dafny.Helpers.IntegerRange(BigInteger.Zero, new BigInteger((_0_menu).Count)), true, (((_forall_var_0) => {
        BigInteger _1_i = (BigInteger)_forall_var_0;
        return Dafny.Helpers.Quantifier<BigInteger>(Dafny.Helpers.IntegerRange((_1_i) + (BigInteger.One), new BigInteger((_0_menu).Count)), true, (((_forall_var_1) => {
          BigInteger _2_j = (BigInteger)_forall_var_1;
          return !((((_1_i).Sign != -1) && ((_1_i) < (_2_j))) && ((_2_j) < (new BigInteger((_0_menu).Count)))) || ((((_0_menu).Select(_1_i)).dtor_id) != (((_0_menu).Select(_2_j)).dtor_id));
        })));
      }))))(menu);
    }
    public static bool ValidMenu(Dafny.ISequence<Core._IRecipe> menu) {
      return (((new BigInteger((menu).Count)).Sign == 1) && (Dafny.Helpers.Id<Func<Dafny.ISequence<Core._IRecipe>, bool>>((_0_menu) => Dafny.Helpers.Quantifier<BigInteger>(Dafny.Helpers.IntegerRange(BigInteger.Zero, new BigInteger((_0_menu).Count)), true, (((_forall_var_0) => {
        BigInteger _1_i = (BigInteger)_forall_var_0;
        return !(((_1_i).Sign != -1) && ((_1_i) < (new BigInteger((_0_menu).Count)))) || (Core.__default.ValidRecipe((_0_menu).Select(_1_i)));
      }))))(menu))) && (Core.__default.UniqueDrinkIds(menu));
    }
    public static bool NonNegativeResources(Core._IResources resources) {
      return ((((resources).dtor_water).Sign != -1) && (((resources).dtor_beans).Sign != -1)) && (((resources).dtor_milk).Sign != -1);
    }
    public static bool HasEnoughResources(Core._IResources resources, Core._IRecipe recipe)
    {
      return ((((resources).dtor_water) >= ((recipe).dtor_requiredWater)) && (((resources).dtor_beans) >= ((recipe).dtor_requiredBeans))) && (((resources).dtor_milk) >= ((recipe).dtor_requiredMilk));
    }
    public static Core._IResources ConsumeResources(Core._IResources resources, Core._IRecipe recipe)
    {
      return Core.Resources.create(((resources).dtor_water) - ((recipe).dtor_requiredWater), ((resources).dtor_beans) - ((recipe).dtor_requiredBeans), ((resources).dtor_milk) - ((recipe).dtor_requiredMilk));
    }
    public static void DemonstrationScenario()
    {
      Core._IRecipe _0_espresso;
      _0_espresso = Core.Recipe.create(BigInteger.One, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Espresso"), new BigInteger(40), new BigInteger(50), new BigInteger(18), BigInteger.Zero);
      Core._IRecipe _1_latte;
      _1_latte = Core.Recipe.create(new BigInteger(2), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Latte"), new BigInteger(65), new BigInteger(40), new BigInteger(18), new BigInteger(120));
      Core._IResources _2_initialResources;
      _2_initialResources = Core.Resources.create(new BigInteger(500), new BigInteger(200), new BigInteger(500));
      Dafny.ISequence<Core._IRecipe> _3_demoMenu;
      _3_demoMenu = Dafny.Sequence<Core._IRecipe>.FromElements(_0_espresso, _1_latte);
      Core.AlwaysApproveTerminal _4_terminal;
      Core.AlwaysApproveTerminal _nw0 = new Core.AlwaysApproveTerminal();
      _nw0.__ctor();
      _4_terminal = _nw0;
      Core.CoffeeMachine _5_machine;
      Core.CoffeeMachine _nw1 = new Core.CoffeeMachine();
      _nw1.__ctor(_3_demoMenu, _2_initialResources, _4_terminal);
      _5_machine = _nw1;
      Core._IOperationResult _6_r0;
      Core._IOperationResult _out0;
      _out0 = (_5_machine).TryBeginOrder();
      _6_r0 = _out0;
      Core._IOperationResult _7_r1;
      Core._IOperationResult _out1;
      _out1 = (_5_machine).TrySelectDrink(new BigInteger(2));
      _7_r1 = _out1;
      Core._IOperationResult _8_r2;
      Core._IOperationResult _out2;
      _out2 = (_5_machine).TryInsertCup();
      _8_r2 = _out2;
      Core._IOperationResult _9_r3;
      Core._IOperationResult _out3;
      _out3 = (_5_machine).TryConfirmPayment();
      _9_r3 = _out3;
      if (!object.Equals(_9_r3, Core.OperationResult.create_Success())) {
        Core._IOperationResult _10_cancel;
        Core._IOperationResult _out4;
        _out4 = (_5_machine).TryCancelOrder();
        _10_cancel = _out4;
        return ;
      }
      Core._IOperationResult _11_r4;
      Core._IOperationResult _out5;
      _out5 = (_5_machine).TryStartBrewing();
      _11_r4 = _out5;
      Core._IResources _12_before;
      _12_before = _5_machine.resources;
      Core._IOperationResult _13_r5;
      Core._IOperationResult _out6;
      _out6 = (_5_machine).TryFinishBrewing();
      _13_r5 = _out6;
      Core._IOperationResult _14_r6;
      Core._IOperationResult _out7;
      _out7 = (_5_machine).TryResetAfterCompleted();
      _14_r6 = _out7;
      Core._IOperationResult _15_r7;
      Core._IOperationResult _out8;
      _out8 = (_5_machine).TryEnterServiceMode();
      _15_r7 = _out8;
      Core._IOperationResult _16_r8;
      Core._IOperationResult _out9;
      _out9 = (_5_machine).TryRefillResources(Core.Resources.create(new BigInteger(1000), new BigInteger(300), new BigInteger(800)));
      _16_r8 = _out9;
      Core._IOperationResult _17_r9;
      Core._IOperationResult _out10;
      _out10 = (_5_machine).TryExitServiceMode();
      _17_r9 = _out10;
      Core._IOperationResult _18_r10;
      Core._IOperationResult _out11;
      _out11 = (_5_machine).TryTriggerHardwareError();
      _18_r10 = _out11;
      Core._IOperationResult _19_r11;
      Core._IOperationResult _out12;
      _out12 = (_5_machine).TryRecoverFromError();
      _19_r11 = _out12;
    }
  }

  public interface _IMachineState {
    bool is_Ready { get; }
    bool is_WaitingForDrinkSelection { get; }
    bool is_WaitingForCup { get; }
    bool is_WaitingForPayment { get; }
    bool is_PaymentConfirmed { get; }
    bool is_Brewing { get; }
    bool is_Completed { get; }
    bool is_Error { get; }
    bool is_ServiceMode { get; }
    _IMachineState DowncastClone();
  }
  public abstract class MachineState : _IMachineState {
    public MachineState() {
    }
    private static readonly Core._IMachineState theDefault = create_Ready();
    public static Core._IMachineState Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<Core._IMachineState> _TYPE = new Dafny.TypeDescriptor<Core._IMachineState>(Core.MachineState.Default());
    public static Dafny.TypeDescriptor<Core._IMachineState> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IMachineState create_Ready() {
      return new MachineState_Ready();
    }
    public static _IMachineState create_WaitingForDrinkSelection() {
      return new MachineState_WaitingForDrinkSelection();
    }
    public static _IMachineState create_WaitingForCup() {
      return new MachineState_WaitingForCup();
    }
    public static _IMachineState create_WaitingForPayment() {
      return new MachineState_WaitingForPayment();
    }
    public static _IMachineState create_PaymentConfirmed() {
      return new MachineState_PaymentConfirmed();
    }
    public static _IMachineState create_Brewing() {
      return new MachineState_Brewing();
    }
    public static _IMachineState create_Completed() {
      return new MachineState_Completed();
    }
    public static _IMachineState create_Error() {
      return new MachineState_Error();
    }
    public static _IMachineState create_ServiceMode() {
      return new MachineState_ServiceMode();
    }
    public bool is_Ready { get { return this is MachineState_Ready; } }
    public bool is_WaitingForDrinkSelection { get { return this is MachineState_WaitingForDrinkSelection; } }
    public bool is_WaitingForCup { get { return this is MachineState_WaitingForCup; } }
    public bool is_WaitingForPayment { get { return this is MachineState_WaitingForPayment; } }
    public bool is_PaymentConfirmed { get { return this is MachineState_PaymentConfirmed; } }
    public bool is_Brewing { get { return this is MachineState_Brewing; } }
    public bool is_Completed { get { return this is MachineState_Completed; } }
    public bool is_Error { get { return this is MachineState_Error; } }
    public bool is_ServiceMode { get { return this is MachineState_ServiceMode; } }
    public static System.Collections.Generic.IEnumerable<_IMachineState> AllSingletonConstructors {
      get {
        yield return MachineState.create_Ready();
        yield return MachineState.create_WaitingForDrinkSelection();
        yield return MachineState.create_WaitingForCup();
        yield return MachineState.create_WaitingForPayment();
        yield return MachineState.create_PaymentConfirmed();
        yield return MachineState.create_Brewing();
        yield return MachineState.create_Completed();
        yield return MachineState.create_Error();
        yield return MachineState.create_ServiceMode();
      }
    }
    public abstract _IMachineState DowncastClone();
  }
  public class MachineState_Ready : MachineState {
    public MachineState_Ready() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_Ready();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_Ready;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.Ready";
      return s;
    }
  }
  public class MachineState_WaitingForDrinkSelection : MachineState {
    public MachineState_WaitingForDrinkSelection() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_WaitingForDrinkSelection();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_WaitingForDrinkSelection;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.WaitingForDrinkSelection";
      return s;
    }
  }
  public class MachineState_WaitingForCup : MachineState {
    public MachineState_WaitingForCup() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_WaitingForCup();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_WaitingForCup;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.WaitingForCup";
      return s;
    }
  }
  public class MachineState_WaitingForPayment : MachineState {
    public MachineState_WaitingForPayment() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_WaitingForPayment();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_WaitingForPayment;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.WaitingForPayment";
      return s;
    }
  }
  public class MachineState_PaymentConfirmed : MachineState {
    public MachineState_PaymentConfirmed() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_PaymentConfirmed();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_PaymentConfirmed;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.PaymentConfirmed";
      return s;
    }
  }
  public class MachineState_Brewing : MachineState {
    public MachineState_Brewing() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_Brewing();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_Brewing;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 5;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.Brewing";
      return s;
    }
  }
  public class MachineState_Completed : MachineState {
    public MachineState_Completed() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_Completed();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_Completed;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 6;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.Completed";
      return s;
    }
  }
  public class MachineState_Error : MachineState {
    public MachineState_Error() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_Error();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_Error;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 7;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.Error";
      return s;
    }
  }
  public class MachineState_ServiceMode : MachineState {
    public MachineState_ServiceMode() : base() {
    }
    public override _IMachineState DowncastClone() {
      if (this is _IMachineState dt) { return dt; }
      return new MachineState_ServiceMode();
    }
    public override bool Equals(object other) {
      var oth = other as Core.MachineState_ServiceMode;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 8;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.MachineState.ServiceMode";
      return s;
    }
  }

  public interface _IOperationResult {
    bool is_Success { get; }
    bool is_InvalidState { get; }
    bool is_DrinkNotFound { get; }
    bool is_DrinkNotSelected { get; }
    bool is_CupMissing { get; }
    bool is_PaymentMissing { get; }
    bool is_PaymentDeclined { get; }
    bool is_PaymentCancelled { get; }
    bool is_InsufficientResources { get; }
    bool is_InvalidResources { get; }
    bool is_InServiceMode { get; }
    bool is_HardwareError { get; }
    _IOperationResult DowncastClone();
  }
  public abstract class OperationResult : _IOperationResult {
    public OperationResult() {
    }
    private static readonly Core._IOperationResult theDefault = create_Success();
    public static Core._IOperationResult Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<Core._IOperationResult> _TYPE = new Dafny.TypeDescriptor<Core._IOperationResult>(Core.OperationResult.Default());
    public static Dafny.TypeDescriptor<Core._IOperationResult> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IOperationResult create_Success() {
      return new OperationResult_Success();
    }
    public static _IOperationResult create_InvalidState() {
      return new OperationResult_InvalidState();
    }
    public static _IOperationResult create_DrinkNotFound() {
      return new OperationResult_DrinkNotFound();
    }
    public static _IOperationResult create_DrinkNotSelected() {
      return new OperationResult_DrinkNotSelected();
    }
    public static _IOperationResult create_CupMissing() {
      return new OperationResult_CupMissing();
    }
    public static _IOperationResult create_PaymentMissing() {
      return new OperationResult_PaymentMissing();
    }
    public static _IOperationResult create_PaymentDeclined() {
      return new OperationResult_PaymentDeclined();
    }
    public static _IOperationResult create_PaymentCancelled() {
      return new OperationResult_PaymentCancelled();
    }
    public static _IOperationResult create_InsufficientResources() {
      return new OperationResult_InsufficientResources();
    }
    public static _IOperationResult create_InvalidResources() {
      return new OperationResult_InvalidResources();
    }
    public static _IOperationResult create_InServiceMode() {
      return new OperationResult_InServiceMode();
    }
    public static _IOperationResult create_HardwareError() {
      return new OperationResult_HardwareError();
    }
    public bool is_Success { get { return this is OperationResult_Success; } }
    public bool is_InvalidState { get { return this is OperationResult_InvalidState; } }
    public bool is_DrinkNotFound { get { return this is OperationResult_DrinkNotFound; } }
    public bool is_DrinkNotSelected { get { return this is OperationResult_DrinkNotSelected; } }
    public bool is_CupMissing { get { return this is OperationResult_CupMissing; } }
    public bool is_PaymentMissing { get { return this is OperationResult_PaymentMissing; } }
    public bool is_PaymentDeclined { get { return this is OperationResult_PaymentDeclined; } }
    public bool is_PaymentCancelled { get { return this is OperationResult_PaymentCancelled; } }
    public bool is_InsufficientResources { get { return this is OperationResult_InsufficientResources; } }
    public bool is_InvalidResources { get { return this is OperationResult_InvalidResources; } }
    public bool is_InServiceMode { get { return this is OperationResult_InServiceMode; } }
    public bool is_HardwareError { get { return this is OperationResult_HardwareError; } }
    public static System.Collections.Generic.IEnumerable<_IOperationResult> AllSingletonConstructors {
      get {
        yield return OperationResult.create_Success();
        yield return OperationResult.create_InvalidState();
        yield return OperationResult.create_DrinkNotFound();
        yield return OperationResult.create_DrinkNotSelected();
        yield return OperationResult.create_CupMissing();
        yield return OperationResult.create_PaymentMissing();
        yield return OperationResult.create_PaymentDeclined();
        yield return OperationResult.create_PaymentCancelled();
        yield return OperationResult.create_InsufficientResources();
        yield return OperationResult.create_InvalidResources();
        yield return OperationResult.create_InServiceMode();
        yield return OperationResult.create_HardwareError();
      }
    }
    public abstract _IOperationResult DowncastClone();
  }
  public class OperationResult_Success : OperationResult {
    public OperationResult_Success() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_Success();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_Success;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.Success";
      return s;
    }
  }
  public class OperationResult_InvalidState : OperationResult {
    public OperationResult_InvalidState() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_InvalidState();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_InvalidState;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.InvalidState";
      return s;
    }
  }
  public class OperationResult_DrinkNotFound : OperationResult {
    public OperationResult_DrinkNotFound() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_DrinkNotFound();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_DrinkNotFound;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.DrinkNotFound";
      return s;
    }
  }
  public class OperationResult_DrinkNotSelected : OperationResult {
    public OperationResult_DrinkNotSelected() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_DrinkNotSelected();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_DrinkNotSelected;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 3;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.DrinkNotSelected";
      return s;
    }
  }
  public class OperationResult_CupMissing : OperationResult {
    public OperationResult_CupMissing() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_CupMissing();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_CupMissing;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 4;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.CupMissing";
      return s;
    }
  }
  public class OperationResult_PaymentMissing : OperationResult {
    public OperationResult_PaymentMissing() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_PaymentMissing();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_PaymentMissing;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 5;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.PaymentMissing";
      return s;
    }
  }
  public class OperationResult_PaymentDeclined : OperationResult {
    public OperationResult_PaymentDeclined() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_PaymentDeclined();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_PaymentDeclined;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 6;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.PaymentDeclined";
      return s;
    }
  }
  public class OperationResult_PaymentCancelled : OperationResult {
    public OperationResult_PaymentCancelled() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_PaymentCancelled();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_PaymentCancelled;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 7;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.PaymentCancelled";
      return s;
    }
  }
  public class OperationResult_InsufficientResources : OperationResult {
    public OperationResult_InsufficientResources() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_InsufficientResources();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_InsufficientResources;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 8;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.InsufficientResources";
      return s;
    }
  }
  public class OperationResult_InvalidResources : OperationResult {
    public OperationResult_InvalidResources() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_InvalidResources();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_InvalidResources;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 9;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.InvalidResources";
      return s;
    }
  }
  public class OperationResult_InServiceMode : OperationResult {
    public OperationResult_InServiceMode() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_InServiceMode();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_InServiceMode;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 10;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.InServiceMode";
      return s;
    }
  }
  public class OperationResult_HardwareError : OperationResult {
    public OperationResult_HardwareError() : base() {
    }
    public override _IOperationResult DowncastClone() {
      if (this is _IOperationResult dt) { return dt; }
      return new OperationResult_HardwareError();
    }
    public override bool Equals(object other) {
      var oth = other as Core.OperationResult_HardwareError;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 11;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.OperationResult.HardwareError";
      return s;
    }
  }

  public interface _IPaymentResult {
    bool is_Approved { get; }
    bool is_Declined { get; }
    bool is_Cancelled { get; }
    _IPaymentResult DowncastClone();
  }
  public abstract class PaymentResult : _IPaymentResult {
    public PaymentResult() {
    }
    private static readonly Core._IPaymentResult theDefault = create_Approved();
    public static Core._IPaymentResult Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<Core._IPaymentResult> _TYPE = new Dafny.TypeDescriptor<Core._IPaymentResult>(Core.PaymentResult.Default());
    public static Dafny.TypeDescriptor<Core._IPaymentResult> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IPaymentResult create_Approved() {
      return new PaymentResult_Approved();
    }
    public static _IPaymentResult create_Declined() {
      return new PaymentResult_Declined();
    }
    public static _IPaymentResult create_Cancelled() {
      return new PaymentResult_Cancelled();
    }
    public bool is_Approved { get { return this is PaymentResult_Approved; } }
    public bool is_Declined { get { return this is PaymentResult_Declined; } }
    public bool is_Cancelled { get { return this is PaymentResult_Cancelled; } }
    public static System.Collections.Generic.IEnumerable<_IPaymentResult> AllSingletonConstructors {
      get {
        yield return PaymentResult.create_Approved();
        yield return PaymentResult.create_Declined();
        yield return PaymentResult.create_Cancelled();
      }
    }
    public abstract _IPaymentResult DowncastClone();
  }
  public class PaymentResult_Approved : PaymentResult {
    public PaymentResult_Approved() : base() {
    }
    public override _IPaymentResult DowncastClone() {
      if (this is _IPaymentResult dt) { return dt; }
      return new PaymentResult_Approved();
    }
    public override bool Equals(object other) {
      var oth = other as Core.PaymentResult_Approved;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.PaymentResult.Approved";
      return s;
    }
  }
  public class PaymentResult_Declined : PaymentResult {
    public PaymentResult_Declined() : base() {
    }
    public override _IPaymentResult DowncastClone() {
      if (this is _IPaymentResult dt) { return dt; }
      return new PaymentResult_Declined();
    }
    public override bool Equals(object other) {
      var oth = other as Core.PaymentResult_Declined;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 1;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.PaymentResult.Declined";
      return s;
    }
  }
  public class PaymentResult_Cancelled : PaymentResult {
    public PaymentResult_Cancelled() : base() {
    }
    public override _IPaymentResult DowncastClone() {
      if (this is _IPaymentResult dt) { return dt; }
      return new PaymentResult_Cancelled();
    }
    public override bool Equals(object other) {
      var oth = other as Core.PaymentResult_Cancelled;
      return oth != null;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 2;
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.PaymentResult.Cancelled";
      return s;
    }
  }

  public interface IPaymentTerminal {
    Core._IPaymentResult Pay(BigInteger amount);
  }
  public class _Companion_IPaymentTerminal {
  }

  public interface _IRecipe {
    bool is_Recipe { get; }
    BigInteger dtor_id { get; }
    Dafny.ISequence<Dafny.Rune> dtor_name { get; }
    BigInteger dtor_price { get; }
    BigInteger dtor_requiredWater { get; }
    BigInteger dtor_requiredBeans { get; }
    BigInteger dtor_requiredMilk { get; }
    _IRecipe DowncastClone();
  }
  public class Recipe : _IRecipe {
    public readonly BigInteger _id;
    public readonly Dafny.ISequence<Dafny.Rune> _name;
    public readonly BigInteger _price;
    public readonly BigInteger _requiredWater;
    public readonly BigInteger _requiredBeans;
    public readonly BigInteger _requiredMilk;
    public Recipe(BigInteger id, Dafny.ISequence<Dafny.Rune> name, BigInteger price, BigInteger requiredWater, BigInteger requiredBeans, BigInteger requiredMilk) {
      this._id = id;
      this._name = name;
      this._price = price;
      this._requiredWater = requiredWater;
      this._requiredBeans = requiredBeans;
      this._requiredMilk = requiredMilk;
    }
    public _IRecipe DowncastClone() {
      if (this is _IRecipe dt) { return dt; }
      return new Recipe(_id, _name, _price, _requiredWater, _requiredBeans, _requiredMilk);
    }
    public override bool Equals(object other) {
      var oth = other as Core.Recipe;
      return oth != null && this._id == oth._id && object.Equals(this._name, oth._name) && this._price == oth._price && this._requiredWater == oth._requiredWater && this._requiredBeans == oth._requiredBeans && this._requiredMilk == oth._requiredMilk;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._id));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._name));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._price));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._requiredWater));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._requiredBeans));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._requiredMilk));
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.Recipe.Recipe";
      s += "(";
      s += Dafny.Helpers.ToString(this._id);
      s += ", ";
      s += this._name.ToVerbatimString(true);
      s += ", ";
      s += Dafny.Helpers.ToString(this._price);
      s += ", ";
      s += Dafny.Helpers.ToString(this._requiredWater);
      s += ", ";
      s += Dafny.Helpers.ToString(this._requiredBeans);
      s += ", ";
      s += Dafny.Helpers.ToString(this._requiredMilk);
      s += ")";
      return s;
    }
    private static readonly Core._IRecipe theDefault = create(BigInteger.Zero, Dafny.Sequence<Dafny.Rune>.Empty, BigInteger.Zero, BigInteger.Zero, BigInteger.Zero, BigInteger.Zero);
    public static Core._IRecipe Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<Core._IRecipe> _TYPE = new Dafny.TypeDescriptor<Core._IRecipe>(Core.Recipe.Default());
    public static Dafny.TypeDescriptor<Core._IRecipe> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IRecipe create(BigInteger id, Dafny.ISequence<Dafny.Rune> name, BigInteger price, BigInteger requiredWater, BigInteger requiredBeans, BigInteger requiredMilk) {
      return new Recipe(id, name, price, requiredWater, requiredBeans, requiredMilk);
    }
    public static _IRecipe create_Recipe(BigInteger id, Dafny.ISequence<Dafny.Rune> name, BigInteger price, BigInteger requiredWater, BigInteger requiredBeans, BigInteger requiredMilk) {
      return create(id, name, price, requiredWater, requiredBeans, requiredMilk);
    }
    public bool is_Recipe { get { return true; } }
    public BigInteger dtor_id {
      get {
        return this._id;
      }
    }
    public Dafny.ISequence<Dafny.Rune> dtor_name {
      get {
        return this._name;
      }
    }
    public BigInteger dtor_price {
      get {
        return this._price;
      }
    }
    public BigInteger dtor_requiredWater {
      get {
        return this._requiredWater;
      }
    }
    public BigInteger dtor_requiredBeans {
      get {
        return this._requiredBeans;
      }
    }
    public BigInteger dtor_requiredMilk {
      get {
        return this._requiredMilk;
      }
    }
  }

  public interface _IResources {
    bool is_Resources { get; }
    BigInteger dtor_water { get; }
    BigInteger dtor_beans { get; }
    BigInteger dtor_milk { get; }
    _IResources DowncastClone();
  }
  public class Resources : _IResources {
    public readonly BigInteger _water;
    public readonly BigInteger _beans;
    public readonly BigInteger _milk;
    public Resources(BigInteger water, BigInteger beans, BigInteger milk) {
      this._water = water;
      this._beans = beans;
      this._milk = milk;
    }
    public _IResources DowncastClone() {
      if (this is _IResources dt) { return dt; }
      return new Resources(_water, _beans, _milk);
    }
    public override bool Equals(object other) {
      var oth = other as Core.Resources;
      return oth != null && this._water == oth._water && this._beans == oth._beans && this._milk == oth._milk;
    }
    public override int GetHashCode() {
      ulong hash = 5381;
      hash = ((hash << 5) + hash) + 0;
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._water));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._beans));
      hash = ((hash << 5) + hash) + ((ulong)Dafny.Helpers.GetHashCode(this._milk));
      return (int) hash;
    }
    public override string ToString() {
      string s = "Core.Resources.Resources";
      s += "(";
      s += Dafny.Helpers.ToString(this._water);
      s += ", ";
      s += Dafny.Helpers.ToString(this._beans);
      s += ", ";
      s += Dafny.Helpers.ToString(this._milk);
      s += ")";
      return s;
    }
    private static readonly Core._IResources theDefault = create(BigInteger.Zero, BigInteger.Zero, BigInteger.Zero);
    public static Core._IResources Default() {
      return theDefault;
    }
    private static readonly Dafny.TypeDescriptor<Core._IResources> _TYPE = new Dafny.TypeDescriptor<Core._IResources>(Core.Resources.Default());
    public static Dafny.TypeDescriptor<Core._IResources> _TypeDescriptor() {
      return _TYPE;
    }
    public static _IResources create(BigInteger water, BigInteger beans, BigInteger milk) {
      return new Resources(water, beans, milk);
    }
    public static _IResources create_Resources(BigInteger water, BigInteger beans, BigInteger milk) {
      return create(water, beans, milk);
    }
    public bool is_Resources { get { return true; } }
    public BigInteger dtor_water {
      get {
        return this._water;
      }
    }
    public BigInteger dtor_beans {
      get {
        return this._beans;
      }
    }
    public BigInteger dtor_milk {
      get {
        return this._milk;
      }
    }
  }

  public partial class CoffeeMachine {
    public CoffeeMachine() {
      this.menu = Dafny.Sequence<Core._IRecipe>.Empty;
      this.resources = Core.Resources.Default();
      this.state = Core.MachineState.Default();
      this.selectedIndex = BigInteger.Zero;
      this.hasCup = false;
      this.paymentAccepted = false;
      this.paymentTerminal = default(Core.IPaymentTerminal);
    }
    public Dafny.ISequence<Core._IRecipe> menu {get; set;}
    public Core._IResources resources {get; set;}
    public Core._IMachineState state {get; set;}
    public BigInteger selectedIndex {get; set;}
    public bool hasCup {get; set;}
    public bool paymentAccepted {get; set;}
    public Core.IPaymentTerminal paymentTerminal {get; set;}
    public bool HasSelectedDrink() {
      return ((this.selectedIndex).Sign != -1) && ((this.selectedIndex) < (new BigInteger((this.menu).Count)));
    }
    public bool SelectedDrinkHasEnoughResources() {
      return ((this).HasSelectedDrink()) && (Core.__default.HasEnoughResources(this.resources, (this.menu).Select(this.selectedIndex)));
    }
    public bool Valid() {
      return (((((((((((Core.__default.ValidMenu(this.menu)) && (Core.__default.NonNegativeResources(this.resources))) && (((new BigInteger(-1)) <= (this.selectedIndex)) && ((this.selectedIndex) < (new BigInteger((this.menu).Count))))) && (!((this.selectedIndex) == (new BigInteger(-1))) || (!(this.paymentAccepted)))) && (!(object.Equals(this.state, Core.MachineState.create_Ready())) || ((((this.selectedIndex) == (new BigInteger(-1))) && (!(this.hasCup))) && (!(this.paymentAccepted))))) && (!(object.Equals(this.state, Core.MachineState.create_WaitingForDrinkSelection())) || ((((this.selectedIndex) == (new BigInteger(-1))) && (!(this.hasCup))) && (!(this.paymentAccepted))))) && (!(object.Equals(this.state, Core.MachineState.create_WaitingForCup())) || ((((this).HasSelectedDrink()) && (!(this.hasCup))) && (!(this.paymentAccepted))))) && (!(object.Equals(this.state, Core.MachineState.create_WaitingForPayment())) || ((((this).HasSelectedDrink()) && (this.hasCup)) && (!(this.paymentAccepted))))) && (!(object.Equals(this.state, Core.MachineState.create_PaymentConfirmed())) || (((((this).HasSelectedDrink()) && (this.hasCup)) && (this.paymentAccepted)) && ((this).SelectedDrinkHasEnoughResources())))) && (!(object.Equals(this.state, Core.MachineState.create_Brewing())) || (((((this).HasSelectedDrink()) && (this.hasCup)) && (this.paymentAccepted)) && ((this).SelectedDrinkHasEnoughResources())))) && (!(object.Equals(this.state, Core.MachineState.create_Completed())) || ((((this).HasSelectedDrink()) && (this.hasCup)) && (this.paymentAccepted)))) && (!((object.Equals(this.state, Core.MachineState.create_Error())) || (object.Equals(this.state, Core.MachineState.create_ServiceMode()))) || ((((this.selectedIndex) == (new BigInteger(-1))) && (!(this.hasCup))) && (!(this.paymentAccepted))));
    }
    public void __ctor(Dafny.ISequence<Core._IRecipe> menu_k, Core._IResources resources_k, Core.IPaymentTerminal paymentTerminal_k)
    {
      (this).menu = menu_k;
      (this).resources = resources_k;
      (this).paymentTerminal = paymentTerminal_k;
      (this).state = Core.MachineState.create_Ready();
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
    }
    public BigInteger FindDrinkIndex(BigInteger drinkId)
    {
      BigInteger index = BigInteger.Zero;
      index = new BigInteger(-1);
      BigInteger _0_i;
      _0_i = BigInteger.Zero;
      while ((_0_i) < (new BigInteger((this.menu).Count))) {
        if ((((this.menu).Select(_0_i)).dtor_id) == (drinkId)) {
          index = _0_i;
          return index;
        }
        _0_i = (_0_i) + (BigInteger.One);
      }
      return index;
    }
    public void BeginOrder()
    {
      (this).state = Core.MachineState.create_WaitingForDrinkSelection();
    }
    public void SelectDrinkByIndex(BigInteger index)
    {
      (this).selectedIndex = index;
      (this).state = Core.MachineState.create_WaitingForCup();
    }
    public void InsertCup()
    {
      (this).hasCup = true;
      (this).state = Core.MachineState.create_WaitingForPayment();
    }
    public void ConfirmApprovedPayment()
    {
      (this).paymentAccepted = true;
      (this).state = Core.MachineState.create_PaymentConfirmed();
    }
    public void StartBrewing()
    {
      (this).state = Core.MachineState.create_Brewing();
    }
    public void FinishBrewing()
    {
      Core._IRecipe _0_recipe;
      _0_recipe = (this.menu).Select(this.selectedIndex);
      (this).resources = Core.__default.ConsumeResources(this.resources, _0_recipe);
      (this).state = Core.MachineState.create_Completed();
    }
    public void ResetAfterCompleted()
    {
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
      (this).state = Core.MachineState.create_Ready();
    }
    public void CancelOrder()
    {
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
      (this).state = Core.MachineState.create_Ready();
    }
    public void EnterServiceMode()
    {
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
      (this).state = Core.MachineState.create_ServiceMode();
    }
    public void RefillResources(Core._IResources newResources)
    {
      (this).resources = newResources;
    }
    public void ExitServiceMode()
    {
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
      (this).state = Core.MachineState.create_Ready();
    }
    public void TriggerHardwareError()
    {
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
      (this).state = Core.MachineState.create_Error();
    }
    public void RecoverFromError()
    {
      (this).selectedIndex = new BigInteger(-1);
      (this).hasCup = false;
      (this).paymentAccepted = false;
      (this).state = Core.MachineState.create_Ready();
    }
    public Core._IOperationResult TryBeginOrder()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_Ready())) {
        result = Core.OperationResult.create_InvalidState();
      } else {
        (this).BeginOrder();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TrySelectDrink(BigInteger drinkId)
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_WaitingForDrinkSelection())) {
        result = Core.OperationResult.create_InvalidState();
      } else {
        BigInteger _0_index;
        BigInteger _out0;
        _out0 = (this).FindDrinkIndex(drinkId);
        _0_index = _out0;
        if ((_0_index) == (new BigInteger(-1))) {
          result = Core.OperationResult.create_DrinkNotFound();
        } else {
          (this).SelectDrinkByIndex(_0_index);
          result = Core.OperationResult.create_Success();
        }
      }
      return result;
    }
    public Core._IOperationResult TryInsertCup()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_WaitingForCup())) {
        result = Core.OperationResult.create_InvalidState();
      } else {
        (this).InsertCup();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TryConfirmPayment()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_WaitingForPayment())) {
        result = Core.OperationResult.create_InvalidState();
      } else if (!((this).HasSelectedDrink())) {
        result = Core.OperationResult.create_DrinkNotSelected();
      } else if (!(this.hasCup)) {
        result = Core.OperationResult.create_CupMissing();
      } else if (!(Core.__default.HasEnoughResources(this.resources, (this.menu).Select(this.selectedIndex)))) {
        result = Core.OperationResult.create_InsufficientResources();
      } else {
        Core._IPaymentResult _0_paymentResult;
        Core._IPaymentResult _out0;
        _out0 = (this.paymentTerminal).Pay(((this.menu).Select(this.selectedIndex)).dtor_price);
        _0_paymentResult = _out0;
        if (object.Equals(_0_paymentResult, Core.PaymentResult.create_Approved())) {
          (this).ConfirmApprovedPayment();
          result = Core.OperationResult.create_Success();
        } else if (object.Equals(_0_paymentResult, Core.PaymentResult.create_Declined())) {
          result = Core.OperationResult.create_PaymentDeclined();
        } else {
          result = Core.OperationResult.create_PaymentCancelled();
        }
      }
      return result;
    }
    public Core._IOperationResult TryStartBrewing()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_PaymentConfirmed())) {
        result = Core.OperationResult.create_InvalidState();
      } else if (!((this).HasSelectedDrink())) {
        result = Core.OperationResult.create_DrinkNotSelected();
      } else if (!(this.hasCup)) {
        result = Core.OperationResult.create_CupMissing();
      } else if (!(this.paymentAccepted)) {
        result = Core.OperationResult.create_PaymentMissing();
      } else if (!(Core.__default.HasEnoughResources(this.resources, (this.menu).Select(this.selectedIndex)))) {
        result = Core.OperationResult.create_InsufficientResources();
      } else {
        (this).StartBrewing();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TryFinishBrewing()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_Brewing())) {
        result = Core.OperationResult.create_InvalidState();
      } else if (!((this).HasSelectedDrink())) {
        result = Core.OperationResult.create_DrinkNotSelected();
      } else if (!(this.hasCup)) {
        result = Core.OperationResult.create_CupMissing();
      } else if (!(this.paymentAccepted)) {
        result = Core.OperationResult.create_PaymentMissing();
      } else if (!(Core.__default.HasEnoughResources(this.resources, (this.menu).Select(this.selectedIndex)))) {
        result = Core.OperationResult.create_InsufficientResources();
      } else {
        (this).FinishBrewing();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TryCancelOrder()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (((object.Equals(this.state, Core.MachineState.create_WaitingForDrinkSelection())) || (object.Equals(this.state, Core.MachineState.create_WaitingForCup()))) || (object.Equals(this.state, Core.MachineState.create_WaitingForPayment()))) {
        (this).CancelOrder();
        result = Core.OperationResult.create_Success();
      } else {
        result = Core.OperationResult.create_InvalidState();
      }
      return result;
    }
    public Core._IOperationResult TryEnterServiceMode()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if ((object.Equals(this.state, Core.MachineState.create_Ready())) || (object.Equals(this.state, Core.MachineState.create_Error()))) {
        (this).EnterServiceMode();
        result = Core.OperationResult.create_Success();
      } else {
        result = Core.OperationResult.create_InvalidState();
      }
      return result;
    }
    public Core._IOperationResult TryRefillResources(Core._IResources newResources)
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (!object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InvalidState();
      } else if (!(Core.__default.NonNegativeResources(newResources))) {
        result = Core.OperationResult.create_InvalidResources();
      } else {
        (this).RefillResources(newResources);
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TryExitServiceMode()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (!object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InvalidState();
      } else {
        (this).ExitServiceMode();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TryRecoverFromError()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (!object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_InvalidState();
      } else {
        (this).RecoverFromError();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
    public Core._IOperationResult TryTriggerHardwareError()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      (this).TriggerHardwareError();
      result = Core.OperationResult.create_Success();
      return result;
    }
    public Core._IOperationResult TryResetAfterCompleted()
    {
      Core._IOperationResult result = Core.OperationResult.Default();
      if (object.Equals(this.state, Core.MachineState.create_ServiceMode())) {
        result = Core.OperationResult.create_InServiceMode();
      } else if (object.Equals(this.state, Core.MachineState.create_Error())) {
        result = Core.OperationResult.create_HardwareError();
      } else if (!object.Equals(this.state, Core.MachineState.create_Completed())) {
        result = Core.OperationResult.create_InvalidState();
      } else {
        (this).ResetAfterCompleted();
        result = Core.OperationResult.create_Success();
      }
      return result;
    }
  }

  public partial class AlwaysApproveTerminal : Core.IPaymentTerminal {
    public AlwaysApproveTerminal() {
    }
    public void __ctor()
    {
    }
    public Core._IPaymentResult Pay(BigInteger amount)
    {
      Core._IPaymentResult result = Core.PaymentResult.Default();
      result = Core.PaymentResult.create_Approved();
      return result;
    }
  }
} // end of namespace Core
namespace _module {

} // end of namespace _module
