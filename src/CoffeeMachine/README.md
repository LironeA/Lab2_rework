# CoffeeMachine verified core

This project separates the coffee machine logic into four layers.

## Dafny verified core

`CoffeeMachine.Core/CoffeeMachine.Core.dfy` contains the formal model in module `Core`.

It defines:

- workflow states such as `Ready`, `WaitingForDrinkSelection`, `WaitingForCup`, `WaitingForPayment`, `PaymentConfirmed`, `Brewing`, `Completed`, `Error`, and `ServiceMode`;
- drink recipes, resources, operation results, payment results, menu validation, and the `Valid()` object invariant;
- the `IPaymentTerminal` trait, which is the Dafny contract for an external bank terminal;
- strict transition methods with `requires` clauses for verified Dafny callers;
- safe `Try...` methods for external callers, including service and error operations;
- resource-accounting postconditions proving that successful brewing subtracts exactly the recipe resources and failed brewing does not change resources.
- payment postconditions proving that the machine reaches `PaymentConfirmed` only after the terminal returns `Approved`, while `Declined` and `Cancelled` keep the order in payment waiting state without changing resources.

## Generated C#

`CoffeeMachine.Core/CoffeeMachine.Core.cs` is generated from Dafny and should not be edited manually.

Regenerate it from the repository root with:

```powershell
dafny translate cs CoffeeMachine.Core\CoffeeMachine.Core.dfy --output CoffeeMachine.Core\CoffeeMachine.Core.cs
```

The generated code depends on `DafnyRuntime`. If the generator rewrites the `.csproj`, keep `CoffeeMachine.Core.csproj` using a relative compile include and the `DafnyRuntime` package reference.

## C# facade

`CoffeeMachine.UI/CoffeeMachineService.cs` is an adapter over the generated Dafny API.

It hides generated types such as `Core._IRecipe`, `Dafny.Sequence`, `Dafny.Rune`, `BigInteger`, and `dtor_*` fields from the console app. The facade exposes ordinary C# records such as `DrinkDto`, `ResourcesDto`, and `MachineSnapshot`, plus simple methods such as `StartOrder`, `SelectDrink`, `InsertCup`, `ConfirmPayment`, `StartBrewing`, `FinishBrewing`, `ResetAfterCompleted`, service mode, refill, error, and recovery methods.

`CoffeeMachine.UI/ConsoleBankTerminal.cs` is the concrete C# implementation of the generated `Core.IPaymentTerminal` interface. Dafny verifies only the terminal contract and the coffee machine reaction to all terminal outcomes. It does not verify that the real bank or console terminal is correct as an external system.

External C# code should call the facade or the Dafny `Try...` methods. It should not call generated strict methods whose correctness depends on Dafny `requires` clauses.

## Console UI

`CoffeeMachine.UI/Program.cs` is a demonstration shell. It shows a realistic workflow:

1. start an order;
2. choose a drink from a custom menu;
3. insert a cup;
4. confirm payment through the C# bank terminal;
5. handle `Approve`, `Decline`, or `Cancel`;
6. brew and finish the drink only after approval;
7. reset the machine;
8. use service mode/refill and error/recovery flows.

The console UI is not part of the formal proof. It demonstrates how ordinary C# code can use the verified core through the facade.
