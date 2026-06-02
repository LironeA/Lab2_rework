```mermaid
flowchart LR
    subgraph Core["Dafny verified core"]
        A["Formal model"]
        B["Verified business logic"]
        C["Abstract payment contract"]
    end

    D["Generated C# code"]

    subgraph UI["C# application layer"]
        E["Facade / application service"]
        F["DTO / adapters"]
        G["Console payment terminal"]
        H["Console UI"]
    end

    A --> B
    C --> B
    Core -->|"code generation"| D
    D --> E
    F --> E
    G --> E
    H --> E
```

```mermaid
flowchart LR
    Ready["Ready"]
    Select["WaitingForDrinkSelection"]
    Cup["WaitingForCup"]
    Payment["WaitingForPayment"]
    Confirmed["PaymentConfirmed"]
    Brewing["Brewing"]
    Completed["Completed"]

    Ready -->|"BeginOrder"| Select
    Select -->|"SelectDrink"| Cup
    Cup -->|"InsertCup"| Payment
    Payment -->|"Approved"| Confirmed
    Confirmed -->|"StartBrewing"| Brewing
    Brewing -->|"FinishBrewing"| Completed
    Completed -->|"ResetAfterCompleted"| Ready

    Select -->|"CancelOrder"| Ready
    Cup -->|"CancelOrder"| Ready
    Payment -->|"CancelOrder before approval"| Ready

    Payment -->|"Declined -> CancelOrder"| Ready
    Payment -->|"Cancelled -> CancelOrder"| Ready
```

```mermaid
stateDiagram-v2
    [*] --> Ready

    Ready --> WaitingForDrinkSelection: BeginOrder
    WaitingForDrinkSelection --> WaitingForCup: SelectDrink
    WaitingForCup --> WaitingForPayment: InsertCup
    WaitingForPayment --> PaymentConfirmed: Pay = Approved
    PaymentConfirmed --> Brewing: StartBrewing
    Brewing --> Completed: FinishBrewing
    Completed --> Ready: ResetAfterCompleted

    WaitingForDrinkSelection --> Ready: CancelOrder
    WaitingForCup --> Ready: CancelOrder
    WaitingForPayment --> Ready: CancelOrder before approval

    WaitingForPayment --> Ready: Pay = Declined, then CancelOrder
    WaitingForPayment --> Ready: Pay = Cancelled, then CancelOrder

    Ready --> ServiceMode: EnterServiceMode
    ServiceMode --> Ready: ExitServiceMode

    Ready --> Error: TriggerHardwareError
    WaitingForDrinkSelection --> Error: EmergencyStop
    WaitingForCup --> Error: EmergencyStop
    WaitingForPayment --> Error: EmergencyStop
    PaymentConfirmed --> Error: EmergencyStop
    Brewing --> Error: EmergencyStop

    Error --> Ready: RecoverFromError
    Error --> ServiceMode: EnterServiceMode
```

```mermaid
sequenceDiagram
    participant UI as Console UI
    participant Service as CoffeeMachineService
    participant Core as CoffeeMachine
    participant Terminal as IPaymentTerminal / ConsoleBankTerminal

    UI->>Service: ConfirmPayment()
    Service->>Core: TryConfirmPayment()
    Core->>Core: check state == WaitingForPayment
    Core->>Core: check selected drink, cup, resources
    Core->>Terminal: Pay(recipe.price)

    alt Approved
        Terminal-->>Core: Approved
        Core->>Core: paymentAccepted := true
        Core->>Core: state := PaymentConfirmed
        Core-->>Service: Success
        Service-->>UI: Success
    else Declined
        Terminal-->>Core: Declined
        Core->>Core: keep WaitingForPayment
        Core-->>Service: PaymentDeclined
        Service-->>UI: PaymentDeclined
        UI->>Service: CancelOrder()
        Service->>Core: TryCancelOrder()
        Core->>Core: state := Ready
        Core-->>Service: Success
        Service-->>UI: Success
    else Cancelled
        Terminal-->>Core: Cancelled
        Core->>Core: keep WaitingForPayment
        Core-->>Service: PaymentCancelled
        Service-->>UI: PaymentCancelled
        UI->>Service: CancelOrder()
        Service->>Core: TryCancelOrder()
        Core->>Core: state := Ready
        Core-->>Service: Success
        Service-->>UI: Success
    end
```
