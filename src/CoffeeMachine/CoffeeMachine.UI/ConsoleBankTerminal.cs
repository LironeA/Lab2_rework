using System.Numerics;

namespace CoffeeMachine.UI;

internal sealed class ConsoleBankTerminal : Core.IPaymentTerminal
{
    public Core._IPaymentResult Pay(BigInteger amount)
    {
        while (true)
        {
            Console.WriteLine();
            Console.WriteLine($"Bank terminal: payment amount is {amount} credits.");
            Console.WriteLine("1. Approve");
            Console.WriteLine("2. Decline");
            Console.WriteLine("3. Cancel");
            Console.Write("Terminal choice: ");

            switch (Console.ReadLine()?.Trim())
            {
                case "1":
                    return Core.PaymentResult.create_Approved();
                case "2":
                    return Core.PaymentResult.create_Declined();
                case "3":
                    return Core.PaymentResult.create_Cancelled();
                default:
                    Console.WriteLine("Choose 1, 2, or 3.");
                    break;
            }
        }
    }
}
