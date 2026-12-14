/-
Kernel evaluation of the certificate checker for the orders 567 ≤ n < 597
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c567 : checkOrder 567 = true := by decide +kernel
theorem c568 : checkOrder 568 = true := by decide +kernel
theorem c569 : checkOrder 569 = true := by decide +kernel
theorem c570 : checkOrder 570 = true := by decide +kernel
theorem c571 : checkOrder 571 = true := by decide +kernel
theorem c572 : checkOrder 572 = true := by decide +kernel
theorem c573 : checkOrder 573 = true := by decide +kernel
theorem c574 : checkOrder 574 = true := by decide +kernel
theorem c575 : checkOrder 575 = true := by decide +kernel
theorem c576 : checkOrder 576 = true := by decide +kernel
theorem c577 : checkOrder 577 = true := by decide +kernel
theorem c578 : checkOrder 578 = true := by decide +kernel
theorem c579 : checkOrder 579 = true := by decide +kernel
theorem c580 : checkOrder 580 = true := by decide +kernel
theorem c581 : checkOrder 581 = true := by decide +kernel
theorem c582 : checkOrder 582 = true := by decide +kernel
theorem c583 : checkOrder 583 = true := by decide +kernel
theorem c584 : checkOrder 584 = true := by decide +kernel
theorem c585 : checkOrder 585 = true := by decide +kernel
theorem c586 : checkOrder 586 = true := by decide +kernel
theorem c587 : checkOrder 587 = true := by decide +kernel
theorem c588 : checkOrder 588 = true := by decide +kernel
theorem c589 : checkOrder 589 = true := by decide +kernel
theorem c590 : checkOrder 590 = true := by decide +kernel
theorem c591 : checkOrder 591 = true := by decide +kernel
theorem c592 : checkOrder 592 = true := by decide +kernel
theorem c593 : checkOrder 593 = true := by decide +kernel
theorem c594 : checkOrder 594 = true := by decide +kernel
theorem c595 : checkOrder 595 = true := by decide +kernel
theorem c596 : checkOrder 596 = true := by decide +kernel

theorem all_567_597 (n : ℕ) (h1 : 567 ≤ n) (h2 : n < 597) : checkOrder n = true := by
  interval_cases n
  · exact c567
  · exact c568
  · exact c569
  · exact c570
  · exact c571
  · exact c572
  · exact c573
  · exact c574
  · exact c575
  · exact c576
  · exact c577
  · exact c578
  · exact c579
  · exact c580
  · exact c581
  · exact c582
  · exact c583
  · exact c584
  · exact c585
  · exact c586
  · exact c587
  · exact c588
  · exact c589
  · exact c590
  · exact c591
  · exact c592
  · exact c593
  · exact c594
  · exact c595
  · exact c596

end Eval
end Finite
end Minc24
