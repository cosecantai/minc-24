/-
Kernel evaluation of the certificate checker for the orders 597 ≤ n < 625
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c597 : checkOrder 597 = true := by decide +kernel
theorem c598 : checkOrder 598 = true := by decide +kernel
theorem c599 : checkOrder 599 = true := by decide +kernel
theorem c600 : checkOrder 600 = true := by decide +kernel
theorem c601 : checkOrder 601 = true := by decide +kernel
theorem c602 : checkOrder 602 = true := by decide +kernel
theorem c603 : checkOrder 603 = true := by decide +kernel
theorem c604 : checkOrder 604 = true := by decide +kernel
theorem c605 : checkOrder 605 = true := by decide +kernel
theorem c606 : checkOrder 606 = true := by decide +kernel
theorem c607 : checkOrder 607 = true := by decide +kernel
theorem c608 : checkOrder 608 = true := by decide +kernel
theorem c609 : checkOrder 609 = true := by decide +kernel
theorem c610 : checkOrder 610 = true := by decide +kernel
theorem c611 : checkOrder 611 = true := by decide +kernel
theorem c612 : checkOrder 612 = true := by decide +kernel
theorem c613 : checkOrder 613 = true := by decide +kernel
theorem c614 : checkOrder 614 = true := by decide +kernel
theorem c615 : checkOrder 615 = true := by decide +kernel
theorem c616 : checkOrder 616 = true := by decide +kernel
theorem c617 : checkOrder 617 = true := by decide +kernel
theorem c618 : checkOrder 618 = true := by decide +kernel
theorem c619 : checkOrder 619 = true := by decide +kernel
theorem c620 : checkOrder 620 = true := by decide +kernel
theorem c621 : checkOrder 621 = true := by decide +kernel
theorem c622 : checkOrder 622 = true := by decide +kernel
theorem c623 : checkOrder 623 = true := by decide +kernel
theorem c624 : checkOrder 624 = true := by decide +kernel

theorem all_597_625 (n : ℕ) (h1 : 597 ≤ n) (h2 : n < 625) : checkOrder n = true := by
  interval_cases n
  · exact c597
  · exact c598
  · exact c599
  · exact c600
  · exact c601
  · exact c602
  · exact c603
  · exact c604
  · exact c605
  · exact c606
  · exact c607
  · exact c608
  · exact c609
  · exact c610
  · exact c611
  · exact c612
  · exact c613
  · exact c614
  · exact c615
  · exact c616
  · exact c617
  · exact c618
  · exact c619
  · exact c620
  · exact c621
  · exact c622
  · exact c623
  · exact c624

end Eval
end Finite
end Minc24
