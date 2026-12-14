/-
Kernel evaluation of the certificate checker for the orders 535 ≤ n < 567
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c535 : checkOrder 535 = true := by decide +kernel
theorem c536 : checkOrder 536 = true := by decide +kernel
theorem c537 : checkOrder 537 = true := by decide +kernel
theorem c538 : checkOrder 538 = true := by decide +kernel
theorem c539 : checkOrder 539 = true := by decide +kernel
theorem c540 : checkOrder 540 = true := by decide +kernel
theorem c541 : checkOrder 541 = true := by decide +kernel
theorem c542 : checkOrder 542 = true := by decide +kernel
theorem c543 : checkOrder 543 = true := by decide +kernel
theorem c544 : checkOrder 544 = true := by decide +kernel
theorem c545 : checkOrder 545 = true := by decide +kernel
theorem c546 : checkOrder 546 = true := by decide +kernel
theorem c547 : checkOrder 547 = true := by decide +kernel
theorem c548 : checkOrder 548 = true := by decide +kernel
theorem c549 : checkOrder 549 = true := by decide +kernel
theorem c550 : checkOrder 550 = true := by decide +kernel
theorem c551 : checkOrder 551 = true := by decide +kernel
theorem c552 : checkOrder 552 = true := by decide +kernel
theorem c553 : checkOrder 553 = true := by decide +kernel
theorem c554 : checkOrder 554 = true := by decide +kernel
theorem c555 : checkOrder 555 = true := by decide +kernel
theorem c556 : checkOrder 556 = true := by decide +kernel
theorem c557 : checkOrder 557 = true := by decide +kernel
theorem c558 : checkOrder 558 = true := by decide +kernel
theorem c559 : checkOrder 559 = true := by decide +kernel
theorem c560 : checkOrder 560 = true := by decide +kernel
theorem c561 : checkOrder 561 = true := by decide +kernel
theorem c562 : checkOrder 562 = true := by decide +kernel
theorem c563 : checkOrder 563 = true := by decide +kernel
theorem c564 : checkOrder 564 = true := by decide +kernel
theorem c565 : checkOrder 565 = true := by decide +kernel
theorem c566 : checkOrder 566 = true := by decide +kernel

theorem all_535_567 (n : ℕ) (h1 : 535 ≤ n) (h2 : n < 567) : checkOrder n = true := by
  interval_cases n
  · exact c535
  · exact c536
  · exact c537
  · exact c538
  · exact c539
  · exact c540
  · exact c541
  · exact c542
  · exact c543
  · exact c544
  · exact c545
  · exact c546
  · exact c547
  · exact c548
  · exact c549
  · exact c550
  · exact c551
  · exact c552
  · exact c553
  · exact c554
  · exact c555
  · exact c556
  · exact c557
  · exact c558
  · exact c559
  · exact c560
  · exact c561
  · exact c562
  · exact c563
  · exact c564
  · exact c565
  · exact c566

end Eval
end Finite
end Minc24
