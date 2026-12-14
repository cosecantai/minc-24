/-
Kernel evaluation of the certificate checker for the orders 502 ≤ n < 535
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c502 : checkOrder 502 = true := by decide +kernel
theorem c503 : checkOrder 503 = true := by decide +kernel
theorem c504 : checkOrder 504 = true := by decide +kernel
theorem c505 : checkOrder 505 = true := by decide +kernel
theorem c506 : checkOrder 506 = true := by decide +kernel
theorem c507 : checkOrder 507 = true := by decide +kernel
theorem c508 : checkOrder 508 = true := by decide +kernel
theorem c509 : checkOrder 509 = true := by decide +kernel
theorem c510 : checkOrder 510 = true := by decide +kernel
theorem c511 : checkOrder 511 = true := by decide +kernel
theorem c512 : checkOrder 512 = true := by decide +kernel
theorem c513 : checkOrder 513 = true := by decide +kernel
theorem c514 : checkOrder 514 = true := by decide +kernel
theorem c515 : checkOrder 515 = true := by decide +kernel
theorem c516 : checkOrder 516 = true := by decide +kernel
theorem c517 : checkOrder 517 = true := by decide +kernel
theorem c518 : checkOrder 518 = true := by decide +kernel
theorem c519 : checkOrder 519 = true := by decide +kernel
theorem c520 : checkOrder 520 = true := by decide +kernel
theorem c521 : checkOrder 521 = true := by decide +kernel
theorem c522 : checkOrder 522 = true := by decide +kernel
theorem c523 : checkOrder 523 = true := by decide +kernel
theorem c524 : checkOrder 524 = true := by decide +kernel
theorem c525 : checkOrder 525 = true := by decide +kernel
theorem c526 : checkOrder 526 = true := by decide +kernel
theorem c527 : checkOrder 527 = true := by decide +kernel
theorem c528 : checkOrder 528 = true := by decide +kernel
theorem c529 : checkOrder 529 = true := by decide +kernel
theorem c530 : checkOrder 530 = true := by decide +kernel
theorem c531 : checkOrder 531 = true := by decide +kernel
theorem c532 : checkOrder 532 = true := by decide +kernel
theorem c533 : checkOrder 533 = true := by decide +kernel
theorem c534 : checkOrder 534 = true := by decide +kernel

theorem all_502_535 (n : ℕ) (h1 : 502 ≤ n) (h2 : n < 535) : checkOrder n = true := by
  interval_cases n
  · exact c502
  · exact c503
  · exact c504
  · exact c505
  · exact c506
  · exact c507
  · exact c508
  · exact c509
  · exact c510
  · exact c511
  · exact c512
  · exact c513
  · exact c514
  · exact c515
  · exact c516
  · exact c517
  · exact c518
  · exact c519
  · exact c520
  · exact c521
  · exact c522
  · exact c523
  · exact c524
  · exact c525
  · exact c526
  · exact c527
  · exact c528
  · exact c529
  · exact c530
  · exact c531
  · exact c532
  · exact c533
  · exact c534

end Eval
end Finite
end Minc24
