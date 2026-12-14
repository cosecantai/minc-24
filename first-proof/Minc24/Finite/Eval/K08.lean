/-
Kernel evaluation of the certificate checker for the orders 467 ≤ n < 502
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c467 : checkOrder 467 = true := by decide +kernel
theorem c468 : checkOrder 468 = true := by decide +kernel
theorem c469 : checkOrder 469 = true := by decide +kernel
theorem c470 : checkOrder 470 = true := by decide +kernel
theorem c471 : checkOrder 471 = true := by decide +kernel
theorem c472 : checkOrder 472 = true := by decide +kernel
theorem c473 : checkOrder 473 = true := by decide +kernel
theorem c474 : checkOrder 474 = true := by decide +kernel
theorem c475 : checkOrder 475 = true := by decide +kernel
theorem c476 : checkOrder 476 = true := by decide +kernel
theorem c477 : checkOrder 477 = true := by decide +kernel
theorem c478 : checkOrder 478 = true := by decide +kernel
theorem c479 : checkOrder 479 = true := by decide +kernel
theorem c480 : checkOrder 480 = true := by decide +kernel
theorem c481 : checkOrder 481 = true := by decide +kernel
theorem c482 : checkOrder 482 = true := by decide +kernel
theorem c483 : checkOrder 483 = true := by decide +kernel
theorem c484 : checkOrder 484 = true := by decide +kernel
theorem c485 : checkOrder 485 = true := by decide +kernel
theorem c486 : checkOrder 486 = true := by decide +kernel
theorem c487 : checkOrder 487 = true := by decide +kernel
theorem c488 : checkOrder 488 = true := by decide +kernel
theorem c489 : checkOrder 489 = true := by decide +kernel
theorem c490 : checkOrder 490 = true := by decide +kernel
theorem c491 : checkOrder 491 = true := by decide +kernel
theorem c492 : checkOrder 492 = true := by decide +kernel
theorem c493 : checkOrder 493 = true := by decide +kernel
theorem c494 : checkOrder 494 = true := by decide +kernel
theorem c495 : checkOrder 495 = true := by decide +kernel
theorem c496 : checkOrder 496 = true := by decide +kernel
theorem c497 : checkOrder 497 = true := by decide +kernel
theorem c498 : checkOrder 498 = true := by decide +kernel
theorem c499 : checkOrder 499 = true := by decide +kernel
theorem c500 : checkOrder 500 = true := by decide +kernel
theorem c501 : checkOrder 501 = true := by decide +kernel

theorem all_467_502 (n : ℕ) (h1 : 467 ≤ n) (h2 : n < 502) : checkOrder n = true := by
  interval_cases n
  · exact c467
  · exact c468
  · exact c469
  · exact c470
  · exact c471
  · exact c472
  · exact c473
  · exact c474
  · exact c475
  · exact c476
  · exact c477
  · exact c478
  · exact c479
  · exact c480
  · exact c481
  · exact c482
  · exact c483
  · exact c484
  · exact c485
  · exact c486
  · exact c487
  · exact c488
  · exact c489
  · exact c490
  · exact c491
  · exact c492
  · exact c493
  · exact c494
  · exact c495
  · exact c496
  · exact c497
  · exact c498
  · exact c499
  · exact c500
  · exact c501

end Eval
end Finite
end Minc24
