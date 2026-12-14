/-
Kernel evaluation of the certificate checker for the orders 429 ≤ n < 467
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c429 : checkOrder 429 = true := by decide +kernel
theorem c430 : checkOrder 430 = true := by decide +kernel
theorem c431 : checkOrder 431 = true := by decide +kernel
theorem c432 : checkOrder 432 = true := by decide +kernel
theorem c433 : checkOrder 433 = true := by decide +kernel
theorem c434 : checkOrder 434 = true := by decide +kernel
theorem c435 : checkOrder 435 = true := by decide +kernel
theorem c436 : checkOrder 436 = true := by decide +kernel
theorem c437 : checkOrder 437 = true := by decide +kernel
theorem c438 : checkOrder 438 = true := by decide +kernel
theorem c439 : checkOrder 439 = true := by decide +kernel
theorem c440 : checkOrder 440 = true := by decide +kernel
theorem c441 : checkOrder 441 = true := by decide +kernel
theorem c442 : checkOrder 442 = true := by decide +kernel
theorem c443 : checkOrder 443 = true := by decide +kernel
theorem c444 : checkOrder 444 = true := by decide +kernel
theorem c445 : checkOrder 445 = true := by decide +kernel
theorem c446 : checkOrder 446 = true := by decide +kernel
theorem c447 : checkOrder 447 = true := by decide +kernel
theorem c448 : checkOrder 448 = true := by decide +kernel
theorem c449 : checkOrder 449 = true := by decide +kernel
theorem c450 : checkOrder 450 = true := by decide +kernel
theorem c451 : checkOrder 451 = true := by decide +kernel
theorem c452 : checkOrder 452 = true := by decide +kernel
theorem c453 : checkOrder 453 = true := by decide +kernel
theorem c454 : checkOrder 454 = true := by decide +kernel
theorem c455 : checkOrder 455 = true := by decide +kernel
theorem c456 : checkOrder 456 = true := by decide +kernel
theorem c457 : checkOrder 457 = true := by decide +kernel
theorem c458 : checkOrder 458 = true := by decide +kernel
theorem c459 : checkOrder 459 = true := by decide +kernel
theorem c460 : checkOrder 460 = true := by decide +kernel
theorem c461 : checkOrder 461 = true := by decide +kernel
theorem c462 : checkOrder 462 = true := by decide +kernel
theorem c463 : checkOrder 463 = true := by decide +kernel
theorem c464 : checkOrder 464 = true := by decide +kernel
theorem c465 : checkOrder 465 = true := by decide +kernel
theorem c466 : checkOrder 466 = true := by decide +kernel

theorem all_429_467 (n : ℕ) (h1 : 429 ≤ n) (h2 : n < 467) : checkOrder n = true := by
  interval_cases n
  · exact c429
  · exact c430
  · exact c431
  · exact c432
  · exact c433
  · exact c434
  · exact c435
  · exact c436
  · exact c437
  · exact c438
  · exact c439
  · exact c440
  · exact c441
  · exact c442
  · exact c443
  · exact c444
  · exact c445
  · exact c446
  · exact c447
  · exact c448
  · exact c449
  · exact c450
  · exact c451
  · exact c452
  · exact c453
  · exact c454
  · exact c455
  · exact c456
  · exact c457
  · exact c458
  · exact c459
  · exact c460
  · exact c461
  · exact c462
  · exact c463
  · exact c464
  · exact c465
  · exact c466

end Eval
end Finite
end Minc24
