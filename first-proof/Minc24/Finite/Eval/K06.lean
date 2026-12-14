/-
Kernel evaluation of the certificate checker for the orders 387 ≤ n < 429
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c387 : checkOrder 387 = true := by decide +kernel
theorem c388 : checkOrder 388 = true := by decide +kernel
theorem c389 : checkOrder 389 = true := by decide +kernel
theorem c390 : checkOrder 390 = true := by decide +kernel
theorem c391 : checkOrder 391 = true := by decide +kernel
theorem c392 : checkOrder 392 = true := by decide +kernel
theorem c393 : checkOrder 393 = true := by decide +kernel
theorem c394 : checkOrder 394 = true := by decide +kernel
theorem c395 : checkOrder 395 = true := by decide +kernel
theorem c396 : checkOrder 396 = true := by decide +kernel
theorem c397 : checkOrder 397 = true := by decide +kernel
theorem c398 : checkOrder 398 = true := by decide +kernel
theorem c399 : checkOrder 399 = true := by decide +kernel
theorem c400 : checkOrder 400 = true := by decide +kernel
theorem c401 : checkOrder 401 = true := by decide +kernel
theorem c402 : checkOrder 402 = true := by decide +kernel
theorem c403 : checkOrder 403 = true := by decide +kernel
theorem c404 : checkOrder 404 = true := by decide +kernel
theorem c405 : checkOrder 405 = true := by decide +kernel
theorem c406 : checkOrder 406 = true := by decide +kernel
theorem c407 : checkOrder 407 = true := by decide +kernel
theorem c408 : checkOrder 408 = true := by decide +kernel
theorem c409 : checkOrder 409 = true := by decide +kernel
theorem c410 : checkOrder 410 = true := by decide +kernel
theorem c411 : checkOrder 411 = true := by decide +kernel
theorem c412 : checkOrder 412 = true := by decide +kernel
theorem c413 : checkOrder 413 = true := by decide +kernel
theorem c414 : checkOrder 414 = true := by decide +kernel
theorem c415 : checkOrder 415 = true := by decide +kernel
theorem c416 : checkOrder 416 = true := by decide +kernel
theorem c417 : checkOrder 417 = true := by decide +kernel
theorem c418 : checkOrder 418 = true := by decide +kernel
theorem c419 : checkOrder 419 = true := by decide +kernel
theorem c420 : checkOrder 420 = true := by decide +kernel
theorem c421 : checkOrder 421 = true := by decide +kernel
theorem c422 : checkOrder 422 = true := by decide +kernel
theorem c423 : checkOrder 423 = true := by decide +kernel
theorem c424 : checkOrder 424 = true := by decide +kernel
theorem c425 : checkOrder 425 = true := by decide +kernel
theorem c426 : checkOrder 426 = true := by decide +kernel
theorem c427 : checkOrder 427 = true := by decide +kernel
theorem c428 : checkOrder 428 = true := by decide +kernel

theorem all_387_429 (n : ℕ) (h1 : 387 ≤ n) (h2 : n < 429) : checkOrder n = true := by
  interval_cases n
  · exact c387
  · exact c388
  · exact c389
  · exact c390
  · exact c391
  · exact c392
  · exact c393
  · exact c394
  · exact c395
  · exact c396
  · exact c397
  · exact c398
  · exact c399
  · exact c400
  · exact c401
  · exact c402
  · exact c403
  · exact c404
  · exact c405
  · exact c406
  · exact c407
  · exact c408
  · exact c409
  · exact c410
  · exact c411
  · exact c412
  · exact c413
  · exact c414
  · exact c415
  · exact c416
  · exact c417
  · exact c418
  · exact c419
  · exact c420
  · exact c421
  · exact c422
  · exact c423
  · exact c424
  · exact c425
  · exact c426
  · exact c427
  · exact c428

end Eval
end Finite
end Minc24
