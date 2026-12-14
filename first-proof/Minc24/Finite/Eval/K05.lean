/-
Kernel evaluation of the certificate checker for the orders 342 ≤ n < 387
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c342 : checkOrder 342 = true := by decide +kernel
theorem c343 : checkOrder 343 = true := by decide +kernel
theorem c344 : checkOrder 344 = true := by decide +kernel
theorem c345 : checkOrder 345 = true := by decide +kernel
theorem c346 : checkOrder 346 = true := by decide +kernel
theorem c347 : checkOrder 347 = true := by decide +kernel
theorem c348 : checkOrder 348 = true := by decide +kernel
theorem c349 : checkOrder 349 = true := by decide +kernel
theorem c350 : checkOrder 350 = true := by decide +kernel
theorem c351 : checkOrder 351 = true := by decide +kernel
theorem c352 : checkOrder 352 = true := by decide +kernel
theorem c353 : checkOrder 353 = true := by decide +kernel
theorem c354 : checkOrder 354 = true := by decide +kernel
theorem c355 : checkOrder 355 = true := by decide +kernel
theorem c356 : checkOrder 356 = true := by decide +kernel
theorem c357 : checkOrder 357 = true := by decide +kernel
theorem c358 : checkOrder 358 = true := by decide +kernel
theorem c359 : checkOrder 359 = true := by decide +kernel
theorem c360 : checkOrder 360 = true := by decide +kernel
theorem c361 : checkOrder 361 = true := by decide +kernel
theorem c362 : checkOrder 362 = true := by decide +kernel
theorem c363 : checkOrder 363 = true := by decide +kernel
theorem c364 : checkOrder 364 = true := by decide +kernel
theorem c365 : checkOrder 365 = true := by decide +kernel
theorem c366 : checkOrder 366 = true := by decide +kernel
theorem c367 : checkOrder 367 = true := by decide +kernel
theorem c368 : checkOrder 368 = true := by decide +kernel
theorem c369 : checkOrder 369 = true := by decide +kernel
theorem c370 : checkOrder 370 = true := by decide +kernel
theorem c371 : checkOrder 371 = true := by decide +kernel
theorem c372 : checkOrder 372 = true := by decide +kernel
theorem c373 : checkOrder 373 = true := by decide +kernel
theorem c374 : checkOrder 374 = true := by decide +kernel
theorem c375 : checkOrder 375 = true := by decide +kernel
theorem c376 : checkOrder 376 = true := by decide +kernel
theorem c377 : checkOrder 377 = true := by decide +kernel
theorem c378 : checkOrder 378 = true := by decide +kernel
theorem c379 : checkOrder 379 = true := by decide +kernel
theorem c380 : checkOrder 380 = true := by decide +kernel
theorem c381 : checkOrder 381 = true := by decide +kernel
theorem c382 : checkOrder 382 = true := by decide +kernel
theorem c383 : checkOrder 383 = true := by decide +kernel
theorem c384 : checkOrder 384 = true := by decide +kernel
theorem c385 : checkOrder 385 = true := by decide +kernel
theorem c386 : checkOrder 386 = true := by decide +kernel

theorem all_342_387 (n : ℕ) (h1 : 342 ≤ n) (h2 : n < 387) : checkOrder n = true := by
  interval_cases n
  · exact c342
  · exact c343
  · exact c344
  · exact c345
  · exact c346
  · exact c347
  · exact c348
  · exact c349
  · exact c350
  · exact c351
  · exact c352
  · exact c353
  · exact c354
  · exact c355
  · exact c356
  · exact c357
  · exact c358
  · exact c359
  · exact c360
  · exact c361
  · exact c362
  · exact c363
  · exact c364
  · exact c365
  · exact c366
  · exact c367
  · exact c368
  · exact c369
  · exact c370
  · exact c371
  · exact c372
  · exact c373
  · exact c374
  · exact c375
  · exact c376
  · exact c377
  · exact c378
  · exact c379
  · exact c380
  · exact c381
  · exact c382
  · exact c383
  · exact c384
  · exact c385
  · exact c386

end Eval
end Finite
end Minc24
