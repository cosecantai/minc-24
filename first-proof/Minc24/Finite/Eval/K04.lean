/-
Kernel evaluation of the certificate checker for the orders 290 ≤ n < 342
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c290 : checkOrder 290 = true := by decide +kernel
theorem c291 : checkOrder 291 = true := by decide +kernel
theorem c292 : checkOrder 292 = true := by decide +kernel
theorem c293 : checkOrder 293 = true := by decide +kernel
theorem c294 : checkOrder 294 = true := by decide +kernel
theorem c295 : checkOrder 295 = true := by decide +kernel
theorem c296 : checkOrder 296 = true := by decide +kernel
theorem c297 : checkOrder 297 = true := by decide +kernel
theorem c298 : checkOrder 298 = true := by decide +kernel
theorem c299 : checkOrder 299 = true := by decide +kernel
theorem c300 : checkOrder 300 = true := by decide +kernel
theorem c301 : checkOrder 301 = true := by decide +kernel
theorem c302 : checkOrder 302 = true := by decide +kernel
theorem c303 : checkOrder 303 = true := by decide +kernel
theorem c304 : checkOrder 304 = true := by decide +kernel
theorem c305 : checkOrder 305 = true := by decide +kernel
theorem c306 : checkOrder 306 = true := by decide +kernel
theorem c307 : checkOrder 307 = true := by decide +kernel
theorem c308 : checkOrder 308 = true := by decide +kernel
theorem c309 : checkOrder 309 = true := by decide +kernel
theorem c310 : checkOrder 310 = true := by decide +kernel
theorem c311 : checkOrder 311 = true := by decide +kernel
theorem c312 : checkOrder 312 = true := by decide +kernel
theorem c313 : checkOrder 313 = true := by decide +kernel
theorem c314 : checkOrder 314 = true := by decide +kernel
theorem c315 : checkOrder 315 = true := by decide +kernel
theorem c316 : checkOrder 316 = true := by decide +kernel
theorem c317 : checkOrder 317 = true := by decide +kernel
theorem c318 : checkOrder 318 = true := by decide +kernel
theorem c319 : checkOrder 319 = true := by decide +kernel
theorem c320 : checkOrder 320 = true := by decide +kernel
theorem c321 : checkOrder 321 = true := by decide +kernel
theorem c322 : checkOrder 322 = true := by decide +kernel
theorem c323 : checkOrder 323 = true := by decide +kernel
theorem c324 : checkOrder 324 = true := by decide +kernel
theorem c325 : checkOrder 325 = true := by decide +kernel
theorem c326 : checkOrder 326 = true := by decide +kernel
theorem c327 : checkOrder 327 = true := by decide +kernel
theorem c328 : checkOrder 328 = true := by decide +kernel
theorem c329 : checkOrder 329 = true := by decide +kernel
theorem c330 : checkOrder 330 = true := by decide +kernel
theorem c331 : checkOrder 331 = true := by decide +kernel
theorem c332 : checkOrder 332 = true := by decide +kernel
theorem c333 : checkOrder 333 = true := by decide +kernel
theorem c334 : checkOrder 334 = true := by decide +kernel
theorem c335 : checkOrder 335 = true := by decide +kernel
theorem c336 : checkOrder 336 = true := by decide +kernel
theorem c337 : checkOrder 337 = true := by decide +kernel
theorem c338 : checkOrder 338 = true := by decide +kernel
theorem c339 : checkOrder 339 = true := by decide +kernel
theorem c340 : checkOrder 340 = true := by decide +kernel
theorem c341 : checkOrder 341 = true := by decide +kernel

theorem all_290_342 (n : ℕ) (h1 : 290 ≤ n) (h2 : n < 342) : checkOrder n = true := by
  interval_cases n
  · exact c290
  · exact c291
  · exact c292
  · exact c293
  · exact c294
  · exact c295
  · exact c296
  · exact c297
  · exact c298
  · exact c299
  · exact c300
  · exact c301
  · exact c302
  · exact c303
  · exact c304
  · exact c305
  · exact c306
  · exact c307
  · exact c308
  · exact c309
  · exact c310
  · exact c311
  · exact c312
  · exact c313
  · exact c314
  · exact c315
  · exact c316
  · exact c317
  · exact c318
  · exact c319
  · exact c320
  · exact c321
  · exact c322
  · exact c323
  · exact c324
  · exact c325
  · exact c326
  · exact c327
  · exact c328
  · exact c329
  · exact c330
  · exact c331
  · exact c332
  · exact c333
  · exact c334
  · exact c335
  · exact c336
  · exact c337
  · exact c338
  · exact c339
  · exact c340
  · exact c341

end Eval
end Finite
end Minc24
