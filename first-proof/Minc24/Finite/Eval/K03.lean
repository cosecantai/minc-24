/-
Kernel evaluation of the certificate checker for the orders 229 ≤ n < 290
(one `decide +kernel` per order; generated file).
-/
import Minc24.Finite.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Finite
namespace Eval

theorem c229 : checkOrder 229 = true := by decide +kernel
theorem c230 : checkOrder 230 = true := by decide +kernel
theorem c231 : checkOrder 231 = true := by decide +kernel
theorem c232 : checkOrder 232 = true := by decide +kernel
theorem c233 : checkOrder 233 = true := by decide +kernel
theorem c234 : checkOrder 234 = true := by decide +kernel
theorem c235 : checkOrder 235 = true := by decide +kernel
theorem c236 : checkOrder 236 = true := by decide +kernel
theorem c237 : checkOrder 237 = true := by decide +kernel
theorem c238 : checkOrder 238 = true := by decide +kernel
theorem c239 : checkOrder 239 = true := by decide +kernel
theorem c240 : checkOrder 240 = true := by decide +kernel
theorem c241 : checkOrder 241 = true := by decide +kernel
theorem c242 : checkOrder 242 = true := by decide +kernel
theorem c243 : checkOrder 243 = true := by decide +kernel
theorem c244 : checkOrder 244 = true := by decide +kernel
theorem c245 : checkOrder 245 = true := by decide +kernel
theorem c246 : checkOrder 246 = true := by decide +kernel
theorem c247 : checkOrder 247 = true := by decide +kernel
theorem c248 : checkOrder 248 = true := by decide +kernel
theorem c249 : checkOrder 249 = true := by decide +kernel
theorem c250 : checkOrder 250 = true := by decide +kernel
theorem c251 : checkOrder 251 = true := by decide +kernel
theorem c252 : checkOrder 252 = true := by decide +kernel
theorem c253 : checkOrder 253 = true := by decide +kernel
theorem c254 : checkOrder 254 = true := by decide +kernel
theorem c255 : checkOrder 255 = true := by decide +kernel
theorem c256 : checkOrder 256 = true := by decide +kernel
theorem c257 : checkOrder 257 = true := by decide +kernel
theorem c258 : checkOrder 258 = true := by decide +kernel
theorem c259 : checkOrder 259 = true := by decide +kernel
theorem c260 : checkOrder 260 = true := by decide +kernel
theorem c261 : checkOrder 261 = true := by decide +kernel
theorem c262 : checkOrder 262 = true := by decide +kernel
theorem c263 : checkOrder 263 = true := by decide +kernel
theorem c264 : checkOrder 264 = true := by decide +kernel
theorem c265 : checkOrder 265 = true := by decide +kernel
theorem c266 : checkOrder 266 = true := by decide +kernel
theorem c267 : checkOrder 267 = true := by decide +kernel
theorem c268 : checkOrder 268 = true := by decide +kernel
theorem c269 : checkOrder 269 = true := by decide +kernel
theorem c270 : checkOrder 270 = true := by decide +kernel
theorem c271 : checkOrder 271 = true := by decide +kernel
theorem c272 : checkOrder 272 = true := by decide +kernel
theorem c273 : checkOrder 273 = true := by decide +kernel
theorem c274 : checkOrder 274 = true := by decide +kernel
theorem c275 : checkOrder 275 = true := by decide +kernel
theorem c276 : checkOrder 276 = true := by decide +kernel
theorem c277 : checkOrder 277 = true := by decide +kernel
theorem c278 : checkOrder 278 = true := by decide +kernel
theorem c279 : checkOrder 279 = true := by decide +kernel
theorem c280 : checkOrder 280 = true := by decide +kernel
theorem c281 : checkOrder 281 = true := by decide +kernel
theorem c282 : checkOrder 282 = true := by decide +kernel
theorem c283 : checkOrder 283 = true := by decide +kernel
theorem c284 : checkOrder 284 = true := by decide +kernel
theorem c285 : checkOrder 285 = true := by decide +kernel
theorem c286 : checkOrder 286 = true := by decide +kernel
theorem c287 : checkOrder 287 = true := by decide +kernel
theorem c288 : checkOrder 288 = true := by decide +kernel
theorem c289 : checkOrder 289 = true := by decide +kernel

theorem all_229_290 (n : ℕ) (h1 : 229 ≤ n) (h2 : n < 290) : checkOrder n = true := by
  interval_cases n
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact c249
  · exact c250
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255
  · exact c256
  · exact c257
  · exact c258
  · exact c259
  · exact c260
  · exact c261
  · exact c262
  · exact c263
  · exact c264
  · exact c265
  · exact c266
  · exact c267
  · exact c268
  · exact c269
  · exact c270
  · exact c271
  · exact c272
  · exact c273
  · exact c274
  · exact c275
  · exact c276
  · exact c277
  · exact c278
  · exact c279
  · exact c280
  · exact c281
  · exact c282
  · exact c283
  · exact c284
  · exact c285
  · exact c286
  · exact c287
  · exact c288
  · exact c289

end Eval
end Finite
end Minc24
