/-
Evaluation of the certificate checker for all orders `9 ≤ n ≤ 624`, by kernel reduction
(`decide +kernel`, one order at a time, in the files `Minc24/Finite/Eval/K01.lean`, …).
No `native_decide` is used.
-/
import Minc24.Finite.Eval.K01
import Minc24.Finite.Eval.K02
import Minc24.Finite.Eval.K03
import Minc24.Finite.Eval.K04
import Minc24.Finite.Eval.K05
import Minc24.Finite.Eval.K06
import Minc24.Finite.Eval.K07
import Minc24.Finite.Eval.K08
import Minc24.Finite.Eval.K09
import Minc24.Finite.Eval.K10
import Minc24.Finite.Eval.K11
import Minc24.Finite.Eval.K12

namespace Minc24
namespace Finite

/-- The checker accepts every order `9 ≤ n ≤ 624`. -/
theorem checkAll (n : ℕ) (h9 : 9 ≤ n) (h624 : n ≤ 624) : checkOrder n = true := by
  by_cases h151 : n < 151
  · exact Eval.all_9_151 n (by omega) h151
  by_cases h229 : n < 229
  · exact Eval.all_151_229 n (by omega) h229
  by_cases h290 : n < 290
  · exact Eval.all_229_290 n (by omega) h290
  by_cases h342 : n < 342
  · exact Eval.all_290_342 n (by omega) h342
  by_cases h387 : n < 387
  · exact Eval.all_342_387 n (by omega) h387
  by_cases h429 : n < 429
  · exact Eval.all_387_429 n (by omega) h429
  by_cases h467 : n < 467
  · exact Eval.all_429_467 n (by omega) h467
  by_cases h502 : n < 502
  · exact Eval.all_467_502 n (by omega) h502
  by_cases h535 : n < 535
  · exact Eval.all_502_535 n (by omega) h535
  by_cases h567 : n < 567
  · exact Eval.all_535_567 n (by omega) h567
  by_cases h597 : n < 597
  · exact Eval.all_567_597 n (by omega) h597
  exact Eval.all_597_625 n (by omega) (by omega)

end Finite
end Minc24
