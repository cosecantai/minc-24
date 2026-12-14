/-
Section 8 of the paper: the exact certificate for the orders `9 ≤ n ≤ 624`.

* `Minc24/Finite/Checker.lean`: the computable checker `checkOrder` (the procedure of
  Section 8 of the paper).
* `Minc24/Finite/Mono.lean`, `TailEval.lean`, `Sides.lean`, `OpBounds.lean`, `Sound.lean`:
  soundness, `checkOrder n = true → StrictOn n` for `n ≥ 9`.
* `Minc24/Finite/Eval.lean` (and `Minc24/Finite/Eval/K*.lean`): `checkOrder n = true` for
  `9 ≤ n ≤ 624`, by kernel reduction.
-/
import Minc24.Finite.Sound
import Minc24.Finite.Eval

namespace Minc24

/-- **Proposition 8.2.** The strict theorem holds for `9 ≤ n ≤ 624`. -/
theorem finite (hcore : CoreStatement) (hB : OpNormBStatement) (hrec : RecursionStatement)
    (hw : WeightedStatement) (ht : TypesStatement) (hbud : BudgetStatement) : FiniteStatement :=
  fun n h9 h624 =>
    Finite.checkOrder_sound hcore hB hrec hw ht hbud n h9 (Finite.checkAll n h9 h624)

end Minc24

#print axioms Minc24.finite
