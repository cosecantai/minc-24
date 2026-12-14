/-
Lemma 6.2 (`lem:twovalues`): on the centered unit vectors of `ℝ^n`, `e_k²` is at most its largest
value on the two-valued vectors.
-/
import Minc24.Structural.TwoValue.Basic

namespace Minc24
namespace Structural

open TwoValue in
theorem twoValue : TwoValueStatement := by
  intro n k x _ _ hx1 hx2
  have hxS : x ∈ S n := ⟨hx1, hx2⟩
  obtain ⟨x0, hx0S, hmax, h3⟩ :=
    exists_extremal n k (if 0 ≤ esym k x then 1 else -1) ⟨x, hxS⟩
  obtain ⟨i, hi1, hi2, hi⟩ := two_val n k x0 hx0S h3
  refine ⟨i, hi1, hi2, ?_⟩
  rw [← hi, sq_le_sq]
  have hm := hmax x hxS
  by_cases h : 0 ≤ esym k x
  · simp only [h, ite_true, one_mul] at hm
    rw [abs_of_nonneg h]
    exact hm.trans (le_abs_self _)
  · simp only [h, ite_false] at hm
    rw [abs_of_neg (not_le.mp h)]
    exact (by linarith : -esym k x ≤ -esym k x0).trans (neg_le_abs _)

end Structural
end Minc24

#print axioms Minc24.Structural.twoValue
