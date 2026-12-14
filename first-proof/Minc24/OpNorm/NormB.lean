/-
`B = -QΔQ/d`: a bound for `‖Δ‖` gives one for `‖B‖`.
-/
import Minc24.OpNorm.Basic

open Finset Matrix

namespace Minc24

theorem opNormB : OpNormBStatement := by
  intro n U W hn h hDW
  obtain ⟨hW, hop⟩ := hDW
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨div_nonneg hW hd.le, ?_⟩
  intro x
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ j, x j = n * m := ⟨(∑ j, x j) / n, by field_simp⟩
  let xb : Fin n → ℝ := fun j => x j - m
  have hrow : ∀ i, ∑ j, (U i j : ℝ) = (n : ℝ) - 1 := by
    intro i
    have h2 : (∑ j, (U i j : ℝ)) + 1 = n := by exact_mod_cast h.row_nat i
    linarith
  have key : ∀ i, (Bmat n U *ᵥ x) i = -(1 / ((n : ℝ) - 1)) * (Dmat n U *ᵥ xb) i := by
    intro i
    rw [mulVec_apply', mulVec_apply']
    simp only [Bmat, Dmat, xb]
    have e1 : ∑ j, ((U i j : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) * x j
        = (1 / ((n : ℝ) - 1)) * ∑ j, (U i j : ℝ) * x j - (1 / (n : ℝ)) * ∑ j, x j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, (1 - (U i j : ℝ)) * (x j - m)
        = ∑ j, x j - ∑ j, (U i j : ℝ) * x j - n * m + m * ∑ j, (U i j : ℝ) := by
      have e3 : ∀ j, (1 - (U i j : ℝ)) * (x j - m)
          = x j - (U i j : ℝ) * x j - m + m * (U i j : ℝ) := fun j => by ring
      simp_rw [e3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e1, e2, hrow i, hm]
    field_simp
    ring
  have hxb : ∑ j, xb j ^ 2 ≤ ∑ j, x j ^ 2 := by
    have e : ∑ j, xb j ^ 2 = ∑ j, x j ^ 2 - 2 * m * ∑ j, x j + n * m ^ 2 := by
      simp only [xb, sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hm]
    nlinarith [sq_nonneg m]
  have hΔ := hop xb
  calc ∑ i, (Bmat n U *ᵥ x) i ^ 2
      = (1 / ((n : ℝ) - 1)) ^ 2 * ∑ i, (Dmat n U *ᵥ xb) i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [key i]; ring
    _ ≤ (1 / ((n : ℝ) - 1)) ^ 2 * (W ^ 2 * ∑ j, x j ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact hΔ.trans (mul_le_mul_of_nonneg_left hxb (sq_nonneg _))
    _ = (W / ((n : ℝ) - 1)) ^ 2 * ∑ j, x j ^ 2 := by ring

end Minc24
