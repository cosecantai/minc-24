/-
Lemma 8.3 (spectral bound from the costs).
-/
import Minc24.Structural.Defs
import Minc24.OpNorm.Line

open Finset Matrix

namespace Minc24
namespace Structural

/-- Row analysis for Lemma 8.3: a line `m` of `U` of half-cost `v` with `2 v ≤ M0 ≤ 6`, weighted
by `1 + 2 c_j` where `c` are the half-costs of the crossing lines. -/
theorem opCap_line {κ : Type*} [Fintype κ] (m c : κ → ℕ) (M0 O : ℕ)
    (hm : ∑ j, m j + 1 = Fintype.card κ) (hM : M0 + 1 ≤ Fintype.card κ)
    (hv : 2 * ∑ j, (m j).choose 2 ≤ M0) (hc : ∀ j, 2 * c j ≤ M0)
    (hO : ∀ b : ℕ, b ≤ M0 / 6 →
      (M0 + 1 - 3 * b) + 2 * topSum c (M0 + 1 - 3 * b) + b * (M0 + 1) ≤ O) :
    ∑ j, |1 - (m j : ℝ)| * (1 + 2 * (c j : ℝ)) ≤ (O : ℝ) := by
  obtain ⟨K, hid, _, hK2, hl⟩ := line_abs_sum m hm
  rw [hid]
  set l := ∑ j, (m j - 2) with hldef
  have hb : l ≤ M0 / 6 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have hKc : K.card ≤ M0 + 1 - 3 * l := by omega
  have h1 : ∑ j ∈ K, (1 + 2 * c j) ≤ (M0 + 1 - 3 * l) + 2 * topSum c (M0 + 1 - 3 * l) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ j ∈ K, c j ≤ topSum c (M0 + 1 - 3 * l) :=
      (sum_le_topSum c K).trans (topSum_mono c hKc (by omega))
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have h2 : ∑ j, (m j - 2) * (1 + 2 * c j) ≤ l * (M0 + 1) := by
    rw [hldef, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (by have := hc j; omega)
  have h3 := hO l hb
  have h4 : ∑ j ∈ K, (1 + 2 * c j) + ∑ j, (m j - 2) * (1 + 2 * c j) ≤ O := by omega
  have h5 : ((∑ j ∈ K, (1 + 2 * c j) + ∑ j, (m j - 2) * (1 + 2 * c j) : ℕ) : ℝ) ≤ (O : ℝ) := by
    exact_mod_cast h4
  refine le_of_eq_of_le ?_ h5
  push_cast
  rfl

theorem opCap : OpCapStatement := by
  intro n U M0 O h _ hn hr hc hOr hOc
  have key := schur_test (Dmat n U) (fun _ => (1 : ℝ)) (fun j => 1 + 2 * (colCost U j : ℝ))
    (O : ℝ) 1 (fun j => by positivity) (by positivity) ?_ ?_
  · simpa using key
  · intro i
    rw [mul_one]
    exact opCap_line (fun j => U i j) (colCost U) M0 O
      (by rw [Fintype.card_fin]; exact h.row_nat i) (by rw [Fintype.card_fin]; exact hn)
      (hr i) hc hOc
  · intro j
    simp only [mul_one, one_mul]
    exact Dmat_col_abs h j

end Structural
end Minc24

#print axioms Minc24.Structural.opCap
