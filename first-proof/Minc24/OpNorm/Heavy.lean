/-
Lemma 5.1 (heavy lines) and its sorted corollary.
-/
import Minc24.OpNorm.Basic

open Finset Matrix

namespace Minc24

theorem sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι) (g : ι → ℝ) :
    ∑ j ∈ C, g j = ∑ j, if j ∈ C then g j else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem heavy : HeavyStatement := by
  classical
  intro n U R C ρ γ h hR hC x
  let x1 : Fin n → ℝ := fun j => if j ∈ C then x j else 0
  let x2 : Fin n → ℝ := fun j => if j ∈ C then 0 else x j
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => if i ∉ R ∧ j ∈ C then Dmat n U i j else 0
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if i ∉ R ∧ j ∉ C then Dmat n U i j else 0
  have hX12 : ∑ j, x1 j ^ 2 + ∑ j, x2 j ^ 2 = ∑ j, x j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ C <;> simp [x1, x2, hj]
  have hX1 : 0 ≤ ∑ j, x1 j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX2 : 0 ≤ ∑ j, x2 j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hα : 0 ≤ ∑ j ∈ C, (1 + 2 * (colCost U j : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hβ : 0 ≤ (1 + 2 * (ρ : ℝ)) * (1 + 2 * (γ : ℝ)) := by positivity
  -- the block `Rᶜ × C`: Frobenius
  have hA : ∑ i, (A *ᵥ x1) i ^ 2 ≤ (∑ j ∈ C, (1 + 2 * (colCost U j : ℝ))) * ∑ j, x1 j ^ 2 := by
    refine (frobenius_bound A x1).trans (mul_le_mul_of_nonneg_right ?_ hX1)
    rw [Finset.sum_comm, sum_indicator C]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ C
    · simp only [hj, ↓reduceIte]
      rw [← Dmat_col_sq h j]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ R
      · simp [A, hi, sq_nonneg]
      · simp [A, hi, hj]
    · simp [A, hj]
  -- the block `Rᶜ × Cᶜ`: Schur test
  have hB : ∑ i, (B *ᵥ x2) i ^ 2 ≤ (1 + 2 * (ρ : ℝ)) * (1 + 2 * (γ : ℝ)) * ∑ j, x2 j ^ 2 := by
    refine schur_test B (fun _ => 1) (fun _ => 1) _ _ (fun _ => one_pos) (by positivity) ?_ ?_ x2
    · intro i
      simp only [mul_one]
      by_cases hi : i ∈ R
      · simp only [B, hi, not_true_eq_false, false_and, ite_false, abs_zero, Finset.sum_const_zero]
        positivity
      · have h1 : ∑ j, |B i j| ≤ ∑ j, |Dmat n U i j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ∈ C <;> simp [B, hi, hj]
        have h2 : (rowCost U i : ℝ) ≤ ρ := by exact_mod_cast hR i hi
        linarith [Dmat_row_abs h i]
    · intro j
      simp only [mul_one]
      by_cases hj : j ∈ C
      · simp only [B, hj, not_true_eq_false, and_false, ite_false, abs_zero, Finset.sum_const_zero]
        positivity
      · have h1 : ∑ i, |B i j| ≤ ∑ i, |Dmat n U i j| := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ R <;> simp [B, hi, hj]
        have h2 : (colCost U j : ℝ) ≤ γ := by exact_mod_cast hC j hj
        linarith [Dmat_col_abs h j]
  have hab := sum_add_sq_le (A *ᵥ x1) (B *ᵥ x2) _ _ _ _ hα hβ hX1 hX2 hA hB
  rw [hX12] at hab
  -- pointwise
  have hpt : ∀ i, (Dmat n U *ᵥ x) i ^ 2 ≤
      (if i ∈ R then (1 + 2 * (rowCost U i : ℝ)) * ∑ j, x j ^ 2 else 0)
        + ((A *ᵥ x1) i + (B *ᵥ x2) i) ^ 2 := by
    intro i
    by_cases hi : i ∈ R
    · simp only [hi, ↓reduceIte]
      rw [← Dmat_row_sq h i, mulVec_apply']
      linarith [sq_sum_mul_le (Dmat n U i) x, sq_nonneg ((A *ᵥ x1) i + (B *ᵥ x2) i)]
    · simp only [hi, ↓reduceIte, zero_add]
      apply le_of_eq
      congr 1
      rw [mulVec_apply', mulVec_apply', mulVec_apply', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ C <;> simp [A, B, x1, x2, hi, hj]
  calc ∑ i, (Dmat n U *ᵥ x) i ^ 2
      ≤ ∑ i, ((if i ∈ R then (1 + 2 * (rowCost U i : ℝ)) * ∑ j, x j ^ 2 else 0)
        + ((A *ᵥ x1) i + (B *ᵥ x2) i) ^ 2) := Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i ∈ R, (1 + 2 * (rowCost U i : ℝ))) * ∑ j, x j ^ 2
        + ∑ i, ((A *ᵥ x1) i + (B *ᵥ x2) i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← sum_indicator R, Finset.sum_mul]
    _ ≤ _ := by linarith

/-- Sorted corollary of Lemma 5.1: with `S_j = j + topSum(rowCost) j + topSum(colCost) j` and
`y_j = 1 + ρ + γ` (`ρ`, `γ` the `(j+1)`-st largest half-costs), `‖Δ‖² ≤ 2 S_j + y_j²`
and `S_{j+1} = S_j + y_j`. -/
theorem heavy_sorted {n : ℕ} {U : Matrix (Fin n) (Fin n) ℕ} (h : LineSum U (n - 1)) (j : ℕ)
    (hj : j < n) :
    ∃ ρ γ : ℕ, topSum (rowCost U) (j + 1) = topSum (rowCost U) j + ρ ∧
      topSum (colCost U) (j + 1) = topSum (colCost U) j + γ ∧
      OpBoundSq (Dmat n U)
        (2 * ((j + topSum (rowCost U) j + topSum (colCost U) j : ℕ) : ℝ)
          + ((1 + ρ + γ : ℕ) : ℝ) ^ 2) := by
  obtain ⟨R, ρ, hRc, hRs, hRle, hRt⟩ := exists_heavy_set (rowCost U) j (by simpa using hj)
  obtain ⟨C, γ, hCc, hCs, hCle, hCt⟩ := exists_heavy_set (colCost U) j (by simpa using hj)
  refine ⟨ρ, γ, hRt, hCt, (heavy n U R C ρ γ h hRle hCle).mono ?_⟩
  have e1 : ∑ i ∈ R, (1 + 2 * (rowCost U i : ℝ)) = j + 2 * (topSum (rowCost U) j : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hRs]
    simp [hRc]
  have e2 : ∑ i ∈ C, (1 + 2 * (colCost U i : ℝ)) = j + 2 * (topSum (colCost U) j : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hCs]
    simp [hCc]
  rw [e1, e2]
  push_cast
  nlinarith [sq_nonneg ((ρ : ℝ) - γ)]

end Minc24
