/-
Generic tools for the operator-norm bounds of Section 5: Cauchy–Schwarz consequences
(Frobenius bound, Schur test), elementary facts about a line of `Δ = J - U`, and the
combinatorics of the `j` heaviest lines.
-/
import Minc24.Profile

open Finset Matrix

namespace Minc24

/-! ## Generic inequalities -/

section Generic
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem mulVec_apply' (M : Matrix ι κ ℝ) (x : κ → ℝ) (i : ι) :
    (M *ᵥ x) i = ∑ j, M i j * x j := rfl

/-- Cauchy–Schwarz for one row. -/
theorem sq_sum_mul_le (a x : κ → ℝ) : (∑ j, a j * x j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, x j ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Frobenius bound. -/
theorem frobenius_bound (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    ∑ i, (M *ᵥ x) i ^ 2 ≤ (∑ i, ∑ j, M i j ^ 2) * ∑ j, x j ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_apply']
  exact sq_sum_mul_le _ _

/-- The Schur test. -/
theorem schur_test (M : Matrix ι κ ℝ) (p : ι → ℝ) (q : κ → ℝ) (W1 W2 : ℝ)
    (hq : ∀ j, 0 < q j) (hW1 : 0 ≤ W1)
    (h1 : ∀ i, ∑ j, |M i j| * q j ≤ W1 * p i) (h2 : ∀ j, ∑ i, |M i j| * p i ≤ W2 * q j) :
    OpBoundSq M (W1 * W2) := by
  intro x
  have key : ∀ i, (M *ᵥ x) i ^ 2 ≤ W1 * p i * ∑ j, |M i j| * (x j ^ 2 / q j) := by
    intro i
    have hcs : (∑ j, M i j * x j) ^ 2
        ≤ (∑ j, |M i j| * q j) * ∑ j, |M i j| * (x j ^ 2 / q j) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _; exact mul_nonneg (abs_nonneg _) (hq j).le
      · intro j _; exact mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hq j).le)
      · intro j _
        have := (hq j).ne'
        rw [mul_pow, ← sq_abs (M i j)]
        apply le_of_eq
        field_simp
    have hnn : 0 ≤ ∑ j, |M i j| * (x j ^ 2 / q j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) (hq j).le)
    rw [mulVec_apply']
    exact hcs.trans (mul_le_mul_of_nonneg_right (h1 i) hnn)
  calc ∑ i, (M *ᵥ x) i ^ 2
      ≤ ∑ i, W1 * p i * ∑ j, |M i j| * (x j ^ 2 / q j) := Finset.sum_le_sum fun i _ => key i
    _ = W1 * ∑ j, (x j ^ 2 / q j) * ∑ i, |M i j| * p i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ W1 * ∑ j, (x j ^ 2 / q j) * (W2 * q j) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hW1
        exact mul_le_mul_of_nonneg_left (h2 j) (div_nonneg (sq_nonneg _) (hq j).le)
    _ = W1 * W2 * ∑ j, x j ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := (hq j).ne'
        field_simp

/-- `‖a + b‖² ≤ (A + B)(X₁ + X₂)` if `‖a‖² ≤ A X₁` and `‖b‖² ≤ B X₂`. -/
theorem sum_add_sq_le (a b : ι → ℝ) (A B X1 X2 : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hX1 : 0 ≤ X1)
    (hX2 : 0 ≤ X2) (ha : ∑ i, a i ^ 2 ≤ A * X1) (hb : ∑ i, b i ^ 2 ≤ B * X2) :
    ∑ i, (a i + b i) ^ 2 ≤ (A + B) * (X1 + X2) := by
  have hcs : (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, b i ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 : (∑ i, a i * b i) ^ 2 ≤ (A * X1) * (B * X2) :=
    hcs.trans (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hA hX1))
  have h2 : 2 * ∑ i, a i * b i ≤ A * X2 + B * X1 := by
    have h3 : (2 * ∑ i, a i * b i) ^ 2 ≤ (A * X2 + B * X1) ^ 2 := by
      nlinarith [sq_nonneg (A * X2 - B * X1)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h3 (by positivity))
  have h4 : ∑ i, (a i + b i) ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith

end Generic

/-! ## `topSum` facts (self-contained) -/

section TopSum
variable {ι : Type*} [Fintype ι]

theorem topSum_zero' (f : ι → ℕ) : topSum f 0 = 0 := by
  simp [topSum]

theorem le_topSum_one' (f : ι → ℕ) (i : ι) : f i ≤ topSum f 1 := by
  classical
  simpa using sum_le_topSum f {i}

/-- The `j` heaviest lines: a set `R` of `j` indices realising `topSum f j`, such that every
other value is at most `ρ`, the `(j+1)`-st largest value. -/
theorem exists_heavy_set (f : ι → ℕ) (j : ℕ) (hj : j < Fintype.card ι) :
    ∃ (R : Finset ι) (ρ : ℕ), R.card = j ∧ ∑ i ∈ R, f i = topSum f j ∧
      (∀ i, i ∉ R → f i ≤ ρ) ∧ topSum f (j + 1) = topSum f j + ρ := by
  classical
  have hne : ((Finset.univ : Finset ι).powersetCard j).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; exact hj.le)
  obtain ⟨R, hR, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun K => ∑ i ∈ K, f i)
  have hRc : R.card = j := (Finset.mem_powersetCard.mp hR).2
  have hRsum : ∑ i ∈ R, f i = topSum f j := hsup.symm
  have hcne : Rᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, hRc]; omega
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image Rᶜ f hcne
  have hi0R : i0 ∉ R := Finset.mem_compl.mp hi0
  refine ⟨R, f i0, hRc, hRsum, fun i hi => hmax i (Finset.mem_compl.mpr hi), ?_⟩
  apply le_antisymm
  · rw [topSum_le_iff]
    intro K hK
    have hex : ∃ k ∈ K, k ∉ R := by
      by_contra hcon
      push Not at hcon
      have : K.card ≤ R.card := Finset.card_le_card hcon
      omega
    obtain ⟨k, hkK, hkR⟩ := hex
    rw [← Finset.add_sum_erase K f hkK]
    have h1 : f k ≤ f i0 := hmax k (Finset.mem_compl.mpr hkR)
    have h2 : ∑ x ∈ K.erase k, f x ≤ topSum f j := by
      have := sum_le_topSum f (K.erase k)
      rwa [Finset.card_erase_of_mem hkK, hK, Nat.add_sub_cancel] at this
    omega
  · have := sum_le_topSum f (insert i0 R)
    rw [Finset.card_insert_of_notMem hi0R, hRc, Finset.sum_insert hi0R, hRsum] at this
    omega

end TopSum

/-! ## A line of `Δ` -/

section Line

theorem two_mul_choose_two (m : ℕ) : 2 * (m + 1).choose 2 = (m + 1) * m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right, mul_add, ih]
    ring

theorem entry_sq (m : ℕ) : (1 - (m : ℝ)) ^ 2 = (1 - (m : ℝ)) + 2 * (m.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]; ring

theorem entry_abs_le (m : ℕ) : |1 - (m : ℝ)| ≤ (1 - (m : ℝ)) + 2 * (m.choose 2 : ℝ) := by
  rw [← entry_sq]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> simp
  · have h1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    nlinarith

variable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℕ}

theorem Dmat_apply (U : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    Dmat n U i j = 1 - (U i j : ℝ) := rfl

theorem LineSum.row_nat (h : LineSum U (n - 1)) (i : Fin n) : ∑ j, U i j + 1 = n := by
  rw [h.1 i]; have := Fin.pos i; omega

theorem LineSum.col_nat (h : LineSum U (n - 1)) (j : Fin n) : ∑ i, U i j + 1 = n := by
  rw [h.2 j]; have := Fin.pos j; omega

theorem Dmat_row_sum (h : LineSum U (n - 1)) (i : Fin n) : ∑ j, Dmat n U i j = 1 := by
  have h2 : (∑ j, (U i j : ℝ)) + 1 = n := by exact_mod_cast h.row_nat i
  simp only [Dmat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  linarith

theorem Dmat_col_sum (h : LineSum U (n - 1)) (j : Fin n) : ∑ i, Dmat n U i j = 1 := by
  have h2 : (∑ i, (U i j : ℝ)) + 1 = n := by exact_mod_cast h.col_nat j
  simp only [Dmat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  linarith

theorem Dmat_row_sq (h : LineSum U (n - 1)) (i : Fin n) :
    ∑ j, Dmat n U i j ^ 2 = 1 + 2 * (rowCost U i : ℝ) := by
  have h1 := Dmat_row_sum h i
  simp only [Dmat] at h1 ⊢
  simp_rw [entry_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  simp [rowCost]

theorem Dmat_col_sq (h : LineSum U (n - 1)) (j : Fin n) :
    ∑ i, Dmat n U i j ^ 2 = 1 + 2 * (colCost U j : ℝ) := by
  have h1 := Dmat_col_sum h j
  simp only [Dmat] at h1 ⊢
  simp_rw [entry_sq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  simp [colCost]

theorem Dmat_row_abs (h : LineSum U (n - 1)) (i : Fin n) :
    ∑ j, |Dmat n U i j| ≤ 1 + 2 * (rowCost U i : ℝ) := by
  rw [← Dmat_row_sq h i]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Dmat_apply, entry_sq]
  exact entry_abs_le _

theorem Dmat_col_abs (h : LineSum U (n - 1)) (j : Fin n) :
    ∑ i, |Dmat n U i j| ≤ 1 + 2 * (colCost U j : ℝ) := by
  rw [← Dmat_col_sq h j]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Dmat_apply, entry_sq]
  exact entry_abs_le _

end Line

end Minc24
