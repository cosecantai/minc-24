/-
Basic components of the structural proof:
the budget in exponential form (Corollary 4.2), the expansion with the terms of degree `≥ 5`
in absolute value (Lemma 5.2) and the lower bounds for degrees three and four (Lemma 5.3).
-/
import Minc24.Structural.Defs
import Minc24.Budget
import Minc24.Floor
import Minc24.Profile

open Finset Matrix

namespace Minc24
namespace Structural

/-! ## The budget (Corollary 4.2) -/

theorem budgetExp (hcap : CapacityStatement) : BudgetExpStatement := by
  intro n U K hn hU hper hK
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (n : ℝ) - 1 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact this.ne'
  have col : ∀ V : Matrix (Fin n) (Fin n) ℕ, LineSum V (n - 1) →
      V.permanent ≤ numDerangements n →
      Real.exp (betaR n * ∑ j ∈ K, (2 * (colCost V j : ℝ))) ≤ Rk n K.card := by
    intro V hV hperV
    have h := colSum_le_log hcap hn V hV hperV K hK
    have hpos : 0 < ellArg n K.card := ellArg_pos hn
    have e : betaR n * ∑ j ∈ K, (2 * (colCost V j : ℝ))
        = (n : ℝ) / ((n : ℝ) - 1) ^ 3 * ((∑ j ∈ K, colCost V j : ℕ) : ℝ) := by
      unfold betaR
      push_cast
      rw [← Finset.mul_sum]
      field_simp
    rw [e]
    calc Real.exp ((n : ℝ) / ((n : ℝ) - 1) ^ 3 * ((∑ j ∈ K, colCost V j : ℕ) : ℝ))
        ≤ Real.exp (Real.log (ellArg n K.card)) := Real.exp_le_exp.mpr h
      _ = ellArg n K.card := Real.exp_log hpos
      _ = Rk n K.card := rfl
  refine ⟨?_, col U hU hper⟩
  have := col Uᵀ hU.transpose (by rw [Matrix.permanent_transpose]; exact hper)
  rwa [colCost_transpose] at this

/-! ## The expansion (Lemma 5.2) -/

theorem expansion : ExpansionStatement := by
  intro n U hn hU
  have hn2 : 2 ≤ n := by omega
  have hrow := Bmat_row_sum hn2 U hU
  have hcol := Bmat_col_sum hn2 U hU
  have hu := Bmat_energy hn2 U hU
  have hT0 := Floor.tupleSum_zero (Bmat n U)
  have hT1 := Floor.tupleSum_one (Bmat n U) hrow
  have hT2 := Floor.tupleSum_two (Bmat n U) hrow hcol
  rw [Floor.expansion n (by omega) U,
    ← Finset.sum_range_add_sum_Ico _ (show 5 ≤ n + 1 by omega)]
  have hIco : Finset.Ico 5 (n + 1) = Finset.Icc 5 n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  have htail : -∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ ∑ k ∈ Finset.Icc 5 n, aCoef n k * tupleSum k (Bmat n U) / k.factorial := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← neg_div, ← mul_neg]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_abs_le _) (Floor.aCoef_nonneg n k)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hT0, hT1, hT2,
    Floor.aCoef_zero, hu, Nat.factorial]
  push_cast
  linarith

/-! ## The terms of degree three and four (Lemma 5.3) -/

/-- Inequality (5.x): `σ₄ ≥ r⁴/8 - (5/8)(L_R + L_C) + (3/2) ∑ b⁴`. -/
theorem tupleSum_four_ge {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0)
    (hcol : ∀ j, ∑ i, B i j = 0) :
    (∑ i, ∑ j, B i j ^ 2) ^ 2 / 8
        - 5 / 8 * (∑ i, (∑ j, B i j ^ 2) ^ 2 + ∑ j, (∑ i, B i j ^ 2) ^ 2)
        + 3 / 2 * ∑ i, ∑ j, B i j ^ 4
      ≤ tupleSum 4 B / 24 := by
  have hT4 := Floor.tupleSum_four B hrow hcol
  have hp2 := Floor.sum_diag_le_sum_gram_sq B
  have hp1 : ∑ i, (∑ j, B i j ^ 2) ^ 2 ≤ ∑ j, ∑ j', (∑ i, B i j * B i j') ^ 2 := by
    rw [Floor.sum_gram_sq_comm]
    exact Floor.sum_diag_le_sum_gram_sq Bᵀ
  rw [hT4]
  linarith

/-- Every entry of `B` is at least `-1/n`. -/
theorem Bmat_ge {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    -(1 / (n : ℝ)) ≤ Bmat n U i j := by
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : (0 : ℝ) ≤ (U i j : ℝ) / ((n : ℝ) - 1) := by positivity
  unfold Bmat
  linarith

theorem floorA : FloorAStatement := by
  intro n U μ hn hU hμr hμc
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by positivity
  have hrow := Bmat_row_sum hn2 U hU
  have hcol := Bmat_col_sum hn2 U hU
  have hu := Bmat_energy hn2 U hU
  have hT3 := Floor.tupleSum_three (Bmat n U) hrow hcol
  have h4 := tupleSum_four_ge (Bmat n U) hrow hcol
  constructor
  · -- `b³ ≥ -b²/n`
    have h3 : -(∑ i, ∑ j, Bmat n U i j ^ 2) / n ≤ ∑ i, ∑ j, Bmat n U i j ^ 3 := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hb := Bmat_ge hn2 U i j
      have h0 : 0 ≤ Bmat n U i j ^ 2 * (Bmat n U i j + 1 / (n : ℝ)) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have e : Bmat n U i j ^ 2 * (Bmat n U i j + 1 / (n : ℝ))
          = Bmat n U i j ^ 3 + Bmat n U i j ^ 2 / n := by ring
      linarith
    rw [hu] at h3
    rw [hT3]
    have e : -(2 * uOf n (cost U) / (3 * n)) = 2 / 3 * (-uOf n (cost U) / n) := by
      field_simp
    rw [e]
    linarith
  · have hL1 : ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ μ * uOf n (cost U) := by
      rw [← hu, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hμr i) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hL2 : ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ μ * uOf n (cost U) := by
      rw [← hu, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hμc j) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hm4 : 0 ≤ ∑ i, ∑ j, Bmat n U i j ^ 4 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    rw [hu] at h4
    calc uOf n (cost U) * (uOf n (cost U) / 8 - 5 * μ / 4)
        = uOf n (cost U) ^ 2 / 8 - 5 / 8 * (μ * uOf n (cost U) + μ * uOf n (cost U)) := by ring
      _ ≤ uOf n (cost U) ^ 2 / 8
          - 5 / 8 * (∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 + ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2)
          + 3 / 2 * ∑ i, ∑ j, Bmat n U i j ^ 4 := by linarith
      _ ≤ _ := h4

/-- `C_3` is the old third-moment floor. -/
theorem C3_eq_M3minus {n : ℕ} (hn : 2 ≤ n) (H : ℝ) : C3 n (2 * H) = M3minus n H := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact this.ne'
  unfold C3 M3minus
  field_simp
  ring

/-- For an integer `x = m - 1 ≥ -1`: `(x³ - x)(x + 4/n) ≥ 0`. -/
theorem fourth_ge' (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ ((((m : ℝ) - 1) ^ 3 - ((m : ℝ) - 1)) * (((m : ℝ) - 1) + c)) := by
  rcases m with _ | _ | k
  · norm_num
  · norm_num
  · push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : ((k : ℝ) + 1 + 1 - 1) ^ 3 - ((k : ℝ) + 1 + 1 - 1)
        = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by ring
    rw [e]
    have : 0 ≤ (k : ℝ) + 1 + 1 - 1 + c := by linarith
    positivity

/-- `∑ b⁴ ≥ C_4`. -/
theorem C4_le {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    C4 n (2 * cost U) ≤ ∑ i, ∑ j, Bmat n U i j ^ 4 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd' : (n : ℝ) - 1 ≠ 0 := hd.ne'
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (n : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have key : ∀ i j,
      (-(1 + 6 * y ^ 2) + (4 * y + 4 * y ^ 3)) / ((n : ℝ) - 1) ^ 4 * (U i j : ℝ)
        + ((1 + 6 * y ^ 2) - (4 * y + 4 * y ^ 3) + y ^ 4) / ((n : ℝ) - 1) ^ 4
        + 2 * (1 + 6 * y ^ 2) / ((n : ℝ) - 1) ^ 4 * ((U i j).choose 2 : ℝ)
      ≤ Bmat n U i j ^ 4 := by
    intro i j
    have h := fourth_ge' (U i j) (4 * y) (by positivity)
    have e : Bmat n U i j = (((U i j : ℝ) - 1) + y) / ((n : ℝ) - 1) := by
      rw [Bmat, hy]; field_simp; ring
    rw [e, div_pow, le_div_iff₀ (pow_pos hd _), Nat.cast_choose_two]
    have e2 : ((-(1 + 6 * y ^ 2) + (4 * y + 4 * y ^ 3)) / ((n : ℝ) - 1) ^ 4 * (U i j : ℝ)
        + ((1 + 6 * y ^ 2) - (4 * y + 4 * y ^ 3) + y ^ 4) / ((n : ℝ) - 1) ^ 4
        + 2 * (1 + 6 * y ^ 2) / ((n : ℝ) - 1) ^ 4 * ((U i j : ℝ) * ((U i j : ℝ) - 1) / 2))
          * ((n : ℝ) - 1) ^ 4
        = (-(1 + 6 * y ^ 2) + (4 * y + 4 * y ^ 3)) * (U i j : ℝ)
        + ((1 + 6 * y ^ 2) - (4 * y + 4 * y ^ 3) + y ^ 4)
        + (1 + 6 * y ^ 2) * ((U i j : ℝ) * ((U i j : ℝ) - 1)) := by
      field_simp
    rw [e2]
    nlinarith [h]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j)
  rw [Floor.sum_affine (by omega) U hU, C4, hy]
  field_simp
  ring

/-- `L_R ≤ L`. -/
theorem sum_row_energy_sq_le {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) (s2 : ℝ) (hs : ∑ i, (2 * (rowCost U i : ℝ)) ^ 2 ≤ s2) :
    ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ Lq n (2 * cost U) s2 := by
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : ((cost U : ℕ) : ℝ) = ∑ i, (rowCost U i : ℝ) := by
    rw [cost_eq_sum_rowCost, Nat.cast_sum]
  have e : ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2
      = ((n : ℝ) * (((n : ℝ) - 1) / n) ^ 2 + 2 * (((n : ℝ) - 1) / n) * (2 * cost U)
          + ∑ i, (2 * (rowCost U i : ℝ)) ^ 2) / ((n : ℝ) - 1) ^ 4 := by
    have t : ∀ i, (∑ j, Bmat n U i j ^ 2) ^ 2
        = ((((n : ℝ) - 1) / n) ^ 2 + (4 * (((n : ℝ) - 1) / n)) * (rowCost U i : ℝ)
            + (2 * (rowCost U i : ℝ)) ^ 2) / ((n : ℝ) - 1) ^ 4 := by
      intro i
      rw [Bmat_row_energy hn U hU, div_pow]
      congr 1
      · ring
      · ring
    simp only [t]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    ring
  rw [e, Lq]
  exact div_le_div_of_nonneg_right (by linarith) (pow_pos hd 4).le

theorem floorB : FloorBStatement := by
  intro n U s2 hn hU hsr hsc
  have hn2 : 2 ≤ n := by omega
  have hrow := Bmat_row_sum hn2 U hU
  have hcol := Bmat_col_sum hn2 U hU
  have hu := Bmat_energy hn2 U hU
  have hT3 := Floor.tupleSum_three (Bmat n U) hrow hcol
  have h4 := tupleSum_four_ge (Bmat n U) hrow hcol
  constructor
  · have hM3 := Floor.M3_ge hn2 U hU
    rw [C3_eq_M3minus hn2, hT3]
    linarith
  · have hC4 := C4_le hn2 U hU
    have hL1 := sum_row_energy_sq_le hn2 U hU s2 hsr
    have hL2 : ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ Lq n (2 * cost U) s2 := by
      have h := sum_row_energy_sq_le hn2 Uᵀ hU.transpose s2 (by rw [rowCost_transpose]; exact hsc)
      rw [cost_transpose] at h
      exact h
    rw [hu] at h4
    linarith

end Structural
end Minc24

#print axioms Minc24.Structural.budgetExp
#print axioms Minc24.Structural.expansion
#print axioms Minc24.Structural.floorA
#print axioms Minc24.Structural.floorB
