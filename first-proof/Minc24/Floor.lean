/-
Section 6 of the paper: the centered expansion and the terms of degree at most four
(Proposition 6.4, "the floor").

* `Minc24/Floor/Expansion.lean`: `per (B + cJ) = ∑_k c^(n-k) (n-k)! σ_k(B)` (equation (6.1));
* `Minc24/Floor/LowDegree.lean`: `σ_k(B)` for `k ≤ 4` when `B` has zero line sums (Lemma 6.1);
* `Minc24/Floor/Moments.lean`: line sums, energies and moment floors of `B = U/d - J/n`
  (Lemma 6.3);
* this file: the assembly.
-/
import Minc24.Floor.Expansion
import Minc24.Floor.LowDegree
import Minc24.Floor.Moments

open Finset Matrix

namespace Minc24

namespace Floor

theorem aCoef_nonneg (n k : ℕ) : 0 ≤ aCoef n k := by
  unfold aCoef; positivity

theorem aCoef_zero (n : ℕ) : aCoef n 0 = 1 := by
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [aCoef, this]

theorem uOf_pos {n : ℕ} (hn : 2 ≤ n) (H : ℕ) : 0 < uOf n H := by
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold uOf
  have : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  positivity

/-- `u F(H,q)` without the division by `u`. -/
theorem mul_Ffloor {n : ℕ} (hn : 2 ≤ n) (H : ℕ) (q : ℝ) :
    uOf n H * Ffloor n H q = uOf n H * aCoef n 2 / 2 - (tau n - 1)
      + 2 * aCoef n 3 * M3minus n H / 3
      + aCoef n 4 * (uOf n H ^ 2 / 8 - 5 * q * uOf n H / 4 + 3 * M4minus n H / 2) := by
  have hu : uOf n H ≠ 0 := (uOf_pos hn H).ne'
  unfold Ffloor
  field_simp

end Floor

open Floor in
/-- Proposition 6.4 (the floor). -/
theorem floor : FloorStatement := by
  intro n U q hn hU hq1 hq2
  have hn2 : 2 ≤ n := by omega
  have hrow := Bmat_row_sum hn2 U hU
  have hcol := Bmat_col_sum hn2 U hU
  have hu := Bmat_energy hn2 U hU
  have hupos := uOf_pos hn2 (cost U)
  have hM3 := M3_ge hn2 U hU
  have hM4 := M4_ge hn2 U hU
  have hT0 := tupleSum_zero (Bmat n U)
  have hT1 := tupleSum_one (Bmat n U) hrow
  have hT2 := tupleSum_two (Bmat n U) hrow hcol
  have hT3 := tupleSum_three (Bmat n U) hrow hcol
  have hT4 := tupleSum_four (Bmat n U) hrow hcol
  have hp2 := sum_diag_le_sum_gram_sq (Bmat n U)
  have hp1 : ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2
      ≤ ∑ j, ∑ j', (∑ i, Bmat n U i j * Bmat n U i j') ^ 2 := by
    rw [sum_gram_sq_comm]
    exact sum_diag_le_sum_gram_sq (Bmat n U)ᵀ
  rw [mul_Ffloor hn2, expansion n (by omega) U, ← Finset.sum_range_add_sum_Ico _ (show 5 ≤ n + 1 by omega)]
  have hIco : Finset.Ico 5 (n + 1) = Finset.Icc 5 n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]
  have htail : -∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ ∑ k ∈ Finset.Icc 5 n, aCoef n k * tupleSum k (Bmat n U) / k.factorial := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← neg_div, ← mul_neg]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_abs_le _) (aCoef_nonneg n k)) (by positivity)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hT0, hT1, hT2, hT3, hT4,
    aCoef_zero, hu, Nat.factorial]
  -- abbreviations
  generalize uOf n (cost U) = u at *
  generalize ∑ i, ∑ j, Bmat n U i j ^ 3 = m3 at *
  generalize ∑ i, ∑ j, Bmat n U i j ^ 4 = m4 at *
  generalize ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 = L1 at *
  generalize ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 = L2 at *
  generalize ∑ j, ∑ j', (∑ i, Bmat n U i j * Bmat n U i j') ^ 2 = p at *
  generalize M3minus n (cost U) = m3' at *
  generalize M4minus n (cost U) = m4' at *
  have a3 := aCoef_nonneg n 3
  have a4 := aCoef_nonneg n 4
  have f3 := mul_nonneg a3 (sub_nonneg.mpr hM3)
  have f4 := mul_nonneg a4 (sub_nonneg.mpr hM4)
  have f5 := mul_nonneg a4 (sub_nonneg.mpr hp1)
  have f6 := mul_nonneg a4 (sub_nonneg.mpr hp2)
  have f7 := mul_nonneg a4 (sub_nonneg.mpr hq1)
  have f8 := mul_nonneg a4 (sub_nonneg.mpr hq2)
  push_cast
  linarith

end Minc24

#print axioms Minc24.floor
#print axioms Minc24.Bmat_row_sum
#print axioms Minc24.Bmat_col_sum
#print axioms Minc24.Bmat_row_energy
#print axioms Minc24.Bmat_col_energy
#print axioms Minc24.Bmat_energy
