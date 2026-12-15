/-
Section 11, Lemma 11.2 (a heavy line): if some row of `U` has cost at least `n - 1`, then
`per U > D_n`.
-/
import Mathlib
import Minc24.Capacity
import Minc24.Budget
import Minc24.Structural.Sec11.Defs

open Finset Matrix

namespace Minc24
namespace Structural
namespace Sec11

/-- `log x ≥ (x - 1/x)/2` for `0 < x ≤ 1`. -/
theorem log_ge_half_sub_inv {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (x - 1 / x) / 2 ≤ Real.log x := by
  have key := le_of_hasDerivAt_nonneg (f := fun t : ℝ => (t - 1 / t) / 2 - Real.log t)
    (f' := fun t => (1 + 1 / t ^ 2) / 2 - 1 / t) hx1 ?_ ?_
  · simp only [div_one, sub_self, zero_div, Real.log_one] at key
    linarith
  · intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / t ^ 2)) t := by
      simpa [one_div] using hasDerivAt_inv ht0
    have h2 := (((hasDerivAt_id t).sub h1).div_const 2).sub (Real.hasDerivAt_log ht0)
    refine (h2.congr_deriv ?_ : HasDerivAt (fun t : ℝ => (t - 1 / t) / 2 - Real.log t) _ t)
    field_simp
    ring
  · intro t ht
    have ht0 : 0 < t := lt_trans hx ht.1
    show 0 ≤ (1 + 1 / t ^ 2) / 2 - 1 / t
    have : (1 + 1 / t ^ 2) / 2 - 1 / t = (t - 1) ^ 2 / (2 * t ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity

/-- `(1 - b) log (1 - b) ≥ -b + b²/2` for `0 ≤ b ≤ 1`. -/
theorem phi_ge_quadratic {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : -b + b ^ 2 / 2 ≤ phi b := by
  unfold phi
  rcases hb1.eq_or_lt with rfl | h
  · norm_num
  · have hx : 0 < 1 - b := by linarith
    have h1 := log_ge_half_sub_inv hx (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hx.le
    have h3 : (1 - b) * ((1 - b - 1 / (1 - b)) / 2) = -b + b ^ 2 / 2 := by
      field_simp
      ring
    linarith

/-- The numerical comparison at the end of the proof of Lemma 11.2. -/
theorem heavy_numeric {n : ℕ} (hn : 3 ≤ n) :
    (numDerangements n : ℝ)
      < ((n : ℝ) - 1) * ((n - 1).factorial : ℝ) * Real.exp (-1 + 1 / ((n : ℝ) - 1)) := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hem : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rcases Nat.lt_or_ge n 4 with h4 | h4
  · obtain rfl : n = 3 := by omega
    have hD : numDerangements 3 = 2 := by decide
    rw [hD]
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h3 : Real.exp (1 / 2) < 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h4 : Real.exp (-1 + 1 / ((3 : ℕ) - 1 : ℝ)) = 1 / Real.exp (1 / 2) := by
      rw [one_div (Real.exp _), ← Real.exp_neg]; congr 1; norm_num
    rw [h4]
    have hf : ((3 - 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hf]
    push_cast
    rw [show ((3 : ℝ) - 1) * 2 * (1 / Real.exp (1 / 2)) = 4 / Real.exp (1 / 2) by ring,
      lt_div_iff₀ (Real.exp_pos _)]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hF : ((m + 4 - 1).factorial : ℝ) = ((m : ℝ) + 3) * ((m : ℝ) + 2) * (m + 1).factorial := by
      have : m + 4 - 1 = (m + 2) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hG : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hder := derangements_le (m + 4)
    have hfac : ((m + 4).factorial : ℝ)
        = ((m : ℝ) + 4) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * (m + 1).factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac1 : ((m + 4 + 1).factorial : ℝ) = ((m : ℝ) + 5) * ((m + 4).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < ((m + 4).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hfac1, div_le_iff₀ hpos] at hder
    have h5 : (1 / (((m : ℝ) + 5) * ((m + 4).factorial : ℝ))) * ((m + 4).factorial : ℝ)
        = 1 / ((m : ℝ) + 5) := by
      field_simp
    rw [add_mul, h5] at hder
    have hd : ((m + 4 : ℕ) : ℝ) - 1 = (m : ℝ) + 3 := by push_cast; ring
    rw [hd, hF, Real.exp_add]
    have hq := Real.quadratic_le_exp_of_nonneg (x := 1 / ((m : ℝ) + 3)) (by positivity)
    set G := ((m + 1).factorial : ℝ) with hGdef
    set E := Real.exp (-1) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE3 : 1 / 3 < E := by
      rw [hem]
      exact one_div_lt_one_div_of_lt he0 he3
    -- lower bound for the right side
    have hlow : E * (((m : ℝ) + 4) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * G) + ((m : ℝ) + 2) * G / 2)
        ≤ ((m : ℝ) + 3) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * G) * (E * Real.exp (1 / ((m : ℝ) + 3))) := by
      have h6 : ((m : ℝ) + 3) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * G)
            * (E * (1 + 1 / ((m : ℝ) + 3) + (1 / ((m : ℝ) + 3)) ^ 2 / 2))
          = E * (((m : ℝ) + 4) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * G) + ((m : ℝ) + 2) * G / 2) := by
        field_simp
        ring
      rw [← h6]
      have hc : 0 ≤ ((m : ℝ) + 3) * (((m : ℝ) + 3) * ((m : ℝ) + 2) * G) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hE0.le) hc
    have h7 : 1 / ((m : ℝ) + 5) < E * (((m : ℝ) + 2) * G / 2) := by
      have h8 : 1 / ((m : ℝ) + 5) ≤ 1 / 5 := by
        apply one_div_le_one_div_of_le <;> linarith
      have h9 : (1 : ℝ) ≤ ((m : ℝ) + 2) * G / 2 := by nlinarith
      nlinarith
    rw [hfac] at hder
    nlinarith

/-- **Lemma 11.2** (a heavy line). -/
theorem heavyLine : HeavyLineStatement := by
  intro n U i hn hU hcost
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set A : Matrix (Fin n) (Fin n) ℝ := fun i j => (U i j : ℝ) / ((n : ℝ) - 1) with hA
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => div_nonneg (Nat.cast_nonneg _) hd0.le
  have hrow : ∀ i, ∑ j, A i j = 1 := fun i => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.1 i, hdcast, div_self hd0.ne']
  have hcol : ∀ j, ∑ i, A i j = 1 := fun j => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.2 j, hdcast, div_self hd0.ne']
  have hperA : A.permanent = (U.permanent : ℝ) / ((n : ℝ) - 1) ^ n := by
    simp only [Matrix.permanent, hA]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := capacity n Aᵀ {i} (fun i j => hA0 j i) (fun i => hcol i) (fun j => hrow j)
    (by simp; omega)
  rw [Matrix.permanent_transpose, Finset.card_singleton, Finset.prod_singleton] at h
  simp only [Matrix.transpose_apply] at h
  -- entries of the row
  have hA1 : ∀ j, A i j ≤ 1 := fun j => by
    rw [← hrow i]
    exact Finset.single_le_sum (f := fun j => A i j) (fun j _ => hA0 i j) (Finset.mem_univ j)
  have hterm : ∀ j, (1 - A i j) ^ (1 - A i j) = Real.exp (phi (A i j)) := fun j => by
    apply rpow_self_eq_exp
    linarith [hA1 j]
  simp_rw [hterm] at h
  rw [← Real.exp_sum] at h
  -- the sum of the squares
  have hsq : ∑ j, (U i j : ℝ) ^ 2 = ((n : ℝ) - 1) + 2 * (rowCost U i : ℝ) := by
    have h1 : ∀ j, (U i j : ℝ) ^ 2 = (U i j : ℝ) + 2 * ((U i j).choose 2 : ℝ) := fun j => by
      rw [Nat.cast_choose_two]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hU.1 i, hdcast]
    simp [rowCost]
  have hcost' : (n : ℝ) - 1 ≤ 2 * (rowCost U i : ℝ) := by
    rw [← hdcast]; exact_mod_cast hcost
  have hsum : -1 + 1 / ((n : ℝ) - 1) ≤ ∑ j, phi (A i j) := by
    have h1 : ∑ j, (-(A i j) + (A i j) ^ 2 / 2) ≤ ∑ j, phi (A i j) :=
      Finset.sum_le_sum fun j _ => phi_ge_quadratic (hA0 i j) (hA1 j)
    have h2 : ∑ j, (-(A i j) + (A i j) ^ 2 / 2)
        = -1 + (((n : ℝ) - 1) + 2 * (rowCost U i : ℝ)) / (2 * ((n : ℝ) - 1) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hrow i, ← Finset.sum_div, ← hsq]
      simp only [hA, div_pow]
      rw [← Finset.sum_div]
      field_simp
    have h3 : 1 / ((n : ℝ) - 1)
        ≤ (((n : ℝ) - 1) + 2 * (rowCost U i : ℝ)) / (2 * ((n : ℝ) - 1) ^ 2) := by
      rw [div_le_div_iff₀ hd0 (by positivity)]
      nlinarith
    linarith
  have hexp : Real.exp (-1 + 1 / ((n : ℝ) - 1)) ≤ Real.exp (∑ j, phi (A i j)) :=
    Real.exp_le_exp.mpr hsum
  have hv : vdw (n - 1) = ((n - 1).factorial : ℝ) / ((n : ℝ) - 1) ^ (n - 1) := by
    unfold vdw; rw [hdcast]
  have hbig : ((n : ℝ) - 1) * ((n - 1).factorial : ℝ) * Real.exp (-1 + 1 / ((n : ℝ) - 1))
      ≤ (U.permanent : ℝ) := by
    have h1 : vdw (n - 1) * Real.exp (-1 + 1 / ((n : ℝ) - 1)) ≤ A.permanent :=
      le_trans (mul_le_mul_of_nonneg_left hexp (vdw_pos _).le) h
    rw [hperA, le_div_iff₀ (pow_pos hd0 n), hv] at h1
    have h2 : ((n : ℝ) - 1) ^ n = ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) - 1) := by
      rw [← pow_succ]; congr 1; omega
    rw [h2] at h1
    have h3 : (((n - 1).factorial : ℝ) / ((n : ℝ) - 1) ^ (n - 1)) * Real.exp (-1 + 1 / ((n : ℝ) - 1))
        * (((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) - 1))
        = ((n : ℝ) - 1) * ((n - 1).factorial : ℝ) * Real.exp (-1 + 1 / ((n : ℝ) - 1)) := by
      field_simp
    linarith
  have hfin := lt_of_lt_of_le (heavy_numeric hn) hbig
  exact_mod_cast hfin

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.heavyLine
