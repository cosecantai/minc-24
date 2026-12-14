/-
Section 7 of the structural proof (orders `n ≥ 200`): Lemma 7.1 (bounds for `τ`) and
Lemma 7.2 (a priori bounds for a competitor).
-/
import Minc24.Structural.Defs
import Minc24.Budget
import Minc24.Profile
import Minc24.Floor.Moments

open Finset Matrix

namespace Minc24
namespace Structural
namespace Large

/-- `t_d = 1/(2d) + 1/(20 d²)`. -/
noncomputable def td (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) - 1)) + 1 / (20 * ((n : ℝ) - 1) ^ 2)

theorem d_ge {n : ℕ} (hn : 200 ≤ n) : (199 : ℝ) ≤ (n : ℝ) - 1 := by
  have : (200 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem fact_bound {n : ℕ} (hn : 200 ≤ n) :
    3 / ((n + 1).factorial : ℝ) ≤ 1 / (20 * ((n : ℝ) - 1) ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 198 ≤ m := by omega
  have h1 : 60 * (m + 1) ^ 2 ≤ (m + 2 + 1).factorial := by
    have e : (m + 2 + 1).factorial = (m + 3) * ((m + 2) * ((m + 1) * m.factorial)) := by
      simp [Nat.factorial_succ]
    have hf : m ≤ m.factorial := Nat.self_le_factorial m
    rw [e]
    calc 60 * (m + 1) ^ 2 ≤ (m + 3) * ((m + 2) * ((m + 1) * m)) := by nlinarith
      _ ≤ (m + 3) * ((m + 2) * ((m + 1) * m.factorial)) := by gcongr
  have h2 : (60 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ ((m + 2 + 1).factorial : ℝ) := by exact_mod_cast h1
  have hd : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have e : (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) + 1 := by push_cast; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Lemma 7.1, first claim. -/
theorem log_tau_le {n : ℕ} (hn : 200 ≤ n) : Real.log (tau n) ≤ td n := by
  have h := tau_bound n (by omega)
  have := fact_bound hn
  unfold td
  linarith

/-- Lemma 7.1, second claim. -/
theorem tau_sub_one_le {n : ℕ} (hn : 200 ≤ n) :
    tau n - 1 ≤ 1 / (2 * ((n : ℝ) - 1)) + 1 / (2 * ((n : ℝ) - 1) ^ 2) := by
  have hd := d_ge hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set x : ℝ := 1 / ((n : ℝ) - 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 199 := by
    rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hd
  have etd : td n = x / 2 + x ^ 2 / 20 := by
    unfold td; rw [hx]; field_simp
  have eB : 1 / (2 * ((n : ℝ) - 1)) + 1 / (2 * ((n : ℝ) - 1) ^ 2) = x / 2 + x ^ 2 / 2 := by
    rw [hx]; field_simp
  rw [eB]
  have htau : tau n ≤ Real.exp (td n) :=
    (Real.log_le_iff_le_exp (tau_pos (by omega))).mp (log_tau_le hn)
  have h1 : 1 - td n ≤ Real.exp (-td n) := by
    have := Real.add_one_le_exp (-td n); linarith
  have h2 : Real.exp (td n) * Real.exp (-td n) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : Real.exp (td n) * (1 - td n) ≤ 1 := by
    calc Real.exp (td n) * (1 - td n) ≤ Real.exp (td n) * Real.exp (-td n) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := h2
  have htd1 : 0 < 1 - td n := by rw [etd]; nlinarith
  have h4 : tau n * (1 - td n) ≤ 1 := (mul_le_mul_of_nonneg_right htau htd1.le).trans h3
  have h5 : 1 ≤ (1 + (x / 2 + x ^ 2 / 2)) * (1 - td n) := by
    rw [etd]
    have : 0 ≤ x ^ 2 * (9 / 20 - x / 4 - x / 40 - x ^ 2 / 40 - x / 4 - x ^ 2 / 40) := by
      apply mul_nonneg (sq_nonneg _); nlinarith
    nlinarith
  have h6 : tau n * (1 - td n) ≤ (1 + (x / 2 + x ^ 2 / 2)) * (1 - td n) := h4.trans h5
  have := le_of_mul_le_mul_right h6 htd1
  linarith

theorem log_Rk_one_le {n : ℕ} (hn : 200 ≤ n) : Real.log (Rk n 1) ≤ td n := by
  have h := log_ellArg_le (n := n) (k := 1) (by omega) le_rfl (by omega)
  have h' := fact_bound hn
  have e : Rk n 1 = ellArg n 1 := rfl
  rw [e]
  unfold td
  simp only [Nat.cast_one, sub_self, zero_mul, zero_div, add_zero] at h
  linarith

theorem log_Rk_twenty_le {n : ℕ} (hn : 200 ≤ n) :
    Real.log (Rk n 20) ≤ td n + 171 / (2 * (((n : ℝ) - 20) * ((n : ℝ) - 19))) := by
  have h := log_ellArg_le (n := n) (k := 20) (by omega) (by norm_num) (by omega)
  have h' := fact_bound hn
  have e : Rk n 20 = ellArg n 20 := rfl
  have hd := d_ge hn
  have e2 : (((20 : ℕ) : ℝ) - 1) * (((20 : ℕ) : ℝ) - 2)
      / (4 * ((n : ℝ) - ((20 : ℕ) : ℝ)) * ((n : ℝ) - ((20 : ℕ) : ℝ) + 1))
      = 171 / (2 * (((n : ℝ) - 20) * ((n : ℝ) - 19))) := by
    have h1 : (n : ℝ) - 20 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 19 ≠ 0 := by linarith
    have h3 : (n : ℝ) - 20 + 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rw [e2] at h
  rw [e]
  unfold td
  linarith

theorem betaR_ge {n : ℕ} (hn : 200 ≤ n) : 1 / (2 * ((n : ℝ) - 1) ^ 2) ≤ betaR n := by
  have hd := d_ge hn
  unfold betaR
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- From the budget inequality `exp(β S) ≤ R_k` and `log R_k ≤ L` we get `S ≤ 2 d² L`. -/
theorem budget_sum_le {n k : ℕ} (hn : 200 ≤ n) {S L : ℝ} (hS : 0 ≤ S)
    (h : Real.exp (betaR n * S) ≤ Rk n k) (hL : Real.log (Rk n k) ≤ L) :
    S ≤ 2 * ((n : ℝ) - 1) ^ 2 * L := by
  have hd := d_ge hn
  have hpos : 0 < Rk n k := (Real.exp_pos _).trans_le h
  have h1 : betaR n * S ≤ L := ((Real.le_log_iff_exp_le hpos).mpr h).trans hL
  have h2 := mul_le_mul_of_nonneg_right (betaR_ge hn) hS
  have h3 : 1 / (2 * ((n : ℝ) - 1) ^ 2) * S ≤ L := h2.trans h1
  have hd2 : (0 : ℝ) < 2 * ((n : ℝ) - 1) ^ 2 := by positivity
  rw [one_div, inv_mul_le_iff₀ hd2] at h3
  exact h3

theorem nat_avg {n C T q : ℕ} (hn : 20 ≤ n) (h5 : C ≤ T + (n - 20) * q) (h4 : 20 * q ≤ T) :
    20 * C ≤ n * T := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 20 := ⟨n - 20, by omega⟩
  simp only [Nat.add_sub_cancel] at h5
  calc 20 * C ≤ 20 * (T + m * q) := Nat.mul_le_mul_left _ h5
    _ = 20 * T + m * (20 * q) := by ring
    _ ≤ 20 * T + m * T := by gcongr
    _ = (m + 20) * T := by ring

section Competitor

variable (hbud : BudgetExpStatement) {n : ℕ} (hn : 200 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ)
  (hU : LineSum U (n - 1)) (hper : U.permanent ≤ numDerangements n)

include hbud hn hU hper

/-- Lemma 7.2: every row has cost at most `d + 1/10`. -/
theorem two_rowCost_le (i : Fin n) : 2 * (rowCost U i : ℝ) ≤ ((n : ℝ) - 1) + 1 / 10 := by
  have hd := d_ge hn
  have h := (hbud n U {i} (by omega) hU hper (by simp; omega)).1
  rw [Finset.sum_singleton, Finset.card_singleton] at h
  have h1 := budget_sum_le hn (by positivity) h (log_Rk_one_le hn)
  have e : 2 * ((n : ℝ) - 1) ^ 2 * td n = ((n : ℝ) - 1) + 1 / 10 := by
    unfold td
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Lemma 7.2: every column has cost at most `d + 1/10`. -/
theorem two_colCost_le (j : Fin n) : 2 * (colCost U j : ℝ) ≤ ((n : ℝ) - 1) + 1 / 10 := by
  have hd := d_ge hn
  have h := (hbud n U {j} (by omega) hU hper (by simp; omega)).2
  rw [Finset.sum_singleton, Finset.card_singleton] at h
  have h1 := budget_sum_le hn (by positivity) h (log_Rk_one_le hn)
  have e : 2 * ((n : ℝ) - 1) ^ 2 * td n = ((n : ℝ) - 1) + 1 / 10 := by
    unfold td
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Lemma 7.2: every row of `B` has sum of squares at most `1/d + 11/(10 d²)`. -/
theorem row_energy_le (i : Fin n) :
    ∑ j, Bmat n U i j ^ 2 ≤ 1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2) := by
  have hd := d_ge hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := two_rowCost_le hbud hn U hU hper i
  rw [Bmat_row_energy (by omega) U hU i]
  have hq : ((n : ℝ) - 1) / n ≤ 1 := by rw [div_le_one hn0]; linarith
  have e : 1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2)
      = (1 + (((n : ℝ) - 1) + 1 / 10)) / ((n : ℝ) - 1) ^ 2 := by
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- Lemma 7.2: every column of `B` has sum of squares at most `1/d + 11/(10 d²)`. -/
theorem col_energy_le (j : Fin n) :
    ∑ i, Bmat n U i j ^ 2 ≤ 1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2) := by
  have hd := d_ge hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := two_colCost_le hbud hn U hU hper j
  rw [Bmat_col_energy (by omega) U hU j]
  have hq : ((n : ℝ) - 1) / n ≤ 1 := by rw [div_le_one hn0]; linarith
  have e : 1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2)
      = (1 + (((n : ℝ) - 1) + 1 / 10)) / ((n : ℝ) - 1) ^ 2 := by
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- The total cost `V = 2 cost U` is at most `(n/20) · 2 d² log R_20`. -/
theorem two_cost_le :
    2 * (cost U : ℝ) ≤ (n : ℝ) / 20 * (2 * ((n : ℝ) - 1) ^ 2
      * (td n + 171 / (2 * (((n : ℝ) - 20) * ((n : ℝ) - 19))))) := by
  have hd := d_ge hn
  obtain ⟨K, hK, hKs⟩ := exists_topSum_eq (rowCost U) (k := 20) (by simp; omega)
  have h := (hbud n U K (by omega) hU hper (by omega)).1
  rw [hK] at h
  have h1 := budget_sum_le hn (Finset.sum_nonneg fun i _ => by positivity) h
    (log_Rk_twenty_le hn)
  have h2 := sum_le_topSum_add (rowCost U) (k := 20) (by norm_num) (by simp; omega)
  rw [Fintype.card_fin] at h2
  have h3 : 20 * cost U ≤ n * topSum (rowCost U) 20 := by
    have h4 : 20 * (topSum (rowCost U) 20 / 20) ≤ topSum (rowCost U) 20 := Nat.mul_div_le _ _
    have h5 : cost U ≤ topSum (rowCost U) 20 + (n - 20) * (topSum (rowCost U) 20 / 20) := h2
    exact nat_avg (by omega) h5 h4
  have h6 : (20 : ℝ) * (cost U : ℝ) ≤ (n : ℝ) * (topSum (rowCost U) 20 : ℝ) := by
    exact_mod_cast h3
  have h7 : ∑ i ∈ K, 2 * (rowCost U i : ℝ) = 2 * (topSum (rowCost U) 20 : ℝ) := by
    rw [← hKs, Nat.cast_sum, Finset.mul_sum]
  rw [h7] at h1
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 20 := by positivity
  calc 2 * (cost U : ℝ) ≤ (n : ℝ) / 20 * (2 * (topSum (rowCost U) 20 : ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hn0

/-- Lemma 7.2: `r² < 1/9`. -/
theorem uOf_le_ninth : uOf n (cost U) ≤ 1 / 9 := by
  have hd := d_ge hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h := two_cost_le hbud hn U hU hper
  set x : ℝ := 1 / ((n : ℝ) - 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 199 := by
    rw [hx]; exact one_div_le_one_div_of_le (by norm_num) hd
  set y : ℝ := (n : ℝ) / (((n : ℝ) - 20) * ((n : ℝ) - 19)) with hy
  have hy1 : y ≤ 200 / (180 * 181) := by
    rw [hy, div_le_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  have e : (n : ℝ) / 20 * (2 * ((n : ℝ) - 1) ^ 2
      * (td n + 171 / (2 * (((n : ℝ) - 20) * ((n : ℝ) - 19)))))
      = ((n : ℝ) - 1) ^ 2 * ((1 + x) / 20 + (x + x ^ 2) / 200 + 171 / 20 * y) := by
    have h1 : (n : ℝ) - 20 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 19 ≠ 0 := by linarith
    unfold td
    rw [hx, hy]
    field_simp
    ring
  rw [e] at h
  have e2 : uOf n (cost U) = x + 2 * (cost U : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    unfold uOf; rw [hx]; field_simp
  rw [e2]
  have h3 : 2 * (cost U : ℝ) / ((n : ℝ) - 1) ^ 2
      ≤ (1 + x) / 20 + (x + x ^ 2) / 200 + 171 / 20 * y := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  nlinarith

end Competitor

end Large
end Structural
end Minc24
