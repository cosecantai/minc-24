/-
The logarithmic bound for `R_k` (used in Lemma 7.2 of the paper):
`log (T / (v_{n-k} g(d)^k)) ≤ 1/(2d) + 3/(n+1)! + (k-1)(k-2)/(4(n-k)(n-k+1))`,
including `log τ ≤ 1/(2d) + 3/(n+1)!`.
-/
import Minc24.Budget.Entropy

open Set Finset

namespace Minc24

/-! ### `v_m = ∏ g(j)` -/

theorem vdw_pos (m : ℕ) : 0 < vdw m := by
  unfold vdw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity

theorem vdw_succ (m : ℕ) : vdw (m + 1) = vdw m * gur (m + 1) := by
  unfold vdw gur
  simp only [Nat.add_sub_cancel]
  push_cast [Nat.factorial_succ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have : (0 : ℝ) < m := by exact_mod_cast hm
  rw [add_sub_cancel_right, div_pow]
  field_simp
  ring

theorem vdw_eq_mul_prod (n k : ℕ) (hk : k ≤ n) :
    vdw n = vdw (n - k) * ∏ i ∈ range k, gur (n - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by omega), prod_range_succ]
    have : n - k = (n - (k + 1)) + 1 := by omega
    rw [this, vdw_succ]
    ring

/-! ### The steps of `log g` -/

/-- `log g(t) = (t-1) (log (t-1) - log t)` as a function of a real variable. -/
noncomputable def Lam (t : ℝ) : ℝ := (t - 1) * (Real.log (t - 1) - Real.log t)

theorem log_gur_eq_Lam {j : ℕ} (hj : 2 ≤ j) : Real.log (gur j) = Lam j := by
  unfold gur Lam
  have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ j), Real.log_div (by linarith) (by linarith)]
  push_cast
  ring

theorem hasDerivAt_Lam {t : ℝ} (ht : 1 < t) :
    HasDerivAt Lam (Real.log (t - 1) - Real.log t + 1 / t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by simpa using (hasDerivAt_id t).sub_const 1
  have h2 := h1.log (by linarith : t - 1 ≠ 0)
  have h3 := h1.mul (h2.sub (Real.hasDerivAt_log (by linarith : t ≠ 0)))
  refine (h3.congr_deriv ?_ : HasDerivAt Lam _ t)
  have : t - 1 ≠ 0 := by linarith
  have : t ≠ 0 := by linarith
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem Lam_deriv_bounds {t : ℝ} (ht : 1 < t) :
    0 ≤ Real.log t - Real.log (t - 1) - 1 / t ∧
      Real.log t - Real.log (t - 1) - 1 / t ≤ 1 / (2 * t * (t - 1)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos ht1 ht0)
    rw [Real.log_div ht1.ne' ht0.ne'] at h
    have : (t - 1) / t - 1 = -(1 / t) := by field_simp; ring
    linarith
  · have h := one_add_mul_log_le (y := 1 / (t - 1)) (by positivity)
    have e : 1 + 1 / (t - 1) = t / (t - 1) := by field_simp; ring
    rw [e, Real.log_div ht0.ne' ht1.ne'] at h
    set D := Real.log t - Real.log (t - 1) with hD
    have h' : D * t * (2 * (t - 1)) ≤ 2 * (t - 1) + 1 := by
      have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (t - 1) ^ 2 by positivity)
      have e1 : t / (t - 1) * D * (2 * (t - 1) ^ 2) = D * t * (2 * (t - 1)) := by
        field_simp
      have e2 : (1 / (t - 1) + (1 / (t - 1)) ^ 2 / 2) * (2 * (t - 1) ^ 2) = 2 * (t - 1) + 1 := by
        field_simp
      linarith
    rw [sub_le_iff_le_add, ← sub_nonneg]
    have e3 : 1 / (2 * t * (t - 1)) + 1 / t - D
        = (2 * (t - 1) + 1 - D * t * (2 * (t - 1))) / (2 * t * (t - 1)) := by
      field_simp
      ring
    rw [e3]
    exact div_nonneg (by linarith) (by positivity)

theorem log_gur_step {j : ℕ} (hj : 2 ≤ j) :
    Real.log (gur (j + 1)) ≤ Real.log (gur j) ∧
      Real.log (gur j) - Real.log (gur (j + 1)) ≤ 1 / (2 * (j : ℝ) * ((j : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [log_gur_eq_Lam hj, log_gur_eq_Lam (by omega : 2 ≤ j + 1)]
  push_cast
  constructor
  · have key := le_of_hasDerivAt_nonneg (f := fun t => -Lam t)
      (f' := fun t => -(Real.log (t - 1) - Real.log t + 1 / t)) (show (j : ℝ) ≤ j + 1 by linarith)
      (fun t ht => (hasDerivAt_Lam (by linarith [ht.1])).neg)
      (fun t ht => by
        have := (Lam_deriv_bounds (show 1 < t by linarith [ht.1])).1
        show 0 ≤ -(Real.log (t - 1) - Real.log t + 1 / t)
        linarith)
    replace key : -Lam (j : ℝ) ≤ -Lam ((j : ℝ) + 1) := key
    linarith
  · set c := 1 / (2 * (j : ℝ) * ((j : ℝ) - 1)) with hc
    have key := le_of_hasDerivAt_nonneg (f := fun t => Lam t + c * t)
      (f' := fun t => (Real.log (t - 1) - Real.log t + 1 / t) + c * 1)
      (show (j : ℝ) ≤ j + 1 by linarith)
      (fun t ht => (hasDerivAt_Lam (by linarith [ht.1])).add ((hasDerivAt_id t).const_mul c))
      (fun t ht => by
        have h1 := (Lam_deriv_bounds (show 1 < t by linarith [ht.1])).2
        have h3 : 1 / (2 * t * (t - 1)) ≤ c := by
          rw [hc]
          apply one_div_le_one_div_of_le
          · apply mul_pos <;> linarith
          · nlinarith [ht.1]
        show 0 ≤ (Real.log (t - 1) - Real.log t + 1 / t) + c * 1
        linarith)
    replace key : Lam (j : ℝ) + c * j ≤ Lam ((j : ℝ) + 1) + c * ((j : ℝ) + 1) := key
    linarith

theorem log_gur_chain {n k : ℕ} (hk : k < n) (i : ℕ) (hi1 : 1 ≤ i) (hik : i < k) :
    Real.log (gur (n - i)) - Real.log (gur (n - 1))
      ≤ ((i : ℝ) - 1) / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hc : 0 < 2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1) := by
    apply mul_pos <;> linarith
  induction i, hi1 using Nat.le_induction with
  | base => simp
  | succ i hi1 ih =>
    have ih' := ih (by omega)
    have hj : 2 ≤ n - (i + 1) := by omega
    have hstep := (log_gur_step hj).2
    have e : n - (i + 1) + 1 = n - i := by omega
    rw [e] at hstep
    have hcast : ((n - (i + 1) : ℕ) : ℝ) = (n : ℝ) - i - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at hstep
    have hik' : (i : ℝ) + 2 ≤ k := by exact_mod_cast hik
    have h3 : 1 / (2 * ((n : ℝ) - i - 1) * ((n : ℝ) - i - 1 - 1))
        ≤ 1 / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
      apply one_div_le_one_div_of_le hc
      nlinarith
    have e2 : (((i + 1 : ℕ) : ℝ) - 1) / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1))
        = ((i : ℝ) - 1) / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1))
          + 1 / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
      push_cast; ring
    rw [e2]
    linarith

theorem log_gur_term {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) (i : ℕ) (hik : i < k) :
    Real.log (gur (n - i)) - Real.log (gur (n - 1))
      ≤ ((i - 1 : ℕ) : ℝ) / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := (log_gur_step (show 2 ≤ n - 1 by omega)).1
    have e : n - 1 + 1 = n := by omega
    rw [e] at this
    simp only [Nat.sub_zero, Nat.zero_sub, Nat.cast_zero, zero_div]
    linarith
  · have := log_gur_chain hk i hi hik
    rwa [Nat.cast_sub hi, Nat.cast_one]

theorem sum_pred_cast {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ range k, ((i - 1 : ℕ) : ℝ) = ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_range_succ, ih, Nat.cast_sub hk]
    push_cast
    ring

/-! ### Derangement numbers and `τ` -/

theorem numDerangements_pos {n : ℕ} (hn : 2 ≤ n) : 0 < numDerangements n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    rw [numDerangements_add_two]
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ ih)

theorem derangements_div_factorial (n : ℕ) :
    (numDerangements n : ℝ) / n.factorial = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k.factorial := by
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have h_le : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h_le]
  push_cast [Nat.factorial_dvd_factorial h_le]
  field

theorem derangements_le (n : ℕ) :
    (numDerangements n : ℝ) / n.factorial ≤ Real.exp (-1) + 1 / ((n + 1).factorial : ℝ) := by
  rw [derangements_div_factorial]
  have hb := Real.exp_bound (x := -1) (by simp) (n := n + 3) (by omega)
  rw [sum_range_succ, sum_range_succ] at hb
  have hF : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * (n + 1).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have e3 : ((n + 3).factorial : ℝ) = ((n : ℝ) + 3) * (((n : ℝ) + 2) * (n + 1).factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [e2, e3] at hb
  set F := ((n + 1).factorial : ℝ) with hFdef
  set s := ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k.factorial with hs
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hb' := (abs_le.mp hb).1
  simp only [abs_neg, abs_one, one_pow, one_mul, Nat.succ_eq_add_one] at hb'
  push_cast at hb'
  have hR : ((n : ℝ) + 3 + 1) / (((n : ℝ) + 3) * (((n : ℝ) + 2) * F) * ((n : ℝ) + 3))
      ≤ 1 / (((n : ℝ) + 2) * F) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ((n : ℝ) + 2) * F := by positivity
    nlinarith
  have hε : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := neg_one_pow_eq_or ℝ n
  have hab : 1 / (((n : ℝ) + 2) * F) ≤ 1 / F := by
    apply one_div_le_one_div_of_le hF
    nlinarith
  have hbpos : 0 ≤ 1 / (((n : ℝ) + 2) * F) := by positivity
  have e4 : (-1 : ℝ) ^ (n + 1) / F = -((-1 : ℝ) ^ n) * (1 / F) := by rw [pow_succ]; ring
  have e5 : (-1 : ℝ) ^ (n + 1 + 1) / (((n : ℝ) + 2) * F)
      = (-1 : ℝ) ^ n * (1 / (((n : ℝ) + 2) * F)) := by rw [pow_succ, pow_succ]; ring
  rw [e4, e5] at hb'
  rcases hε with h | h <;> rw [h] at hb' <;> linarith

theorem tau_bound : TauStatement := by
  intro n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hF : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hD : (0 : ℝ) < numDerangements n := by exact_mod_cast numDerangements_pos (by omega)
  set s := (numDerangements n : ℝ) / n.factorial with hs
  have hs_pos : 0 < s := div_pos hD hf
  have hq : (0 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have htau : tau n = s * ((n : ℝ) / ((n : ℝ) - 1)) ^ n := by
    unfold tau
    rw [hs, div_pow]
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [htau, Real.log_mul hs_pos.ne' (pow_pos hq n).ne', Real.log_pow]
  -- the factor `s`
  have h1 : Real.log s ≤ -1 + 3 / ((n + 1).factorial : ℝ) := by
    have hle := derangements_le n
    have he : Real.exp (-1) + 1 / ((n + 1).factorial : ℝ)
        ≤ Real.exp (-1) * (1 + 3 / ((n + 1).factorial : ℝ)) := by
      have h3 : 1 ≤ 3 * Real.exp (-1) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_three]
      have ha : 0 ≤ 1 / ((n + 1).factorial : ℝ) := by positivity
      have : Real.exp (-1) * (1 + 3 / ((n + 1).factorial : ℝ))
          = Real.exp (-1) + 3 * Real.exp (-1) * (1 / ((n + 1).factorial : ℝ)) := by ring
      rw [this]
      nlinarith
    have hpos : (0 : ℝ) < 1 + 3 / ((n + 1).factorial : ℝ) := by positivity
    calc Real.log s ≤ Real.log (Real.exp (-1) * (1 + 3 / ((n + 1).factorial : ℝ))) :=
          Real.log_le_log hs_pos (hle.trans he)
      _ = -1 + Real.log (1 + 3 / ((n + 1).factorial : ℝ)) := by
          rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
      _ ≤ -1 + 3 / ((n + 1).factorial : ℝ) := by
          have := Real.log_le_sub_one_of_pos hpos
          linarith
  -- the factor `(n/d)^n`
  have h2 : (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 1 + 1 / (2 * ((n : ℝ) - 1)) := by
    have h := one_add_mul_log_le (y := 1 / ((n : ℝ) - 1)) (by apply div_nonneg <;> linarith)
    have e : 1 + 1 / ((n : ℝ) - 1) = (n : ℝ) / ((n : ℝ) - 1) := by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e] at h
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ) - 1 by linarith)
    have e1 : (n : ℝ) / ((n : ℝ) - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) * ((n : ℝ) - 1)
        = (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    have e2 : (1 / ((n : ℝ) - 1) + (1 / ((n : ℝ) - 1)) ^ 2 / 2) * ((n : ℝ) - 1)
        = 1 + 1 / (2 * ((n : ℝ) - 1)) := by
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    linarith
  linarith

/-! ### The logarithmic bound -/

/-- `T / (v_{n-k} g(d)^k)`, the quantity whose logarithm is bounded in (4.2). -/
noncomputable def ellArg (n k : ℕ) : ℝ :=
  (numDerangements n : ℝ) / ((n : ℝ) - 1) ^ n / (vdw (n - k) * gur (n - 1) ^ k)

theorem tau_pos {n : ℕ} (hn : 3 ≤ n) : 0 < tau n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < numDerangements n := by exact_mod_cast numDerangements_pos (by omega)
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold tau
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

theorem ellArg_eq {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) :
    ellArg n k = tau n * ∏ i ∈ range k, (gur (n - i) / gur (n - 1)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hT : (numDerangements n : ℝ) / ((n : ℝ) - 1) ^ n = tau n * vdw n := by
    unfold tau vdw
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp
  unfold ellArg
  rw [hT, vdw_eq_mul_prod n k hk, prod_div_distrib, prod_const, card_range]
  have h1 := (vdw_pos (n - k)).ne'
  have h2 := (gur_pos (show 2 ≤ n - 1 by omega)).ne'
  field_simp

/-- The logarithmic bound for `R_k`. -/
theorem log_ellArg_le {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk : k < n) :
    Real.log (ellArg n k) ≤ 1 / (2 * ((n : ℝ) - 1)) + 3 / ((n + 1).factorial : ℝ)
      + (((k : ℝ) - 1) * ((k : ℝ) - 2)) / (4 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
  have hg : ∀ i ∈ range k, gur (n - i) / gur (n - 1) ≠ 0 := fun i hi => by
    have hi' := mem_range.mp hi
    exact (div_pos (gur_pos (by omega)) (gur_pos (by omega))).ne'
  rw [ellArg_eq hn hk.le, Real.log_mul (tau_pos hn).ne' (prod_ne_zero_iff.mpr hg),
    Real.log_prod hg]
  have hsum : ∑ i ∈ range k, Real.log (gur (n - i) / gur (n - 1))
      ≤ ∑ i ∈ range k, ((i - 1 : ℕ) : ℝ) / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Real.log_div (gur_pos (by omega)).ne' (gur_pos (by omega)).ne']
    exact log_gur_term hn hk i hi'
  rw [← sum_div, sum_pred_cast hk1] at hsum
  have e : ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 / (2 * ((n : ℝ) - k) * ((n : ℝ) - k + 1))
      = (((k : ℝ) - 1) * ((k : ℝ) - 2)) / (4 * ((n : ℝ) - k) * ((n : ℝ) - k + 1)) := by
    rw [div_div]; congr 1; ring
  rw [e] at hsum
  have := tau_bound n hn
  linarith

end Minc24
