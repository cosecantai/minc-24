/-
The per-column entropy inequality (Section 4 of the paper):
`∏_i (1 - m_i/d)^(1 - m_i/d) ≥ g(d) · exp((d+1)/d³ · ∑ C(m_i,2))` when `∑ m_i = d`.
-/
import Minc24.Budget.Calculus

open Set Finset

namespace Minc24

/-- `φ(z) = (1-z) log(1-z)`. -/
noncomputable def phi (z : ℝ) : ℝ := (1 - z) * Real.log (1 - z)

/-- `ψ(z) = φ(z) + z - z²/2 - z³/6` (the tail of the power series of `φ`). -/
noncomputable def psi (z : ℝ) : ℝ := phi z + z - z ^ 2 / 2 - z ^ 3 / 6

/-- The derivative of `ψ`. -/
noncomputable def psi' (z : ℝ) : ℝ := -Real.log (1 - z) - z - z ^ 2 / 2

theorem continuous_phi : Continuous phi := by
  unfold phi
  exact Real.continuous_mul_log.comp (continuous_const.sub continuous_id)

theorem continuous_psi : Continuous psi := by
  have h : psi = fun z => phi z + z - z ^ 2 / 2 - z ^ 3 / 6 := rfl
  rw [h]
  have := continuous_phi
  fun_prop

theorem hasDerivAt_psi {x : ℝ} (hx : x < 1) : HasDerivAt psi (psi' x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have h2 := h1.log (by linarith : (1 : ℝ) - x ≠ 0)
  have h3 := h1.mul h2
  have h4 := ((h3.add (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
    ((hasDerivAt_pow 3 x).div_const 6)
  refine (h4.congr_deriv ?_ : HasDerivAt psi _ x)
  unfold psi'
  have : (1 : ℝ) - x ≠ 0 := by linarith
  field_simp
  push_cast
  ring

theorem hasDerivAt_psi' {x : ℝ} (hx : x < 1) : HasDerivAt psi' (1 / (1 - x) - 1 - x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have h2 := h1.log (by linarith : (1 : ℝ) - x ≠ 0)
  have h4 := (h2.neg.sub (hasDerivAt_id x)).sub ((hasDerivAt_pow 2 x).div_const 2)
  refine (h4.congr_deriv ?_ : HasDerivAt psi' _ x)
  have : (1 : ℝ) - x ≠ 0 := by linarith
  field_simp
  push_cast
  ring

theorem psi'_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : psi' x ≤ psi' y :=
  le_of_hasDerivAt_nonneg (f' := fun x => 1 / (1 - x) - 1 - x) hxy
    (fun t ht => hasDerivAt_psi' (by linarith [ht.2]))
    (fun t ht => by
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h0 : 0 ≤ t := by linarith [ht.1]
      show 0 ≤ 1 / (1 - t) - 1 - t
      rw [sub_sub, sub_nonneg, le_div_iff₀ h1]
      nlinarith)

theorem psi_zero : psi 0 = 0 := by simp [psi, phi]

/-- `ψ(mz) ≥ m ψ(z)` (`ψ` is convex with `ψ(0) = 0`). -/
theorem psi_superadd {m z : ℝ} (hm : 1 ≤ m) (hz : 0 ≤ z) (hmz : m * z ≤ 1) :
    m * psi z ≤ psi (m * z) := by
  have key := le_of_hasDerivAt_nonneg' (f := fun x => psi (m * x) - m * psi x)
    (f' := fun x => m * psi' (m * x) - m * psi' x) hz ?_ ?_ ?_
  · simp only [mul_zero, psi_zero, sub_zero] at key
    linarith
  · exact ((continuous_psi.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul continuous_psi)).continuousOn
  · intro x hx
    have hx1 : m * x < 1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 (by linarith)) hmz
    have hx2 : x < 1 := by nlinarith [hx.1]
    have h1 : HasDerivAt (fun x => m * x) m x := by simpa using (hasDerivAt_id x).const_mul m
    have h2 := (hasDerivAt_psi hx1).comp x h1
    have h3 := h2.sub ((hasDerivAt_psi hx2).const_mul m)
    refine (h3.congr_deriv ?_ : HasDerivAt (fun x => psi (m * x) - m * psi x) _ x)
    ring
  · intro x hx
    have hx1 : m * x < 1 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 (by linarith)) hmz
    have h := psi'_mono hx.1.le (show x ≤ m * x by nlinarith [hx.1]) hx1
    show 0 ≤ m * psi' (m * x) - m * psi' x
    nlinarith

theorem phi_real_ge {m z : ℝ} (hm : 1 ≤ m) (hz : 0 ≤ z) (hmz : m * z ≤ 1) :
    m * phi z + (m ^ 2 - m) * z ^ 2 / 2 + (m ^ 3 - m) * z ^ 3 / 6 ≤ phi (m * z) := by
  have := psi_superadd hm hz hmz
  unfold psi at this
  linarith

/-- The per-entry inequality. -/
theorem phi_nat_ge {d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ d) :
    (m : ℝ) * phi (1 / (d : ℝ)) + ((d : ℝ) + 1) / (d : ℝ) ^ 3 * (m.choose 2 : ℝ)
      ≤ phi ((m : ℝ) / (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [phi]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have := phi_real_ge h1 (z := 1 / (d : ℝ)) (by positivity)
    (by rw [mul_one_div, div_le_one hd0]; exact_mod_cast hm)
  rw [mul_one_div] at this
  refine le_trans ?_ this
  rw [Nat.cast_choose_two]
  have h2 : 0 ≤ (m : ℝ) * (m - 1) * (m - 2) := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have : m = 1 := by omega
      subst this; simp
    · have : (2 : ℝ) ≤ m := by exact_mod_cast h
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h3 : ((m : ℝ) ^ 2 - m) * (1 / (d : ℝ)) ^ 2 / 2 + ((m : ℝ) ^ 3 - m) * (1 / (d : ℝ)) ^ 3 / 6
      - ((d : ℝ) + 1) / (d : ℝ) ^ 3 * ((m : ℝ) * (m - 1) / 2)
      = (m : ℝ) * (m - 1) * (m - 2) / (6 * (d : ℝ) ^ 3) := by
    field_simp
    ring
  have h4 : 0 ≤ (m : ℝ) * (m - 1) * (m - 2) / (6 * (d : ℝ) ^ 3) := div_nonneg h2 (by positivity)
  linarith

theorem rpow_self_eq_exp {x : ℝ} (hx : 0 ≤ x) : x ^ x = Real.exp (x * Real.log x) := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · rw [Real.rpow_def_of_pos h, mul_comm]

theorem gur_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gur d := by
  unfold gur
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  apply pow_pos
  apply div_pos <;> linarith

theorem log_gur {d : ℕ} (hd : 2 ≤ d) : Real.log (gur d) = d * phi (1 / (d : ℝ)) := by
  unfold gur phi
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℝ) ≠ 0 := by linarith
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ d)]
  have : (1 : ℝ) - 1 / d = (d - 1) / d := by field_simp
  rw [this]
  push_cast
  field_simp

/-- The per-column inequality. -/
theorem column_entropy {ι : Type*} [Fintype ι] {d : ℕ} (hd : 2 ≤ d) (m : ι → ℕ)
    (hsum : ∑ i, m i = d) :
    gur d * Real.exp (((d : ℝ) + 1) / (d : ℝ) ^ 3 * ((∑ i, (m i).choose 2 : ℕ) : ℝ))
      ≤ ∏ i, (1 - (m i : ℝ) / (d : ℝ)) ^ (1 - (m i : ℝ) / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hle : ∀ i, m i ≤ d := fun i => by
    rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hterm : ∀ i, (1 - (m i : ℝ) / (d : ℝ)) ^ (1 - (m i : ℝ) / (d : ℝ))
      = Real.exp (phi ((m i : ℝ) / (d : ℝ))) := fun i => by
    apply rpow_self_eq_exp
    rw [sub_nonneg, div_le_one hd0]
    exact_mod_cast hle i
  simp_rw [hterm]
  rw [← Real.exp_sum, ← Real.exp_log (gur_pos hd), ← Real.exp_add, Real.exp_le_exp, log_gur hd]
  have hs : ∑ i, ((m i : ℝ) * phi (1 / (d : ℝ)) + ((d : ℝ) + 1) / (d : ℝ) ^ 3 * ((m i).choose 2 : ℝ))
      ≤ ∑ i, phi ((m i : ℝ) / (d : ℝ)) :=
    Finset.sum_le_sum fun i _ => phi_nat_ge (by omega) (hle i)
  refine le_trans (le_of_eq ?_) hs
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  push_cast
  rw [← hsum]
  push_cast
  ring

end Minc24
