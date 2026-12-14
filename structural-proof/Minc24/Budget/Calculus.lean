/-
Elementary calculus inequalities for the logarithm used in the budget inequality.
-/
import Minc24.Profile

open Set

namespace Minc24

/-- A function with nonnegative derivative on `(a,b)`, continuous on `[a,b]`, satisfies
`f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg' {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (by rw [interior_Icc]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro x hx; rw [(hd x hx).deriv]; exact h0 x hx)
  exact this (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b :=
  le_of_hasDerivAt_nonneg' hab (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) h0

theorem hasDerivAt_log_one_add {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  simpa using h1.log (by linarith : (1 : ℝ) + x ≠ 0)

/-- `(1+y) log(1+y) ≤ y + y²/2` for `y ≥ 0`. -/
theorem one_add_mul_log_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) * Real.log (1 + y) ≤ y + y ^ 2 / 2 := by
  have key := le_of_hasDerivAt_nonneg (f := fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x))
    (f' := fun x => x - Real.log (1 + x)) hy ?_ ?_
  · simpa using key
  · intro x hx
    have hx1 : -1 < x := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
    have h3 := h1.mul (hasDerivAt_log_one_add hx1)
    have h4 := ((hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)).sub h3
    refine (h4.congr_deriv ?_ :
      HasDerivAt (fun x : ℝ => x + x ^ 2 / 2 - (1 + x) * Real.log (1 + x)) _ x)
    have : (1 : ℝ) + x ≠ 0 := by linarith
    field_simp
    push_cast
    ring
  · intro x hx
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith [hx.1])
    show 0 ≤ x - Real.log (1 + x)
    linarith

/-- `log(1+v) ≤ v - v²/2 + v³/3` for `v > -1`. -/
theorem log_one_add_le_cubic {v : ℝ} (hv : -1 < v) :
    Real.log (1 + v) ≤ v - v ^ 2 / 2 + v ^ 3 / 3 := by
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
      (x ^ 3 / (1 + x)) x := by
    intro x hx
    have h4 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub (hasDerivAt_log_one_add hx)
    refine (h4.congr_deriv ?_ :
      HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)) _ x)
    have : (1 : ℝ) + x ≠ 0 := by linarith
    field_simp
    push_cast
    ring
  rcases le_total 0 v with h | h
  · have key := le_of_hasDerivAt_nonneg (f' := fun x => x ^ 3 / (1 + x)) h
      (fun x hx => hd x (by linarith [hx.1]))
      (fun x hx => div_nonneg (pow_nonneg hx.1.le 3) (by linarith [hx.1]))
    simp at key
    linarith
  · have key := le_of_hasDerivAt_nonneg (f' := fun x => -(x ^ 3 / (1 + x))) h
      (fun x hx => (hd x (by linarith [hx.1])).neg)
      (fun x hx => by
        have h1 : 0 < 1 + x := by linarith [hx.1]
        have h2 : x ^ 3 ≤ 0 := by
          have : x ^ 3 = x * x ^ 2 := by ring
          rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hx.2.le (sq_nonneg x)
        show 0 ≤ -(x ^ 3 / (1 + x))
        rw [neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg h2 h1.le)
    simp at key
    linarith

end Minc24
