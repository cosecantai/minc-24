/-
Lemma 6.5: the generating function bound
`fcoef ts k · s^k / k! ≤ ∏ f(t_i s) ≤ exp(s² ∑ t_i²)` for `s ≥ 0`.
-/
import Minc24.Structural.FCoef

open Finset

namespace Minc24
namespace Structural
namespace Envelope

/-! ## Partial sums of `f(x) = 1 + ∑_{h ≥ 2} (h-1) x^h / h!` are at most `exp(x²)` -/

/-- The partial sums of `f`. -/
noncomputable def fPart (K : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ h ∈ range K, ((h : ℝ) + 1) * x ^ (h + 2) / ((h + 2).factorial : ℝ)

theorem exp_le_two_mul_exp_sq (x : ℝ) : Real.exp x ≤ 2 * Real.exp (x ^ 2) := by
  have h1 : x - x ^ 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    nlinarith [sq_nonneg (x - 1 / 2)]
  have h2 : Real.exp (x - x ^ 2) ≤ 2 := by
    calc Real.exp (x - x ^ 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h1
      _ = 2 := Real.exp_log (by norm_num)
  calc Real.exp x = Real.exp (x - x ^ 2) * Real.exp (x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ 2 * Real.exp (x ^ 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem hasDerivAt_fPart (K : ℕ) (x : ℝ) :
    HasDerivAt (fPart K) (x * ∑ h ∈ range K, x ^ h / (h.factorial : ℝ)) x := by
  have h1 : ∀ h ∈ range K, HasDerivAt
      (fun y : ℝ => ((h : ℝ) + 1) * y ^ (h + 2) / ((h + 2).factorial : ℝ))
      (x * (x ^ h / (h.factorial : ℝ))) x := by
    intro h _
    have h2 := ((hasDerivAt_pow (h + 2) x).const_mul ((h : ℝ) + 1)).div_const
      ((h + 2).factorial : ℝ)
    convert h2 using 1
    have hf : ((h + 2).factorial : ℝ) = ((h : ℝ) + 2) * ((h : ℝ) + 1) * (h.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hpos : (0 : ℝ) < (h.factorial : ℝ) := by positivity
    rw [hf]
    rw [show h + 2 - 1 = h + 1 from rfl]
    push_cast
    field_simp
    ring
  have h3 := (HasDerivAt.fun_sum h1).const_add 1
  rw [← Finset.mul_sum] at h3
  exact h3

theorem fPart_le_exp_sq (K : ℕ) {x : ℝ} (hx : 0 ≤ x) : fPart K x ≤ Real.exp (x ^ 2) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (y ^ 2) - fPart K y)
      (Real.exp (y ^ 2) * (2 * y) - y * ∑ h ∈ range K, y ^ h / (h.factorial : ℝ)) y := by
    intro y
    have h1 := (hasDerivAt_pow 2 y).exp
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at h1
    exact h1.sub (hasDerivAt_fPart K y)
  have hmono : MonotoneOn (fun y => Real.exp (y ^ 2) - fPart K y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
      rw [(hd y).deriv]
      have h1 : ∑ h ∈ range K, y ^ h / (h.factorial : ℝ) ≤ Real.exp y :=
        Real.sum_le_exp_of_nonneg hy0 K
      have h2 := exp_le_two_mul_exp_sq y
      have h3 : y * ∑ h ∈ range K, y ^ h / (h.factorial : ℝ) ≤ y * (2 * Real.exp (y ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hy0
      linarith
  have h0 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have e0 : fPart K 0 = 1 := by simp [fPart]
  simp only [e0] at h0
  norm_num at h0
  linarith

/-! ## One step -/

theorem sum_fw_le {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (K : ℕ) :
    ∑ h ∈ range (K + 1), fw t h * s ^ h / (h.factorial : ℝ) ≤ Real.exp ((t * s) ^ 2) := by
  have hnn : ∀ h, 0 ≤ fw t h * s ^ h / (h.factorial : ℝ) := by
    intro h
    unfold fw
    split_ifs <;> positivity
  have h1 : ∑ h ∈ range (K + 1), fw t h * s ^ h / (h.factorial : ℝ)
      ≤ ∑ h ∈ range (K + 2), fw t h * s ^ h / (h.factorial : ℝ) := by
    rw [Finset.sum_range_succ _ (K + 1)]
    linarith [hnn (K + 1)]
  have h2 : ∑ h ∈ range (K + 2), fw t h * s ^ h / (h.factorial : ℝ) = fPart K (t * s) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', fPart]
    simp only [fw]
    simp only [Nat.add_eq_zero_iff, and_false, one_ne_zero, ite_false,
      Nat.add_sub_cancel, ite_true, zero_add, Nat.sub_self, Nat.cast_zero, zero_mul, zero_div,
      add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [mul_pow]
    push_cast
    ring
  rw [h2] at h1
  exact h1.trans (fPart_le_exp_sq K (mul_nonneg ht hs))

theorem sum_fstep_le {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (K : ℕ) :
    ∑ k ∈ range (K + 1), fstep t c k * s ^ k / (k.factorial : ℝ)
      ≤ Real.exp ((t * s) ^ 2) * ∑ k ∈ range (K + 1), c k * s ^ k / (k.factorial : ℝ) := by
  have ha : ∀ h, 0 ≤ fw t h * s ^ h / (h.factorial : ℝ) := by
    intro h
    unfold fw
    split_ifs <;> positivity
  have hb : ∀ j, 0 ≤ c j * s ^ j / (j.factorial : ℝ) := by
    intro j
    have := hc j
    positivity
  have h1 : ∀ k ∈ range (K + 1), fstep t c k * s ^ k / (k.factorial : ℝ)
      = ∑ h ∈ range (k + 1), (fw t h * s ^ h / (h.factorial : ℝ))
          * (c (k - h) * s ^ (k - h) / ((k - h).factorial : ℝ)) := by
    intro k _
    rw [fstep_eq_sum_range, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h hh
    have hhk : h ≤ k := by
      have := Finset.mem_range.mp hh
      omega
    rw [Nat.cast_choose ℝ hhk]
    have e : s ^ k = s ^ h * s ^ (k - h) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    have p1 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have p2 : (0 : ℝ) < (h.factorial : ℝ) := by positivity
    have p3 : (0 : ℝ) < ((k - h).factorial : ℝ) := by positivity
    field_simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_range_diag_flip (K + 1)
    (fun h j => (fw t h * s ^ h / (h.factorial : ℝ)) * (c j * s ^ j / (j.factorial : ℝ)))]
  have h2 : ∀ m ∈ range (K + 1),
      ∑ j ∈ range (K + 1 - m), (fw t m * s ^ m / (m.factorial : ℝ))
          * (c j * s ^ j / (j.factorial : ℝ))
        ≤ (fw t m * s ^ m / (m.factorial : ℝ))
          * ∑ j ∈ range (K + 1), c j * s ^ j / (j.factorial : ℝ) := by
    intro m _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (ha m)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · exact fun j _ _ => hb j
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_fw_le ht hs K) (Finset.sum_nonneg fun j _ => hb j)

/-! ## The list -/

theorem sum_fcoef_le (ts : List ℝ) (hts : ∀ t ∈ ts, 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) (K : ℕ) :
    ∑ k ∈ range (K + 1), fcoef ts k * s ^ k / (k.factorial : ℝ)
      ≤ Real.exp (s ^ 2 * (ts.map (fun t => t ^ 2)).sum) := by
  induction ts with
  | nil =>
    rw [fcoef_nil, Finset.sum_range_succ']
    simp
  | cons t l ih =>
    have ht : 0 ≤ t := hts t (by simp)
    have hl : ∀ u ∈ l, 0 ≤ u := fun u hu => hts u (by simp [hu])
    rw [fcoef_cons]
    refine (sum_fstep_le ht hs (fun k => fcoef_nonneg hl k) K).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih hl) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add, List.map_cons, List.sum_cons]
    congr 1
    ring

theorem fcoef_mul_pow_le {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) :
    fcoef (List.ofFn t) k * s ^ k ≤ (k.factorial : ℝ) * Real.exp (s ^ 2 * ∑ i, t i ^ 2) := by
  have hts : ∀ u ∈ List.ofFn t, 0 ≤ u := by
    intro u hu
    rw [List.mem_ofFn] at hu
    obtain ⟨i, rfl⟩ := hu
    exact ht i
  have h := sum_fcoef_le (List.ofFn t) hts hs k
  have e : ((List.ofFn t).map (fun t => t ^ 2)).sum = ∑ i, t i ^ 2 := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [e] at h
  have hterm : fcoef (List.ofFn t) k * s ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ range (k + 1), fcoef (List.ofFn t) k * s ^ k / (k.factorial : ℝ) := by
    apply Finset.single_le_sum (f := fun k => fcoef (List.ofFn t) k * s ^ k / (k.factorial : ℝ))
    · intro j _
      have := fcoef_nonneg hts j
      positivity
    · exact Finset.self_mem_range_succ k
  have h2 := hterm.trans h
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

end Envelope
end Structural
end Minc24
