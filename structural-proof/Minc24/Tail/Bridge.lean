/-
Step D of the two-slot tail bound: the coefficient bridge between the counting sums `nuQ`
and the integer sequences `rr` (hence `alpha`, `beta`, `gamma`).
-/
import Minc24.Defs

open Finset

namespace Minc24
namespace Tail

/-- `c(M,l) = [z^l] (1-z)^M exp(n z/(1-z))`, as an explicit finite sum (valid for `l ≤ M`). -/
def cc (n M l : ℕ) : ℚ :=
  ∑ j ∈ range (l + 1), (n : ℚ) ^ j / j.factorial * (-1) ^ (l - j) * ((M - j).choose (l - j) : ℚ)

theorem cc_zero (n M : ℕ) : cc n M 0 = 1 := by
  simp [cc]

theorem cc_one (n M : ℕ) (_hM : 1 ≤ M) : cc n M 1 = (n : ℚ) - M := by
  simp [cc, Finset.sum_range_succ]
  ring

/-- Pascal's rule in `M`. -/
theorem cc_succ (n M l : ℕ) (h : l ≤ M) : cc n (M + 1) (l + 1) = cc n M (l + 1) - cc n M l := by
  unfold cc
  rw [Finset.sum_range_succ (n := l + 1), Finset.sum_range_succ (n := l + 1)]
  have e1 : ∀ j ∈ range (l + 1),
      (n : ℚ) ^ j / j.factorial * (-1) ^ (l + 1 - j) * ((M + 1 - j).choose (l + 1 - j) : ℚ)
        = (n : ℚ) ^ j / j.factorial * (-1) ^ (l + 1 - j) * ((M - j).choose (l + 1 - j) : ℚ)
          - (n : ℚ) ^ j / j.factorial * (-1) ^ (l - j) * ((M - j).choose (l - j) : ℚ) := by
    intro j hj
    have hj' : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : l + 1 - j = (l - j) + 1 := by omega
    have h2 : M + 1 - j = (M - j) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib]
  simp
  ring

/-- The derivative relation. -/
theorem cc_deriv (n M l : ℕ) (h : l ≤ M) :
    ((l : ℚ) + 1) * cc n (M + 2) (l + 1) = n * cc n M l - ((M : ℚ) + 2) * cc n (M + 1) l := by
  have h1 : (n : ℚ) * cc n M l = ∑ j ∈ range (l + 2),
      (j : ℚ) * ((n : ℚ) ^ j / j.factorial * (-1) ^ (l + 1 - j)
        * ((M + 1 - j).choose (l + 1 - j) : ℚ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    unfold cc
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hf : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * j.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hj0 : ((j : ℚ) + 1) ≠ 0 := by positivity
    have hj1 : (j.factorial : ℚ) ≠ 0 := by positivity
    rw [Nat.add_sub_add_right, Nat.add_sub_add_right, hf]
    push_cast
    field_simp
    ring
  rw [h1, Finset.sum_range_succ (n := l + 1)]
  unfold cc
  rw [Finset.sum_range_succ (n := l + 1), Finset.mul_sum, mul_add, Finset.mul_sum]
  have e1 : ∀ j ∈ range (l + 1),
      ((l : ℚ) + 1) * ((n : ℚ) ^ j / j.factorial * (-1) ^ (l + 1 - j)
          * ((M + 2 - j).choose (l + 1 - j) : ℚ))
        = (j : ℚ) * ((n : ℚ) ^ j / j.factorial * (-1) ^ (l + 1 - j)
            * ((M + 1 - j).choose (l + 1 - j) : ℚ))
          - ((M : ℚ) + 2) * ((n : ℚ) ^ j / j.factorial * (-1) ^ (l - j)
            * ((M + 1 - j).choose (l - j) : ℚ)) := by
    intro j hj
    have hj' : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨d, rfl⟩ : ∃ d, l = j + d := ⟨l - j, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, M = j + d + w := ⟨M - (j + d), by omega⟩
    have h1 : j + d + 1 - j = d + 1 := by omega
    have h2 : j + d + w + 2 - j = (d + w + 1) + 1 := by omega
    have h3 : j + d + w + 1 - j = d + w + 1 := by omega
    have h4 : j + d - j = d := by omega
    rw [h1, h2, h3, h4, Nat.choose_succ_succ, pow_succ]
    have key : ((d : ℚ) + 1) * (((d + w + 1).choose d : ℚ) + ((d + w + 1).choose (d + 1) : ℚ))
        = ((d : ℚ) + w + 2) * ((d + w + 1).choose d : ℚ) := by
      have := Nat.add_one_mul_choose_eq (d + w + 1) d
      rw [Nat.choose_succ_succ] at this
      have h := congrArg (Nat.cast : ℕ → ℚ) this
      push_cast at h
      linarith
    push_cast
    linear_combination ((n : ℚ) ^ j / j.factorial * ((-1) ^ d * (-1))) * key
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib]
  simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  push_cast
  ring

/-- The three-term recurrence (D2). -/
theorem cc_rec (n M l : ℕ) (h : l + 2 ≤ M) :
    ((l : ℚ) + 2) * cc n M (l + 2)
      = (2 * (l : ℚ) + 2 + n - M) * cc n M (l + 1) + ((M : ℚ) - l) * cc n M l := by
  have b : ((l : ℚ) + 1 + 1) * cc n (M + 2) (l + 2)
      = n * cc n M (l + 1) - ((M : ℚ) + 2) * cc n (M + 1) (l + 1) := by
    have := cc_deriv n M (l + 1) (by omega)
    push_cast at this
    exact this
  have a1 : cc n (M + 2) (l + 2) = cc n (M + 1) (l + 2) - cc n (M + 1) (l + 1) :=
    cc_succ n (M + 1) (l + 1) (by omega)
  have a2 : cc n (M + 1) (l + 2) = cc n M (l + 2) - cc n M (l + 1) :=
    cc_succ n M (l + 1) (by omega)
  have a3 := cc_succ n M l (by omega)
  linear_combination b - ((l : ℚ) + 2) * a1 - ((l : ℚ) + 2) * a2 + ((l : ℚ) - M) * a3

/-- (D3): `rr n i l = l! c(n-2-i, l)`. -/
theorem rr_eq_cc (n i : ℕ) (hi : i + 2 ≤ n) :
    ∀ l, l ≤ n - 2 - i → (rr n i l : ℚ) = l.factorial * cc n (n - 2 - i) l := by
  have hM : ((n - 2 - i : ℕ) : ℚ) = (n : ℚ) - 2 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have key : ∀ l, (l ≤ n - 2 - i → (rr n i l : ℚ) = l.factorial * cc n (n - 2 - i) l) ∧
      (l + 1 ≤ n - 2 - i → (rr n i (l + 1) : ℚ) = (l + 1).factorial * cc n (n - 2 - i) (l + 1)) := by
    intro l
    induction l with
    | zero =>
      refine ⟨fun _ => by simp [rr_zero, cc_zero], fun h => ?_⟩
      rw [rr_one, cc_one _ _ h, hM]
      simp
      ring
    | succ l ih =>
      refine ⟨ih.2, fun h => ?_⟩
      have h1 := ih.1 (by omega)
      have h2 := ih.2 (by omega)
      have hr := cc_rec n (n - 2 - i) l h
      show (rr n i (l + 2) : ℚ) = (l + 1 + 1).factorial * cc n (n - 2 - i) (l + 2)
      rw [rr_succ_succ]
      push_cast
      rw [h1, h2]
      rw [hM] at hr
      have f2 : ((l + 1 + 1).factorial : ℚ) = ((l : ℚ) + 2) * (((l : ℚ) + 1) * l.factorial) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have f1 : ((l + 1).factorial : ℚ) = ((l : ℚ) + 1) * l.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [f2, f1]
      linear_combination (-(((l : ℚ) + 1) * l.factorial)) * hr
  intro l hl
  exact (key l).1 hl

/-! ### The sums `ν(m)` -/

/-- `ν(m) = ∑_j C(l,j) (m)_j ((ρ-j)_{l-j})² (-1/n)^{l-j}`. -/
def nuQ (n l ρ m : ℕ) : ℚ :=
  ∑ j ∈ range (l + 1), (l.choose j : ℚ) * (m.descFactorial j : ℚ)
    * ((ρ - j).descFactorial (l - j) : ℚ) ^ 2 * (-1 / (n : ℚ)) ^ (l - j)

/-- `κ = n^l (ρ-l)!/(ρ! l!)`. -/
def kap (n l ρ : ℕ) : ℚ := (n : ℚ) ^ l * (ρ - l).factorial / (ρ.factorial * l.factorial)

theorem term_identity (n j d w : ℕ) (hn : n ≠ 0) :
    ((j + d).choose j : ℚ) * ((d + w).descFactorial d : ℚ) ^ 2 * (-1 / (n : ℚ)) ^ d
        * ((n : ℚ) ^ (j + d) * w.factorial / ((j + d + w).factorial * (j + d).factorial))
      = (n : ℚ) ^ j / j.factorial * (-1) ^ d * ((d + w).choose d : ℚ)
        / ((j + d + w).descFactorial j : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e1 : ((j + d).choose j : ℚ) * j.factorial * d.factorial = (j + d).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial d j
    rw [add_comm d j] at this
    have h := congrArg (Nat.cast : ℕ → ℚ) this
    push_cast at h
    linarith
  have e2 : (w.factorial : ℚ) * ((d + w).descFactorial d : ℚ) = (d + w).factorial := by
    have := Nat.factorial_mul_descFactorial (Nat.le_add_right d w)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have e3 : ((d + w).choose d : ℚ) * d.factorial * w.factorial = (d + w).factorial := by
    have := Nat.add_choose_mul_factorial_mul_factorial w d
    rw [add_comm w d] at this
    have h := congrArg (Nat.cast : ℕ → ℚ) this
    push_cast at h
    linarith
  have e4 : ((d + w).factorial : ℚ) * ((j + d + w).descFactorial j : ℚ) = (j + d + w).factorial := by
    have := Nat.factorial_mul_descFactorial (show j ≤ j + d + w by omega)
    rw [show j + d + w - j = d + w by omega] at this
    exact_mod_cast this
  have p1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have p2 : (d.factorial : ℚ) ≠ 0 := by positivity
  have p3 : (w.factorial : ℚ) ≠ 0 := by positivity
  have p4 : ((d + w).factorial : ℚ) ≠ 0 := by positivity
  have p5 : ((j + d + w).factorial : ℚ) ≠ 0 := by positivity
  have p6 : ((j + d).factorial : ℚ) ≠ 0 := by positivity
  have c1 : ((j + d).choose j : ℚ) = (j + d).factorial / (j.factorial * d.factorial) := by
    rw [eq_div_iff (by positivity)]; linarith
  have c2 : ((d + w).descFactorial d : ℚ) = (d + w).factorial / w.factorial := by
    rw [eq_div_iff (by positivity)]; linarith
  have c3 : ((d + w).choose d : ℚ) = (d + w).factorial / (d.factorial * w.factorial) := by
    rw [eq_div_iff (by positivity)]; linarith
  have c4 : ((j + d + w).descFactorial j : ℚ) = (j + d + w).factorial / (d + w).factorial := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [c1, c2, c3, c4, show (-1 / (n : ℚ)) ^ d = (-1) ^ d / (n : ℚ) ^ d from div_pow _ _ _, pow_add]
  field_simp

/-- `κ ν(m) = ∑_j τ_j (m)_j/(ρ)_j`. -/
theorem kap_mul_nuQ (n l ρ m : ℕ) (hn : n ≠ 0) (hl : l ≤ ρ) :
    kap n l ρ * nuQ n l ρ m = ∑ j ∈ range (l + 1),
      (n : ℚ) ^ j / j.factorial * (-1) ^ (l - j) * ((ρ - j).choose (l - j) : ℚ)
        * ((m.descFactorial j : ℚ) / (ρ.descFactorial j : ℚ)) := by
  unfold nuQ kap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  obtain ⟨d, rfl⟩ : ∃ d, l = j + d := ⟨l - j, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, ρ = j + d + w := ⟨ρ - (j + d), by omega⟩
  have h1 : j + d + w - j = d + w := by omega
  have h2 : j + d - j = d := by omega
  have h3 : j + d + w - (j + d) = w := by omega
  rw [h1, h2, h3]
  have := term_identity n j d w hn
  calc _ = (m.descFactorial j : ℚ) * (((j + d).choose j : ℚ) * ((d + w).descFactorial d : ℚ) ^ 2
          * (-1 / (n : ℚ)) ^ d
          * ((n : ℚ) ^ (j + d) * w.factorial / ((j + d + w).factorial * (j + d).factorial))) := by
        ring
    _ = _ := by rw [this]; ring

theorem descFactorial_ratio_one (r j : ℕ) (hj : j ≤ r + 1) :
    (r.descFactorial j : ℚ) / ((r + 1).descFactorial j : ℚ) = 1 - (j : ℚ) / ((r : ℚ) + 1) := by
  have h := Nat.succ_descFactorial r j
  have h' : (((r + 1 - j : ℕ) : ℚ)) * ((r + 1).descFactorial j : ℚ)
      = ((r : ℚ) + 1) * (r.descFactorial j : ℚ) := by exact_mod_cast h
  rw [Nat.cast_sub hj] at h'
  push_cast at h'
  have hpos : ((r + 1).descFactorial j : ℚ) ≠ 0 := by
    have : 0 < (r + 1).descFactorial j := Nat.descFactorial_pos.mpr hj |> fun h => h
    exact_mod_cast this.ne'
  have hr : ((r : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  linarith

theorem descFactorial_ratio_two (r j : ℕ) (hj : j ≤ r + 2) :
    (r.descFactorial j : ℚ) / ((r + 2).descFactorial j : ℚ)
      = ((r : ℚ) + 2 - j) * ((r : ℚ) + 1 - j) / (((r : ℚ) + 2) * ((r : ℚ) + 1)) := by
  have hpos : ((r + 2).descFactorial j : ℚ) ≠ 0 := by
    have : 0 < (r + 2).descFactorial j := Nat.descFactorial_pos.mpr hj
    exact_mod_cast this.ne'
  have hr2 : ((r : ℚ) + 2) ≠ 0 := by positivity
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (((r : ℚ) + 2 - j)) * ((r + 2).descFactorial j : ℚ)
      = ((r : ℚ) + 2) * ((r + 1).descFactorial j : ℚ) := by
    have h := Nat.succ_descFactorial (r + 1) j
    have h' : (((r + 1 + 1 - j : ℕ) : ℚ)) * ((r + 1 + 1).descFactorial j : ℚ)
        = (((r + 1 : ℕ) : ℚ) + 1) * ((r + 1).descFactorial j : ℚ) := by exact_mod_cast h
    rw [Nat.cast_sub hj] at h'
    push_cast at h'
    linarith
  rcases Nat.lt_or_ge j (r + 2) with hlt | hge
  · have h1 := descFactorial_ratio_one r j (by omega)
    have hpos1 : ((r + 1).descFactorial j : ℚ) ≠ 0 := by
      have : 0 < (r + 1).descFactorial j := Nat.descFactorial_pos.mpr (by omega)
      exact_mod_cast this.ne'
    rw [div_eq_iff hpos1] at h1
    rw [div_eq_div_iff hpos (by positivity)]
    have h1' : (r.descFactorial j : ℚ) * ((r : ℚ) + 1)
        = ((r : ℚ) + 1 - j) * ((r + 1).descFactorial j : ℚ) := by
      rw [h1]; field_simp
    linear_combination ((r : ℚ) + 2) * h1' - ((r : ℚ) + 1 - j) * h2
  · have hj2 : j = r + 2 := le_antisymm hj hge
    have hz : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hz, hj2]
    push_cast
    simp

/-- Shift of the summation index against the weight `j`. -/
theorem sum_tau_mul (n ρ l : ℕ) :
    ∑ j ∈ range (l + 2), (n : ℚ) ^ j / j.factorial * (-1) ^ (l + 1 - j)
        * ((ρ + 1 - j).choose (l + 1 - j) : ℚ) * (j : ℚ)
      = n * cc n ρ l := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  unfold cc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hj0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have hj1 : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.add_sub_add_right, Nat.add_sub_add_right, hf]
  push_cast
  field_simp
  ring

/-- Shift of the summation index against the weight `j (j-1)`. -/
theorem sum_tau_mul_two (n ρ l : ℕ) :
    ∑ j ∈ range (l + 3), (n : ℚ) ^ j / j.factorial * (-1) ^ (l + 2 - j)
        * ((ρ + 2 - j).choose (l + 2 - j) : ℚ) * ((j : ℚ) * ((j : ℚ) - 1))
      = (n : ℚ) ^ 2 * cc n ρ l := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, Nat.cast_one, sub_self]
  unfold cc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : ((j + 1 + 1).factorial : ℚ) = ((j : ℚ) + 2) * (((j : ℚ) + 1) * j.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hj0 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have hj2 : ((j : ℚ) + 2) ≠ 0 := by positivity
  have hj1 : (j.factorial : ℚ) ≠ 0 := by positivity
  have e1 : l + 2 - (j + 1 + 1) = l - j := by omega
  have e2 : ρ + 2 - (j + 1 + 1) = ρ - j := by omega
  rw [e1, e2, hf]
  push_cast
  field_simp
  ring

theorem bridge0 (n l ρ : ℕ) (hn : n ≠ 0) (hl : l ≤ ρ) :
    kap n l ρ * nuQ n l ρ ρ = cc n ρ l := by
  rw [kap_mul_nuQ n l ρ ρ hn hl]
  unfold cc
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpos : (ρ.descFactorial j : ℚ) ≠ 0 := by
    have : 0 < ρ.descFactorial j := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this.ne'
  rw [div_self hpos, mul_one]

theorem bridge1 (n l ρ : ℕ) (hn : n ≠ 0) (hl : l + 1 ≤ ρ + 1) :
    kap n (l + 1) (ρ + 1) * (nuQ n (l + 1) (ρ + 1) (ρ + 1) - nuQ n (l + 1) (ρ + 1) ρ)
      = (n : ℚ) / ((ρ : ℚ) + 1) * cc n ρ l := by
  rw [mul_sub, kap_mul_nuQ n _ _ _ hn hl, kap_mul_nuQ n _ _ _ hn hl, ← Finset.sum_sub_distrib]
  have hr : ((ρ : ℚ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, ← sum_tau_mul, eq_div_iff hr, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ l + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpos : ((ρ + 1).descFactorial j : ℚ) ≠ 0 := by
    have : 0 < (ρ + 1).descFactorial j := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this.ne'
  rw [div_self hpos, descFactorial_ratio_one ρ j (by omega)]
  field_simp
  ring

theorem bridge2 (n l ρ : ℕ) (hn : n ≠ 0) (hl : l + 2 ≤ ρ + 2) :
    kap n (l + 2) (ρ + 2) * (nuQ n (l + 2) (ρ + 2) (ρ + 2) - 2 * nuQ n (l + 2) (ρ + 2) (ρ + 1)
        + nuQ n (l + 2) (ρ + 2) ρ)
      = (n : ℚ) ^ 2 / (((ρ : ℚ) + 2) * ((ρ : ℚ) + 1)) * cc n ρ l := by
  have e : kap n (l + 2) (ρ + 2) * (nuQ n (l + 2) (ρ + 2) (ρ + 2)
      - 2 * nuQ n (l + 2) (ρ + 2) (ρ + 1) + nuQ n (l + 2) (ρ + 2) ρ)
      = kap n (l + 2) (ρ + 2) * nuQ n (l + 2) (ρ + 2) (ρ + 2)
        - 2 * (kap n (l + 2) (ρ + 2) * nuQ n (l + 2) (ρ + 2) (ρ + 1))
        + kap n (l + 2) (ρ + 2) * nuQ n (l + 2) (ρ + 2) ρ := by ring
  rw [e, kap_mul_nuQ n _ _ _ hn hl, kap_mul_nuQ n _ _ _ hn hl, kap_mul_nuQ n _ _ _ hn hl,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hr2 : ((ρ : ℚ) + 2) ≠ 0 := by positivity
  have hr1 : ((ρ : ℚ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, ← sum_tau_mul_two, eq_div_iff (by positivity), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ l + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpos : ((ρ + 2).descFactorial j : ℚ) ≠ 0 := by
    have : 0 < (ρ + 2).descFactorial j := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this.ne'
  have h1 := descFactorial_ratio_one (ρ + 1) j (by omega)
  have h1' : ((ρ + 1).descFactorial j : ℚ) / ((ρ + 2).descFactorial j : ℚ)
      = 1 - (j : ℚ) / ((ρ : ℚ) + 2) := by
    rw [h1]; push_cast; ring
  rw [div_self hpos, h1', descFactorial_ratio_two ρ j (by omega)]
  field_simp
  ring

/-- The bridge: the three values of `κ ν` in terms of `alpha`, `beta`, `gamma`. -/
theorem bridge (n l : ℕ) (hn : 5 ≤ n) (hl : 2 ≤ l) (hln : l + 2 ≤ n) :
    kap n l (n - 2) * nuQ n l (n - 2) (n - 2) = alpha n l ∧
    kap n l (n - 2) * nuQ n l (n - 2) (n - 3) = alpha n l - beta n l ∧
    kap n l (n - 2) * nuQ n l (n - 2) (n - 4) = alpha n l - 2 * beta n l + gamma n l := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, n = ρ + 4 := ⟨n - 4, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
  have hn0 : ρ + 4 ≠ 0 := by omega
  have e2 : ρ + 4 - 2 = ρ + 2 := by omega
  have e3 : ρ + 4 - 3 = ρ + 1 := by omega
  have e4 : ρ + 4 - 4 = ρ := by omega
  rw [e2, e3, e4]
  have b0 := bridge0 (ρ + 4) (l + 2) (ρ + 2) hn0 (by omega)
  have b1 := bridge1 (ρ + 4) (l + 1) (ρ + 1) hn0 (by omega)
  have b2 := bridge2 (ρ + 4) l ρ hn0 (by omega)
  have ha : alpha (ρ + 4) (l + 2) = cc (ρ + 4) (ρ + 2) (l + 2) := by
    unfold alpha
    have := rr_eq_cc (ρ + 4) 0 (by omega) (l + 2) (by omega)
    rw [this]
    have hf : ((l + 2).factorial : ℚ) ≠ 0 := by positivity
    rw [show ρ + 4 - 2 - 0 = ρ + 2 by omega]
    field_simp
  have hb : beta (ρ + 4) (l + 2)
      = ((ρ + 4 : ℕ) : ℚ) / (((ρ + 1 : ℕ) : ℚ) + 1) * cc (ρ + 4) (ρ + 1) (l + 1) := by
    unfold beta
    have := rr_eq_cc (ρ + 4) 1 (by omega) (l + 1) (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ _)), show l + 2 - 1 = l + 1 by omega, this]
    have hf : ((l + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [show ρ + 4 - 2 - 1 = ρ + 1 by omega,
      show ((ρ + 4 : ℕ) : ℚ) - 2 = ((ρ + 1 : ℕ) : ℚ) + 1 by push_cast; ring]
    field_simp
  have hc : gamma (ρ + 4) (l + 2)
      = ((ρ + 4 : ℕ) : ℚ) ^ 2 / (((ρ : ℚ) + 2) * ((ρ : ℚ) + 1)) * cc (ρ + 4) ρ l := by
    unfold gamma
    have := rr_eq_cc (ρ + 4) 2 (by omega) l (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ _)), show l + 2 - 2 = l by omega, this]
    have hf : (l.factorial : ℚ) ≠ 0 := by positivity
    rw [show ρ + 4 - 2 - 2 = ρ by omega,
      show ((ρ + 4 : ℕ) : ℚ) - 2 = (ρ : ℚ) + 2 by push_cast; ring,
      show ((ρ + 4 : ℕ) : ℚ) - 3 = (ρ : ℚ) + 1 by push_cast; ring]
    field_simp
  rw [ha, hb, hc]
  refine ⟨b0, ?_, ?_⟩
  · linear_combination b0 - b1
  · linear_combination b0 - 2 * b1 + b2

end Tail
end Minc24
