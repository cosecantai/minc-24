/-
Orders `n ≥ 625`, Step 3: lower bounds for the floor `Ffloor n H q`.
-/
import Minc24.Large.TailUB

open Finset

namespace Minc24
namespace Large

theorem factorial_lb {n : ℕ} (hn : 625 ≤ n) : 30000 * n ^ 2 ≤ (n + 1).factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 622 ≤ m := by omega
  have h1 : 1 ≤ m.factorial := Nat.factorial_pos m
  have h2 : 30000 ≤ (m + 2) * ((m + 1) * m.factorial) := by
    have : 30000 ≤ (m + 2) * (m + 1) := by nlinarith
    calc 30000 ≤ (m + 2) * (m + 1) := this
      _ = (m + 2) * ((m + 1) * 1) := by ring
      _ ≤ (m + 2) * ((m + 1) * m.factorial) := by gcongr
  rw [show m + 3 + 1 = (m + 3) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ]
  calc 30000 * (m + 3) ^ 2 ≤ (m + 3 + 1) * ((m + 2 + 1) * 30000) := by nlinarith
    _ ≤ (m + 3 + 1) * ((m + 2 + 1) * ((m + 1 + 1) * ((m + 1) * m.factorial))) := by gcongr

/-- `3/(n+1)! ≤ 10⁻⁴/d²`. -/
theorem phi_le {n : ℕ} (hn : 625 ≤ n) :
    (3 : ℝ) / ((n + 1).factorial : ℝ) ≤ (1 / 10000) / ((n : ℝ) - 1) ^ 2 := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have h := factorial_lb hn
  have h' : (30000 : ℝ) * (n : ℝ) ^ 2 ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast h
  have hd : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hf : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  rw [div_le_div_iff₀ hf hd]
  nlinarith

theorem phi_nonneg (n : ℕ) : (0 : ℝ) ≤ 3 / ((n + 1).factorial : ℝ) := by positivity

section aCoef

theorem aCoef_two {n : ℕ} (hn : 4 ≤ n) : aCoef n 2 = (n : ℝ) / ((n : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold aCoef
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have h1 : ((m : ℝ) + 2 - 1) ≠ 0 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  push_cast
  field_simp
  ring

theorem aCoef_three {n : ℕ} (hn : 4 ≤ n) :
    aCoef n 3 = (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold aCoef
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ((m : ℝ) + 3 - 1) ≠ 0 := by linarith
  have h2 : ((m : ℝ) + 3 - 2) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

theorem aCoef_four {n : ℕ} (hn : 4 ≤ n) :
    aCoef n 4 = (n : ℝ) ^ 3 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold aCoef
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ((m : ℝ) + 4 - 1) ≠ 0 := by linarith
  have h2 : ((m : ℝ) + 4 - 2) ≠ 0 := by linarith
  have h3 : ((m : ℝ) + 4 - 3) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

theorem ratio4 {x : ℝ} (hx : 625 ≤ x) : x / (x - 3) ≤ 625 / 622 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- `a₄ ≤ 625³/(624·623·622)`. -/
theorem aCoef_four_le {n : ℕ} (hn : 625 ≤ n) :
    0 ≤ aCoef n 4 ∧ aCoef n 4 ≤ 625 ^ 3 / (624 * 623 * 622) := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  rw [aCoef_four (by omega)]
  have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have e : (n : ℝ) ^ 3 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
      = (n : ℝ) / ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / ((n : ℝ) - 3)) := by
    field_simp
  rw [e]
  have r1 := ratio1 hn'
  have r2 := ratio2 hn'
  have r4 := ratio4 hn'
  have p1 : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
  have p2 : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 2) := by positivity
  have p3 : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 3) := by positivity
  refine ⟨by positivity, ?_⟩
  calc (n : ℝ) / ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 2)) * ((n : ℝ) / ((n : ℝ) - 3))
      ≤ 625 / 624 * (625 / 623) * (625 / 622) :=
        mul_le_mul (mul_le_mul r1 r2 p2 (by norm_num)) r4 p3 (by norm_num)
    _ = 625 ^ 3 / (624 * 623 * 622) := by norm_num

end aCoef

/-! ### `τ - 1` -/

theorem exp_cubic_bound {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
  have h := Real.exp_bound' h1 h2 (n := 3) (by norm_num)
  have e : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  have e2 : x ^ 3 * ((3 : ℕ) + 1 : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℕ)) = 2 / 9 * x ^ 3 := by
    simp [Nat.factorial]; ring
  rw [e2] at h
  exact h

theorem cubic_num {w v : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 624) (hv : 0 ≤ v)
    (hvw : v ≤ w / 2 + w ^ 2 / 10000) :
    v + v ^ 2 / 2 + 2 / 9 * v ^ 3 ≤ w / 2 + 13 / 100 * w ^ 2 := by
  have hv1 : v ≤ 5001 / 10000 * w := by nlinarith
  have hv2 : v ^ 2 ≤ (5001 / 10000) ^ 2 * w ^ 2 := by nlinarith
  have hw2 : 0 ≤ w ^ 2 := by positivity
  have hv3 : v ^ 3 ≤ (5001 / 10000) ^ 3 * w ^ 2 * (1 / 624) := by
    have a1 : v ^ 3 ≤ (5001 / 10000 * w) * ((5001 / 10000) ^ 2 * w ^ 2) := by
      have : v ^ 3 = v * v ^ 2 := by ring
      rw [this]
      exact mul_le_mul hv1 hv2 (by positivity) (by positivity)
    have a2 : w * w ^ 2 ≤ 1 / 624 * w ^ 2 := mul_le_mul_of_nonneg_right hw' hw2
    nlinarith
  nlinarith

theorem tau_sub_one_le (htau : TauStatement) {n : ℕ} (hn : 625 ≤ n) :
    tau n - 1 ≤ 1 / (2 * ((n : ℝ) - 1)) + 13 / 100 / ((n : ℝ) - 1) ^ 2 := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbound : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) - 1)) + 13 / 100 / ((n : ℝ) - 1) ^ 2 := by positivity
  by_cases ht : tau n ≤ 1
  · linarith
  · rw [not_le] at ht
    have htpos : 0 < tau n := by linarith
    have hlog := htau n (by omega)
    set v := 1 / (2 * ((n : ℝ) - 1)) + 3 / ((n + 1).factorial : ℝ) with hv
    set w := 1 / ((n : ℝ) - 1) with hw
    have hw0 : 0 < w := by positivity
    have hw1 : w ≤ 1 / 624 := by
      rw [hw]; apply one_div_le_one_div_of_le (by norm_num); linarith
    have hphi := phi_le hn
    have hphi0 := phi_nonneg n
    have hv0 : 0 ≤ v := by positivity
    have hvw : v ≤ w / 2 + w ^ 2 / 10000 := by
      have e1 : 1 / (2 * ((n : ℝ) - 1)) = w / 2 := by rw [hw]; field_simp
      have e2 : (1 / 10000) / ((n : ℝ) - 1) ^ 2 = w ^ 2 / 10000 := by rw [hw]; field_simp
      rw [hv, e1]; linarith
    have hv1 : v ≤ 1 := by nlinarith
    have hexp : tau n ≤ Real.exp v := by
      rw [← Real.exp_log htpos]
      exact Real.exp_le_exp.mpr hlog
    have h3 := exp_cubic_bound hv0 hv1
    have h4 := cubic_num hw0 hw1 hv0 hvw
    have e1 : 1 / (2 * ((n : ℝ) - 1)) = w / 2 := by rw [hw]; field_simp
    have e3 : 13 / 100 / ((n : ℝ) - 1) ^ 2 = 13 / 100 * w ^ 2 := by rw [hw]; field_simp
    rw [e1, e3]
    linarith

/-! ### The floor -/

theorem M3_term {x H : ℝ} (hx : 625 ≤ x) (hH : 0 ≤ H) :
    2 * (x ^ 2 / ((x - 1) * (x - 2)))
        * ((-(x - 1) * (1 - 2 / x) + 6 * H / x) / (x - 1) ^ 3)
        / (3 * ((x - 1 + 2 * H) / (x - 1) ^ 2))
      = -(2 / 3) * (x / (x - 1)) / (x - 1 + 2 * H)
        + 4 * x * H / ((x - 2) * (x - 1) ^ 2 * (x - 1 + 2 * H)) := by
  have h0 : x ≠ 0 := by linarith
  have h1 : x - 1 ≠ 0 := by linarith
  have h2 : x - 2 ≠ 0 := by linarith
  have hD : x - 1 + 2 * H ≠ 0 := by linarith
  field_simp
  ring

/-- Equation (9.3): the floor is at least `(H - 0.30)/(d + 2H) - (5a₄/4) q`. -/
theorem Ffloor_ge (htau : TauStatement) {n : ℕ} (hn : 625 ≤ n) {H q : ℝ} (hH : 1 ≤ H)
    (hq : 0 ≤ q) :
    (H - 3 / 10) / ((n : ℝ) - 1 + 2 * H) - 5 / 4 * (625 ^ 3 / (624 * 623 * 622)) * q
      ≤ Ffloor n H q := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hD : (0 : ℝ) < (n : ℝ) - 1 + 2 * H := by linarith
  have hu : 0 < uOf n H := by unfold uOf; positivity
  obtain ⟨ha40, ha4⟩ := aCoef_four_le hn
  have htau' := tau_sub_one_le htau hn
  -- the τ term
  have t1 : (tau n - 1) / uOf n H ≤ (((n : ℝ) - 1) / 2 + 13 / 100) / ((n : ℝ) - 1 + 2 * H) := by
    calc (tau n - 1) / uOf n H
        ≤ (1 / (2 * ((n : ℝ) - 1)) + 13 / 100 / ((n : ℝ) - 1) ^ 2) / uOf n H :=
          div_le_div_of_nonneg_right htau' hu.le
      _ = (((n : ℝ) - 1) / 2 + 13 / 100) / ((n : ℝ) - 1 + 2 * H) := by
          unfold uOf; field_simp
  -- the cubic term
  have t3 : -(2 / 3) * ((n : ℝ) / ((n : ℝ) - 1)) / ((n : ℝ) - 1 + 2 * H)
      ≤ 2 * aCoef n 3 * M3minus n H / (3 * uOf n H) := by
    rw [aCoef_three (by omega)]
    unfold M3minus uOf
    rw [M3_term hn' (by linarith)]
    have : (0 : ℝ) ≤ 4 * (n : ℝ) * H
        / (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 2 * ((n : ℝ) - 1 + 2 * H)) := by
      apply div_nonneg
      · nlinarith
      · have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        positivity
    linarith
  -- the quartic term
  have hM4 : 0 ≤ M4minus n H := by
    unfold M4minus
    apply div_nonneg _ (by positivity)
    have : (0 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 3 := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) * (((n : ℝ) - 1) / n) ^ 4 := by positivity
    linarith
  have t4 : -(5 / 4 * (625 ^ 3 / (624 * 623 * 622)) * q)
      ≤ aCoef n 4 * (uOf n H / 8 - 5 * q / 4 + 3 * M4minus n H / (2 * uOf n H)) := by
    have p1 : 0 ≤ aCoef n 4 * (uOf n H / 8 + 3 * M4minus n H / (2 * uOf n H)) := by positivity
    have p2 : aCoef n 4 * q ≤ 625 ^ 3 / (624 * 623 * 622) * q :=
      mul_le_mul_of_nonneg_right ha4 hq
    have e : aCoef n 4 * (uOf n H / 8 - 5 * q / 4 + 3 * M4minus n H / (2 * uOf n H))
        = aCoef n 4 * (uOf n H / 8 + 3 * M4minus n H / (2 * uOf n H))
          - 5 / 4 * (aCoef n 4 * q) := by ring
    rw [e]; linarith
  -- assemble
  set ρ := (n : ℝ) / ((n : ℝ) - 1) with hρ
  have hρd : ρ * ((n : ℝ) - 1) = n := by rw [hρ]; field_simp
  have hρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ hd]; linarith
  have hρ2 : ρ ≤ 625 / 624 := ratio1 hn'
  have main : (H - 3 / 10) / ((n : ℝ) - 1 + 2 * H)
      ≤ ρ / 2 - (((n : ℝ) - 1) / 2 + 13 / 100) / ((n : ℝ) - 1 + 2 * H)
        + -(2 / 3) * ρ / ((n : ℝ) - 1 + 2 * H) := by
    have e : ρ / 2 - (((n : ℝ) - 1) / 2 + 13 / 100) / ((n : ℝ) - 1 + 2 * H)
        + -(2 / 3) * ρ / ((n : ℝ) - 1 + 2 * H)
        = (ρ * ((n : ℝ) - 1 + 2 * H) / 2 - (((n : ℝ) - 1) / 2 + 13 / 100) - 2 / 3 * ρ)
          / ((n : ℝ) - 1 + 2 * H) := by
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hD.le
    have hprod : 0 ≤ (ρ - 1) * H := mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold Ffloor
  rw [aCoef_two (by omega)]
  linarith

/-- The case `ξ ≤ 1/10` of Step 3: `F > 0.57 ξ`. -/
theorem Ffloor_small (htau : TauStatement) {n : ℕ} (hn : 625 ≤ n) {H q : ℝ} (hH : 1 ≤ H)
    (hHn : H ≤ (n : ℝ) / 10) (hq : 0 ≤ q) (hq3 : q ≤ 3 * H / ((n : ℝ) - 1) ^ 2) :
    57 / 100 * (H / n) < Ffloor n H q := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hD : (0 : ℝ) < (n : ℝ) - 1 + 2 * H := by linarith
  have h := Ffloor_ge htau hn hH hq
  have hξ : 0 < H / n := by positivity
  -- first term
  have t1 : 7 / 12 * (H / n) ≤ (H - 3 / 10) / ((n : ℝ) - 1 + 2 * H) := by
    rw [le_div_iff₀ hD]
    have e : 7 / 12 * (H / n) * ((n : ℝ) - 1 + 2 * H)
        = 7 / 12 * H * (((n : ℝ) - 1 + 2 * H) / n) := by ring
    rw [e]
    have hr : ((n : ℝ) - 1 + 2 * H) / n ≤ 12 / 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have : 7 / 12 * H * (((n : ℝ) - 1 + 2 * H) / n) ≤ 7 / 12 * H * (12 / 10) :=
      mul_le_mul_of_nonneg_left hr (by linarith)
    linarith
  -- second term
  have t2 : 5 / 4 * (625 ^ 3 / (624 * 623 * 622)) * q ≤ 4 / 625 * (H / n) := by
    have r1 := ratio1 hn'
    have hρ0 : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by positivity
    have hρsq : ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 ≤ (625 / 624) ^ 2 := pow_le_pow_left₀ hρ0 r1 2
    have e : 3 * H / ((n : ℝ) - 1) ^ 2
        = 3 * (H / n) * (((n : ℝ) / ((n : ℝ) - 1)) ^ 2 / n) := by
      field_simp
    have hinv : ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 / n ≤ (625 / 624) ^ 2 / 625 := by
      apply div_le_div₀ (by norm_num) hρsq (by norm_num) hn'
    have hq' : q ≤ 3 * (H / n) * ((625 / 624) ^ 2 / 625) := by
      rw [e] at hq3
      exact hq3.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    nlinarith
  linarith

/-- The case `ξ ≥ c ≥ 1/10` of Step 3. -/
theorem Ffloor_big (htau : TauStatement) {n : ℕ} (hn : 625 ≤ n) {H q c : ℝ} (hc : 1 / 10 ≤ c)
    (hHn : c * n ≤ H) (hq : 0 ≤ q) (hq1 : q ≤ 101 / 100 / n) :
    199 / 200 * (c / (1 + 2 * c)) - 13 / 10 / 625 ≤ Ffloor n H q := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hH60 : 60 ≤ H := by nlinarith
  have hH : 1 ≤ H := by linarith
  have hD : (0 : ℝ) < (n : ℝ) - 1 + 2 * H := by linarith
  have h := Ffloor_ge htau hn hH hq
  have t1 : 199 / 200 * (c / (1 + 2 * c)) ≤ (H - 3 / 10) / ((n : ℝ) - 1 + 2 * H) := by
    have hc0 : 0 < 1 + 2 * c := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hc0 hD]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ c by linarith) (show (0 : ℝ) ≤ H - 60 by linarith)]
  have t2 : 5 / 4 * (625 ^ 3 / (624 * 623 * 622)) * q ≤ 13 / 10 / 625 := by
    have hq2 : q ≤ 101 / 100 / 625 := by
      refine hq1.trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
    nlinarith
  linarith

end Large
end Minc24
