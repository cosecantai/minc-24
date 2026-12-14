/-
Real-analytic facts used by the certificate for `9 ≤ n ≤ 624`: closed forms of `a_2, a_3, a_4`,
monotonicity of the floor `F(H,q)` in `H`, and the shape of the tail bound `R(u,q,e)`.
-/
import Minc24.Energy

open Finset

namespace Minc24
namespace Finite

/-- Monotonicity of a linear fractional function. -/
theorem linfrac_mono {A c d H H' : ℝ} (hd : 0 < d) (hH : 0 ≤ H) (hHH' : H ≤ H')
    (hc : 2 * A ≤ c * d) :
    (A + c * H) / (d + 2 * H) ≤ (A + c * H') / (d + 2 * H') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hHH')]

theorem aCoef_two {n : ℕ} (hn : 4 ≤ n) : aCoef n 2 = (n : ℝ) / ((n : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold aCoef
  have h1 : m + 4 - 2 = m + 2 := by omega
  rw [h1]
  simp only [Nat.factorial_succ]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 4 - 1) ≠ 0 := by linarith
  field_simp
  ring

theorem aCoef_three {n : ℕ} (hn : 4 ≤ n) :
    aCoef n 3 = (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold aCoef
  have h1 : m + 4 - 3 = m + 1 := by omega
  rw [h1]
  simp only [Nat.factorial_succ]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 4 - 1) ≠ 0 := by linarith
  have h3 : ((m : ℝ) + 4 - 2) ≠ 0 := by linarith
  field_simp
  ring

theorem aCoef_four {n : ℕ} (hn : 4 ≤ n) :
    aCoef n 4 = (n : ℝ) ^ 3 / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  unfold aCoef
  have h1 : m + 4 - 4 = m := by omega
  rw [h1]
  simp only [Nat.factorial_succ]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m : ℝ) + 4 - 1) ≠ 0 := by linarith
  have h3 : ((m : ℝ) + 4 - 2) ≠ 0 := by linarith
  have h4 : ((m : ℝ) + 4 - 3) ≠ 0 := by linarith
  field_simp
  ring

theorem aCoef_nonneg (n k : ℕ) : 0 ≤ aCoef n k := by
  unfold aCoef
  positivity

theorem uOf_mono {n : ℕ} (hn : 2 ≤ n) {H H' : ℝ} (h : H ≤ H') : uOf n H ≤ uOf n H' := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold uOf
  have hd : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
  gcongr

theorem uOf_pos' {n : ℕ} (hn : 2 ≤ n) {H : ℝ} (hH : 0 ≤ H) : 0 < uOf n H := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold uOf
  apply div_pos <;> nlinarith

theorem M3_div_u {n : ℕ} (hn : 2 ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    M3minus n H / uOf n H
      = 1 / ((n : ℝ) - 1) * ((-((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) + 6 / (n : ℝ) * H)
          / (((n : ℝ) - 1) + 2 * H)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hdH : ((n : ℝ) - 1) + 2 * H ≠ 0 := by linarith
  unfold M3minus uOf
  field_simp

theorem M4_div_u {n : ℕ} (hn : 2 ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    M4minus n H / uOf n H
      = 1 / ((n : ℝ) - 1) ^ 2 * ((((n : ℝ) * (((n : ℝ) - 1) / n) ^ 4 + ((n : ℝ) - 1) / (n : ℝ) ^ 3)
          + 2 * H) / (((n : ℝ) - 1) + 2 * H)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hdH : ((n : ℝ) - 1) + 2 * H ≠ 0 := by linarith
  unfold M4minus uOf
  field_simp

/-- For fixed `q` the floor `F(H,q)` is nondecreasing in `H` (when `τ ≥ 1`). -/
theorem Ffloor_mono {n : ℕ} (hn : 2 ≤ n) (htau : 1 ≤ tau n) {H H' : ℝ} (hH : 0 ≤ H)
    (hHH' : H ≤ H') (q : ℝ) : Ffloor n H q ≤ Ffloor n H' q := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hH' : 0 ≤ H' := hH.trans hHH'
  have hu := uOf_pos' hn hH
  have hu' := uOf_pos' hn hH'
  have huu := uOf_mono hn hHH'
  have h1 : (tau n - 1) / uOf n H' ≤ (tau n - 1) / uOf n H :=
    div_le_div_of_nonneg_left (by linarith) hu huu
  have h3 : M3minus n H / uOf n H ≤ M3minus n H' / uOf n H' := by
    rw [M3_div_u hn hH, M3_div_u hn hH']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply linfrac_mono hd hH hHH'
    have e1 : 0 ≤ 6 / (n : ℝ) * ((n : ℝ) - 1) := by positivity
    have e2 : 0 ≤ 1 - 2 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn0]; exact h2
    nlinarith
  have h4 : M4minus n H / uOf n H ≤ M4minus n H' / uOf n H' := by
    rw [M4_div_u hn hH, M4_div_u hn hH']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply linfrac_mono hd hH hHH'
    have e1 : (n : ℝ) * (((n : ℝ) - 1) / n) ^ 4 + ((n : ℝ) - 1) / (n : ℝ) ^ 3 ≤ (n : ℝ) - 1 := by
      have : (n : ℝ) * (((n : ℝ) - 1) / n) ^ 4 + ((n : ℝ) - 1) / (n : ℝ) ^ 3
          = ((n : ℝ) - 1) * ((((n : ℝ) - 1) ^ 3 + 1) / (n : ℝ) ^ 3) := by
        field_simp
      rw [this]
      apply mul_le_of_le_one_right hd.le
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have ha3 := aCoef_nonneg n 3
  have ha4 := aCoef_nonneg n 4
  have e : ∀ K : ℝ, Ffloor n K q = aCoef n 2 / 2 - (tau n - 1) / uOf n K
      + 2 * aCoef n 3 / 3 * (M3minus n K / uOf n K)
      + aCoef n 4 * (uOf n K / 8 - 5 * q / 4 + 3 / 2 * (M4minus n K / uOf n K)) := by
    intro K
    unfold Ffloor
    ring
  rw [e H, e H']
  have g3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * aCoef n 3 / 3 by positivity)
  have g4 : uOf n H / 8 - 5 * q / 4 + 3 / 2 * (M4minus n H / uOf n H)
      ≤ uOf n H' / 8 - 5 * q / 4 + 3 / 2 * (M4minus n H' / uOf n H') := by linarith
  have g4' := mul_le_mul_of_nonneg_left g4 ha4
  linarith

/-! ### The tail -/

theorem tailCoefP_nonneg {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : 0 ≤ tailCoefP n l := by
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  unfold tailCoefP
  exact mul_nonneg (div_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))
    (le_max_right _ _)

theorem tailCoefQ_nonneg {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : 0 ≤ tailCoefQ n l := by
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  unfold tailCoefQ
  exact mul_nonneg (div_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))
    (le_max_right _ _)

theorem tailCoefS_nonneg {n : ℕ} (hn : 1 ≤ n) (l : ℕ) : 0 ≤ tailCoefS n l := by
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  unfold tailCoefS
  exact mul_nonneg (div_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity))
    (le_max_right _ _)

/-- The polynomial `∑_l c_l e^{l-2}` over `3 ≤ l ≤ n-2`. -/
noncomputable def tailPoly (cf : ℕ → ℚ) (n : ℕ) (e : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 3 (n - 2), (cf l : ℝ) * e ^ (l - 2)

theorem Rtail_eq (n : ℕ) (u q e : ℝ) :
    Rtail n u q e = tailPoly (tailCoefP n) n e * e ^ 2 + tailPoly (tailCoefQ n) n e * q
      + tailPoly (tailCoefS n) n e * u := by
  unfold Rtail tailTerm tailPoly
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem tailPoly_nonneg {cf : ℕ → ℚ} (hcf : ∀ l, 0 ≤ cf l) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    0 ≤ tailPoly cf n e := by
  unfold tailPoly
  apply Finset.sum_nonneg
  intro l _
  have : (0 : ℝ) ≤ cf l := by exact_mod_cast hcf l
  positivity

/-- `R(u,q,e)` is bounded by upper bounds of the three polynomials, of `u`. -/
theorem Rtail_le {n : ℕ} (hn : 1 ≤ n) {u u' q e Ph Qh Sh : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q)
    (hu : u ≤ u') (hu' : 0 ≤ u') (hP : tailPoly (tailCoefP n) n e ≤ Ph)
    (hQ : tailPoly (tailCoefQ n) n e ≤ Qh) (hS : tailPoly (tailCoefS n) n e ≤ Sh) :
    Rtail n u q e ≤ Ph * e ^ 2 + Qh * q + Sh * u' := by
  rw [Rtail_eq]
  have h1 : tailPoly (tailCoefP n) n e * e ^ 2 ≤ Ph * e ^ 2 :=
    mul_le_mul_of_nonneg_right hP (by positivity)
  have h2 : tailPoly (tailCoefQ n) n e * q ≤ Qh * q := mul_le_mul_of_nonneg_right hQ hq
  have h3 : tailPoly (tailCoefS n) n e * u ≤ Sh * u' :=
    (mul_le_mul_of_nonneg_left hu (tailPoly_nonneg (tailCoefS_nonneg hn) n he)).trans
      (mul_le_mul_of_nonneg_right hS hu')
  linarith

end Finite
end Minc24
