/-
Section 9: all orders `n ≥ 625`.

Assuming `per U ≤ D_n` and `H = cost U ≥ 1` we exhibit admissible `q`, `e` with
`Ffloor n H q > Rtail n u q e`, contradicting the core inequality (Corollary 7.2).
The tail is bounded through the `n`-independent recurrence majorant `K` of
`Minc24/Large/Majorant.lean`; the four closed numerical comparisons are `Sbound_case1..4`.
-/
import Minc24.Large.Budgets

open Finset Matrix

namespace Minc24
namespace Large

variable {n : ℕ}

theorem uOf_nonneg (hn : 625 ≤ n) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ uOf n H := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  unfold uOf
  positivity

/-- The core inequality gives `F ≤ R` when `per U ≤ D_n`. -/
theorem core_contra (hcore : CoreStatement) (hn : 625 ≤ n) {U : Matrix (Fin n) (Fin n) ℕ}
    (hU : LineSum U (n - 1)) (hper : U.permanent ≤ numDerangements n) {q e : ℝ}
    (hOp : OpBound (Bmat n U) e)
    (hqr : ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U))
    (hqc : ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U)) :
    Ffloor n (cost U) q ≤ Rtail n (uOf n (cost U)) q e := by
  have h := hcore n U q e (by omega) hU hOp hqr hqc
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hu : 0 < uOf n (cost U) := uOf_pos (by omega) (cost U)
  have hden : (0 : ℝ) ≤ ((n : ℝ) - 1) ^ n * (n.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hd.le n) (Nat.cast_nonneg _)
  have hper' : (U.permanent : ℝ) ≤ (numDerangements n : ℝ) := by exact_mod_cast hper
  have hle : (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * (n.factorial : ℝ)) ≤ tau n := by
    unfold tau
    apply div_le_div_of_nonneg_right _ hden
    exact mul_le_mul_of_nonneg_right hper' (by positivity)
  by_contra hcon
  rw [not_le] at hcon
  have := mul_pos hu (sub_pos.mpr hcon)
  linarith

/-- Case (i): `ξ ≤ 1/10`. -/
theorem final_small (htau : TauStatement) (hn : 625 ≤ n) {H : ℝ} (hH1 : 1 ≤ H)
    (hHn : H ≤ (n : ℝ) / 10) :
    Rtail n (uOf n H) (qOf n H) ((5 / 4 + 2 * Real.sqrt H) / ((n : ℝ) - 1))
      < Ffloor n H (qOf n H) := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨hs, hss, -, -, -, -, -⟩ := sqrt_data hn
  have hyy : Real.sqrt H ^ 2 = H := Real.sq_sqrt (by linarith)
  have hy1 : 1 ≤ Real.sqrt H := Real.one_le_sqrt.mpr hH1
  have hq0 : 0 ≤ qOf n H := qOf_nonneg n (by linarith)
  have hq2 : qOf n H ≤ (1 + 2 * H) / ((n : ℝ) - 1) ^ 2 := min_le_right _ _
  have hq3 : qOf n H ≤ 3 * H / ((n : ℝ) - 1) ^ 2 :=
    hq2.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hu0 : 0 ≤ uOf n H := uOf_nonneg hn (by linarith)
  have he0 : 0 ≤ (5 / 4 + 2 * Real.sqrt H) / ((n : ℝ) - 1) := by positivity
  have hξ : 0 < H / n := by positivity
  obtain ⟨c0, c1, c2, c3⟩ := case_small (s := Real.sqrt n) (y := Real.sqrt H) (q := qOf n H) hs hy1
    (by rw [hyy, hss]; exact hHn) (by rw [hyy, hss]; exact hq3)
  simp only [hss, hyy] at c0 c1 c2 c3
  have hR := Rtail_le hn (u := uOf n H) (q := qOf n H)
    (e := (5 / 4 + 2 * Real.sqrt H) / ((n : ℝ) - 1)) (lam := H / n)
    (θ := 7 / 10) (μ₁ := 62 / 10) (μ₂ := 1 / 4) (μ₃ := 65 / 100)
    he0 hq0 hu0 hξ.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by push_cast; exact c0) (by push_cast; exact c1) (by push_cast; exact c2)
    (by push_cast; unfold uOf; exact c3)
  have hF := Ffloor_small htau hn hH1 hHn hq0 hq3
  have hS : ((Sbound (7 / 10) (62 / 10) (1 / 4) (65 / 100) : ℚ) : ℝ) < 57 / 100 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr Sbound_case1
    refine h.trans_le ?_
    norm_num
  have := mul_lt_mul_of_pos_left hS hξ
  linarith

/-- Cases (ii)–(iv): `ξ ≥ c ≥ 1/10`, `λ = 1`. -/
theorem final_big (htau : TauStatement) (hn : 625 ≤ n) {H e c : ℝ} {θ μ₁ : ℚ}
    (hc : 1 / 10 ≤ c) (hH : c * n ≤ H) (he : 0 ≤ e) (hΘ : e * Real.sqrt n ≤ θ)
    (hθ : (θ : ℝ) ≤ 21 / 10) (hμ : (θ : ℝ) ^ 2 / 2 ≤ μ₁)
    (hus : uOf n H * Real.sqrt n ≤ 166 / 100)
    (hS : ((Sbound θ μ₁ (82 / 1000) (42 / 1000) : ℚ) : ℝ)
      < 199 / 200 * (c / (1 + 2 * c)) - 13 / 10 / 625) :
    Rtail n (uOf n H) (qOf n H) e < Ffloor n H (qOf n H) := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hs, hss, -, -, -, -, -⟩ := sqrt_data hn
  have hH0 : 0 ≤ H := by nlinarith
  have hq0 : 0 ≤ qOf n H := qOf_nonneg n hH0
  have hq1 : qOf n H ≤ 101 / 100 / (n : ℝ) := min_le_left _ _
  have hu0 : 0 ≤ uOf n H := uOf_nonneg hn hH0
  obtain ⟨b1, b2, b3⟩ := case_big (s := Real.sqrt n) (e := e) (q := qOf n H) (u := uOf n H)
    (θ := θ) hs he hΘ hθ (by rw [hss]; exact hq1) hus
  have hθ4 : θ < 4 := by
    have : (θ : ℝ) < 4 := by linarith
    exact_mod_cast this
  have hμ0 : 0 ≤ μ₁ := by
    have : (0 : ℝ) ≤ (μ₁ : ℝ) := le_trans (by positivity) hμ
    exact_mod_cast this
  have hR := Rtail_le hn (u := uOf n H) (q := qOf n H) (e := e) (lam := 1)
    (θ := θ) (μ₁ := μ₁) (μ₂ := 82 / 1000) (μ₃ := 42 / 1000)
    he hq0 hu0 zero_le_one hθ4 hμ0 (by norm_num) (by norm_num)
    hΘ (by rw [one_mul]; exact b1.trans hμ) (by push_cast; linarith) (by push_cast; linarith)
  have hF := Ffloor_big htau hn hc hH hq0 hq1
  linarith

end Large

open Large in
/-- **Section 9.** The strict inequality `per U > D_n` for all orders `n ≥ 625`. -/
theorem large (hcore : CoreStatement) (hB : OpNormBStatement) (hcont : ContinuousStatement)
    (hbud : BudgetStatement) (htau : TauStatement) : LargeStatement := by
  intro n hn U hU hH1
  by_contra hcon
  have hper : U.permanent ≤ numDerangements n := not_lt.mp hcon
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hH1' : (1 : ℝ) ≤ (cost U : ℝ) := by exact_mod_cast hH1
  obtain ⟨hs, hss, -, -, -, -, -⟩ := sqrt_data hn
  obtain ⟨hqr, hqc⟩ := q_admissible hbud hn hU hper
  have hus := uOf_mul_sqrt_le hbud hn hU hper
  have hy0 : 0 ≤ Real.sqrt (cost U : ℝ) := Real.sqrt_nonneg _
  have hyy : Real.sqrt (cost U : ℝ) ^ 2 = (cost U : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have he0 : 0 ≤ (5 / 4 + 2 * Real.sqrt (cost U : ℝ)) / ((n : ℝ) - 1) := by positivity
  rcases le_or_gt (cost U : ℝ) ((n : ℝ) / 10) with h1 | h1
  · -- (i)  ξ ≤ 1/10
    have hOp := opBound_two hB hcont hn hU hH1 (by linarith)
    have hFR := core_contra hcore hn hU hper hOp hqr hqc
    have := final_small htau hn hH1' h1
    linarith
  rcases le_or_gt (cost U : ℝ) ((n : ℝ) / 3) with h2 | h2
  · -- (ii)  1/10 ≤ ξ ≤ 1/3
    have hOp := opBound_two hB hcont hn hU hH1 (by linarith)
    have hFR := core_contra hcore hn hU hper hOp hqr hqc
    have hσ : Real.sqrt (cost U : ℝ) ≤ 5774 / 10000 * Real.sqrt n :=
      le_of_sq_le_mul (c := 1 / 3) (by linarith) (by norm_num) (by norm_num)
        (by rw [hyy, hss]; linarith)
    have hΘ := theta2_le hs hy0 hσ
    rw [hss] at hΘ
    have := final_big htau hn (H := (cost U : ℝ)) (c := 1 / 10) (θ := 123 / 100) (μ₁ := 76 / 100)
      le_rfl (by linarith) he0 (by push_cast; linarith) (by norm_num) (by norm_num) hus
      (by
        have hS := (Rat.cast_lt (K := ℝ)).mpr Sbound_case2
        refine hS.trans_le ?_
        norm_num)
    linarith
  rcases le_or_gt (cost U : ℝ) (3 / 4 * (n : ℝ)) with h3 | h3
  · -- (iii)  1/3 ≤ ξ ≤ 3/4
    have hOp := opBound_two hB hcont hn hU hH1 h3
    have hFR := core_contra hcore hn hU hper hOp hqr hqc
    have hσ : Real.sqrt (cost U : ℝ) ≤ 8661 / 10000 * Real.sqrt n :=
      le_of_sq_le_mul (c := 3 / 4) (by linarith) (by norm_num) (by norm_num)
        (by rw [hyy, hss]; linarith)
    have hΘ := theta2_le hs hy0 hσ
    rw [hss] at hΘ
    have := final_big htau hn (H := (cost U : ℝ)) (c := 1 / 3) (θ := 18 / 10) (μ₁ := 162 / 100)
      (by norm_num) (by linarith) he0 (by push_cast; linarith) (by norm_num) (by norm_num) hus
      (by
        have hS := (Rat.cast_lt (K := ℝ)).mpr Sbound_case3
        refine hS.trans_le ?_
        norm_num)
    linarith
  · -- (iv)  ξ ≥ 3/4
    obtain ⟨e, hOp, hΘ⟩ := opBound_one hB hcont hbud hn hU hper
    have hFR := core_contra hcore hn hU hper hOp hqr hqc
    have := final_big htau hn (H := (cost U : ℝ)) (c := 3 / 4) (θ := 21 / 10) (μ₁ := 221 / 100)
      (by norm_num) h3.le hOp.1 (by push_cast; exact hΘ) (by norm_num) (by norm_num) hus
      (by
        have hS := (Rat.cast_lt (K := ℝ)).mpr Sbound_case4
        refine hS.trans_le ?_
        norm_num)
    linarith

end Minc24

#print axioms Minc24.large
