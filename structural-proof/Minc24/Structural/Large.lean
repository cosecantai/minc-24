/-
Section 7 of the structural proof: orders `n ≥ 200` (Proposition 7.5, the three-step
contraction).
-/
import Minc24.Structural.Large.Apriori
import Minc24.Structural.Large.Table

open Finset Matrix

namespace Minc24
namespace Structural
namespace Large

/-- The scaling factor `√(199/d)`. -/
noncomputable def sfac (n : ℕ) : ℝ := Real.sqrt (199 / ((n : ℝ) - 1))

theorem sfac_nonneg (n : ℕ) : 0 ≤ sfac n := Real.sqrt_nonneg _

theorem sfac_sq {n : ℕ} (hn : 200 ≤ n) : sfac n ^ 2 = 199 / ((n : ℝ) - 1) := by
  have hd := d_ge hn
  unfold sfac
  rw [Real.sq_sqrt (by apply div_nonneg <;> linarith)]

theorem sfac_le_one {n : ℕ} (hn : 200 ≤ n) : sfac n ≤ 1 := by
  have hd := d_ge hn
  unfold sfac
  rw [Real.sqrt_le_one, div_le_one (by linarith)]
  exact hd

/-- The cubic term of `𝓛`, times `d`, is at most its value at `n = 200`. -/
theorem cubic_le {n : ℕ} (hn : 200 ≤ n) :
    2 * aCoef n 3 / (3 * (n : ℝ)) ≤ (2 / 3 * (200 / 198)) / ((n : ℝ) - 1) := by
  have hd := d_ge hn
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 2 ≠ 0 := by linarith
  have e : 2 * aCoef n 3 / (3 * (n : ℝ)) = (2 / 3 * ((n : ℝ) / ((n : ℝ) - 2))) / ((n : ℝ) - 1) := by
    rw [aCoef_three' (by omega)]
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have : (n : ℝ) / ((n : ℝ) - 2) ≤ 200 / 198 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- Lemma 7.4, first line. -/
theorem Lloss_step1 {n : ℕ} (hn : 200 ≤ n) : Lloss n (1 / 3) (1 / 14) ≤ 1 / 5 := by
  have hd := d_ge hn
  have h := Lloss_scale hn (R := 1 / 3) (m := 1 / 14) (s := 1) (by norm_num) le_rfl
    (by norm_num) zero_le_one le_rfl
  rw [mul_one, mul_one, one_pow, one_mul] at h
  have h1 := cubic_le hn
  have h2 : (2 / 3 * (200 / 198)) / ((n : ℝ) - 1) ≤ (2 / 3 * (200 / 198)) / 199 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have h3 := Lrest_step1
  norm_num at h2 h3
  linarith

/-- Lemma 7.4, second and third lines: after scaling `R` and `m` by `√(199/d)`. -/
theorem Lloss_scaled_le {n : ℕ} (hn : 200 ≤ n) {R m ℓ : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1 / 3)
    (hm : 0 ≤ m) (hℓ : Lrest R m ≤ ℓ) :
    Lloss n (R * sfac n) (m * sfac n) ≤ (2 / 3 * (200 / 198) + 199 * ℓ) / ((n : ℝ) - 1) := by
  have hd := d_ge hn
  have h := Lloss_scale hn hR hR1 hm (sfac_nonneg n) (sfac_le_one hn)
  rw [sfac_sq hn] at h
  have h1 := cubic_le hn
  have h2 : 199 / ((n : ℝ) - 1) * Lrest R m ≤ 199 / ((n : ℝ) - 1) * ℓ :=
    mul_le_mul_of_nonneg_left hℓ (by apply div_nonneg <;> linarith)
  have e : (2 / 3 * (200 / 198) + 199 * ℓ) / ((n : ℝ) - 1)
      = (2 / 3 * (200 / 198)) / ((n : ℝ) - 1) + 199 / ((n : ℝ) - 1) * ℓ := by ring
  rw [e]
  linarith

/-- Solving the squeeze inequality for the cost. -/
theorem squeeze_solve {d H c u a2 L : ℝ} (hd : 0 < d) (hu : u = (d + 2 * H) / d ^ 2)
    (ha : a2 = (d + 1) / d) (hu0 : 0 ≤ u) (hL : L ≤ c / d)
    (h : u * (a2 / 2 - L) ≤ 1 / (2 * d) + 1 / (2 * d ^ 2)) :
    (d + 2 * H) * (d + 1 - 2 * c) ≤ d * (d + 1) := by
  have h1 : u * (a2 / 2 - c / d) ≤ 1 / (2 * d) + 1 / (2 * d ^ 2) := by
    have := mul_le_mul_of_nonneg_left hL hu0
    linarith
  subst hu ha
  have hd0 : d ≠ 0 := hd.ne'
  have e1 : (d + 2 * H) / d ^ 2 * ((d + 1) / d / 2 - c / d)
      = (d + 2 * H) * (d + 1 - 2 * c) / (2 * d ^ 3) := by
    field_simp
  have e2 : 1 / (2 * d) + 1 / (2 * d ^ 2) = d * (d + 1) / (2 * d ^ 3) := by
    field_simp
  rw [e1, e2] at h1
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h1

theorem solve2 {d H : ℝ} (hd : 199 ≤ d) (hH : 5 ≤ H)
    (key : (d + 2 * H) * (d + 1 - 2 * (383 / 100)) ≤ d * (d + 1)) : False := by
  have h5 : (d + 2 * 5) * (d + 1 - 2 * (383 / 100)) ≤ (d + 2 * H) * (d + 1 - 2 * (383 / 100)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 := h5.trans key
  nlinarith

theorem solve3 {d H : ℝ} (hd : 199 ≤ d) (hH : 1 ≤ H)
    (key : (d + 2 * H) * (d + 1 - 2 * (83 / 100)) ≤ d * (d + 1)) : False := by
  have h5 : (d + 2 * 1) * (d + 1 - 2 * (83 / 100)) ≤ (d + 2 * H) * (d + 1 - 2 * (83 / 100)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 := h5.trans key
  nlinarith

section Competitor

variable (hbud : BudgetExpStatement) (hexp : ExpansionStatement) (hfa : FloorAStatement)
  (hts : TailSStatement) (henvE : EnvelopeEStatement) (henv : EnvelopeStatement)
  {n : ℕ} (hn : 200 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ)
  (hU : LineSum U (n - 1)) (hper : U.permanent ≤ numDerangements n)

include hexp hfa hts henvE henv hn hU hper in
/-- The inequality (7.5) of the paper. -/
theorem squeeze {R m : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1 / 3) (hm : 0 ≤ m)
    (hr : uOf n (cost U) ≤ R ^ 2) (hrow : ∀ i, ∑ j, Bmat n U i j ^ 2 ≤ m ^ 2)
    (hcol : ∀ j, ∑ i, Bmat n U i j ^ 2 ≤ m ^ 2) :
    uOf n (cost U) * (aCoef n 2 / 2 - Lloss n R m)
      ≤ 1 / (2 * ((n : ℝ) - 1)) + 1 / (2 * ((n : ℝ) - 1) ^ 2) := by
  have hd := d_ge hn
  have h1 := loss hexp hfa hts henvE henv hn U hU hR hR1 hm hr hrow hcol
  have h2 : (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial) ≤ tau n := by
    unfold tau
    have hp : (U.permanent : ℝ) ≤ (numDerangements n : ℝ) := by exact_mod_cast hper
    have hd0 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have h3 := tau_sub_one_le hn
  linarith

theorem mu0_le {n : ℕ} (hn : 200 ≤ n) :
    1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2) ≤ 199 / (196 * ((n : ℝ) - 1)) := by
  have hd := d_ge hn
  rw [div_add_div _ _ (by linarith) (by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
  have h2 : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h2 (show (0 : ℝ) ≤ (n : ℝ) - 1 - 199 by linarith)]

include hbud hexp hfa hts henvE henv hn hU hper in
/-- Step 1: `r² ≤ 2/d + 2/d²`. -/
theorem step1 : uOf n (cost U) ≤ 2 / ((n : ℝ) - 1) + 2 / ((n : ℝ) - 1) ^ 2 := by
  have hd := d_ge hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmu : 1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2) ≤ (1 / 14 : ℝ) ^ 2 := by
    refine (mu0_le hn).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h := squeeze hexp hfa hts henvE henv hn U hU hper (R := 1 / 3) (m := 1 / 14)
    (by norm_num) le_rfl (by norm_num)
    ((uOf_le_ninth hbud hn U hU hper).trans (by norm_num))
    (fun i => (row_energy_le hbud hn U hU hper i).trans hmu)
    (fun j => (col_energy_le hbud hn U hU hper j).trans hmu)
  have hL := Lloss_step1 hn
  have ha : 1 ≤ aCoef n 2 := aCoef_ge_one (by omega)
  have hu0 : 0 ≤ uOf n (cost U) := by
    unfold uOf
    apply div_nonneg _ (sq_nonneg _)
    have : (0 : ℝ) ≤ (cost U : ℝ) := by positivity
    linarith
  have h1 : uOf n (cost U) * (1 / 4) ≤ uOf n (cost U) * (aCoef n 2 / 2 - Lloss n (1 / 3) (1 / 14)) :=
    mul_le_mul_of_nonneg_left (by linarith) hu0
  have e : 2 / ((n : ℝ) - 1) + 2 / ((n : ℝ) - 1) ^ 2
      = 4 * (1 / (2 * ((n : ℝ) - 1)) + 1 / (2 * ((n : ℝ) - 1) ^ 2)) := by
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    norm_num
  rw [e]
  linarith

include hbud hexp hfa hts henvE henv hn hU hper in
/-- Step 2: `V ≤ 8`. -/
theorem step2 : cost U ≤ 4 := by
  have hd := d_ge hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs := sfac_nonneg n
  have hs1 := sfac_le_one hn
  have hs2 := sfac_sq hn
  have hu1 := step1 hbud hexp hfa hts henvE henv hn U hU hper
  have hr : uOf n (cost U) ≤ (1 / 7 * sfac n) ^ 2 := by
    rw [mul_pow, hs2]
    refine hu1.trans ?_
    rw [div_add_div _ _ (by linarith) (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith)]
    have h2 : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h2 (show (0 : ℝ) ≤ (n : ℝ) - 1 - 199 by linarith)]
  have hmu : 1 / ((n : ℝ) - 1) + 11 / (10 * ((n : ℝ) - 1) ^ 2) ≤ (1 / 14 * sfac n) ^ 2 := by
    rw [mul_pow, hs2]
    refine (mu0_le hn).trans (le_of_eq ?_)
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    norm_num
  have h := squeeze hexp hfa hts henvE henv hn U hU hper (R := 1 / 7 * sfac n)
    (m := 1 / 14 * sfac n) (by positivity) (by linarith) (by positivity) hr
    (fun i => (row_energy_le hbud hn U hU hper i).trans hmu)
    (fun j => (col_energy_le hbud hn U hU hper j).trans hmu)
  have hL := Lloss_scaled_le hn (R := 1 / 7) (m := 1 / 14) (by norm_num) (by norm_num)
    (by norm_num) Lrest_step2
  have hL' : Lloss n (1 / 7 * sfac n) (1 / 14 * sfac n) ≤ (383 / 100) / ((n : ℝ) - 1) := by
    refine hL.trans (div_le_div_of_nonneg_right (by norm_num) hd0.le)
  have hu0 : 0 ≤ uOf n (cost U) := by
    unfold uOf
    apply div_nonneg _ (sq_nonneg _)
    have : (0 : ℝ) ≤ (cost U : ℝ) := by positivity
    linarith
  have ha : aCoef n 2 = (((n : ℝ) - 1) + 1) / ((n : ℝ) - 1) := by
    rw [aCoef_two' (by omega)]; ring_nf
  have key := squeeze_solve hd0 (H := (cost U : ℝ)) rfl ha hu0 hL' h
  have hH : (cost U : ℝ) < 5 := by
    by_contra hc
    have hc' : (5 : ℝ) ≤ (cost U : ℝ) := not_lt.mp hc
    exact solve2 hd hc' key
  have : cost U < 5 := by exact_mod_cast hH
  omega

include hbud hexp hfa hts henvE henv hn hU hper in
/-- Step 3: `V < 2`. -/
theorem step3 : cost U = 0 := by
  have hd := d_ge hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hs := sfac_nonneg n
  have hs1 := sfac_le_one hn
  have hs2 := sfac_sq hn
  have hc4 := step2 hbud hexp hfa hts henvE henv hn U hU hper
  have hc4' : (cost U : ℝ) ≤ 4 := by exact_mod_cast hc4
  have hc0 : (0 : ℝ) ≤ (cost U : ℝ) := by positivity
  have hr : uOf n (cost U) ≤ (3 / 40 * sfac n) ^ 2 := by
    rw [mul_pow, hs2]
    unfold uOf
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith)]
    have h2 : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h2 (show (0 : ℝ) ≤ (n : ℝ) - 1 - 199 by linarith)]
  have hline : ∀ c : ℕ, c ≤ cost U →
      (((n : ℝ) - 1) / n + 2 * (c : ℝ)) / ((n : ℝ) - 1) ^ 2 ≤ (1 / 66 * sfac n) ^ 2 := by
    intro c hc
    have hc' : (c : ℝ) ≤ 4 := by exact_mod_cast hc.trans hc4
    have hq : ((n : ℝ) - 1) / n ≤ 1 := by rw [div_le_one hn0]; linarith
    rw [mul_pow, hs2, mul_div_assoc', div_le_div_iff₀ (by positivity) (by linarith)]
    have h2 : 0 ≤ ((n : ℝ) - 1) ^ 2 := sq_nonneg _
    have h3 : (((n : ℝ) - 1) / n + 2 * (c : ℝ)) ≤ 9 := by linarith
    calc (((n : ℝ) - 1) / n + 2 * (c : ℝ)) * ((n : ℝ) - 1)
        ≤ 9 * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_right h3 hd0.le
      _ ≤ (1 / 66) ^ 2 * 199 * ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hrow : ∀ i, ∑ j, Bmat n U i j ^ 2 ≤ (1 / 66 * sfac n) ^ 2 := by
    intro i
    rw [Bmat_row_energy (by omega) U hU i]
    apply hline
    rw [cost_eq_sum_rowCost]
    exact Finset.single_le_sum (f := rowCost U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hcol : ∀ j, ∑ i, Bmat n U i j ^ 2 ≤ (1 / 66 * sfac n) ^ 2 := by
    intro j
    rw [Bmat_col_energy (by omega) U hU j]
    apply hline
    rw [cost_eq_sum_colCost]
    exact Finset.single_le_sum (f := colCost U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h := squeeze hexp hfa hts henvE henv hn U hU hper (R := 3 / 40 * sfac n)
    (m := 1 / 66 * sfac n) (by positivity) (by linarith) (by positivity) hr hrow hcol
  have hL := Lloss_scaled_le hn (R := 3 / 40) (m := 1 / 66) (by norm_num) (by norm_num)
    (by norm_num) Lrest_step3
  have hL' : Lloss n (3 / 40 * sfac n) (1 / 66 * sfac n) ≤ (83 / 100) / ((n : ℝ) - 1) := by
    refine hL.trans (div_le_div_of_nonneg_right (by norm_num) hd0.le)
  have hu0 : 0 ≤ uOf n (cost U) := by
    unfold uOf
    apply div_nonneg _ (sq_nonneg _)
    linarith
  have ha : aCoef n 2 = (((n : ℝ) - 1) + 1) / ((n : ℝ) - 1) := by
    rw [aCoef_two' (by omega)]; ring_nf
  have key := squeeze_solve hd0 (H := (cost U : ℝ)) rfl ha hu0 hL' h
  have hH : (cost U : ℝ) < 1 := by
    by_contra hc
    have hc' : (1 : ℝ) ≤ (cost U : ℝ) := not_lt.mp hc
    exact solve3 hd hc' key
  have : cost U < 1 := by exact_mod_cast hH
  omega

end Competitor

end Large

open Large in
/-- Proposition 7.5: there is no competitor of order `n ≥ 200`. -/
theorem large200 (hbud : BudgetExpStatement) (hexp : ExpansionStatement) (hfa : FloorAStatement)
    (hts : TailSStatement) (henvE : EnvelopeEStatement) (henv : EnvelopeStatement) :
    Large200Statement := by
  intro n hn U hU hcost
  by_contra hlt
  have hper : U.permanent ≤ numDerangements n := not_lt.mp hlt
  have h := step3 hbud hexp hfa hts henvE henv hn U hU hper
  omega

end Structural
end Minc24

#print axioms Minc24.Structural.large200
