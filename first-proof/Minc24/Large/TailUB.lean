/-
Orders `n ≥ 625`, Step 4 (tail): the bound `Rtail n u q e ≤ λ · Sbound θ μ₁ μ₂ μ₃`.
-/
import Minc24.Large.Majorant

open Finset

namespace Minc24
namespace Large

/-- A computable partial sum `∑_{i<m} f i`. -/
def psum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => psum f m + f m

theorem psum_eq (f : ℕ → ℚ) (m : ℕ) : psum f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [psum]
  | succ m ih => rw [psum, ih, sum_range_succ]

/-- The `l`-th term (`l = m + 2`) of the `n`-independent majorant of `Rtail / λ`. -/
def Tm (θ μ₁ μ₂ μ₃ : ℚ) (m : ℕ) : ℚ :=
  (625 : ℚ) / 624 / ((m + 4).choose 2 : ℕ) * θ ^ m *
    (μ₁ * K 0 (m + 2) + (625 : ℚ) / 623 * μ₂ * K 1 (m + 1)
      + (625 : ℚ) ^ 2 / (623 * 622) * μ₃ * K 2 m)

/-- Constant of the geometric remainder. -/
def Gc (μ₁ μ₂ μ₃ : ℚ) : ℚ :=
  (625 : ℚ) / 624 / 3403 * (μ₁ / 16 + (625 : ℚ) / 623 * μ₂ / 4 + (625 : ℚ) ^ 2 / (623 * 622) * μ₃)

/-- Geometric remainder for the terms `l ≥ 81`. -/
def Rem (θ μ₁ μ₂ μ₃ : ℚ) : ℚ := Gc μ₁ μ₂ μ₃ * ((θ / 4) ^ 79 / (1 - θ / 4))

/-- Exact partial sum `3 ≤ l ≤ 80` plus the remainder. -/
def Sbound (θ μ₁ μ₂ μ₃ : ℚ) : ℚ := psum (fun i => Tm θ μ₁ μ₂ μ₃ (i + 1)) 78 + Rem θ μ₁ μ₂ μ₃

section sums
variable {θ μ₁ μ₂ μ₃ : ℚ}

theorem Tm_nonneg (hθ : 0 ≤ θ) (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) (h₃ : 0 ≤ μ₃) (m : ℕ) :
    0 ≤ Tm θ μ₁ μ₂ μ₃ m := by
  have hK0 := K_nonneg 0 (m + 2)
  have hK1 := K_nonneg 1 (m + 1)
  have hK2 := K_nonneg 2 m
  unfold Tm
  positivity

theorem Tm_le_geom (hθ : 0 ≤ θ) (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) (h₃ : 0 ≤ μ₃) {m : ℕ}
    (hm : 79 ≤ m) : Tm θ μ₁ μ₂ μ₃ m ≤ Gc μ₁ μ₂ μ₃ * (θ / 4) ^ m := by
  have hK0 := K_le_pow (i := 0) (by norm_num) (m + 2) (by omega)
  have hK1 := K_le_pow (i := 1) (by norm_num) (m + 1) (by omega)
  have hK2 := K_le_pow (i := 2) (by norm_num) m (by omega)
  have hC : (3403 : ℚ) ≤ ((m + 4).choose 2 : ℕ) := by
    have : (83 : ℕ).choose 2 ≤ (m + 4).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h83 : (83 : ℕ).choose 2 = 3403 := by decide
    rw [h83] at this
    exact_mod_cast this
  have hX : μ₁ * K 0 (m + 2) + (625 : ℚ) / 623 * μ₂ * K 1 (m + 1)
        + (625 : ℚ) ^ 2 / (623 * 622) * μ₃ * K 2 m
      ≤ (1 / 4) ^ m * (μ₁ / 16 + (625 : ℚ) / 623 * μ₂ / 4 + (625 : ℚ) ^ 2 / (623 * 622) * μ₃) := by
    have e1 : μ₁ * K 0 (m + 2) ≤ μ₁ * (1 / 4) ^ (m + 2) := mul_le_mul_of_nonneg_left hK0 h₁
    have e2 : (625 : ℚ) / 623 * μ₂ * K 1 (m + 1) ≤ (625 : ℚ) / 623 * μ₂ * (1 / 4) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hK1 (by positivity)
    have e3 : (625 : ℚ) ^ 2 / (623 * 622) * μ₃ * K 2 m
        ≤ (625 : ℚ) ^ 2 / (623 * 622) * μ₃ * (1 / 4) ^ m :=
      mul_le_mul_of_nonneg_left hK2 (by positivity)
    have e4 : μ₁ * (1 / 4) ^ (m + 2) + (625 : ℚ) / 623 * μ₂ * (1 / 4) ^ (m + 1)
          + (625 : ℚ) ^ 2 / (623 * 622) * μ₃ * (1 / 4) ^ m
        = (1 / 4) ^ m
          * (μ₁ / 16 + (625 : ℚ) / 623 * μ₂ / 4 + (625 : ℚ) ^ 2 / (623 * 622) * μ₃) := by
      rw [pow_succ, pow_succ, pow_succ]; ring
    linarith
  have hY : (0 : ℚ) ≤ μ₁ / 16 + (625 : ℚ) / 623 * μ₂ / 4 + (625 : ℚ) ^ 2 / (623 * 622) * μ₃ := by
    positivity
  have hc : (625 : ℚ) / 624 / ((m + 4).choose 2 : ℕ) ≤ (625 : ℚ) / 624 / 3403 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hC
  have hθm : (0 : ℚ) ≤ θ ^ m := by positivity
  have hpm : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ m := by positivity
  unfold Tm Gc
  calc (625 : ℚ) / 624 / ((m + 4).choose 2 : ℕ) * θ ^ m *
        (μ₁ * K 0 (m + 2) + (625 : ℚ) / 623 * μ₂ * K 1 (m + 1)
          + (625 : ℚ) ^ 2 / (623 * 622) * μ₃ * K 2 m)
      ≤ (625 : ℚ) / 624 / 3403 * θ ^ m *
        ((1 / 4) ^ m
          * (μ₁ / 16 + (625 : ℚ) / 623 * μ₂ / 4 + (625 : ℚ) ^ 2 / (623 * 622) * μ₃)) := by
        apply mul_le_mul _ hX _ (by positivity)
        · exact mul_le_mul_of_nonneg_right hc hθm
        · have hK0 := K_nonneg 0 (m + 2)
          have hK1 := K_nonneg 1 (m + 1)
          have hK2 := K_nonneg 2 m
          positivity
    _ = (625 : ℚ) / 624 / 3403
          * (μ₁ / 16 + (625 : ℚ) / 623 * μ₂ / 4 + (625 : ℚ) ^ 2 / (623 * 622) * μ₃)
          * (θ / 4) ^ m := by
        have hpw : (θ / 4) ^ m = θ ^ m * (1 / 4) ^ m := by
          rw [← mul_pow]; congr 1; ring
        rw [hpw]; ring

theorem sum_Tm_le (hθ : 0 ≤ θ) (hθ4 : θ < 4) (h₁ : 0 ≤ μ₁) (h₂ : 0 ≤ μ₂) (h₃ : 0 ≤ μ₃)
    (M : ℕ) : ∑ m ∈ Ico 1 M, Tm θ μ₁ μ₂ μ₃ m ≤ Sbound θ μ₁ μ₂ μ₃ := by
  have hsub : Ico 1 M ⊆ Ico 1 79 ∪ Ico 79 M := by
    intro x hx
    rw [mem_union, mem_Ico, mem_Ico]
    rw [mem_Ico] at hx
    omega
  have hG : 0 ≤ Gc μ₁ μ₂ μ₃ := by unfold Gc; positivity
  have hr0 : (0 : ℚ) ≤ θ / 4 := by positivity
  have hr1 : θ / 4 < 1 := by linarith
  calc ∑ m ∈ Ico 1 M, Tm θ μ₁ μ₂ μ₃ m
      ≤ ∑ m ∈ Ico 1 79 ∪ Ico 79 M, Tm θ μ₁ μ₂ μ₃ m :=
        sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => Tm_nonneg hθ h₁ h₂ h₃ m)
    _ = ∑ m ∈ Ico 1 79, Tm θ μ₁ μ₂ μ₃ m + ∑ m ∈ Ico 79 M, Tm θ μ₁ μ₂ μ₃ m :=
        sum_union (Ico_disjoint_Ico_consecutive 1 79 M)
    _ ≤ psum (fun i => Tm θ μ₁ μ₂ μ₃ (i + 1)) 78 + Rem θ μ₁ μ₂ μ₃ := by
        apply add_le_add
        · rw [psum_eq, range_eq_Ico, sum_Ico_add' (fun m => Tm θ μ₁ μ₂ μ₃ m) 0 78 1]
        · calc ∑ m ∈ Ico 79 M, Tm θ μ₁ μ₂ μ₃ m
              ≤ ∑ m ∈ Ico 79 M, Gc μ₁ μ₂ μ₃ * (θ / 4) ^ m :=
                sum_le_sum (fun m hm => Tm_le_geom hθ h₁ h₂ h₃ (mem_Ico.mp hm).1)
            _ = Gc μ₁ μ₂ μ₃ * ∑ m ∈ Ico 79 M, (θ / 4) ^ m := by rw [mul_sum]
            _ ≤ Gc μ₁ μ₂ μ₃ * ((θ / 4) ^ 79 / (1 - θ / 4)) :=
                mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) hG

end sums

/-! ### The bound for one term of the tail -/

theorem ratio1 {x : ℝ} (hx : 625 ≤ x) : x / (x - 1) ≤ 625 / 624 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem ratio2 {x : ℝ} (hx : 625 ≤ x) : x / (x - 2) ≤ 625 / 623 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem ratio3 {x : ℝ} (hx : 625 ≤ x) : x ^ 2 / ((x - 2) * (x - 3)) ≤ 625 ^ 2 / (623 * 622) := by
  have h2 : 0 < x - 2 := by linarith
  have h3 : 0 < x - 3 := by linarith
  rw [div_le_div_iff₀ (mul_pos h2 h3) (by norm_num)]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x - 625 by linarith)
    (show (0 : ℝ) ≤ 3119 * x - 3750 by linarith)]

theorem tailTerm_le {n : ℕ} (hn : 625 ≤ n) {u q e lam : ℝ} {θ μ₁ μ₂ μ₃ : ℚ}
    (he : 0 ≤ e) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (h0 : e * Real.sqrt n ≤ θ) (h1 : (e * Real.sqrt n) ^ 2 / 2 ≤ lam * μ₁)
    (h2 : 2 * q * Real.sqrt n ≤ lam * μ₂) (h3 : u / 2 + e ^ 2 ≤ lam * μ₃)
    {m : ℕ} (hmn : m + 4 ≤ n) :
    tailTerm n (m + 2) u q e ≤ lam * (Tm θ μ₁ μ₂ μ₃ m : ℝ) := by
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ha0, ha1⟩ := alpha_bound hn (l := m + 2) (by omega)
  obtain ⟨hb0, hb1⟩ := beta_bound hn (m := m + 1) (by omega)
  obtain ⟨hg0, hg1⟩ := gamma_bound hn (m := m) (by omega)
  rw [show m + 1 + 1 = m + 2 from rfl] at hb0 hb1
  have hK0 : (0 : ℝ) ≤ (K 0 (m + 2) : ℝ) := by exact_mod_cast K_nonneg 0 (m + 2)
  have hK1 : (0 : ℝ) ≤ (K 1 (m + 1) : ℝ) := by exact_mod_cast K_nonneg 1 (m + 1)
  have hK2 : (0 : ℝ) ≤ (K 2 m : ℝ) := by exact_mod_cast K_nonneg 2 m
  have hCpos : (0 : ℝ) < (((m + 4).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hP : (tailCoefP n (m + 2) : ℝ) = (n : ℝ) / ((n : ℝ) - 1) / (((m + 4).choose 2 : ℕ) : ℝ)
      * max ((alpha n (m + 2) : ℝ) / 2 - (beta n (m + 2) : ℝ) + (gamma n (m + 2) : ℝ)) 0 := by
    simp only [tailCoefP, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_natCast,
      Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat]
  have hQ : (tailCoefQ n (m + 2) : ℝ) = (n : ℝ) / ((n : ℝ) - 1) / (((m + 4).choose 2 : ℕ) : ℝ)
      * max (2 * (beta n (m + 2) : ℝ) - 3 * (gamma n (m + 2) : ℝ)) 0 := by
    simp only [tailCoefQ, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_natCast,
      Rat.cast_sub, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat]
  have hS : (tailCoefS n (m + 2) : ℝ) = (n : ℝ) / ((n : ℝ) - 1) / (((m + 4).choose 2 : ℕ) : ℝ)
      * max ((gamma n (m + 2) : ℝ) / 2) 0 := by
    simp only [tailCoefS, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_natCast,
      Rat.cast_sub, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat]
  have hT : (Tm θ μ₁ μ₂ μ₃ m : ℝ) = (625 : ℝ) / 624 / (((m + 4).choose 2 : ℕ) : ℝ) * (θ : ℝ) ^ m *
      ((μ₁ : ℝ) * (K 0 (m + 2) : ℝ) + (625 : ℝ) / 623 * (μ₂ : ℝ) * (K 1 (m + 1) : ℝ)
        + (625 : ℝ) ^ 2 / (623 * 622) * (μ₃ : ℝ) * (K 2 m : ℝ)) := by
    simp only [Tm, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_add, Rat.cast_ofNat]
  unfold tailTerm
  rw [hP, hQ, hS, hT, Nat.add_sub_cancel]
  set s := Real.sqrt n with hs
  set a := (alpha n (m + 2) : ℝ) with ha
  set b := (beta n (m + 2) : ℝ) with hb
  set g := (gamma n (m + 2) : ℝ) with hg
  set C := (((m + 4).choose 2 : ℕ) : ℝ) with hC
  set k0 := (K 0 (m + 2) : ℝ) with hk0
  set k1 := (K 1 (m + 1) : ℝ) with hk1
  set k2 := (K 2 m : ℝ) with hk2
  have hΘ0 : 0 ≤ e * s := mul_nonneg he hs0
  have hem : 0 ≤ e ^ m := pow_nonneg he m
  have hθ0 : (0 : ℝ) ≤ (θ : ℝ) := le_trans hΘ0 h0
  have hpow : (e * s) ^ m ≤ (θ : ℝ) ^ m := pow_le_pow_left₀ hΘ0 h0 m
  have hΘm : 0 ≤ (e * s) ^ m := pow_nonneg hΘ0 m
  have hθm : 0 ≤ (θ : ℝ) ^ m := pow_nonneg hθ0 m
  -- the three ratios
  have hc1 := ratio1 hn'
  have hc1' : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) :=
    div_nonneg (by linarith only [hn']) (by linarith only [hn'])
  have hc2 := ratio2 hn'
  have hc2' : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 2) :=
    div_nonneg (by linarith only [hn']) (by linarith only [hn'])
  have hc3 := ratio3 hn'
  have hc3' : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) :=
    div_nonneg (by positivity) (mul_nonneg (by linarith only [hn']) (by linarith only [hn']))
  -- the three pieces
  have X1 : e ^ m * (a * (e ^ 2 / 2)) ≤ (θ : ℝ) ^ m * k0 * (lam * μ₁) := by
    calc e ^ m * (a * (e ^ 2 / 2)) ≤ e ^ m * (s ^ (m + 2) * k0 * (e ^ 2 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hem
          exact mul_le_mul_of_nonneg_right ha1 (by positivity)
      _ = (e * s) ^ m * k0 * ((e * s) ^ 2 / 2) := by ring
      _ ≤ (θ : ℝ) ^ m * k0 * (lam * μ₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpow hK0) h1 (by positivity) (by positivity)
  have X2 : e ^ m * (2 * b * q) ≤ 625 / 623 * ((θ : ℝ) ^ m * k1 * (lam * μ₂)) := by
    have hqs : 0 ≤ 2 * q * s := by positivity
    calc e ^ m * (2 * b * q) ≤ e ^ m * (2 * ((n : ℝ) / ((n : ℝ) - 2) * (s ^ (m + 1) * k1)) * q) := by
          apply mul_le_mul_of_nonneg_left _ hem
          apply mul_le_mul_of_nonneg_right _ hq
          exact mul_le_mul_of_nonneg_left hb1 (by norm_num)
      _ = (n : ℝ) / ((n : ℝ) - 2) * ((e * s) ^ m * k1 * (2 * q * s)) := by ring
      _ ≤ 625 / 623 * ((θ : ℝ) ^ m * k1 * (lam * μ₂)) := by
          apply mul_le_mul hc2 _ (by positivity) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hpow hK1) h2 hqs (by positivity)
  have X3 : e ^ m * (g * (u / 2 + e ^ 2))
      ≤ 625 ^ 2 / (623 * 622) * ((θ : ℝ) ^ m * k2 * (lam * μ₃)) := by
    have hue : 0 ≤ u / 2 + e ^ 2 := by positivity
    calc e ^ m * (g * (u / 2 + e ^ 2))
        ≤ e ^ m * ((n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (s ^ m * k2)
            * (u / 2 + e ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hem
          exact mul_le_mul_of_nonneg_right hg1 hue
      _ = (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3))
            * ((e * s) ^ m * k2 * (u / 2 + e ^ 2)) := by ring
      _ ≤ 625 ^ 2 / (623 * 622) * ((θ : ℝ) ^ m * k2 * (lam * μ₃)) := by
          apply mul_le_mul hc3 _ (by positivity) (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hpow hK2) h3 hue (by positivity)
  have hX1 : 0 ≤ (θ : ℝ) ^ m * k0 * (lam * μ₁) :=
    le_trans (by positivity) X1
  have hX2 : 0 ≤ 625 / 623 * ((θ : ℝ) ^ m * k1 * (lam * μ₂)) :=
    le_trans (by positivity) X2
  have hX3 : 0 ≤ 625 ^ 2 / (623 * 622) * ((θ : ℝ) ^ m * k2 * (lam * μ₃)) :=
    le_trans (by positivity) X3
  -- the maxima
  have m1 : max (a / 2 - b + g) 0 ≤ a / 2 + g :=
    max_le (by linarith only [hb0]) (by linarith only [ha0, hg0])
  have m2 : max (2 * b - 3 * g) 0 ≤ 2 * b :=
    max_le (by linarith only [hg0]) (by linarith only [hb0])
  have m3 : max (g / 2) 0 ≤ g / 2 := max_le le_rfl (by linarith only [hg0])
  set c := (n : ℝ) / ((n : ℝ) - 1) / C with hc
  have hc0 : 0 ≤ c := div_nonneg hc1' hCpos.le
  have hcle : c ≤ 625 / 624 / C := div_le_div_of_nonneg_right hc1 hCpos.le
  have he2 : 0 ≤ e ^ 2 := by positivity
  calc e ^ m * (c * max (a / 2 - b + g) 0 * e ^ 2 + c * max (2 * b - 3 * g) 0 * q
        + c * max (g / 2) 0 * u)
      ≤ e ^ m * (c * (a / 2 + g) * e ^ 2 + c * (2 * b) * q + c * (g / 2) * u) := by
        apply mul_le_mul_of_nonneg_left _ hem
        have i1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1 hc0) he2
        have i2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m2 hc0) hq
        have i3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m3 hc0) hu
        exact add_le_add (add_le_add i1 i2) i3
    _ = c * (e ^ m * (a * (e ^ 2 / 2)) + e ^ m * (2 * b * q) + e ^ m * (g * (u / 2 + e ^ 2))) := by
        ring
    _ ≤ c * ((θ : ℝ) ^ m * k0 * (lam * μ₁) + 625 / 623 * ((θ : ℝ) ^ m * k1 * (lam * μ₂))
          + 625 ^ 2 / (623 * 622) * ((θ : ℝ) ^ m * k2 * (lam * μ₃))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add X1 X2) X3) hc0
    _ ≤ 625 / 624 / C * ((θ : ℝ) ^ m * k0 * (lam * μ₁) + 625 / 623 * ((θ : ℝ) ^ m * k1 * (lam * μ₂))
          + 625 ^ 2 / (623 * 622) * ((θ : ℝ) ^ m * k2 * (lam * μ₃))) :=
        mul_le_mul_of_nonneg_right hcle (add_nonneg (add_nonneg hX1 hX2) hX3)
    _ = lam * (625 / 624 / C * (θ : ℝ) ^ m * ((μ₁ : ℝ) * k0 + 625 / 623 * (μ₂ : ℝ) * k1
          + 625 ^ 2 / (623 * 622) * (μ₃ : ℝ) * k2)) := by ring

/-- Step 4: the tail is at most `λ · Sbound`. -/
theorem Rtail_le {n : ℕ} (hn : 625 ≤ n) {u q e lam : ℝ} {θ μ₁ μ₂ μ₃ : ℚ}
    (he : 0 ≤ e) (hq : 0 ≤ q) (hu : 0 ≤ u) (hlam : 0 ≤ lam)
    (hθ4 : θ < 4) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃)
    (h0 : e * Real.sqrt n ≤ θ) (h1 : (e * Real.sqrt n) ^ 2 / 2 ≤ lam * μ₁)
    (h2 : 2 * q * Real.sqrt n ≤ lam * μ₂) (h3 : u / 2 + e ^ 2 ≤ lam * μ₃) :
    Rtail n u q e ≤ lam * (Sbound θ μ₁ μ₂ μ₃ : ℝ) := by
  have hθ0 : 0 ≤ θ := by
    have : (0 : ℝ) ≤ (θ : ℝ) := le_trans (mul_nonneg he (Real.sqrt_nonneg _)) h0
    exact_mod_cast this
  unfold Rtail
  have hI : Icc 3 (n - 2) = Ico (1 + 2) (n - 3 + 2) := by
    ext x; rw [mem_Icc, mem_Ico]; omega
  rw [hI, ← sum_Ico_add' (fun l => tailTerm n l u q e) 1 (n - 3) 2]
  calc ∑ m ∈ Ico 1 (n - 3), tailTerm n (m + 2) u q e
      ≤ ∑ m ∈ Ico 1 (n - 3), lam * (Tm θ μ₁ μ₂ μ₃ m : ℝ) := by
        apply sum_le_sum
        intro m hm
        rw [mem_Ico] at hm
        exact tailTerm_le hn he hq hu h0 h1 h2 h3 (by omega)
    _ = lam * ((∑ m ∈ Ico 1 (n - 3), Tm θ μ₁ μ₂ μ₃ m : ℚ) : ℝ) := by
        rw [← mul_sum, Rat.cast_sum]
    _ ≤ lam * (Sbound θ μ₁ μ₂ μ₃ : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hlam
        exact_mod_cast sum_Tm_le hθ0 hθ4 hμ₁ hμ₂ hμ₃ (n - 3)

/-! ### The four closed numeric facts -/

set_option maxRecDepth 100000 in
theorem Sbound_case1 : Sbound (7 / 10) (62 / 10) (1 / 4) (65 / 100) < 57 / 100 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Sbound_case2 : Sbound (123 / 100) (76 / 100) (82 / 1000) (42 / 1000) < 8 / 100 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Sbound_case3 : Sbound (18 / 10) (162 / 100) (82 / 1000) (42 / 1000) < 19 / 100 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem Sbound_case4 : Sbound (21 / 10) (221 / 100) (82 / 1000) (42 / 1000) < 29 / 100 := by
  decide +kernel

end Large
end Minc24
