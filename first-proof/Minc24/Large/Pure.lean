/-
Orders `n ≥ 625`: the elementary real inequalities of Steps 1, 2 and 4, in the variables
`s = √n`, `κ = ⌊√n⌋`, `y = √H`.
-/
import Minc24.Large.FloorLB

namespace Minc24
namespace Large

/-! ### Step 1: the cap in closed form -/

/-- The estimate behind (9.1), for the rational `capTop`-expression. -/
theorem cap_expr_le {x κ φ : ℚ} (hx : 625 ≤ x) (hκ : 25 * κ ≤ x)
    (hP : 0 ≤ (κ - 1) * (κ - 2)) (hφ0 : 0 ≤ φ) (hφ : φ * (10000 * x ^ 2) ≤ 1) :
    2 * ((1 / (2 * (x - 1)) + φ + ((κ - 1) * (κ - 2)) / (4 * (x - κ) * (x - κ + 1)))
        * (x - 1) ^ 3 / x)
      ≤ x * (626 / 625) + 625 / 1152 * ((κ - 1) * (κ - 2)) := by
  have hx0 : (0 : ℚ) < x := by linarith
  have hd : (0 : ℚ) < x - 1 := by linarith
  have hy : 24 / 25 * x ≤ x - κ := by linarith
  have hy0 : (0 : ℚ) < x - κ := by linarith
  have hcube : (x - 1) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hd.le (by linarith) 3
  have hcube0 : (0 : ℚ) ≤ (x - 1) ^ 3 := by positivity
  -- term 1
  have t1 : 2 * (1 / (2 * (x - 1)) * (x - 1) ^ 3 / x) ≤ x := by
    have e : 2 * (1 / (2 * (x - 1)) * (x - 1) ^ 3 / x) = (x - 1) ^ 2 / x := by
      field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  -- term 2
  have t2 : 2 * (φ * (x - 1) ^ 3 / x) ≤ x * (1 / 625) := by
    have e : 2 * (φ * (x - 1) ^ 3 / x) = 2 * φ * (x - 1) ^ 3 / x := by ring
    rw [e, div_le_iff₀ hx0]
    have h1 : φ * (x - 1) ^ 3 ≤ φ * x ^ 3 := mul_le_mul_of_nonneg_left hcube hφ0
    have h2 : φ * x ^ 3 * 10000 ≤ x := by
      have : φ * x ^ 3 * 10000 = φ * (10000 * x ^ 2) * x := by ring
      rw [this]
      calc φ * (10000 * x ^ 2) * x ≤ 1 * x := mul_le_mul_of_nonneg_right hφ hx0.le
        _ = x := one_mul x
    nlinarith
  -- term 3
  have t3 : 2 * (((κ - 1) * (κ - 2)) / (4 * (x - κ) * (x - κ + 1)) * (x - 1) ^ 3 / x)
      ≤ 625 / 1152 * ((κ - 1) * (κ - 2)) := by
    have e : 2 * (((κ - 1) * (κ - 2)) / (4 * (x - κ) * (x - κ + 1)) * (x - 1) ^ 3 / x)
        = ((x - 1) ^ 3 / (2 * x * (x - κ) * (x - κ + 1))) * ((κ - 1) * (κ - 2)) := by
      field_simp
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hP
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (24 / 25 * x) ^ 2 ≤ (x - κ) ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    have h2 : (x - κ) ^ 2 ≤ (x - κ) * (x - κ + 1) := by nlinarith
    have h3 : x * (24 / 25 * x) ^ 2 ≤ x * ((x - κ) * (x - κ + 1)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hx0.le
    nlinarith
  have e : 2 * ((1 / (2 * (x - 1)) + φ + ((κ - 1) * (κ - 2)) / (4 * (x - κ) * (x - κ + 1)))
        * (x - 1) ^ 3 / x)
      = 2 * (1 / (2 * (x - 1)) * (x - 1) ^ 3 / x) + 2 * (φ * (x - 1) ^ 3 / x)
        + 2 * (((κ - 1) * (κ - 2)) / (4 * (x - κ) * (x - κ + 1)) * (x - 1) ^ 3 / x) := by
    ring
  rw [e]
  linarith

/-- A line of `B` has squared length at most `1.01/n`. -/
theorem line_energy_le {x h : ℝ} (hx : 625 ≤ x) (hh : 2 * h ≤ x * (626 / 625)) :
    ((x - 1) / x + 2 * h) / (x - 1) ^ 2 ≤ 101 / 100 / x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hd : (0 : ℝ) < x - 1 := by linarith
  have h1 : (x - 1) / x ≤ 1 := by rw [div_le_one hx0]; linarith
  rw [div_le_div_iff₀ (by positivity) hx0]
  nlinarith

/-! ### Step 2: the spectral norm -/

theorem bracket_le {t ι : ℝ} (ht1 : 24 / 25 ≤ t) (ht2 : t ≤ 1) (hι : ι ≤ 1 / 25) :
    ι + (626 / 625 + 625 / 1152 * t ^ 2) / t + t / 2 ≤ 2085 / 1000 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have e : (626 / 625 + 625 / 1152 * t ^ 2) / t = 626 / 625 * (1 / t) + 625 / 1152 * t := by
    field_simp
  have hinv : 1 / t ≤ 25 / 24 * (49 / 25 - t) := by
    rw [div_le_iff₀ ht0]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ t - 24 / 25 by linarith) (show (0 : ℝ) ≤ 1 - t by linarith)]
  rw [e]
  nlinarith

theorem rho_le {s : ℝ} (hs : 25 ≤ s) : s ^ 2 / (s ^ 2 - 1) ≤ 625 / 624 ∧ 1 ≤ s ^ 2 / (s ^ 2 - 1) := by
  have h : (625 : ℝ) ≤ s ^ 2 := by nlinarith
  refine ⟨ratio1 h, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- (9.2): `Θ ≤ ρ(1/s + b(t)/t + t/2) < 2.10`. -/
theorem theta1_le {s κ : ℝ} (hs : 25 ≤ s) (hκ1 : s - 1 < κ) (hκ2 : κ ≤ s) :
    (1 + 2 * (s ^ 2 * (626 / 625 + 625 / 1152 * (κ ^ 2 / s ^ 2)) / 2) / κ + κ / 2) / (s ^ 2 - 1) * s
      ≤ 21 / 10 := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hd : (0 : ℝ) < s ^ 2 - 1 := by nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, κ = t * s := ⟨κ / s, by field_simp⟩
  have ht1 : 24 / 25 ≤ t := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have ht2 : t ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have ht0 : (0 : ℝ) < t := by linarith
  have e : (1 + 2 * (s ^ 2 * (626 / 625 + 625 / 1152 * ((t * s) ^ 2 / s ^ 2)) / 2) / (t * s)
        + t * s / 2) / (s ^ 2 - 1) * s
      = s ^ 2 / (s ^ 2 - 1) * (1 / s + (626 / 625 + 625 / 1152 * t ^ 2) / t + t / 2) := by
    field_simp
  rw [e]
  have hι : 1 / s ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hs
  have hb := bracket_le ht1 ht2 hι
  have hb0 : 0 ≤ 1 / s + (626 / 625 + 625 / 1152 * t ^ 2) / t + t / 2 := by positivity
  obtain ⟨hρ, hρ1⟩ := rho_le hs
  calc s ^ 2 / (s ^ 2 - 1) * (1 / s + (626 / 625 + 625 / 1152 * t ^ 2) / t + t / 2)
      ≤ 625 / 624 * (2085 / 1000) := mul_le_mul hρ hb hb0 (by norm_num)
    _ ≤ 21 / 10 := by norm_num

/-- `√n · u < 1.66`. -/
theorem su_le {s κ H : ℝ} (hs : 25 ≤ s) (hκ1 : s - 1 < κ) (hκ2 : κ ≤ s) (hH0 : 0 ≤ H)
    (hH : 2 * H * κ ≤ s ^ 2 * (s ^ 2 * (626 / 625 + 625 / 1152 * (κ ^ 2 / s ^ 2)))) :
    (s ^ 2 - 1 + 2 * H) / (s ^ 2 - 1) ^ 2 * s ≤ 166 / 100 := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hd : (0 : ℝ) < s ^ 2 - 1 := by nlinarith
  have hκ : 24 / 25 * s ≤ κ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by nlinarith
  have hb : 626 / 625 + 625 / 1152 * (κ ^ 2 / s ^ 2) ≤ 626 / 625 + 625 / 1152 := by
    have : κ ^ 2 / s ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hκ0 hκ2 2
    linarith
  have h1 : 2 * H * (24 / 25 * s) ≤ 2 * H * κ := mul_le_mul_of_nonneg_left hκ (by linarith)
  have h2 : s ^ 2 * (s ^ 2 * (626 / 625 + 625 / 1152 * (κ ^ 2 / s ^ 2)))
      ≤ s ^ 2 * (s ^ 2 * (626 / 625 + 625 / 1152)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
  have h3 : 2 * H ≤ 25 / 24 * (626 / 625 + 625 / 1152) * s ^ 3 := by
    have : 2 * H * (24 / 25) * s ≤ (626 / 625 + 625 / 1152) * s ^ 3 * s := by nlinarith
    have := le_of_mul_le_mul_right this hs0
    linarith
  obtain ⟨hρ, hρ1⟩ := rho_le hs
  set ρ := s ^ 2 / (s ^ 2 - 1) with hρdef
  have hι : 1 / s ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hs
  have hι0 : 0 < 1 / s := by positivity
  calc (s ^ 2 - 1 + 2 * H) / (s ^ 2 - 1) ^ 2 * s
      ≤ (s ^ 2 - 1 + 25 / 24 * (626 / 625 + 625 / 1152) * s ^ 3) / (s ^ 2 - 1) ^ 2 * s := by
        apply mul_le_mul_of_nonneg_right _ hs0.le
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
    _ ≤ ρ * (1 / s) + 25 / 24 * (626 / 625 + 625 / 1152) * ρ ^ 2 := by
        rw [hρdef]
        have e : s ^ 2 / (s ^ 2 - 1) * (1 / s)
            + 25 / 24 * (626 / 625 + 625 / 1152) * (s ^ 2 / (s ^ 2 - 1)) ^ 2
            = (s ^ 2 - 1 + 25 / 24 * (626 / 625 + 625 / 1152) * s ^ 3) / (s ^ 2 - 1) ^ 2 * s := by
          field_simp
        rw [e]
    _ ≤ 625 / 624 * (1 / 25) + 25 / 24 * (626 / 625 + 625 / 1152) * (625 / 624) ^ 2 := by
        have a1 : ρ * (1 / s) ≤ 625 / 624 * (1 / 25) :=
          mul_le_mul hρ hι hι0.le (by norm_num)
        have a2 : ρ ^ 2 ≤ (625 / 624) ^ 2 := pow_le_pow_left₀ (by linarith) hρ 2
        nlinarith
    _ ≤ 166 / 100 := by norm_num

/-- The choice `k = ⌈2√H⌉` in Lemma 5.3. -/
theorem ceil_facts {κ y H : ℝ} (hy : y ^ 2 = H) (hy1 : 1 ≤ y) (h1 : 2 * y ≤ κ)
    (h2 : κ < 2 * y + 1) :
    κ ≤ 1 + 2 * H / κ + κ / 2 ∧ 1 + 2 * H / κ + κ / 2 ≤ 5 / 4 + 2 * y := by
  have hκ : (2 : ℝ) ≤ κ := by linarith
  have hκ0 : (0 : ℝ) < κ := by linarith
  constructor
  · have : κ / 2 - 1 ≤ 2 * H / κ := by
      rw [le_div_iff₀ hκ0]
      nlinarith
    linarith
  · have : 2 * H / κ ≤ 1 / 4 + 2 * y - κ / 2 := by
      rw [div_le_iff₀ hκ0]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ κ - 2 * y by linarith)
        (show (0 : ℝ) ≤ 2 * y + 1 - κ by linarith)]
    linarith

/-- (9.3): `Θ ≤ ρ(1.25/√n + 2√ξ)` with `√ξ ≤ σ₀`. -/
theorem theta2_le {s y σ₀ : ℝ} (hs : 25 ≤ s) (hy : 0 ≤ y) (hσ : y ≤ σ₀ * s) :
    (5 / 4 + 2 * y) / (s ^ 2 - 1) * s ≤ 625 / 624 * (1 / 20 + 2 * σ₀) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hd : (0 : ℝ) < s ^ 2 - 1 := by nlinarith
  obtain ⟨hρ, hρ1⟩ := rho_le hs
  have e : (5 / 4 + 2 * y) / (s ^ 2 - 1) * s = s ^ 2 / (s ^ 2 - 1) * (5 / 4 * (1 / s) + 2 * (y / s)) := by
    field_simp
  rw [e]
  have hι : 1 / s ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hs
  have hys : y / s ≤ σ₀ := by rw [div_le_iff₀ hs0]; exact hσ
  have hys0 : 0 ≤ y / s := by positivity
  have hb0 : 0 ≤ 5 / 4 * (1 / s) + 2 * (y / s) := by positivity
  apply mul_le_mul hρ _ hb0 (by norm_num)
  linarith

theorem le_of_sq_le_mul {y s c σ₀ : ℝ} (hs : 0 ≤ s) (hσ0 : 0 ≤ σ₀) (hc : c ≤ σ₀ ^ 2)
    (h : y ^ 2 ≤ c * s ^ 2) : y ≤ σ₀ * s := by
  apply le_of_sq_le_sq _ (by positivity)
  calc y ^ 2 ≤ c * s ^ 2 := h
    _ ≤ σ₀ ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (σ₀ * s) ^ 2 := by ring

/-! ### Step 4: the constants `θ, μ₁, μ₂, μ₃` -/

/-- Case (i), `ξ ≤ 1/10`, `λ = ξ`. -/
theorem case_small {s y q : ℝ} (hs : 25 ≤ s) (hy1 : 1 ≤ y) (hys : y ^ 2 ≤ s ^ 2 / 10)
    (hq : q ≤ 3 * y ^ 2 / (s ^ 2 - 1) ^ 2) :
    (5 / 4 + 2 * y) / (s ^ 2 - 1) * s ≤ 7 / 10 ∧
    ((5 / 4 + 2 * y) / (s ^ 2 - 1) * s) ^ 2 / 2 ≤ y ^ 2 / s ^ 2 * (62 / 10) ∧
    2 * q * s ≤ y ^ 2 / s ^ 2 * (1 / 4) ∧
    (s ^ 2 - 1 + 2 * y ^ 2) / (s ^ 2 - 1) ^ 2 / 2 + ((5 / 4 + 2 * y) / (s ^ 2 - 1)) ^ 2
      ≤ y ^ 2 / s ^ 2 * (65 / 100) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hd : (0 : ℝ) < s ^ 2 - 1 := by nlinarith
  obtain ⟨hρ, hρ1⟩ := rho_le hs
  set ρ := s ^ 2 / (s ^ 2 - 1) with hρdef
  have hρsq : ρ ^ 2 ≤ (625 / 624) ^ 2 := pow_le_pow_left₀ (by linarith) hρ 2
  have hρ0 : 0 ≤ ρ := by linarith
  set ι := 1 / s with hιdef
  have hι : ι ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hs
  have hι0 : 0 < ι := by positivity
  set σ := y / s with hσdef
  have hισ : ι ≤ σ := by
    rw [hιdef, hσdef]; exact div_le_div_of_nonneg_right hy1 hs0.le
  have hσ0 : 0 < σ := lt_of_lt_of_le hι0 hισ
  have hσsq : σ ^ 2 ≤ 1 / 10 := by
    rw [hσdef, div_pow, div_le_iff₀ (by positivity)]
    linarith
  have hσle : σ ≤ 3163 / 10000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    exact hσsq.trans (by norm_num)
  have hlam : y ^ 2 / s ^ 2 = σ ^ 2 := by rw [hσdef, div_pow]
  -- Θ
  have hΘ : (5 / 4 + 2 * y) / (s ^ 2 - 1) * s = ρ * (5 / 4 * ι + 2 * σ) := by
    rw [hρdef, hιdef, hσdef]; field_simp
  have hΘ0 : 0 ≤ ρ * (5 / 4 * ι + 2 * σ) := by positivity
  have hΘ1 : ρ * (5 / 4 * ι + 2 * σ) ≤ ρ * (13 / 4 * σ) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ0
  have hΘsq : (ρ * (5 / 4 * ι + 2 * σ)) ^ 2 ≤ (625 / 624) ^ 2 * (13 / 4) ^ 2 * σ ^ 2 := by
    calc (ρ * (5 / 4 * ι + 2 * σ)) ^ 2 ≤ (ρ * (13 / 4 * σ)) ^ 2 := pow_le_pow_left₀ hΘ0 hΘ1 2
      _ = ρ ^ 2 * ((13 / 4) ^ 2 * σ ^ 2) := by ring
      _ ≤ (625 / 624) ^ 2 * ((13 / 4) ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right hρsq (by positivity)
      _ = (625 / 624) ^ 2 * (13 / 4) ^ 2 * σ ^ 2 := by ring
  have hσ2 : 0 ≤ σ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hΘ]
    calc ρ * (5 / 4 * ι + 2 * σ) ≤ 625 / 624 * (5 / 4 * (1 / 25) + 2 * (3163 / 10000)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by norm_num)
      _ ≤ 7 / 10 := by norm_num
  · rw [hΘ, hlam]
    nlinarith
  · rw [hlam]
    have e : 2 * (3 * y ^ 2 / (s ^ 2 - 1) ^ 2) * s = 6 * σ ^ 2 * ρ ^ 2 * ι := by
      rw [hρdef, hιdef, hσdef]; field_simp; norm_num
    have h1 : 2 * q * s ≤ 2 * (3 * y ^ 2 / (s ^ 2 - 1) ^ 2) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    rw [e] at h1
    have h2 : σ ^ 2 * ρ ^ 2 * ι ≤ σ ^ 2 * (625 / 624) ^ 2 * (1 / 25) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hρsq hσ2) hι hι0.le (by positivity)
    nlinarith
  · rw [hlam]
    have e1 : (s ^ 2 - 1 + 2 * y ^ 2) / (s ^ 2 - 1) ^ 2 / 2
        ≤ ρ ^ 2 * (ι ^ 2 * (1 + 2 * σ ^ 2)) / 2 := by
      have e : ρ ^ 2 * (ι ^ 2 * (1 + 2 * σ ^ 2)) / 2
          = (s ^ 2 + 2 * y ^ 2) / (s ^ 2 - 1) ^ 2 / 2 := by
        rw [hρdef, hιdef, hσdef]; field_simp
      rw [e]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have e2 : ((5 / 4 + 2 * y) / (s ^ 2 - 1)) ^ 2 = (ρ * (5 / 4 * ι + 2 * σ)) ^ 2 * ι ^ 2 := by
      rw [← hΘ, hιdef]; field_simp
    rw [e2]
    have hι2 : ι ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hι0.le hισ 2
    have hι2' : ι ^ 2 ≤ 1 / 625 := by
      calc ι ^ 2 ≤ (1 / 25) ^ 2 := pow_le_pow_left₀ hι0.le hι 2
        _ = 1 / 625 := by norm_num
    have hι20 : 0 ≤ ι ^ 2 := by positivity
    have a1 : ι ^ 2 * (1 + 2 * σ ^ 2) ≤ σ ^ 2 * (12 / 10) :=
      mul_le_mul hι2 (by linarith) (by positivity) hσ2
    have a2 : ρ ^ 2 * (ι ^ 2 * (1 + 2 * σ ^ 2)) ≤ (625 / 624) ^ 2 * (σ ^ 2 * (12 / 10)) :=
      mul_le_mul hρsq a1 (by positivity) (by norm_num)
    have a3 : (ρ * (5 / 4 * ι + 2 * σ)) ^ 2 * ι ^ 2
        ≤ (625 / 624) ^ 2 * (13 / 4) ^ 2 * σ ^ 2 * (1 / 625) :=
      mul_le_mul hΘsq hι2' hι20 (by positivity)
    nlinarith

/-- Cases (ii)–(iv), `λ = 1`. -/
theorem case_big {s e q u θ : ℝ} (hs : 25 ≤ s) (he : 0 ≤ e) (hΘ : e * s ≤ θ) (hθ : θ ≤ 21 / 10)
    (hq : q ≤ 101 / 100 / s ^ 2) (hu : u * s ≤ 166 / 100) :
    (e * s) ^ 2 / 2 ≤ θ ^ 2 / 2 ∧ 2 * q * s ≤ 82 / 1000 ∧ u / 2 + e ^ 2 ≤ 42 / 1000 := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hΘ0 : 0 ≤ e * s := by positivity
  have hsq : (e * s) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hΘ0 hΘ 2
  have hι : 1 / s ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hs
  have hι0 : 0 < 1 / s := by positivity
  refine ⟨by linarith, ?_, ?_⟩
  · have h1 : 2 * q * s ≤ 2 * (101 / 100 / s ^ 2) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have e1 : 2 * (101 / 100 / s ^ 2) * s = 202 / 100 * (1 / s) := by field_simp; norm_num
    rw [e1] at h1
    linarith
  · have hu' : u ≤ 166 / 100 * (1 / s) := by
      rw [mul_one_div, le_div_iff₀ hs0]; exact hu
    have he2 : e ^ 2 = (e * s) ^ 2 * (1 / s) ^ 2 := by field_simp
    have hθsq : θ ^ 2 ≤ (21 / 10) ^ 2 := pow_le_pow_left₀ (hΘ0.trans hΘ) hθ 2
    have hι2 : (1 / s) ^ 2 ≤ (1 / 25) ^ 2 := pow_le_pow_left₀ hι0.le hι 2
    have h3 : (e * s) ^ 2 * (1 / s) ^ 2 ≤ (21 / 10) ^ 2 * (1 / 25) ^ 2 :=
      mul_le_mul (hsq.trans hθsq) hι2 (by positivity) (by positivity)
    rw [he2]
    linarith

end Large
end Minc24
