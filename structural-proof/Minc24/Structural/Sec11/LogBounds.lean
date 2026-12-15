/-
Section 11: verified fixed-point enclosures for the logarithms of positive natural numbers.

`logLoK K x ≤ LS * log x ≤ logHiK K x` for every `x ≥ 1` and every number `K` of terms of the
series; only operations on natural numbers are used, and every rounding goes in the safe
direction.
-/
import Mathlib

namespace Minc24
namespace Structural
namespace Sec11

/-- The scale of the fixed-point logarithms. -/
def LS : ℕ := 2 ^ 50

/-- A lower bound for `LS * log 2`. -/
def L2lo : ℕ := 6931471803 * LS / 10 ^ 10

/-- An upper bound for `LS * log 2`. -/
def L2hi : ℕ := 6931471808 * LS / 10 ^ 10 + 1

/-- The loop of the series `∑ u^(2i+1)/(2i+1)` in fixed point: the arguments are the number of
terms that remain, the denominator `2i+1`, the power `v ≈ LS * u^(2i+1)` and the partial sum. -/
def atanhGo (Y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, d, v, acc => atanhGo Y f (d + 2) (v * Y / LS) (acc + v / d)

/-- A lower bound for `LS * atanh (num / den)`, by `K` terms of the series, all divisions being
rounded down. -/
def atanhLo (K num den : ℕ) : ℕ :=
  atanhGo ((num * LS / den) * (num * LS / den) / LS) K 1 (num * LS / den) 0

/-- A lower bound for `LS * log x`:
`log x = e log 2 + 2 atanh ((x - 2^e)/(x + 2^e))`, `e = ⌊log₂ x⌋`. -/
def logLoK (K x : ℕ) : ℕ :=
  x.log2 * L2lo + 2 * atanhLo K (x - 2 ^ x.log2) (x + 2 ^ x.log2)

/-- An upper bound for `LS * log x`:
`log x = (e + 1) log 2 - 2 atanh ((2^(e+1) - x)/(2^(e+1) + x))`. -/
def logHiK (K x : ℕ) : ℕ :=
  (x.log2 + 1) * L2hi - 2 * atanhLo K (2 ^ (x.log2 + 1) - x) (2 ^ (x.log2 + 1) + x)

/-- The default lower bound (`9` terms; the error is below `2e-8`). -/
def logLo (x : ℕ) : ℕ := logLoK 9 x

/-- The default upper bound. -/
def logHi (x : ℕ) : ℕ := logHiK 9 x

theorem LS_pos : (0 : ℝ) < (LS : ℝ) := by unfold LS; positivity

theorem L2lo_le : (L2lo : ℝ) ≤ LS * Real.log 2 := by
  have h1 : (L2lo : ℝ) ≤ (6931471803 * LS : ℕ) / (10 ^ 10 : ℕ) := by
    unfold L2lo; exact Nat.cast_div_le
  have h2 := Real.log_two_gt_d9
  push_cast at h1
  have h3 : (6931471803 * (LS : ℝ)) / 10000000000 = LS * 0.6931471803 := by ring
  rw [h3] at h1
  have := mul_le_mul_of_nonneg_left h2.le LS_pos.le
  linarith

theorem le_L2hi : (LS : ℝ) * Real.log 2 ≤ L2hi := by
  have h1 : ((6931471808 * LS : ℕ) : ℝ) / (10 ^ 10 : ℕ) < L2hi := by
    unfold L2hi
    have := Nat.lt_div_mul_add (a := 6931471808 * LS) (b := 10 ^ 10) (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have h : 6931471808 * LS < (6931471808 * LS / 10 ^ 10 + 1) * 10 ^ 10 := by
      have := Nat.lt_div_mul_add (a := 6931471808 * LS) (b := 10 ^ 10) (by positivity)
      nlinarith
    exact_mod_cast h
  have h2 := Real.log_two_lt_d9
  push_cast at h1
  have h3 : (6931471808 * (LS : ℝ)) / 10000000000 = LS * 0.6931471808 := by ring
  rw [h3] at h1
  have := mul_le_mul_of_nonneg_left h2.le LS_pos.le
  linarith

theorem atanhGo_le (u : ℝ) (hu0 : 0 ≤ u) (Y : ℕ) (hY : (Y : ℝ) ≤ LS * u ^ 2) :
    ∀ (f i v acc : ℕ), (v : ℝ) ≤ LS * u ^ (2 * i + 1) →
      (atanhGo Y f (2 * i + 1) v acc : ℝ)
        ≤ acc + LS * ∑ t ∈ Finset.range f, u ^ (2 * (i + t) + 1) / (2 * ((i + t : ℕ) : ℝ) + 1) := by
  intro f
  induction f with
  | zero => intro i v acc _; simp [atanhGo]
  | succ f ih =>
    intro i v acc hv
    rw [atanhGo]
    have hv' : ((v * Y / LS : ℕ) : ℝ) ≤ LS * u ^ (2 * (i + 1) + 1) := by
      have h1 : ((v * Y / LS : ℕ) : ℝ) ≤ ((v * Y : ℕ) : ℝ) / (LS : ℕ) := Nat.cast_div_le
      have h2 : ((v * Y : ℕ) : ℝ) ≤ (LS * u ^ (2 * i + 1)) * (LS * u ^ 2) := by
        push_cast
        exact mul_le_mul hv hY (Nat.cast_nonneg _) (by have := LS_pos; positivity)
      calc ((v * Y / LS : ℕ) : ℝ) ≤ ((v * Y : ℕ) : ℝ) / (LS : ℕ) := h1
        _ ≤ ((LS * u ^ (2 * i + 1)) * (LS * u ^ 2)) / (LS : ℕ) := by
            gcongr
        _ = LS * u ^ (2 * (i + 1) + 1) := by
            have := LS_pos
            field_simp
            ring
    have h := ih (i + 1) (v * Y / LS) (acc + v / (2 * i + 1)) hv'
    have e : 2 * i + 1 + 2 = 2 * (i + 1) + 1 := by ring
    rw [e]
    refine h.trans ?_
    rw [Finset.sum_range_succ', mul_add]
    have h3 : ((acc + v / (2 * i + 1) : ℕ) : ℝ)
        ≤ acc + LS * (u ^ (2 * (i + 0) + 1) / (2 * ((i + 0 : ℕ) : ℝ) + 1)) := by
      push_cast
      have h4 : ((v / (2 * i + 1) : ℕ) : ℝ) ≤ (v : ℝ) / ((2 * i + 1 : ℕ) : ℝ) := Nat.cast_div_le
      have h5 : (v : ℝ) / ((2 * i + 1 : ℕ) : ℝ) ≤ LS * u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
        gcongr
      push_cast at h4 h5
      have h6 : (LS : ℝ) * (u ^ (2 * (i + 0) + 1) / (2 * (i : ℝ) + 1))
          = LS * u ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
        rw [add_zero]; ring
      simp only [add_zero] at h6 ⊢
      linarith
    have h7 : ∑ t ∈ Finset.range f, u ^ (2 * (i + 1 + t) + 1) / (2 * ((i + 1 + t : ℕ) : ℝ) + 1)
        = ∑ t ∈ Finset.range f, u ^ (2 * (i + (t + 1)) + 1) / (2 * ((i + (t + 1) : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show i + 1 + t = i + (t + 1) by ring]
    rw [h7]
    linarith

/-- The fixed-point series is a lower bound for `LS * atanh (num/den)`. -/
theorem atanhLo_le (K num den : ℕ) (hden : 0 < den) (h : num < den) :
    2 * (atanhLo K num den : ℝ)
      ≤ LS * (Real.log (1 + (num : ℝ) / den) - Real.log (1 - (num : ℝ) / den)) := by
  set u : ℝ := (num : ℝ) / den with hu
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [hu, div_lt_one hden']; exact_mod_cast h
  have hT : ((num * LS / den : ℕ) : ℝ) ≤ LS * u := by
    calc ((num * LS / den : ℕ) : ℝ) ≤ ((num * LS : ℕ) : ℝ) / (den : ℕ) := Nat.cast_div_le
      _ = LS * u := by push_cast; rw [hu]; ring
  have hY : (((num * LS / den) * (num * LS / den) / LS : ℕ) : ℝ) ≤ LS * u ^ 2 := by
    calc (((num * LS / den) * (num * LS / den) / LS : ℕ) : ℝ)
        ≤ (((num * LS / den) * (num * LS / den) : ℕ) : ℝ) / (LS : ℕ) := Nat.cast_div_le
      _ ≤ ((LS * u) * (LS * u)) / (LS : ℕ) := by
          push_cast
          gcongr
      _ = LS * u ^ 2 := by
          have := LS_pos
          field_simp
  have h1 := atanhGo_le u hu0 _ hY K 0 (num * LS / den) 0 (by simpa using hT)
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
  have h2 := sum_le_hasSum (Finset.range K) (fun k _ => by positivity) hs
  have h3 : ∑ t ∈ Finset.range K, (2 : ℝ) * (1 / (2 * (t : ℝ) + 1)) * u ^ (2 * t + 1)
      = 2 * ∑ t ∈ Finset.range K, u ^ (2 * (0 + t) + 1) / (2 * ((0 + t : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [zero_add]; ring
  rw [h3] at h2
  have h4 : (atanhLo K num den : ℝ)
      ≤ LS * ∑ t ∈ Finset.range K, u ^ (2 * (0 + t) + 1) / (2 * ((0 + t : ℕ) : ℝ) + 1) := by
    unfold atanhLo
    simpa using h1
  have := mul_le_mul_of_nonneg_left h2 LS_pos.le
  linarith

/-- The lower enclosure. -/
theorem logLoK_le (K x : ℕ) (hx : 1 ≤ x) : (logLoK K x : ℝ) ≤ LS * Real.log x := by
  have hb1 : 2 ^ x.log2 ≤ x := Nat.log2_self_le (by omega)
  set b : ℕ := 2 ^ x.log2 with hb
  have hbpos : 0 < b := by positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hat := atanhLo_le K (x - b) (x + b) (by omega) (by omega)
  have hsum : (0 : ℝ) < (x : ℝ) + b := by positivity
  have e1 : 1 + ((x - b : ℕ) : ℝ) / ((x + b : ℕ) : ℝ) = 2 * x / (x + b) := by
    rw [Nat.cast_sub hb1]; push_cast; field_simp; ring
  have e2 : 1 - ((x - b : ℕ) : ℝ) / ((x + b : ℕ) : ℝ) = 2 * b / (x + b) := by
    rw [Nat.cast_sub hb1]; push_cast; field_simp; ring
  rw [e1, e2, Real.log_div (by positivity) hsum.ne', Real.log_div (by positivity) hsum.ne',
    Real.log_mul (by norm_num) hxR.ne', Real.log_mul (by norm_num) hbR.ne'] at hat
  have hlb : Real.log (b : ℝ) = x.log2 * Real.log 2 := by
    rw [hb]; push_cast; rw [Real.log_pow]
  have h2 := mul_le_mul_of_nonneg_left L2lo_le (Nat.cast_nonneg x.log2 : (0 : ℝ) ≤ (x.log2 : ℝ))
  unfold logLoK
  push_cast
  rw [hlb] at hat
  nlinarith

/-- The upper enclosure. -/
theorem le_logHiK (K x : ℕ) (hx : 1 ≤ x) : (LS : ℝ) * Real.log x ≤ logHiK K x := by
  have hb1 : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self
  set b : ℕ := 2 ^ (x.log2 + 1) with hb
  have hbpos : 0 < b := by positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hbpos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hat := atanhLo_le K (b - x) (b + x) (by omega) (by omega)
  have hsum : (0 : ℝ) < (b : ℝ) + x := by positivity
  have e1 : 1 + ((b - x : ℕ) : ℝ) / ((b + x : ℕ) : ℝ) = 2 * b / (b + x) := by
    rw [Nat.cast_sub hb1.le]; push_cast; field_simp; ring
  have e2 : 1 - ((b - x : ℕ) : ℝ) / ((b + x : ℕ) : ℝ) = 2 * x / (b + x) := by
    rw [Nat.cast_sub hb1.le]; push_cast; field_simp; ring
  rw [e1, e2, Real.log_div (by positivity) hsum.ne', Real.log_div (by positivity) hsum.ne',
    Real.log_mul (by norm_num) hxR.ne', Real.log_mul (by norm_num) hbR.ne'] at hat
  have hlb : Real.log (b : ℝ) = ((x.log2 + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [hb]; push_cast; rw [Real.log_pow]; push_cast; ring
  have h2 := mul_le_mul_of_nonneg_left le_L2hi
    (Nat.cast_nonneg (x.log2 + 1) : (0 : ℝ) ≤ ((x.log2 + 1 : ℕ) : ℝ))
  rw [hlb] at hat
  have h3 : (((x.log2 + 1) * L2hi : ℕ) : ℝ) - ((2 * atanhLo K (b - x) (b + x) : ℕ) : ℝ)
      ≤ (logHiK K x : ℝ) := by
    unfold logHiK
    rw [← hb, tsub_le_iff_right, ← Nat.cast_add]
    exact_mod_cast le_tsub_add
  push_cast at h3 h2 hat
  nlinarith

theorem logLo_le (x : ℕ) (hx : 1 ≤ x) : (logLo x : ℝ) ≤ LS * Real.log x := logLoK_le 9 x hx

theorem le_logHi (x : ℕ) (hx : 1 ≤ x) : (LS : ℝ) * Real.log x ≤ logHi x := le_logHiK 9 x hx

/-- The enclosure of `LS * log x` for a positive natural number `x`. -/
theorem log_enclosure (x : ℕ) (hx : 1 ≤ x) :
    (logLo x : ℝ) ≤ LS * Real.log x ∧ (LS : ℝ) * Real.log x ≤ logHi x :=
  ⟨logLo_le x hx, le_logHi x hx⟩

end Sec11
end Structural
end Minc24
