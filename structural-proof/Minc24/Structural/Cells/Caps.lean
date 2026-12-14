/-
Section 9 of the paper, soundness of the checker: square roots rounded up to a tick, and the
caps (the rule (9.1)).
-/
import Minc24.Structural.Cells.Checker
import Minc24.Finite.Sound
import Minc24.Profile

open Finset

namespace Minc24
namespace Structural
namespace Cells

open Minc24.Finite (der der_eq)

/-! ### Square roots -/

theorem sqrtPick_eq (m s : ℕ) : sqrtPick m s = Nat.sqrt m := by
  unfold sqrtPick
  split_ifs with h
  · exact Nat.eq_sqrt.mpr h
  · rfl

theorem isqrt_eq (m : ℕ) : isqrt m = Nat.sqrt m := sqrtPick_eq m _

theorem TICK_pos : (0 : ℝ) < (TICK : ℝ) := by
  unfold TICK
  positivity

/-- `√(x/y) ≤ root x y` ticks. -/
theorem sqrt_le_root (x : ℕ) {y : ℕ} (hy : 0 < y) :
    Real.sqrt ((x : ℝ) / y) ≤ (root x y : ℝ) / TICK := by
  have hT := TICK_pos
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [Real.sqrt_le_left (by positivity)]
  unfold root
  rw [isqrt_eq]
  set m := x * TICK ^ 2 / y with hm
  have h1 : m < (1 + Nat.sqrt m) ^ 2 := by
    have := Nat.lt_succ_sqrt m
    rw [Nat.succ_eq_add_one] at this
    nlinarith [this]
  have h2 : x * TICK ^ 2 < (m + 1) * y := by
    rw [hm]
    have := Nat.lt_div_mul_add (a := x * TICK ^ 2) hy
    nlinarith [this]
  have h3 : ((x : ℝ) * (TICK : ℝ) ^ 2) < ((m : ℝ) + 1) * y := by exact_mod_cast h2
  have h4 : ((m : ℝ) + 1) ≤ ((1 + Nat.sqrt m : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  rw [div_pow, div_le_div_iff₀ hy' (by positivity)]
  nlinarith [h3, h4, hy']

/-- A nonnegative number whose square is at most `x/y` is at most `root x y` ticks. -/
theorem le_root_of_sq_le {X : ℝ} (x : ℕ) {y : ℕ} (hy : 0 < y)
    (h : X ^ 2 ≤ (x : ℝ) / y) : X ≤ (root x y : ℝ) / TICK :=
  (Real.le_sqrt_of_sq_le h).trans (sqrt_le_root x hy)

/-! ### Caps -/

theorem Rk_eq {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) :
    Rk n k = (rkNum n k (numDerangements n) : ℝ) / (rkDen n k : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 : ((m + 3 - 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    have : m + 3 - 1 = m + 2 := by omega
    rw [this]; push_cast; ring
  have h2 : ((m + 3 - 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    have : m + 3 - 2 = m + 1 := by omega
    rw [this]; push_cast; ring
  have h3 : (0 : ℝ) < ((m + 3 - k : ℕ) : ℝ) := by
    have : 0 < m + 3 - k := by omega
    exact_mod_cast this
  have h4 : m + 3 - 1 - 1 = m + 3 - 2 := by omega
  unfold Rk rkNum rkDen vdw gur
  rw [h4]
  push_cast
  have h5 : ((m : ℝ) + 3 - 1) = (m : ℝ) + 2 := by ring
  have h6 : ((m : ℝ) + 2 - 1) = (m : ℝ) + 1 := by ring
  rw [h5, h6, ← pow_mul, div_pow]
  have hf : (0 : ℝ) < ((m + 3 - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have ha : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hb : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp

theorem cubic_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

/-- The sum of the `k` largest half-costs of a side of a competitor is at most `c` as soon as the
rule (9.1) fails at `2 (c + 1)`. -/
theorem cap_sound (hbud : BudgetExpStatement) {n : ℕ} (hn : 3 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) {k c : ℕ} (hk : k < n)
    (hc : capOK n (rkNum n k (der n)) (rkDen n k) (c + 1) = false) :
    topSum (rowCost U) k ≤ c ∧ topSum (colCost U) k ≤ c := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  -- the failure of the rule in real numbers
  rw [der_eq] at hc
  unfold capOK expOK at hc
  rw [decide_eq_false_iff_not, not_le] at hc
  have hcR : (6 * (((n - 1 : ℕ) : ℝ) ^ 3) ^ 3 * (rkNum n k (numDerangements n) : ℝ))
      < (6 * (((n - 1 : ℕ) : ℝ) ^ 3) ^ 3 + 6 * ((n : ℝ) * ((c : ℝ) + 1)) * (((n - 1 : ℕ) : ℝ) ^ 3) ^ 2
        + 3 * ((n : ℝ) * ((c : ℝ) + 1)) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 3
        + ((n : ℝ) * ((c : ℝ) + 1)) ^ 3) * (rkDen n k : ℝ) := by exact_mod_cast hc
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hn1] at hcR
  have hDen : (0 : ℝ) < (rkDen n k : ℝ) := by
    have : 0 < rkDen n k := by
      unfold rkDen
      have h1 : 0 < n - 1 := by omega
      have h2 : 0 < n - 2 := by omega
      positivity
    exact_mod_cast this
  set y0 : ℝ := (n : ℝ) * ((c : ℝ) + 1) / ((n : ℝ) - 1) ^ 3 with hy0
  have hy0nn : 0 ≤ y0 := by positivity
  have hfail : Rk n k < 1 + y0 + y0 ^ 2 / 2 + y0 ^ 3 / 6 := by
    rw [Rk_eq hn hk, div_lt_iff₀ hDen]
    have hb : (0 : ℝ) < ((n : ℝ) - 1) ^ 3 := by positivity
    have e : (1 + y0 + y0 ^ 2 / 2 + y0 ^ 3 / 6) * (rkDen n k : ℝ)
        = (6 * (((n : ℝ) - 1) ^ 3) ^ 3 + 6 * ((n : ℝ) * ((c : ℝ) + 1)) * (((n : ℝ) - 1) ^ 3) ^ 2
          + 3 * ((n : ℝ) * ((c : ℝ) + 1)) ^ 2 * ((n : ℝ) - 1) ^ 3
          + ((n : ℝ) * ((c : ℝ) + 1)) ^ 3) * (rkDen n k : ℝ) / (6 * (((n : ℝ) - 1) ^ 3) ^ 3) := by
      rw [hy0]
      field_simp
      ring
    rw [e, lt_div_iff₀ (by positivity)]
    linarith
  -- one side
  have key : ∀ f : Fin n → ℕ,
      (∀ K : Finset (Fin n), K.card < n →
        Real.exp (betaR n * ∑ i ∈ K, (2 * (f i : ℝ))) ≤ Rk n K.card) → topSum f k ≤ c := by
    intro f hf
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨K, hKc, hKs⟩ := exists_topSum_eq f (k := k) (by rw [Fintype.card_fin]; omega)
    have h1 := hf K (by omega)
    rw [hKc] at h1
    have hs : ((c : ℝ) + 1) ≤ ∑ i ∈ K, (f i : ℝ) := by
      have : c + 1 ≤ ∑ i ∈ K, f i := by omega
      exact_mod_cast this
    have hy : y0 ≤ betaR n * ∑ i ∈ K, (2 * (f i : ℝ)) := by
      rw [hy0, ← Finset.mul_sum]
      unfold betaR
      rw [div_le_iff₀ (by positivity)]
      have e : (n : ℝ) / (2 * ((n : ℝ) - 1) ^ 3) * (2 * ∑ i ∈ K, (f i : ℝ)) * ((n : ℝ) - 1) ^ 3
          = (n : ℝ) * ∑ i ∈ K, (f i : ℝ) := by
        field_simp
      rw [e]
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have h2 := cubic_le_exp (hy0nn.trans hy)
    have h3 : 1 + y0 + y0 ^ 2 / 2 + y0 ^ 3 / 6
        ≤ 1 + (betaR n * ∑ i ∈ K, (2 * (f i : ℝ))) + (betaR n * ∑ i ∈ K, (2 * (f i : ℝ))) ^ 2 / 2
          + (betaR n * ∑ i ∈ K, (2 * (f i : ℝ))) ^ 3 / 6 := by
      gcongr
    linarith
  exact ⟨key _ fun K hK => (hbud n U K hn hU hper hK).1,
    key _ fun K hK => (hbud n U K hn hU hper hK).2⟩

/-- The caps as a function of `k`. -/
def capFn (cl : List ℕ) : ℕ → ℕ := fun k => cl.getD (k - 1) 0

theorem capsOK_sound (hbud : BudgetExpStatement) {n : ℕ} (hn : 3 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) {cl : List ℕ} (h : capsOK n (der n) cl = true)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ numCaps n) :
    topSum (rowCost U) k ≤ capFn cl k ∧ topSum (colCost U) k ≤ capFn cl k := by
  unfold capsOK at h
  rw [List.all_eq_true] at h
  have h1 := h (k - 1) (List.mem_range.mpr (by omega))
  have e : k - 1 + 1 = k := by omega
  rw [e] at h1
  have hkn : k < n := by
    unfold numCaps at hk
    omega
  exact cap_sound hbud hn U hU hper hkn (by simpa [capFn] using h1)

theorem numCaps_lt {n : ℕ} (hn : 2 ≤ n) : numCaps n < n := by
  unfold numCaps; omega

theorem one_le_numCaps {n : ℕ} (hn : 2 ≤ n) : 1 ≤ numCaps n := by
  unfold numCaps; omega

end Cells
end Structural
end Minc24
