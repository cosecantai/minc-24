/-
Orders `n ≥ 625`, Step 4 (tail): an `n`-independent rational majorant `K i j` for the
normalised tail coefficients `rr n i j / (j! n^{j/2})`.
-/
import Minc24.Defs

open Finset

namespace Minc24
namespace Large

/-- Auxiliary pair `(K_{i,j}, K_{i,j+1})`. -/
def KAux (i : ℕ) : ℕ → ℚ × ℚ
  | 0 => (1, ((2 : ℚ) + i) / 25)
  | j + 1 =>
    let p := KAux i j
    (p.2, (2 * ((j : ℚ) + 2) + i) / (25 * ((j : ℚ) + 2)) * p.2 + 1 / ((j : ℚ) + 2) * p.1)

/-- The majorant: `K_{i,0} = 1`, `K_{i,1} = (2+i)/25`,
`K_{i,j} = ((2j+i)/(25j)) K_{i,j-1} + (1/j) K_{i,j-2}`. -/
def K (i j : ℕ) : ℚ := (KAux i j).1

theorem K_zero (i : ℕ) : K i 0 = 1 := rfl

theorem K_one (i : ℕ) : K i 1 = ((2 : ℚ) + i) / 25 := rfl

theorem K_succ_succ (i j : ℕ) :
    K i (j + 2) = (2 * ((j : ℚ) + 2) + i) / (25 * ((j : ℚ) + 2)) * K i (j + 1)
      + 1 / ((j : ℚ) + 2) * K i j := rfl

theorem K_nonneg (i : ℕ) : ∀ j, 0 ≤ K i j := by
  have h : ∀ j, 0 ≤ K i j ∧ 0 ≤ K i (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by rw [K_zero]; norm_num, ?_⟩
      rw [K_one]; positivity
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [K_succ_succ]
      have h1 := ih.1
      have h2 := ih.2
      positivity
  exact fun j => (h j).1

/-! ### Claim A -/

/-- Claim A: `0 ≤ r_j ≤ j! n^{j/2} K_{i,j}` for `j ≤ n - i`, `n ≥ 625`. -/
theorem rr_bound {n : ℕ} (hn : 625 ≤ n) (i : ℕ) :
    ∀ j, j ≤ n - i →
      0 ≤ rr n i j ∧ ((rr n i j : ℤ) : ℝ) ≤ (j.factorial : ℝ) * Real.sqrt n ^ j * (K i j : ℝ) := by
  have hs25 : (25 : ℝ) ≤ Real.sqrt n := by
    rw [show (25 : ℝ) = Real.sqrt (25 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have : (625 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  set s := Real.sqrt n with hs
  have key : ∀ j, (j ≤ n - i → 0 ≤ rr n i j ∧
        ((rr n i j : ℤ) : ℝ) ≤ (j.factorial : ℝ) * s ^ j * (K i j : ℝ)) ∧
      (j + 1 ≤ n - i → 0 ≤ rr n i (j + 1) ∧
        ((rr n i (j + 1) : ℤ) : ℝ) ≤ ((j + 1).factorial : ℝ) * s ^ (j + 1) * (K i (j + 1) : ℝ)) := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [rr_zero, K_zero]; simp
      · rw [rr_one, K_one]
        refine ⟨by positivity, ?_⟩
        push_cast
        simp only [Nat.factorial, Nat.mul_one, Nat.cast_one, one_mul, pow_one]
        have hi : (0 : ℝ) ≤ 2 + (i : ℝ) := by positivity
        nlinarith
    | succ j ih =>
      refine ⟨ih.2, fun hj => ?_⟩
      obtain ⟨h0, hb0⟩ := ih.1 (by omega)
      obtain ⟨h1, hb1⟩ := ih.2 (by omega)
      have hK0 : (0 : ℝ) ≤ (K i j : ℝ) := by exact_mod_cast K_nonneg i j
      have hK1 : (0 : ℝ) ≤ (K i (j + 1) : ℝ) := by exact_mod_cast K_nonneg i (j + 1)
      have hC : (0 : ℤ) ≤ (n : ℤ) - i - ((j : ℤ) + 2) := by omega
      have hC' : ((n : ℤ) - i - ((j : ℤ) + 2)) ≤ n := by omega
      rw [show j + 1 + 1 = j + 2 from rfl, rr_succ_succ]
      refine ⟨by positivity, ?_⟩
      rw [K_succ_succ]
      push_cast
      have hCr : (0 : ℝ) ≤ (n : ℝ) - i - ((j : ℝ) + 2) := by exact_mod_cast hC
      have hCr' : (n : ℝ) - i - ((j : ℝ) + 2) ≤ n := by exact_mod_cast hC'
      have hr0 : (0 : ℝ) ≤ ((rr n i j : ℤ) : ℝ) := by exact_mod_cast h0
      have hr1 : (0 : ℝ) ≤ ((rr n i (j + 1) : ℤ) : ℝ) := by exact_mod_cast h1
      have hf1 : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * ((j + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf0 : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hs0 : (0 : ℝ) ≤ s := by linarith
      -- first summand
      have e1 : (2 * ((j : ℝ) + 2) + i) * ((rr n i (j + 1) : ℤ) : ℝ)
          ≤ (2 * ((j : ℝ) + 2) + i) * (((j + 1).factorial : ℝ) * s ^ (j + 1) * (K i (j + 1) : ℝ))
            * (s / 25) := by
        have hA : (0 : ℝ) ≤ 2 * ((j : ℝ) + 2) + i := by positivity
        have h25 : (1 : ℝ) ≤ s / 25 := by rw [le_div_iff₀ (by norm_num)]; linarith
        have hX : (0 : ℝ) ≤ ((j + 1).factorial : ℝ) * s ^ (j + 1) * (K i (j + 1) : ℝ) := by
          positivity
        calc (2 * ((j : ℝ) + 2) + i) * ((rr n i (j + 1) : ℤ) : ℝ)
            ≤ (2 * ((j : ℝ) + 2) + i)
                * (((j + 1).factorial : ℝ) * s ^ (j + 1) * (K i (j + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hb1 hA
          _ = (2 * ((j : ℝ) + 2) + i)
                * (((j + 1).factorial : ℝ) * s ^ (j + 1) * (K i (j + 1) : ℝ)) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h25 (mul_nonneg hA hX)
      -- second summand
      have e2 : ((n : ℝ) - i - ((j : ℝ) + 2)) * ((j : ℝ) + 1) * ((rr n i j : ℤ) : ℝ)
          ≤ (n : ℝ) * ((j : ℝ) + 1) * ((j.factorial : ℝ) * s ^ j * (K i j : ℝ)) := by
        have hX : (0 : ℝ) ≤ (j.factorial : ℝ) * s ^ j * (K i j : ℝ) := by positivity
        have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
        calc ((n : ℝ) - i - ((j : ℝ) + 2)) * ((j : ℝ) + 1) * ((rr n i j : ℤ) : ℝ)
            ≤ (n : ℝ) * ((j : ℝ) + 1) * ((rr n i j : ℤ) : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hr0
              exact mul_le_mul_of_nonneg_right hCr' hj1
          _ ≤ _ := mul_le_mul_of_nonneg_left hb0 (by positivity)
      have e3 : (2 * ((j : ℝ) + 2) + i) * (((j + 1).factorial : ℝ) * s ^ (j + 1) * (K i (j + 1) : ℝ))
            * (s / 25)
          + (n : ℝ) * ((j : ℝ) + 1) * ((j.factorial : ℝ) * s ^ j * (K i j : ℝ))
          = ((j + 2).factorial : ℝ) * s ^ (j + 2)
            * ((2 * ((j : ℝ) + 2) + i) / (25 * ((j : ℝ) + 2)) * (K i (j + 1) : ℝ)
              + 1 / ((j : ℝ) + 2) * (K i j : ℝ)) := by
        rw [hf1, hf0, ← hss]
        field_simp
        ring
      linarith
  exact fun j => (key j).1

/-! ### Claim B -/

set_option maxRecDepth 100000 in
theorem K_base_79 : K 0 79 ≤ (1 / 4) ^ 79 ∧ K 1 79 ≤ (1 / 4) ^ 79 ∧ K 2 79 ≤ (1 / 4) ^ 79 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem K_base_80 : K 0 80 ≤ (1 / 4) ^ 80 ∧ K 1 80 ≤ (1 / 4) ^ 80 ∧ K 2 80 ≤ (1 / 4) ^ 80 := by
  decide +kernel

/-- Claim B: `K_{i,j} ≤ 4^{-j}` for `j ≥ 79`, `i ≤ 2`. -/
theorem K_le_pow {i : ℕ} (hi : i ≤ 2) : ∀ j, 79 ≤ j → K i j ≤ (1 / 4) ^ j := by
  have h79 : K i 79 ≤ (1 / 4) ^ 79 := by
    interval_cases i
    · exact K_base_79.1
    · exact K_base_79.2.1
    · exact K_base_79.2.2
  have h80 : K i 80 ≤ (1 / 4) ^ 80 := by
    interval_cases i
    · exact K_base_80.1
    · exact K_base_80.2.1
    · exact K_base_80.2.2
  have key : ∀ m, K i (m + 79) ≤ (1 / 4) ^ (m + 79) ∧ K i (m + 80) ≤ (1 / 4) ^ (m + 80) := by
    intro m
    induction m with
    | zero => exact ⟨h79, h80⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e : m + 1 + 80 = (m + 79) + 2 := by ring
      rw [e, K_succ_succ]
      obtain ⟨h0, h1⟩ := ih
      rw [show m + 80 = m + 79 + 1 from rfl] at h1
      set a := K i (m + 79) with ha
      set b := K i (m + 79 + 1) with hb
      have hiq : (i : ℚ) ≤ 2 := by exact_mod_cast hi
      have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      have hj : (0 : ℚ) < ((m + 79 : ℕ) : ℚ) + 2 := by positivity
      have hc1 : (0 : ℚ) ≤ (2 * (((m + 79 : ℕ) : ℚ) + 2) + i) / (25 * (((m + 79 : ℕ) : ℚ) + 2)) := by
        positivity
      have hc2 : (0 : ℚ) ≤ 1 / (((m + 79 : ℕ) : ℚ) + 2) := by positivity
      have hp : (0 : ℚ) < (1 / 4) ^ (m + 79) := by positivity
      calc (2 * (((m + 79 : ℕ) : ℚ) + 2) + i) / (25 * (((m + 79 : ℕ) : ℚ) + 2)) * b
            + 1 / (((m + 79 : ℕ) : ℚ) + 2) * a
          ≤ (2 * (((m + 79 : ℕ) : ℚ) + 2) + i) / (25 * (((m + 79 : ℕ) : ℚ) + 2))
              * (1 / 4) ^ (m + 79 + 1)
            + 1 / (((m + 79 : ℕ) : ℚ) + 2) * (1 / 4) ^ (m + 79) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h0 hc2)
        _ = (1 / 4) ^ (m + 79 + 2)
              * ((4 * (2 * (((m + 79 : ℕ) : ℚ) + 2) + i) + 400) / (25 * (((m + 79 : ℕ) : ℚ) + 2))) := by
            rw [pow_succ, pow_succ, pow_succ]
            field_simp
            ring
        _ ≤ (1 / 4) ^ (m + 79 + 2) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]
            push_cast
            nlinarith
        _ = (1 / 4) ^ (m + 79 + 2) := mul_one _
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 79 := ⟨j - 79, by omega⟩
  exact (key m).1

/-! ### Bounds for `alpha`, `beta`, `gamma` -/

section abc
variable {n : ℕ}

theorem alpha_bound (hn : 625 ≤ n) {l : ℕ} (hl : l ≤ n) :
    0 ≤ (alpha n l : ℝ) ∧ (alpha n l : ℝ) ≤ Real.sqrt n ^ l * (K 0 l : ℝ) := by
  obtain ⟨h0, h1⟩ := rr_bound hn 0 l (by omega)
  have hf : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hr : (0 : ℝ) ≤ ((rr n 0 l : ℤ) : ℝ) := by exact_mod_cast h0
  have e : (alpha n l : ℝ) = ((rr n 0 l : ℤ) : ℝ) / (l.factorial : ℝ) := by
    unfold alpha; push_cast; rfl
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hf]
  linarith

theorem beta_bound (hn : 625 ≤ n) {m : ℕ} (hm : m + 1 ≤ n) :
    0 ≤ (beta n (m + 1) : ℝ) ∧
      (beta n (m + 1) : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 2) * (Real.sqrt n ^ m * (K 1 m : ℝ)) := by
  obtain ⟨h0, h1⟩ := rr_bound hn 1 m (by omega)
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hr : (0 : ℝ) ≤ ((rr n 1 m : ℤ) : ℝ) := by exact_mod_cast h0
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 2) := by
    apply div_nonneg <;> linarith
  have e : (beta n (m + 1) : ℝ)
      = (n : ℝ) / ((n : ℝ) - 2) * (((rr n 1 m : ℤ) : ℝ) / (m.factorial : ℝ)) := by
    have hb : beta n (m + 1)
        = (n : ℚ) / ((n : ℚ) - 2) * ((rr n 1 m : ℚ) / m.factorial) := by
      simp [beta]
    rw [hb]
    push_cast; rfl
  rw [e]
  refine ⟨by positivity, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hc
  rw [div_le_iff₀ hf]
  linarith

theorem gamma_bound (hn : 625 ≤ n) {m : ℕ} (hm : m + 2 ≤ n) :
    0 ≤ (gamma n (m + 2) : ℝ) ∧
      (gamma n (m + 2) : ℝ) ≤ (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3))
        * (Real.sqrt n ^ m * (K 2 m : ℝ)) := by
  obtain ⟨h0, h1⟩ := rr_bound hn 2 m (by omega)
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hr : (0 : ℝ) ≤ ((rr n 2 m : ℤ) : ℝ) := by exact_mod_cast h0
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
    apply div_nonneg (by positivity)
    apply mul_nonneg <;> linarith
  have e : (gamma n (m + 2) : ℝ)
      = (n : ℝ) ^ 2 / (((n : ℝ) - 2) * ((n : ℝ) - 3))
        * (((rr n 2 m : ℤ) : ℝ) / (m.factorial : ℝ)) := by
    have hb : gamma n (m + 2)
        = (n : ℚ) ^ 2 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) * ((rr n 2 m : ℚ) / m.factorial) := by
      simp [gamma]
    rw [hb]
    push_cast; rfl
  rw [e]
  refine ⟨by positivity, ?_⟩
  apply mul_le_mul_of_nonneg_left _ hc
  rw [div_le_iff₀ hf]
  linarith

end abc

end Large
end Minc24
