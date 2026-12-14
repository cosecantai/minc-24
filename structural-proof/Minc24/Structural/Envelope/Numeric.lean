/-
Lemma 6.5: the numerical part.  `a_k e^Δ ≤ e^k`, `e^Δ ≥ 2^k` if `2k ≤ n`,
`k! ≤ e √k (k/e)^k`, and the final comparison of constants.
-/
import Minc24.Structural.Envelope.Esym

open Finset

namespace Minc24
namespace Structural
namespace Envelope

/-! ## `a_k e^Δ ≤ e^k` -/

theorem vdw_le_exp_mul_vdw_succ (j : ℕ) : vdw j ≤ Real.exp 1 * vdw (j + 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [vdw, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, zero_add,
      Nat.factorial_one, pow_one, mul_one]
    have := Real.add_one_le_exp 1
    linarith
  · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : ((j : ℝ) + 1) / j ≤ Real.exp (1 / (j : ℝ)) := by
      have := Real.add_one_le_exp (1 / (j : ℝ))
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    have h2 : (((j : ℝ) + 1) / j) ^ j ≤ Real.exp 1 := by
      calc (((j : ℝ) + 1) / j) ^ j ≤ Real.exp (1 / (j : ℝ)) ^ j :=
            pow_le_pow_left₀ (by positivity) h1 j
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    rw [div_pow, div_le_iff₀ (by positivity)] at h2
    unfold vdw
    rw [Nat.factorial_succ]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    calc (j.factorial : ℝ)
        = (j.factorial : ℝ) * ((j : ℝ) + 1) ^ j / ((j : ℝ) + 1) ^ j := by
          field_simp
      _ ≤ (j.factorial : ℝ) * (Real.exp 1 * (j : ℝ) ^ j) / ((j : ℝ) + 1) ^ j := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h2 hfac.le
      _ = Real.exp 1 * ((((j : ℝ) + 1) * (j.factorial : ℝ)) / ((j : ℝ) + 1) ^ (j + 1))
            * (j : ℝ) ^ j := by
          rw [pow_succ]
          field_simp

theorem vdw_le_exp_mul_vdw_add (m k : ℕ) : vdw m ≤ Real.exp k * vdw (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := vdw_le_exp_mul_vdw_succ (m + k)
    have e : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp k * Real.exp 1 := by
      rw [← Real.exp_add]
      push_cast
      rfl
    rw [e, ← add_assoc]
    calc vdw m ≤ Real.exp k * vdw (m + k) := ih
      _ ≤ Real.exp k * (Real.exp 1 * vdw (m + k + 1)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by ring

theorem vdw_pos' (m : ℕ) : 0 < vdw m := by
  unfold vdw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity

theorem aCoef_mul_Dexp {m k : ℕ} : aCoef (k + m) k * Dexp (k + m) k = vdw m / vdw (k + m) := by
  have hn : (0 : ℝ) < ((k + m : ℕ) : ℝ) ∨ (k + m = 0) := by
    rcases Nat.eq_zero_or_pos (k + m) with h | h
    · exact Or.inr h
    · exact Or.inl (by exact_mod_cast h)
  rcases hn with hn | hn
  · unfold aCoef Dexp vdw
    rw [Nat.add_sub_cancel_left, div_pow, pow_add]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hfac : (0 : ℝ) < ((k + m).factorial : ℝ) := by positivity
      field_simp
  · have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    subst hk hm
    simp [aCoef, Dexp, vdw]

theorem aCoef_mul_Dexp_le {n k : ℕ} (hk : k ≤ n) : aCoef n k * Dexp n k ≤ Real.exp k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [aCoef_mul_Dexp, div_le_iff₀ (vdw_pos' _), add_comm k m]
  exact vdw_le_exp_mul_vdw_add m k

theorem aCoef_nonneg (n k : ℕ) : 0 ≤ aCoef n k := by
  unfold aCoef
  positivity

/-! ## Lower bounds for `e^Δ` -/

theorem one_le_Dexp {n k : ℕ} (hk : k ≤ n) : 1 ≤ Dexp n k := by
  rcases hk.eq_or_lt with rfl | hlt
  · rw [Dexp_self]
  · unfold Dexp
    apply one_le_pow₀
    have h1 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      have : 0 < n - k := by omega
      exact_mod_cast this
    rw [le_div_iff₀ h1, one_mul]
    exact_mod_cast Nat.sub_le n k

theorem two_pow_le_Dexp {n k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) : (2 : ℝ) ^ k ≤ Dexp n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have hkm : k ≤ m := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le hk' (by exact_mod_cast hkm)
  have e : Dexp (k + m) k = (1 + (k : ℝ) / m) ^ m := by
    simp only [Dexp, Nat.add_sub_cancel_left]
    congr 1
    push_cast
    field_simp
    ring
  rw [e]
  have hp : (1 : ℝ) ≤ (m : ℝ) / k := by
    rw [le_div_iff₀ hk', one_mul]
    exact_mod_cast hkm
  have hb := one_add_mul_self_le_rpow_one_add (s := (k : ℝ) / m)
    (by have : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
        linarith) hp
  have h2 : (2 : ℝ) ≤ (1 + (k : ℝ) / m) ^ ((m : ℝ) / k) := by
    refine le_trans (le_of_eq ?_) hb
    field_simp
    norm_num
  have hbase : (0 : ℝ) ≤ 1 + (k : ℝ) / m := by positivity
  calc (2 : ℝ) ^ k ≤ ((1 + (k : ℝ) / m) ^ ((m : ℝ) / k)) ^ k :=
        pow_le_pow_left₀ (by norm_num) h2 k
    _ = (1 + (k : ℝ) / m) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, ← Real.rpow_natCast]
        congr 1
        field_simp

/-! ## Stirling -/

theorem factorial_sq_le {k : ℕ} (hk1 : 1 ≤ k) :
    (k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k) ^ 2 ≤ Real.exp 1 ^ 2 * k * ((k : ℝ) ^ k) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hk' : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsk : (0 : ℝ) < Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ (by positivity) hs2, div_pow] at h
  have hfac : (0 : ℝ) ≤ ((j + 1).factorial : ℝ) := by positivity
  -- `k! √2 ≤ e √(2k) k^k / e^k`
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
    div_pow] at h2
  have hpos : (0 : ℝ) < (Real.exp 1 ^ (j + 1)) ^ 2 := by positivity
  have h3 : ((j + 1).factorial : ℝ) ^ 2 * 2 * (Real.exp 1 ^ (j + 1)) ^ 2
      ≤ Real.exp 1 ^ 2 * (2 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (j + 1)) ^ 2) := by
    calc ((j + 1).factorial : ℝ) ^ 2 * 2 * (Real.exp 1 ^ (j + 1)) ^ 2
        ≤ Real.exp 1 ^ 2 * (2 * ((j + 1 : ℕ) : ℝ) * ((((j + 1 : ℕ) : ℝ) ^ (j + 1)) ^ 2
            / (Real.exp 1 ^ (j + 1)) ^ 2)) * (Real.exp 1 ^ (j + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 hpos.le
      _ = _ := by
          field_simp
  nlinarith [h3]

/-! ## The comparison of constants -/

theorem exp_one_lt' : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- The numerical inequality behind the second claim of Lemma 6.5. -/
theorem numeric {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    aCoef n k ^ 2 * Ebd n k * ((k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k * (2 : ℝ) ^ k / (k : ℝ) ^ k))
      ≤ 9 * k * ((if 2 * k ≤ n then (5 / 3 : ℝ) else 12 / 5) ^ k) ^ 2 := by
  have hn : 0 < n := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he' := exp_one_lt'
  have hA := aCoef_nonneg n k
  have hD := Dexp_pos hn hk
  have hAD := aCoef_mul_Dexp_le hk
  rw [← Real.exp_one_pow] at hAD
  have hF := factorial_sq_le hk1
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  -- a lower bound `L` for `e^Δ`
  obtain ⟨L, hL0, hLD, hfin⟩ : ∃ L : ℝ, 0 < L ∧ L ≤ Dexp n k ∧
      Real.exp 1 ^ 2 * k * (Real.exp 1 ^ k * (2 : ℝ) ^ k) / L
        ≤ 9 * k * ((if 2 * k ≤ n then (5 / 3 : ℝ) else 12 / 5) ^ k) ^ 2 := by
    by_cases h2 : 2 * k ≤ n
    · refine ⟨2 ^ k, by positivity, two_pow_le_Dexp hk1 h2, ?_⟩
      simp only [h2, ↓reduceIte]
      have e1 : Real.exp 1 ^ 2 * k * (Real.exp 1 ^ k * (2 : ℝ) ^ k) / 2 ^ k
          = Real.exp 1 ^ 2 * k * Real.exp 1 ^ k := by
        field_simp
      have e2 : (((5 / 3 : ℝ)) ^ k) ^ 2 = (25 / 9 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e1, e2]
      have h3 : Real.exp 1 ^ k ≤ (25 / 9 : ℝ) ^ k :=
        pow_le_pow_left₀ he.le (by linarith) k
      have h4 : Real.exp 1 ^ 2 ≤ 9 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right h4 hk'.le) h3 (by positivity) (by positivity)
    · refine ⟨1, one_pos, one_le_Dexp hk, ?_⟩
      simp only [h2, ↓reduceIte]
      rw [div_one]
      have e2 : (((12 / 5 : ℝ)) ^ k) ^ 2 = (144 / 25 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [e2, ← mul_pow]
      have h3 : (Real.exp 1 * 2) ^ k ≤ (144 / 25 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have h4 : Real.exp 1 ^ 2 ≤ 9 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right h4 hk'.le) h3 (by positivity) (by positivity)
  refine le_trans ?_ hfin
  -- `a_k² e^Δ ≤ e^{2k} / L`
  have h1 : aCoef n k ^ 2 * Dexp n k ≤ (Real.exp 1 ^ k) ^ 2 / L := by
    rw [le_div_iff₀ hL0]
    have h5 : (aCoef n k * Dexp n k) ^ 2 ≤ (Real.exp 1 ^ k) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hA hD.le) hAD 2
    have h6 : aCoef n k ^ 2 * Dexp n k * L ≤ aCoef n k ^ 2 * Dexp n k * Dexp n k :=
      mul_le_mul_of_nonneg_left hLD (by positivity)
    nlinarith
  unfold Ebd
  have hW : (0 : ℝ) ≤ (k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k * (2 : ℝ) ^ k) / ((k : ℝ) ^ k) ^ 2 := by
    positivity
  calc aCoef n k ^ 2 * (Dexp n k / (k : ℝ) ^ k)
        * ((k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k * (2 : ℝ) ^ k / (k : ℝ) ^ k))
      = (aCoef n k ^ 2 * Dexp n k)
          * ((k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k * (2 : ℝ) ^ k) / ((k : ℝ) ^ k) ^ 2) := by
        field_simp
    _ ≤ ((Real.exp 1 ^ k) ^ 2 / L)
          * ((k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k * (2 : ℝ) ^ k) / ((k : ℝ) ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 hW
    _ = ((k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k) ^ 2)
          * ((Real.exp 1 ^ k * (2 : ℝ) ^ k) / (L * ((k : ℝ) ^ k) ^ 2)) := by
        field_simp
    _ ≤ (Real.exp 1 ^ 2 * k * ((k : ℝ) ^ k) ^ 2)
          * ((Real.exp 1 ^ k * (2 : ℝ) ^ k) / (L * ((k : ℝ) ^ k) ^ 2)) :=
        mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by
        field_simp

end Envelope
end Structural
end Minc24
