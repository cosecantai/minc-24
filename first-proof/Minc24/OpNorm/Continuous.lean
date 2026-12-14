/-
Lemma 5.3 (continuous form of the recursion).
-/
import Minc24.OpNorm.Heavy

open Finset Matrix

namespace Minc24

/-- One step of the continuous recursion. -/
theorem cont_step (W j s y : ℝ) (hs : j * W - j ^ 2 / 2 ≤ s) (hy : 1 ≤ y)
    (h : W ^ 2 < 2 * s + y ^ 2) : (j + 1) * W - (j + 1) ^ 2 / 2 < s + y := by
  by_cases hdt : (W - j) - 1 ≤ s - (j * W - j ^ 2 / 2)
  · nlinarith
  · push Not at hdt
    have hd : 0 ≤ s - (j * W - j ^ 2 / 2) := by linarith
    have ht : 0 ≤ W - j - 1 := by linarith
    have h1 : ((W - j) - (s - (j * W - j ^ 2 / 2))) ^ 2 < y ^ 2 := by
      nlinarith [mul_nonneg hd (show 0 ≤ 2 * (W - j) - 2 - (s - (j * W - j ^ 2 / 2)) by linarith)]
    have h2 := abs_lt_of_sq_lt_sq h1 (by linarith)
    have h3 := le_abs_self ((W - j) - (s - (j * W - j ^ 2 / 2)))
    nlinarith

theorem continuous_form : ContinuousStatement := by
  intro n U k V h hk1 hkn hVr hVc hkW
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hW0 : 0 ≤ 1 + 2 * V / k + k / 2 := le_trans hk0.le hkW
  refine ⟨hW0, ?_⟩
  by_contra hz
  generalize hWdef : 1 + 2 * V / k + k / 2 = W at *
  let S : ℕ → ℝ := fun j => ((j + topSum (rowCost U) j + topSum (colCost U) j : ℕ) : ℝ)
  have step : ∀ j : ℕ, j < k → (j : ℝ) * W - (j : ℝ) ^ 2 / 2 ≤ S j →
      ((j + 1 : ℕ) : ℝ) * W - ((j + 1 : ℕ) : ℝ) ^ 2 / 2 < S (j + 1) := by
    intro j hj hb
    obtain ⟨ρ, γ, hρ, hγ, hop⟩ := heavy_sorted h j (by omega)
    have hlt : W ^ 2 < 2 * S j + ((1 + ρ + γ : ℕ) : ℝ) ^ 2 := by
      by_contra hcon
      push Not at hcon
      exact hz (hop.mono hcon)
    have hy : (1 : ℝ) ≤ ((1 + ρ + γ : ℕ) : ℝ) := by
      have : 1 ≤ 1 + ρ + γ := by omega
      exact_mod_cast this
    have := cont_step W j (S j) _ hb hy hlt
    have e : S (j + 1) = S j + ((1 + ρ + γ : ℕ) : ℝ) := by
      simp only [S]
      rw [hρ, hγ]
      push_cast
      ring
    rw [e]
    push_cast at this ⊢
    exact this
  have ind : ∀ j : ℕ, j ≤ k → (j : ℝ) * W - (j : ℝ) ^ 2 / 2 ≤ S j := by
    intro j
    induction j with
    | zero => intro _; simp [S, topSum_zero']
    | succ j ih =>
      intro hj
      exact (step j (by omega) (ih (by omega))).le
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hfin := step j (by omega) (ind j (by omega))
  have hS : S (j + 1) ≤ ((j + 1 : ℕ) : ℝ) + 2 * V := by
    simp only [S]
    push_cast at hVr hVc ⊢
    linarith
  have hb : ((j + 1 : ℕ) : ℝ) * W - ((j + 1 : ℕ) : ℝ) ^ 2 / 2 = ((j + 1 : ℕ) : ℝ) + 2 * V := by
    rw [← hWdef]
    field_simp
    ring
  linarith

end Minc24
