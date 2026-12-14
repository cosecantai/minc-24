/-
The two-slot tail bound (Proposition 7.1): assembly of Steps A–E.
-/
import Minc24.Tail.Star

open Finset Matrix

namespace Minc24

namespace Tail

variable {n : ℕ}

/-! ### Gram matrices -/

theorem gram_sym (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (B * Bᵀ) i j = (B * Bᵀ) j i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem gram_row (B : Matrix (Fin n) (Fin n) ℝ) (hcol : ∀ j, ∑ i, B i j = 0) (i : Fin n) :
    ∑ j, (B * Bᵀ) i j = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]

theorem gram_diag (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (B * Bᵀ) i i = ∑ j, B i j ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem gram_p_le (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hB : OpBoundSq B c) :
    ∑ i, ∑ j, (B * Bᵀ) i j ^ 2 ≤ c * ∑ i, ∑ j, B i j ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have := hB (fun k => B j k)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

theorem sum_sq_eq_trace (G : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, G i j = G j i) :
    ∑ i, ∑ j, G i j ^ 2 = Matrix.trace (G * G) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]

theorem gram_p_eq (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, (Bᵀ * B) i j ^ 2 = ∑ i, ∑ j, (B * Bᵀ) i j ^ 2 := by
  have s1 : ∀ i j, (Bᵀ * B) i j = (Bᵀ * B) j i := fun i j => gram_sym Bᵀ i j
  rw [sum_sq_eq_trace _ s1, sum_sq_eq_trace _ (gram_sym B), Matrix.mul_assoc Bᵀ B (Bᵀ * B),
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-! ### The final algebra -/

theorem gram_bound (κ ν0 ν1 ν2 α β γ p L u q e Φ : ℝ)
    (h2 : κ * ν2 = α) (h1 : κ * ν1 = α - β) (h0 : κ * ν0 = α - 2 * β + γ)
    (hΦ : Φ = (ν2 - 2 * ν1 + 2 * ν0) * p + (8 * ν1 - 6 * ν0 - 2 * ν2) * L
      + (ν2 - 2 * ν1 + ν0) * u ^ 2)
    (hp0 : 0 ≤ p) (hp : p ≤ e ^ 2 * u) (hL0 : 0 ≤ L) (hL : L ≤ q * u) :
    κ * Φ ≤ 2 * u * (max (α / 2 - β + γ) 0 * e ^ 2 + max (2 * β - 3 * γ) 0 * q
      + max (γ / 2) 0 * u) := by
  have hκΦ : κ * Φ = 2 * ((α / 2 - β + γ) * p + (2 * β - 3 * γ) * L + γ / 2 * u ^ 2) := by
    rw [hΦ]
    linear_combination (p - 2 * L + u ^ 2) * h2 + (-2 * p + 8 * L - 2 * u ^ 2) * h1
      + (2 * p - 6 * L + u ^ 2) * h0
  have A : (α / 2 - β + γ) * p ≤ max (α / 2 - β + γ) 0 * (e ^ 2 * u) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0).trans
      (mul_le_mul_of_nonneg_left hp (le_max_right _ _))
  have Bq : (2 * β - 3 * γ) * L ≤ max (2 * β - 3 * γ) 0 * (q * u) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0).trans
      (mul_le_mul_of_nonneg_left hL (le_max_right _ _))
  have C : γ / 2 * u ^ 2 ≤ max (γ / 2) 0 * u ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg u)
  rw [hκΦ]
  nlinarith [A, Bq, C]

theorem coef_identity (N l : ℕ) (hl : l ≤ N) :
    aCoef (N + 2) (l + 2) * 2
      = ((N + 2 : ℕ) : ℝ) / (((N + 2 : ℕ) : ℝ) - 1) / ((l + 2).choose 2 : ℝ)
        * ((kap (N + 2) l N : ℚ) : ℝ) * ((l + 2).factorial : ℝ) := by
  unfold aCoef kap
  have e1 : N + 2 - (l + 2) = N - l := by omega
  have f1 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 1) * N.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f2 : ((l + 2).factorial : ℝ) = ((l : ℝ) + 2) * ((l : ℝ) + 1) * l.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f3 : ((l + 2).choose 2 : ℝ) = ((l : ℝ) + 2) * ((l : ℝ) + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have p1 : (N.factorial : ℝ) ≠ 0 := by positivity
  have p2 : (l.factorial : ℝ) ≠ 0 := by positivity
  have p3 : ((N : ℝ) + 2) ≠ 0 := by positivity
  have p4 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have p5 : ((l : ℝ) + 2) ≠ 0 := by positivity
  have p6 : ((l : ℝ) + 1) ≠ 0 := by positivity
  rw [e1, f1, f2, f3]
  push_cast
  have p7 : ((N : ℝ) + 2 - 1) ≠ 0 := by
    have : ((N : ℝ) + 2 - 1) = (N : ℝ) + 1 := by ring
    rw [this]; exact p4
  field_simp
  ring

theorem kap_pos (N l : ℕ) : 0 < ((kap (N + 2) l N : ℚ) : ℝ) := by
  have : 0 < kap (N + 2) l N := by
    unfold kap
    positivity
  exact_mod_cast this

theorem final_step (N l : ℕ) (hl : l ≤ N) (t Φ1 Φ2 u Y e : ℝ) (he : 0 ≤ e)
    (h1 : 0 ≤ Φ1) (h2 : 0 ≤ Φ2) (hCS : t ^ 2 ≤ (e ^ 2) ^ (l - 2) * (Φ1 * Φ2))
    (hb1 : ((kap (N + 2) l N : ℚ) : ℝ) * Φ1 ≤ 2 * u * Y)
    (hb2 : ((kap (N + 2) l N : ℚ) : ℝ) * Φ2 ≤ 2 * u * Y) :
    aCoef (N + 2) (l + 2) * |t| / ((l + 2).factorial : ℝ)
      ≤ u * (e ^ (l - 2) * (((N + 2 : ℕ) : ℝ) / (((N + 2 : ℕ) : ℝ) - 1)
        / ((l + 2).choose 2 : ℝ) * Y)) := by
  set κ := ((kap (N + 2) l N : ℚ) : ℝ) with hκ
  have hκpos : 0 < κ := kap_pos N l
  set M := 2 * u * Y / κ with hM
  have hΦ1 : Φ1 ≤ M := by rw [hM, le_div_iff₀ hκpos]; linarith
  have hΦ2 : Φ2 ≤ M := by rw [hM, le_div_iff₀ hκpos]; linarith
  have hM0 : 0 ≤ M := h1.trans hΦ1
  have hE0 : 0 ≤ e ^ (l - 2) := pow_nonneg he _
  have hsq : t ^ 2 ≤ (e ^ (l - 2) * M) ^ 2 := by
    calc t ^ 2 ≤ (e ^ 2) ^ (l - 2) * (Φ1 * Φ2) := hCS
      _ ≤ (e ^ 2) ^ (l - 2) * (M * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hΦ1 hΦ2 h2 hM0) (pow_nonneg (sq_nonneg e) _)
      _ = (e ^ (l - 2) * M) ^ 2 := by rw [← pow_mul, mul_comm 2 (l - 2), pow_mul]; ring
  have habs : |t| ≤ e ^ (l - 2) * M := abs_le_of_sq_le_sq hsq (mul_nonneg hE0 hM0)
  have ha0 : 0 ≤ aCoef (N + 2) (l + 2) := by unfold aCoef; positivity
  have hf : (0 : ℝ) < ((l + 2).factorial : ℝ) := by positivity
  have hid := coef_identity N l hl
  rw [div_le_iff₀ hf]
  calc aCoef (N + 2) (l + 2) * |t| ≤ aCoef (N + 2) (l + 2) * (e ^ (l - 2) * M) :=
        mul_le_mul_of_nonneg_left habs ha0
    _ = (aCoef (N + 2) (l + 2) * 2) * (e ^ (l - 2) * (u * Y)) / κ := by rw [hM]; ring
    _ = _ := by
        rw [hid, ← hκ]
        field_simp

end Tail

open Tail in
theorem tail : TailStatement := by
  intro n B q e l hn hrow hcol hB hq1 hq2 hl hln
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcardτ : Fintype.card (Fin 2 ⊕ Fin (l - 2)) = l := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hcardσ : Fintype.card (Fin 2 ⊕ Fin 2 ⊕ Fin (l - 2)) = l + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hts : tupleSum (l + 2) B = bil (fun _ : Fin 2 ⊕ Fin 2 ⊕ Fin (l - 2) => B) :=
    tupleSum_eq_bil (Fintype.equivFinOfCardEq hcardσ) B
  obtain ⟨hCS, hΦ1, hΦ2⟩ := step_B (τ := Fin (l - 2)) (by omega) B e hrow hcol hB
  rw [Fintype.card_fin, ← hts] at hCS
  set u := ∑ i, ∑ j, B i j ^ 2 with hu
  -- the two Gram matrices
  have hp0 : 0 ≤ ∑ i, ∑ j, (B * Bᵀ) i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : ∑ i, ∑ j, (B * Bᵀ) i j ^ 2 ≤ e ^ 2 * u := gram_p_le B _ hB.2
  have hu2 : ∑ j, ∑ i, B i j ^ 2 = u := Finset.sum_comm
  have st1 := star (τ := Fin 2 ⊕ Fin (l - 2)) (B * Bᵀ) (gram_sym B) (gram_row B hcol)
  have st2 := star (τ := Fin 2 ⊕ Fin (l - 2)) (Bᵀ * B) (fun i j => gram_sym Bᵀ i j)
    (fun i => gram_row Bᵀ hrow i)
  rw [hcardτ] at st1 st2
  have d1 : ∀ i, (B * Bᵀ) i i = ∑ j, B i j ^ 2 := gram_diag B
  have d2 : ∀ j, (Bᵀ * B) j j = ∑ i, B i j ^ 2 := fun j => gram_diag Bᵀ j
  simp only [d1, hu.symm] at st1
  simp only [d2, hu2, gram_p_eq] at st2
  obtain ⟨b2, b1, b0⟩ := bridge n l hn (by omega) hln
  have b2' : ((kap n l (n - 2) : ℚ) : ℝ) * ((nuQ n l (n - 2) (n - 2) : ℚ) : ℝ)
      = (alpha n l : ℝ) := by rw [← Rat.cast_mul, b2]
  have b1' : ((kap n l (n - 2) : ℚ) : ℝ) * ((nuQ n l (n - 2) (n - 3) : ℚ) : ℝ)
      = (alpha n l : ℝ) - (beta n l : ℝ) := by rw [← Rat.cast_mul, b1]; push_cast; ring
  have b0' : ((kap n l (n - 2) : ℚ) : ℝ) * ((nuQ n l (n - 2) (n - 4) : ℚ) : ℝ)
      = (alpha n l : ℝ) - 2 * (beta n l : ℝ) + (gamma n l : ℝ) := by
    rw [← Rat.cast_mul, b0]; push_cast; ring
  have hL1 : 0 ≤ ∑ i, (∑ j, B i j ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL2 : 0 ≤ ∑ j, (∑ i, B i j ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g1 := gram_bound _ _ _ _ _ _ _ _ _ u q e _ b2' b1' b0' st1 hp0 hp hL1 hq1
  have g2 := gram_bound _ _ _ _ _ _ _ _ _ u q e _ b2' b1' b0' st2 hp0 hp hL2 hq2
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  rw [show N + 2 - 2 = N by omega] at g1 g2
  have fin := final_step N l (by omega) _ _ _ u _ e hB.1 hΦ1 hΦ2 hCS g1 g2
  refine fin.trans (le_of_eq ?_)
  unfold tailTerm tailCoefP tailCoefQ tailCoefS
  push_cast
  ring

end Minc24

#print axioms Minc24.tail
