/-
Step 3 of the proof of Proposition 8.1: `Θ_a(BᵀB)` in terms of the eigenvalues of `BᵀB`.
-/
import Minc24.Structural.Split.Sym

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

variable {n : ℕ}

/-- `Θ_a` is invariant under cyclic permutations of a product. -/
theorem Theta_mul_comm (P R : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) :
    Theta (P * R) a = Theta (R * P) a := by
  unfold Theta
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h1 : ∀ y : Fin a → Fin n, ∏ s, (P * R) (y s) (y (ρ s))
      = ∑ w : Fin a → Fin n, (∏ s, P (y s) (w s)) * ∏ s, R (w s) (y (ρ s)) :=
    fun y => (sum_prod_mul_prod P R y (fun s => y (ρ s))).symm
  have h2 : ∀ w : Fin a → Fin n, ∏ s, (R * P) (w s) (w (ρ s))
      = ∑ y : Fin a → Fin n, (∏ s, R (w s) (y s)) * ∏ s, P (y s) (w (ρ s)) :=
    fun w => (sum_prod_mul_prod R P w (fun s => w (ρ s))).symm
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_congr rfl fun w _ => h2 w, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← sum_comp_perm ρ (fun y => (∏ s, R (w s) (y s)) * ∏ s, P (y s) (w (ρ s)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Equiv.prod_comp ρ (fun s => P (y s) (w s))]
  ring

/-- `Θ_a` of a diagonal matrix: a sum over the tuples, weighted by the orders of their
stabilisers. -/
theorem Theta_diagonal (lam : Fin n → ℝ) (a : ℕ) :
    Theta (Matrix.diagonal lam) a
      = ∑ y : Fin a → Fin n,
          (∏ l : Fin n, ((Fintype.card {s : Fin a // y s = l}).factorial : ℝ))
            * ∏ s, lam (y s) := by
  unfold Theta
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : ∀ ρ : Equiv.Perm (Fin a), ∏ s, Matrix.diagonal lam (y s) (y (ρ s))
      = (if y ∘ ρ = y then 1 else 0) * ∏ s, lam (y s) := by
    intro ρ
    simp only [Matrix.diagonal_apply]
    rw [Finset.prod_ite_zero]
    by_cases h : y ∘ ρ = y
    · rw [ifp h, one_mul, ifp]
      intro s _
      exact (congrFun h s).symm
    · rw [ifn h, zero_mul, ifn]
      intro h'
      exact h (funext fun s => (h' s (Finset.mem_univ s)).symm)
  rw [Finset.sum_congr rfl fun ρ _ => h1 ρ, ← Finset.sum_mul, Finset.sum_boole]
  congr 1
  rw [← Nat.cast_prod, ← DomMulAct.stabilizer_card y, Fintype.card_subtype]

/-- Spectral data of `BᵀB`: nonnegative numbers `λ_l ≤ c` with sum `‖B‖_F²` such that
`Θ_a(BᵀB) = Θ_a(diag λ)`. -/
theorem exists_spectral (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hB : OpBoundSq B c) :
    ∃ lam : Fin n → ℝ, (∀ l, 0 ≤ lam l) ∧ (∀ l, lam l ≤ c) ∧ ∑ l, lam l = frob2 B ∧
      ∀ a, Theta (Bᵀ * B) a = Theta (Matrix.diagonal lam) a := by
  have hG : (Bᵀ * B).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  set O : Matrix (Fin n) (Fin n) ℝ := (hG.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hO
  set lam : Fin n → ℝ := hG.eigenvalues with hlam
  have hOO : Oᵀ * O = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp hG.eigenvectorUnitary.2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hspec : Bᵀ * B = O * Matrix.diagonal lam * Oᵀ := by
    have := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have htr : (Bᵀ * B).trace = ∑ l, lam l := by
    have := hG.trace_eq_sum_eigenvalues
    simpa using this
  -- `λ_l = ‖B v_l‖²` for the `l`-th column `v_l` of `O`
  have hdiag : Matrix.diagonal lam = (B * O)ᵀ * (B * O) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hspec]
    calc Matrix.diagonal lam = (Oᵀ * O) * Matrix.diagonal lam * (Oᵀ * O) := by
          rw [hOO, Matrix.one_mul, Matrix.mul_one]
      _ = Oᵀ * (O * Matrix.diagonal lam * Oᵀ * O) := by
          simp only [Matrix.mul_assoc]
  have hl : ∀ l, lam l = ∑ k, (B *ᵥ (fun j => O j l)) k ^ 2 := by
    intro l
    have h1 : lam l = ((B * O)ᵀ * (B * O)) l l := by rw [← hdiag, Matrix.diagonal_apply_eq]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, ← sq]
    rfl
  have hnorm : ∀ l, ∑ j, O j l ^ 2 = 1 := by
    intro l
    have h1 : (Oᵀ * O) l l = 1 := by rw [hOO, Matrix.one_apply_eq]
    rw [← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, sq]
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [hl l]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro l
    rw [hl l]
    have := hB (fun j => O j l)
    rwa [hnorm l, mul_one] at this
  · rw [← htr, Matrix.trace, frob2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
  · intro a
    rw [hspec, Matrix.mul_assoc, Theta_mul_comm, Matrix.mul_assoc, hOO, Matrix.mul_one]

end Split
end Structural
end Minc24
