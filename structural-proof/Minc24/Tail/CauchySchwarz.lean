/-
Step B of the two-slot tail bound: Cauchy–Schwarz with two slots on each side.
-/
import Minc24.Tail.Kron

open Finset Matrix

namespace Minc24
namespace Tail

variable {n : ℕ}

/-- The centering projection `Q = I - J/n`. -/
noncomputable def Qm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => (1 : Matrix (Fin n) (Fin n) ℝ) i j - 1 / (n : ℝ)

theorem Qm_transpose : (Qm n)ᵀ = Qm n := by
  ext i j
  simp only [Qm, Matrix.transpose_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem Qm_mul (B : Matrix (Fin n) (Fin n) ℝ) (hcol : ∀ j, ∑ i, B i j = 0) : Qm n * B = B := by
  ext i j
  simp only [Qm, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, hcol]
  ring

theorem mul_Qm (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0) : B * Qm n = B := by
  ext i j
  simp only [Qm, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, hrow]
  ring

theorem Qm_colsum (hn : n ≠ 0) (j : Fin n) : ∑ i, Qm n i j = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Qm, Finset.sum_sub_distrib, Matrix.one_apply, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem Qm_mul_Qm (hn : n ≠ 0) : Qm n * Qm n = Qm n := Qm_mul _ (Qm_colsum hn)

section
variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- `M` in the first pair of slots, `N` elsewhere. -/
def XA (M N : Matrix (Fin n) (Fin n) ℝ) : Fin 2 ⊕ ρ → Matrix (Fin n) (Fin n) ℝ :=
  Sum.elim (fun _ => M) (fun _ => N)

end

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- `M` in the second pair of slots, `N` elsewhere. -/
def XB (M N : Matrix (Fin n) (Fin n) ℝ) : Fin 2 ⊕ Fin 2 ⊕ τ → Matrix (Fin n) (Fin n) ℝ :=
  Sum.elim (fun _ => N) (Sum.elim (fun _ => M) (fun _ => N))

/-- `M` in the remaining slots, `N` in the two pairs. -/
def XC (M N : Matrix (Fin n) (Fin n) ℝ) : Fin 2 ⊕ Fin 2 ⊕ τ → Matrix (Fin n) (Fin n) ℝ :=
  Sum.elim (fun _ => N) (Sum.elim (fun _ => N) (fun _ => M))

/-- The permutation of the slots exchanging the two pairs. -/
def swapPairs : Equiv.Perm (Fin 2 ⊕ Fin 2 ⊕ τ) where
  toFun s := match s with
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t)
  invFun s := match s with
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t)
  left_inv s := by rcases s with i | i | t <;> rfl
  right_inv s := by rcases s with i | i | t <;> rfl

theorem bil_XB (G N : Matrix (Fin n) (Fin n) ℝ) :
    bil (XB G N : Fin 2 ⊕ Fin 2 ⊕ τ → _) = bil (XA G N : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
  rw [← bil_perm swapPairs (XA G N)]
  congr 1
  funext s
  rcases s with i | i | t <;> rfl

omit [DecidableEq τ] in
theorem dot_self_mulVec {α : Type*} [Fintype α] (M : Matrix α α ℝ) (x : α → ℝ) :
    ∑ a, (M *ᵥ x) a ^ 2 = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- The third group of slots, as a finset. -/
def S3 : Finset (Fin 2 ⊕ Fin 2 ⊕ τ) :=
  Finset.univ.image (fun t : τ => (Sum.inr (Sum.inr t) : Fin 2 ⊕ Fin 2 ⊕ τ))

theorem card_S3 : (S3 : Finset (Fin 2 ⊕ Fin 2 ⊕ τ)).card = Fintype.card τ := by
  unfold S3
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr_injective (Sum.inr_injective h))]
  rfl

theorem XC_eq_sel (B : Matrix (Fin n) (Fin n) ℝ) :
    (XC B 1 : Fin 2 ⊕ Fin 2 ⊕ τ → _) = sel S3 B 1 := by
  funext s
  rcases s with i | i | t <;> simp [XC, sel, S3]

theorem step_B (hn : n ≠ 0) (B : Matrix (Fin n) (Fin n) ℝ) (e : ℝ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) (hB : OpBound B e) :
    bil (fun _ : Fin 2 ⊕ Fin 2 ⊕ τ => B) ^ 2
        ≤ (e ^ 2) ^ Fintype.card τ * (bil (XA (B * Bᵀ) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _)
          * bil (XA (Bᵀ * B) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _))
      ∧ 0 ≤ bil (XA (B * Bᵀ) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _)
      ∧ 0 ≤ bil (XA (Bᵀ * B) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
  have hQB : Qm n * B = B := Qm_mul B hcol
  have hBQ : B * Qm n = B := mul_Qm B hrow
  have hBtQ : Bᵀ * Qm n = Bᵀ := by
    rw [← Qm_transpose, ← Matrix.transpose_mul, hQB]
  have hQQ : Qm n * Qm n = Qm n := Qm_mul_Qm hn
  have hQt : (Qm n)ᵀ = Qm n := Qm_transpose
  set KQ : Matrix (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) ℝ :=
    kron (fun _ => Qm n) with hKQ
  set K1 : Matrix (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) ℝ :=
    kron (XA B 1) with hK1
  set K2 : Matrix (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) ℝ :=
    kron (XA 1 B) with hK2
  set K3 : Matrix (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) ℝ :=
    kron (XC B 1) with hK3
  set K4 : Matrix (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) ℝ :=
    kron (XB B 1) with hK4
  set w : (Fin 2 ⊕ Fin 2 ⊕ τ → Fin n) → ℝ := KQ *ᵥ vinj with hw
  have hKQt : KQᵀ = KQ := by
    rw [hKQ, kron_transpose]; simp only [hQt]
  -- the tensor identity
  have h_id : kron (fun _ : Fin 2 ⊕ Fin 2 ⊕ τ => B) = KQ * (K1 * K2) * KQ := by
    rw [hKQ, hK1, hK2, kron_mul, kron_mul, kron_mul]
    congr 1
    funext s
    rcases s with i | i | t <;> simp [XA, hQB, hBQ]
  have h_bil : bil (fun _ : Fin 2 ⊕ Fin 2 ⊕ τ => B) = (K1ᵀ *ᵥ w) ⬝ᵥ (K2 *ᵥ w) := by
    unfold bil
    rw [h_id, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.mulVec_transpose, hKQt]
  -- the first factor
  have h_A : ∑ a, (K1ᵀ *ᵥ w) a ^ 2 = bil (XA (B * Bᵀ) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
    rw [hw, Matrix.mulVec_mulVec, dot_self_mulVec]
    unfold bil
    congr 2
    rw [hK1, hKQ, kron_transpose, kron_mul, kron_transpose, kron_mul]
    congr 1
    funext s
    rcases s with i | i | t <;> simp [XA, hBtQ, hQQ, hQt]
  -- the second factor
  have h_B4 : ∑ a, (K4 *ᵥ w) a ^ 2 = bil (XB (Bᵀ * B) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
    rw [hw, Matrix.mulVec_mulVec, dot_self_mulVec]
    unfold bil
    congr 2
    rw [hK4, hKQ, kron_mul, kron_transpose, kron_mul]
    congr 1
    funext s
    rcases s with i | i | t <;> simp [XB, hBQ, hQQ, hQt]
  have h_K2 : K2 = K3 * K4 := by
    rw [hK2, hK3, hK4, kron_mul]
    congr 1
    funext s
    rcases s with i | i | t <;> simp [XA, XB, XC]
  have h_B : ∑ a, (K2 *ᵥ w) a ^ 2
      ≤ (e ^ 2) ^ Fintype.card τ * bil (XA (Bᵀ * B) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
    rw [← bil_XB, ← h_B4, h_K2, ← Matrix.mulVec_mulVec, hK3, XC_eq_sel, ← card_S3 (τ := τ)]
    exact kron_sel_contract B (e ^ 2) (sq_nonneg e) hB.2 S3 _
  have hA0 : 0 ≤ bil (XA (B * Bᵀ) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
    rw [← h_A]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ bil (XA (Bᵀ * B) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _) := by
    rw [← bil_XB, ← h_B4]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨?_, hA0, hB0⟩
  rw [h_bil]
  calc ((K1ᵀ *ᵥ w) ⬝ᵥ (K2 *ᵥ w)) ^ 2
      ≤ (∑ a, (K1ᵀ *ᵥ w) a ^ 2) * ∑ a, (K2 *ᵥ w) a ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ bil (XA (B * Bᵀ) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _)
          * ((e ^ 2) ^ Fintype.card τ * bil (XA (Bᵀ * B) (Qm n) : Fin 2 ⊕ Fin 2 ⊕ τ → _)) := by
        rw [h_A]; exact mul_le_mul_of_nonneg_left h_B hA0
    _ = _ := by ring

end Tail
end Minc24
