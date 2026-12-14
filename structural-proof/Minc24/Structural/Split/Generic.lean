/-
Generic linear algebra for the split bound (Proposition 8.1): transposes and squared operator
bounds, a Cauchy–Schwarz inequality for `tr(Mᵀ Z₁ M Z₂ᵀ)`, and the decomposition
`v = (v - Aᵀ w) + Aᵀ w` with `A (v - Aᵀ w) = 0`.
-/
import Minc24.Structural.Defs

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

theorem ifp {α : Sort*} {p : Prop} {inst : Decidable p} {a b : α} (h : p) :
    @ite α p inst a b = a := by simp [h]

theorem ifn {α : Sort*} {p : Prop} {inst : Decidable p} {a b : α} (h : ¬p) :
    @ite α p inst a b = b := by simp [h]

section Generic
variable {α β : Type*} [Fintype α] [Fintype β]

theorem frob2_nonneg (M : Matrix α β ℝ) : 0 ≤ frob2 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `⟨M x, y⟩ = ⟨x, Mᵀ y⟩`. -/
theorem sum_mulVec_mul (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    ∑ i, (M *ᵥ x) i * y i = ∑ j, x j * (Mᵀ *ᵥ y) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- A squared operator bound for `Mᵀ` gives the same bound for `M`. -/
theorem opBoundSq_of_transpose (M : Matrix α β ℝ) (c : ℝ) (hc : 0 ≤ c) (h : OpBoundSq Mᵀ c) :
    OpBoundSq M c := by
  intro x
  set S := ∑ i, (M *ᵥ x) i ^ 2 with hS
  set X := ∑ j, x j ^ 2 with hX
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : S = ∑ j, x j * (Mᵀ *ᵥ (M *ᵥ x)) j := by
    rw [← sum_mulVec_mul, hS]
    exact Finset.sum_congr rfl fun i _ => sq _
  have h2 : S ^ 2 ≤ X * ∑ j, (Mᵀ *ᵥ (M *ᵥ x)) j ^ 2 := by
    rw [h1]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ j, (Mᵀ *ᵥ (M *ᵥ x)) j ^ 2 ≤ c * S := h (M *ᵥ x)
  have h4 : S ^ 2 ≤ X * (c * S) := h2.trans (mul_le_mul_of_nonneg_left h3 hX0)
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : S * S ≤ (c * X) * S := by nlinarith
    exact le_of_mul_le_mul_right this h0

/-- `|tr(Mᵀ Z₁ M Z₂ᵀ)| ≤ ‖M‖² ‖Z₁‖_F ‖Z₂‖_F`. -/
theorem quad_form_bound (M : Matrix α β ℝ) (Z₁ : Matrix α α ℝ) (Z₂ : Matrix β β ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hM : OpBoundSq Mᵀ c) :
    |∑ x, ∑ x', ∑ y, ∑ y', M x y * Z₁ x x' * M x' y' * Z₂ y y'|
      ≤ c * Real.sqrt (frob2 Z₁) * Real.sqrt (frob2 Z₂) := by
  have hM' : OpBoundSq M c := opBoundSq_of_transpose M c hc hM
  -- the two factors
  set P : α → β → ℝ := fun x' y => ∑ x, Z₁ x x' * M x y with hP
  set R : α → β → ℝ := fun x' y => ∑ y', M x' y' * Z₂ y y' with hR
  have e : ∑ x, ∑ x', ∑ y, ∑ y', M x y * Z₁ x x' * M x' y' * Z₂ y y'
      = ∑ p : α × β, P p.1 p.2 * R p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hP, hR]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' _ => by ring
  have hPb : ∑ p : α × β, P p.1 p.2 ^ 2 ≤ c * frob2 Z₁ := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x', ∑ y, P x' y ^ 2 ≤ c * ∑ x, Z₁ x x' ^ 2 := by
      intro x'
      have := hM (fun x => Z₁ x x')
      refine le_of_eq_of_le ?_ this
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hP, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      congr 1
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    calc ∑ x', ∑ y, P x' y ^ 2 ≤ ∑ x', c * ∑ x, Z₁ x x' ^ 2 := Finset.sum_le_sum fun x' _ => h1 x'
      _ = c * frob2 Z₁ := by
        rw [← Finset.mul_sum, frob2, Finset.sum_comm]
  have hRb : ∑ p : α × β, R p.1 p.2 ^ 2 ≤ c * frob2 Z₂ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∀ y, ∑ x', R x' y ^ 2 ≤ c * ∑ y', Z₂ y y' ^ 2 := by
      intro y
      have := hM' (fun y' => Z₂ y y')
      refine le_of_eq_of_le ?_ this
      refine Finset.sum_congr rfl fun x' _ => ?_
      simp only [hR, Matrix.mulVec, dotProduct]
    calc ∑ y, ∑ x', R x' y ^ 2 ≤ ∑ y, c * ∑ y', Z₂ y y' ^ 2 := Finset.sum_le_sum fun y _ => h1 y
      _ = c * frob2 Z₂ := by rw [← Finset.mul_sum, frob2]
  rw [e]
  have hcs : (∑ p : α × β, P p.1 p.2 * R p.1 p.2) ^ 2
      ≤ (∑ p : α × β, P p.1 p.2 ^ 2) * ∑ p : α × β, R p.1 p.2 ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h5 : (∑ p : α × β, P p.1 p.2 * R p.1 p.2) ^ 2 ≤ (c * frob2 Z₁) * (c * frob2 Z₂) :=
    hcs.trans (mul_le_mul hPb hRb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg hc (frob2_nonneg _)))
  have h6 : (c * frob2 Z₁) * (c * frob2 Z₂)
      = (c * Real.sqrt (frob2 Z₁) * Real.sqrt (frob2 Z₂)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (frob2_nonneg _), Real.sq_sqrt (frob2_nonneg _)]; ring
  rw [h6] at h5
  exact abs_le_of_sq_le_sq h5 (by positivity)

/-- For a real matrix `A` and a vector `v` there is `w` with `A Aᵀ w = A v`
(so `v - Aᵀ w ∈ ker A`). -/
theorem exists_mulVec_transpose [DecidableEq α] [DecidableEq β] (A : Matrix α β ℝ) (v : β → ℝ) :
    ∃ w : α → ℝ, A *ᵥ (Aᵀ *ᵥ w) = A *ᵥ v := by
  have hle : LinearMap.range (A * Aᵀ).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hrank : Module.finrank ℝ (LinearMap.range (A * Aᵀ).mulVecLin)
      = Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
    have := Matrix.rank_self_mul_transpose A
    simpa [Matrix.rank] using this
  have heq := Submodule.eq_of_le_of_finrank_eq hle hrank
  have hv : A *ᵥ v ∈ LinearMap.range A.mulVecLin := ⟨v, rfl⟩
  rw [← heq] at hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, ?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hw

end Generic

end Split
end Structural
end Minc24
