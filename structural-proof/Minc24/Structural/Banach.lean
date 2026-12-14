/-
Lemma 6.1 of the paper (Banach's theorem) for the polarization of the elementary symmetric
polynomial `e_k` on the centered vectors of `ℝ^n`:
`|ẽ_k(x¹,…,x^k)| ≤ E ∏ ‖x^t‖` whenever `|e_k| ≤ E` on the centered unit vectors.
-/
import Minc24.Structural.Defs
import Minc24.Structural.Banach.General
import Minc24.Floor.Expansion

open Finset

namespace Minc24
namespace Structural
namespace Banach

/-- The centered vectors of `ℝ^n`. -/
def centered (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∑ j, x j = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← mul_sum] at *
    rw [hx, mul_zero]

theorem mem_centered {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ centered n ↔ ∑ j, x j = 0 := Iff.rfl

/-- The polarization of `e_k` as a multilinear form on the centered vectors. -/
noncomputable def polarForm (n k : ℕ) : (Π _ : Fin k, centered n) →ₘₗ[ℝ] ℝ :=
  ((k.factorial : ℝ)⁻¹) • ∑ j : Fin k ↪ Fin n,
    (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
      (fun t => (EuclideanSpace.projₗ (𝕜 := ℝ) (j t)).comp (centered n).subtype)

theorem polarForm_apply {n k : ℕ} (X : Fin k → centered n) :
    polarForm n k X = polar (fun t j => (X t : EuclideanSpace ℝ (Fin n)) j) := by
  simp [polarForm, polar, div_eq_inv_mul]

/-- `polar` is symmetric. -/
theorem polar_comp_perm {n k : ℕ} (X : Fin k → Fin n → ℝ) (σ : Equiv.Perm (Fin k)) :
    polar (X ∘ σ) = polar X := by
  unfold polar
  congr 1
  refine Fintype.sum_equiv (Equiv.embeddingCongr σ (Equiv.refl _)) _ _ fun j => ?_
  rw [← Equiv.prod_comp σ (fun t => X t ((Equiv.embeddingCongr σ (Equiv.refl _)) j t))]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp [Equiv.embeddingCongr]

/-- On the diagonal `polar` is `e_k`. -/
theorem polar_diag {n k : ℕ} (x : Fin n → ℝ) : polar (fun _ : Fin k => x) = esym k x := by
  unfold polar esym
  have h : ∀ j : Fin k ↪ Fin n, ∏ t, x (j t) = ∏ i ∈ univ.map j, x i := fun j => by
    rw [Finset.prod_map]
  rw [Finset.sum_congr rfl fun j _ => h j,
    Floor.sum_embedding_map k (fun S => ∏ i ∈ S, x i)]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem polarForm_continuous (n k : ℕ) :
    Continuous fun v : Fin k → centered n => polarForm n k v := by
  simp only [polarForm_apply, polar]
  refine Continuous.div_const ?_ _
  refine continuous_finsetSum _ fun j _ => continuous_finsetProd _ fun t _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (j t)).continuous.comp
    (continuous_subtype_val.comp (continuous_apply t))

end Banach

open Banach in
/-- Lemma 6.1 (Banach) for the polarization of `e_k` on centered vectors. -/
theorem polarBound : PolarStatement := by
  intro n k E X hk hE hX
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let Y : Fin k → centered n := fun t => ⟨WithLp.toLp 2 (X t), hX t⟩
  have hsymm : ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → centered n),
      polarForm n k (v ∘ σ) = polarForm n k v := by
    intro σ v
    rw [polarForm_apply, polarForm_apply]
    exact polar_comp_perm (fun t j => (v t : EuclideanSpace ℝ (Fin n)) j) σ
  have hC : ∀ x : centered n, ‖x‖ = 1 → |polarForm n k fun _ => x| ≤ E := by
    intro x hx
    rw [polarForm_apply, polar_diag]
    refine hE _ x.2 ?_
    have h1 : ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
      rw [Submodule.norm_coe, hx, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    exact h1
  have hb := banach (polarForm n k) (polarForm_continuous n k) hsymm E hC Y
  have hY : polarForm n k Y = polar X := by rw [polarForm_apply]
  have hn : ∀ t, ‖Y t‖ = Real.sqrt (∑ j, X t j ^ 2) := by
    intro t
    rw [← Submodule.norm_coe, EuclideanSpace.norm_eq]
    simp [Y]
  rw [hY, Finset.prod_congr rfl fun t _ => hn t] at hb
  exact hb

end Structural
end Minc24

#print axioms Minc24.Structural.polarBound
