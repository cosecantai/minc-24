/-
Step A of the two-slot tail bound: Kronecker products indexed by a finite type of slots,
acting on functions on tuples.
-/
import Minc24.Defs

open Finset Matrix

namespace Minc24
namespace Tail

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- The Kronecker product `⊗_s X s` as a matrix indexed by tuples. -/
def kron (X : σ → Matrix (Fin n) (Fin n) ℝ) : Matrix (σ → Fin n) (σ → Fin n) ℝ :=
  fun a b => ∏ s, X s (a s) (b s)

omit [DecidableEq σ] in
theorem kron_apply (X : σ → Matrix (Fin n) (Fin n) ℝ) (a b : σ → Fin n) :
    kron X a b = ∏ s, X s (a s) (b s) := rfl

theorem kron_mul (X Y : σ → Matrix (Fin n) (Fin n) ℝ) :
    kron X * kron Y = kron (fun s => X s * Y s) := by
  ext a b
  simp only [kron, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]

omit [DecidableEq σ] in
theorem kron_transpose (X : σ → Matrix (Fin n) (Fin n) ℝ) :
    (kron X)ᵀ = kron (fun s => (X s)ᵀ) := rfl

omit [DecidableEq σ] in
theorem kron_one : kron (fun _ : σ => (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  ext a b
  simp only [kron, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

/-- `M` in the slots of `S`, `N` in the other slots. -/
def sel (S : Finset σ) (M N : Matrix (Fin n) (Fin n) ℝ) : σ → Matrix (Fin n) (Fin n) ℝ :=
  fun s => if s ∈ S then M else N

theorem kron_single_contract (s : σ) (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hB : OpBoundSq B c) (x : (σ → Fin n) → ℝ) :
    ∑ a, (kron (sel {s} B 1) *ᵥ x) a ^ 2 ≤ c * ∑ a, x a ^ 2 := by
  set φ := Equiv.piSplitAt s (fun _ : σ => Fin n) with hφ
  have key : ∀ (i : Fin n) (r : {t // t ≠ s} → Fin n) (j : Fin n) (r' : {t // t ≠ s} → Fin n),
      kron (sel {s} B 1) (φ.symm (i, r)) (φ.symm (j, r')) = B i j * if r = r' then 1 else 0 := by
    intro i r j r'
    unfold kron
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ s]
    have h1 : ∀ t : {t // t ≠ s}, sel {s} B 1 t.1 (φ.symm (i, r) t.1) (φ.symm (j, r') t.1)
        = if r t = r' t then 1 else 0 := by
      intro t
      simp [sel, hφ, Equiv.piSplitAt_symm_apply, t.2, Matrix.one_apply]
    rw [Finset.prod_congr rfl (fun t _ => h1 t), Finset.prod_boole]
    simp [sel, hφ, Equiv.piSplitAt_symm_apply, funext_iff]
  have mv : ∀ (i : Fin n) (r : {t // t ≠ s} → Fin n),
      (kron (sel {s} B 1) *ᵥ x) (φ.symm (i, r)) = (B *ᵥ fun j => x (φ.symm (j, r))) i := by
    intro i r
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp [key]
  rw [← Equiv.sum_comp φ.symm, ← Equiv.sum_comp φ.symm (fun a => x a ^ 2),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  simp only [mv]
  exact hB _

theorem kron_sel_contract (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hB : OpBoundSq B c) (S : Finset σ) :
    ∀ x : (σ → Fin n) → ℝ, ∑ a, (kron (sel S B 1) *ᵥ x) a ^ 2 ≤ c ^ S.card * ∑ a, x a ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have : sel (∅ : Finset σ) B 1 = fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) := by
      funext s; simp [sel]
    rw [this, kron_one]
    simp
  | insert s S hs ih =>
    intro x
    have hmul : kron (sel (insert s S) B 1) = kron (sel {s} B 1) * kron (sel S B 1) := by
      rw [kron_mul]
      congr 1
      funext t
      by_cases hts : t = s
      · subst hts; simp [sel, hs]
      · by_cases htS : t ∈ S <;> simp [sel, hts, htS]
    rw [hmul, ← Matrix.mulVec_mulVec, Finset.card_insert_of_notMem hs, pow_succ]
    calc ∑ a, (kron (sel {s} B 1) *ᵥ (kron (sel S B 1) *ᵥ x)) a ^ 2
        ≤ c * ∑ a, (kron (sel S B 1) *ᵥ x) a ^ 2 := kron_single_contract s B c hB _
      _ ≤ c * (c ^ S.card * ∑ a, x a ^ 2) := mul_le_mul_of_nonneg_left (ih x) hc
      _ = c ^ S.card * c * ∑ a, x a ^ 2 := by ring

/-- The indicator of injective tuples. -/
def vinj : (σ → Fin n) → ℝ := fun a => if Function.Injective a then 1 else 0

/-- The bilinear form `v ⬝ (⊗ X) v`. -/
def bil (X : σ → Matrix (Fin n) (Fin n) ℝ) : ℝ := vinj ⬝ᵥ (kron X *ᵥ vinj)

theorem bil_expand (X : σ → Matrix (Fin n) (Fin n) ℝ) :
    bil X = ∑ a : σ → Fin n, ∑ b : σ → Fin n, vinj a * vinj b * ∏ s, X s (a s) (b s) := by
  simp only [bil, dotProduct, Matrix.mulVec, kron]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem sum_embedding_eq {k : ℕ} (e : σ ≃ Fin k) (F : (σ → Fin n) → ℝ) :
    ∑ i : Fin k ↪ Fin n, F (fun t => i (e t)) = ∑ a : σ → Fin n, vinj a * F a := by
  have h1 : ∑ i : Fin k ↪ Fin n, F (fun t => i (e t)) = ∑ i : σ ↪ Fin n, F i := by
    apply Fintype.sum_equiv (Equiv.embeddingCongr e.symm (Equiv.refl _))
    intro i
    rfl
  have h2 : ∑ i : σ ↪ Fin n, F i = ∑ a : {a : σ → Fin n // Function.Injective a}, F a.1 := by
    symm
    apply Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding σ (Fin n))
    intro a
    rfl
  rw [h1, h2, ← Finset.sum_subtype (univ.filter Function.Injective) (by simp), Finset.sum_filter]
  simp [vinj]

/-- `tupleSum` as a bilinear form on tuples. -/
theorem tupleSum_eq_bil {k : ℕ} (e : σ ≃ Fin k) (B : Matrix (Fin n) (Fin n) ℝ) :
    tupleSum k B = bil (fun _ : σ => B) := by
  rw [bil_expand]
  unfold tupleSum
  have h1 : ∀ i j : Fin k ↪ Fin n, ∏ s, B (i s) (j s) = ∏ t : σ, B (i (e t)) (j (e t)) := by
    intro i j
    exact (Equiv.prod_comp e (fun s => B (i s) (j s))).symm
  simp only [h1]
  rw [sum_embedding_eq e (fun a => ∑ j : Fin k ↪ Fin n, ∏ t : σ, B (a t) (j (e t)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_embedding_eq e (fun b => ∏ t : σ, B (a t) (b t)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [DecidableEq σ] in
theorem vinj_comp_perm (π : Equiv.Perm σ) (a : σ → Fin n) :
    vinj (fun s => a (π s)) = vinj a := by
  unfold vinj
  have : Function.Injective (fun s => a (π s)) ↔ Function.Injective a :=
    Equiv.injective_comp π a
  simp only [this]

/-- Invariance of the bilinear form under permutations of the slots. -/
theorem bil_perm (π : Equiv.Perm σ) (X : σ → Matrix (Fin n) (Fin n) ℝ) :
    bil (fun s => X (π s)) = bil X := by
  rw [bil_expand, bil_expand]
  set ψ : (σ → Fin n) ≃ (σ → Fin n) := Equiv.arrowCongr π.symm (Equiv.refl (Fin n)) with hψ
  have hψa : ∀ a : σ → Fin n, ψ a = fun s => a (π s) := fun a => rfl
  rw [← Equiv.sum_comp ψ]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp ψ]
  apply Finset.sum_congr rfl
  intro b _
  rw [hψa, hψa, vinj_comp_perm π a, vinj_comp_perm π b]
  congr 1
  exact Equiv.prod_comp π (fun s => X s (a s) (b s))

end Tail
end Minc24
