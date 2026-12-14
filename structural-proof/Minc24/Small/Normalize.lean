/-
Normal forms under permutations of rows and columns for the two cases of the structure lemma.
-/
import Minc24.Small.Struct

open Finset Matrix

namespace Minc24
namespace Small

theorem permanent_submatrix_perm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ)
    (σ τ : Equiv.Perm (Fin n)) : (U.submatrix σ τ).permanent = U.permanent := by
  have : U.submatrix σ τ = (U.submatrix σ id).submatrix id τ := rfl
  rw [this, Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]

theorem lineSum_submatrix_perm {n d : ℕ} {U : Matrix (Fin n) (Fin n) ℕ} (hU : LineSum U d)
    (σ τ : Equiv.Perm (Fin n)) : LineSum (U.submatrix σ τ) d := by
  constructor
  · intro i
    simp only [Matrix.submatrix_apply]
    rw [Equiv.sum_comp τ (fun j => U (σ i) j)]
    exact hU.1 _
  · intro j
    simp only [Matrix.submatrix_apply]
    rw [Equiv.sum_comp σ (fun i => U i (τ j))]
    exact hU.2 _

/-- Case (a): the entries `2` can be moved to the first `E` diagonal cells. -/
theorem normA {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (hA : FormA U) :
    ∃ (E : ℕ) (σ τ : Equiv.Perm (Fin n)), E ≤ n ∧ ((∃ i j, U i j = 2) → 1 ≤ E) ∧
      ∀ i j, U (σ i) (τ j) = 2 ↔ (i = j ∧ i.val < E) := by
  classical
  let q : Fin n → Prop := fun i => ∃ j, U i j = 2
  let q' : Fin n → Prop := fun j => ∃ i, U i j = 2
  let E := Fintype.card {i // q i}
  have hE : E ≤ n := (Fintype.card_subtype_le q).trans (by simp)
  let p : Fin n → Prop := fun i => i.val < E
  let e₁ : {i // p i} ≃ {i // q i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin_lt_of_le hE])
  let e₀ : {i // q i} ≃ {j // q' j} :=
    { toFun := fun x => ⟨x.2.choose, x.1, x.2.choose_spec⟩
      invFun := fun y => ⟨y.2.choose, y.1, y.2.choose_spec⟩
      left_inv := fun x => Subtype.ext
        (hA.2 _ _ _ (Exists.choose_spec (⟨x.1, x.2.choose_spec⟩ : q' x.2.choose))
          x.2.choose_spec)
      right_inv := fun y => Subtype.ext
        (hA.1 _ _ _ (Exists.choose_spec (⟨y.1, y.2.choose_spec⟩ : q y.2.choose))
          y.2.choose_spec) }
  let σ : Equiv.Perm (Fin n) := e₁.extendSubtype
  let τ : Equiv.Perm (Fin n) := (e₁.trans e₀).extendSubtype
  have hdiag : ∀ i, p i → U (σ i) (τ i) = 2 := by
    intro i hi
    have h1 : σ i = (e₁ ⟨i, hi⟩ : Fin n) := Equiv.extendSubtype_apply_of_mem e₁ i hi
    have h2 : τ i = ((e₁.trans e₀) ⟨i, hi⟩ : Fin n) :=
      Equiv.extendSubtype_apply_of_mem (e₁.trans e₀) i hi
    rw [h1, h2]
    exact (e₁ ⟨i, hi⟩).2.choose_spec
  refine ⟨E, σ, τ, hE, ?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨i, j, hij⟩⟩
  · intro i j
    constructor
    · intro h
      have hpi : p i := by
        by_contra hpi
        exact Equiv.extendSubtype_not_mem e₁ i hpi ⟨τ j, h⟩
      have := hA.1 _ _ _ h (hdiag i hpi)
      exact ⟨(τ.injective this).symm, hpi⟩
    · rintro ⟨rfl, hi⟩
      exact hdiag i hi

theorem exists_perm_two {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ τ : Equiv.Perm α, τ a = c ∧ τ b = d := by
  refine ⟨(Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hcd
    intro h
    have : Equiv.swap a c a = Equiv.swap a c b := by rw [Equiv.swap_apply_left]; exact h
    exact hab ((Equiv.swap a c).injective this)
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Case (b): the two entries `2` can be moved to the cells `(0,0)` and `(0,1)`. -/
theorem normB {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hB : FormB U) :
    ∃ σ τ : Equiv.Perm (Fin n), ∀ i j : Fin n, U (σ i) (τ j) = 2 ↔ (i.val = 0 ∧ j.val ≤ 1) := by
  obtain ⟨i0, j0, j1, hne, h⟩ := hB
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  obtain ⟨τ, hτz, hτo⟩ := exists_perm_two hzo hne
  refine ⟨Equiv.swap z i0, τ, fun i j => ?_⟩
  have hσ : Equiv.swap z i0 z = i0 := Equiv.swap_apply_left _ _
  have h1 : Equiv.swap z i0 i = i0 ↔ i = z := by
    constructor
    · intro hh
      apply (Equiv.swap z i0).injective
      rw [hh, hσ]
    · rintro rfl
      exact hσ
  have h2 : τ j = j0 ↔ j = z := by
    constructor
    · intro hh
      apply τ.injective
      rw [hh, hτz]
    · rintro rfl
      exact hτz
  have h3 : τ j = j1 ↔ j = o := by
    constructor
    · intro hh
      apply τ.injective
      rw [hh, hτo]
    · rintro rfl
      exact hτo
  rw [h, h1, h2, h3]
  simp only [z, o, Fin.ext_iff]
  omega

end Small
end Minc24
