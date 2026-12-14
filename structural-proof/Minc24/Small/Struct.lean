/-
Orders `3 ≤ n ≤ 8`: the values of the caps that are needed, and the structure lemma
(Lemma 10.1 of the paper).
-/
import Minc24.Profile

open Finset Matrix

namespace Minc24
namespace Small

/-! ### Caps -/

theorem cap_3_1 : cap 3 1 = 0 := by decide +kernel

theorem cap_4_1 : cap 4 1 = 0 := by decide +kernel

theorem cap_le_two : ∀ n : ℕ, 5 ≤ n → n ≤ 8 → cap n 1 ≤ 2 ∧ cap n 2 ≤ 2 := by
  intro n h5 h8
  interval_cases n <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-! ### Structure -/

/-- Case (a): every row and every column contains at most one entry `2`. -/
def FormA {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j j', U i j = 2 → U i j' = 2 → j = j') ∧ (∀ i i' j, U i j = 2 → U i' j = 2 → i = i')

/-- Case (b): exactly two entries `2`, in one row. -/
def FormB {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ i j j', j ≠ j' ∧ ∀ a b, U a b = 2 ↔ a = i ∧ (b = j ∨ b = j')

theorem choose_le_rowCost {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    (U i j).choose 2 ≤ rowCost U i :=
  Finset.single_le_sum (f := fun j => (U i j).choose 2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

theorem sum_choose_le_rowCost {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n)
    (s : Finset (Fin n)) : ∑ j ∈ s, (U i j).choose 2 ≤ rowCost U i :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ s)

theorem entries_le_two {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (hr1 : ∀ i, rowCost U i ≤ 2)
    (i j : Fin n) : U i j ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ U i j := by omega
  have := Nat.choose_le_choose 2 h3
  have h' := choose_le_rowCost U i j
  have := hr1 i
  have h33 : Nat.choose 3 2 = 3 := by decide
  omega

theorem formB_of_row {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (hr1 : ∀ i, rowCost U i ≤ 2)
    (hr2 : ∀ i i', i ≠ i' → rowCost U i + rowCost U i' ≤ 2)
    (h : ∃ i j j', j ≠ j' ∧ U i j = 2 ∧ U i j' = 2) : FormB U := by
  obtain ⟨i, j, j', hne, hj, hj'⟩ := h
  have h22 : Nat.choose 2 2 = 1 := by decide
  have hi2 : 2 ≤ rowCost U i := by
    have := sum_choose_le_rowCost U i {j, j'}
    rw [Finset.sum_pair hne, hj, hj', h22] at this
    exact this
  refine ⟨i, j, j', hne, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · have hai : a = i := by
      by_contra hai
      have h1 := choose_le_rowCost U a b
      rw [hab, h22] at h1
      have := hr2 i a (Ne.symm hai)
      omega
    subst hai
    refine ⟨rfl, ?_⟩
    by_contra hb
    push Not at hb
    have := sum_choose_le_rowCost U a {b, j, j'}
    rw [Finset.sum_insert (by simp [hb.1, hb.2]), Finset.sum_pair hne, hab, hj, hj', h22] at this
    have := hr1 a
    omega
  · rintro ⟨rfl, rfl | rfl⟩
    · exact hj
    · exact hj'

/-- Lemma 10.1 (structure), from bounds on the half-costs of one line and of two lines. -/
theorem structure_of_costs {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ)
    (hr1 : ∀ i, rowCost U i ≤ 2) (hc1 : ∀ j, colCost U j ≤ 2)
    (hr2 : ∀ i i', i ≠ i' → rowCost U i + rowCost U i' ≤ 2)
    (hc2 : ∀ j j', j ≠ j' → colCost U j + colCost U j' ≤ 2) :
    (∀ i j, U i j ≤ 2) ∧ (FormA U ∨ FormB U ∨ FormB Uᵀ) := by
  refine ⟨entries_le_two U hr1, ?_⟩
  by_cases hrow : ∃ i j j', j ≠ j' ∧ U i j = 2 ∧ U i j' = 2
  · exact Or.inr (Or.inl (formB_of_row U hr1 hr2 hrow))
  by_cases hcol : ∃ j i i', i ≠ i' ∧ U i j = 2 ∧ U i' j = 2
  · refine Or.inr (Or.inr (formB_of_row Uᵀ ?_ ?_ ?_))
    · intro i; rw [rowCost_transpose]; exact hc1 i
    · intro i i' h; rw [rowCost_transpose]; exact hc2 i i' h
    · obtain ⟨j, i, i', hne, h1, h2⟩ := hcol
      exact ⟨j, i, i', hne, h1, h2⟩
  · left
    push Not at hrow hcol
    refine ⟨fun i j j' h1 h2 => ?_, fun i i' j h1 h2 => ?_⟩
    · by_contra hne
      exact hrow i j j' hne h1 h2
    · by_contra hne
      exact hcol j i i' hne h1 h2

/-- With entries `≤ 2`, positive cost gives an entry equal to `2`. -/
theorem exists_two_of_cost {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (h2 : ∀ i j, U i j ≤ 2)
    (hcost : 1 ≤ cost U) : ∃ i j, U i j = 2 := by
  by_contra hne
  push Not at hne
  have : cost U = 0 := by
    unfold cost
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have := h2 i j
    have := hne i j
    have h3 : U i j = 0 ∨ U i j = 1 := by omega
    rcases h3 with h | h <;> simp [h]
  omega

end Small
end Minc24
