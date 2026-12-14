/-
Section 10 of the paper: orders `3 ≤ n ≤ 8`.

Assume `per U ≤ D_n` and `cost U ≥ 1`.  The integer budget gives caps on the half-costs of the
lines.  For `n = 3, 4` the caps are zero, a contradiction.  For `5 ≤ n ≤ 8` the caps give the
structure of Lemma 10.1 (`Small/Struct.lean`): all entries are at most `2`, and either every line
contains at most one entry `2` (case (a)), or `U` or `Uᵀ` has exactly two entries `2`, in one
row (case (b)).  After permuting rows and columns (`Small/Normalize.lean`) the entries `2` are at
prescribed cells, and a verified exhaustive search over the zero patterns
(`Small/Search.lean`, evaluated in `Small/Eval.lean`) shows `per U > D_n`.
-/
import Minc24.Small.Eval
import Minc24.Small.Normalize

open Finset Matrix

namespace Minc24

namespace Small

/-- Lemma 10.2, case (a). -/
theorem formA_bound {n : ℕ} (h5 : 5 ≤ n) (h8 : n ≤ 8) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) (h2 : ∀ i j, U i j ≤ 2) (hA : FormA U) (hex : ∃ i j, U i j = 2) :
    numDerangements n < U.permanent := by
  obtain ⟨E, σ, τ, hEn, hE1, hst⟩ := normA U hA
  have hchk := checkA_all n h5 h8 E (hE1 hex) hEn
  have key := check_sound (by omega) h8 (twA E) hchk (U.submatrix σ τ)
    (lineSum_submatrix_perm hU σ τ) (fun i j => h2 _ _)
    (fun i j => by
      simp only [Matrix.submatrix_apply, twA, decide_eq_true_eq, hst, Fin.ext_iff])
    (fun i i' j h h' => ((hst i j).mp h).1.trans ((hst i' j).mp h').1.symm)
  rwa [permanent_submatrix_perm] at key

/-- Lemma 10.2, case (b). -/
theorem formB_bound {n : ℕ} (h5 : 5 ≤ n) (h8 : n ≤ 8) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) (h2 : ∀ i j, U i j ≤ 2) (hB : FormB U) :
    numDerangements n < U.permanent := by
  obtain ⟨σ, τ, hst⟩ := normB (by omega) U hB
  have key := check_sound (by omega) h8 twB (checkB_all n h5 h8) (U.submatrix σ τ)
    (lineSum_submatrix_perm hU σ τ) (fun i j => h2 _ _)
    (fun i j => by
      simp only [Matrix.submatrix_apply, twB, decide_eq_true_eq]
      exact hst i j)
    (fun i i' j h h' => Fin.ext (((hst i j).mp h).1.trans ((hst i' j).mp h').1.symm))
  rwa [permanent_submatrix_perm] at key

end Small

open Minc24.Small in
/-- **Section 10**: the strict form of the theorem for `3 ≤ n ≤ 8`, from the integer budget. -/
theorem small (hbud : BudgetStatement) : SmallStatement := by
  intro n h3 h8 U hU hcost
  by_contra hlt
  have hle : U.permanent ≤ numDerangements n := not_lt.mp hlt
  have b1 := hbud n U 1 h3 hU hle le_rfl (by omega)
  have b2 := hbud n U 2 h3 hU hle (by omega) (by omega)
  by_cases h5 : 5 ≤ n
  · obtain ⟨c1, c2⟩ := cap_le_two n h5 h8
    have hr1 : ∀ i, rowCost U i ≤ 2 := fun i => (le_topSum_one _ i).trans (b1.1.trans c1)
    have hc1 : ∀ j, colCost U j ≤ 2 := fun j => (le_topSum_one _ j).trans (b1.2.trans c1)
    have pair : ∀ (f : Fin n → ℕ) (i i' : Fin n), i ≠ i' → f i + f i' ≤ topSum f 2 := by
      intro f i i' hne
      have := sum_le_topSum f {i, i'}
      rwa [Finset.sum_pair hne, Finset.card_pair hne] at this
    have hr2 : ∀ i i', i ≠ i' → rowCost U i + rowCost U i' ≤ 2 := fun i i' hne =>
      (pair _ i i' hne).trans (b2.1.trans c2)
    have hc2 : ∀ j j', j ≠ j' → colCost U j + colCost U j' ≤ 2 := fun j j' hne =>
      (pair _ j j' hne).trans (b2.2.trans c2)
    obtain ⟨h2, hform⟩ := structure_of_costs U hr1 hc1 hr2 hc2
    have hex := exists_two_of_cost U h2 hcost
    rcases hform with hA | hB | hBt
    · exact hlt (formA_bound h5 h8 U hU h2 hA hex)
    · exact hlt (formB_bound h5 h8 U hU h2 hB)
    · have := formB_bound h5 h8 Uᵀ hU.transpose (fun i j => h2 j i) hBt
      rw [Matrix.permanent_transpose] at this
      exact hlt this
  · have hc0 : cap n 1 = 0 := by
      have : n = 3 ∨ n = 4 := by omega
      rcases this with rfl | rfl
      · exact cap_3_1
      · exact cap_4_1
    have : cost U = 0 := by
      rw [cost_eq_sum_rowCost]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := (le_topSum_one (rowCost U) i).trans b1.1
      omega
    omega

end Minc24

#print axioms Minc24.small
