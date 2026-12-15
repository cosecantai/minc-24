/-
The line-sum `n - 1` case of Minc's Conjecture 24: final assembly.

Every `n × n` matrix of nonnegative integers whose rows and columns all sum to `n - 1` has
permanent at least the derangement number `D_n`, with equality exactly for the matrices
`J - Π` (`Π` a permutation matrix).
-/
import Minc24.ZeroCost
import Minc24.Small
import Minc24.Structural.Assembly
import Minc24.Structural.OpCap
import Minc24.Structural.Split
import Minc24.Structural.Cells
import Minc24.OpNorm.NormB
import Minc24.Structural.Sec11

open Finset Matrix

namespace Minc24
namespace Structural

/-- Proposition 9.1: there is no competitor of order `12 ≤ n ≤ 199`. -/
theorem cells_holds : CellsStatement := by
  intro n h12 h199
  by_cases hs : n = 12 ∨ n = 13 ∨ n = 17
  · have h := cells_special budgetExp_holds expansion floorB twoValue tailFirst_holds
      tailProd_holds split opCap opNormB
    rcases hs with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · exact cells_plain budgetExp_holds expansion floorA floorB twoValue tailFirst_holds
      tailProd_holds tailS_holds n (by omega) h199 (by omega)

/-- Theorem 2.2 (strict form): a matrix with line sums `n - 1` that is not of the form `J - Π`
(i.e. has positive cost) has permanent strictly larger than `D_n`. -/
theorem strict (n : ℕ) (hn : 3 ≤ n) : StrictOn n := by
  rcases Nat.lt_or_ge n 9 with h8 | h9
  · exact small (budget capacity) n hn (by omega)
  rcases Nat.lt_or_ge n 12 with h11 | h12
  · exact nineToEleven n h9 (by omega)
  rcases Nat.lt_or_ge n 200 with h199 | h200
  · exact cells_holds n h12 (by omega)
  · exact large200_holds n h200

/-- **Main theorem** (in the vocabulary of `Minc24/Defs.lean`). -/
theorem main (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    numDerangements n ≤ U.permanent ∧
      (U.permanent = numDerangements n ↔ ∃ σ : Equiv.Perm (Fin n), U = complPerm σ) :=
  main_of_strict strict n U hU

end Structural
end Minc24

/-- **The line-sum `n - 1` case of Minc's Conjecture 24**, stated with Mathlib notions only.

Let `U` be an `n × n` matrix of natural numbers all of whose row sums and column sums equal
`n - 1`.  Then `per U ≥ D_n` (the number of derangements of `n` points), and equality holds if
and only if `U = J - Π` for a permutation matrix `Π`, i.e. `U i j = 0` if `σ i = j` and
`U i j = 1` otherwise, for some permutation `σ`. -/
theorem minc24_line_sum_pred (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ)
    (hrow : ∀ i, ∑ j, U i j = n - 1) (hcol : ∀ j, ∑ i, U i j = n - 1) :
    numDerangements n ≤ U.permanent ∧
      (U.permanent = numDerangements n ↔
        ∃ σ : Equiv.Perm (Fin n), U = Matrix.of fun i j => if σ i = j then 0 else 1) := by
  have h := Minc24.Structural.main n U ⟨hrow, hcol⟩
  refine ⟨h.1, h.2.trans ?_⟩
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩

#print axioms minc24_line_sum_pred
