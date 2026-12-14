/-
The line-sum `n - 1` case of Minc's Conjecture 24: final assembly.

Every `n × n` matrix of nonnegative integers whose rows and columns all sum to `n - 1` has
permanent at least the derangement number `D_n`, with equality exactly for the matrices
`J - Π` (`Π` a permutation matrix).
-/
import Minc24.ZeroCost
import Minc24.Energy
import Minc24.Capacity
import Minc24.Budget
import Minc24.OpNorm
import Minc24.Floor
import Minc24.Tail
import Minc24.Small
import Minc24.Finite
import Minc24.Large

open Finset Matrix

namespace Minc24

/-- Proposition 4.1 with the caps of Section 8 (uses the capacity bound, Proposition 3.1). -/
theorem budget_holds : BudgetStatement := budget capacity

/-- Corollary 7.2: floor (Section 6) minus tail (Section 7). -/
theorem core_holds : CoreStatement := core_of_floor_tail floor tail

/-- Theorem 1.2 (strict form): a matrix with line sums `n - 1` that is not of the form `J - Π`
(i.e. has positive half-cost) has permanent strictly larger than `D_n`. -/
theorem strict (n : ℕ) (hn : 3 ≤ n) : StrictOn n := by
  rcases Nat.lt_or_ge n 9 with h8 | h9
  · exact small budget_holds n hn (by omega)
  · rcases Nat.lt_or_ge n 625 with h624 | h625
    · exact finite core_holds opNormB recursion weighted types budget_holds n h9 (by omega)
    · exact large core_holds opNormB continuous_form budget_holds tau_bound n h625

/-- **Main theorem** (in the vocabulary of `Defs.lean`). -/
theorem main (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    numDerangements n ≤ U.permanent ∧
      (U.permanent = numDerangements n ↔ ∃ σ : Equiv.Perm (Fin n), U = complPerm σ) :=
  main_of_strict strict n U hU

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
  have h := Minc24.main n U ⟨hrow, hcol⟩
  refine ⟨h.1, h.2.trans ?_⟩
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩

#print axioms minc24_line_sum_pred
