/-
Section 11 of the paper: orders 9, 10 and 11 from the screening of the profiles, the block
certificates and the small-excess lemma.
-/
import Mathlib
import Minc24.Defs
import Minc24.Structural.Sec11.Defs

open Finset

namespace Minc24.Structural.Sec11

/-- A matrix of positive cost has positive excess. -/
theorem one_le_excess_of_cost {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (h : 1 ≤ cost U) :
    1 ≤ excess U := by
  by_contra hcon
  have h0 : excess U = 0 := by omega
  unfold excess at h0
  have h1 : ∀ i j, U i j - 1 = 0 := by
    intro i j
    have hi := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff.mp hi) j (Finset.mem_univ j)
  have h2 : cost U = 0 := by
    unfold cost
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have := h1 i j
    exact Nat.choose_eq_zero_of_lt (by omega)
  omega

/-- No competitor of order `n`, from the three ingredients of Section 11. -/
theorem strictOn_of_parts {n : ℕ} {bs : List (List (ℕ × ℕ))} (hscreen : ScreenStatement n bs)
    (hcert : ∀ b ∈ bs, BlockCertStatement n b) (hsmall : SmallExcessStatement) : StrictOn n := by
  intro U hU hcost
  by_contra hcon
  have hper : U.permanent ≤ numDerangements n := not_lt.mp hcon
  rcases hscreen U hU hper with hE | ⟨b, hb, hblock⟩
  · exact hcon (hsmall n U hU (one_le_excess_of_cost U hcost) hE)
  · exact hcon (hcert b hb U hU hblock)

end Minc24.Structural.Sec11
