/-
Assembly of the core inequality (Corollary 7.2) from the floor (Section 6) and the tail bound
(Section 7).  The row/column sums and squared lengths of the lines of `B = U/d - J/n`
(`Bmat_row_sum`, `Bmat_col_sum`, `Bmat_row_energy`, `Bmat_col_energy`, `Bmat_energy`) are proved
in `Minc24/Floor/Moments.lean` and re-exported from here.
-/
import Minc24.Profile
import Minc24.Floor.Moments

open Finset Matrix

namespace Minc24

variable {n : ℕ}

theorem uOf_pos (hn : 2 ≤ n) (H : ℕ) : 0 < uOf n H := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold uOf
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  apply div_pos <;> nlinarith

/-- **Corollary 7.2.** The floor and the tail bound combine to the core inequality. -/
theorem core_of_floor_tail (hfloor : FloorStatement) (htail : TailStatement) : CoreStatement := by
  intro n U q e hn hU he hqr hqc
  have hn2 : 2 ≤ n := by omega
  have hu : ∑ i, ∑ j, Bmat n U i j ^ 2 = uOf n (cost U) := Bmat_energy hn2 U hU
  have h1 := hfloor n U q hn hU hqr hqc
  have h2 : ∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ uOf n (cost U) * Rtail n (uOf n (cost U)) q e := by
    unfold Rtail
    rw [Finset.mul_sum]
    have hre : ∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
        = ∑ l ∈ Finset.Icc 3 (n - 2),
            aCoef n (l + 2) * |tupleSum (l + 2) (Bmat n U)| / (l + 2).factorial := by
      refine Finset.sum_bij' (fun k _ => k - 2) (fun l _ => l + 2) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; omega
      · intro l hl; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have : k - 2 + 2 = k := by omega
        rw [this]
    rw [hre]
    apply Finset.sum_le_sum
    intro l hl
    rw [Finset.mem_Icc] at hl
    have := htail n (Bmat n U) q e l hn (Bmat_row_sum hn2 U hU) (Bmat_col_sum hn2 U hU) he
      (by rw [hu]; exact hqr) (by rw [hu]; exact hqc) hl.1 (by omega)
    rw [hu] at this
    exact this
  have h3 : tau n + uOf n (cost U) * (Ffloor n (cost U) q - Rtail n (uOf n (cost U)) q e)
      = tau n + uOf n (cost U) * Ffloor n (cost U) q
        - uOf n (cost U) * Rtail n (uOf n (cost U)) q e := by ring
  rw [h3]
  linarith

end Minc24
