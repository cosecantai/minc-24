/-
Evaluation of the exhaustive checks of Lemma 10.2 for `5 ≤ n ≤ 8`.

The checks for `n = 5, 6` (case (a)) and for all `n` in case (b) are evaluated in the kernel
(`decide +kernel`).  The two large ones, case (a) for `n = 7` (about `6 · 10^5` zero patterns) and
`n = 8` (about `3.3 · 10^7` zero patterns), use `native_decide`.
-/
import Minc24.Small.Search

namespace Minc24
namespace Small

/-- Case (a) with `E` entries `2`: they are at the cells `(i,i)`, `i < E`. -/
def twA (E i j : ℕ) : Bool := decide (i = j ∧ i < E)

/-- Case (b): the two entries `2` are at `(0,0)` and `(0,1)`. -/
def twB (i j : ℕ) : Bool := decide (i = 0 ∧ j ≤ 1)

theorem checkB_5 : check 5 twB = true := by decide +kernel

theorem checkB_6 : check 6 twB = true := by decide +kernel

theorem checkB_7 : check 7 twB = true := by decide +kernel

theorem checkB_8 : check 8 twB = true := by decide +kernel

theorem checkA_5 : ((List.range 5).all fun e => check 5 (twA (e + 1))) = true := by
  decide +kernel

theorem checkA_6 : ((List.range 6).all fun e => check 6 (twA (e + 1))) = true := by
  decide +kernel

theorem checkA_7 : ((List.range 7).all fun e => check 7 (twA (e + 1))) = true := by
  native_decide

theorem checkA_8 : ((List.range 8).all fun e => check 8 (twA (e + 1))) = true := by
  native_decide

theorem checkA_all (n : ℕ) (h5 : 5 ≤ n) (h8 : n ≤ 8) (E : ℕ) (hE1 : 1 ≤ E) (hEn : E ≤ n) :
    check n (twA E) = true := by
  have key : ∀ m, ((List.range m).all fun e => check m (twA (e + 1))) = true → E ≤ m →
      check m (twA E) = true := by
    intro m hm hEm
    rw [List.all_eq_true] at hm
    have := hm (E - 1) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel hE1] at this
  interval_cases n
  · exact key 5 checkA_5 hEn
  · exact key 6 checkA_6 hEn
  · exact key 7 checkA_7 hEn
  · exact key 8 checkA_8 hEn

theorem checkB_all (n : ℕ) (h5 : 5 ≤ n) (h8 : n ≤ 8) : check n twB = true := by
  interval_cases n
  · exact checkB_5
  · exact checkB_6
  · exact checkB_7
  · exact checkB_8

end Small
end Minc24
