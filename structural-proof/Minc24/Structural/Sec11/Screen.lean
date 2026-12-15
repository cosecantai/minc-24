/-
Section 11, "Screening" and "Blocks": a matrix of order `9`, `10` or `11` with all line sums
`n - 1` and permanent at most `D_n` has excess at most `4` or contains one of the blocks of
rows of Section 11.

The proof follows the paper.  By the heavy-line lemma every row has one of the types
`(t, h)` (`t` entries `2`, `h` entries `3`, no larger entry) with `2 t + 6 h < n - 1`.  For
every profile (multiset of `n` row types) and every type present in it, the one-line bound is
compared with `D_n` exactly, as an inequality between integers (`Screen.beats`); the profiles
that survive have excess at most `4` or contain a block.  The comparison for all profiles
(`715`, `8008` and `12376` of them) is evaluated in the kernel
(`Screen.checkAll9/10/11`), and `Screen.screen_of_check` links the evaluation to matrices.

The numbers of the table of the paper are reproduced by
`#eval Screen.report9`, `#eval Screen.report10`, `#eval Screen.report11`
(profiles, survivors, survivors with `E ≤ 4`, other survivors containing a block, uncovered),
and proved in `Screen.report9_eq`, `Screen.report10_eq`, `Screen.report11_eq`.
-/
import Mathlib
import Minc24.Structural.Sec11.Defs
import Minc24.Structural.Sec11.Screen.Checker
import Minc24.Structural.Sec11.Screen.Sound
import Minc24.Structural.Sec11.Screen.Check9
import Minc24.Structural.Sec11.Screen.Check10
import Minc24.Structural.Sec11.Screen.Check11

namespace Minc24
namespace Structural
namespace Sec11

open Screen

theorem numDerangements_nine : numDerangements 9 = 133496 := by decide

theorem numDerangements_ten : numDerangements 10 = 1334961 := by decide

theorem numDerangements_eleven : numDerangements 11 = 14684570 := by decide

/-- The screening for `n = 9`. -/
theorem screen9 (h1 : OneLineStatement) (h2 : HeavyLineStatement) : ScreenStatement 9 blocks9 := by
  refine screen_of_check h1 h2 9 2 blocks9 (by norm_num) (by norm_num) ?_ ?_
  · intro t h hth
    exact two_le_tyOf (by omega)
  · rw [numDerangements_nine]
    exact checkAll9

/-- The screening for `n = 10`. -/
theorem screen10 (h1 : OneLineStatement) (h2 : HeavyLineStatement) :
    ScreenStatement 10 blocks10 := by
  refine screen_of_check h1 h2 10 0 blocks10 (by norm_num) (by norm_num)
    (fun _ _ _ => Nat.zero_le _) ?_
  rw [numDerangements_ten]
  exact checkAll10

/-- The screening for `n = 11`. -/
theorem screen11 (h1 : OneLineStatement) (h2 : HeavyLineStatement) :
    ScreenStatement 11 blocks11 := by
  refine screen_of_check h1 h2 11 0 blocks11 (by norm_num) (by norm_num)
    (fun _ _ _ => Nat.zero_le _) ?_
  rw [numDerangements_eleven]
  exact checkAll11

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.screen9
#print axioms Minc24.Structural.Sec11.screen10
#print axioms Minc24.Structural.Sec11.screen11
#print axioms Minc24.Structural.Sec11.Screen.report9_eq
#print axioms Minc24.Structural.Sec11.Screen.report10_eq
#print axioms Minc24.Structural.Sec11.Screen.report11_eq
