/-
Section 11, screening of the profiles: the kernel evaluation for `n = 9`.
-/
import Mathlib
import Minc24.Structural.Sec11.Screen.Checker

namespace Minc24
namespace Structural
namespace Sec11
namespace Screen

set_option maxRecDepth 100000 in
/-- All `715` profiles of order `9` are excluded by the one-line bound, have excess at most
`4`, or contain a block. -/
theorem checkAll9 : checkAll 9 2 133496 blocks9 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The row of the table of the paper for `n = 9`: `715` profiles, `19` survivors (`8` with
excess at most `4`, `11` containing a block, none uncovered). -/
theorem report9_eq : report9 = (715, 19, 8, 11, 0) := by decide +kernel

end Screen
end Sec11
end Structural
end Minc24
