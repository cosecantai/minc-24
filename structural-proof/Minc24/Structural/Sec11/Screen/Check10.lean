/-
Section 11, screening of the profiles: the kernel evaluation for `n = 10`.
-/
import Mathlib
import Minc24.Structural.Sec11.Screen.Checker

namespace Minc24
namespace Structural
namespace Sec11
namespace Screen

set_option maxRecDepth 100000 in
/-- All `8008` profiles of order `10` are excluded by the one-line bound, have excess at most
`4`, or contain a block. -/
theorem checkAll10 : checkAll 10 0 1334961 blocks10 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The row of the table of the paper for `n = 10`: `8008` profiles, `32` survivors (`11` with
excess at most `4`, `21` containing a block, none uncovered). -/
theorem report10_eq : report10 = (8008, 32, 11, 21, 0) := by decide +kernel

end Screen
end Sec11
end Structural
end Minc24
