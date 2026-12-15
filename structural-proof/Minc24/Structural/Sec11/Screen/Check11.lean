/-
Section 11, screening of the profiles: the kernel evaluation for `n = 11`.
-/
import Mathlib
import Minc24.Structural.Sec11.Screen.Checker

namespace Minc24
namespace Structural
namespace Sec11
namespace Screen

set_option maxRecDepth 100000 in
/-- All `12376` profiles of order `11` are excluded by the one-line bound, have excess at most
`4`, or contain a block. -/
theorem checkAll11 : checkAll 11 0 14684570 blocks11 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The row of the table of the paper for `n = 11`: `12376` profiles, `100` survivors (`14` with
excess at most `4`, `86` containing a block, none uncovered). -/
theorem report11_eq : report11 = (12376, 100, 14, 86, 0) := by decide +kernel

end Screen
end Sec11
end Structural
end Minc24
