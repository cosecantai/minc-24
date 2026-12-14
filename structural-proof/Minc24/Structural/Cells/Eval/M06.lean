/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 141 to 151.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M05

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m141 : checkMid 141 = true := by decide +kernel
theorem m142 : checkMid 142 = true := by decide +kernel
theorem m143 : checkMid 143 = true := by decide +kernel
theorem m144 : checkMid 144 = true := by decide +kernel
theorem m145 : checkMid 145 = true := by decide +kernel
theorem m146 : checkMid 146 = true := by decide +kernel
theorem m147 : checkMid 147 = true := by decide +kernel
theorem m148 : checkMid 148 = true := by decide +kernel
theorem m149 : checkMid 149 = true := by decide +kernel
theorem m150 : checkMid 150 = true := by decide +kernel
theorem m151 : checkMid 151 = true := by decide +kernel

theorem mid_141_151 (n : ℕ) (h1 : 141 ≤ n) (h2 : n ≤ 151) : checkMid n = true := by
  interval_cases n
  · exact m141
  · exact m142
  · exact m143
  · exact m144
  · exact m145
  · exact m146
  · exact m147
  · exact m148
  · exact m149
  · exact m150
  · exact m151

end Eval
end Cells
end Structural
end Minc24
