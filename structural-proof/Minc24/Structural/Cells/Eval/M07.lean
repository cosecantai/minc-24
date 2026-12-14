/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 152 to 161.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M06

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m152 : checkMid 152 = true := by decide +kernel
theorem m153 : checkMid 153 = true := by decide +kernel
theorem m154 : checkMid 154 = true := by decide +kernel
theorem m155 : checkMid 155 = true := by decide +kernel
theorem m156 : checkMid 156 = true := by decide +kernel
theorem m157 : checkMid 157 = true := by decide +kernel
theorem m158 : checkMid 158 = true := by decide +kernel
theorem m159 : checkMid 159 = true := by decide +kernel
theorem m160 : checkMid 160 = true := by decide +kernel
theorem m161 : checkMid 161 = true := by decide +kernel

theorem mid_152_161 (n : ℕ) (h1 : 152 ≤ n) (h2 : n ≤ 161) : checkMid n = true := by
  interval_cases n
  · exact m152
  · exact m153
  · exact m154
  · exact m155
  · exact m156
  · exact m157
  · exact m158
  · exact m159
  · exact m160
  · exact m161

end Eval
end Cells
end Structural
end Minc24
