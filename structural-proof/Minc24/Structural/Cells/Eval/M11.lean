/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 188 to 195.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M10

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m188 : checkMid 188 = true := by decide +kernel
theorem m189 : checkMid 189 = true := by decide +kernel
theorem m190 : checkMid 190 = true := by decide +kernel
theorem m191 : checkMid 191 = true := by decide +kernel
theorem m192 : checkMid 192 = true := by decide +kernel
theorem m193 : checkMid 193 = true := by decide +kernel
theorem m194 : checkMid 194 = true := by decide +kernel
theorem m195 : checkMid 195 = true := by decide +kernel

theorem mid_188_195 (n : ℕ) (h1 : 188 ≤ n) (h2 : n ≤ 195) : checkMid n = true := by
  interval_cases n
  · exact m188
  · exact m189
  · exact m190
  · exact m191
  · exact m192
  · exact m193
  · exact m194
  · exact m195

end Eval
end Cells
end Structural
end Minc24
