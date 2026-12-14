/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 128 to 140.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M04

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m128 : checkMid 128 = true := by decide +kernel
theorem m129 : checkMid 129 = true := by decide +kernel
theorem m130 : checkMid 130 = true := by decide +kernel
theorem m131 : checkMid 131 = true := by decide +kernel
theorem m132 : checkMid 132 = true := by decide +kernel
theorem m133 : checkMid 133 = true := by decide +kernel
theorem m134 : checkMid 134 = true := by decide +kernel
theorem m135 : checkMid 135 = true := by decide +kernel
theorem m136 : checkMid 136 = true := by decide +kernel
theorem m137 : checkMid 137 = true := by decide +kernel
theorem m138 : checkMid 138 = true := by decide +kernel
theorem m139 : checkMid 139 = true := by decide +kernel
theorem m140 : checkMid 140 = true := by decide +kernel

theorem mid_128_140 (n : ℕ) (h1 : 128 ≤ n) (h2 : n ≤ 140) : checkMid n = true := by
  interval_cases n
  · exact m128
  · exact m129
  · exact m130
  · exact m131
  · exact m132
  · exact m133
  · exact m134
  · exact m135
  · exact m136
  · exact m137
  · exact m138
  · exact m139
  · exact m140

end Eval
end Cells
end Structural
end Minc24
