/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 114 to 127.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M03

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m114 : checkMid 114 = true := by decide +kernel
theorem m115 : checkMid 115 = true := by decide +kernel
theorem m116 : checkMid 116 = true := by decide +kernel
theorem m117 : checkMid 117 = true := by decide +kernel
theorem m118 : checkMid 118 = true := by decide +kernel
theorem m119 : checkMid 119 = true := by decide +kernel
theorem m120 : checkMid 120 = true := by decide +kernel
theorem m121 : checkMid 121 = true := by decide +kernel
theorem m122 : checkMid 122 = true := by decide +kernel
theorem m123 : checkMid 123 = true := by decide +kernel
theorem m124 : checkMid 124 = true := by decide +kernel
theorem m125 : checkMid 125 = true := by decide +kernel
theorem m126 : checkMid 126 = true := by decide +kernel
theorem m127 : checkMid 127 = true := by decide +kernel

theorem mid_114_127 (n : ℕ) (h1 : 114 ≤ n) (h2 : n ≤ 127) : checkMid n = true := by
  interval_cases n
  · exact m114
  · exact m115
  · exact m116
  · exact m117
  · exact m118
  · exact m119
  · exact m120
  · exact m121
  · exact m122
  · exact m123
  · exact m124
  · exact m125
  · exact m126
  · exact m127

end Eval
end Cells
end Structural
end Minc24
