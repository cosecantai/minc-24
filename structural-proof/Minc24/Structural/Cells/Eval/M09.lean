/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 171 to 179.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M08

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m171 : checkMid 171 = true := by decide +kernel
theorem m172 : checkMid 172 = true := by decide +kernel
theorem m173 : checkMid 173 = true := by decide +kernel
theorem m174 : checkMid 174 = true := by decide +kernel
theorem m175 : checkMid 175 = true := by decide +kernel
theorem m176 : checkMid 176 = true := by decide +kernel
theorem m177 : checkMid 177 = true := by decide +kernel
theorem m178 : checkMid 178 = true := by decide +kernel
theorem m179 : checkMid 179 = true := by decide +kernel

theorem mid_171_179 (n : ℕ) (h1 : 171 ≤ n) (h2 : n ≤ 179) : checkMid n = true := by
  interval_cases n
  · exact m171
  · exact m172
  · exact m173
  · exact m174
  · exact m175
  · exact m176
  · exact m177
  · exact m178
  · exact m179

end Eval
end Cells
end Structural
end Minc24
