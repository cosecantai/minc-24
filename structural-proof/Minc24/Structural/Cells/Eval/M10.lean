/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 180 to 187.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M09

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m180 : checkMid 180 = true := by decide +kernel
theorem m181 : checkMid 181 = true := by decide +kernel
theorem m182 : checkMid 182 = true := by decide +kernel
theorem m183 : checkMid 183 = true := by decide +kernel
theorem m184 : checkMid 184 = true := by decide +kernel
theorem m185 : checkMid 185 = true := by decide +kernel
theorem m186 : checkMid 186 = true := by decide +kernel
theorem m187 : checkMid 187 = true := by decide +kernel

theorem mid_180_187 (n : ℕ) (h1 : 180 ≤ n) (h2 : n ≤ 187) : checkMid n = true := by
  interval_cases n
  · exact m180
  · exact m181
  · exact m182
  · exact m183
  · exact m184
  · exact m185
  · exact m186
  · exact m187

end Eval
end Cells
end Structural
end Minc24
