/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 162 to 170.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M07

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m162 : checkMid 162 = true := by decide +kernel
theorem m163 : checkMid 163 = true := by decide +kernel
theorem m164 : checkMid 164 = true := by decide +kernel
theorem m165 : checkMid 165 = true := by decide +kernel
theorem m166 : checkMid 166 = true := by decide +kernel
theorem m167 : checkMid 167 = true := by decide +kernel
theorem m168 : checkMid 168 = true := by decide +kernel
theorem m169 : checkMid 169 = true := by decide +kernel
theorem m170 : checkMid 170 = true := by decide +kernel

theorem mid_162_170 (n : ℕ) (h1 : 162 ≤ n) (h2 : n ≤ 170) : checkMid n = true := by
  interval_cases n
  · exact m162
  · exact m163
  · exact m164
  · exact m165
  · exact m166
  · exact m167
  · exact m168
  · exact m169
  · exact m170

end Eval
end Cells
end Structural
end Minc24
