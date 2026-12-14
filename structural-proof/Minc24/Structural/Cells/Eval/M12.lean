/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 196 to 199.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M11

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m196 : checkMid 196 = true := by decide +kernel
theorem m197 : checkMid 197 = true := by decide +kernel
theorem m198 : checkMid 198 = true := by decide +kernel
theorem m199 : checkMid 199 = true := by decide +kernel

theorem mid_196_199 (n : ℕ) (h1 : 196 ≤ n) (h2 : n ≤ 199) : checkMid n = true := by
  interval_cases n
  · exact m196
  · exact m197
  · exact m198
  · exact m199

end Eval
end Cells
end Structural
end Minc24
