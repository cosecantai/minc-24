/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 12, 13, 17 (profile cells, with the bound of Section 8).  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.S01

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem sp12 : checkSpecial 12 = true := by decide +kernel
theorem sp13 : checkSpecial 13 = true := by decide +kernel
theorem sp17 : checkSpecial 17 = true := by decide +kernel

end Eval
end Cells
end Structural
end Minc24
