/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 14, 15, 16, 18, 19 (profile cells).  One theorem per order.
-/
import Minc24.Structural.Cells.CheckerSmall
import Minc24.Structural.Cells.Eval.M12

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem s14 : checkSmall 14 = true := by decide +kernel
theorem s15 : checkSmall 15 = true := by decide +kernel
theorem s16 : checkSmall 16 = true := by decide +kernel
theorem s18 : checkSmall 18 = true := by decide +kernel
theorem s19 : checkSmall 19 = true := by decide +kernel

end Eval
end Cells
end Structural
end Minc24
