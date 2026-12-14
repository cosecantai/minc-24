/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 97 to 113.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M02

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m97 : checkMid 97 = true := by decide +kernel
theorem m98 : checkMid 98 = true := by decide +kernel
theorem m99 : checkMid 99 = true := by decide +kernel
theorem m100 : checkMid 100 = true := by decide +kernel
theorem m101 : checkMid 101 = true := by decide +kernel
theorem m102 : checkMid 102 = true := by decide +kernel
theorem m103 : checkMid 103 = true := by decide +kernel
theorem m104 : checkMid 104 = true := by decide +kernel
theorem m105 : checkMid 105 = true := by decide +kernel
theorem m106 : checkMid 106 = true := by decide +kernel
theorem m107 : checkMid 107 = true := by decide +kernel
theorem m108 : checkMid 108 = true := by decide +kernel
theorem m109 : checkMid 109 = true := by decide +kernel
theorem m110 : checkMid 110 = true := by decide +kernel
theorem m111 : checkMid 111 = true := by decide +kernel
theorem m112 : checkMid 112 = true := by decide +kernel
theorem m113 : checkMid 113 = true := by decide +kernel

theorem mid_97_113 (n : ℕ) (h1 : 97 ≤ n) (h2 : n ≤ 113) : checkMid n = true := by
  interval_cases n
  · exact m97
  · exact m98
  · exact m99
  · exact m100
  · exact m101
  · exact m102
  · exact m103
  · exact m104
  · exact m105
  · exact m106
  · exact m107
  · exact m108
  · exact m109
  · exact m110
  · exact m111
  · exact m112
  · exact m113

end Eval
end Cells
end Structural
end Minc24
