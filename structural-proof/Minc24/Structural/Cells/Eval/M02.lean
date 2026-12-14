/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 73 to 96.  One theorem per order.
-/
import Minc24.Structural.Cells.Eval.M01

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m73 : checkMid 73 = true := by decide +kernel
theorem m74 : checkMid 74 = true := by decide +kernel
theorem m75 : checkMid 75 = true := by decide +kernel
theorem m76 : checkMid 76 = true := by decide +kernel
theorem m77 : checkMid 77 = true := by decide +kernel
theorem m78 : checkMid 78 = true := by decide +kernel
theorem m79 : checkMid 79 = true := by decide +kernel
theorem m80 : checkMid 80 = true := by decide +kernel
theorem m81 : checkMid 81 = true := by decide +kernel
theorem m82 : checkMid 82 = true := by decide +kernel
theorem m83 : checkMid 83 = true := by decide +kernel
theorem m84 : checkMid 84 = true := by decide +kernel
theorem m85 : checkMid 85 = true := by decide +kernel
theorem m86 : checkMid 86 = true := by decide +kernel
theorem m87 : checkMid 87 = true := by decide +kernel
theorem m88 : checkMid 88 = true := by decide +kernel
theorem m89 : checkMid 89 = true := by decide +kernel
theorem m90 : checkMid 90 = true := by decide +kernel
theorem m91 : checkMid 91 = true := by decide +kernel
theorem m92 : checkMid 92 = true := by decide +kernel
theorem m93 : checkMid 93 = true := by decide +kernel
theorem m94 : checkMid 94 = true := by decide +kernel
theorem m95 : checkMid 95 = true := by decide +kernel
theorem m96 : checkMid 96 = true := by decide +kernel

theorem mid_73_96 (n : ℕ) (h1 : 73 ≤ n) (h2 : n ≤ 96) : checkMid n = true := by
  interval_cases n
  · exact m73
  · exact m74
  · exact m75
  · exact m76
  · exact m77
  · exact m78
  · exact m79
  · exact m80
  · exact m81
  · exact m82
  · exact m83
  · exact m84
  · exact m85
  · exact m86
  · exact m87
  · exact m88
  · exact m89
  · exact m90
  · exact m91
  · exact m92
  · exact m93
  · exact m94
  · exact m95
  · exact m96

end Eval
end Cells
end Structural
end Minc24
