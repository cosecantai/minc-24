/-
Generated file: kernel evaluation of the checker of Section 9 for the
orders 20 to 72.  One theorem per order.
-/
import Minc24.Structural.Cells.Checker

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem m20 : checkMid 20 = true := by decide +kernel
theorem m21 : checkMid 21 = true := by decide +kernel
theorem m22 : checkMid 22 = true := by decide +kernel
theorem m23 : checkMid 23 = true := by decide +kernel
theorem m24 : checkMid 24 = true := by decide +kernel
theorem m25 : checkMid 25 = true := by decide +kernel
theorem m26 : checkMid 26 = true := by decide +kernel
theorem m27 : checkMid 27 = true := by decide +kernel
theorem m28 : checkMid 28 = true := by decide +kernel
theorem m29 : checkMid 29 = true := by decide +kernel
theorem m30 : checkMid 30 = true := by decide +kernel
theorem m31 : checkMid 31 = true := by decide +kernel
theorem m32 : checkMid 32 = true := by decide +kernel
theorem m33 : checkMid 33 = true := by decide +kernel
theorem m34 : checkMid 34 = true := by decide +kernel
theorem m35 : checkMid 35 = true := by decide +kernel
theorem m36 : checkMid 36 = true := by decide +kernel
theorem m37 : checkMid 37 = true := by decide +kernel
theorem m38 : checkMid 38 = true := by decide +kernel
theorem m39 : checkMid 39 = true := by decide +kernel
theorem m40 : checkMid 40 = true := by decide +kernel
theorem m41 : checkMid 41 = true := by decide +kernel
theorem m42 : checkMid 42 = true := by decide +kernel
theorem m43 : checkMid 43 = true := by decide +kernel
theorem m44 : checkMid 44 = true := by decide +kernel
theorem m45 : checkMid 45 = true := by decide +kernel
theorem m46 : checkMid 46 = true := by decide +kernel
theorem m47 : checkMid 47 = true := by decide +kernel
theorem m48 : checkMid 48 = true := by decide +kernel
theorem m49 : checkMid 49 = true := by decide +kernel
theorem m50 : checkMid 50 = true := by decide +kernel
theorem m51 : checkMid 51 = true := by decide +kernel
theorem m52 : checkMid 52 = true := by decide +kernel
theorem m53 : checkMid 53 = true := by decide +kernel
theorem m54 : checkMid 54 = true := by decide +kernel
theorem m55 : checkMid 55 = true := by decide +kernel
theorem m56 : checkMid 56 = true := by decide +kernel
theorem m57 : checkMid 57 = true := by decide +kernel
theorem m58 : checkMid 58 = true := by decide +kernel
theorem m59 : checkMid 59 = true := by decide +kernel
theorem m60 : checkMid 60 = true := by decide +kernel
theorem m61 : checkMid 61 = true := by decide +kernel
theorem m62 : checkMid 62 = true := by decide +kernel
theorem m63 : checkMid 63 = true := by decide +kernel
theorem m64 : checkMid 64 = true := by decide +kernel
theorem m65 : checkMid 65 = true := by decide +kernel
theorem m66 : checkMid 66 = true := by decide +kernel
theorem m67 : checkMid 67 = true := by decide +kernel
theorem m68 : checkMid 68 = true := by decide +kernel
theorem m69 : checkMid 69 = true := by decide +kernel
theorem m70 : checkMid 70 = true := by decide +kernel
theorem m71 : checkMid 71 = true := by decide +kernel
theorem m72 : checkMid 72 = true := by decide +kernel

theorem mid_20_72 (n : ℕ) (h1 : 20 ≤ n) (h2 : n ≤ 72) : checkMid n = true := by
  interval_cases n
  · exact m20
  · exact m21
  · exact m22
  · exact m23
  · exact m24
  · exact m25
  · exact m26
  · exact m27
  · exact m28
  · exact m29
  · exact m30
  · exact m31
  · exact m32
  · exact m33
  · exact m34
  · exact m35
  · exact m36
  · exact m37
  · exact m38
  · exact m39
  · exact m40
  · exact m41
  · exact m42
  · exact m43
  · exact m44
  · exact m45
  · exact m46
  · exact m47
  · exact m48
  · exact m49
  · exact m50
  · exact m51
  · exact m52
  · exact m53
  · exact m54
  · exact m55
  · exact m56
  · exact m57
  · exact m58
  · exact m59
  · exact m60
  · exact m61
  · exact m62
  · exact m63
  · exact m64
  · exact m65
  · exact m66
  · exact m67
  · exact m68
  · exact m69
  · exact m70
  · exact m71
  · exact m72

end Eval
end Cells
end Structural
end Minc24
