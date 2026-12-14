/-
Generated file: the checker of Section 9 accepts all orders 20 to 199.
-/
import Minc24.Structural.Cells.Eval.S02

namespace Minc24
namespace Structural
namespace Cells
namespace Eval

theorem mid_all (n : ℕ) (h1 : 20 ≤ n) (h2 : n ≤ 199) : checkMid n = true := by
  by_cases h72 : n ≤ 72
  · exact mid_20_72 n (by omega) h72
  by_cases h96 : n ≤ 96
  · exact mid_73_96 n (by omega) h96
  by_cases h113 : n ≤ 113
  · exact mid_97_113 n (by omega) h113
  by_cases h127 : n ≤ 127
  · exact mid_114_127 n (by omega) h127
  by_cases h140 : n ≤ 140
  · exact mid_128_140 n (by omega) h140
  by_cases h151 : n ≤ 151
  · exact mid_141_151 n (by omega) h151
  by_cases h161 : n ≤ 161
  · exact mid_152_161 n (by omega) h161
  by_cases h170 : n ≤ 170
  · exact mid_162_170 n (by omega) h170
  by_cases h179 : n ≤ 179
  · exact mid_171_179 n (by omega) h179
  by_cases h187 : n ≤ 187
  · exact mid_180_187 n (by omega) h187
  by_cases h195 : n ≤ 195
  · exact mid_188_195 n (by omega) h195
  exact mid_196_199 n (by omega) h2

end Eval
end Cells
end Structural
end Minc24
