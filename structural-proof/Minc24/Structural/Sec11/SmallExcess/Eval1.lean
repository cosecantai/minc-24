/-
Lemma 11.3 (small excess): kernel evaluation of the checker, part 1.
The rectangles with at most three columns
(11 + 118 + 980 rectangles).
`chunk c s n` tests the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones; `chunkT`/`chunkD` split such a list.
-/
import Minc24.Structural.Sec11.SmallExcess.Enum

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess
namespace Eval

theorem len1 : (cands 1).drop 4 = [] := by decide +kernel
theorem c1_0 : chunk 1 0 4 = true := by decide +kernel

/-- All rectangles with 1 column pass the test. -/
theorem allGood1 : AllGood 1 0 :=
  allGood_of_chunk 1 0 4 c1_0 <|
  allGood_of_drop_eq_nil 1 4 len1

theorem len2 : (cands 2).drop 22 = [] := by decide +kernel
theorem c2_0 : chunk 2 0 22 = true := by decide +kernel

/-- All rectangles with 2 columns pass the test. -/
theorem allGood2 : AllGood 2 0 :=
  allGood_of_chunk 2 0 22 c2_0 <|
  allGood_of_drop_eq_nil 2 22 len2

theorem len3 : (cands 3).drop 88 = [] := by decide +kernel
theorem c3_0 : chunk 3 0 1 = true := by decide +kernel
theorem c3_1 : chunk 3 1 1 = true := by decide +kernel
theorem c3_2 : chunk 3 2 1 = true := by decide +kernel
theorem c3_3 : chunk 3 3 1 = true := by decide +kernel
theorem c3_4 : chunk 3 4 2 = true := by decide +kernel
theorem c3_6 : chunk 3 6 82 = true := by decide +kernel

/-- All rectangles with 3 columns pass the test. -/
theorem allGood3 : AllGood 3 0 :=
  allGood_of_chunk 3 0 1 c3_0 <|
  allGood_of_chunk 3 1 1 c3_1 <|
  allGood_of_chunk 3 2 1 c3_2 <|
  allGood_of_chunk 3 3 1 c3_3 <|
  allGood_of_chunk 3 4 2 c3_4 <|
  allGood_of_chunk 3 6 82 c3_6 <|
  allGood_of_drop_eq_nil 3 88 len3

end Eval
end SmallExcess
end Sec11
end Structural
end Minc24
