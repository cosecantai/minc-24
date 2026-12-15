/-
Lemma 11.3 (small excess): kernel evaluation of the checker, part 6.
The other rectangles with four columns
(669 rectangles), and all rectangles with four columns.
`chunk c s n` tests the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones; `chunkT`/`chunkD` split such a list.
-/
import Minc24.Structural.Sec11.SmallExcess.Eval5

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess
namespace Eval

theorem c4_11 : chunk 4 11 2 = true := by decide +kernel
theorem c4_13 : chunk 4 13 2 = true := by decide +kernel
theorem c4_15 : chunk 4 15 4 = true := by decide +kernel
theorem c4_19 : chunk 4 19 282 = true := by decide +kernel

/-- All rectangles with 4 columns pass the test. -/
theorem allGood4 : AllGood 4 0 :=
  allGood_of_chunk 4 0 1 c4_0 <|
  allGood_of_chunk 4 1 1 c4_1 <|
  allGood_of_chunk 4 2 1 c4_2 <|
  allGood_of_chunk 4 3 1 c4_3 <|
  allGood_of_chunk 4 4 1 c4_4 <|
  allGood_of_chunk 4 5 1 c4_5 <|
  allGood_of_chunk 4 6 1 c4_6 <|
  allGood_of_chunk 4 7 1 c4_7 <|
  allGood_of_chunk 4 8 1 c4_8 <|
  allGood_of_chunk 4 9 1 c4_9 <|
  allGood_of_chunk 4 10 1 c4_10 <|
  allGood_of_chunk 4 11 2 c4_11 <|
  allGood_of_chunk 4 13 2 c4_13 <|
  allGood_of_chunk 4 15 4 c4_15 <|
  allGood_of_chunk 4 19 282 c4_19 <|
  allGood_of_drop_eq_nil 4 301 len4

end Eval
end SmallExcess
end Sec11
end Structural
end Minc24
