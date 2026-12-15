/-
Lemma 11.4 (small excess): kernel evaluation of the checker, part 4.
The rectangles with four columns whose first row
is the fifth or the sixth candidate (470 rectangles).
`chunk c s n` tests the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones; `chunkT`/`chunkD` split such a list.
-/
import Minc24.Structural.Sec11.SmallExcess.Eval3

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess
namespace Eval

theorem c4_4a : chunkT 4 4 1 141 = true := by decide +kernel
theorem c4_4b : chunkD 4 4 1 141 = true := by decide +kernel
theorem c4_4 : chunk 4 4 1 = true := chunk_of_take_drop 4 4 1 141 c4_4a c4_4b
theorem c4_5a : chunkT 4 5 1 138 = true := by decide +kernel
theorem c4_5b : chunkD 4 5 1 138 = true := by decide +kernel
theorem c4_5 : chunk 4 5 1 = true := chunk_of_take_drop 4 5 1 138 c4_5a c4_5b

end Eval
end SmallExcess
end Sec11
end Structural
end Minc24
