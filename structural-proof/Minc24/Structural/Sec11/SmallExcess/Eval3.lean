/-
Lemma 11.3 (small excess): kernel evaluation of the checker, part 3.
The rectangles with four columns whose first row
is the third or the fourth candidate (575 rectangles).
`chunk c s n` tests the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones; `chunkT`/`chunkD` split such a list.
-/
import Minc24.Structural.Sec11.SmallExcess.Eval2

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess
namespace Eval

theorem c4_2a : chunkT 4 2 1 219 = true := by decide +kernel
theorem c4_2b : chunkD 4 2 1 219 = true := by decide +kernel
theorem c4_2 : chunk 4 2 1 = true := chunk_of_take_drop 4 2 1 219 c4_2a c4_2b
theorem c4_3a : chunkT 4 3 1 212 = true := by decide +kernel
theorem c4_3b : chunkD 4 3 1 212 = true := by decide +kernel
theorem c4_3 : chunk 4 3 1 = true := chunk_of_take_drop 4 3 1 212 c4_3a c4_3b

end Eval
end SmallExcess
end Sec11
end Structural
end Minc24
