/-
Lemma 11.3 (small excess): kernel evaluation of the checker, part 2.
The rectangles with four columns whose first row
is one of the first two candidates (562 rectangles).
`chunk c s n` tests the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones; `chunkT`/`chunkD` split such a list.
-/
import Minc24.Structural.Sec11.SmallExcess.Eval1

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess
namespace Eval

theorem len4 : (cands 4).drop 301 = [] := by decide +kernel
theorem c4_0a : chunkT 4 0 1 250 = true := by decide +kernel
theorem c4_0b : chunkD 4 0 1 250 = true := by decide +kernel
theorem c4_0 : chunk 4 0 1 = true := chunk_of_take_drop 4 0 1 250 c4_0a c4_0b
theorem c4_1a : chunkT 4 1 1 220 = true := by decide +kernel
theorem c4_1b : chunkD 4 1 1 220 = true := by decide +kernel
theorem c4_1 : chunk 4 1 1 = true := chunk_of_take_drop 4 1 1 220 c4_1a c4_1b

end Eval
end SmallExcess
end Sec11
end Structural
end Minc24
