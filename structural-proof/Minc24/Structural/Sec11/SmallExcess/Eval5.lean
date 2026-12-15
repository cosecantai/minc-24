/-
Lemma 11.3 (small excess): kernel evaluation of the checker, part 5.
The rectangles with four columns whose first row
is one of the candidates 7 to 11 (704 rectangles).
`chunk c s n` tests the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones; `chunkT`/`chunkD` split such a list.
-/
import Minc24.Structural.Sec11.SmallExcess.Eval4

set_option maxRecDepth 100000
set_option Elab.async false

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess
namespace Eval

theorem c4_6 : chunk 4 6 1 = true := by decide +kernel
theorem c4_7 : chunk 4 7 1 = true := by decide +kernel
theorem c4_8 : chunk 4 8 1 = true := by decide +kernel
theorem c4_9 : chunk 4 9 1 = true := by decide +kernel
theorem c4_10 : chunk 4 10 1 = true := by decide +kernel

end Eval
end SmallExcess
end Sec11
end Structural
end Minc24
