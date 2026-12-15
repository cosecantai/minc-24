/-
Section 11, blocks: exact couplings of order 9, block VU, part 0.
This file is generated from the certificate data.
-/
import Minc24.Structural.Sec11.Certs.Data9

set_option maxRecDepth 100000

namespace Minc24.Structural.Sec11.Certs

theorem c9VU_0 : walkAll (exactChk 9 16384) ((sigs 9 [(2, 0), (1, 0)]).drop (0 * 60)) d9VU_0 = true := by
  decide +kernel

end Minc24.Structural.Sec11.Certs
