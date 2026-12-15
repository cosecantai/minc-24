/-
Section 11, blocks: exact couplings of order 10, block VV, part 0.
This file is generated from the certificate data.
-/
import Minc24.Structural.Sec11.Certs.Data10

set_option maxRecDepth 100000

namespace Minc24.Structural.Sec11.Certs

theorem c10VV_0 : walkAll (exactChk 10 589824) ((sigs 10 [(2, 0), (2, 0)]).drop (0 * 40)) d10VV_0 = true := by
  decide +kernel

end Minc24.Structural.Sec11.Certs
