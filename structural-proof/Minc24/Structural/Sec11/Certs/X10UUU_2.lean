/-
Section 11, blocks: exact couplings of order 10, block UUU, part 2.
This file is generated from the certificate data.
-/
import Minc24.Structural.Sec11.Certs.Data10

set_option maxRecDepth 100000

namespace Minc24.Structural.Sec11.Certs

theorem c10UUU_8 : walkAll (exactChk 10 589824) (((sigs 10 [(1, 0), (1, 0), (1, 0)]).drop (8 * 40)).take 40) d10UUU_8 = true := by
  decide +kernel

theorem c10UUU_9 : walkAll (exactChk 10 589824) (((sigs 10 [(1, 0), (1, 0), (1, 0)]).drop (9 * 40)).take 40) d10UUU_9 = true := by
  decide +kernel

theorem c10UUU_10 : walkAll (exactChk 10 589824) (((sigs 10 [(1, 0), (1, 0), (1, 0)]).drop (10 * 40)).take 40) d10UUU_10 = true := by
  decide +kernel

theorem c10UUU_11 : walkAll (exactChk 10 589824) ((sigs 10 [(1, 0), (1, 0), (1, 0)]).drop (11 * 40)) d10UUU_11 = true := by
  decide +kernel

end Minc24.Structural.Sec11.Certs
