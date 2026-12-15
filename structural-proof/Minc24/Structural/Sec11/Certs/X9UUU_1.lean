/-
Section 11, blocks: exact couplings of order 9, block UUU, part 1.
This file is generated from the certificate data.
-/
import Minc24.Structural.Sec11.Certs.Data9

set_option maxRecDepth 100000

namespace Minc24.Structural.Sec11.Certs

theorem c9UUU_4 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (4 * 60)).take 60) d9UUU_4 = true := by
  decide +kernel

theorem c9UUU_5 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (5 * 60)).take 60) d9UUU_5 = true := by
  decide +kernel

theorem c9UUU_6 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (6 * 60)).take 60) d9UUU_6 = true := by
  decide +kernel

theorem c9UUU_7 : walkAll (exactChk 9 16384) ((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (7 * 60)) d9UUU_7 = true := by
  decide +kernel

end Minc24.Structural.Sec11.Certs
