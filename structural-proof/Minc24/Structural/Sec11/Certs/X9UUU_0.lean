/-
Section 11, blocks: exact couplings of order 9, block UUU, part 0.
This file is generated from the certificate data.
-/
import Minc24.Structural.Sec11.Certs.Data9

set_option maxRecDepth 100000

namespace Minc24.Structural.Sec11.Certs

theorem c9UUU_0 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (0 * 60)).take 60) d9UUU_0 = true := by
  decide +kernel

theorem c9UUU_1 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (1 * 60)).take 60) d9UUU_1 = true := by
  decide +kernel

theorem c9UUU_2 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (2 * 60)).take 60) d9UUU_2 = true := by
  decide +kernel

theorem c9UUU_3 : walkAll (exactChk 9 16384) (((sigs 9 [(1, 0), (1, 0), (1, 0)]).drop (3 * 60)).take 60) d9UUU_3 = true := by
  decide +kernel

end Minc24.Structural.Sec11.Certs
