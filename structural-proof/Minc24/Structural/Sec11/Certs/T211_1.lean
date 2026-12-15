/-
Section 11, blocks: tilts of order 11, block 211, part 1.
This file is generated from the certificate data.
-/
import Minc24.Structural.Sec11.Certs.Data11a

set_option maxRecDepth 100000

namespace Minc24.Structural.Sec11.Certs

theorem c11b211_4 : walkAll tiltChk (((sigs 11 [(2, 0), (1, 0), (1, 0)]).drop (4 * 150)).take 150) d11b211_4 = true := by
  decide +kernel

theorem c11b211_5 : walkAll tiltChk (((sigs 11 [(2, 0), (1, 0), (1, 0)]).drop (5 * 150)).take 150) d11b211_5 = true := by
  decide +kernel

theorem c11b211_6 : walkAll tiltChk ((sigs 11 [(2, 0), (1, 0), (1, 0)]).drop (6 * 150)) d11b211_6 = true := by
  decide +kernel

end Minc24.Structural.Sec11.Certs
