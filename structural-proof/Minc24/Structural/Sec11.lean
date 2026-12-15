/-
Section 11 of the paper: there is no competitor of order 9, 10 or 11.

* Lemma 11.2 (one-line bound) and Lemma 11.5 (block capacity bound): `Sec11/Block.lean`.
* Lemma 11.3 (a heavy line): `Sec11/Heavy.lean`.
* Lemma 11.4 (small excess): `Sec11/SmallExcess.lean`.
* Screening of the profiles: `Sec11/Screen.lean`.
* Blocks: the signatures are enumerated in `Sec11/Sigs.lean`, the certificates are checked by the
  verified checkers of `Sec11/Check.lean`, and the certificate data is in `Sec11/Certs/`.
-/
import Minc24.Structural.Sec11.Assembly
import Minc24.Structural.Sec11.Block
import Minc24.Structural.Sec11.Mix
import Minc24.Structural.Sec11.Heavy
import Minc24.Structural.Sec11.SmallExcess
import Minc24.Structural.Sec11.Screen
import Minc24.Structural.Sec11.Certs

namespace Minc24
namespace Structural

open Sec11

/-- Order 9. -/
theorem strict9 : StrictOn 9 := by
  refine strictOn_of_parts (screen9 oneLine heavyLine) ?_ smallExcess
  intro b hb
  simp only [blocks9, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact cert9VU blockVdw
  · exact cert9UUU blockVdw

/-- Order 10. -/
theorem strict10 : StrictOn 10 := by
  refine strictOn_of_parts (screen10 oneLine heavyLine) ?_ smallExcess
  intro b hb
  simp only [blocks10, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact cert10VV blockVdw
  · exact cert10UUU blockVdw

/-- Order 11. -/
theorem strict11 : StrictOn 11 := by
  refine strictOn_of_parts (screen11 oneLine heavyLine) ?_ smallExcess
  intro b hb
  simp only [blocks11, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact cert11b22 blockVdw mix
  · exact cert11b31 blockVdw mix
  · exact cert11b51 blockVdw mix
  · exact cert11b211 blockVdw mix
  · exact cert11b1111 blockVdw mix

/-- Theorem 11.1: there is no competitor of order 9, 10 or 11. -/
theorem nineToEleven (n : ℕ) (h9 : 9 ≤ n) (h11 : n ≤ 11) : StrictOn n := by
  have hn : n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases hn with rfl | rfl | rfl
  · exact strict9
  · exact strict10
  · exact strict11

end Structural
end Minc24

#print axioms Minc24.Structural.nineToEleven
