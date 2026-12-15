/-
Section 11, "Blocks": verified checkers for the block certificates.

A *block* is a list `B` of `r` rows of length `n` (the rows `ρ a` of a matrix `U`, see `IsBlock`).
Two computable checkers are defined in `Minc24/Structural/Sec11/Check/Defs.lean`:

* `checkExact n N B counts` (orders 9 and 10): `counts` is aligned with the list `posInj n B`
  of the injections with positive entries; the distribution is `ν φ = count φ / N`.  The checker
  verifies the marginals exactly and the inequality of Lemma 11.5 in logarithmic form.
* `checkTilt n B z` (order 11): the distribution is given by the tilts `z` and corrected by
  mixing with weight `1/10000` (`MixStatement`).

This file states their soundness: if a checker accepts, then every matrix `U` with line sums
`n - 1` that contains the block has `per U > D_n`.  The logarithms are enclosed by the
fixed-point bounds of `Minc24/Structural/Sec11/LogBounds.lean`.
-/
import Minc24.Structural.Sec11.Check.Exact
import Minc24.Structural.Sec11.Check.Tilt

namespace Minc24
namespace Structural
namespace Sec11

/-- Soundness of the checker for the exact coupling certificates. -/
theorem checkExact_sound (hBlock : BlockVdwStatement) (n N : ℕ) (B : List (List ℕ))
    (counts : List ℕ) (h : checkExact n N B counts = true) {r : ℕ}
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (hU : LineSum U (n - 1)) (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) :
    numDerangements n < U.permanent :=
  checkExact_sound_aux hBlock n N B counts h U ρ hU hρ hB

/-- Soundness of the checker for the tilt certificates. -/
theorem checkTilt_sound (hBlock : BlockVdwStatement) (hMix : MixStatement) (n : ℕ)
    (B z : List (List ℕ)) (h : checkTilt n B z = true) {r : ℕ}
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (hU : LineSum U (n - 1)) (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) :
    numDerangements n < U.permanent :=
  checkTilt_sound_aux hBlock hMix n B z h U ρ hU hρ hB

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.checkExact_sound
#print axioms Minc24.Structural.Sec11.checkTilt_sound
#print axioms Minc24.Structural.Sec11.log_enclosure
