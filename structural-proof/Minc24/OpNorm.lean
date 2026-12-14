/-
Bounds for the spectral norm of `J - U` in terms of the costs.

* `opNormB`         : `B = -QΔQ/d`, so `‖B‖ ≤ ‖Δ‖/d`           (`Minc24/OpNorm/NormB.lean`)
* `heavy`           : Heavy lines                   (`Minc24/OpNorm/Heavy.lean`)
* `recursion`       : Integer recursion         (`Minc24/OpNorm/Recursion.lean`)
* `continuous_form` : Continuous form               (`Minc24/OpNorm/Continuous.lean`)
* `weighted`        : Weighted lines                (`Minc24/OpNorm/Weighted.lean`)
* `types`           : Line types                    (`Minc24/OpNorm/Types.lean`)
-/
import Minc24.Profile
import Minc24.OpNorm.NormB
import Minc24.OpNorm.Heavy
import Minc24.OpNorm.Recursion
import Minc24.OpNorm.Continuous
import Minc24.OpNorm.Weighted
import Minc24.OpNorm.Types

namespace Minc24

example : OpNormBStatement := opNormB
example : HeavyStatement := heavy
example : RecursionStatement := recursion
example : ContinuousStatement := continuous_form
example : WeightedStatement := weighted
example : TypesStatement := types

end Minc24

#print axioms Minc24.opNormB
#print axioms Minc24.heavy
#print axioms Minc24.recursion
#print axioms Minc24.continuous_form
#print axioms Minc24.weighted
#print axioms Minc24.types
