/-
Assembly of the components of Sections 3 to 7: the statements of `Minc24/Structural/Defs.lean`
without hypotheses, and the orders `n ≥ 200`.
-/
import Minc24.Capacity
import Minc24.Structural.Basics
import Minc24.Structural.Banach
import Minc24.Structural.TwoValue
import Minc24.Structural.Tail
import Minc24.Structural.Envelope
import Minc24.Structural.Large

namespace Minc24
namespace Structural

/-- Corollary 4.2 (uses the capacity bound, Proposition 3.1). -/
theorem budgetExp_holds : BudgetExpStatement := budgetExp capacity

/-- Proposition 6.3, first bound. -/
theorem tailFirst_holds : TailFirstStatement := tailFirst polarBound

/-- Proposition 6.3, second bound. -/
theorem tailProd_holds : TailProdStatement := tailProd polarBound

/-- Corollary 6.4. -/
theorem tailS_holds : TailSStatement := tailS polarBound

/-- Lemma 6.5. -/
theorem envelope_holds : EnvelopeStatement := envelope tailProd_holds

/-- Proposition 7.5: there is no competitor of order `n ≥ 200`. -/
theorem large200_holds : Large200Statement :=
  large200 budgetExp_holds expansion floorA tailS_holds envelopeE envelope_holds

end Structural
end Minc24

#print axioms Minc24.Structural.large200_holds
