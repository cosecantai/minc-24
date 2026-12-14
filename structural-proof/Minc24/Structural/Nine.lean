/-
Orders 9, 10 and 11.

For these three orders the comparison is carried out with the spectral-norm tail bound
(`Minc24/Tail.lean`, `Minc24/OpNorm.lean`) and the band checker of `Minc24/Finite/`, whose
acceptance is established by kernel reduction.
-/
import Minc24.Energy
import Minc24.Capacity
import Minc24.Budget
import Minc24.OpNorm
import Minc24.Floor
import Minc24.Tail
import Minc24.Finite.Sound

set_option maxRecDepth 100000

namespace Minc24
namespace Structural

theorem check9 : Finite.checkOrder 9 = true := by decide +kernel
theorem check10 : Finite.checkOrder 10 = true := by decide +kernel
theorem check11 : Finite.checkOrder 11 = true := by decide +kernel

/-- There is no competitor of order 9, 10 or 11. -/
theorem nineToEleven (n : ℕ) (h9 : 9 ≤ n) (h11 : n ≤ 11) : StrictOn n := by
  have hcore : CoreStatement := core_of_floor_tail floor tail
  have hbud : BudgetStatement := budget capacity
  have key : ∀ m, 9 ≤ m → Finite.checkOrder m = true → StrictOn m := fun m hm h =>
    Finite.checkOrder_sound hcore opNormB recursion weighted types hbud m hm h
  have hn : n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases hn with rfl | rfl | rfl
  · exact key 9 (by norm_num) check9
  · exact key 10 (by norm_num) check10
  · exact key 11 (by norm_num) check11

end Structural
end Minc24

#print axioms Minc24.Structural.nineToEleven
