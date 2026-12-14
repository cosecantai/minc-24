/-
Section 9 of the paper: the orders `12 ≤ n ≤ 199`.

A checker written in Lean (`Minc24/Structural/Cells/Checker.lean` for the interval cells of the
orders `20 ≤ n ≤ 199`, `Minc24/Structural/Cells/CheckerSmall.lean` for the profile cells of the
orders `12 ≤ n ≤ 19`) is proved sound (`Cells.checkMid_sound`, `Cells.checkSmall_sound`,
`Cells.checkSpecial_sound`) and evaluated by kernel reduction, one theorem per order, in the
generated files `Minc24/Structural/Cells/Eval/*.lean` (`decide +kernel`, no `native_decide`).
The script `scripts/Cells.lean` prints the cells.
-/
import Minc24.Structural.Cells.Mid
import Minc24.Structural.Cells.Small
import Minc24.Structural.Cells.Eval.All

namespace Minc24
namespace Structural

open Cells

/-- Orders `20` to `199` (interval cells). -/
theorem cells_20_199 (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfa : FloorAStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (hts : TailSStatement) : ∀ n : ℕ, 20 ≤ n → n ≤ 199 → StrictOn n := fun n h1 h2 =>
  checkMid_sound hbud hexp hfa htv ht1 hts (by omega) (Eval.mid_all n h1 h2)

/-- Orders `14, 15, 16, 18, 19` (profile cells without the bound of Section 8). -/
theorem cells_14_19 (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfb : FloorBStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (htp : TailProdStatement) : ∀ n : ℕ, 14 ≤ n → n ≤ 19 → n ≠ 17 → StrictOn n := by
  intro n h1 h2 h3
  have hs : checkSmall n = true := by
    have : n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 18 ∨ n = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    exacts [Eval.s14, Eval.s15, Eval.s16, Eval.s18, Eval.s19]
  exact checkSmall_sound hbud hexp hfb htv ht1 htp (by omega) hs

/-- orders 20..199 and the orders 14,15,16,18,19 -/
theorem cells_plain (hbud : BudgetExpStatement) (hexp : ExpansionStatement) (hfa : FloorAStatement)
    (hfb : FloorBStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (htp : TailProdStatement) (hts : TailSStatement) :
    ∀ n : ℕ, 14 ≤ n → n ≤ 199 → n ≠ 17 → StrictOn n := by
  intro n h1 h2 h3
  by_cases h20 : 20 ≤ n
  · exact cells_20_199 hbud hexp hfa htv ht1 hts n h20 h2
  · exact cells_14_19 hbud hexp hfb htv ht1 htp n h1 (by omega) h3

/-- orders 12, 13, 17 (these contain the eight cells that need the bound of Section 8) -/
theorem cells_special (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfb : FloorBStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (htp : TailProdStatement) (hsplit : SplitStatement) (hopcap : OpCapStatement)
    (hB : OpNormBStatement) :
    StrictOn 12 ∧ StrictOn 13 ∧ StrictOn 17 :=
  ⟨checkSpecial_sound hbud hexp hfb htv ht1 htp hsplit hopcap hB (by norm_num) Eval.sp12,
    checkSpecial_sound hbud hexp hfb htv ht1 htp hsplit hopcap hB (by norm_num) Eval.sp13,
    checkSpecial_sound hbud hexp hfb htv ht1 htp hsplit hopcap hB (by norm_num) Eval.sp17⟩

#print axioms cells_20_199
#print axioms cells_14_19
#print axioms cells_plain
#print axioms cells_special

end Structural
end Minc24
