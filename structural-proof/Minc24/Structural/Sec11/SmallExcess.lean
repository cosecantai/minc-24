/-
Section 11, Lemma 11.4 (small excess): for every `n`, a matrix with line sums `n - 1` and excess
`1 ≤ E ≤ 4` has permanent larger than `D_n`.

Outline (the details are in `Minc24/Structural/Sec11/SmallExcess/`):
* `Matching`, `Expansion`: `per U = Φ_n(μ_D)` for the matching polynomial `μ_D` of `D = J - U`,
  where `Φ_n(y^k) = (-1)^k (n - k)!`, and the structure of matching sums;
* `Link`: `μ_D = (1 + y)^t F`, where `F` depends only on the rectangle `X` of the entries of `U`
  in the marked rows and columns (those with an entry `≥ 2`), and `n = t + m` with `m`
  determined by `X`;
* `Check`, `Sound`: the checker `good c X` computes `F` and the coefficients `v_j` of
  `per U - D_n = ∑_j v_j D_{t+j}` and tests the positivity for all `t`;
* `Enum`: the rectangle of `U`, with the marked rows in a suitable order, is one of the
  enumerated ones;
* `Eval1`–`Eval6`: all 4,089 enumerated rectangles pass the test (kernel evaluation).
-/
import Minc24.Structural.Sec11.SmallExcess.Link
import Minc24.Structural.Sec11.SmallExcess.Eval6

namespace Minc24
namespace Structural
namespace Sec11

open SmallExcess

/-- **Lemma 11.4** (small excess). -/
theorem smallExcess : SmallExcessStatement := by
  intro n U hU hE1 hE4
  have hn := one_le_n hE1
  have hc1 := one_le_card_MC hE1
  have hc4 : (MC U).card ≤ 4 := le_trans card_MC_le hE4
  have hall : AllGood (MC U).card 0 := by
    have hc : (MC U).card = 1 ∨ (MC U).card = 2 ∨ (MC U).card = 3 ∨ (MC U).card = 4 := by omega
    rcases hc with h | h | h | h <;> rw [h]
    exacts [Eval.allGood1, Eval.allGood2, Eval.allGood3, Eval.allGood4]
  have hmap : ((Lm U).map (prow U)).map Prod.snd = (Lm U).map (pat U) := by
    rw [List.map_map]; rfl
  have hgood : good (MC U).card ((Lm U).map (pat U)) = true := by
    have h := hall _ (rect_mem_loop hU hE1 hE4)
    rw [hmap] at h
    exact h (rect_colOK hU hE1)
  have hs := good_sound _ _ hgood (tPairs U)
  rw [size_eq hU hn, ← permanent_rect hU hn] at hs
  exact_mod_cast hs

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.smallExcess
