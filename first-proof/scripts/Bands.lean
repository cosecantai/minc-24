/-
Prints the bands of the certificate for the orders `9 ≤ n ≤ 624` (Section 8 of the paper), as
computed by the verified checker in `Minc24/Finite/Checker.lean`.

Run with `lake env lean scripts/Bands.lean > bands.txt` (a few minutes).  Each line reads

    n  H_0  H_1  accepted  F  R  e

where `H_0 ≤ H ≤ H_1` is a band, `e` is the bound for the spectral norm of `B`, and `F`
(rounded down) and `R` (rounded up) are in units of `10^-10`.  This file is not part of the
proof; the proof that every band is accepted is `Minc24.Finite.checkAll`.
-/
import Minc24.Finite.Checker
open Minc24 Minc24.Finite

/-- The bisection of `Minc24.Finite.visit`, recording the bands instead of a Boolean. -/
def bandsAux (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ × Bool)
  | 0, lo, hi => [(lo, hi, ok lo hi)]
  | f + 1, lo, hi =>
    if ok lo hi then [(lo, hi, true)]
    else if lo = hi then [(lo, hi, false)]
    else bandsAux ok f lo ((lo + hi) / 2) ++ bandsAux ok f ((lo + hi) / 2 + 1) hi

def bands (n : ℕ) : List String :=
  let K := numCaps n
  let cl := (List.range' 1 K).map (capD n (der n))
  let c : ℕ → ℕ := fun k => cl.getD (k - 1) 0
  let tau := tauQ n (der n)
  let T := coefTriples n
  let Pl := T.map fun x => x.1
  let Ql := T.map fun x => x.2.1
  let Sl := T.map fun x => x.2.2
  (bandsAux (bandOK n tau K c cl Pl Ql Sl) 64 1 (hmax n K c)).map fun (lo, hi, b) =>
    let v := bandVals n tau K c cl Pl Ql Sl lo hi
    s!"{n} {lo} {hi} {b} {v.1} {v.2.1} {v.2.2}"

def main : IO Unit := do
  for i in List.range 616 do
    for s in bands (i + 9) do
      IO.println s

#eval main
