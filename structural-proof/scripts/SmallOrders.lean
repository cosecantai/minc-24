/-
Prints, for `5 ≤ n ≤ 8`, the number of zero patterns examined by the exhaustive search of
Section 10 of the paper (`Minc24/Small/Search.lean`) and the least permanent found: case (a)
for every number `E` of entries `2`, and case (b).

Run with `lake env lean scripts/SmallOrders.lean` (several minutes, almost all for `n = 8`).
This file is not part of the proof; the proof that every permanent exceeds `D_n` is
`Minc24.Small.checkA_all` and `Minc24.Small.checkB_all`.
-/
import Minc24.Small.Eval
open Minc24 Minc24.Small

/-- The traversal of `Minc24.Small.search`, returning the number of leaves and the least
permanent instead of a Boolean. -/
def statsAux (msk sh c1 : ℕ) : List (List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | [], x, _, _, (cnt, mn) =>
    let p := x >>> sh
    (cnt + 1, if cnt = 0 then p else min mn p)
  | cs :: rest, x, s1, s2, acc =>
    let blk := (s1 &&& c1) ||| s2
    cs.foldl (fun acc c =>
      if c.2 &&& blk != 0 then acc
      else statsAux msk sh c1 rest ((x * c.1) &&& msk) (s1 ||| c.2) (s2 ||| (s1 &&& c.2)) acc) acc

/-- Same arguments as `Minc24.Small.check`. -/
def stats (n : ℕ) (tw : ℕ → ℕ → Bool) : ℕ × ℕ :=
  statsAux (2 ^ (3 * n * 2 ^ n) - 1) (3 * n * (2 ^ n - 1))
    (mkmask n fun j => !(List.range n).any fun i => tw i j)
    ((List.finRange n).map fun i : Fin n => rowCands n (2 ^ (3 * n)) (tw i.val)) 1 0 0 (0, 0)

def main : IO Unit := do
  for n in [5, 6, 7, 8] do
    IO.println s!"n={n}  D_n={numDerangements n}"
    for e in List.range n do
      let (c, m) := stats n (twA (e + 1))
      IO.println s!"  (a) E={e + 1}: patterns {c}, least permanent {m}"
    let (c, m) := stats n twB
    IO.println s!"  (b) two 2's in one row: patterns {c}, least permanent {m}"

#eval main
