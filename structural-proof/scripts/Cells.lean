/-
Prints the cells of the computation for the orders `12 ≤ n ≤ 199` (Section 9 of the paper), as
computed by the verified checker in `Minc24/Structural/Cells/Checker.lean` and
`Minc24/Structural/Cells/CheckerSmall.lean`.

Run with `lake env lean scripts/Cells.lean > cells.txt` (a few minutes).  For every order there
is a line

    n <n> caps [z_1, …, z_K] Vmax <V_max>            (and `profiles <number>` for n ≤ 19)

with the caps `z_k` for the sums of the costs of `k` parallel lines, followed by one line

    n  V_-  V_+  base  tail

for every cell `V_- ≤ V ≤ V_+` (costs, i.e. twice the half-costs used by the checker); `base`
(rounded down) and `tail` (rounded up) are in ticks of `10^-12`, and the cell is accepted when
`tail < base`.  The lines at the end summarise the computation and compare it with the numbers
stated in the paper (Tables 2 and 3 of Section 9).

This file is not part of the proof; the proof that every cell is accepted is
`Minc24.Structural.cells_plain` and `Minc24.Structural.cells_special`.
-/
import Minc24.Structural.Cells.CheckerSmall
open Minc24 Minc24.Finite Minc24.Structural Minc24.Structural.Cells

/-- A cell: order, `V_-`, `V_+`, base, tail, and (for the cells of the orders `12, 13, 17` in
which the bound of Section 8 is used) the tail without that bound. -/
structure CellRow where
  n : ℕ
  lo : ℕ
  hi : ℕ
  base : ℤ
  tail : ℕ
  plain : Option ℕ

/-- The bisection of `Minc24.Finite.visit`, recording the cells instead of a Boolean. -/
def cellsAux (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, lo, hi => [(lo, hi)]
  | f + 1, lo, hi =>
    if ok lo hi then [(lo, hi)]
    else if lo = hi then [(lo, hi)]
    else cellsAux ok f lo ((lo + hi) / 2) ++ cellsAux ok f ((lo + hi) / 2 + 1) hi

/-- Caps (as costs), `V_max`, number of profiles (for `n ≤ 19`) and the cells of the order `n`. -/
def orderRows (n : ℕ) : List ℕ × ℕ × Option ℕ × List CellRow :=
  let D := der n
  let cl := capList n D
  let c : ℕ → ℕ := fun k => cl.getD (k - 1) 0
  let tau := tauQ n D
  let K := Cells.numCaps n
  let hm := hmax n K c
  if n < 20 then
    let profs := profiles n cl
    let es := normsL n
    (cl.map (2 * ·), 2 * hm, some (profs.length - 1),
      (List.range hm).map fun i =>
        let H := i + 1
        let P := cellOf profs H
        let tab1 := wTab n H 1
        let X := baseX n tab1 P
        let tab := wTab n H X
        let sp := spOf (SPECIAL n) H
        let w := smallVals n tau es H P sp X tab
        { n := n, lo := 2 * H, hi := 2 * H, base := w.1, tail := w.2,
          plain := match sp with
            | none => none
            | some _ => some (smallVals n tau es H P none X tab).2 })
  else
    let data := midData n
    (cl.map (2 * ·), 2 * hm, none,
      (cellsAux (midOK n tau K c data) 64 1 hm).map fun (lo, hi) =>
        let v := midVals n tau K c data lo hi
        { n := n, lo := 2 * lo, hi := 2 * hi, base := v.1, tail := v.2, plain := none })

/-- Summary of a range of orders: cells, pairs `(n, V)`, smallest margin and where. -/
structure RangeSum where
  cells : ℕ := 0
  pairs : ℕ := 0
  best : Option (ℤ × ℕ × ℕ × ℕ) := none
  deriving Inhabited

def RangeSum.add (s : RangeSum) (r : CellRow) : RangeSum :=
  let m : ℤ := r.base - r.tail
  { cells := s.cells + 1
    pairs := s.pairs + (r.hi - r.lo) / 2 + 1
    best := match s.best with
      | none => some (m, r.n, r.lo, r.hi)
      | some b => if m < b.1 then some (m, r.n, r.lo, r.hi) else some b }

def rangeOf (n : ℕ) : ℕ := if n < 20 then 0 else if n < 50 then 1 else if n < 100 then 2 else 3

def rangeName : ℕ → String
  | 0 => "12-19"
  | 1 => "20-49"
  | 2 => "50-99"
  | _ => "100-199"

/-- The numbers of Table 2 of the paper: cells, pairs, smallest margin, where. -/
def paperTable2 : List (ℕ × ℕ × ℤ × ℕ × ℕ × ℕ) :=
  [(191, 191, 2810728345, 17, 62, 62), (188, 3213, 202671549, 27, 2, 8),
   (300, 19183, 2926577969, 96, 2, 38), (600, 115913, 548142880, 185, 2, 106)]

def paperVmax : List ℕ := [26, 30, 32, 36, 40, 68, 72, 78]
def paperProfiles : List ℕ := [28, 52, 59, 102, 126, 285, 330, 563]

/-- Table 3 of the paper: `(n, V)`, margin without and with the bound of Section 8. -/
def paperTable3 : List (ℕ × ℕ × ℤ × ℤ) :=
  [(12, 22, -8705751662, 96971947520), (12, 24, -58567261564, 69990388661),
   (12, 26, -116346456345, 38249618259), (13, 28, -7628087767, 109693826174),
   (13, 30, -53706653776, 85650722657), (17, 64, -33865425558, 179344335521),
   (17, 66, -69363039333, 168697010360), (17, 68, -112416439517, 155105496265)]

def main : IO Unit := do
  let mut sums : Array RangeSum := #[{}, {}, {}, {}]
  let mut vmaxs : List ℕ := []
  let mut nprofs : List ℕ := []
  let mut special : List (ℕ × ℕ × ℤ × ℤ) := []
  let mut allOK := true
  for i in List.range 188 do
    let n := i + 12
    let (caps, vmax, np, rows) := orderRows n
    match np with
    | some p =>
      IO.println s!"n {n} caps {caps} Vmax {vmax} profiles {p}"
      vmaxs := vmaxs ++ [vmax]
      nprofs := nprofs ++ [p]
    | none => IO.println s!"n {n} caps {caps} Vmax {vmax}"
    for r in rows do
      IO.println s!"{r.n} {r.lo} {r.hi} {r.base} {r.tail}"
      sums := sums.modify (rangeOf n) (·.add r)
      if ¬ ((r.tail : ℤ) < r.base) then allOK := false
      match r.plain with
      | some t =>
        if ¬ ((t : ℤ) < r.base) then
          special := special ++ [(r.n, r.lo, r.base - t, r.base - r.tail)]
      | none => pure ()
  IO.println "summary"
  IO.println s!"all cells accepted: {allOK}"
  let mut cells := 0
  let mut pairs := 0
  let mut tab2 : List (ℕ × ℕ × ℤ × ℕ × ℕ × ℕ) := []
  for j in List.range 4 do
    let s : RangeSum := sums[j]!
    cells := cells + s.cells
    pairs := pairs + s.pairs
    match s.best with
    | some (m, n, lo, hi) =>
      IO.println s!"orders {rangeName j}: cells {s.cells}, pairs (n,V) {s.pairs}, smallest margin {m} at (n,V-,V+) = ({n},{lo},{hi})"
      tab2 := tab2 ++ [(s.cells, s.pairs, m, n, lo, hi)]
    | none => IO.println s!"orders {rangeName j}: no cells"
  IO.println s!"total: cells {cells}, pairs (n,V) {pairs}"
  IO.println s!"Vmax for n = 12..19: {vmaxs}"
  IO.println s!"profiles for n = 12..19: {nprofs}, in total {nprofs.foldl (· + ·) 0}"
  IO.println "cells that need the bound of Section 8: (n, V, margin without, margin with)"
  for (n, v, a, b) in special do
    IO.println s!"({n},{v}) {a} {b}"
  IO.println "comparison with the paper"
  IO.println s!"Table 2 (cells, pairs, smallest margins): {decide (tab2 = paperTable2)}"
  IO.println s!"totals 1279 cells and 138500 pairs: {decide (cells = 1279 ∧ pairs = 138500)}"
  IO.println s!"Vmax: {decide (vmaxs = paperVmax)}, numbers of profiles: {decide (nprofs = paperProfiles)}"
  IO.println s!"Table 3 (the eight cells): {decide (special = paperTable3)}"

#eval main
