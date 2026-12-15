/-
Section 11, screening of the profiles: the computable checker.

The row types `(t, h)` (`t` entries equal to `2`, `h` entries equal to `3`) are indexed by
`0, …, 6` in the order of decreasing excess `t + 2 h`:
`(4,0), (1,1), (3,0), (0,1), (2,0), (1,0), (0,0)`.
A profile is a nondecreasing list of `n` type indices.
-/
import Mathlib
import Minc24.Structural.Sec11.Defs

namespace Minc24
namespace Structural
namespace Sec11
namespace Screen

/-- The number of entries `2` of the row type with index `a`. -/
def tOf : ℕ → ℕ
  | 0 => 4
  | 1 => 1
  | 2 => 3
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | _ => 0

/-- The number of entries `3` of the row type with index `a`. -/
def hOf : ℕ → ℕ
  | 1 => 1
  | 3 => 1
  | _ => 0

/-- The excess of the row type with index `a`. -/
def exOf (a : ℕ) : ℕ := tOf a + 2 * hOf a

/-- The index of the row type `(t, h)`. -/
def tyOf (t h : ℕ) : ℕ :=
  if h = 0 then
    match t with
    | 0 => 6
    | 1 => 5
    | 2 => 4
    | 3 => 2
    | _ => 0
  else if t = 0 then 3 else 1

/-- The nondecreasing lists of length `len` with entries in `[lo, hi)`. -/
def gen (hi : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | len + 1, lo => (List.range' lo (hi - lo)).flatMap fun a => (gen hi len a).map (a :: ·)

/-- Numerator and denominator of `∏_p G(min (d - p) s_p)`, `s` the list of supports. -/
def gprod : ℕ → List ℕ → ℕ × ℕ
  | _, [] => (1, 1)
  | d, s :: ss =>
    ((min d s - 1) ^ (min d s - 1) * (gprod (d - 1) ss).1,
      (min d s) ^ (min d s - 1) * (gprod (d - 1) ss).2)

/-- The one-line bound with a first row of type `a`, for the profile `L`, is larger than `D`:
the inequality
`k^(n k) ((k-1)/k)^((k-1) ones) ((k-2)/k)^((k-2) t) ((k-3)/k)^((k-3) h) (∏ G)^k > D^k`
between integers. -/
def beats (n D : ℕ) (L : List ℕ) (a : ℕ) : Bool :=
  let k := n - 1
  let t := tOf a
  let h := hOf a
  let ones := k - 2 * t - 3 * h
  let g := gprod k ((L.erase a).map fun b => k - exOf b)
  decide (D ^ k * k ^ ((k - 1) * ones + (k - 2) * t + (k - 3) * h) * g.2 ^ k
    < k ^ (n * k) * (k - 1) ^ ((k - 1) * ones) * (k - 2) ^ ((k - 2) * t)
        * (k - 3) ^ ((k - 3) * h) * g.1 ^ k)

/-- Some row type present in the profile gives a one-line bound above `D`. -/
def excluded (n D : ℕ) (L : List ℕ) : Bool :=
  (List.range 7).any fun a => L.elem a && beats n D L a

/-- The excess of the profile. -/
def excessOf (L : List ℕ) : ℕ := (L.map exOf).sum

/-- The profile contains the block `b`. -/
def containsBlock (L : List ℕ) (b : List (ℕ × ℕ)) : Bool :=
  b.all fun τ => decide (b.count τ ≤ L.countP fun a => (tOf a, hOf a) == τ)

/-- The test for one profile: it is excluded by the one-line bound, or it has excess at most
`4`, or it contains one of the blocks. -/
def good (n D : ℕ) (bs : List (List (ℕ × ℕ))) (L : List ℕ) : Bool :=
  excluded n D L || decide (excessOf L ≤ 4) || bs.any (containsBlock L)

/-- The test for all profiles of order `n` with type indices in `[lo, 7)`. -/
def checkAll (n lo D : ℕ) (bs : List (List (ℕ × ℕ))) : Bool :=
  (gen 7 n lo).all (good n D bs)

/-! ### The numbers of the table of the paper -/

/-- The data of the screening: the number of profiles, the number of survivors (profiles not
excluded by the one-line bound), the number of survivors with excess at most `4`, the number
of the other survivors that contain a block, and the number of uncovered survivors. -/
def report (n lo D : ℕ) (bs : List (List (ℕ × ℕ))) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let all := gen 7 n lo
  let surv := all.filter fun L => !excluded n D L
  let small := surv.filter fun L => decide (excessOf L ≤ 4)
  let big := surv.filter fun L => !decide (excessOf L ≤ 4)
  let blk := big.filter fun L => bs.any (containsBlock L)
  (all.length, surv.length, small.length, blk.length, big.length - blk.length)

/-- `n = 9`: `(715, 19, 8, 11, 0)`. -/
def report9 : ℕ × ℕ × ℕ × ℕ × ℕ := report 9 2 133496 blocks9

/-- `n = 10`: `(8008, 32, 11, 21, 0)`. -/
def report10 : ℕ × ℕ × ℕ × ℕ × ℕ := report 10 0 1334961 blocks10

/-- `n = 11`: `(12376, 100, 14, 86, 0)`. -/
def report11 : ℕ × ℕ × ℕ × ℕ × ℕ := report 11 0 14684570 blocks11

end Screen
end Sec11
end Structural
end Minc24
