/-
Prints Table 1 of the paper (Section 7): upper bounds for the five terms of `𝓛(200, R, m)`,
multiplied by the indicated factor and rounded up to five decimals.

Run with:  lake env lean scripts/Table1.lean
-/
import Minc24.Structural.Defs

open Minc24 Minc24.Structural

namespace Table1

/-- `a_k = n^k (n-k)!/n!`. -/
def a (n k : ℕ) : ℚ := (n : ℚ) ^ k * (n - k).factorial / n.factorial

/-- Upper bound `(1 + ⌊√(10²⁸ x)⌋)/10¹⁴` for `√x`. -/
def upper (x : ℚ) : ℚ :=
  ((1 + Nat.sqrt (x.num.toNat * 10 ^ 28 / x.den) : ℕ) : ℚ) / 10 ^ 14

/-- `F(b, c, R) = 3 √c b^c R^(c-2) / (1 - b R (1 + 1/(2c)))`, with `√c` rounded up. -/
def geo (b : ℚ) (c : ℕ) (R : ℚ) : ℚ :=
  3 * upper c * b ^ c * R ^ (c - 2) / (1 - b * R * (1 + 1 / (2 * (c : ℚ))))

/-- The terms of degree `5` to `12`. -/
def low (n : ℕ) (R m : ℚ) : ℚ :=
  ((List.range 8).map fun t =>
    let k := t + 5
    a n k * upper ((11 / (4 * (k : ℚ))) ^ k)
      * ((List.range (k / 2)).map fun s =>
          let b := s + 1
          (Spart b k : ℚ) * m ^ (k - 2 * b) * R ^ (2 * b - 2)).sum).sum

/-- The five terms of `𝓛(n, R, m)`. -/
def parts (n : ℕ) (R m : ℚ) : List ℚ :=
  [2 * a n 3 / (3 * n), 5 * a n 4 * m * m / 4, low n R m, geo (5 / 3) 13 R, geo (12 / 5) 100 R]

/-- `x` times `w`, rounded up to a multiple of `10⁻⁵`, in units of `10⁻⁵`. -/
def ticks (w : ℕ) (x : ℚ) : ℤ := ⌈x * w * 10 ^ 5⌉

def fmt (t : ℤ) : String :=
  let q := t / 100000
  let r := (t % 100000).toNat
  let rs := toString r
  s!"{q}." ++ String.ofList (List.replicate (5 - rs.length) '0') ++ rs

def row (R m : ℚ) (w : ℕ) (limit : ℚ) : String :=
  let ts := (parts 200 R m).map (ticks w)
  let total := ts.foldl (· + ·) 0
  s!"R = {R}, m = {m}, factor {w}:  " ++ " ".intercalate (ts.map fmt)
    ++ s!"   total {fmt total}   (limit {limit}; below limit: {decide ((total : ℚ) < limit * 10 ^ 5)})"

#eval IO.println (row (1 / 3) (1 / 14) 1 (1 / 4))
#eval IO.println (row (1 / 7) (1 / 14) 199 4)
#eval IO.println (row (3 / 40) (1 / 66) 199 (9 / 10))

end Table1
