/-
Lemma 11.4 (small excess): the computable definitions of the checker.

A *rectangle* `X : List (List ℕ)` lists the entries of `U` in the marked rows and the marked
columns (a row or column is marked if it contains an entry `≥ 2`).  The checker computes the
polynomial `F` of the rectangle (`Fc`), converts it into the coefficients `h_j` of
`per U = ∑_j h_j D_{t+j}` (`toD`), and tests that `∑_j v_j D_{t+j} > 0` for every `t`
(`v = h - e_{m}`), directly for `t = 0, 1` and by Horner's rule for `t ≥ 2`.
This file contains only computable definitions; the proofs are in the other files of
`Minc24/Structural/Sec11/SmallExcess/`.
-/
import Mathlib

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess

/-! ### Polynomials as coefficient lists -/

/-- Sum of two coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | x :: p, [] => x :: p
  | x :: p, y :: q => (x + y) :: padd p q

/-- `(1 + l X) p`; `prev` is the previous coefficient. -/
def mulLinAux (l : ℤ) : ℤ → List ℤ → List ℤ
  | prev, [] => [l * prev]
  | prev, x :: xs => (x + l * prev) :: mulLinAux l x xs

/-- `(1 + l X) p`. -/
def mulLin (l : ℤ) (p : List ℤ) : List ℤ := if l = 0 then p else mulLinAux l 0 p

/-- `w X p`. -/
def smulShift (w : ℤ) (p : List ℤ) : List ℤ := 0 :: p.map (w * ·)

/-! ### The polynomial of a rectangle -/

/-- `ℓ_i = 1 - c + ∑_j X_ij` for a row of the rectangle. -/
def rowL (c : ℕ) (row : List ℕ) : ℤ := (row.sum : ℤ) + 1 - c

/-- `ℓ'_j = 1 - r + ∑_i X_ij` for the columns `0, …, c - 1` of the rectangle. -/
def colL (c : ℕ) (X : List (List ℕ)) : List ℤ :=
  (List.range c).map fun a => ((X.map fun row => row.getD a 0).sum : ℤ) + 1 - X.length

/-- The polynomial `F`: sum over the partial matchings of the rows `rows` into the columns
`avail` of the product of `(1 - X_ij) y` over the matched pairs, `1 + ℓ_i y` over the unmatched
rows and `1 + ℓ'_j y` over the unmatched columns. -/
def Fc (c : ℕ) (ellp : List ℤ) : List (List ℕ) → List ℕ → List ℤ
  | [], avail => avail.foldr (fun j p => mulLin (ellp.getD j 0) p) [1]
  | row :: rest, avail =>
    avail.foldr (fun j acc =>
        if row.getD j 1 = 1 then acc
        else padd (smulShift (1 - (row.getD j 1 : ℤ)) (Fc c ellp rest (avail.erase j))) acc)
      (mulLin (rowL c row) (Fc c ellp rest avail))

/-! ### The expansion in derangement numbers -/

/-- `(1 + z) acc + p`. -/
def mul1p : ℤ → List ℤ → List ℤ
  | prev, [] => [prev]
  | prev, x :: xs => (x + prev) :: mul1p x xs

/-- From the coefficients `f_b` of `F` to the coefficients of
`∑_b (-1)^b f_b (1 + z)^(m - b)`. -/
def toD : List ℤ → ℤ → List ℤ → List ℤ
  | acc, _, [] => acc
  | acc, s, f :: fs => toD (mul1p (s * f) acc) (-s) fs

/-- Subtract `1` from the last entry. -/
def decLast : List ℤ → List ℤ
  | [] => []
  | [h] => [h - 1]
  | h :: h' :: hs => h :: decLast (h' :: hs)

/-- The derangement numbers `D_0, …, D_19`. -/
def dtab : List ℤ := [1, 0, 1, 2, 9, 44, 265, 1854, 14833, 133496, 1334961, 14684570, 176214841,
  2290792932, 32071101049, 481066515734, 7697064251745, 130850092279664, 2355301661033953,
  44750731559645106]

/-- Scalar product. -/
def dot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

/-- Horner's rule from the top with the multipliers `2 + j`: the argument is the reversed list
of coefficients, `j + 1` is its length and `z` is the value so far.  All intermediate values have
to be nonnegative and the last one positive. -/
def horner : List ℤ → ℕ → ℤ → Bool
  | [], _, z => decide (0 < z)
  | v :: vs, j, z => decide (0 ≤ z) && horner vs (j - 1) (v + (2 + (j : ℤ)) * z)

/-- The coefficients `v_j` of the rectangle `X` with `c` columns: `per U - D_n = ∑_j v_j D_{t+j}`. -/
def gapCoef (c : ℕ) (X : List (List ℕ)) : List ℤ :=
  let ellp := colL c X
  let m := ((X.length : ℤ) + ellp.sum).toNat
  let f := Fc c ellp X (List.range c)
  decLast (toD [] 1 (f ++ List.replicate (m + 1 - f.length) 0))

/-- The test of a rectangle. -/
def good (c : ℕ) (X : List (List ℕ)) : Bool :=
  let ellp := colL c X
  let m := ((X.length : ℤ) + ellp.sum).toNat
  let f := Fc c ellp X (List.range c)
  let vs := decLast (toD [] 1 (f ++ List.replicate (m + 1 - f.length) 0))
  decide (f.length ≤ m + 1) && decide (m + 2 ≤ 20) && decide (0 < dot vs dtab) &&
    decide (0 < dot vs dtab.tail) && horner vs.reverse (vs.length - 1) 0

/-! ### The enumeration of the rectangles -/

/-- The excess of a row. -/
def excRow (p : List ℕ) : ℕ := (p.map (· - 1)).sum

/-- All lists of length `c` with entries `≤ 5`. -/
def allRows : ℕ → List (List ℕ)
  | 0 => [[]]
  | c + 1 => (allRows c).flatMap fun p => (List.range 6).map (· :: p)

/-- The candidate rows with `c` columns: excess between `1` and `4` and `ℓ ≥ 0`, with their
excess, in the order of increasing excess. -/
def cands (c : ℕ) : List (ℕ × List ℕ) :=
  let rs := ((allRows c).filter fun p => decide (c ≤ p.sum + 1)).map fun p => (excRow p, p)
  [1, 2, 3, 4].flatMap fun e => rs.filter fun x => x.1 == e

/-- The extensions of a list of rows: `rec` enumerates the lists of the following rows, `b` is
the remaining excess and `unc` lists the columns without an entry `≥ 2` so far. -/
def loop (rec : ℕ → List ℕ → List (ℕ × List ℕ) → List (List (ℕ × List ℕ))) (b : ℕ)
    (unc : List ℕ) : List (ℕ × List ℕ) → List (List (ℕ × List ℕ))
  | [] => []
  | a :: rest =>
    if a.1 ≤ b then
      (if (unc.filter fun j => decide (a.2.getD j 0 < 2)).length ≤ b - a.1 then
        (rec (b - a.1) (unc.filter fun j => decide (a.2.getD j 0 < 2)) (a :: rest)).map (a :: ·)
      else []) ++ loop rec b unc rest
    else []

/-- The lists of at most `k` rows from `cs`, in the order of `cs`, of total excess at most `b`,
with an entry `≥ 2` in every column of `unc`. -/
def seqs : ℕ → ℕ → List ℕ → List (ℕ × List ℕ) → List (List (ℕ × List ℕ))
  | 0, _, unc, _ => if unc.isEmpty then [[]] else []
  | k + 1, b, unc, cs => (if unc.isEmpty then [[]] else []) ++ loop (seqs k) b unc cs

/-- The same as `loop`, for the first `n` rows of the list only. -/
def loopN (rec : ℕ → List ℕ → List (ℕ × List ℕ) → List (List (ℕ × List ℕ))) (b : ℕ)
    (unc : List ℕ) : ℕ → List (ℕ × List ℕ) → List (List (ℕ × List ℕ))
  | 0, _ => []
  | _, [] => []
  | n + 1, a :: rest =>
    if a.1 ≤ b then
      (if (unc.filter fun j => decide (a.2.getD j 0 < 2)).length ≤ b - a.1 then
        (rec (b - a.1) (unc.filter fun j => decide (a.2.getD j 0 < 2)) (a :: rest)).map (a :: ·)
      else []) ++ loopN rec b unc n rest
    else []

/-- `ℓ'_j ≥ 0` for all columns. -/
def colOK (c : ℕ) (X : List (List ℕ)) : Bool :=
  (List.range c).all fun a => decide (X.length ≤ (X.map fun row => row.getD a 0).sum + 1)

/-- The test of an enumerated list of rows: if all `ℓ'_j` are nonnegative then the rectangle is
good. -/
def okRect (c : ℕ) (Y : List (ℕ × List ℕ)) : Bool :=
  !colOK c (Y.map Prod.snd) || good c (Y.map Prod.snd)

/-- The test of the rectangles with `c` columns whose first row is one of the `n` candidates
after the first `s` ones. -/
def chunk (c s n : ℕ) : Bool :=
  (loopN (seqs 3) 4 (List.range c) n ((cands c).drop s)).all (okRect c)

/-- The first `a` of the rectangles of `chunk c s n`. -/
def chunkT (c s n a : ℕ) : Bool :=
  ((loopN (seqs 3) 4 (List.range c) n ((cands c).drop s)).take a).all (okRect c)

/-- The rectangles of `chunk c s n` after the first `a` ones. -/
def chunkD (c s n a : ℕ) : Bool :=
  ((loopN (seqs 3) 4 (List.range c) n ((cands c).drop s)).drop a).all (okRect c)

end SmallExcess
end Sec11
end Structural
end Minc24
