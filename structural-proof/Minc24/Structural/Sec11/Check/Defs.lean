/-
Section 11, "Blocks": the computable checkers for the block certificates.  This file contains
only definitions; soundness is proved in the other files of `Minc24/Structural/Sec11/Check/`
and stated in `Minc24/Structural/Sec11/Check.lean`.

A block is a list `B` of `r` rows of length `n`.
-/
import Minc24.Structural.Sec11.Defs
import Minc24.Structural.Sec11.LogBounds

namespace Minc24
namespace Structural
namespace Sec11

/-! ### Small utilities -/

/-- `(D_m, D_{m+1})`, by the recurrence `D_{m+2} = (m+1)(D_m + D_{m+1})`. -/
def derPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => ((derPair m).2, (m + 1) * ((derPair m).1 + (derPair m).2))

/-- The derangement number `D_n`. -/
def derN (n : ℕ) : ℕ := (derPair n).1

/-- Entrywise sum of two vectors. -/
def vadd : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: vadd xs ys
  | _, _ => []

/-- Entrywise product of two vectors. -/
def vmul : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x * y) :: vmul xs ys
  | _, _ => []

/-- Entrywise (truncated) difference of two vectors. -/
def vsub : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x - y) :: vsub xs ys
  | _, _ => []

/-- The sum of the entries. -/
def vsum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + vsum xs

/-- The column sums of a list of rows of length `n`. -/
def colSums (n : ℕ) : List (List ℕ) → List ℕ
  | [] => List.replicate n 0
  | row :: rows => vadd row (colSums n rows)

/-- `∑ f x` over a list. -/
def sumMap (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => f x + sumMap f xs

/-- `∑ f x` over the entries of a list of rows. -/
def sumMap2 (f : ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | row :: rows => sumMap f row + sumMap2 f rows

/-- `∑ x * f y` over two aligned lists. -/
def sumZip (f : ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => x * f y + sumZip f xs ys
  | _, _ => 0

/-- `∑ x * f y` over two aligned lists of rows. -/
def sumZip2 (f : ℕ → ℕ) : List (List ℕ) → List (List ℕ) → ℕ
  | x :: xs, y :: ys => sumZip f x y + sumZip2 f xs ys
  | _, _ => 0

/-- All rows have length `n`. -/
def shapeOK (n : ℕ) : List (List ℕ) → Bool
  | [] => true
  | row :: rows => Nat.beq row.length n && shapeOK n rows

/-- All entries are positive. -/
def allPos : List ℕ → Bool
  | [] => true
  | x :: xs => Nat.blt 0 x && allPos xs

/-- All entries of all rows are positive. -/
def allPos2 : List (List ℕ) → Bool
  | [] => true
  | row :: rows => allPos row && allPos2 rows

/-- `p * x ≤ q * y` for all pairs of aligned entries (and the lengths are equal). -/
def leScaled (p q : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.ble (p * x) (q * y) && leScaled p q xs ys
  | _, _ => false

/-- `p * x ≤ q * y` for all pairs of aligned entries of two lists of rows. -/
def leScaled2 (p q : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => leScaled p q x y && leScaled2 p q xs ys
  | _, _ => false

/-- The first part of the logarithmic inequality, common to both checkers:
`M * (k * log (k^n m!) + ∑_j c_j log c_j)` from below, where `cs` are the column sums of the
block and `c_j = k - cs_j`. -/
def commonPos (n r M : ℕ) (cs : List ℕ) : ℕ :=
  M * ((n - 1) * logLo ((n - 1) ^ n * (n - r).factorial)
    + sumMap (fun s => (n - 1 - s) * logLo (n - 1 - s)) cs)

/-- `M * (k * log (D_n m^m) + (∑_j c_j) log k)` from above. -/
def commonNeg (n r M : ℕ) (cs : List ℕ) : ℕ :=
  M * ((n - 1) * logHi (derN n * (n - r) ^ (n - r))
    + sumMap (fun s => n - 1 - s) cs * logHi (n - 1))

/-! ### Injections with positive entries -/

/-- Membership in a list of natural numbers. -/
def memNat (j : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => cond (Nat.beq x j) true (memNat j xs)

/-- The column `j`, with entry `x`, can be used: `x > 0`, `j < n` and `j` has not been used. -/
def okCol (n x j : ℕ) (used : List ℕ) : Bool :=
  Nat.blt 0 x && (Nat.blt j n && !(memNat j used))

/-- The inner loop of `posInjGo`: the entries `x` of the current row in the columns `j, j+1, …`;
`f used` lists the continuations. -/
def posInjRow (n : ℕ) (f : List ℕ → List (List ℕ)) (used : List ℕ) :
    List ℕ → ℕ → List (List ℕ)
  | [], _ => []
  | x :: xs, j =>
    cond (okCol n x j used)
      ((f (j :: used)).map (j :: ·) ++ posInjRow n f used xs (j + 1))
      (posInjRow n f used xs (j + 1))

/-- The injections of the given rows into the columns that avoid the columns `used` and have
positive entries, in lexicographic order. -/
def posInjGo (n : ℕ) : List (List ℕ) → List ℕ → List (List ℕ)
  | [], _ => [[]]
  | row :: rows, used => posInjRow n (posInjGo n rows) used row 0

/-- The injections `φ = [φ 0, …, φ (r-1)]` (distinct column indices `< n`) with
`B[a][φ a] ≠ 0` for all `a`, in lexicographic order. -/
def posInj (n : ℕ) (B : List (List ℕ)) : List (List ℕ) := posInjGo n B []

/-! ### The exact coupling certificates

The marginals of the counts are verified through a code in base `W`: the injection `φ` has
the code `∑_a W^(a n + φ a)`, so that `∑_φ count φ * code φ = ∑_{a,j} m(a,j) W^(a n + j)` where
`m(a,j)` are the marginals.  The injections are not listed: `travGo` walks through the tree of
the injections in the order of `posInj`, with the state (remaining counts, number of injections
seen, sum of the codes). -/

/-- At an injection with code `e`: take the next count. -/
def leaf (e : ℕ) : List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ
  | (c :: cs, cnt, acc) => (cs, cnt + 1, acc + c * e)
  | ([], cnt, acc) => ([], cnt + 1, acc)

/-- The inner loop of `travGo` (compare `posInjRow`); `e` is the code of the columns chosen for
the earlier rows and `off = a * n` for the current row `a`. -/
def travRow (n W : ℕ) (f : List ℕ → ℕ → List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ) (used : List ℕ)
    (e off : ℕ) : List ℕ → ℕ → List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ
  | [], _, st => st
  | x :: xs, j, st =>
    cond (okCol n x j used)
      (travRow n W f used e off xs (j + 1) (f (j :: used) (e + W ^ (off + j)) st))
      (travRow n W f used e off xs (j + 1) st)

/-- The traversal of the injections of `posInjGo n rows used`. -/
def travGo (n W : ℕ) : List (List ℕ) → List ℕ → ℕ → ℕ → List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ
  | [], _, e, _, st => leaf e st
  | row :: rows, used, e, off, st =>
    travRow n W (fun u e' st' => travGo n W rows u e' (off + n) st') used e off row 0 st

/-- `∑_j x_j W^(i+j)` for a row `x`. -/
def encRow (W : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, i => x * W ^ i + encRow W xs (i + 1)

/-- `∑_{a,j} B a j W^(off + a n + j)`. -/
def encMat (W n : ℕ) : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | row :: rows, off => encRow W row off + encMat W n rows (off + n)

/-- The base of the code: larger than `(n-1) * m` for every marginal `m` and than `N * x` for
every entry `x` of the block. -/
def exactBase (n N : ℕ) (B : List (List ℕ)) (counts : List ℕ) : ℕ :=
  (n - 1) * vsum counts + N * sumMap2 (fun x => x) B + 1

/-- The number of counts is the number of injections, and `(n-1) * m(a,j) = N * B a j` for the
marginals `m(a,j)` of the counts; `st` is the final state of the traversal. -/
def margOK (n N W : ℕ) (B : List (List ℕ)) (counts : List ℕ) (st : List ℕ × ℕ × ℕ) : Bool :=
  Nat.beq st.2.1 counts.length && Nat.beq ((n - 1) * st.2.2) (N * encMat W n B 0)

/-- The exact coupling certificate: `counts` is aligned with `posInj n B`; the distribution is
`ν φ = count φ / N`.  The checker verifies the marginals exactly and the inequality of
Lemma 11.5 with the logarithms enclosed, all terms multiplied by `N * (n-1) * LS`. -/
def checkExact (n N : ℕ) (B : List (List ℕ)) (counts : List ℕ) : Bool :=
  Nat.ble 2 n && Nat.ble 1 B.length && Nat.blt B.length n && Nat.blt 0 N && shapeOK n B
    && margOK n N (exactBase n N B counts) B counts
        (travGo n (exactBase n N B counts) B [] 0 0 (counts, 0, 0))
    && Nat.blt
        (commonNeg n B.length N (colSums n B)
          + N * (sumMap2 (fun x => x) B * logHi (n - 1))
          + (n - 1) * sumMap (fun c => c * logHiK 5 c) counts)
        (commonPos n B.length N (colSums n B)
          + N * sumMap2 (fun x => x * logLo x) B
          + (n - 1) * (vsum counts * logLo N))

/-! ### The tilt certificates -/

/-- The vector `((S - y_j) * g_j)_j`. -/
def mulSub (S : ℕ) : List ℕ → List ℕ → List ℕ
  | y :: ys, g :: gs => ((S - y) * g) :: mulSub S ys gs
  | _, _ => []

/-- Subtract from `A` the vectors `g (pre ++ (x ⊙ y) :: post)` for all positions of `x` in the
given rows, where `pre` are the rows before `x` and `post` those after it. -/
def subRepl (g : List (List ℕ) → List ℕ) (y : List ℕ) :
    List (List ℕ) → List (List ℕ) → List ℕ → List ℕ
  | _, [], A => A
  | pre, x :: post, A => subRepl g y (pre ++ [x]) post (vsub A (g (pre ++ vmul x y :: post)))

/-- For `s + 1` rows `x_0, …, x_s` of length `n`: the vector whose entry `j` is the sum of
`∏_a x_a (φ a)` over the injections `φ` of the rows into the columns other than `j`.  It is
computed by adding one row at a time:
`G(y, x_1, …, x_s)_j = (∑_{i ≠ j} y_i) G(x_1, …, x_s)_j - ∑_b G(x_1, …, x_b ⊙ y, …, x_s)_j`,
because the extension of an injection by a value for the new row is injective unless the value
is one of the earlier values. -/
def gT : ℕ → List (List ℕ) → List ℕ
  | 0, [y] => y.map fun t => vsum y - t
  | 0, _ => []
  | _ + 1, [] => []
  | s + 1, y :: xs => subRepl (gT s) y [] xs (mulSub (vsum y) y (gT s xs))

/-- The same for `s` rows (for no row the entries are `1`). -/
def gS (n : ℕ) : ℕ → List (List ℕ) → List ℕ
  | 0, _ => List.replicate n 1
  | s + 1, rows => gT s rows

/-- The rows `N_a = x_a ⊙ G(other rows)`, i.e. `N a j = ∑_{φ injective, φ a = j} ∏_b x_b (φ b)`. -/
def nintGo (n s : ℕ) : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | pre, x :: post => vmul x (gS n s (pre ++ post)) :: nintGo n s (pre ++ [x]) post

/-- The marginals `N a j = ∑_{φ injective, φ a = j} ∏_b x_b (φ b)` of the weights. -/
def nint (n : ℕ) (X : List (List ℕ)) : List (List ℕ) := nintGo n (X.length - 1) [] X

/-- Entrywise product of two lists of rows. -/
def vmul2 : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | x :: xs, y :: ys => vmul x y :: vmul2 xs ys
  | _, _ => []

/-- `9999 * k * Z ≤ 10000 * Z * (k - cs_j) + 9999 * k * ns_j` for all `j`. -/
def resOK (k Z : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | s :: cs, t :: ns =>
    Nat.ble (9999 * k * Z) (10000 * Z * (k - s) + 9999 * k * t) && resOK k Z cs ns
  | _, _ => false

/-- The second part of the check of a tilt certificate, given the marginals `Nn` and the total
`Z` of the weights. -/
def checkTiltAux (n : ℕ) (B z Nn : List (List ℕ)) (Z : ℕ) : Bool :=
  Nat.blt 0 Z
    && leScaled2 (9999 * (n - 1)) (10000 * Z) Nn B
    && resOK (n - 1) Z (colSums n B) (colSums n Nn)
    && Nat.blt
        (commonNeg n B.length (10000 * Z) (colSums n B)
          + 10000 * (n - 1) * Z * (B.length * logHi (n - 1))
          + 9999 * (n - 1) * sumZip2 (fun t => logHiK 7 t) Nn z)
        (commonPos n B.length (10000 * Z) (colSums n B)
          + 9999 * (n - 1) * (Z * logLo Z))

/-- The tilt certificate (used for `n = 11`, with `α = 9999/10000`): `z` has the shape of `B`
and positive entries.  With the weights `B a j * z a j`, the checker computes the total `Z` and
the marginals `N a j` exactly, verifies the domination conditions of the mixing lemma, and the
inequality of Lemma 11.5 with the logarithms enclosed, all terms multiplied by
`10000 * (n-1) * Z * LS`. -/
def checkTilt (n : ℕ) (B z : List (List ℕ)) : Bool :=
  Nat.ble 2 n && Nat.ble 1 B.length && Nat.blt B.length n && shapeOK n B
    && Nat.beq z.length B.length && shapeOK n z && allPos2 z
    && checkTiltAux n B z (nint n (vmul2 B z)) (vsum ((nint n (vmul2 B z)).headD []))

end Sec11
end Structural
end Minc24
