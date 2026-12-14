/-
The exact computation for the orders `12 ≤ n ≤ 199` (Section 9 of the paper): the caps, the
numbers `E_{n,k}²`, and the checker for the interval cells of the orders `20 ≤ n ≤ 199`.  This
file contains only computable definitions; soundness is proved in the other files of
`Minc24/Structural/Cells/`.  The checker works with half-costs (`H = V/2`, `c_k = z_k/2`).
-/
import Minc24.Structural.Defs
import Minc24.Finite.Checker

namespace Minc24
namespace Structural
namespace Cells

open Minc24.Finite (der tauQ hmax visit a2Q a3Q a4Q)

/-- A tick is `10^-12`. -/
def TICK : ℕ := 10 ^ 12

/-! ### Integer square roots -/

/-- Newton's iteration for the integer square root, from a guess `g ≥ √m`. -/
def sqrtIter (m : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | f + 1, g => if (g + m / g) / 2 < g then sqrtIter m f ((g + m / g) / 2) else g

/-- A candidate `s` for `⌊√m⌋` is accepted if it is correct. -/
def sqrtPick (m s : ℕ) : ℕ := if s * s ≤ m ∧ m < (s + 1) * (s + 1) then s else Nat.sqrt m

/-- `⌊√m⌋` (equal to `Nat.sqrt m`, but computed by structural recursion). -/
def isqrt (m : ℕ) : ℕ := sqrtPick m (sqrtIter m 200 (2 ^ (Nat.log2 m / 2 + 1)))

/-- `√(x/y)` rounded up to a tick: `1 + ⌊√(10^24 x / y)⌋`. -/
def root (x y : ℕ) : ℕ := 1 + isqrt (x * TICK ^ 2 / y)

/-! ### Caps -/

/-- Numerator of `R_k = T (n-k)^{n-k}/(n-k)! (d/(d-1))^{(d-1)k}`, `T = D/d^n`. -/
def rkNum (n k D : ℕ) : ℕ := D * (n - k) ^ (n - k) * (n - 1) ^ ((n - 2) * k)

/-- Denominator of `R_k`. -/
def rkDen (n k : ℕ) : ℕ := (n - 1) ^ n * (n - k).factorial * (n - 2) ^ ((n - 2) * k)

/-- `1 + y + y²/2 + y³/6 ≤ N/De` for `y = a/b`. -/
def expOK (a b N De : ℕ) : Bool :=
  decide ((6 * b ^ 3 + 6 * a * b ^ 2 + 3 * a ^ 2 * b + a ^ 3) * De ≤ 6 * b ^ 3 * N)

/-- The rule (9.1) for the sum `s = 2u`: `y = β s = n u / d³`. -/
def capOK (n N De u : ℕ) : Bool := expOK (n * u) ((n - 1) ^ 3) N De

/-- Doubling search for an upper end. -/
def capUp (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, hi => hi
  | f + 1, hi => if ok hi then capUp ok f (2 * hi) else hi

/-- Bisection. -/
def capBis (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if ok ((hi + lo) / 2) then capBis ok f ((hi + lo) / 2) hi else capBis ok f lo ((hi + lo) / 2))
    else lo

/-- The half-cap `c_k = z_k / 2`, found by search. -/
def capHalf (n D k : ℕ) : ℕ :=
  capBis (capOK n (rkNum n k D) (rkDen n k)) 200 0 (capUp (capOK n (rkNum n k D) (rkDen n k)) 200 1)

/-- The number of caps: `k = 1, …, min(20, n-1)`. -/
def numCaps (n : ℕ) : ℕ := min 20 (n - 1)

/-- The list `c_1, …, c_K`. -/
def capList (n D : ℕ) : List ℕ := (List.range (numCaps n)).map fun i => capHalf n D (i + 1)

/-- The claimed caps are valid: the rule (9.1) fails at `z_k + 2`. -/
def capsOK (n D : ℕ) (cl : List ℕ) : Bool :=
  (List.range (numCaps n)).all fun i =>
    !capOK n (rkNum n (i + 1) D) (rkDen n (i + 1)) (cl.getD i 0 + 1)

/-! ### The numbers `E_{n,k}²` -/

/-- The larger of two fractions (numerator, denominator). -/
def maxFrac (p q : ℕ × ℕ) : ℕ × ℕ := if p.1 * q.2 < q.1 * p.2 then q else p

/-- One pass for a fixed `i` (with `c1 = n - 2i`, `x = i (n - i)`, `nx = n x`) over the list of
the current maxima for `k = k_0, k_0 + 1, …`: the entry for `k` is replaced by the larger of
itself and `u_k² / (n x)^k`, where `u_k = [z^k] (1 + (n-i) z)^i (1 - i z)^{n-i}` is computed by
the recurrence `k u_k = -(k-1)(n-2i) u_{k-1} - (n+2-k) x u_{k-2}`.  Integers are represented as
differences of two natural numbers; the arguments are `k`, `u_{k-2}`, `u_{k-1}` and
`(n x)^{k-1}`. -/
def eFold (n c1 x nx : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _, _, _, _, _ => []
  | a :: as, k, up, un, vp, vn, den =>
    let A := (k - 1) * c1 * vn + (n + 2 - k) * x * un
    let B := (k - 1) * c1 * vp + (n + 2 - k) * x * up
    let wp := (A - B) / k
    let wn := (B - A) / k
    let den' := den * nx
    maxFrac a ((wp + wn) ^ 2, den') :: eFold n c1 x nx as (k + 1) vp vn wp wn den'

/-- `E_{n,k}²` for `k = 2, …, n` as fractions: the maximum over `1 ≤ i ≤ n/2`. -/
def normsL (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n / 2)).foldl
    (fun acc i => eFold n (n - 2 * (i + 1)) ((i + 1) * (n - (i + 1))) (n * ((i + 1) * (n - (i + 1))))
      acc 2 1 0 0 0 (n * ((i + 1) * (n - (i + 1)))))
    (List.replicate (n - 1) (0, 1))

/-- `E_{n,k}²` as a fraction. -/
def eFrac (n k : ℕ) : ℕ × ℕ := (normsL n).getD (k - 2) (0, 1)

/-! ### The numbers `S_{k,b}` -/

/-- From the rows `k` and `k - 1` of the table `T_{k,b} = S_{k,b} n(n-1)⋯(n-b+1)` (lists over
`b = b_0, b_0 + 1, …`) to the row `k + 1`, by the recurrence
`T_{k+1,b} = k (T_{k,b} + (n+1-b) T_{k-1,b-1}) - k b T_{k-1,b}`; `left` is `T_{k-1,b_0-1}`. -/
def sStep (n k : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _, _, _ => []
  | f + 1, b, rk, rk1, left =>
    (k * (rk.headD 0 + (n + 1 - b) * left) - k * b * rk1.headD 0) ::
      sStep n k f (b + 1) rk.tail rk1.tail (rk1.headD 0)

/-- The rows `(T_{k,b})_{1 ≤ b ≤ k/2}` for `k = k_0, k_0 + 1, …`. -/
def sRows (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, _, _ => []
  | f + 1, k, rk, rk1 =>
    rk :: sRows n f (k + 1) (sStep n k ((k + 1) / 2) 1 rk rk1 (if k = 1 then 1 else 0)) rk

/-! ### Orders 20 to 199 -/

/-- Horner's rule for `∑_b c_b g^{f-b} v^{b-1}` (the arguments are the partial sum and the power
of `v`). -/
def hornerGo (g v : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], A, _ => A
  | c :: cs, A, w => hornerGo g v cs (A * g + c * w) (w * v)

def midZip (n : ℕ) : List (List ℕ) → List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × List ℕ × ℕ × ℕ × ℕ)
  | row :: rows, e :: es, k, perm => (k, row, perm, e) :: midZip n rows es (k + 1) (perm * (n - k))
  | _, _, _, _ => []

/-- The data of degree `k = 5, …, n` that do not depend on the cell: `k`, the numbers
`S_{k,b} n(n-1)⋯(n-b+1)` for `1 ≤ b ≤ k/2`, the falling factorial `n(n-1)⋯(n-k+1)` and
`E_{n,k}²`. -/
def midData (n : ℕ) : List (ℕ × List ℕ × ℕ × ℕ × ℕ) :=
  midZip n ((sRows n n 1 [] []).drop 4) ((normsL n).drop 3) 5
    (n * (n - 1) * (n - 2) * (n - 3) * (n - 4))

/-- The bound for `|H_k|/r²` in ticks (the smaller of the two bounds of Corollary 6.4), for
`g = n M + d` and `y = d + V_+`. -/
def midTerm (n g y : ℕ) (r : ℕ × List ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if n ^ r.1 * y ^ (r.1 - 2)
      * (if r.1 % 2 = 1 then (n ^ (2 * (r.1 / 2) - 1) * r.2.2.1) ^ 2 * n
          else (n ^ (2 * (r.1 / 2) - 1) * r.2.2.1) ^ 2)
      < (if r.1 % 2 = 1 then (hornerGo (n * g) (n * y) r.2.1 0 1 * n ^ r.1) ^ 2 * g
          else (hornerGo (n * g) (n * y) r.2.1 0 1 * n ^ r.1) ^ 2)
  then root (n ^ r.1 * y ^ (r.1 - 2) * r.2.2.2.1) (r.2.2.2.2 * (n - 1) ^ (2 * (r.1 - 2)))
  else root ((if r.1 % 2 = 1 then (hornerGo (n * g) (n * y) r.2.1 0 1 * n ^ r.1) ^ 2 * g
          else (hornerGo (n * g) (n * y) r.2.1 0 1 * n ^ r.1) ^ 2) * r.2.2.2.1)
        ((if r.1 % 2 = 1 then (n ^ (2 * (r.1 / 2) - 1) * r.2.2.1) ^ 2 * n
          else (n ^ (2 * (r.1 / 2) - 1) * r.2.2.1) ^ 2) * r.2.2.2.2 * (n - 1) ^ (2 * (r.1 - 2)))

/-- The bound `M/2` for the half-cost of a line in the cell `[lo, hi]`. -/
def lineCap (n K : ℕ) (c : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  (List.range K).foldl (fun acc i => min acc (((n - 1) * c (i + 1) - i * lo) / (n - (i + 1)))) hi

/-- The lower bound for the surplus, rounded down to ticks; `x = d + V_-`, `g = n M + d`. -/
def midBase (n : ℕ) (tau : ℚ) (x g : ℕ) : ℤ :=
  ⌊(a2Q n / 2 - (tau - 1) * ((n : ℚ) - 1) ^ 2 / x - 2 * a3Q n / (3 * n)
      + a4Q n * ((x : ℚ) / (8 * ((n : ℚ) - 1) ^ 2) - 5 * g / (4 * n * ((n : ℚ) - 1) ^ 2)))
    * (TICK : ℚ)⌋

/-- The numbers `g = n M + d` of the cell of half-costs `lo ≤ H ≤ hi`. -/
def midG (n K : ℕ) (c : ℕ → ℕ) (lo hi : ℕ) : ℕ := n * (2 * lineCap n K c lo hi) + (n - 1)

/-- Surplus (rounded down) and tail (rounded up) of the cell of half-costs `lo ≤ H ≤ hi`. -/
def midVals (n : ℕ) (tau : ℚ) (K : ℕ) (c : ℕ → ℕ) (data : List (ℕ × List ℕ × ℕ × ℕ × ℕ))
    (lo hi : ℕ) : ℤ × ℕ :=
  (midBase n tau (n - 1 + 2 * lo) (midG n K c lo hi),
    (data.map (midTerm n (midG n K c lo hi) (n - 1 + 2 * hi))).sum)

def midOK (n : ℕ) (tau : ℚ) (K : ℕ) (c : ℕ → ℕ) (data : List (ℕ × List ℕ × ℕ × ℕ × ℕ))
    (lo hi : ℕ) : Bool :=
  decide (((midVals n tau K c data lo hi).2 : ℤ) < (midVals n tau K c data lo hi).1)

/-- The check at order `n` from `τ` and the list `cl` of the half-caps. -/
def midOrderOK (n D : ℕ) (cl : List ℕ) : Bool :=
  capsOK n D cl && decide (1 < tauQ n D) &&
    visit (midOK n (tauQ n D) (numCaps n) (fun k => cl.getD (k - 1) 0) (midData n)) 64 1
      (hmax n (numCaps n) (fun k => cl.getD (k - 1) 0))

/-- The check at an order `20 ≤ n ≤ 199`. -/
def checkMid (n : ℕ) : Bool := midOrderOK n (der n) (capList n (der n))

end Cells
end Structural
end Minc24
