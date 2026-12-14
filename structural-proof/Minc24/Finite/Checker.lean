/-
The band checker that is used for the orders 9, 10 and 11 (it is sound for every order
`9 ≤ n ≤ 624`): definitions.  This file contains only computable definitions; soundness is
proved in the other files of `Minc24/Finite/`.
-/
import Minc24.Defs

namespace Minc24
namespace Finite

/-- The grid `10^10` on which the tail coefficients are rounded. -/
def GRID : ℕ := 10 ^ 10

/-! ### Per-order data -/

/-- `(D_m, D_{m+1})`, by the recurrence `D_{m+2} = (m+1)(D_m + D_{m+1})`. -/
def derPair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => let p := derPair m; (p.2, (m + 1) * (p.1 + p.2))

/-- The derangement number `D_n`, computed iteratively. -/
def der (n : ℕ) : ℕ := (derPair n).1

/-- `capTop` with the derangement number passed as an argument. -/
def capTopD (n k D : ℕ) : ℚ :=
  if n ≤ 80 then
    let v : ℚ := (D : ℚ) / ((n : ℚ) - 1) ^ n
        * (((n - k : ℕ) : ℚ) ^ (n - k) / (n - k).factorial)
        / ((((n : ℚ) - 2) / ((n : ℚ) - 1)) ^ ((n - 2) * k)) - 1
    v - v ^ 2 / 2 + v ^ 3 / 3
  else
    1 / (2 * ((n : ℚ) - 1)) + 3 / ((n + 1).factorial : ℚ)
      + (((k : ℚ) - 1) * ((k : ℚ) - 2)) / (4 * ((n : ℚ) - k) * ((n : ℚ) - k + 1))

/-- `cap` with the derangement number passed as an argument. -/
def capD (n D k : ℕ) : ℕ := ⌊capTopD n k D * ((n : ℚ) - 1) ^ 3 / n⌋₊

/-- The number of caps used: `k = 1, …, min(n-1, 2⌊√n⌋+3)`. -/
def numCaps (n : ℕ) : ℕ := min (n - 1) (2 * Nat.sqrt n + 3)

/-- `τ = D n^n / (d^n n!)` as a rational. -/
def tauQ (n D : ℕ) : ℚ := (D : ℚ) * (n : ℚ) ^ n / (((n : ℚ) - 1) ^ n * n.factorial)

/-- `⌈N/D⌉` for natural numbers. -/
def ceilDiv (N D : ℕ) : ℕ := (N + D - 1) / D

/-- The common denominator `(n-1)(n-2)(n-3) l! (l+2)(l+1)` of the three coefficients. -/
def coefDen (n l fac : ℕ) : ℕ := (n - 1) * (n - 2) * (n - 3) * fac * ((l + 2) * (l + 1))

def coefA (n : ℕ) (a : ℤ) : ℤ := a * ((n : ℤ) - 2) * ((n : ℤ) - 3)
def coefB (n l : ℕ) (b : ℤ) : ℤ := b * (n : ℤ) * ((n : ℤ) - 3) * (l : ℤ)
def coefC (n l : ℕ) (c : ℤ) : ℤ := c * (n : ℤ) ^ 2 * (l : ℤ) * ((l : ℤ) - 1)

/-- The three rounded-up coefficients (of `e^{l-2}·e²`, `e^{l-2}·q`, `e^{l-2}·u`) on the grid,
from `a = r_l` (`i = 0`), `b = r_{l-1}` (`i = 1`), `c = r_{l-2}` (`i = 2`) and `fac = l!`. -/
def coefOut (n l : ℕ) (a b c : ℤ) (fac : ℕ) : ℕ × ℕ × ℕ :=
  (ceilDiv (GRID * n * (coefA n a - 2 * coefB n l b + 2 * coefC n l c).toNat) (coefDen n l fac),
   ceilDiv (GRID * n * (4 * coefB n l b - 6 * coefC n l c).toNat) (coefDen n l fac),
   ceilDiv (GRID * n * (coefC n l c).toNat) (coefDen n l fac))

/-- A single pass over `l`, carrying the values of the recurrence of `rr` and `l!`. -/
def coefLoop (n : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _, _, _, _, _, _, _ => []
  | f + 1, l, a0, a1, b0, b1, c0, c1, fac =>
    coefOut n l a0 b0 c0 fac ::
      coefLoop n f (l + 1)
        a1 (2 * ((l : ℤ) + 2) * a1 + ((n : ℤ) - ((l : ℤ) + 2)) * ((l : ℤ) + 1) * a0)
        b1 ((2 * ((l : ℤ) + 1) + 1) * b1 + ((n : ℤ) - 1 - ((l : ℤ) + 1)) * (l : ℤ) * b0)
        c1 ((2 * (l : ℤ) + 2) * c1 + ((n : ℤ) - 2 - (l : ℤ)) * ((l : ℤ) - 1) * c0)
        (fac * (l + 1))

/-- The coefficient triples for `l = 3, …, n - 2`. -/
def coefTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  coefLoop n (n - 4) 3 (rr n 0 3) (rr n 0 4) (rr n 1 2) (rr n 1 3) (rr n 2 1) (rr n 2 2) 6

/-- The coefficient triple at `l` (specification of `coefLoop`). -/
def coefAt (n l : ℕ) : ℕ × ℕ × ℕ :=
  coefOut n l (rr n 0 l) (rr n 1 (l - 1)) (rr n 2 (l - 2)) l.factorial

/-- Rounded-up coefficients of the three polynomials in the tail bound; index `t = l - 3`. -/
def coefP (n t : ℕ) : ℕ := (coefAt n (3 + t)).1
def coefQ (n t : ℕ) : ℕ := (coefAt n (3 + t)).2.1
def coefS (n t : ℕ) : ℕ := (coefAt n (3 + t)).2.2

/-- The coefficient list for `l = 3, …, n - 2`. -/
def coefList (f : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range (n - 4)).map f

/-- `H_max`: the least of the bounds `C_k + (n-k)⌊C_k/k⌋`. -/
def hmax (n K : ℕ) (c : ℕ → ℕ) : ℕ :=
  (List.range K).foldl (fun acc i => min acc (c (i + 1) + (n - (i + 1)) * (c (i + 1) / (i + 1))))
    (c 1 + (n - 1) * (c 1 / 1))

/-! ### The operator bound from the integer recursion -/

/-- `Nat.sqrt m`, computed from a guess `g` (fast when `g - 2 ≤ √m ≤ g`). -/
def sqrtG (m g : ℕ) : ℕ :=
  if g * g ≤ m then (if m < (g + 1) * (g + 1) then g else Nat.sqrt m)
  else if (g - 1) * (g - 1) ≤ m then g - 1
  else if (g - 2) * (g - 2) ≤ m then g - 2
  else Nat.sqrt m

/-- One pass of the recursion over the list `C_{j+1}, C_{j+2}, …` of caps, from
`s = recS z j`; `g` is a guess for the next square root. -/
def passesL (hi z : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | cj :: rest, j, s, g =>
    let r := sqrtG (z - 2 * s) g
    if (j + 1) + 2 * min hi cj < s + 1 + r then true else passesL hi z rest (j + 1) (s + 1 + r) r

/-- Does the recursion with parameter `z` exceed one of the ceilings `j + 2 min(hi, C_j)`?
(`cl` is the list `C_1, …, C_K`.) -/
def passes (cl : List ℕ) (hi z : ℕ) : Bool := passesL hi z cl 0 0 (Nat.sqrt z)

/-- Bisection for a passing `z` (the candidates are `A, …, b`). -/
def searchZ (cl : List ℕ) (hi : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | f + 1, A, b =>
    if A < b then
      let z := (A + b - 1) / 2
      if passes cl hi z then searchZ cl hi f A z else searchZ cl hi f (z + 1) b
    else b

def heavyZ (cl : List ℕ) (hi : ℕ) : ℕ := searchZ cl hi 100 0 ((2 * min hi (cl.getD 0 0) + 1) ^ 2)

/-- `√z` rounded up to a multiple of `10^-5`. -/
def zeta (z : ℕ) : ℚ := ((1 + Nat.sqrt (10 ^ 10 * z) : ℕ) : ℚ) / 10 ^ 5

/-! ### The weighted bound -/

/-- `max(0, ⌈(lo - C_k)/(n-k)⌉)`. -/
def flo (n lo : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℕ := (lo - c k + (n - k - 1)) / (n - k)

/-- The least of `hi` and `C_k - (k-j)·flo_k` over `j ≤ k ≤ K`. -/
def capBound (n lo hi K : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  (List.range (K + 1 - j)).foldl (fun acc i => min acc (c (j + i) - i * flo n lo c (j + i))) hi

/-- The prefix bounds `V_j`. -/
def Vrec (n lo hi K : ℕ) (c : ℕ → ℕ) (refined : Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let prev := Vrec n lo hi K c refined j
    let b := capBound n lo hi K c (j + 1)
    let b := if 1 ≤ j then min b (prev + prev / j) else b
    if refined then min b (j + 2) else b

/-- One term of the weighted bound with `w = g/4`. -/
def wTerm (n : ℕ) (V : ℕ → ℕ) (g v l : ℕ) : ℚ :=
  (((2 * v + 1 - 2 * l) * g + 4 * (V (min n (2 * v + 1 - 3 * l)) + l * V 1) : ℕ) : ℚ)
    / ((g + 4 * v : ℕ) : ℚ)

def wMax (n : ℕ) (V : ℕ → ℕ) (g : ℕ) : ℚ :=
  ((List.range (V 1 + 1)).flatMap fun v =>
    (List.range (v / 3 + 1)).map fun l => wTerm n V g v l).foldl max 0

def weightedW (n : ℕ) (V : ℕ → ℕ) : ℚ :=
  min (wMax n V 4) (min (wMax n V 5) (min (wMax n V 6) (min (wMax n V 7) (wMax n V 8))))

def monoOK (n : ℕ) (V : ℕ → ℕ) : Bool := (List.range n).all fun j => decide (V j ≤ V (j + 1))

/-! ### Floor and tail -/

/-- An upper bound for `(3+√17)/2`. -/
def WSTAR : ℚ := 35617 / 10000

def uQ (n : ℕ) (H : ℚ) : ℚ := (((n : ℚ) - 1) + 2 * H) / ((n : ℚ) - 1) ^ 2

def M3Q (n : ℕ) (H : ℚ) : ℚ :=
  (-((n : ℚ) - 1) * (1 - 2 / (n : ℚ)) + 6 * H / n) / ((n : ℚ) - 1) ^ 3

def M4Q (n : ℕ) (H : ℚ) : ℚ :=
  ((n : ℚ) * (((n : ℚ) - 1) / n) ^ 4 + ((n : ℚ) - 1) / (n : ℚ) ^ 3 + 2 * H) / ((n : ℚ) - 1) ^ 4

def a2Q (n : ℕ) : ℚ := (n : ℚ) / ((n : ℚ) - 1)
def a3Q (n : ℕ) : ℚ := (n : ℚ) ^ 2 / (((n : ℚ) - 1) * ((n : ℚ) - 2))
def a4Q (n : ℕ) : ℚ := (n : ℚ) ^ 3 / (((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3))

def FfloorQ (n : ℕ) (tau H q : ℚ) : ℚ :=
  a2Q n / 2 - (tau - 1) / uQ n H + 2 * a3Q n * M3Q n H / (3 * uQ n H)
    + a4Q n * (uQ n H / 8 - 5 * q / 4 + 3 * M4Q n H / (2 * uQ n H))

/-- `q` for `H` and a bound `sq` for the sum of the squared half-costs of a side. -/
def qQ (n : ℕ) (H sq : ℚ) : ℚ :=
  ((n : ℚ) * (((n : ℚ) - 1) / n) ^ 2 + 4 * (((n : ℚ) - 1) / n) * H + 4 * sq)
    / (((n : ℚ) - 1) ^ 2 * (((n : ℚ) - 1) + 2 * H))

/-- Horner's rule on the grid, rounding up after every multiplication by `e = a/b`. -/
def hornerN (L : List ℕ) (a b : ℕ) : ℕ := L.foldr (fun v y => ((y + v) * a + b - 1) / b) 0

def hornerQ (L : List ℕ) (e : ℚ) : ℚ := (hornerN L e.num.toNat e.den : ℚ) / (GRID : ℚ)

/-! ### Bands -/

/-- The refinement for `n = 10`, `lo ≥ 4`. -/
def refinedB (n K : ℕ) (c : ℕ → ℕ) (lo : ℕ) : Bool :=
  n == 10 && decide (4 ≤ lo) && decide (2 ≤ K) && c 1 == 3 && c 2 == 3

/-- The bound for the sum of the squared half-costs of a side. -/
def sqB (n K : ℕ) (c : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  if refinedB n K c lo then hi + 2 else min hi (c 1) * hi

/-- The bound for `‖Δ‖` (valid when `passes cl hi (heavyZ cl hi)`). -/
def WD (n K : ℕ) (c : ℕ → ℕ) (cl : List ℕ) (lo hi : ℕ) : ℚ :=
  let W0 := zeta (heavyZ cl hi)
  let V := Vrec n lo hi K c (refinedB n K c lo)
  let W1 := if n ≤ 41 && monoOK n V then min W0 (weightedW n V) else W0
  if refinedB n K c lo then min W1 WSTAR else W1

def tailUB (Pl Ql Sl : List ℕ) (e q u : ℚ) : ℚ :=
  hornerQ Pl e * e ^ 2 + hornerQ Ql e * q + hornerQ Sl e * u

/-- Rounded floor, rounded loss and `e` for the band `lo ≤ H ≤ hi`. -/
def bandVals (n : ℕ) (tau : ℚ) (K : ℕ) (c : ℕ → ℕ) (cl : List ℕ) (Pl Ql Sl : List ℕ)
    (lo hi : ℕ) : ℤ × ℤ × ℚ :=
  let q := qQ n hi (sqB n K c lo hi)
  let e := WD n K c cl lo hi / ((n : ℚ) - 1)
  (⌊FfloorQ n tau lo q * (GRID : ℚ)⌋, ⌈tailUB Pl Ql Sl e q (uQ n hi) * (GRID : ℚ)⌉, e)

def bandOK (n : ℕ) (tau : ℚ) (K : ℕ) (c : ℕ → ℕ) (cl : List ℕ) (Pl Ql Sl : List ℕ)
    (lo hi : ℕ) : Bool :=
  passes cl hi (heavyZ cl hi) &&
    (let fr := bandVals n tau K c cl Pl Ql Sl lo hi
     decide (fr.1 - fr.2.1 > ((GRID / (3 * n) : ℕ) : ℤ)) || (lo == hi && decide (fr.1 > fr.2.1)))

/-- Bisection of the band `lo ≤ H ≤ hi`. -/
def visit (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => ok lo hi
  | f + 1, lo, hi =>
    if ok lo hi then true
    else if lo = hi then false
    else visit ok f lo ((lo + hi) / 2) && visit ok f ((lo + hi) / 2 + 1) hi

/-- The check at order `n`, from `τ`, the list `cl` of the caps `C_1, …, C_K` and the three
coefficient lists. -/
def orderOK (n : ℕ) (tau : ℚ) (K : ℕ) (cl : List ℕ) (Pl Ql Sl : List ℕ) : Bool :=
  let c : ℕ → ℕ := fun k => cl.getD (k - 1) 0
  decide (1 < tau) && visit (bandOK n tau K c cl Pl Ql Sl) 64 1 (hmax n K c)

/-- The certificate check at order `n`. -/
def checkOrder (n : ℕ) : Bool :=
  let T := coefTriples n
  orderOK n (tauQ n (der n)) (numCaps n) ((List.range' 1 (numCaps n)).map (capD n (der n)))
    (T.map fun x => x.1) (T.map fun x => x.2.1) (T.map fun x => x.2.2)

/-- The certificate check at the orders `lo, …, lo + len - 1`. -/
def checkRange (lo len : ℕ) : Bool := (List.range len).all fun i => checkOrder (lo + i)

end Finite
end Minc24
