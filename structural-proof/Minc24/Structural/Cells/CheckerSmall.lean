/-
The exact computation for the orders `12 ≤ n ≤ 19` (Section 9 of the paper): definitions of the
checker for the profile cells.  This file contains only computable definitions; soundness is
proved in the other files of `Minc24/Structural/Cells/`.  The checker works with half-costs
(`H = V/2`, `c_k = z_k/2`).
-/
import Minc24.Structural.Cells.Checker

namespace Minc24
namespace Structural
namespace Cells

open Minc24.Finite (der tauQ hmax visit a2Q a3Q a4Q)

/-! ### Orders 12 to 19: profiles -/

/-- All nonincreasing lists of length `m` with entries at most `v` such that, added to `V`, the
sum of the first `j` entries is at most the `j`-th element of `caps` (as long as there is one).
The lists of half-costs of the profiles of the paper are `enum n c_1 0 [c_1, …, c_{n-1}]`. -/
def enum : ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _, _ => [[]]
  | m + 1, v, V, caps =>
    (match caps with
      | [] => List.range (v + 1)
      | c :: _ => if V ≤ c then List.range (min v (c - V) + 1) else []).flatMap fun w =>
        (enum m w (V + w) caps.tail).map (w :: ·)

/-- `√θ` in ticks, rounded up, for a line of half-cost `h` in a matrix of half-cost `H`:
`θ = (q + 2h)/(d + 2H)`. -/
def thetaT (n H h : ℕ) : ℕ := root (n * (2 * h) + (n - 1)) (n * (n - 1 + 2 * H))

/-- `∑_{h=0}^{n} (n!/h!) w_h X^h`, where `w_0 = 1`, `w_h = (h-1) t^h` are the coefficients of
`f(t z) = ∑ w_h z^h / h!`; by Horner's rule from the top (the arguments are `h`, `n!/h!` and the
partial sum).  With `X = 1` this is the sum of the coefficients. -/
def packW (t X : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, fac, acc => fac + X * acc
  | h + 1, fac, acc => packW t X h (fac * (h + 1)) (fac * (h * t ^ (h + 1)) + X * acc)

/-- The packed factors for the half-costs `h = 0, …, H`. -/
def wTab (n H X : ℕ) : List ℕ := (List.range (H + 1)).map fun h => packW (thetaT n H h) X n 1 0

/-- The product of the packed factors of a profile, truncated to the degrees `≤ n`
(`XM = X^{n+1}`). -/
def prodP (tab : List ℕ) (XM : ℕ) (p : List ℕ) : ℕ := p.foldr (fun h acc => tab.getD h 0 * acc % XM) 1

/-- The product of the sums of the coefficients of the factors (`tab1 = wTab n H 1`): a bound
for every coefficient of the product. -/
def prodS (tab1 : List ℕ) (p : List ℕ) : ℕ := p.foldr (fun h acc => tab1.getD h 0 * acc) 1

/-- The digits `0, …, m - 1` of `N` in base `X`. -/
def digitsOf (N X m : ℕ) : List ℕ := (List.range m).map fun k => N / X ^ k % X

/-- The largest first entry of a profile. -/
def maxHead (P : List (List ℕ)) : ℕ := P.foldl (fun acc p => max acc (p.headD 0)) 0

/-- The base `X = 2^B` used for the cell (`tab1 = wTab n H 1`). -/
def baseX (n : ℕ) (tab1 : List ℕ) (P : List (List ℕ)) : ℕ :=
  2 ^ (n * (Nat.log2 (tab1.getD (maxHead P) 0) + 1))

/-- The coefficients of every product stay below the base. -/
def packOK (tab1 : List ℕ) (X : ℕ) (P : List (List ℕ)) : Bool :=
  P.all fun p => decide (prodS tab1 p < X)

/-- Pointwise maximum over the profiles `p` of the cell of the coefficients of degree `0, …, n`
of the products `∏_l ∑_h (n!/h!) w_h(t_l) z^h` (`tab = wTab n H X`, `XM = X^{n+1}`). -/
def valsC (n : ℕ) (tab : List ℕ) (X XM : ℕ) (P : List (List ℕ)) : List ℕ :=
  P.foldl (fun acc p => List.zipWith max acc (digitsOf (prodP tab XM p) X (n + 1)))
    (List.replicate (n + 1) 0)

/-- From the coefficient `C` of degree `k` of the product of the `n` scaled factors to
`10^{12k} k! [z^k] ∏_l f(√θ_l z)`. -/
def valOf (n k C : ℕ) : ℕ := C * k.factorial / n.factorial ^ n

/-- `s_2`: the largest sum of squares of the costs. -/
def s2Of (P : List (List ℕ)) : ℕ := P.foldl (fun acc p => max acc (p.map fun h => (2 * h) ^ 2).sum) 0

/-- `a_k = n^k / (n(n-1)⋯(n-k+1))`. -/
def aQ (n k : ℕ) : ℚ := (n : ℚ) ^ k / (n.descFactorial k : ℚ)

/-- The lower bound of Lemma 5.3(b) for the surplus; `V` is the cost and `s` is `s_2`. -/
def smallBudget (n : ℕ) (tau : ℚ) (V s : ℕ) : ℚ :=
  a2Q n / 2
    + (1 - tau
        + 2 * a3Q n * ((3 - (n : ℚ) + (3 * (V : ℚ) - 2) / n) / ((n : ℚ) - 1) ^ 3) / 3
        + a4Q n * ((((n : ℚ) - 1 + V) / ((n : ℚ) - 1) ^ 2) ^ 2 / 8
            - 5 * (((n : ℚ) * (((n : ℚ) - 1) / n) ^ 2 + 2 * (((n : ℚ) - 1) / n) * V + s)
                / ((n : ℚ) - 1) ^ 4) / 4
            + 3 * (((n : ℚ) + V - 4 + (6 * ((n : ℚ) + V) - 3) / (n : ℚ) ^ 2) / ((n : ℚ) - 1) ^ 4) / 2))
      / (((n : ℚ) - 1 + V) / ((n : ℚ) - 1) ^ 2)

/-- `√y` rounded up to a tick, for a rational `y ≥ 0`. -/
def rootQ (y : ℚ) : ℕ := root y.num.toNat y.den

/-- The square of the bound of Proposition 6.3 for `|H_k| / r^k`; `val` is
`10^{12k} k! [z^k] ∏_l f(√θ_l z)` and `e` is `E_{n,k}²`. -/
def plainY (n k val : ℕ) (e : ℕ × ℕ) : ℚ :=
  min ((n : ℚ) ^ k) ((aQ n k * ((val : ℚ) / (TICK : ℚ) ^ k)) ^ 2) * ((e.1 : ℚ) / (e.2 : ℚ))

/-! #### The bound of Section 8 -/

/-- Binomial coefficients (equal to `Nat.choose`). -/
def chooseF (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- `H*_k` (computable form of `Hstar`). -/
def hstarQ (h : ℚ) (N k : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun m =>
    (chooseF (N + m - 1) m : ℚ) * h ^ m * (1 - (N : ℚ) * h) ^ (k - m)).sum

/-- `g_{a,t}` (computable form of `gJ`). -/
def gJQ (n a t : ℕ) : ℚ :=
  ((List.range' t (a + 1 - t)).map fun l =>
    ((a - l).factorial : ℚ) * (-1 / (n : ℚ)) ^ (a - l) * (chooseF (a - t) (l - t) : ℚ)
      * (chooseF (n - l - t) (a - l) : ℚ)).sum

/-- Computable form of `Lterm`. -/
def LtermQ (n i j t : ℕ) : ℚ :=
  aQ n (i + j) / (chooseF (i + j) i : ℚ) * gJQ n i t * gJQ n j t
    * (chooseF (n - i - t) (j - t) : ℚ) * (chooseF (n - j - t) (i - t) : ℚ)

/-- `L_{ij}` for `i = ⌊k/2⌋`, `j = k - i`: the maximum over `0 ≤ t ≤ i`. -/
def splitQ (n k : ℕ) : ℚ :=
  ((List.range (k / 2 + 1)).map fun t => LtermQ n (k / 2) (k - k / 2) t).foldl max 0

/-- The square of the bound of Proposition 8.1 for `|H_k| / r^k`. -/
def splitY (n k : ℕ) (h : ℚ) (N : ℕ) : ℚ :=
  splitQ n k ^ 2 * (hstarQ h N (k / 2) * hstarQ h N (k - k / 2))

/-- The number `O` of Lemma 8.3 for a list of profiles (half-costs) and `M_0 = 2 m`. -/
def opOf (P : List (List ℕ)) (m : ℕ) : ℕ :=
  P.foldl (fun acc p =>
    (List.range (2 * m / 6 + 1)).foldl (fun acc b =>
      max acc ((2 * m + 1 - 3 * b) + 2 * (p.take (2 * m + 1 - 3 * b)).sum + b * (2 * m + 1))) acc) 0

/-- The conditions under which the bound of Section 8 may be used in a cell with the list `P` of
profiles, with the parameters `h`, `N`. -/
def extraOK (n H : ℕ) (P : List (List ℕ)) (h : ℚ) (N : ℕ) : Bool :=
  decide (2 * maxHead P ≤ 6) && decide (2 * maxHead P + 1 ≤ n) &&
    decide ((opOf P (maxHead P) : ℚ) ≤ h * ((n : ℚ) - 1 + 2 * H)) &&
    decide (0 < h) && decide ((N : ℚ) * h ≤ 1) && decide (1 < ((N : ℚ) + 1) * h)

/-- The square of the bound for `|H_k| / r^k`.  `sp` is `none`, or `some (h, N)` if the bound of
Section 8 is used. -/
def smallY (n k : ℕ) (C : ℕ) (e : ℕ × ℕ) (sp : Option (ℚ × ℕ)) : ℚ :=
  match sp with
  | none => plainY n k (valOf n k C) e
  | some hN => min (plainY n k (valOf n k C) e) (splitY n k hN.1 hN.2)

/-- The sum over `k = 5, …, n` of the bounds for `|H_k|/r²`, in ticks; `u = r²`, `vals` is the
list `valsC` and `es` is the list `normsL n`. -/
def smallTail (n : ℕ) (u : ℚ) (vals : List ℕ) (es : List (ℕ × ℕ)) (sp : Option (ℚ × ℕ)) : ℕ :=
  ((List.range' 5 (n - 4)).map fun k =>
    rootQ (smallY n k (vals.getD k 0) (es.getD (k - 2) (0, 1)) sp * u ^ (k - 2))).sum

/-- The special cells: from the half-cost `H_0` on, the bound of Section 8 with `h`, `N`. -/
def SPECIAL (n : ℕ) : Option (ℕ × ℚ × ℕ) :=
  if n = 12 then some (11, 3 / 4, 1)
  else if n = 13 then some (14, 3 / 4, 1)
  else if n = 17 then some (32, 1 / 3, 3)
  else none

/-- The parameters of the bound of Section 8 for the cell `H`, if it is used there. -/
def spOf (special : Option (ℕ × ℚ × ℕ)) (H : ℕ) : Option (ℚ × ℕ) :=
  match special with
  | none => none
  | some s => if s.1 ≤ H then some s.2 else none

/-- Surplus (rounded down) and tail (rounded up) of the cell with the list `P` of profiles of
half-cost `H`; `X` is the base and `tab = wTab n H X`. -/
def smallVals (n : ℕ) (tau : ℚ) (es : List (ℕ × ℕ)) (H : ℕ) (P : List (List ℕ))
    (sp : Option (ℚ × ℕ)) (X : ℕ) (tab : List ℕ) : ℤ × ℕ :=
  (⌊smallBudget n tau (2 * H) (s2Of P) * (TICK : ℚ)⌋,
    smallTail n (((n : ℚ) - 1 + 2 * H) / ((n : ℚ) - 1) ^ 2) (valsC n tab X (X ^ (n + 1)) P) es sp)

/-- The check of a cell, given `tab1 = wTab n H 1`. -/
def smallOK1 (n : ℕ) (tau : ℚ) (es : List (ℕ × ℕ)) (H : ℕ) (P : List (List ℕ))
    (sp : Option (ℚ × ℕ)) (tab1 : List ℕ) : Bool :=
  (match sp with
    | none => true
    | some hN => extraOK n H P hN.1 hN.2) && packOK tab1 (baseX n tab1 P) P &&
  decide (((smallVals n tau es H P sp (baseX n tab1 P) (wTab n H (baseX n tab1 P))).2 : ℤ)
    < (smallVals n tau es H P sp (baseX n tab1 P) (wTab n H (baseX n tab1 P))).1)

/-- The check of the cell with the list `P` of profiles of half-cost `H`. -/
def smallOK (n : ℕ) (tau : ℚ) (es : List (ℕ × ℕ)) (H : ℕ) (P : List (List ℕ))
    (sp : Option (ℚ × ℕ)) : Bool := smallOK1 n tau es H P sp (wTab n H 1)

/-- All profiles (lists of half-costs, including the zero list). -/
def profiles (n : ℕ) (cl : List ℕ) : List (List ℕ) := enum n (cl.headD 0) 0 cl

/-- The profiles of half-cost `H`. -/
def cellOf (profs : List (List ℕ)) (H : ℕ) : List (List ℕ) := profs.filter fun p => p.sum == H

/-- The check of all cells `1 ≤ H ≤ hm`. -/
def smallCellsOK (n : ℕ) (tau : ℚ) (es : List (ℕ × ℕ)) (profs : List (List ℕ))
    (special : Option (ℕ × ℚ × ℕ)) (hm : ℕ) : Bool :=
  (List.range hm).all fun i =>
    smallOK n tau es (i + 1) (cellOf profs (i + 1)) (spOf special (i + 1))

def smallOrderOK (n D : ℕ) (cl : List ℕ) (special : Option (ℕ × ℚ × ℕ)) : Bool :=
  capsOK n D cl && decide (1 < tauQ n D) &&
    smallCellsOK n (tauQ n D) (normsL n) (profiles n cl) special
      (hmax n (numCaps n) (fun k => cl.getD (k - 1) 0))

/-- The check at an order `12 ≤ n ≤ 19` without the bound of Section 8. -/
def checkSmall (n : ℕ) : Bool := smallOrderOK n (der n) (capList n (der n)) none

/-- The check at the orders `12`, `13`, `17`. -/
def checkSpecial (n : ℕ) : Bool := smallOrderOK n (der n) (capList n (der n)) (SPECIAL n)

end Cells
end Structural
end Minc24
