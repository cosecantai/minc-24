/-
Shared definitions and interface statements for the structural proof
(expansion about `J/n`, polarization constant of the elementary symmetric polynomials,
three-step contraction for `n ≥ 200`, cells for `12 ≤ n ≤ 199`).

Conventions.  `rowCost`, `colCost`, `cost` (from `Minc24/Defs.lean`) are HALF-costs: the cost of
a line in the paper is `2 * rowCost U i`, and the total cost is `V = 2 * cost U`.
`uOf n (cost U) = (d + V)/d² = r²`, `tupleSum k B = k! σ_k(B)`, `aCoef n k = a_k`,
`vdw m = δ_m`, `gur m = G(m)`, `tau n = τ`.
-/
import Minc24.Defs

open Finset Matrix

namespace Minc24
namespace Structural

/-! ## Scalars -/

/-- `β = n/(2d³)`. -/
noncomputable def betaR (n : ℕ) : ℝ := (n : ℝ) / (2 * ((n : ℝ) - 1) ^ 3)

/-- `R_k = T/(δ_{n-k} G(d)^k)` with `T = D_n/d^n`. -/
noncomputable def Rk (n k : ℕ) : ℝ :=
  (numDerangements n : ℝ) / ((n : ℝ) - 1) ^ n / (vdw (n - k) * gur (n - 1) ^ k)

/-- `‖M‖_F²`. -/
def frob2 {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- `C_3` of Lemma 5.3(b), as a function of the total cost `V`. -/
noncomputable def C3 (n : ℕ) (V : ℝ) : ℝ :=
  (-(n : ℝ) + 3 + (3 * V - 2) / n) / ((n : ℝ) - 1) ^ 3

/-- `C_4` of Lemma 5.3(b). -/
noncomputable def C4 (n : ℕ) (V : ℝ) : ℝ :=
  ((n : ℝ) + V - 4 + (6 * ((n : ℝ) + V) - 3) / (n : ℝ) ^ 2) / ((n : ℝ) - 1) ^ 4

/-- `L = (n q² + 2 q V + s₂)/d⁴` of Lemma 5.3(b), with `q = d/n`. -/
noncomputable def Lq (n : ℕ) (V s2 : ℝ) : ℝ :=
  ((n : ℝ) * (((n : ℝ) - 1) / n) ^ 2 + 2 * (((n : ℝ) - 1) / n) * V + s2) / ((n : ℝ) - 1) ^ 4

/-! ## Elementary symmetric polynomials on centered vectors -/

/-- The elementary symmetric polynomial `e_k(x)`. -/
def esym {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, x j

/-- `E` is an upper bound for `|e_k|` on the centered unit vectors of `ℝ^n`. -/
def CenteredBound (n k : ℕ) (E : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, ∑ j, x j = 0 → ∑ j, x j ^ 2 = 1 → |esym k x| ≤ E

/-- The polarization `ẽ_k(x¹,…,x^k) = (1/k!) ∑ x¹_{j_1} ⋯ x^k_{j_k}` over `k`-tuples of distinct
indices. -/
noncomputable def polar {n k : ℕ} (X : Fin k → Fin n → ℝ) : ℝ :=
  (∑ j : Fin k ↪ Fin n, ∏ t, X t (j t)) / k.factorial

/-- `[z^k] (1 + (n-i) z)^i (1 - i z)^(n-i)`. -/
def twoCoef (n i k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    ((i.choose j : ℤ) * ((n : ℤ) - i) ^ j) * (((n - i).choose (k - j) : ℤ) * (-(i : ℤ)) ^ (k - j))

/-! ## The coefficients of `∏ f(t_i z)`, `f(t) = 1 + ∑_{h ≥ 2} (h-1) t^h / h!` -/

/-- Multiplication of an exponential generating function by `f(t z)`:
`c_k ↦ c_k + ∑_{h=2}^{k} C(k,h) (h-1) t^h c_{k-h}`. -/
def fstep {R : Type*} [CommRing R] (t : R) (c : ℕ → R) : ℕ → R :=
  fun k => c k + ∑ h ∈ Finset.Icc 2 k, (k.choose h : R) * ((h - 1 : ℕ) : R) * t ^ h * c (k - h)

/-- `fcoef ts k = k! [z^k] ∏_{t ∈ ts} f(t z)`. -/
def fcoef {R : Type*} [CommRing R] (ts : List R) : ℕ → R :=
  ts.foldr fstep (fun k => if k = 0 then 1 else 0)

/-- `Spart b k = S_{k,b}`: the sum of `∏ (h-1)` over the partitions of a `k`-set into `b` classes
of sizes `h ≥ 2`.  `S_{0,0} = 1`, `S_{k,0} = 0` for `k ≥ 1`,
`S_{k,b} = ∑_{h=2}^{k} C(k-1,h-1) (h-1) S_{k-h,b-1}`. -/
def Spart : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | b + 1, k => ∑ h ∈ Finset.Icc 2 k, (k - 1).choose (h - 1) * (h - 1) * Spart b (k - h)

/-! ## The split bound of Section 8 -/

/-- `H*_k = [z^k] (1 - h z)^{-N} (1 - ρ z)^{-1}`, `ρ = 1 - N h`. -/
def Hstar {R : Type*} [CommRing R] (h : R) (N k : ℕ) : R :=
  ∑ m ∈ Finset.range (k + 1), ((N + m - 1).choose m : R) * h ^ m * (1 - (N : R) * h) ^ (k - m)

/-- `g_{a,t} = ∑_{ℓ=t}^{a} (a-ℓ)! (-1/n)^{a-ℓ} C(a-t, ℓ-t) C(n-ℓ-t, a-ℓ)`. -/
def gJ (n a t : ℕ) : ℚ :=
  ∑ l ∈ Finset.Icc t a, ((a - l).factorial : ℚ) * (-1 / (n : ℚ)) ^ (a - l)
    * ((a - t).choose (l - t) : ℚ) * ((n - l - t).choose (a - l) : ℚ)

/-- The number `(a_k / C(k,i)) g_{i,t} g_{j,t} C(n-i-t, j-t) C(n-j-t, i-t)` with `k = i + j`;
`L_{ij}` is its maximum over `0 ≤ t ≤ i`. -/
def Lterm (n i j t : ℕ) : ℚ :=
  ((n : ℚ) ^ (i + j) * ((n - (i + j)).factorial : ℚ) / (n.factorial : ℚ)) / ((i + j).choose i : ℚ)
    * gJ n i t * gJ n j t * ((n - i - t).choose (j - t) : ℚ) * ((n - j - t).choose (i - t) : ℚ)

/-! ## Interface statements -/

/-- Corollary 4.2 (budget): `exp(β ∑_{K} v_i) ≤ R_k` for `k < n` parallel lines of a matrix with
`per U ≤ D_n`. -/
def BudgetExpStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (K : Finset (Fin n)), 3 ≤ n → LineSum U (n - 1) →
    U.permanent ≤ numDerangements n → K.card < n →
    Real.exp (betaR n * ∑ i ∈ K, (2 * (rowCost U i : ℝ))) ≤ Rk n K.card ∧
    Real.exp (betaR n * ∑ j ∈ K, (2 * (colCost U j : ℝ))) ≤ Rk n K.card

/-- Lemma 5.2: the expansion with the terms of degree `≥ 5` in absolute value. -/
def ExpansionStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ), 5 ≤ n → LineSum U (n - 1) →
    1 + aCoef n 2 * uOf n (cost U) / 2 + aCoef n 3 * (tupleSum 3 (Bmat n U) / 6)
        + aCoef n 4 * (tupleSum 4 (Bmat n U) / 24)
        - ∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial)

/-- Lemma 5.3(a). -/
def FloorAStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (μ : ℝ), 5 ≤ n → LineSum U (n - 1) →
    (∀ i, ∑ j, Bmat n U i j ^ 2 ≤ μ) → (∀ j, ∑ i, Bmat n U i j ^ 2 ≤ μ) →
    -(2 * uOf n (cost U) / (3 * n)) ≤ tupleSum 3 (Bmat n U) / 6 ∧
    uOf n (cost U) * (uOf n (cost U) / 8 - 5 * μ / 4) ≤ tupleSum 4 (Bmat n U) / 24

/-- Lemma 5.3(b). -/
def FloorBStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (s2 : ℝ), 5 ≤ n → LineSum U (n - 1) →
    ∑ i, (2 * (rowCost U i : ℝ)) ^ 2 ≤ s2 → ∑ j, (2 * (colCost U j : ℝ)) ^ 2 ≤ s2 →
    2 / 3 * C3 n (2 * cost U) ≤ tupleSum 3 (Bmat n U) / 6 ∧
    uOf n (cost U) ^ 2 / 8 - 5 / 4 * Lq n (2 * cost U) s2 + 3 / 2 * C4 n (2 * cost U)
      ≤ tupleSum 4 (Bmat n U) / 24

/-- Lemma 6.1 (Banach) for the polarization of `e_k` on centered vectors. -/
def PolarStatement : Prop :=
  ∀ (n k : ℕ) (E : ℝ) (X : Fin k → Fin n → ℝ), 1 ≤ k → CenteredBound n k E →
    (∀ t, ∑ j, X t j = 0) →
    |polar X| ≤ E * ∏ t, Real.sqrt (∑ j, X t j ^ 2)

/-- Lemma 6.2: on centered unit vectors `e_k²` is at most its largest value on the two-valued
vectors. -/
def TwoValueStatement : Prop :=
  ∀ (n k : ℕ) (x : Fin n → ℝ), 2 ≤ k → k ≤ n → ∑ j, x j = 0 → ∑ j, x j ^ 2 = 1 →
    ∃ i : ℕ, 1 ≤ i ∧ 2 * i ≤ n ∧
      esym k x ^ 2 ≤ (twoCoef n i k : ℝ) ^ 2 / ((n : ℝ) * i * ((n : ℝ) - i)) ^ k

/-- Proposition 6.3, first bound: `a_k |σ_k(B)| ≤ E r^k n^{k/2}`. -/
def TailFirstStatement : Prop :=
  ∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (E : ℝ), 2 ≤ k → k ≤ n →
    (∀ i, ∑ j, B i j = 0) → (∀ j, ∑ i, B i j = 0) → CenteredBound n k E →
    aCoef n k * |tupleSum k B| / k.factorial ≤ E * Real.sqrt ((n : ℝ) ^ k * frob2 B ^ k)

/-- Proposition 6.3, second bound: `|σ_k(B)| ≤ E k! [z^k] ∏_i f(t_i z)` whenever `t_i` is at least
the Euclidean norm of row `i` of `B`. -/
def TailProdStatement : Prop :=
  ∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) (t : Fin n → ℝ), 2 ≤ k → k ≤ n →
    (∀ i, ∑ j, B i j = 0) → (∀ j, ∑ i, B i j = 0) → CenteredBound n k E →
    (∀ i, 0 ≤ t i) → (∀ i, ∑ j, B i j ^ 2 ≤ t i ^ 2) →
    |tupleSum k B| / k.factorial ≤ E * fcoef (List.ofFn t) k

/-- Corollary 6.4, second bound:
`|σ_k(B)| ≤ r² E ∑_b (S_{k,b}/a_b) μ^{(k-2b)/2} R^{2b-2}` if every row of `B` has sum of squares
at most `μ` and `r² ≤ R²`. -/
def TailSStatement : Prop :=
  ∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (E μ R2 : ℝ), 2 ≤ k → k ≤ n →
    (∀ i, ∑ j, B i j = 0) → (∀ j, ∑ i, B i j = 0) → CenteredBound n k E →
    (∀ i, ∑ j, B i j ^ 2 ≤ μ) → frob2 B ≤ R2 →
    |tupleSum k B| / k.factorial ≤ frob2 B * (E * ∑ b ∈ Finset.Icc 1 (k / 2),
      (Spart b k : ℝ) / aCoef n b * Real.sqrt μ ^ (k - 2 * b) * R2 ^ (b - 1))

/-- Lemma 6.5, first claim: `E_{n,k} ≤ (e/k)^{k/2}`. -/
def EnvelopeEStatement : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n → CenteredBound n k (Real.sqrt ((Real.exp 1 / k) ^ k))

/-- Lemma 6.5, second claim: `a_k |σ_k(B)| ≤ 3 √k b_*^k r^k`. -/
def EnvelopeStatement : Prop :=
  ∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), 2 ≤ k → k ≤ n →
    (∀ i, ∑ j, B i j = 0) → (∀ j, ∑ i, B i j = 0) →
    aCoef n k * |tupleSum k B| / k.factorial
      ≤ 3 * Real.sqrt k * (if 2 * k ≤ n then (5 / 3 : ℝ) else 12 / 5) ^ k
        * Real.sqrt (frob2 B ^ k)

/-- Proposition 8.1 (split bound): if `‖B‖_op² ≤ h ‖B‖_F²`, `N = ⌊1/h⌋`, `1 ≤ i ≤ j`, `i + j ≤ n`,
then `a_k |σ_k(B)| ≤ r^k L_{ij} √(H*_i H*_j)` with `k = i + j`. -/
def SplitStatement : Prop :=
  ∀ (n i j : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (N : ℕ), 1 ≤ i → i ≤ j → i + j ≤ n →
    (∀ a, ∑ b, B a b = 0) → (∀ b, ∑ a, B a b = 0) →
    0 < h → (N : ℝ) * h ≤ 1 → 1 < ((N : ℝ) + 1) * h → OpBoundSq B (h * frob2 B) →
    ∃ t : ℕ, t ≤ i ∧
      aCoef n (i + j) * |tupleSum (i + j) B| / (i + j).factorial
        ≤ Real.sqrt (frob2 B ^ (i + j)) * (Lterm n i j t : ℝ)
          * Real.sqrt (Hstar h N i * Hstar h N j)

/-- Lemma 8.3 (spectral bound from the costs).  `M0` bounds the cost of every line. -/
def OpCapStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (M0 O : ℕ), LineSum U (n - 1) → M0 ≤ 6 → M0 + 1 ≤ n →
    (∀ i, 2 * rowCost U i ≤ M0) → (∀ j, 2 * colCost U j ≤ M0) →
    (∀ b : ℕ, b ≤ M0 / 6 →
      (M0 + 1 - 3 * b) + 2 * topSum (rowCost U) (M0 + 1 - 3 * b) + b * (M0 + 1) ≤ O) →
    (∀ b : ℕ, b ≤ M0 / 6 →
      (M0 + 1 - 3 * b) + 2 * topSum (colCost U) (M0 + 1 - 3 * b) + b * (M0 + 1) ≤ O) →
    OpBoundSq (Dmat n U) O

/-- Section 7: orders `n ≥ 200`. -/
def Large200Statement : Prop := ∀ n : ℕ, 200 ≤ n → StrictOn n

/-- Section 9: orders `12 ≤ n ≤ 199`. -/
def CellsStatement : Prop := ∀ n : ℕ, 12 ≤ n → n ≤ 199 → StrictOn n

end Structural
end Minc24
