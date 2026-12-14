/-
Shared definitions and interface statements for the formalisation of

  "The line-sum n-1 case of Minc's Conjecture 24" (Mani, Mittal).

Every component of the proof is stated as a `Prop` (`...Statement`), so that the components
can be proved independently and assembled in `Minc24/Structural/Main.lean`.  This file holds
the basic definitions, the capacity bound, the orders `n ≤ 8`, and the statements of the
comparison with the spectral-norm tail bound that is used for the orders 9, 10 and 11.
The statements of the main line of the proof are in `Minc24/Structural/Defs.lean`.
-/
import Mathlib

open Finset Matrix

namespace Minc24

/-! ## Integer matrices with prescribed line sums, half-costs -/

section Cost
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- All row sums and all column sums of `U` are equal to `d`. -/
def LineSum (U : Matrix ι ι ℕ) (d : ℕ) : Prop :=
  (∀ i, ∑ j, U i j = d) ∧ (∀ j, ∑ i, U i j = d)

/-- Half-cost of row `i`: `∑_j m(m-1)/2` over the entries `m` of the row. -/
def rowCost (U : Matrix ι κ ℕ) (i : ι) : ℕ := ∑ j, (U i j).choose 2

/-- Half-cost of column `j`. -/
def colCost (U : Matrix ι κ ℕ) (j : κ) : ℕ := ∑ i, (U i j).choose 2

/-- Total half-cost `H`. -/
def cost (U : Matrix ι κ ℕ) : ℕ := ∑ i, ∑ j, (U i j).choose 2

/-- Largest sum of `f` over a set of `k` indices (`0` if there is no such set). -/
def topSum (f : ι → ℕ) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset ι).powersetCard k).sup fun K => ∑ i ∈ K, f i

end Cost

/-- Strict form of the theorem at order `n`: positive half-cost forces `per U > D_n`. -/
def StrictOn (n : ℕ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℕ, LineSum U (n - 1) → 1 ≤ cost U →
    numDerangements n < U.permanent

/-! ## Real quantities attached to `U` -/

/-- `B = U/d - J/n`, with `d = n - 1`. -/
noncomputable def Bmat (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (U i j : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)

/-- `Δ = J - U`. -/
noncomputable def Dmat (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 - (U i j : ℝ)

section OpBound
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `‖M x‖² ≤ c ‖x‖²` for all `x`: the squared spectral norm of `M` is at most `c`. -/
def OpBoundSq (M : Matrix ι κ ℝ) (c : ℝ) : Prop :=
  ∀ x : κ → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ c * ∑ j, x j ^ 2

/-- The spectral norm of `M` is at most `c`. -/
def OpBound (M : Matrix ι κ ℝ) (c : ℝ) : Prop := 0 ≤ c ∧ OpBoundSq M (c ^ 2)

end OpBound

/-- `k! σ_k(M)`: the sum over all pairs of injective `k`-tuples of rows and of columns of the
product of the selected entries.  (`σ_k(M)` is the sum of the permanents of the `k × k`
submatrices of `M`.) -/
noncomputable def tupleSum {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommSemiring R] (k : ℕ) (M : Matrix ι κ R) : R :=
  ∑ i : Fin k ↪ ι, ∑ j : Fin k ↪ κ, ∏ s, M (i s) (j s)

/-! ## Scalars -/

/-- `v_m = m!/m^m` (and `v_0 = 1`). -/
noncomputable def vdw (m : ℕ) : ℝ := (m.factorial : ℝ) / (m : ℝ) ^ m

/-- `g(m) = ((m-1)/m)^(m-1)` (and `g(0) = g(1) = 1`). -/
noncomputable def gur (m : ℕ) : ℝ := (((m : ℝ) - 1) / m) ^ (m - 1)

/-- `a_k = n^k (n-k)!/n!`. -/
noncomputable def aCoef (n k : ℕ) : ℝ := (n : ℝ) ^ k * (n - k).factorial / n.factorial

/-- `τ = D_n n^n / (d^n n!)`. -/
noncomputable def tau (n : ℕ) : ℝ :=
  (numDerangements n : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial)

/-- `u = (d + 2H)/d²` as a function of the half-cost `H`. -/
noncomputable def uOf (n : ℕ) (H : ℝ) : ℝ := (((n : ℝ) - 1) + 2 * H) / ((n : ℝ) - 1) ^ 2

/-- The integer floor `M_3^-` for the third moment. -/
noncomputable def M3minus (n : ℕ) (H : ℝ) : ℝ :=
  (-((n : ℝ) - 1) * (1 - 2 / (n : ℝ)) + 6 * H / n) / ((n : ℝ) - 1) ^ 3

/-- The integer floor `M_4^-` for the fourth moment. -/
noncomputable def M4minus (n : ℕ) (H : ℝ) : ℝ :=
  ((n : ℝ) * (((n : ℝ) - 1) / n) ^ 4 + ((n : ℝ) - 1) / (n : ℝ) ^ 3 + 2 * H) / ((n : ℝ) - 1) ^ 4

/-- The floor `F(H,q)`: the lower bound for the constant term and the terms of degree two to
four, divided by `u`. -/
noncomputable def Ffloor (n : ℕ) (H q : ℝ) : ℝ :=
  aCoef n 2 / 2 - (tau n - 1) / uOf n H + 2 * aCoef n 3 * M3minus n H / (3 * uOf n H)
    + aCoef n 4 * (uOf n H / 8 - 5 * q / 4 + 3 * M4minus n H / (2 * uOf n H))

/-! ## The tail coefficients -/

/-- Auxiliary pair `(r_j, r_{j+1})` for the recurrence of `rr`. -/
def rrAux (n i : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 2 + i)
  | j + 1 =>
    let p := rrAux n i j
    (p.2, (2 * ((j : ℤ) + 2) + i) * p.2 + ((n : ℤ) - i - ((j : ℤ) + 2)) * ((j : ℤ) + 1) * p.1)

/-- `r_j = j! [z^j] E(z)/(1-z)^(2+i)` where `E(z) = (1-z)^n exp(nz/(1-z))`, defined by the
recurrence `r_0 = 1`, `r_1 = 2+i`, `r_j = (2j+i) r_{j-1} + (n-i-j)(j-1) r_{j-2}`. -/
def rr (n i j : ℕ) : ℤ := (rrAux n i j).1

theorem rr_zero (n i : ℕ) : rr n i 0 = 1 := rfl

theorem rr_one (n i : ℕ) : rr n i 1 = 2 + i := rfl

theorem rr_succ_succ (n i j : ℕ) :
    rr n i (j + 2) = (2 * ((j : ℤ) + 2) + i) * rr n i (j + 1)
      + ((n : ℤ) - i - ((j : ℤ) + 2)) * ((j : ℤ) + 1) * rr n i j := rfl

/-- `α_l = [z^l] E(z)/(1-z)^2`. -/
def alpha (n l : ℕ) : ℚ := (rr n 0 l : ℚ) / l.factorial

/-- `β_l = [z^l] n z E(z)/((n-2)(1-z)^3)`. -/
def beta (n l : ℕ) : ℚ :=
  if l = 0 then 0 else (n : ℚ) / ((n : ℚ) - 2) * ((rr n 1 (l - 1) : ℚ) / (l - 1).factorial)

/-- `γ_l = [z^l] n² z² E(z)/((n-2)(n-3)(1-z)^4)`. -/
def gamma (n l : ℕ) : ℚ :=
  if l < 2 then 0
  else (n : ℚ) ^ 2 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) * ((rr n 2 (l - 2) : ℚ) / (l - 2).factorial)

/-- Coefficient of `e^l` (i.e. of `e^{l-2} · e²`) in the two-slot tail bound, including the factor
`a_2 / binom(l+2,2)`. -/
def tailCoefP (n l : ℕ) : ℚ :=
  (n : ℚ) / ((n : ℚ) - 1) / ((l + 2).choose 2) * max (alpha n l / 2 - beta n l + gamma n l) 0

/-- Coefficient of `e^{l-2} · q` in the two-slot tail bound. -/
def tailCoefQ (n l : ℕ) : ℚ :=
  (n : ℚ) / ((n : ℚ) - 1) / ((l + 2).choose 2) * max (2 * beta n l - 3 * gamma n l) 0

/-- Coefficient of `e^{l-2} · u` in the two-slot tail bound. -/
def tailCoefS (n l : ℕ) : ℚ :=
  (n : ℚ) / ((n : ℚ) - 1) / ((l + 2).choose 2) * max (gamma n l / 2) 0

/-- One term of the tail bound, for `k = l + 2`. -/
noncomputable def tailTerm (n l : ℕ) (u q e : ℝ) : ℝ :=
  e ^ (l - 2) * ((tailCoefP n l : ℝ) * e ^ 2 + (tailCoefQ n l : ℝ) * q + (tailCoefS n l : ℝ) * u)

/-- `R(u,q,e)`: the bound for the terms of degree `≥ 5`, i.e. `l = k - 2` from `3` to `n - 2`. -/
noncomputable def Rtail (n : ℕ) (u q e : ℝ) : ℝ := ∑ l ∈ Finset.Icc 3 (n - 2), tailTerm n l u q e

/-! ## The caps -/

/-- A rational upper bound for `log (T / (v_{n-k} g(d)^k))` (the right side of (4.2)):
for `n ≤ 80` the cubic bound `v - v²/2 + v³/3` with the exact rational `v`, for `n > 80`
the bound `log_ellArg_le`. -/
def capTop (n k : ℕ) : ℚ :=
  if n ≤ 80 then
    let v : ℚ := (numDerangements n : ℚ) / ((n : ℚ) - 1) ^ n
        * (((n - k : ℕ) : ℚ) ^ (n - k) / (n - k).factorial)
        / ((((n : ℚ) - 2) / ((n : ℚ) - 1)) ^ ((n - 2) * k)) - 1
    v - v ^ 2 / 2 + v ^ 3 / 3
  else
    1 / (2 * ((n : ℚ) - 1)) + 3 / ((n + 1).factorial : ℚ)
      + (((k : ℚ) - 1) * ((k : ℚ) - 2)) / (4 * ((n : ℚ) - k) * ((n : ℚ) - k + 1))

/-- The cap `C_k`: an integer bound for the sum of the `k` largest half-costs on a side. -/
def cap (n k : ℕ) : ℕ := ⌊capTop n k * ((n : ℚ) - 1) ^ 3 / n⌋₊

/-! ## Interface statements of the components -/

/-- Proposition 3.1 (capacity lower bound on selected columns). -/
def CapacityStatement : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (K : Finset (Fin n)),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) → K.card < n →
    vdw (n - K.card) * ∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j) ≤ A.permanent

/-- Corollary 4.2 with explicit integer caps: if `per U ≤ D_n`, the `k` largest half-costs
on either side sum to at most `C_k`. -/
def BudgetStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (k : ℕ), 3 ≤ n → LineSum U (n - 1) →
    U.permanent ≤ numDerangements n → 1 ≤ k → k < n →
    topSum (rowCost U) k ≤ cap n k ∧ topSum (colCost U) k ≤ cap n k

/-- The bound `log τ ≤ 1/(2d) + 3/(n+1)!` (see Lemma 7.1 of the paper). -/
def TauStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → Real.log (tau n) ≤ 1 / (2 * ((n : ℝ) - 1)) + 3 / ((n + 1).factorial : ℝ)

/-- The expansion about `J/n` and the terms of degree at most four. -/
def FloorStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (q : ℝ), 5 ≤ n → LineSum U (n - 1) →
    ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U) →
    ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U) →
    tau n + uOf n (cost U) * Ffloor n (cost U) q
        - ∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial)

/-- The two-slot bound for the terms of degree `k = l + 2 ≥ 5`. -/
def TailStatement : Prop :=
  ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (q e : ℝ) (l : ℕ), 5 ≤ n →
    (∀ i, ∑ j, B i j = 0) → (∀ j, ∑ i, B i j = 0) → OpBound B e →
    ∑ i, (∑ j, B i j ^ 2) ^ 2 ≤ q * ∑ i, ∑ j, B i j ^ 2 →
    ∑ j, (∑ i, B i j ^ 2) ^ 2 ≤ q * ∑ i, ∑ j, B i j ^ 2 →
    3 ≤ l → l + 2 ≤ n →
    aCoef n (l + 2) * |tupleSum (l + 2) B| / (l + 2).factorial
      ≤ (∑ i, ∑ j, B i j ^ 2) * tailTerm n l (∑ i, ∑ j, B i j ^ 2) q e

/-- The comparison between the floor and the tail. -/
def CoreStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (q e : ℝ), 5 ≤ n → LineSum U (n - 1) →
    OpBound (Bmat n U) e →
    ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U) →
    ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U) →
    tau n + uOf n (cost U) * (Ffloor n (cost U) q - Rtail n (uOf n (cost U)) q e)
      ≤ (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial)

/-- The integer recursion for the spectral norm. -/
def recS (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => recS z j + 1 + Nat.sqrt (z - 2 * recS z j)

/-- `B = -QΔQ/d`, so a bound for `‖Δ‖` gives one for `‖B‖`. -/
def OpNormBStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (W : ℝ), 2 ≤ n → LineSum U (n - 1) →
    OpBound (Dmat n U) W → OpBound (Bmat n U) (W / ((n : ℝ) - 1))

/-- Heavy lines, for arbitrary sets `R`, `C` of heavy rows and columns. -/
def HeavyStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (R C : Finset (Fin n)) (ρ γ : ℕ),
    LineSum U (n - 1) → (∀ i, i ∉ R → rowCost U i ≤ ρ) → (∀ j, j ∉ C → colCost U j ≤ γ) →
    OpBoundSq (Dmat n U)
      (∑ i ∈ R, (1 + 2 * (rowCost U i : ℝ)) + ∑ j ∈ C, (1 + 2 * (colCost U j : ℝ))
        + (1 + 2 * (ρ : ℝ)) * (1 + 2 * (γ : ℝ)))

/-- Integer recursion. -/
def RecursionStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (z j : ℕ), LineSum U (n - 1) → j ≤ n →
    j + topSum (rowCost U) j + topSum (colCost U) j < recS z j →
    OpBoundSq (Dmat n U) z

/-- Continuous form. -/
def ContinuousStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) (V : ℝ), LineSum U (n - 1) →
    1 ≤ k → k < n → (topSum (rowCost U) k : ℝ) ≤ V → (topSum (colCost U) k : ℝ) ≤ V →
    (k : ℝ) ≤ 1 + 2 * V / k + k / 2 →
    OpBound (Dmat n U) (1 + 2 * V / k + k / 2)

/-- Weighted lines. -/
def WeightedStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (V : ℕ → ℕ) (w W : ℝ), LineSum U (n - 1) →
    Monotone V →
    (∀ j, 1 ≤ j → j ≤ n → topSum (rowCost U) j ≤ V j) →
    (∀ j, 1 ≤ j → j ≤ n → topSum (colCost U) j ≤ V j) →
    0 < w →
    (∀ v l : ℕ, v ≤ V 1 → 3 * l ≤ v →
      ((2 * v + 1 - 2 * l : ℕ) : ℝ) * w + (V (min n (2 * v + 1 - 3 * l)) : ℝ) + (l : ℝ) * (V 1 : ℝ)
        ≤ W * (w + v)) →
    OpBound (Dmat n U) W

/-- Line types. -/
def TypesStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ), LineSum U (n - 1) →
    (∀ i, rowCost U i ≤ 2) → (∀ j, colCost U j ≤ 2) →
    (∀ i i', rowCost U i = 2 → rowCost U i' = 2 → i = i') →
    (∀ j j', colCost U j = 2 → colCost U j' = 2 → j = j') →
    OpBound (Dmat n U) ((3 + Real.sqrt 17) / 2)

/-- Section 10: orders `3 ≤ n ≤ 8`. -/
def SmallStatement : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 8 → StrictOn n

end Minc24
