/-
Section 11 (orders 9, 10 and 11): shared definitions and the statements of the components.
-/
import Mathlib
import Minc24.Defs

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-! ## Excess, supports, row shapes -/

/-- The excess `E` of `U`: the sum of `max (u - 1) 0` over the entries. -/
def excess {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) : ℕ := ∑ i, ∑ j, (U i j - 1)

/-- The number of nonzero entries of row `i`. -/
noncomputable def supp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℕ :=
  #{j | A i j ≠ 0}

/-- Row `i` of `U` has exactly `t` entries equal to `2`, exactly `h` entries equal to `3`, and
no entry larger than `3`. -/
def RowHas {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) (t h : ℕ) : Prop :=
  #{j | U i j = 2} = t ∧ #{j | U i j = 3} = h ∧ ∀ j, U i j ≤ 3

/-- `U` contains the block `b`: distinct rows, the `a`-th of which has `(b.get a).1` twos and
`(b.get a).2` threes. -/
def HasBlock {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (b : List (ℕ × ℕ)) : Prop :=
  ∃ ρ : Fin b.length → Fin n, Function.Injective ρ ∧
    ∀ a, RowHas U (ρ a) (b.get a).1 (b.get a).2

/-- The rows `ρ` of `U` are given by the lists `B` (one list of length `n` per selected row). -/
def IsBlock {n r : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (B : List (List ℕ)) : Prop :=
  B.length = r ∧ ∀ (a : Fin r) (j : Fin n), (B.getD a []).getD j 0 = U (ρ a) j

/-! ## The capacity bound on a block of rows -/

/-- **Lemma 11.4** (block capacity bound), with the degrees counted as in Remark 3.x; for one
row and the forced distribution it is Lemma 11.1.

`A` is doubly stochastic, `ρ` selects `r < n` rows, `ν` is a probability distribution on the
injections of the selected rows into the columns with marginals `A (ρ a) j`, and `l` lists the
other rows in the order in which they are removed. -/
def BlockStatement : Prop :=
  ∀ (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin r → Fin n)
    (ν : (Fin r → Fin n) → ℝ) (l : List (Fin n)),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    r < n → Function.Injective ρ →
    (∀ φ, 0 ≤ ν φ) → (∀ φ, ν φ ≠ 0 → Function.Injective φ) → ∑ φ, ν φ = 1 →
    (∀ a j, ∑ φ with φ a = j, ν φ = A (ρ a) j) →
    l.Nodup → (∀ i, i ∈ l ↔ i ∉ Set.range ρ) →
    (l.zipIdx.map fun p => gur (min (l.length - p.2) (supp A p.1))).prod
        * (∏ j, (1 - ∑ a, A (ρ a) j) ^ (1 - ∑ a, A (ρ a) j))
        * (∏ φ, ((∏ a, A (ρ a) (φ a)) / ν φ) ^ ν φ)
      ≤ A.permanent

/-- **Lemma 11.1** (one-line bound): the case of one selected row `i₀`. -/
def OneLineStatement : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i₀ : Fin n) (l : List (Fin n)),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) → 2 ≤ n →
    l.Nodup → (∀ i, i ∈ l ↔ i ≠ i₀) →
    (l.zipIdx.map fun p => gur (min (l.length - p.2) (supp A p.1))).prod
        * (∏ j, (1 - A i₀ j) ^ (1 - A i₀ j))
      ≤ A.permanent

/-- **Lemma 11.4** in the form stated in the paper, with the factor `m!/m^m`, `m = n - r`. -/
def BlockVdwStatement : Prop :=
  ∀ (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin r → Fin n)
    (ν : (Fin r → Fin n) → ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    r < n → Function.Injective ρ →
    (∀ φ, 0 ≤ ν φ) → (∀ φ, ν φ ≠ 0 → Function.Injective φ) → ∑ φ, ν φ = 1 →
    (∀ a j, ∑ φ with φ a = j, ν φ = A (ρ a) j) →
    vdw (n - r)
        * (∏ j, (1 - ∑ a, A (ρ a) j) ^ (1 - ∑ a, A (ρ a) j))
        * (∏ φ, ((∏ a, A (ρ a) (φ a)) / ν φ) ^ ν φ)
      ≤ A.permanent

/-! ## Distributions given by tilts -/

/-- The weight of `φ` for the rows `P` and the tilts `z`. -/
noncomputable def tiltW {n r : ℕ} (P z : Fin r → Fin n → ℝ) (φ : Fin r → Fin n) : ℝ :=
  if Function.Injective φ then ∏ a, P a (φ a) * z a (φ a) else 0

/-- The total weight. -/
noncomputable def tiltZ {n r : ℕ} (P z : Fin r → Fin n → ℝ) : ℝ := ∑ φ, tiltW P z φ

/-- The marginals of the normalised weights. -/
noncomputable def tiltQ {n r : ℕ} (P z : Fin r → Fin n → ℝ) (a : Fin r) (j : Fin n) : ℝ :=
  (∑ φ with φ a = j, tiltW P z φ) / tiltZ P z

/-- The correction by mixing used for `n = 11`: if the marginals `q` of the tilted
distribution satisfy `α q ≤ P` and `α (1 - ∑ q) ≤ 1 - ∑ P`, there is a distribution with the
exact marginals `P` whose entropy term is bounded below as stated.  `c` is a lower bound for
the positive entries of `P`. -/
def MixStatement : Prop :=
  ∀ (n r : ℕ) (P z : Fin r → Fin n → ℝ) (α c : ℝ),
    r < n → (∀ a j, 0 ≤ P a j) → (∀ a, ∑ j, P a j = 1) → (∀ j, ∑ a, P a j ≤ 1) →
    (∀ a j, 0 < z a j) → 0 < α → α < 1 → 0 < c → (∀ a j, P a j = 0 ∨ c ≤ P a j) →
    0 < tiltZ P z →
    (∀ a j, α * tiltQ P z a j ≤ P a j) →
    (∀ j, α * (1 - ∑ a, tiltQ P z a j) ≤ 1 - ∑ a, P a j) →
    ∃ ν : (Fin r → Fin n) → ℝ, (∀ φ, 0 ≤ ν φ) ∧ (∀ φ, ν φ ≠ 0 → Function.Injective φ) ∧
      ∑ φ, ν φ = 1 ∧ (∀ a j, ∑ φ with φ a = j, ν φ = P a j) ∧
      α * (Real.log (tiltZ P z) - ∑ a, ∑ j, tiltQ P z a j * Real.log (z a j))
          + (1 - α) * (r * Real.log c)
        ≤ ∑ φ, ν φ * Real.log ((∏ a, P a (φ a)) / ν φ)

/-! ## The lemmas on integer matrices -/

/-- **Lemma 11.2** (a heavy line).  `rowCost` is the half-cost, so the hypothesis says that the
cost of the row is at least `n - 1`. -/
def HeavyLineStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n), 3 ≤ n → LineSum U (n - 1) →
    n - 1 ≤ 2 * rowCost U i → numDerangements n < U.permanent

/-- **Lemma 11.3** (small excess). -/
def SmallExcessStatement : Prop :=
  ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ), LineSum U (n - 1) →
    1 ≤ excess U → excess U ≤ 4 → numDerangements n < U.permanent

/-- The screening of the profiles at order `n`: a matrix whose permanent is at most `D_n` has
excess at most `4` or contains one of the blocks `bs`. -/
def ScreenStatement (n : ℕ) (bs : List (List (ℕ × ℕ))) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℕ, LineSum U (n - 1) → U.permanent ≤ numDerangements n →
    excess U ≤ 4 ∨ ∃ b ∈ bs, HasBlock U b

/-- The certificates of the block `b` at order `n`: a matrix containing `b` has permanent
larger than `D_n`. -/
def BlockCertStatement (n : ℕ) (b : List (ℕ × ℕ)) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℕ, LineSum U (n - 1) → HasBlock U b →
    numDerangements n < U.permanent

/-! ## The blocks of Section 11 -/

/-- The blocks for `n = 9`: a row with two `2`s and a row with one `2`; three rows with one
`2` each. -/
def blocks9 : List (List (ℕ × ℕ)) := [[(2, 0), (1, 0)], [(1, 0), (1, 0), (1, 0)]]

/-- The blocks for `n = 10`. -/
def blocks10 : List (List (ℕ × ℕ)) := [[(2, 0), (2, 0)], [(1, 0), (1, 0), (1, 0)]]

/-- The five blocks for `n = 11`. -/
def blocks11 : List (List (ℕ × ℕ)) :=
  [[(2, 0), (2, 0)], [(3, 0), (1, 0)], [(0, 1), (1, 0)], [(2, 0), (1, 0), (1, 0)],
    [(1, 0), (1, 0), (1, 0), (1, 0)]]

end Sec11
end Structural
end Minc24
