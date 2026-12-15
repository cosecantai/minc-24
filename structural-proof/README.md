# The line-sum `n − 1` case of Minc's Conjecture 24 — Lean 4 formalisation

Formal proof (Lean `v4.36.0`, Mathlib `v4.36.0`) of the main theorem of
*"The line-sum n−1 case of Minc's Conjecture 24"* (Mani, Mittal).

## The theorem (`Minc24/Structural/Main.lean`)

```lean
theorem minc24_line_sum_pred (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ)
    (hrow : ∀ i, ∑ j, U i j = n - 1) (hcol : ∀ j, ∑ i, U i j = n - 1) :
    numDerangements n ≤ U.permanent ∧
      (U.permanent = numDerangements n ↔
        ∃ σ : Equiv.Perm (Fin n), U = Matrix.of fun i j => if σ i = j then 0 else 1)
```

Only Mathlib notions occur in the statement (`Matrix.permanent`, `numDerangements`).

## Status

* No `sorry`, no `admit`, no user-declared `axiom` anywhere.
* `#print axioms minc24_line_sum_pred` gives

  ```
  [propext, Classical.choice, Quot.sound,
   Minc24.Small.checkA_7._native.native_decide.ax_1_1,
   Minc24.Small.checkA_8._native.native_decide.ax_1_1]
  ```

  The last two come from the two uses of `native_decide` in `Minc24/Small/Eval.lean`: the
  exhaustive enumerations for `n = 7` and `n = 8` (Lemma 10.2 of the paper; about `3.2 · 10^7`
  zero patterns for `n = 8`).  The search procedure and its soundness theorem
  (`Minc24.Small.check_sound`) are fully proved; only the *evaluation* of the search on these
  two orders is delegated to compiled code.  Everything else — the orders `n ≥ 200`, the
  1,279 cells for `12 ≤ n ≤ 199`, and the orders 9, 10, 11 — is checked by the Lean kernel.

## How the orders are covered

| Orders | Lean | Paper |
|---|---|---|
| `n ≤ 2` | `Minc24/ZeroCost.lean` | §2 |
| `3 ≤ n ≤ 8` | `Minc24/Small.lean` | §10 |
| `9 ≤ n ≤ 11` | `Minc24/Structural/Sec11.lean` | §11 |
| `12 ≤ n ≤ 199` | `Minc24/Structural/Cells.lean` | §9 (with §8 for eight cells) |
| `n ≥ 200` | `Minc24/Structural/Large.lean` | §7 |

**Orders 9, 10, 11 (Section 11).**  The Lean proof follows the paper:

* Lemma 11.2 (one-line bound) and Lemma 11.5 (block capacity bound) are `oneLine` and `blockVdw`
  in `Sec11/Block.lean`; both come from one statement (`block`) that keeps the degree refinement
  of Lemma 11.2 for the lines outside the block.
* Lemma 11.3 (a heavy line) is `heavyLine` in `Sec11/Heavy.lean`.
* Lemma 11.4 (small excess) is `smallExcess` in `Sec11/SmallExcess.lean`, for every `n`.
* Screening: `screen9`, `screen10`, `screen11` in `Sec11/Screen.lean`.  The kernel evaluates the
  comparison of the one-line bound with `D_n` for all 715, 8008 and 12376 profiles; 19, 32 and
  100 survive, and each survivor has excess at most 4 or contains one of the blocks.
* Blocks: `Sec11/Sigs.lean` enumerates the signatures of a block and proves the enumeration
  complete; `Sec11/Check.lean` contains two verified checkers (`checkExact` for the rational
  distributions of orders 9 and 10, `checkTilt` for order 11, where the marginals are corrected
  by mixing with weight `1/10000`, `Sec11/Mix.lean`) with verified rational enclosures of the
  logarithms (`Sec11/LogBounds.lean`); `Sec11/Certs/` contains the certificate data and its
  evaluation in the kernel.

## Layout

| File(s) | Content | Paper |
|---|---|---|
| `Minc24/Defs.lean` | basic definitions (`LineSum`, half-costs, `StrictOn`, `Bmat`, `tupleSum`, …) | §2 |
| `Minc24/Structural/Defs.lean` | definitions and interface statements (`…Statement`) of the main line | §4–§9 |
| `Minc24/Profile.lean` | `topSum` (sum of the `k` largest values), sorted profiles | §4 |
| `Minc24/ZeroCost.lean` | `V = 0 ⇒ U = J − Π`, `per (J − Π) = D_n`, reduction to the strict form | Lemma 2.1(d) |
| `Minc24/Capacity.lean`, `Capacity/` | capacity lower bound on selected columns | Prop. 3.1 |
| `Minc24/Budget.lean`, `Budget/` | integral gain, budget, `log τ` and `log R_k` | Prop. 4.1, Cor. 4.2 |
| `Minc24/Floor/` | expansion about `J/n`, `σ_k` for `k ≤ 4` | Lemma 5.2 |
| `Minc24/Structural/Basics.lean` | budget in exponential form, expansion, lower bounds for degrees 3 and 4 | Cor. 4.2, Lemmas 5.2, 5.3 |
| `Minc24/Structural/FCoef.lean` | the coefficients of `∏ f(t_i z)` and the numbers `S_{k,b}` | §6 |
| `Minc24/Structural/Banach.lean`, `Banach/` | symmetric multilinear forms: norm = norm on the diagonal | Lemma 6.1 |
| `Minc24/Structural/TwoValue.lean`, `TwoValue/` | the constant `E_{n,k}` | Lemma 6.2 |
| `Minc24/Structural/Tail.lean`, `Tail/` | bounds for the terms of degree `k` | Prop. 6.3, Cor. 6.4 |
| `Minc24/Structural/Envelope.lean`, `Envelope/` | uniform bounds | Lemma 6.5 |
| `Minc24/Structural/Large.lean`, `Large/` | three-step contraction, `n ≥ 200` | §7 |
| `Minc24/Structural/Split.lean`, `Split/` | split bound | Prop. 8.1, Lemma 8.2 |
| `Minc24/Structural/OpCap.lean` | spectral bound from the costs | Lemma 8.3 |
| `Minc24/Structural/Cells.lean`, `Cells/` | verified checker and kernel evaluation, `12 ≤ n ≤ 199` | §9 |
| `Minc24/Small.lean`, `Small/` | `3 ≤ n ≤ 8` | §10 |
| `Minc24/Structural/Sec11/Defs.lean` | definitions and interface statements of Section 11 | §11 |
| `Minc24/Structural/Sec11/Block.lean`, `Block/` | one-line bound, block capacity bound | Lemmas 11.2, 11.5 |
| `Minc24/Structural/Sec11/Heavy.lean` | a heavy line | Lemma 11.3 |
| `Minc24/Structural/Sec11/SmallExcess.lean`, `SmallExcess/` | small excess | Lemma 11.4 |
| `Minc24/Structural/Sec11/Screen.lean`, `Screen/` | screening of the profiles | §11, table |
| `Minc24/Structural/Sec11/Sigs.lean`, `Sigs/` | signatures of the blocks | §11, blocks |
| `Minc24/Structural/Sec11/LogBounds.lean`, `Check.lean`, `Check/`, `Mix.lean` | checkers for the certificates | §11, blocks |
| `Minc24/Structural/Sec11/Certs.lean`, `Certs/` | certificate data and its kernel evaluation | §11, blocks |
| `Minc24/Structural/Sec11.lean`, `Sec11/Assembly.lean` | orders 9, 10, 11 | Thm 11.1 |
| `Minc24/OpNorm/`, `Minc24/Tail/`, `Minc24/Energy.lean`, `Minc24/Finite/` | auxiliary lemmas used in §8 and §9 (spectral norm, Kronecker products, cost functions) | — |
| `Minc24/Structural/Assembly.lean`, `Minc24/Structural/Main.lean` | assembly and the final theorem | Thm 1.1, 2.2 |

Conventions: `rowCost`, `colCost`, `cost` are *half*-costs (the cost of a line in the paper is
`2 * rowCost U i`, and `V = 2 * cost U`); `tupleSum k B = k! σ_k(B)`; `aCoef n k = a_k`;
`vdw m = δ_m`; `gur m = G(m)`; `tau n = τ`; `uOf n (cost U) = r²`.

## Differences from the paper's proofs

The statements proved are those of the paper; some proofs take a different route.

* **Capacity (Prop. 3.1):** no multivariate stability theory; an explicit family of polynomials,
  non-vanishing on half-planes by induction, a univariate Gurvits lemma and a one-column lemma.
* **Lemma 6.2:** the perturbation uses a cubic factor (three coordinates with distinct values)
  and `e_3²` as the secondary quantity.
* **Prop. 6.3:** the passage from distinct tuples to all tuples is proved by induction on the
  degree instead of Lemma 5.1; Maclaurin's inequality is proved from scratch.
* **Lemma 6.5:** Cauchy's estimate is replaced by a roots-of-unity filter.
* **§7:** Table 1 is not evaluated literally; the three inequalities of Lemma 7.4 are proved
  with slightly different rational bounds (`𝓛 ≤ 1/5`, `d𝓛 ≤ 3.83`, `d𝓛 ≤ 0.83`).
* **§8:** functions on tuples and subsets instead of tensor powers; the decomposition into
  harmonic components is proved without dimension counting.
* **§9:** the checker computes the same integers as described in the paper (same caps, same
  1,279 cells, same two sides of each comparison in ticks).
* **Lemma 11.4:** instead of the cores, the proof uses the rectangle of the rows and columns
  that contain an entry larger than 1 (4,089 rectangles with the rows in sorted order); for each
  rectangle `per U − D_n` is the combination of derangement numbers described in the paper, and
  its positivity for every number of removed pairs is checked as in the paper.
* **Order 10, excess at most 4:** Lemma 11.4 is used (as for orders 9 and 11) instead of the
  enumeration of the nonbinary rows.
* **Signatures:** the rows of a block are listed in a fixed order, so the numbers of signatures
  are 17 + 463 (order 9), 40 + 463 (order 10) and 40, 18, 13, 1042, 38093 (order 11).  For the
  block of four rows at order 11 each signature is reduced by a permutation of its rows to one
  of 2,025 representatives; for the other blocks of order 11 the certificate of the
  representative is transported to each signature.  Up to these permutations the numbers are
  30, 18, 13, 572 and 2,025, i.e. 2,658 in total.
* **Logarithms:** enclosures in fixed point with denominator `2^50`.
* **Profiles:** no "without loss of generality the lines are sorted"; everything is phrased
  with `topSum`.
* **`n ≤ 8` (§10):** permanents in the enumeration are computed by a Kronecker substitution
  (one big-integer product per search node), proved correct in `Small/Kron.lean`.

## Building

```
lake exe cache get      # Mathlib binaries
lake build
```

From scratch the build is dominated by kernel computations:
`Minc24/Structural/Cells/Eval/*.lean` (the checker of Section 9, about 23 CPU-minutes in total,
one theorem per order), `Minc24/Small/Eval.lean` (about 7 minutes),
`Minc24/Structural/Sec11/Certs/*.lean` (the block certificates, about 15 CPU-minutes) and
`Minc24/Structural/Sec11/SmallExcess/Eval*.lean` (about 4 minutes).
A Lean process importing the development needs about 9 GB of address space.

## Scripts (not part of the proof)

* `lake env lean scripts/Table1.lean` prints Table 1 (Section 7).
* `lake env lean scripts/Cells.lean` prints the caps, the 1,279 cells of Section 9 with both
  sides of the comparison in ticks, and the summaries of Tables 2 and 3 (about one minute).
* `lake env lean scripts/Sec11.lean` prints the screening table of Section 11 and the numbers of
  signatures of the blocks.
* `lake env lean scripts/SmallOrders.lean` prints, for `5 ≤ n ≤ 8`, the numbers of zero patterns
  and the least permanents of Lemma 10.2 (about seven minutes).

`paper/` contains the paper source (`minc24_structural.tex`), a compiled PDF, and `README.txt`,
the description of the ancillary files.
