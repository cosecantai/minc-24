# The line-sum `n − 1` case of Minc's Conjecture 24 — Lean 4 formalisation

Formalisation (Lean `v4.36.0`, Mathlib `v4.36.0`) of the main theorem of
*"The line-sum n−1 case of Minc's Conjecture 24"* (Mani, Mittal).

## The theorem (`Minc24/Main.lean`)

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
  exhaustive enumerations for `n = 7` and `n = 8` (Section 10 of the paper; about `3.3 · 10^7`
  zero patterns for `n = 8`).  The search procedure itself and its soundness theorem
  (`Minc24.Small.check_sound`) are fully proved; only the *evaluation* of the search on these two
  orders is delegated to compiled code.  Everything else — including the certificate for
  `9 ≤ n ≤ 624` (616 orders, 5,034 bands) and all of `n ≥ 625` — is checked by the Lean kernel.

## Layout

| File(s) | Content | Paper |
|---|---|---|
| `Minc24/Defs.lean` | shared definitions and the interface statements (`…Statement`) | §2 |
| `Minc24/Profile.lean` | half-costs, `topSum` (sum of the `k` largest values), sorted profiles | §4 |
| `Minc24/ZeroCost.lean` | `H = 0 ⇒ U = J − Π`, `per (J − Π) = D_n`, reduction to the strict form | §2 |
| `Minc24/Capacity.lean`, `Capacity/` | capacity lower bound on selected columns | Prop. 3.1 |
| `Minc24/Budget.lean`, `Budget/` | integer budget, caps, `log τ` bound | Prop. 4.1, Lemma 8.1 |
| `Minc24/OpNorm.lean`, `OpNorm/` | operator-norm bounds | Lemmas 5.1–5.5 |
| `Minc24/Floor.lean`, `Floor/` | expansion about `J/n`, terms of degree ≤ 4 | §6 |
| `Minc24/Tail.lean`, `Tail/` | two-slot bound for degree ≥ 5 | Prop. 7.1 |
| `Minc24/Energy.lean` | floor − tail comparison | Cor. 7.2 |
| `Minc24/Finite.lean`, `Finite/` | verified checker + kernel evaluation, `9 ≤ n ≤ 624` | §8 |
| `Minc24/Large.lean`, `Large/` | `n ≥ 625` | §9 |
| `Minc24/Small.lean`, `Small/` | `3 ≤ n ≤ 8` | §10 |
| `Minc24/Main.lean` | assembly and the final theorem | Thm 1.1/1.2 |

## Differences from the paper's proofs

The statements proved are those of the paper; some proofs take a different route.

* **Capacity (Prop. 3.1):** no multivariate stability theory; an explicit family of polynomials,
  non-vanishing on half-planes by induction, a univariate Gurvits lemma and a one-column lemma.
* **Tail (Prop. 7.1):** Kronecker powers on tuples and Cauchy–Schwarz; the coefficient identities
  are proved by a three-term recurrence instead of generating functions.
* **`n ≥ 625` (§9):** follows the paper (the revised Section 9 in `paper/minc24_main.tex` uses
  the same recurrence majorant `K_{i,j}` as the Lean proof, Lemma 9.1 there).
* **Profiles:** no "without loss of generality the lines are sorted"; everything is phrased
  with `topSum`.
* **`n ≤ 8` (§10):** permanents in the enumeration are computed by a Kronecker substitution
  (one big-integer product per search node), proved correct in `Small/Kron.lean`.

## Building

```
lake exe cache get      # Mathlib binaries
lake build
```

From scratch the build is dominated by two computations: `Minc24/Finite/Eval/K01…K12.lean`
(kernel evaluation of the certificate, about 33 CPU-minutes in total, one theorem per order —
do not merge them, memory use explodes) and `Minc24/Small/Eval.lean` (about 7 minutes).

## Scripts (not part of the proof)

* `lake env lean scripts/Bands.lean` prints the 5,034 bands of the certificate for
  `9 ≤ n ≤ 624` with the values of `e`, `F`, `R` (about five minutes).
* `lake env lean scripts/SmallOrders.lean` prints, for `5 ≤ n ≤ 8`, the numbers of zero patterns
  and the least permanents of Lemma 10.2 (about seven minutes).

`paper/` contains the paper source (`minc24_main.tex`), a compiled PDF, and `README.txt`, the
description of the ancillary files.
