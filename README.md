# minc-24

Proof of Minc's Conjecture 24 for line sum `n − 1`: every `n × n` nonnegative integer matrix
whose row and column sums all equal `n − 1` has permanent at least the derangement number
`D_n`, with equality exactly for the matrices `J − Π`, `Π` a permutation matrix.

This repository contains two proofs of the theorem. Each directory holds the paper and a
Lean 4 (Mathlib) formalization of the theorem, and is a self-contained Lean project.

| Directory | Paper | Lean theorem |
|---|---|---|
| [`first-proof/`](first-proof) | [`paper/minc24_main.pdf`](first-proof/paper/minc24_main.pdf) | `minc24_line_sum_pred` in `Minc24/Main.lean` |
| [`structural-proof/`](structural-proof) | [`paper/minc24_structural.pdf`](structural-proof/paper/minc24_structural.pdf) | `minc24_line_sum_pred` in `Minc24/Structural/Main.lean` |

In both cases the statement is

```lean
theorem minc24_line_sum_pred (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ)
    (hrow : ∀ i, ∑ j, U i j = n - 1) (hcol : ∀ j, ∑ i, U i j = n - 1) :
    numDerangements n ≤ U.permanent ∧
      (U.permanent = numDerangements n ↔
        ∃ σ : Equiv.Perm (Fin n), U = Matrix.of fun i j => if σ i = j then 0 else 1)
```

## Building

Install [elan](https://github.com/leanprover/elan), then in either directory:

```
lake exe cache get
lake build
```

The `README.md` in each directory describes the layout of the formalization and its status.

## License

The Lean code in this repository is licensed under the Apache License 2.0; see
[`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The papers (the `.tex` and `.pdf` files in `first-proof/paper/` and
`structural-proof/paper/`) are not covered by that license. Copyright 2026 Coresource AI, Inc.
All rights reserved.
