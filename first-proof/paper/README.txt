Ancillary files for the paper

    "The line-sum n-1 case of Minc's Conjecture 24"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The ancillary material is a formal proof of the main theorem in Lean 4 with Mathlib.

FILES

  README.md
      The statement proved, the layout of the development, the list of axioms used, and
      the build instructions.

  Minc24.lean, Minc24/, lakefile.toml, lean-toolchain, lake-manifest.json
      The Lean development.  It contains the procedure of Section 8 (orders 9 to 624) and
      the search of Lemma 10.2 (orders 5 to 8), with proofs of their correctness, and the
      estimates of Section 9 (orders n >= 625).

  scripts/Bands.lean
      Prints, for every order 9 <= n <= 624 and every band H_0 <= H <= H_1, the bound e and
      the rounded values of F and R in units of 10^-10 (5,034 lines).

  scripts/SmallOrders.lean
      Prints, for n = 5,...,8, the number of zero patterns examined and the least permanent,
      for every number E of entries equal to 2 in case (a), and for case (b).

HOW TO REPRODUCE

  Install elan (the Lean toolchain manager); git is also needed.  Then, in this directory:

  lake exe cache get && lake build
      Checks the formal proof.  About forty minutes of CPU time, most of it for the orders
      9 to 624.

  lake env lean scripts/Bands.lean > bands.txt
      About five minutes.  The numbers quoted in Section 8 are taken from this output.

  lake env lean scripts/SmallOrders.lean
      About seven minutes.  The values must agree with the table in Lemma 10.2.
