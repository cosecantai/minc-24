Ancillary files for the paper

    "The line-sum n-1 case of Minc's Conjecture 24"
    by Sidhartha Mani and Pranjal Mittal (Coresource AI, Inc.)

The ancillary material is a formal proof of the main theorem in Lean 4 with Mathlib.

FILES

  README.md
      The statement proved, the layout of the development, the list of axioms used, and
      the build instructions.

  Minc24.lean, Minc24/, lakefile.toml, lean-toolchain, lake-manifest.json
      The Lean development.  It contains the estimates of Sections 3 to 8, the procedure of
      Section 9 (orders 12 to 199), the search of Lemma 10.2 (orders 5 to 8) and the lemmas,
      the screening and the certificates of Section 11 (orders 9 to 11), with proofs of their
      correctness.

  scripts/Table1.lean
      Prints Table 1.

  scripts/Cells.lean
      Prints, for every order 12 <= n <= 199, the caps z_k and V_max, and for every cell the
      endpoints and the two sides of the comparison in ticks (1,279 cells), followed by the
      numbers of Tables 2 and 3.

  scripts/Sec11.lean
      Prints the screening table of Section 11 and the numbers of signatures of the blocks.

  scripts/SmallOrders.lean
      Prints, for n = 5,...,8, the number of zero patterns examined and the least permanent,
      for every number E of entries equal to 2 in case (a), and for case (b).

HOW TO REPRODUCE

  Install elan (the Lean toolchain manager); git is also needed.  Then, in this directory:

  lake exe cache get && lake build
      Checks the formal proof.  About one hour of CPU time, most of it for the orders
      12 to 199, the orders 9 to 11 and the orders 7 and 8.

  lake env lean scripts/Table1.lean
      A few seconds.  The values must agree with Table 1.

  lake env lean scripts/Cells.lean > cells.txt
      About one minute.  The numbers quoted in Section 9 are taken from this output.

  lake env lean scripts/Sec11.lean
      A few seconds.  The numbers of profiles and of survivors must agree with the table in
      Section 11.

  lake env lean scripts/SmallOrders.lean
      About seven minutes.  The values must agree with the table in Lemma 10.2.
