/-
Prints the numbers of Section 11 (orders 9, 10, 11): the screening table and the numbers of
signatures of the blocks.  Not part of the proof.

  lake env lean scripts/Sec11.lean
-/
import Minc24.Structural.Sec11

open Minc24.Structural.Sec11

def showReport (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : String :=
  s!"n = {n}: D_n = {numDerangements n}, profiles {r.1}, survivors {r.2.1} " ++
    s!"(excess <= 4: {r.2.2.1}, containing a block: {r.2.2.2.1}, neither: {r.2.2.2.2})"

#eval IO.println "Screening (Lemmas 11.2 and 11.3)"
#eval IO.println (showReport 9 Screen.report9)
#eval IO.println (showReport 10 Screen.report10)
#eval IO.println (showReport 11 Screen.report11)

def showBlocks (n : ℕ) (bs : List (List (ℕ × ℕ))) : String :=
  s!"n = {n}: " ++ String.intercalate ", "
    (bs.map fun b => s!"{b} -> {(sigs n b).length} signatures")

#eval IO.println "\nBlocks (rows listed in a fixed order, columns up to permutation); a row is given as"
#eval IO.println "(number of entries 2, number of entries 3)"
#eval IO.println (showBlocks 9 blocks9)
#eval IO.println (showBlocks 10 blocks10)
#eval IO.println (showBlocks 11 blocks11)
