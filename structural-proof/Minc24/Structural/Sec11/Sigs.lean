/-
Section 11, blocks: the enumeration of the signatures of a block type, its completeness, and the
reduction of a signature to a representative under permutations of the rows.

* `sigs n b` is the list of all signatures of the block type `b` at order `n` (one arrangement of
  the columns for every multiset of columns), `sigs_complete` its completeness.
* `reduces n B B' π` tests that `B'` is `B` with the rows listed in the order `π` and the columns
  permuted; `reducesInv n B B' ψ` is the same test with the inverse permutation `ψ` (row `a` of
  `B` is row `ψ[a]` of `B'`), which is cheaper to evaluate.
* `blockCert_of_sigs` is the assembly: certificates for all signatures give the statement on the
  block.
-/
import Minc24.Structural.Sec11.Sigs.Complete
import Minc24.Structural.Sec11.Sigs.ReduceSound

namespace Minc24
namespace Structural
namespace Sec11

open Finset Sig

/-! ## Completeness -/

theorem Sig.rowT_of_rowHas {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) (t h : ℕ)
    (hU : LineSum U (n - 1)) (hr : RowHas U i t h) :
    RowT n (List.ofFn fun j => U i j) (t, h) := by
  obtain ⟨h2, h3, hle⟩ := hr
  have hle' : ∀ x ∈ List.ofFn (fun j => U i j), x ≤ 3 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hle j
  have hsum := sum_le3 _ hle'
  have hlen := length_le3 _ hle'
  rw [List.sum_ofFn, hU.1 i] at hsum
  rw [List.length_ofFn] at hlen
  have c2 : (List.ofFn fun j => U i j).count 2 = t := by rw [List.count_ofFn]; exact h2
  have c3 : (List.ofFn fun j => U i j).count 3 = h := by rw [List.count_ofFn]; exact h3
  have hn : 0 < n := i.pos
  exact ⟨List.length_ofFn, by omega, c2, c3, hle'⟩

/-- Completeness of the enumeration: after a permutation of the columns, the rows of a block of
type `b` are one of the signatures. -/
theorem sigs_complete (n : ℕ) (b : List (ℕ × ℕ)) (U : Matrix (Fin n) (Fin n) ℕ)
    (ρ : Fin b.length → Fin n) (hU : LineSum U (n - 1)) (_hρ : Function.Injective ρ)
    (h : ∀ a, RowHas U (ρ a) (b.get a).1 (b.get a).2) :
    ∃ σ : Equiv.Perm (Fin n), ∃ B ∈ sigs n b, IsBlock (U.submatrix id σ) ρ B := by
  -- the rows of the block, as lists
  set T : List (List ℕ) := List.ofFn fun a : Fin b.length => List.ofFn fun j => U (ρ a) j with hT
  have hTlen : T.length = b.length := by simp [hT]
  have hF : List.Forall₂ (RowT n) T b := by
    rw [List.forall₂_iff_get]
    refine ⟨hTlen, fun i h1 h2 => ?_⟩
    have := Sig.rowT_of_rowHas U (ρ ⟨i, h2⟩) _ _ hU (h ⟨i, h2⟩)
    simpa [hT] using this
  obtain ⟨B, hB, hBlen, hperm⟩ :=
    sigsR_complete n b.reverse T.reverse (List.forall₂_reverse_iff.2 hF)
  rw [List.reverse_reverse, cols_eq_ofFn, cols_eq_ofFn] at hperm
  obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn_perm _ _ hperm
  rw [List.length_reverse] at hBlen
  refine ⟨σ, B, hB, hBlen, fun a j => ?_⟩
  have h1 := congrArg (fun l : List ℕ => l.getD a 0) (hσ j)
  have ha : (a : ℕ) < B.length := by rw [hBlen]; exact a.2
  have ha' : (a : ℕ) < T.length := by rw [hTlen]; exact a.2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem ha', Option.map_some, Option.getD_some] at h1
  have e1 : B.getD a [] = B[(a : ℕ)] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  rw [e1, List.getD_eq_getElem?_getD, h1]
  simp [hT]

/-! ## Permutations of the columns -/

theorem lineSum_submatrix (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n))
    (d : ℕ) : LineSum U d → LineSum (U.submatrix id σ) d := by
  rintro ⟨h1, h2⟩
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [← h1 i]
    exact Equiv.sum_comp σ fun j => U i j
  · rw [← h2 (σ j)]
    rfl

theorem permanent_submatrix_col (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n)) : (U.submatrix id σ).permanent = U.permanent :=
  Matrix.permanent_permute_rows σ U

/-! ## Assembly -/

/-- Certificates for all signatures of the block type `b` give the statement on the block. -/
theorem blockCert_of_sigs (n : ℕ) (b : List (ℕ × ℕ))
    (H : ∀ B ∈ sigs n b, ∀ (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin b.length → Fin n),
        LineSum U (n - 1) → Function.Injective ρ → IsBlock U ρ B →
        numDerangements n < U.permanent) :
    BlockCertStatement n b := by
  rintro U hU ⟨ρ, hρ, h⟩
  obtain ⟨σ, B, hB, hblk⟩ := sigs_complete n b U ρ hU hρ h
  have := H B hB (U.submatrix id σ) ρ (lineSum_submatrix n U σ _ hU) hρ hblk
  rwa [permanent_submatrix_col] at this

/-- A certificate for `B'` gives a certificate for every signature that reduces to `B'`
(inverse-permutation form of the test). -/
theorem cert_of_reducesInv (n : ℕ) (B B' : List (List ℕ)) (ψ : List ℕ)
    (h : reducesInv n B B' ψ = true) {r : ℕ}
    (H : ∀ (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n),
        LineSum U (n - 1) → Function.Injective ρ → IsBlock U ρ B' →
        numDerangements n < U.permanent)
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n) (hU : LineSum U (n - 1))
    (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) : numDerangements n < U.permanent := by
  obtain ⟨σ, ρ', hρ', hB'⟩ := reducesInv_sound n B B' ψ h U ρ hρ hB
  have := H (U.submatrix id σ) ρ' (lineSum_submatrix n U σ _ hU) hρ' hB'
  rwa [permanent_submatrix_col] at this

/-- A certificate for `B'` gives a certificate for every signature that reduces to `B'`. -/
theorem cert_of_reduces (n : ℕ) (B B' : List (List ℕ)) (π : List ℕ)
    (h : reduces n B B' π = true) {r : ℕ}
    (H : ∀ (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n),
        LineSum U (n - 1) → Function.Injective ρ → IsBlock U ρ B' →
        numDerangements n < U.permanent)
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n) (hU : LineSum U (n - 1))
    (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) : numDerangements n < U.permanent :=
  cert_of_reducesInv n B B' _ h H U ρ hU hρ hB

/-! ## The enumeration in pieces

For a long block type the list `sigs n (b ++ [p])` is the concatenation of the lists
`sigExt n p s`, `s ∈ sigStates n b`: a statement on all signatures can be checked piece by
piece. -/

theorem sigs_concat (n : ℕ) (b : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    sigs n (b ++ [p]) = (sigStates n b).flatMap (sigExt n p) := by
  unfold sigs sigStates
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, sigsR_cons]
  rfl

theorem mem_sigs_concat (n : ℕ) (b : List (ℕ × ℕ)) (p : ℕ × ℕ) (B : List (List ℕ)) :
    B ∈ sigs n (b ++ [p]) ↔ ∃ s ∈ sigStates n b, B ∈ sigExt n p s := by
  rw [sigs_concat, List.mem_flatMap]

/-- A property of all signatures of `b ++ [p]`, checked piece by piece. -/
theorem forall_sigs_concat (n : ℕ) (b : List (ℕ × ℕ)) (p : ℕ × ℕ) (P : List (List ℕ) → Prop)
    (h : ∀ s ∈ sigStates n b, ∀ B ∈ sigExt n p s, P B) : ∀ B ∈ sigs n (b ++ [p]), P B := by
  intro B hB
  obtain ⟨s, hs, hBs⟩ := (mem_sigs_concat n b p B).1 hB
  exact h s hs B hBs

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.sigs_complete
#print axioms Minc24.Structural.Sec11.reduces_sound
#print axioms Minc24.Structural.Sec11.reducesInv_sound
#print axioms Minc24.Structural.Sec11.blockCert_of_sigs
#print axioms Minc24.Structural.Sec11.cert_of_reduces
#print axioms Minc24.Structural.Sec11.forall_sigs_concat
