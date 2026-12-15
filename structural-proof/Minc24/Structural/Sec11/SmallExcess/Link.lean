/-
Lemma 11.3 (small excess): from a matrix `U` with line sums `n - 1` and excess between `1` and
`4` to its rectangle (the entries in the marked rows and columns), and the formula for `per U`
in terms of the rectangle.
-/
import Minc24.Structural.Sec11.Defs
import Minc24.Structural.Sec11.SmallExcess.Sound
import Minc24.Structural.Sec11.SmallExcess.Enum

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess

open Finset Polynomial

/-! ### Marked rows and columns -/

section Marked

variable {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ)

/-- `D = J - U`. -/
def Dm (i j : Fin n) : ℤ := 1 - (U i j : ℤ)

/-- The marked rows: those with an entry `≥ 2`. -/
noncomputable def MR : Finset (Fin n) := by
  classical exact univ.filter fun i => ∃ j, 2 ≤ U i j

/-- The marked columns: those with an entry `≥ 2`. -/
noncomputable def MC : Finset (Fin n) := by
  classical exact univ.filter fun j => ∃ i, 2 ≤ U i j

/-- `ℓ_i`: the sum of the entries of `D` in the row `i` and the unmarked columns. -/
noncomputable def ellR (i : Fin n) : ℤ := ∑ j ∈ (MC U)ᶜ, Dm U i j

/-- `ℓ'_j`: the sum of the entries of `D` in the column `j` and the unmarked rows. -/
noncomputable def ellC (j : Fin n) : ℤ := ∑ i ∈ (MR U)ᶜ, Dm U i j

variable {U}

theorem mem_MR {i : Fin n} : i ∈ MR U ↔ ∃ j, 2 ≤ U i j := by
  classical
  simp [MR]

theorem mem_MC {j : Fin n} : j ∈ MC U ↔ ∃ i, 2 ≤ U i j := by
  classical
  simp [MC]

theorem le_one_of_notMem_MR {i : Fin n} (hi : i ∉ MR U) (j : Fin n) : U i j ≤ 1 := by
  by_contra h
  exact hi (mem_MR.mpr ⟨j, by omega⟩)

theorem le_one_of_notMem_MC {j : Fin n} (hj : j ∉ MC U) (i : Fin n) : U i j ≤ 1 := by
  by_contra h
  exact hj (mem_MC.mpr ⟨i, by omega⟩)

theorem Dm_zero_or_one {i j : Fin n} (h : U i j ≤ 1) : Dm U i j = 0 ∨ Dm U i j = 1 := by
  unfold Dm
  have : U i j = 0 ∨ U i j = 1 := by omega
  rcases this with h | h <;> simp [h]

theorem Dm_nonneg {i j : Fin n} (h : U i j ≤ 1) : 0 ≤ Dm U i j := by
  rcases Dm_zero_or_one h with h | h <;> simp [h]

theorem Dm_row_sum (hU : LineSum U (n - 1)) (hn : 1 ≤ n) (i : Fin n) : ∑ j, Dm U i j = 1 := by
  have h := hU.1 i
  simp only [Dm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum, h]
  push_cast [Nat.cast_sub hn]
  ring

theorem Dm_col_sum (hU : LineSum U (n - 1)) (hn : 1 ≤ n) (j : Fin n) : ∑ i, Dm U i j = 1 := by
  have h := hU.2 j
  simp only [Dm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum, h]
  push_cast [Nat.cast_sub hn]
  ring

/-- A `0/1` vector of sum `1` has only one nonzero entry. -/
theorem unique_of_sum_one (f : Fin n → ℤ) (h01 : ∀ k, f k = 0 ∨ f k = 1) (hs : ∑ k, f k = 1)
    {a b : Fin n} (ha : f a ≠ 0) (hb : f b ≠ 0) : a = b := by
  by_contra hne
  have ha1 : f a = 1 := (h01 a).resolve_left ha
  have hb1 : f b = 1 := (h01 b).resolve_left hb
  have h1 : ∑ k ∈ ({a, b} : Finset (Fin n)), f k ≤ ∑ k, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => by rcases h01 k with h | h <;> simp [h])
  rw [Finset.sum_pair hne, ha1, hb1, hs] at h1
  omega

theorem ellR_eq (hU : LineSum U (n - 1)) (hn : 1 ≤ n) (i : Fin n) :
    ellR U i = ((∑ j ∈ MC U, U i j : ℕ) : ℤ) + 1 - (MC U).card := by
  have h := Dm_row_sum hU hn i
  rw [← Finset.sum_add_sum_compl (MC U)] at h
  have h2 : ∑ j ∈ MC U, Dm U i j = (MC U).card - ((∑ j ∈ MC U, U i j : ℕ) : ℤ) := by
    simp [Dm, Finset.sum_sub_distrib]
  unfold ellR
  linarith

theorem ellC_eq (hU : LineSum U (n - 1)) (hn : 1 ≤ n) (j : Fin n) :
    ellC U j = ((∑ i ∈ MR U, U i j : ℕ) : ℤ) + 1 - (MR U).card := by
  have h := Dm_col_sum hU hn j
  rw [← Finset.sum_add_sum_compl (MR U)] at h
  have h2 : ∑ i ∈ MR U, Dm U i j = (MR U).card - ((∑ i ∈ MR U, U i j : ℕ) : ℤ) := by
    simp [Dm, Finset.sum_sub_distrib]
  unfold ellC
  linarith

theorem ellC_nonneg (j : Fin n) : 0 ≤ ellC U j :=
  Finset.sum_nonneg fun _ hi =>
    Dm_nonneg (le_one_of_notMem_MR (Finset.mem_compl.mp hi) j)

theorem ellR_nonneg (i : Fin n) : 0 ≤ ellR U i :=
  Finset.sum_nonneg fun _ hj =>
    Dm_nonneg (le_one_of_notMem_MC (Finset.mem_compl.mp hj) i)

/-- In an unmarked column `ℓ'_j` is `0` or `1`. -/
theorem ellC_zero_or_one (hU : LineSum U (n - 1)) (hn : 1 ≤ n) {j : Fin n} (hj : j ∉ MC U) :
    ellC U j = 0 ∨ ellC U j = 1 := by
  have h := Dm_col_sum hU hn j
  rw [← Finset.sum_add_sum_compl (MR U)] at h
  have h1 : 0 ≤ ∑ i ∈ MR U, Dm U i j :=
    Finset.sum_nonneg fun i _ => Dm_nonneg (le_one_of_notMem_MC hj i)
  have h2 := ellC_nonneg (U := U) j
  unfold ellC at h2 ⊢
  omega

/-- The matching polynomial of `D` in terms of the marked rows and columns. -/
theorem matchPoly_full (hU : LineSum U (n - 1)) (hn : 1 ≤ n) (Lm Lu : List (Fin n))
    (hLu : ∀ i, i ∈ Lu ↔ i ∉ MR U) (hLund : Lu.Nodup)
    (hnd : (Lm ++ Lu).Nodup) :
    matchPoly (Dm U) (Lm ++ Lu) univ
      = (∏ j ∈ (MC U)ᶜ, (1 + C (ellC U j) * X))
        * matchSum (fun i => 1 + C (ellR U i) * X) (fun j => 1 + C (ellC U j) * X)
            (fun i j => C (Dm U i j) * X) Lm (MC U) := by
  have hw : ∀ i j : Fin n, C (Dm U i j) * (X : ℤ[X]) ≠ 0 → Dm U i j ≠ 0 := by
    intro i j h hc
    exact h (by rw [hc]; simp)
  have h1 : ∀ T : Finset (Fin n),
      matchSum (fun _ => (1 : ℤ[X])) (fun _ => 1) (fun i j => C (Dm U i j) * X) Lu T
        = ∏ j ∈ T, (1 + C (ellC U j) * X) := by
    intro T
    rw [matchSum_pendant]
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      have hfs : Lu.toFinset = (MR U)ᶜ := by
        ext i; simp [hLu]
      rw [← List.sum_toFinset _ hLund, hfs, ellC, map_sum, Finset.sum_mul]
    · intro i hi
      refine ⟨rfl, fun j j' h h' => ?_⟩
      have hi' : i ∉ MR U := (hLu i).mp hi
      exact unique_of_sum_one (fun k => Dm U i k)
        (fun k => Dm_zero_or_one (le_one_of_notMem_MR hi' k)) (Dm_row_sum hU hn i)
        (hw i j h) (hw i j' h')
  have h2 := matchSum_reduce (fun _ : Fin n => (1 : ℤ[X])) (fun _ : Fin n => (1 : ℤ[X]))
    (fun i j => C (Dm U i j) * X) (fun j => 1 + C (ellC U j) * X) Lu (MC U)ᶜ h1 Lm (MC U) hnd
    disjoint_compl_right (by
      intro i _ j hj h
      refine ⟨rfl, fun i' _ hne => ?_⟩
      by_contra hc
      exact hne (unique_of_sum_one (fun k => Dm U k j)
        (fun k => Dm_zero_or_one (le_one_of_notMem_MC (Finset.mem_compl.mp hj) k))
        (Dm_col_sum hU hn j) (hw i' j hc) (hw i j h)))
  rw [Finset.union_compl] at h2
  rw [matchPoly, h2]
  congr 2
  funext i
  rw [ellR, map_sum, Finset.sum_mul]

end Marked

/-! ### Lists -/

theorem map_getD_idxOf {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) {j : α} (hj : j ∈ l)
    (d : ℕ) : (l.map f).getD (l.idxOf j) d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hj]
  rfl

theorem range_map_eq {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (h : ℕ → ℤ) :
    (List.range l.length).map h = l.map fun j => h (l.idxOf j) := by
  apply List.ext_getElem
  · simp
  · intro a h1 h2
    simp [hnd.idxOf_getElem]

/-! ### The rectangle of `U` -/

section Rect

variable {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ)

/-- The list of the marked columns. -/
noncomputable def Cl : List (Fin n) := (MC U).toList

/-- The entries of the row `i` in the marked columns. -/
noncomputable def pat (i : Fin n) : List ℕ := (Cl U).map fun j => U i j

/-- The row of the rectangle with its excess. -/
noncomputable def prow (i : Fin n) : ℕ × List ℕ := (excRow (pat U i), pat U i)

/-- The position of the row among the candidates. -/
noncomputable def rowKey (i : Fin n) : ℕ := (cands (MC U).card).idxOf (prow U i)

/-- The list of the marked rows, in the order of the candidates. -/
noncomputable def Lm : List (Fin n) :=
  (MR U).toList.mergeSort fun i i' => decide (rowKey U i ≤ rowKey U i')

variable {U}

theorem nodup_Cl : (Cl U).Nodup := Finset.nodup_toList _

theorem mem_Cl {j : Fin n} : j ∈ Cl U ↔ j ∈ MC U := Finset.mem_toList

theorem length_Cl : (Cl U).length = (MC U).card := Finset.length_toList _

theorem sum_Cl {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((Cl U).map f).sum = ∑ j ∈ MC U, f j := Finset.sum_map_toList _ _

theorem perm_Lm : (Lm U).Perm (MR U).toList := List.mergeSort_perm _ _

theorem nodup_Lm : (Lm U).Nodup := perm_Lm.nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_Lm {i : Fin n} : i ∈ Lm U ↔ i ∈ MR U := by
  rw [perm_Lm.mem_iff, Finset.mem_toList]

theorem length_Lm : (Lm U).length = (MR U).card := by
  rw [perm_Lm.length_eq, Finset.length_toList]

theorem sum_Lm {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((Lm U).map f).sum = ∑ i ∈ MR U, f i := by
  rw [(perm_Lm.map f).sum_eq, Finset.sum_map_toList]

theorem pairwise_Lm : (Lm U).Pairwise fun i i' => rowKey U i ≤ rowKey U i' := by
  have := List.pairwise_mergeSort (le := fun i i' => decide (rowKey U i ≤ rowKey U i'))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (MR U).toList
  exact this.imp (fun h => by simpa using h)

theorem length_pat (i : Fin n) : (pat U i).length = (MC U).card := by
  rw [pat, List.length_map, length_Cl]

theorem pat_getD (i : Fin n) {j : Fin n} (hj : j ∈ MC U) (d : ℕ) :
    (pat U i).getD ((Cl U).idxOf j) d = U i j :=
  map_getD_idxOf _ _ (mem_Cl.mpr hj) d

theorem sum_pat (i : Fin n) : (pat U i).sum = ∑ j ∈ MC U, U i j := by
  rw [pat, sum_Cl]

/-- The entries of `U` outside the marked columns have no excess. -/
theorem sum_MC_excess (i : Fin n) : ∑ j ∈ MC U, (U i j - 1) = ∑ j, (U i j - 1) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have := le_one_of_notMem_MC hj i
  omega

theorem excRow_pat (i : Fin n) : excRow (pat U i) = ∑ j, (U i j - 1) := by
  rw [← sum_MC_excess, excRow, pat, List.map_map, sum_Cl]
  rfl

theorem sum_MR_excess : ∑ i ∈ MR U, ∑ j, (U i j - 1) = excess U := by
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  have := le_one_of_notMem_MR hi j
  omega

theorem entry_le (i j : Fin n) : U i j - 1 ≤ excess U :=
  le_trans (Finset.single_le_sum (f := fun j => U i j - 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun i => ∑ j, (U i j - 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

theorem one_le_rowExcess {i : Fin n} (hi : i ∈ MR U) : 1 ≤ ∑ j, (U i j - 1) := by
  obtain ⟨j, hj⟩ := mem_MR.mp hi
  have h2 : U i j - 1 ≤ ∑ j, (U i j - 1) :=
    Finset.single_le_sum (f := fun j => U i j - 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  omega

theorem rowExcess_le (i : Fin n) : ∑ j, (U i j - 1) ≤ excess U :=
  Finset.single_le_sum (f := fun i => ∑ j, (U i j - 1)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem card_MR_le : (MR U).card ≤ excess U := by
  rw [← sum_MR_excess, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => one_le_rowExcess hi

theorem card_MC_le : (MC U).card ≤ excess U := by
  have h1 : excess U = ∑ j, ∑ i, (U i j - 1) := Finset.sum_comm
  rw [h1, Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    (Finset.sum_le_sum_of_subset (Finset.subset_univ (MC U)))
  obtain ⟨i, hi⟩ := mem_MC.mp hj
  have h2 : U i j - 1 ≤ ∑ i, (U i j - 1) :=
    Finset.single_le_sum (f := fun i => U i j - 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

theorem exists_two_le (hE : 1 ≤ excess U) : ∃ i j, 2 ≤ U i j := by
  by_contra h
  have : excess U = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have : ¬ 2 ≤ U i j := fun hc => h ⟨i, j, hc⟩
    omega
  omega

theorem one_le_card_MC (hE : 1 ≤ excess U) : 1 ≤ (MC U).card := by
  obtain ⟨i, j, h⟩ := exists_two_le hE
  exact Finset.card_pos.mpr ⟨j, mem_MC.mpr ⟨i, h⟩⟩

theorem one_le_card_MR (hE : 1 ≤ excess U) : 1 ≤ (MR U).card := by
  obtain ⟨i, j, h⟩ := exists_two_le hE
  exact Finset.card_pos.mpr ⟨i, mem_MR.mpr ⟨j, h⟩⟩

theorem one_le_n (hE : 1 ≤ excess U) : 1 ≤ n := by
  obtain ⟨i, _, _⟩ := exists_two_le hE
  exact Nat.one_le_of_lt i.2

end Rect

/-! ### The rectangle is enumerated -/

section Enumerated

variable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℕ}

theorem exists_idx {a : ℕ} (ha : a < (MC U).card) : ∃ j ∈ MC U, (Cl U).idxOf j = a := by
  have ha' : a < (Cl U).length := by rw [length_Cl]; exact ha
  exact ⟨(Cl U)[a], mem_Cl.mp (List.getElem_mem ha'), nodup_Cl.idxOf_getElem a ha'⟩

theorem idx_lt {j : Fin n} (hj : j ∈ MC U) : (Cl U).idxOf j < (MC U).card := by
  rw [← length_Cl]
  exact List.idxOf_lt_length_of_mem (mem_Cl.mpr hj)

/-- The column sums of the rectangle. -/
theorem colsum_rect {j : Fin n} (hj : j ∈ MC U) :
    ((((Lm U).map (pat U)).map fun row => row.getD ((Cl U).idxOf j) 0).sum)
      = ∑ i ∈ MR U, U i j := by
  rw [List.map_map, ← sum_Lm]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact pat_getD i hj 0

theorem colsum_rect_int {j : Fin n} (hj : j ∈ MC U) :
    ((((Lm U).map (pat U)).map fun row => ((row.getD ((Cl U).idxOf j) 0 : ℕ) : ℤ)).sum)
      = ((∑ i ∈ MR U, U i j : ℕ) : ℤ) := by
  rw [List.map_map, Nat.cast_sum, ← sum_Lm]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show ((pat U i).getD _ 0 : ℤ) = _
  rw [pat_getD i hj 0]

theorem prow_mem_cands (hU : LineSum U (n - 1)) (hE4 : excess U ≤ 4) (hn : 1 ≤ n) {i : Fin n}
    (hi : i ∈ MR U) : prow U i ∈ cands (MC U).card := by
  refine mem_cands _ _ (length_pat i) (fun x hx => ?_) ?_ ?_ ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    have := entry_le (U := U) i j
    omega
  · have h1 := ellR_eq hU hn i
    have h2 := ellR_nonneg (U := U) i
    rw [sum_pat]
    omega
  · rw [excRow_pat]; exact one_le_rowExcess hi
  · rw [excRow_pat]; exact le_trans (rowExcess_le i) hE4

theorem rect_mem_loop (hU : LineSum U (n - 1)) (hE1 : 1 ≤ excess U) (hE4 : excess U ≤ 4) :
    (Lm U).map (prow U)
      ∈ loop (seqs 3) 4 (List.range (MC U).card) ((cands (MC U).card).drop 0) := by
  have hn := one_le_n hE1
  have hmem : ∀ y ∈ (Lm U).map (prow U), y ∈ cands (MC U).card := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact prow_mem_cands hU hE4 hn (mem_Lm.mp hi)
  have h := mem_seqs 4 4 (List.range (MC U).card) (cands (MC U).card) ((Lm U).map (prow U))
    (cands_pairwise _) List.nodup_range
    (by rw [List.length_map, length_Lm]; exact le_trans card_MR_le hE4)
    (by
      rw [List.map_map, sum_Lm]
      have : ∀ i ∈ MR U, (Prod.fst ∘ prow U) i = ∑ j, (U i j - 1) := fun i _ => excRow_pat i
      rw [Finset.sum_congr rfl this, sum_MR_excess]
      exact hE4)
    (by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := exists_idx (List.mem_range.mp ha)
      obtain ⟨i, hi⟩ := mem_MC.mp hj
      refine ⟨prow U i, List.mem_map.mpr ⟨i, mem_Lm.mpr (mem_MR.mpr ⟨j, hi⟩), rfl⟩, ?_⟩
      show 2 ≤ (pat U i).getD _ 0
      rw [pat_getD i hj]
      exact hi)
    (by
      intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact le_refl _)
    (by
      have := ord_drop (cands (MC U).card) ((Lm U).map (prow U)) 0
        (fun y hy => ⟨hmem y hy, Nat.zero_le _⟩)
        (List.pairwise_map.mpr pairwise_Lm)
      simpa using this)
  rw [List.drop_zero]
  simp only [seqs] at h
  rcases List.mem_append.mp h with h | h
  · have hc := one_le_card_MC hE1
    have : (List.range (MC U).card).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h0
      have := congrArg List.length h0
      rw [List.length_range, List.length_nil] at this
      omega
    simp [this] at h
  · exact h

theorem rect_colOK (hU : LineSum U (n - 1)) (hE1 : 1 ≤ excess U) :
    colOK (MC U).card ((Lm U).map (pat U)) = true := by
  have hn := one_le_n hE1
  simp only [colOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro a ha
  obtain ⟨j, hj, rfl⟩ := exists_idx ha
  rw [colsum_rect hj, List.length_map, length_Lm]
  have h1 := ellC_eq hU hn j
  have h2 := ellC_nonneg (U := U) j
  omega

end Enumerated

/-! ### The formula for the permanent -/

section Formula

variable {n : ℕ} {U : Matrix (Fin n) (Fin n) ℕ}

theorem colL_getD (hU : LineSum U (n - 1)) (hn : 1 ≤ n) {j : Fin n} (hj : j ∈ MC U) :
    (colL (MC U).card ((Lm U).map (pat U))).getD ((Cl U).idxOf j) 0 = ellC U j := by
  have hlt := idx_lt hj
  rw [colL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  rw [colsum_rect_int hj, List.length_map, length_Lm, ellC_eq hU hn j]

theorem colL_sum (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    (colL (MC U).card ((Lm U).map (pat U))).sum = ∑ j ∈ MC U, ellC U j := by
  rw [← sum_Cl]
  congr 1
  apply List.ext_getElem
  · simp [colL, length_Cl]
  · intro a h1 h2
    have ha : a < (MC U).card := by simpa [colL] using h1
    obtain ⟨j, hj, rfl⟩ := exists_idx ha
    have h3 := colL_getD hU hn hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at h3
    simp only [Option.getD_some] at h3
    rw [h3, List.getElem_map, List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_Cl.mpr hj))]

/-- The sum over the matchings of the marked rows and columns is the polynomial computed by the
checker from the rectangle. -/
theorem matchSum_rect (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    matchSum (fun i => 1 + C (ellR U i) * X) (fun j => 1 + C (ellC U j) * X)
        (fun i j => C (Dm U i j) * X) (Lm U) (MC U)
      = toPoly (Fc (MC U).card (colL (MC U).card ((Lm U).map (pat U))) ((Lm U).map (pat U))
          (List.range (MC U).card)) := by
  rw [toPoly_Fc _ _ _ _ List.nodup_range]
  have himg : (MC U).image (fun j => (Cl U).idxOf j) = (List.range (MC U).card).toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact idx_lt hj
    · intro ha; exact exists_idx ha
  rw [← himg]
  refine matchSum_map _ _ _ _ _ _ (pat U) (fun j => (Cl U).idxOf j) (Lm U) (MC U) ?_ ?_ ?_ ?_
  · intro j hj j' _ h
    exact (List.idxOf_inj (mem_Cl.mpr hj)).mp h
  · intro i _
    rw [uC, rowL, sum_pat, ellR_eq hU hn i]
  · intro j hj
    rw [vC, colL_getD hU hn hj]
  · intro i _ j hj
    rw [wC, pat_getD i hj, Dm]

/-- The number of the unmarked columns with `ℓ'_j = 1` (the isolated pairs). -/
noncomputable def tPairs (U : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ((MC U)ᶜ.filter fun j => ellC U j = 1).card

theorem prod_compl (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    ∏ j ∈ (MC U)ᶜ, (1 + C (ellC U j) * X) = (1 + X : ℤ[X]) ^ tPairs U := by
  rw [tPairs, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j hj => ?_
  rcases ellC_zero_or_one hU hn (Finset.mem_compl.mp hj) with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem sum_compl (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    ∑ j ∈ (MC U)ᶜ, ellC U j = tPairs U := by
  rw [tPairs, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases ellC_zero_or_one hU hn (Finset.mem_compl.mp hj) with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem sum_ellC (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    ∑ j, ellC U j = (n : ℤ) - (MR U).card := by
  simp only [ellC]
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => Dm_row_sum hU hn i)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by
    simpa using Finset.card_le_univ (MR U))]

/-- `n = t + m`, where `m` is the size of the core computed from the rectangle. -/
theorem size_eq (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    tPairs U + ((((Lm U).map (pat U)).length : ℤ)
      + (colL (MC U).card ((Lm U).map (pat U))).sum).toNat = n := by
  have h1 := sum_ellC hU hn
  rw [← Finset.sum_add_sum_compl (MC U), sum_compl hU hn] at h1
  rw [colL_sum hU hn, List.length_map, length_Lm]
  have h2 : 0 ≤ ∑ j ∈ MC U, ellC U j := Finset.sum_nonneg fun j _ => ellC_nonneg j
  omega

/-- The permanent in terms of the rectangle. -/
theorem permanent_rect (hU : LineSum U (n - 1)) (hn : 1 ≤ n) :
    (U.permanent : ℤ) = Phi n ((1 + X) ^ tPairs U
      * toPoly (Fc (MC U).card (colL (MC U).card ((Lm U).map (pat U))) ((Lm U).map (pat U))
          (List.range (MC U).card))) := by
  have hLu : ∀ i, i ∈ (MR U)ᶜ.toList ↔ i ∉ MR U := fun i => by
    rw [Finset.mem_toList, Finset.mem_compl]
  have hnd : (Lm U ++ (MR U)ᶜ.toList).Nodup := by
    refine List.Nodup.append nodup_Lm (Finset.nodup_toList _) ?_
    intro i h1 h2
    exact ((hLu i).mp h2) (mem_Lm.mp h1)
  have hall : ∀ i, i ∈ Lm U ++ (MR U)ᶜ.toList := by
    intro i
    by_cases hi : i ∈ MR U
    · exact List.mem_append_left _ (mem_Lm.mpr hi)
    · exact List.mem_append_right _ ((hLu i).mpr hi)
  rw [permanent_eq_Phi U _ hnd hall]
  have := matchPoly_full hU hn (Lm U) (MR U)ᶜ.toList hLu (Finset.nodup_toList _) hnd
  rw [prod_compl hU hn, matchSum_rect hU hn] at this
  rw [← this]
  rfl

end Formula

end SmallExcess
end Sec11
end Structural
end Minc24
