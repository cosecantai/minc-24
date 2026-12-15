/-
Lemma 11.3 (small excess): completeness of the enumeration of the rectangles.
-/
import Minc24.Structural.Sec11.SmallExcess.Check

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess

open Finset

/-! ### Entries `≥ 2` and the excess -/

theorem sum_range_excRow : ∀ a : List ℕ, ∑ j ∈ range a.length, (a.getD j 0 - 1) = excRow a
  | [] => by simp [excRow]
  | x :: a => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_range_excRow a]
    simp [excRow, add_comm]

theorem sum_getD_le_excRow (a : List ℕ) (S : Finset ℕ) :
    ∑ j ∈ S, (a.getD j 0 - 1) ≤ excRow a := by
  rw [← sum_range_excRow a]
  have h1 : ∑ j ∈ S, (a.getD j 0 - 1) = ∑ j ∈ S.filter (· < a.length), (a.getD j 0 - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.mp h)]
      rfl
  rw [h1]
  exact Finset.sum_le_sum_of_subset (fun j hj => by
    simpa using (Finset.mem_filter.mp hj).2)

/-- Columns with an entry `≥ 2` in the row `a` use up the excess of the row. -/
theorem cover_row (a : List ℕ) (S : List ℕ) (hS : S.Nodup) (h : ∀ j ∈ S, 2 ≤ a.getD j 0) :
    S.length ≤ excRow a := by
  rw [← List.toFinset_card_of_nodup hS, Finset.card_eq_sum_ones]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (sum_getD_le_excRow a S.toFinset)
  have := h j (List.mem_toFinset.mp hj)
  omega

/-- Columns with an entry `≥ 2` in one of the rows `Y` use up the excess of these rows. -/
theorem cover_le : ∀ (Y : List (ℕ × List ℕ)) (S : List ℕ), S.Nodup →
    (∀ j ∈ S, ∃ y ∈ Y, 2 ≤ y.2.getD j 0) → (∀ y ∈ Y, excRow y.2 ≤ y.1) →
    S.length ≤ (Y.map Prod.fst).sum
  | [], S, _, h, _ => by
    rcases S with _ | ⟨j, S⟩
    · simp
    · obtain ⟨y, hy, _⟩ := h j List.mem_cons_self
      simp at hy
  | y :: Y, S, hS, h, he => by
    have h1 : (S.filter fun j => decide (2 ≤ y.2.getD j 0)).length ≤ y.1 :=
      le_trans (cover_row y.2 _ (hS.filter _) (fun j hj => by
        simpa using (List.mem_filter.mp hj).2)) (he y List.mem_cons_self)
    have h2 : (S.filter fun j => decide (y.2.getD j 0 < 2)).length ≤ (Y.map Prod.fst).sum := by
      refine cover_le Y _ (hS.filter _) (fun j hj => ?_)
        (fun y' hy' => he y' (List.mem_cons_of_mem _ hy'))
      obtain ⟨hj1, hj2⟩ := List.mem_filter.mp hj
      obtain ⟨y', hy', hy2⟩ := h j hj1
      rcases List.mem_cons.mp hy' with rfl | hy'
      · simp only [decide_eq_true_eq] at hj2; omega
      · exact ⟨y', hy', hy2⟩
    have h3 : S.length = (S.filter fun j => decide (2 ≤ y.2.getD j 0)).length
        + (S.filter fun j => decide (y.2.getD j 0 < 2)).length := by
      have := List.length_eq_length_filter_add (l := S) (fun j => decide (2 ≤ y.2.getD j 0))
      rw [this]
      congr 2
      refine List.filter_congr fun j _ => ?_
      rw [← decide_not]
      exact decide_eq_decide.mpr Nat.not_le
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ### Lists in the order of the candidates -/

/-- `Y` consists of rows of `cs`, in the order of `cs` (with repetitions). -/
def Ord : List (ℕ × List ℕ) → List (ℕ × List ℕ) → Prop
  | _, [] => True
  | cs, a :: Y => ∃ pre rest, cs = pre ++ a :: rest ∧ Ord (a :: rest) Y

theorem ord_drop (C : List (ℕ × List ℕ)) : ∀ (Y : List (ℕ × List ℕ)) (s : ℕ),
    (∀ y ∈ Y, y ∈ C ∧ s ≤ C.idxOf y) → Y.Pairwise (fun y y' => C.idxOf y ≤ C.idxOf y') →
    Ord (C.drop s) Y
  | [], _, _, _ => trivial
  | a :: Y, s, h, hp => by
    obtain ⟨haC, hsa⟩ := h a List.mem_cons_self
    have hlt : C.idxOf a < C.length := List.idxOf_lt_length_of_mem haC
    obtain ⟨hpa, hpY⟩ := List.pairwise_cons.mp hp
    have hdrop : C.drop (C.idxOf a) = a :: C.drop (C.idxOf a + 1) := by
      rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]
    refine ⟨(C.drop s).take (C.idxOf a - s), C.drop (C.idxOf a + 1), ?_, ?_⟩
    · rw [← hdrop]
      have : C.drop (C.idxOf a) = (C.drop s).drop (C.idxOf a - s) := by
        rw [List.drop_drop]; congr 1; omega
      rw [this, List.take_append_drop]
    · rw [← hdrop]
      exact ord_drop C Y (C.idxOf a)
        (fun y hy => ⟨(h y (List.mem_cons_of_mem _ hy)).1, hpa y hy⟩) hpY

/-! ### Completeness of `seqs` -/

theorem mem_loop_of (rec : ℕ → List ℕ → List (ℕ × List ℕ) → List (List (ℕ × List ℕ)))
    (b : ℕ) (unc : List ℕ) (a : ℕ × List ℕ) (Y : List (ℕ × List ℕ)) (hab : a.1 ≤ b)
    (hlen : (unc.filter fun j => decide (a.2.getD j 0 < 2)).length ≤ b - a.1)
    (rest : List (ℕ × List ℕ))
    (hrec : Y ∈ rec (b - a.1) (unc.filter fun j => decide (a.2.getD j 0 < 2)) (a :: rest)) :
    ∀ pre : List (ℕ × List ℕ), (∀ x ∈ pre, x.1 ≤ b) →
      (a :: Y) ∈ loop rec b unc (pre ++ a :: rest)
  | [], _ => by
    simp only [List.nil_append, loop, ite_eq_left hab, ite_eq_left hlen]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨Y, hrec, rfl⟩)
  | x :: pre, hpre => by
    simp only [List.cons_append, loop, ite_eq_left (hpre x List.mem_cons_self)]
    exact List.mem_append_right _
      (mem_loop_of rec b unc a Y hab hlen rest hrec pre
        (fun x' hx' => hpre x' (List.mem_cons_of_mem _ hx')))

/-- Every list of at most `k` rows in the order of `cs`, of excess at most `b`, with an entry
`≥ 2` in every column of `unc`, is enumerated. -/
theorem mem_seqs : ∀ (k b : ℕ) (unc : List ℕ) (cs Y : List (ℕ × List ℕ)),
    cs.Pairwise (fun x y => x.1 ≤ y.1) → unc.Nodup → Y.length ≤ k → (Y.map Prod.fst).sum ≤ b →
    (∀ j ∈ unc, ∃ y ∈ Y, 2 ≤ y.2.getD j 0) → (∀ y ∈ Y, excRow y.2 ≤ y.1) → Ord cs Y →
    Y ∈ seqs k b unc cs := by
  intro k
  induction k with
  | zero =>
    intro b unc cs Y _ _ hlen _ hcov _ _
    have hY : Y = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hY
    have hunc : unc = [] := by
      rcases unc with _ | ⟨j, unc⟩
      · rfl
      · obtain ⟨y, hy, _⟩ := hcov j List.mem_cons_self
        simp at hy
    simp [seqs, hunc]
  | succ k ih =>
    intro b unc cs Y hcs hunc hlen hsum hcov hexc hord
    rcases Y with _ | ⟨a, Y⟩
    · have hunc : unc = [] := by
        rcases unc with _ | ⟨j, unc⟩
        · rfl
        · obtain ⟨y, hy, _⟩ := hcov j List.mem_cons_self
          simp at hy
      simp [seqs, hunc]
    · obtain ⟨pre, rest, rfl, hord'⟩ := hord
      simp only [List.map_cons, List.sum_cons] at hsum
      simp only [List.length_cons] at hlen
      obtain ⟨hpre, hsuf, hcross⟩ := List.pairwise_append.mp hcs
      have hcov' : ∀ j ∈ unc.filter (fun j => decide (a.2.getD j 0 < 2)),
          ∃ y ∈ Y, 2 ≤ y.2.getD j 0 := by
        intro j hj
        obtain ⟨hj1, hj2⟩ := List.mem_filter.mp hj
        obtain ⟨y, hy, hy2⟩ := hcov j hj1
        rcases List.mem_cons.mp hy with rfl | hy
        · simp only [decide_eq_true_eq] at hj2; omega
        · exact ⟨y, hy, hy2⟩
      have hexc' : ∀ y ∈ Y, excRow y.2 ≤ y.1 := fun y hy => hexc y (List.mem_cons_of_mem _ hy)
      have hlen' := cover_le Y _ (hunc.filter _) hcov' hexc'
      simp only [seqs]
      refine List.mem_append_right _ (mem_loop_of (seqs k) b unc a Y (by omega) (by omega) rest
        (ih _ _ _ _ hsuf (hunc.filter _) (by omega) (by omega) hcov' hexc' hord') pre ?_)
      intro x hx
      have := hcross x hx a List.mem_cons_self
      omega

/-! ### Chunks -/

theorem mem_loop_split (rec : ℕ → List ℕ → List (ℕ × List ℕ) → List (List (ℕ × List ℕ)))
    (b : ℕ) (unc : List ℕ) (Y : List (ℕ × List ℕ)) : ∀ (n : ℕ) (cs : List (ℕ × List ℕ)),
    Y ∈ loop rec b unc cs → Y ∈ loopN rec b unc n cs ∨ Y ∈ loop rec b unc (cs.drop n)
  | 0, cs, h => Or.inr (by simpa using h)
  | n + 1, [], h => by simp [loop] at h
  | n + 1, a :: rest, h => by
    simp only [loop, loopN, List.drop_succ_cons] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases mem_loop_split rec b unc Y n rest h with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr h
    · rcases List.mem_append.mp h with h | h
      · simp at h
      · rcases mem_loop_split rec b unc Y n rest h with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr h
    · simp at h

/-- All rectangles with `c` columns whose first row is one of the candidates after the first `s`
ones pass the test. -/
def AllGood (c s : ℕ) : Prop :=
  ∀ Y ∈ loop (seqs 3) 4 (List.range c) ((cands c).drop s),
    colOK c (Y.map Prod.snd) = true → good c (Y.map Prod.snd) = true

theorem chunk_of_take_drop (c s n a : ℕ) (h1 : chunkT c s n a = true)
    (h2 : chunkD c s n a = true) : chunk c s n = true := by
  unfold chunk chunkT chunkD at *
  rw [← List.take_append_drop a (loopN (seqs 3) 4 (List.range c) n ((cands c).drop s)),
    List.all_append, h1, h2]
  rfl

theorem allGood_of_chunk (c s n : ℕ) (h : chunk c s n = true) (h' : AllGood c (s + n)) :
    AllGood c s := by
  intro Y hY hcol
  rcases mem_loop_split _ _ _ Y n _ hY with h1 | h1
  · have := (List.all_eq_true.mp h) Y h1
    simpa [okRect, hcol] using this
  · rw [List.drop_drop] at h1
    exact h' Y h1 hcol

theorem allGood_of_drop_eq_nil (c s : ℕ) (h : (cands c).drop s = []) : AllGood c s := by
  intro Y hY
  rw [h] at hY
  simp [loop] at hY

/-! ### The candidate rows -/

theorem mem_allRows : ∀ (c : ℕ) (p : List ℕ), p.length = c → (∀ x ∈ p, x < 6) → p ∈ allRows c
  | 0, p, h, _ => by simp [allRows, List.length_eq_zero_iff.mp h]
  | c + 1, p, h, h6 => by
    rcases p with _ | ⟨x, p⟩
    · simp at h
    · simp only [allRows, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨p, mem_allRows c p (by simpa using h) (fun y hy => h6 y (List.mem_cons_of_mem _ hy)),
        x, h6 x List.mem_cons_self, rfl⟩

theorem mem_cands (c : ℕ) (p : List ℕ) (hlen : p.length = c) (h6 : ∀ x ∈ p, x < 6)
    (hs : c ≤ p.sum + 1) (he1 : 1 ≤ excRow p) (he4 : excRow p ≤ 4) :
    (excRow p, p) ∈ cands c := by
  simp only [cands, List.mem_flatMap, List.mem_filter, List.mem_map, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨excRow p, ?_, ⟨p, ⟨mem_allRows c p hlen h6, hs⟩, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem cands_pairwise (c : ℕ) : (cands c).Pairwise fun x y => x.1 ≤ y.1 := by
  simp only [cands]
  rw [List.pairwise_flatMap]
  constructor
  · intro e _
    refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    have h1 := (List.mem_filter.mp ha).2
    have h2 := (List.mem_filter.mp hb).2
    simp only [beq_iff_eq] at h1 h2
    omega
  · have key : ∀ e e' : ℕ, e ≤ e' → ∀ (rs : List (ℕ × List ℕ)),
        ∀ x ∈ rs.filter (fun x => x.1 == e), ∀ y ∈ rs.filter (fun x => x.1 == e'), x.1 ≤ y.1 := by
      intro e e' hee rs x hx y hy
      have h1 := (List.mem_filter.mp hx).2
      have h2 := (List.mem_filter.mp hy).2
      simp only [beq_iff_eq] at h1 h2
      omega
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    refine ⟨⟨key 1 2 (by norm_num) _, key 1 3 (by norm_num) _, key 1 4 (by norm_num) _⟩,
      ⟨key 2 3 (by norm_num) _, key 2 4 (by norm_num) _⟩, key 3 4 (by norm_num) _⟩

end SmallExcess
end Sec11
end Structural
end Minc24
