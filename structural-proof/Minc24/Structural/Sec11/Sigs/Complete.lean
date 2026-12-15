/-
Section 11, blocks: completeness of the enumeration of the signatures.
-/
import Minc24.Structural.Sec11.Sigs.Enum

namespace Minc24
namespace Structural
namespace Sec11
namespace Sig

/-! ## The accumulators -/

section acc
variable {α : Type}

theorem loop_acc (f : ℕ → List α → List α) (hf : ∀ i out, f i out = f i [] ++ out) (k : ℕ)
    (out : List α) : loop f k out = loop f k [] ++ out := by
  induction k generalizing out with
  | zero => rw [loop_zero, loop_zero, hf]
  | succ k ih =>
    rw [loop_succ, loop_succ, ih, ih (f (k + 1) []), hf (k + 1) out, List.append_assoc]

theorem loop_nil (f : ℕ → List α → List α) (hf : ∀ i out, f i out = f i [] ++ out) (k : ℕ) :
    loop f k [] = (List.range (k + 1)).flatMap fun i => f i [] := by
  induction k with
  | zero => simp [loop_zero]
  | succ k ih =>
    rw [loop_succ, loop_acc f hf, ih, List.range_succ (n := k + 1), List.flatMap_append]
    simp

theorem mem_loop (f : ℕ → List α → List α) (hf : ∀ i out, f i out = f i [] ++ out) {k i : ℕ}
    (hi : i ≤ k) {x : α} (hx : x ∈ f i []) (out : List α) : x ∈ loop f k out := by
  rw [loop_acc f hf, loop_nil f hf]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), hx⟩)

theorem stepH_acc {k : Cont α}
    (hk : ∀ z t h cap S R out, k z t h cap S R out = k z t h cap S R [] ++ out)
    (m z t h cap : ℕ) (accS accR : List ℕ) (zz tt hh : ℕ) (out : List α) :
    stepH k m z t h cap accS accR zz tt hh out = stepH k m z t h cap accS accR zz tt hh [] ++ out := by
  unfold stepH
  cases Nat.ble (Nat.add (Nat.add (Nat.sub z zz) (Nat.sub t tt)) (Nat.sub h hh)) cap with
  | false => simp
  | true => simp only [sel_true]; exact hk _ _ _ _ _ _ _

theorem stepT_acc {k : Cont α}
    (hk : ∀ z t h cap S R out, k z t h cap S R out = k z t h cap S R [] ++ out)
    (m z t h cap : ℕ) (accS accR : List ℕ) (zz tt : ℕ) (out : List α) :
    stepT k m z t h cap accS accR zz tt out = stepT k m z t h cap accS accR zz tt [] ++ out :=
  loop_acc _ (fun hh out => stepH_acc hk m z t h cap accS accR zz tt hh out) _ _

theorem stepZ_acc {k : Cont α}
    (hk : ∀ z t h cap S R out, k z t h cap S R out = k z t h cap S R [] ++ out)
    (m z t h cap : ℕ) (accS accR : List ℕ) (zz : ℕ) (out : List α) :
    stepZ k m z t h cap accS accR zz out = stepZ k m z t h cap accS accR zz [] ++ out :=
  loop_acc _ (fun tt out => stepT_acc hk m z t h cap accS accR zz tt out) _ _

theorem splitRow_acc (mk : List ℕ → List ℕ → α) (l : List ℕ) :
    ∀ z t h cap S R out, splitRow mk l z t h cap S R out = splitRow mk l z t h cap S R [] ++ out := by
  induction l with
  | nil => intro z t h cap S R out; simp [splitRow_nil]
  | cons m ms ih =>
    intro z t h cap S R out
    rw [splitRow_cons, splitRow_cons]
    cases Nat.beq (Nat.add (Nat.add z t) h) 0 with
    | true => simp
    | false =>
      simp only [sel_false]
      exact loop_acc _ (fun zz out => stepZ_acc ih m z t h _ S R zz out) _ _

/-- One step of the enumeration contains the branch with `zz` zeros, `tt` twos and `hh` threes
in the current group. -/
theorem mem_step {k : Cont α}
    (hk : ∀ z t h cap S R out, k z t h cap S R out = k z t h cap S R [] ++ out)
    {m z t h cap zz tt hh : ℕ} (accS accR : List ℕ) (hzz : zz ≤ min m z)
    (htt : tt ≤ min (m - zz) t) (hhh : hh ≤ min (m - zz - tt) h)
    (hcap : (z - zz) + (t - tt) + (h - hh) ≤ cap) {x : α}
    (hx : x ∈ k (z - zz) (t - tt) (h - hh) cap (sizes4 m zz tt hh accS) (piece m zz tt hh accR) [])
    (out : List α) : x ∈ loop (stepZ k m z t h cap accS accR) (nmin m z) out := by
  refine mem_loop _ (fun zz out => stepZ_acc hk m z t h cap accS accR zz out)
    (i := zz) (by rw [nmin_eq]; exact hzz) ?_ out
  refine mem_loop _ (fun tt out => stepT_acc hk m z t h cap accS accR zz tt out)
    (i := tt) (by rw [nmin_eq]; exact htt) ?_ []
  refine mem_loop _ (fun hh out => stepH_acc hk m z t h cap accS accR zz tt hh out)
    (i := hh) (by rw [nmin_eq]; exact hhh) ?_ []
  unfold stepH
  have hb : Nat.ble (Nat.add (Nat.add (Nat.sub z zz) (Nat.sub t tt)) (Nat.sub h hh)) cap = true :=
    Nat.ble_eq_true_of_le hcap
  rw [hb, sel_true]
  exact hx

theorem foldr_acc {β : Type} (f : β → List α → List α) (hf : ∀ s out, f s out = f s [] ++ out)
    (l : List β) : l.foldr f [] = l.flatMap fun s => f s [] := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.foldr_cons, hf, ih, List.flatMap_cons]

end acc

/-! ## Lists of naturals with entries at most `3` -/

theorem perm_le3 (X : List ℕ) (h : ∀ x ∈ X, x ≤ 3) :
    X.Perm (List.replicate (X.count 0) 0 ++ (List.replicate (X.count 1) 1 ++
      (List.replicate (X.count 2) 2 ++ List.replicate (X.count 3) 3))) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  by_cases h0 : a = 0
  · subst h0; simp
  by_cases h1 : a = 1
  · subst h1; simp
  by_cases h2 : a = 2
  · subst h2; simp
  by_cases h3 : a = 3
  · subst h3; simp
  have : X.count a = 0 := List.count_eq_zero.2 fun ha => by have := h a ha; omega
  simp [this, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem length_le3 (X : List ℕ) (h : ∀ x ∈ X, x ≤ 3) :
    X.length = X.count 0 + X.count 1 + X.count 2 + X.count 3 := by
  have := (perm_le3 X h).length_eq
  simp only [List.length_append, List.length_replicate] at this
  omega

theorem sum_le3 (X : List ℕ) (h : ∀ x ∈ X, x ≤ 3) :
    X.sum = X.count 1 + 2 * X.count 2 + 3 * X.count 3 := by
  have := (perm_le3 X h).sum_eq
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at this
  omega

/-! ## Splitting a permutation -/

theorem perm_split_map {α β : Type} [DecidableEq α] (f : α → β) :
    ∀ (A : List β) {B : List β} {P : List α}, (P.map f).Perm (A ++ B) →
      ∃ P1 P2, P.Perm (P1 ++ P2) ∧ (P1.map f).Perm A ∧ (P2.map f).Perm B
  | [], B, P, h => ⟨[], P, by simp, by simp, by simpa using h⟩
  | a :: A, B, P, h => by
    have ha : a ∈ P.map f := h.symm.subset (by simp)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have h1 : P.Perm (p :: P.erase p) := List.perm_cons_erase hp
    have h2 : ((P.erase p).map f).Perm (A ++ B) := by
      have := (h1.map f).symm.trans h
      exact (by simpa using this : (f p :: (P.erase p).map f).Perm (f p :: (A ++ B))).cons_inv
    obtain ⟨P1, P2, h3, h4, h5⟩ := perm_split_map f A h2
    exact ⟨p :: P1, P2, h1.trans (by simpa using h3.cons p), by simpa using h4.cons (f p), h5⟩

/-! ## Groups of equal columns -/

/-- The columns given by a list of groups (multiplicity, column). -/
def expand (G : List (ℕ × List ℕ)) : List (List ℕ) := G.flatMap fun g => List.replicate g.1 g.2

/-- A column extended by a new entry. -/
def sn (c : List ℕ) (x : ℕ) : List ℕ := c ++ [x]

/-- A new group, omitted if it is empty. -/
def gcons (k : ℕ) (c : List ℕ) (G : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  if k = 0 then G else (k, c) :: G

@[simp] theorem expand_nil : expand [] = [] := rfl

theorem expand_cons (k : ℕ) (c : List ℕ) (G : List (ℕ × List ℕ)) :
    expand ((k, c) :: G) = List.replicate k c ++ expand G := rfl

theorem expand_append (G H : List (ℕ × List ℕ)) : expand (G ++ H) = expand G ++ expand H := by
  simp [expand]

theorem expand_gcons (k : ℕ) (c : List ℕ) (G : List (ℕ × List ℕ)) :
    expand (gcons k c G) = List.replicate k c ++ expand G := by
  unfold gcons
  split_ifs with h
  · subst h; simp
  · rfl

theorem map_fst_gcons (k : ℕ) (c : List ℕ) (G : List (ℕ × List ℕ)) :
    (gcons k c G).map Prod.fst = consNZ k (G.map Prod.fst) := by
  unfold gcons
  rw [consNZ_eq]
  split_ifs <;> rfl

theorem length_expand (G : List (ℕ × List ℕ)) : (expand G).length = (G.map Prod.fst).sum := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨k, c⟩ := g
    rw [expand_cons, List.length_append, ih]; simp

theorem expand_map (f : List ℕ → List ℕ) (G : List (ℕ × List ℕ)) :
    expand (G.map fun g => (g.1, f g.2)) = (expand G).map f := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨k, c⟩ := g
    rw [List.map_cons, expand_cons, expand_cons, ih]; simp

theorem expand_reverse_perm (G : List (ℕ × List ℕ)) : (expand G.reverse).Perm (expand G) :=
  (List.reverse_perm G).flatMap_right _

theorem zipWith_sn_replicate (L : List (List ℕ)) (x : ℕ) :
    List.zipWith sn L (List.replicate L.length x) = L.map fun c => sn c x := by
  induction L with
  | nil => rfl
  | cons c L ih => simp [List.replicate_succ, ih]

theorem zipWith_replicate_sn (c : List ℕ) (R : List ℕ) :
    List.zipWith sn (List.replicate R.length c) R = R.map (sn c) := by
  induction R with
  | nil => rfl
  | cons x R ih => simp [List.replicate_succ, ih]

theorem consNZ_append (k : ℕ) (s acc : List ℕ) : consNZ k (s ++ acc) = consNZ k s ++ acc := by
  rw [consNZ_eq, consNZ_eq]; split_ifs <;> rfl

/-- The four new groups into which a group with column `c` is split. -/
def grp4 (c : List ℕ) (zz k1 tt hh : ℕ) : List (ℕ × List ℕ) :=
  gcons zz (sn c 0) (gcons k1 (sn c 1) (gcons tt (sn c 2) (gcons hh (sn c 3) [])))

theorem sizes4_eq (c : List ℕ) (m zz tt hh : ℕ) (acc : List ℕ) :
    sizes4 m zz tt hh acc = (grp4 c zz (m - zz - tt - hh) tt hh).map Prod.fst ++ acc := by
  simp only [sizes4, grp4, map_fst_gcons, List.map_nil, Nat.sub_eq]
  rw [← consNZ_append, ← consNZ_append, ← consNZ_append, ← consNZ_append, List.nil_append]

theorem expand_grp4 (c : List ℕ) (zz k1 tt hh : ℕ) :
    expand (grp4 c zz k1 tt hh) = (List.replicate zz 0 ++ (List.replicate k1 1 ++
      (List.replicate tt 2 ++ List.replicate hh 3))).map (sn c) := by
  simp [grp4, expand_gcons]

/-! ## The main lemma on `splitRow` -/

theorem split_complete {α : Type} (mk : List ℕ → List ℕ → α) :
    ∀ (Gr : List (ℕ × List ℕ)) (z t h cap : ℕ) (accS accR : List ℕ) (out : List α)
      (P : List (List ℕ × ℕ)),
      (P.map Prod.fst).Perm (expand Gr) →
      (P.map Prod.snd).count 0 = z → (P.map Prod.snd).count 2 = t →
      (P.map Prod.snd).count 3 = h → (∀ p ∈ P, p.2 ≤ 3) → (Gr.map Prod.fst).sum ≤ cap →
      ∃ (R : List ℕ) (G' : List (ℕ × List ℕ)),
        mk (G'.map Prod.fst ++ accS) (R ++ accR) ∈
          splitRow mk (Gr.map Prod.fst) z t h cap accS accR out ∧
        List.zipWith sn (expand Gr.reverse) R = expand G' ∧
        R.length = (expand Gr.reverse).length ∧
        (expand G').Perm (P.map fun p => sn p.1 p.2) := by
  intro Gr
  induction Gr with
  | nil =>
    intro z t h cap accS accR out P hP _ _ _ _ _
    have hP0 : P = [] := by simpa using hP.eq_nil
    subst hP0
    exact ⟨[], [], by simp [splitRow_nil], by simp, by simp, by simp⟩
  | cons g Gr ih =>
    obtain ⟨m, c⟩ := g
    intro z t h cap accS accR out P hP ez et eh hle hcap
    rw [List.map_cons, splitRow_cons]
    by_cases h0 : z + t + h = 0
    · -- nothing remains to be placed: all new entries are `1`
      have hb : Nat.beq (Nat.add (Nat.add z t) h) 0 = true := by
        show Nat.beq (z + t + h) 0 = true
        rw [h0]; rfl
      rw [hb, sel_true]
      have h1 : ∀ p ∈ P, p.2 = 1 := by
        intro p hp
        have h3 := hle p hp
        have hm : p.2 ∈ P.map Prod.snd := List.mem_map_of_mem hp
        have n0 : p.2 ≠ 0 := fun e => by
          have := List.count_pos_iff.2 (e ▸ hm); omega
        have n2 : p.2 ≠ 2 := fun e => by
          have := List.count_pos_iff.2 (e ▸ hm); omega
        have n3 : p.2 ≠ 3 := fun e => by
          have := List.count_pos_iff.2 (e ▸ hm); omega
        omega
      refine ⟨List.replicate ((m :: Gr.map Prod.fst).sum) 1,
        (((m, c) :: Gr).reverse).map (fun g => (g.1, sn g.2 1)), ?_, ?_, ?_, ?_⟩
      · rw [List.reverseAux_eq, ones_eq]
        have : (((m, c) :: Gr).reverse.map fun g => (g.1, sn g.2 1)).map Prod.fst
            = (m :: Gr.map Prod.fst).reverse := by
          rw [List.map_map]
          show List.map Prod.fst ((m, c) :: Gr).reverse = _
          rw [List.map_reverse]; rfl
        rw [this]
        exact List.mem_cons_self
      · rw [expand_map (fun c => sn c 1), ← zipWith_sn_replicate, length_expand, List.map_reverse,
          List.sum_reverse]
        rfl
      · rw [List.length_replicate, length_expand, List.map_reverse, List.sum_reverse]
        rfl
      · rw [expand_map (fun c => sn c 1)]
        refine ((expand_reverse_perm _).map _).trans ((hP.symm.map _).trans ?_)
        rw [List.map_map]
        exact List.Perm.of_eq (List.map_congr_left fun p hp => by simp [h1 p hp])
    · have hb : Nat.beq (Nat.add (Nat.add z t) h) 0 = false := by
        show Nat.beq (z + t + h) 0 = false
        cases hb : Nat.beq (z + t + h) 0 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h0
      rw [hb, sel_false]
      rw [expand_cons] at hP
      obtain ⟨P1, P2, hP12, hP1, hP2⟩ := perm_split_map Prod.fst _ hP
      have hP1' : P1.map Prod.fst = List.replicate m c := List.perm_replicate.1 hP1
      have hle1 : ∀ p ∈ P1, p.2 ≤ 3 := fun p hp => hle p (hP12.symm.subset (List.mem_append_left _ hp))
      have hle2 : ∀ p ∈ P2, p.2 ≤ 3 := fun p hp => hle p (hP12.symm.subset (List.mem_append_right _ hp))
      have hX3 : ∀ x ∈ P1.map Prod.snd, x ≤ 3 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hle1 p hp
      have hY3 : ∀ x ∈ P2.map Prod.snd, x ≤ 3 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hle2 p hp
      have hXlen : (P1.map Prod.snd).length = m := by
        have := congrArg List.length hP1'
        simpa using this
      have hXsum := length_le3 _ hX3
      have hYsum := length_le3 _ hY3
      have hYlen : (P2.map Prod.snd).length = (Gr.map Prod.fst).sum := by
        have := hP2.length_eq
        rw [length_expand] at this
        simpa using this
      have hcnt : ∀ a, (P.map Prod.snd).count a
          = (P1.map Prod.snd).count a + (P2.map Prod.snd).count a := by
        intro a
        rw [(hP12.map Prod.snd).count_eq, List.map_append, List.count_append]
      have hz' := hcnt 0
      have ht' := hcnt 2
      have hh' := hcnt 3
      rw [List.map_cons, List.sum_cons] at hcap
      -- abbreviations
      generalize hzz : (P1.map Prod.snd).count 0 = zz at *
      generalize hk1 : (P1.map Prod.snd).count 1 = k1 at *
      generalize htt : (P1.map Prod.snd).count 2 = tt at *
      generalize hhh : (P1.map Prod.snd).count 3 = hh at *
      have hk1' : k1 = m - zz - tt - hh := by omega
      obtain ⟨R2, G2, hmem, hzip, hlen, hperm⟩ :=
        ih (z - zz) (t - tt) (h - hh) (cap - m) (sizes4 m zz tt hh accS) (piece m zz tt hh accR) []
          P2 hP2 (by omega) (by omega) (by omega) hle2 (by omega)
      have hXperm := perm_le3 _ hX3
      rw [hzz, hk1, htt, hhh] at hXperm
      refine ⟨R2 ++ (List.replicate zz 0 ++ (List.replicate k1 1 ++
        (List.replicate tt 2 ++ List.replicate hh 3))), G2 ++ grp4 c zz k1 tt hh, ?_, ?_, ?_, ?_⟩
      · refine mem_step (splitRow_acc mk _) accS accR (cap := cap - m) (zz := zz) (tt := tt)
          (hh := hh) (by omega) (by omega) (by omega) (by omega) ?_ out
        have key : mk ((G2 ++ grp4 c zz k1 tt hh).map Prod.fst ++ accS)
            ((R2 ++ (List.replicate zz 0 ++ (List.replicate k1 1 ++
              (List.replicate tt 2 ++ List.replicate hh 3)))) ++ accR)
            = mk (G2.map Prod.fst ++ sizes4 m zz tt hh accS) (R2 ++ piece m zz tt hh accR) := by
          rw [sizes4_eq c, piece_eq, ← hk1']
          simp [List.append_assoc]
        rw [key]
        exact hmem
      · rw [List.reverse_cons, expand_append, expand_append, List.zipWith_append hlen.symm, hzip,
          expand_grp4]
        congr 1
        rw [← zipWith_replicate_sn]
        simp only [expand_cons, expand_nil, List.append_nil, List.length_append,
          List.length_replicate]
        congr 2
        omega
      · rw [List.reverse_cons, expand_append, List.length_append, List.length_append, hlen]
        simp only [expand_cons, expand_nil, List.append_nil, List.length_append,
          List.length_replicate]
        omega
      · rw [expand_append, expand_grp4]
        refine (List.Perm.append hperm (hXperm.symm.map (sn c))).trans ?_
        have h1 : (P1.map Prod.snd).map (sn c) = P1.map fun p => sn p.1 p.2 := by
          rw [List.map_map]
          refine List.map_congr_left fun p hp => ?_
          have : p.1 ∈ P1.map Prod.fst := List.mem_map_of_mem hp
          rw [hP1'] at this
          rw [Function.comp_apply, (List.eq_of_mem_replicate this)]
        rw [h1, ← List.map_append]
        exact (List.perm_append_comm.trans hP12.symm).map _

/-! ## Columns -/

/-- The list of the first `n` columns of the rows `B`. -/
def cols (n : ℕ) (B : List (List ℕ)) : List (List ℕ) :=
  (List.range n).map fun j => B.map fun row => row.getD j 0

@[simp] theorem length_cols (n : ℕ) (B : List (List ℕ)) : (cols n B).length = n := by
  simp [cols]

theorem cols_nil (n : ℕ) : cols n [] = List.replicate n [] := by
  simp [cols]

theorem cols_snoc (n : ℕ) (B : List (List ℕ)) (R : List ℕ) (hR : R.length = n) :
    cols n (B ++ [R]) = List.zipWith sn (cols n B) R := by
  apply List.ext_getElem
  · simp [hR]
  · intro j h1 h2
    have hj : j < n := by simpa using h1
    have hj' : j < R.length := hR ▸ hj
    simp [cols, sn, List.getElem?_eq_getElem hj']

theorem cols_eq_ofFn (n : ℕ) (B : List (List ℕ)) :
    cols n B = List.ofFn fun j : Fin n => B.map fun row => row.getD j 0 := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [cols]

/-! ## Completeness of the enumeration -/

/-- The invariant of the states: the groups are groups of equal columns. -/
def StOK (n : ℕ) (s : St) : Prop :=
  ∃ G : List (ℕ × List ℕ), s.1 = G.map Prod.fst ∧ cols n s.2 = expand G

/-- `R` is a row of length `n` of type `p`. -/
def RowT (n : ℕ) (R : List ℕ) (p : ℕ × ℕ) : Prop :=
  R.length = n ∧ R.count 0 = 1 + p.1 + 2 * p.2 ∧ R.count 2 = p.1 ∧ R.count 3 = p.2 ∧
    ∀ x ∈ R, x ≤ 3

/-- The extension of a state by one row: the enumeration contains a row that gives the same
multiset of columns as the given row `R`. -/
theorem ext_complete {α : Type} (mk : List ℕ → List ℕ → α) (n : ℕ) (p : ℕ × ℕ) (s : St)
    (hs : StOK n s) (T : List (List ℕ)) (hT : (cols n s.2).Perm (cols n T)) (R : List ℕ)
    (hR : RowT n R p) (out : List α) :
    ∃ (R' : List ℕ) (G' : List (ℕ × List ℕ)),
      mk (G'.map Prod.fst) R' ∈
        splitRow mk s.1.reverse (1 + p.1 + 2 * p.2) p.1 p.2 n [] [] out ∧
      cols n (s.2 ++ [R']) = expand G' ∧
      (cols n (s.2 ++ [R'])).Perm (cols n (T ++ [R])) := by
  obtain ⟨G, hG1, hG2⟩ := hs
  obtain ⟨hRlen, hR0, hR2, hR3, hRle⟩ := hR
  have hlen : (cols n T).length = R.length := by simp [hRlen]
  have hfst : ((cols n T).zip R).map Prod.fst = cols n T :=
    List.map_fst_zip (by omega)
  have hsnd : ((cols n T).zip R).map Prod.snd = R :=
    List.map_snd_zip (by omega)
  have hsum : (G.map Prod.fst).sum = n := by
    rw [← length_expand, ← hG2, length_cols]
  obtain ⟨R', G', hmem, hzip, hlen', hperm⟩ :=
    split_complete mk G.reverse (1 + p.1 + 2 * p.2) p.1 p.2 n [] [] out ((cols n T).zip R)
      (by rw [hfst]; exact hT.symm.trans (hG2 ▸ (expand_reverse_perm G).symm))
      (by rw [hsnd, hR0]) (by rw [hsnd, hR2]) (by rw [hsnd, hR3])
      (by
        intro q hq
        exact hRle _ (hsnd ▸ List.mem_map_of_mem (f := Prod.snd) hq))
      (by rw [List.map_reverse, List.sum_reverse, hsum])
  rw [List.reverse_reverse] at hzip hlen'
  have hR'len : R'.length = n := by rw [hlen', length_expand, hsum]
  have hcols : cols n (s.2 ++ [R']) = expand G' := by
    rw [cols_snoc n _ _ hR'len, hG2, hzip]
  refine ⟨R', G', ?_, hcols, ?_⟩
  · rw [List.map_reverse, ← hG1] at hmem
    simpa using hmem
  · rw [hcols, cols_snoc n _ _ hRlen]
    refine hperm.trans (List.Perm.of_eq ?_)
    rw [← List.map_uncurry_zip_eq_zipWith]
    rfl

theorem extSt_acc (n : ℕ) (p : ℕ × ℕ) (s : St) (out : List St) :
    extSt n p s out = extSt n p s [] ++ out := splitRow_acc _ _ _ _ _ _ _ _ _

theorem extSig_acc (n : ℕ) (p : ℕ × ℕ) (s : St) (out : List (List (List ℕ))) :
    extSig n p s out = extSig n p s [] ++ out := splitRow_acc _ _ _ _ _ _ _ _ _

theorem states_cons (n : ℕ) (p : ℕ × ℕ) (b : List (ℕ × ℕ)) :
    states n (p :: b) = (states n b).flatMap fun s => extSt n p s [] :=
  foldr_acc _ (extSt_acc n p) _

theorem sigsR_cons (n : ℕ) (p : ℕ × ℕ) (b : List (ℕ × ℕ)) :
    sigsR n (p :: b) = (states n b).flatMap fun s => extSig n p s [] :=
  foldr_acc _ (extSig_acc n p) _

/-- Completeness of the states; the rows `Tr` are listed last row first, like `b`. -/
theorem states_complete (n : ℕ) :
    ∀ (b : List (ℕ × ℕ)) (Tr : List (List ℕ)), List.Forall₂ (RowT n) Tr b →
      ∃ s ∈ states n b, StOK n s ∧ s.2.length = b.length ∧
        (cols n s.2).Perm (cols n Tr.reverse) := by
  intro b
  induction b with
  | nil =>
    intro Tr h
    cases h
    refine ⟨([n], []), by simp [states], ⟨[(n, [])], rfl, ?_⟩, rfl, by simp⟩
    rw [cols_nil, expand_cons, expand_nil, List.append_nil]
  | cons p b ih =>
    intro Tr h
    cases h with
    | cons hR hrest =>
      rename_i R Tr'
      obtain ⟨s, hs, hOK, hlen, hperm⟩ := ih Tr' hrest
      obtain ⟨R', G', hmem, hcols, hperm'⟩ :=
        ext_complete (fun S R => ((S, snoc s.2 R) : St)) n p s hOK _ hperm R hR []
      refine ⟨(G'.map Prod.fst, s.2 ++ [R']), ?_, ⟨G', rfl, hcols⟩, by simp [hlen], ?_⟩
      · rw [states_cons, List.mem_flatMap]
        refine ⟨s, hs, ?_⟩
        rw [snoc_eq] at hmem
        exact hmem
      · rw [List.reverse_cons]
        exact hperm'

/-- Completeness of the signatures; the rows `Tr` are listed last row first, like `b`. -/
theorem sigsR_complete (n : ℕ) (b : List (ℕ × ℕ)) (Tr : List (List ℕ))
    (h : List.Forall₂ (RowT n) Tr b) :
    ∃ B ∈ sigsR n b, B.length = b.length ∧ (cols n B).Perm (cols n Tr.reverse) := by
  cases h with
  | nil => exact ⟨[], by simp [sigsR], rfl, by simp⟩
  | cons hR hrest =>
    rename_i R p Tr' b'
    obtain ⟨s, hs, hOK, hlen, hperm⟩ := states_complete n b' Tr' hrest
    obtain ⟨R', G', hmem, -, hperm'⟩ :=
      ext_complete (fun _ R => snoc s.2 R) n p s hOK _ hperm R hR []
    refine ⟨s.2 ++ [R'], ?_, by simp [hlen], ?_⟩
    · rw [sigsR_cons, List.mem_flatMap]
      refine ⟨s, hs, ?_⟩
      rw [snoc_eq] at hmem
      exact hmem
    · rw [List.reverse_cons]
      exact hperm'

/-! ## From a permutation of lists to a permutation of the indices -/

theorem exists_perm_of_ofFn_perm {n : ℕ} {β : Type} (f g : Fin n → β)
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ σ : Equiv.Perm (Fin n), ∀ j, f j = g (σ j) := by
  classical
  have hc : ∀ x : β, Fintype.card {j // f j = x} = Fintype.card {j // g j = x} := by
    intro x
    have := h.count_eq x
    rw [List.count_ofFn, List.count_ofFn] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact this
  let e : ∀ x : β, {j // f j = x} ≃ {j // g j = x} := fun x => Fintype.equivOfCardEq (hc x)
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, fun j => ?_⟩
  have : σ j = ((e (f j)) ⟨j, rfl⟩ : Fin n) := rfl
  rw [this]
  exact ((e (f j)) ⟨j, rfl⟩).2.symm

end Sig
end Sec11
end Structural
end Minc24
