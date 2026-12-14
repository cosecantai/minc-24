/-
A verified exhaustive search over zero patterns.

A candidate row `v` (entries in `{0,1,2}`) is stored as the pair `(L, z)` where
`L = ∑ j, v j * B ^ (2 ^ j)` and `z` is the bit mask of the zero positions of `v`.
The search multiplies the numbers `L` of the chosen rows (modulo `B ^ (2 ^ n)`), and at a leaf
reads off the permanent as the top digit (`Kron.lean`).  Branches in which a column would get
more zeros than allowed are pruned, using two bit masks `s1`, `s2` of the columns that already
contain at least one, respectively at least two, zeros.
-/
import Minc24.Small.Kron

open Finset Matrix

namespace Minc24
namespace Small

/-! ### Bit masks -/

/-- The number whose bit `j` is set iff `j < n` and `p j`. -/
def mkmask : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, p => mkmask n p ||| (if p n then 2 ^ n else 0)

theorem testBit_mkmask (n : ℕ) (p : ℕ → Bool) (j : ℕ) :
    (mkmask n p).testBit j = (decide (j < n) && p j) := by
  induction n with
  | zero => simp [mkmask]
  | succ n ih =>
    rw [mkmask, Nat.testBit_or, ih]
    by_cases hp : p n = true
    · rw [ite_eq_left hp, Nat.testBit_two_pow]
      by_cases hj : n = j
      · subst hj; simp [hp]
      · have : (j < n + 1) ↔ (j < n) := by omega
        simp [hj, this]
    · rw [ite_eq_right hp, Nat.zero_testBit, Bool.or_false]
      by_cases hj : j = n
      · subst hj; simp [hp]
      · have : (j < n + 1) ↔ (j < n) := by omega
        simp [this]

/-- The number `∑ j, v j * B ^ (2 ^ j)` attached to a row. -/
def LrowL (B : ℕ) (v : List ℕ) : ℕ := ∑ j ∈ Finset.range v.length, v.getD j 0 * B ^ (2 ^ j)

/-- The bit mask of the zero positions of a row. -/
def zmaskL (v : List ℕ) : ℕ := mkmask v.length fun j => v.getD j 1 == 0

theorem LrowL_ofFn {n : ℕ} (B : ℕ) (g : Fin n → ℕ) :
    LrowL B (List.ofFn g) = ∑ j : Fin n, g j * B ^ (2 ^ (j : ℕ)) := by
  unfold LrowL
  rw [List.length_ofFn, ← Fin.sum_univ_eq_sum_range (fun j => (List.ofFn g).getD j 0 * B ^ 2 ^ j) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem testBit_zmaskL_ofFn {n : ℕ} (g : Fin n → ℕ) (j : ℕ) :
    (zmaskL (List.ofFn g)).testBit j = true ↔ ∃ h : j < n, g ⟨j, h⟩ = 0 := by
  unfold zmaskL
  rw [testBit_mkmask, List.length_ofFn]
  by_cases hj : j < n
  · simp [hj]
  · simp [hj]

/-! ### The search -/

/-- The search.  `D0` is the bound to beat, `msk = B ^ (2 ^ n) - 1`, `sh` the position of the top
digit, `c1` the mask of the columns that may contain only one zero.  The list argument holds the
candidates for the remaining rows, `x` the product of the rows chosen so far, `s1` (`s2`) the
columns with at least one zero (two zeros) so far. -/
def search (D0 msk sh c1 : ℕ) : List (List (ℕ × ℕ)) → ℕ → ℕ → ℕ → Bool
  | [], x, _, _ => decide (D0 < x >>> sh)
  | cs :: rest, x, s1, s2 =>
    let blk := (s1 &&& c1) ||| s2
    cs.all fun c => (c.2 &&& blk != 0) ||
      search D0 msk sh c1 rest ((x * c.1) &&& msk) (s1 ||| c.2) (s2 ||| (s1 &&& c.2))

/-- The sequence of zero masks `zs` is never pruned by the search. -/
def PathOK (c1 : ℕ) : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => True
  | z :: zs, s1, s2 =>
    z &&& ((s1 &&& c1) ||| s2) = 0 ∧ PathOK c1 zs (s1 ||| z) (s2 ||| (s1 &&& z))

theorem search_sound (D0 k sh c1 : ℕ) :
    ∀ (candss : List (List (ℕ × ℕ))) (cs : List (ℕ × ℕ)) (x s1 s2 : ℕ),
      x < 2 ^ k → List.Forall₂ (fun c cands => c ∈ cands) cs candss →
      PathOK c1 (cs.map Prod.snd) s1 s2 →
      search D0 (2 ^ k - 1) sh c1 candss x s1 s2 = true →
      D0 < (x * (cs.map Prod.fst).prod % 2 ^ k) >>> sh := by
  intro candss
  induction candss with
  | nil =>
    intro cs x s1 s2 hx hF _ h
    cases hF
    simp only [search, decide_eq_true_eq] at h
    simpa [Nat.mod_eq_of_lt hx] using h
  | cons cands rest ih =>
    intro cs x s1 s2 hx hF hP h
    cases hF with
    | cons hc hrest =>
      rename_i c cs'
      simp only [List.map_cons, PathOK] at hP
      obtain ⟨hz, hP'⟩ := hP
      simp only [search, List.all_eq_true] at h
      have hc' := h c hc
      rw [hz] at hc'
      simp only [bne_self_eq_false, Bool.false_or] at hc'
      rw [Nat.and_two_pow_sub_one_eq_mod] at hc'
      have := ih cs' _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos k)) hrest hP' hc'
      rw [Nat.mod_mul_mod] at this
      simpa [List.map_cons, List.prod_cons, mul_assoc] using this

/-- Number of masks in `zs` with bit `j` set. -/
def cnt (j : ℕ) (zs : List ℕ) : ℕ := (zs.map fun z => if z.testBit j then 1 else 0).sum

theorem pathOK_of_cnt (c1 : ℕ) : ∀ (zs : List ℕ) (s1 s2 : ℕ),
    (∀ j, cnt j zs ≤ 2 ∧ (s2.testBit j = true → cnt j zs = 0) ∧
      (s1.testBit j = true → cnt j zs ≤ 1) ∧
      (c1.testBit j = true → cnt j zs ≤ 1 ∧ (s1.testBit j = true → cnt j zs = 0))) →
    PathOK c1 zs s1 s2 := by
  intro zs
  induction zs with
  | nil => intro _ _ _; trivial
  | cons z zs ih =>
    intro s1 s2 h
    have hcnt : ∀ j, cnt j (z :: zs) = (if z.testBit j then 1 else 0) + cnt j zs := by
      intro j; simp [cnt]
    refine ⟨?_, ih _ _ fun j => ?_⟩
    · apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Nat.zero_testBit]
      obtain ⟨_, hb, _, hd⟩ := h j
      rw [hcnt] at hb hd
      by_cases hz : z.testBit j = true
      · rw [ite_eq_left hz] at hb hd
        have h2 : s2.testBit j = false := by
          by_contra hh; rw [Bool.not_eq_false] at hh; have := hb hh; omega
        have h1 : (s1.testBit j && c1.testBit j) = false := by
          by_contra hh
          rw [Bool.not_eq_false, Bool.and_eq_true] at hh
          have := (hd hh.2).2 hh.1; omega
        rw [h1, h2]; simp
      · rw [Bool.not_eq_true] at hz
        rw [hz]; simp
    · obtain ⟨ha, hb, hc, hd⟩ := h j
      rw [hcnt] at ha hb hc hd
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.or_eq_true,
        Bool.and_eq_true]
      by_cases hz : z.testBit j = true
      · rw [ite_eq_left hz] at ha hb hc hd
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rintro (h2 | ⟨h1, _⟩)
          · have := hb h2; omega
          · have := hc h1; omega
        · intro _; omega
        · intro hc1
          have := hd hc1
          exact ⟨by omega, fun _ => by omega⟩
      · rw [ite_eq_right hz] at ha hb hc hd
        rw [Bool.not_eq_true] at hz
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rintro (h2 | ⟨_, hz'⟩)
          · have := hb h2; omega
          · rw [hz] at hz'; cases hz'
        · rintro (h1 | hz')
          · have := hc h1; omega
          · rw [hz] at hz'; cases hz'
        · intro hc1
          have := hd hc1
          refine ⟨by omega, ?_⟩
          rintro (h1 | hz')
          · have := this.2 h1; omega
          · rw [hz] at hz'; cases hz'

/-! ### Candidate rows -/

/-- All vectors of length `k` with entries in `{0,1,2}`. -/
def vecs : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (vecs k).flatMap fun v => [0 :: v, 1 :: v, 2 :: v]

theorem ofFn_mem_vecs : ∀ (n : ℕ) (g : Fin n → ℕ), (∀ j, g j ≤ 2) → List.ofFn g ∈ vecs n := by
  intro n
  induction n with
  | zero => intro g _; simp [vecs]
  | succ n ih =>
    intro g hg
    rw [List.ofFn_succ, vecs, List.mem_flatMap]
    refine ⟨_, ih (fun i => g i.succ) (fun j => hg _), ?_⟩
    have := hg 0
    have h3 : g 0 = 0 ∨ g 0 = 1 ∨ g 0 = 2 := by omega
    rcases h3 with h | h | h <;> simp [h]

/-- The candidates for a row whose entries equal to `2` are exactly at the positions `p`:
all rows with entries in `{0,1,2}` and sum `n - 1` with this property. -/
def rowCands (n B : ℕ) (p : ℕ → Bool) : List (ℕ × ℕ) :=
  ((vecs n).filter fun v =>
      v.sum == n - 1 && (List.range n).all fun j => (v.getD j 0 == 2) == p j).map
    fun v => (LrowL B v, zmaskL v)

/-- The checker: `tw i j` says whether the entry `(i,j)` is `2`. -/
def check (n : ℕ) (tw : ℕ → ℕ → Bool) : Bool :=
  search (numDerangements n) (2 ^ (3 * n * 2 ^ n) - 1) (3 * n * (2 ^ n - 1))
    (mkmask n fun j => !(List.range n).any fun i => tw i j)
    ((List.finRange n).map fun i : Fin n => rowCands n (2 ^ (3 * n)) (tw i.val)) 1 0 0

/-- In a column of a matrix with entries `≤ 2` and column sum `n - 1`, the number of zeros is one
more than the number of entries `2`. -/
theorem card_zeros_col {n : ℕ} (hn1 : 1 ≤ n) (V : Matrix (Fin n) (Fin n) ℕ)
    (hV : LineSum V (n - 1)) (h2 : ∀ i j, V i j ≤ 2) (j : Fin n) :
    (univ.filter fun i => V i j = 0).card = (univ.filter fun i => V i j = 2).card + 1 := by
  have h := hV.2 j
  have hpt : ∀ i, V i j + (if V i j = 0 then 1 else 0) = 1 + (if V i j = 2 then 1 else 0) := by
    intro i
    have := h2 i j
    have h3 : V i j = 0 ∨ V i j = 1 ∨ V i j = 2 := by omega
    rcases h3 with h | h | h <;> simp [h]
  have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h, ← Finset.card_filter,
    ← Finset.card_filter] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

theorem check_sound {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (tw : ℕ → ℕ → Bool)
    (h : check n tw = true) (V : Matrix (Fin n) (Fin n) ℕ) (hV : LineSum V (n - 1))
    (h2 : ∀ i j, V i j ≤ 2) (htw : ∀ i j : Fin n, V i j = 2 ↔ tw i j = true)
    (hcol : ∀ i i' j, V i j = 2 → V i' j = 2 → i = i') :
    numDerangements n < V.permanent := by
  unfold check at h
  set B := 2 ^ (3 * n) with hB
  let cs : List (ℕ × ℕ) :=
    (List.finRange n).map fun i => (LrowL B (List.ofFn (V i)), zmaskL (List.ofFn (V i)))
  -- the true rows are among the candidates
  have hF : List.Forall₂ (fun c cands => c ∈ cands) cs
      ((List.finRange n).map fun i : Fin n => rowCands n B (tw i)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    refine List.mem_map.mpr ⟨List.ofFn (V i), List.mem_filter.mpr ⟨ofFn_mem_vecs n _ (h2 i), ?_⟩, rfl⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.sum_ofFn, hV.1 i]; simp
    · rw [List.all_eq_true]
      intro j hj
      have hj' : j < n := List.mem_range.mp hj
      have := htw i ⟨j, hj'⟩
      have hget : (List.ofFn (V i)).getD j 0 = V i ⟨j, hj'⟩ := by simp [hj']
      rw [hget]
      cases htwv : tw i j
      · rw [htwv] at this; simp at this; simp [this]
      · rw [htwv] at this; simp at this; simp [this]
  -- the true path is not pruned
  have hP : PathOK (mkmask n fun j => !(List.range n).any fun i => tw i j)
      (cs.map Prod.snd) 0 0 := by
    apply pathOK_of_cnt
    intro j
    have hcnt : cnt j (cs.map Prod.snd)
        = ∑ i : Fin n, if (zmaskL (List.ofFn (V i))).testBit j then 1 else 0 := by
      simp only [cnt, cs, List.map_map]
      rw [← List.ofFn_eq_map, List.sum_ofFn]
      rfl
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_imp_iff, true_and, and_true]
    by_cases hj : j < n
    · have hcnt' : cnt j (cs.map Prod.snd) = (univ.filter fun i => V i ⟨j, hj⟩ = 0).card := by
        rw [hcnt, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := testBit_zmaskL_ofFn (V i) j
        by_cases h0 : V i ⟨j, hj⟩ = 0
        · rw [ite_eq_left h0, ite_eq_left (this.mpr ⟨hj, h0⟩)]
        · rw [ite_eq_right h0, ite_eq_right]
          intro hh
          obtain ⟨_, h0'⟩ := this.mp hh
          exact h0 h0'
      rw [hcnt', card_zeros_col hn1 V hV h2]
      have hle : (univ.filter fun i => V i ⟨j, hj⟩ = 2).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact hcol a b _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      refine ⟨by omega, ?_⟩
      intro hc1
      rw [testBit_mkmask] at hc1
      simp only [hj, decide_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false,
        List.mem_range] at hc1
      have : (univ.filter fun i => V i ⟨j, hj⟩ = 2).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hc1 i i.isLt ((htw i ⟨j, hj⟩).mp hi)
      omega
    · have hz : cnt j (cs.map Prod.snd) = 0 := by
        rw [hcnt]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [ite_eq_right]
        intro hh
        obtain ⟨hj', _⟩ := (testBit_zmaskL_ofFn (V i) j).mp hh
        exact hj hj'
      rw [hz]
      exact ⟨by omega, fun _ => by omega⟩
  have hk : 1 < 2 ^ (3 * n * 2 ^ n) :=
    Nat.one_lt_two_pow (Nat.mul_ne_zero (by omega) (Nat.two_pow_pos n).ne')
  have key := search_sound (numDerangements n) (3 * n * 2 ^ n) (3 * n * (2 ^ n - 1)) _ _ cs 1 0 0
    hk hF hP h
  -- identify the value at the leaf with the permanent
  have hprod : (cs.map Prod.fst).prod = ∏ i, ∑ j, V i j * B ^ (2 ^ (j : ℕ)) := by
    simp only [cs, List.map_map]
    rw [← List.ofFn_eq_map, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact LrowL_ofFn B (V i)
  have hbound : ∏ i, ∑ j, V i j < B := by
    rw [Finset.prod_congr rfl fun i _ => hV.1 i]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hB, pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have h1 : 2 ^ (3 * n * 2 ^ n) = B ^ (2 ^ n - 1) * B := by
    rw [← pow_succ, hB, ← pow_mul]
    congr 2
    have := Nat.two_pow_pos n
    omega
  have h2' : 2 ^ (3 * n * (2 ^ n - 1)) = B ^ (2 ^ n - 1) := by rw [hB, ← pow_mul]
  rw [one_mul, hprod, Nat.shiftRight_eq_div_pow, h1, h2', Nat.mod_mul_right_div_self,
    kron_digit V B hbound] at key
  exact key

end Small
end Minc24
