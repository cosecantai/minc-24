/-
Section 11, "Blocks": the list of the injections with positive entries, the traversal of the
checker for the exact couplings, and the code of the marginals.
-/
import Minc24.Structural.Sec11.Check.Lists

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-! ### The list `posInj` -/

theorem memNat_iff (j : ℕ) (l : List ℕ) : memNat j l = true ↔ j ∈ l := by
  induction l with
  | nil => simp [memNat]
  | cons x xs ih =>
    by_cases h : x = j
    · simp [memNat, h]
    · have h' : Nat.beq x j = false := by
        rw [← Bool.not_eq_true]; intro hb; exact h (Nat.eq_of_beq_eq_true hb)
      simp [memNat, h', ih, Ne.symm h]

theorem okCol_iff (n x j : ℕ) (used : List ℕ) :
    okCol n x j used = true ↔ 0 < x ∧ j < n ∧ j ∉ used := by
  unfold okCol
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, memNat_iff]

theorem posInjRow_mem (n : ℕ) (f : List ℕ → List (List ℕ)) (used : List ℕ) :
    ∀ (xs : List ℕ) (j0 : ℕ), ∀ l ∈ posInjRow n f used xs j0,
      ∃ j t, l = j :: t ∧ j0 ≤ j ∧ j < n ∧ j ∉ used ∧ t ∈ f (j :: used) := by
  intro xs
  induction xs with
  | nil => intro j0 l hl; simp [posInjRow] at hl
  | cons x xs ih =>
    intro j0 l hl
    rw [posInjRow] at hl
    cases hok : okCol n x j0 used with
    | false =>
      rw [hok] at hl
      obtain ⟨j, t, h1, h2, h3⟩ := ih (j0 + 1) l hl
      exact ⟨j, t, h1, by omega, h3⟩
    | true =>
      rw [hok] at hl
      simp only [Bool.cond_true, List.mem_append, List.mem_map] at hl
      rcases hl with ⟨t, ht, rfl⟩ | hl
      · have := (okCol_iff n x j0 used).mp hok
        exact ⟨j0, t, rfl, le_rfl, this.2.1, this.2.2, ht⟩
      · obtain ⟨j, t, h1, h2, h3⟩ := ih (j0 + 1) l hl
        exact ⟨j, t, h1, by omega, h3⟩

theorem posInjRow_nodup (n : ℕ) (f : List ℕ → List (List ℕ)) (used : List ℕ)
    (hf : ∀ u, (f u).Nodup) :
    ∀ (xs : List ℕ) (j0 : ℕ), (posInjRow n f used xs j0).Nodup := by
  intro xs
  induction xs with
  | nil => intro j0; simp [posInjRow]
  | cons x xs ih =>
    intro j0
    rw [posInjRow]
    cases hok : okCol n x j0 used with
    | false => exact ih (j0 + 1)
    | true =>
      simp only [Bool.cond_true]
      rw [List.nodup_append]
      refine ⟨(hf _).map (fun a b h => by simpa using h), ih (j0 + 1), ?_⟩
      intro a ha b hb hab
      rw [List.mem_map] at ha
      obtain ⟨t, _, rfl⟩ := ha
      obtain ⟨j, t', h1, h2, _⟩ := posInjRow_mem n f used xs (j0 + 1) b hb
      rw [← hab] at h1
      simp only [List.cons.injEq] at h1
      omega

theorem posInjGo_mem (n : ℕ) : ∀ (rows : List (List ℕ)) (used : List ℕ),
    ∀ l ∈ posInjGo n rows used,
      l.length = rows.length ∧ (∀ x ∈ l, x < n) ∧ l.Nodup ∧ ∀ x ∈ l, x ∉ used := by
  intro rows
  induction rows with
  | nil => intro used l hl; simp [posInjGo] at hl; subst hl; simp
  | cons row rows ih =>
    intro used l hl
    rw [posInjGo] at hl
    obtain ⟨j, t, rfl, _, hjn, hju, ht⟩ := posInjRow_mem n _ used row 0 l hl
    obtain ⟨h1, h2, h3, h4⟩ := ih (j :: used) t ht
    refine ⟨by simp [h1], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hjn
      · exact h2 x hx
    · rw [List.nodup_cons]
      refine ⟨fun hj => ?_, h3⟩
      exact h4 j hj (by simp)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hju
      · exact fun hxu => h4 x hx (by simp [hxu])

theorem posInjGo_nodup (n : ℕ) : ∀ (rows : List (List ℕ)) (used : List ℕ),
    (posInjGo n rows used).Nodup := by
  intro rows
  induction rows with
  | nil => intro used; simp [posInjGo]
  | cons row rows ih =>
    intro used
    rw [posInjGo]
    exact posInjRow_nodup n _ used (fun u => ih u) row 0

/-- The elements of `posInj n B` are lists of `B.length` distinct numbers below `n`. -/
theorem posInj_mem (n : ℕ) (B : List (List ℕ)) (l : List ℕ) (hl : l ∈ posInj n B) :
    l.length = B.length ∧ (∀ x ∈ l, x < n) ∧ l.Nodup := by
  obtain ⟨h1, h2, h3, _⟩ := posInjGo_mem n B [] l hl
  exact ⟨h1, h2, h3⟩

theorem posInj_nodup (n : ℕ) (B : List (List ℕ)) : (posInj n B).Nodup := posInjGo_nodup n B []

/-! ### The traversal -/

/-- The code of an injection: `∑_a W^(off + a n + φ a)`. -/
def encInj (W n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | j :: js, off => W ^ (off + j) + encInj W n js (off + n)

theorem travRow_eq (n W : ℕ) (f : List ℕ → ℕ → List ℕ × ℕ × ℕ → List ℕ × ℕ × ℕ)
    (g : List ℕ → List (List ℕ)) (used : List ℕ) (e off : ℕ)
    (hf : ∀ u e' st', f u e' st'
      = (g u).foldl (fun st l => leaf (e' + encInj W n l (off + n)) st) st') :
    ∀ (xs : List ℕ) (j : ℕ) (st : List ℕ × ℕ × ℕ),
      travRow n W f used e off xs j st
        = (posInjRow n g used xs j).foldl (fun st l => leaf (e + encInj W n l off) st) st := by
  intro xs
  induction xs with
  | nil => intro j st; simp [travRow, posInjRow]
  | cons x xs ih =>
    intro j st
    rw [travRow, posInjRow]
    cases hok : okCol n x j used with
    | false => exact ih (j + 1) st
    | true =>
      simp only [Bool.cond_true]
      rw [ih, List.foldl_append, List.foldl_map, hf]
      simp only [encInj, add_assoc]

theorem travGo_eq (n W : ℕ) : ∀ (rows : List (List ℕ)) (used : List ℕ) (e off : ℕ)
    (st : List ℕ × ℕ × ℕ),
    travGo n W rows used e off st
      = (posInjGo n rows used).foldl (fun st l => leaf (e + encInj W n l off) st) st := by
  intro rows
  induction rows with
  | nil => intro used e off st; simp [travGo, posInjGo, encInj]
  | cons row rows ih =>
    intro used e off st
    rw [travGo, posInjGo]
    exact travRow_eq n W _ _ used e off (fun u e' st' => ih u e' (off + n) st') row 0 st

theorem foldl_leaf (enc : List ℕ → ℕ) : ∀ (P : List (List ℕ)) (cs : List ℕ) (cnt acc : ℕ),
    P.foldl (fun st l => leaf (enc l) st) (cs, cnt, acc)
      = (cs.drop P.length, cnt + P.length,
          acc + (List.zipWith (fun l c => c * enc l) P cs).sum) := by
  intro P
  induction P with
  | nil => intro cs cnt acc; simp
  | cons p P ih =>
    intro cs cnt acc
    cases cs with
    | nil =>
      rw [List.foldl_cons, leaf, ih]
      simp [add_assoc, add_comm 1]
    | cons c cs =>
      rw [List.foldl_cons, leaf, ih]
      simp [add_assoc, add_comm 1]

/-- The result of the traversal of the checker. -/
theorem travGo_posInj (n W : ℕ) (B : List (List ℕ)) (counts : List ℕ) :
    travGo n W B [] 0 0 (counts, 0, 0)
      = (counts.drop (posInj n B).length, (posInj n B).length,
          (List.zipWith (fun l c => c * encInj W n l 0) (posInj n B) counts).sum) := by
  rw [travGo_eq]
  have := foldl_leaf (fun l => encInj W n l 0) (posInj n B) counts 0 0
  simp only [zero_add] at this ⊢
  exact this

/-! ### Digits -/

theorem digits_lt (V : ℕ) (d : ℕ → ℕ) (M : ℕ) (h : ∀ i < M, d i < V) :
    ∑ i ∈ range M, d i * V ^ i < V ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun i hi => h i (by omega)
    have h2 : d M + 1 ≤ V := h M (by omega)
    calc ∑ i ∈ range M, d i * V ^ i + d M * V ^ M < V ^ M + d M * V ^ M := by omega
      _ = (d M + 1) * V ^ M := by ring
      _ ≤ V * V ^ M := Nat.mul_le_mul_right _ h2
      _ = V ^ M * V := by ring

theorem digits_unique (V : ℕ) (d e : ℕ → ℕ) (M : ℕ) (hd : ∀ i < M, d i < V)
    (he : ∀ i < M, e i < V)
    (h : ∑ i ∈ range M, d i * V ^ i = ∑ i ∈ range M, e i * V ^ i) : ∀ i < M, d i = e i := by
  induction M with
  | zero => intro i hi; omega
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have h1 := digits_lt V d M fun i hi => hd i (by omega)
    have h2 := digits_lt V e M fun i hi => he i (by omega)
    have hV : 0 < V ^ M := by
      have : 0 < V := by have := hd M (by omega); omega
      positivity
    have h3 : d M = e M := by
      have a1 : (∑ i ∈ range M, d i * V ^ i + d M * V ^ M) / V ^ M = d M := by
        rw [Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt h1, zero_add]
      have a2 : (∑ i ∈ range M, e i * V ^ i + e M * V ^ M) / V ^ M = e M := by
        rw [Nat.add_mul_div_right _ _ hV, Nat.div_eq_of_lt h2, zero_add]
      rw [← a1, ← a2, h]
    rw [h3] at h
    have h4 := Nat.add_right_cancel h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · exact ih (fun i hi => hd i (by omega)) (fun i hi => he i (by omega)) h4 i hi'
    · exact h3

/-- The digits of a code `∑_{a,j} d a j W^(a n + j)` are determined by the code. -/
theorem digits2_unique (W n r : ℕ) (d e : ℕ → ℕ → ℕ)
    (hd : ∀ a < r, ∀ j < n, d a j < W) (he : ∀ a < r, ∀ j < n, e a j < W)
    (h : ∑ a ∈ range r, ∑ j ∈ range n, d a j * W ^ (a * n + j)
      = ∑ a ∈ range r, ∑ j ∈ range n, e a j * W ^ (a * n + j)) :
    ∀ a < r, ∀ j < n, d a j = e a j := by
  have conv : ∀ f : ℕ → ℕ → ℕ, ∑ a ∈ range r, ∑ j ∈ range n, f a j * W ^ (a * n + j)
      = ∑ a ∈ range r, (∑ j ∈ range n, f a j * W ^ j) * (W ^ n) ^ a := by
    intro f
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, pow_add, mul_comm n a]
    ring
  rw [conv d, conv e] at h
  have h1 := digits_unique (W ^ n) _ _ r (fun a ha => digits_lt W (d a) n (hd a ha))
    (fun a ha => digits_lt W (e a) n (he a ha)) h
  intro a ha
  exact digits_unique W (d a) (e a) n (hd a ha) (he a ha) (h1 a ha)

/-! ### The code of the marginals -/

/-- The marginals `∑_{φ, φ a = j} count φ` of a list of injections with their counts. -/
def margN (a j : ℕ) : List (List ℕ) → List ℕ → ℕ
  | l :: P, c :: cs => (if l.getD a 0 = j then c else 0) + margN a j P cs
  | _, _ => 0

theorem margN_le (a j : ℕ) : ∀ (P : List (List ℕ)) (cs : List ℕ), margN a j P cs ≤ vsum cs := by
  intro P
  induction P with
  | nil => intro cs; simp [margN]
  | cons l P ih =>
    intro cs
    cases cs with
    | nil => simp [margN]
    | cons c cs =>
      rw [margN, vsum]
      have := ih cs
      split_ifs <;> omega

theorem encInj_eq (W n : ℕ) : ∀ (l : List ℕ) (off : ℕ),
    encInj W n l off = ∑ a ∈ range l.length, W ^ (off + a * n + l.getD a 0) := by
  intro l
  induction l with
  | nil => intro off; simp [encInj]
  | cons j js ih =>
    intro off
    rw [encInj, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [List.getD_cons_succ]
      congr 1
      ring
    · simp

theorem code_eq (W n r : ℕ) : ∀ (P : List (List ℕ)) (cs : List ℕ),
    (∀ l ∈ P, l.length = r ∧ ∀ x ∈ l, x < n) →
    (List.zipWith (fun l c => c * encInj W n l 0) P cs).sum
      = ∑ a ∈ range r, ∑ j ∈ range n, margN a j P cs * W ^ (a * n + j) := by
  intro P
  induction P with
  | nil => intro cs _; simp [margN]
  | cons l P ih =>
    intro cs hP
    cases cs with
    | nil => simp [margN]
    | cons c cs =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih cs fun l' hl' => hP l' (by simp [hl'])]
      simp only [margN, add_mul]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      obtain ⟨hl, hlt⟩ := hP l (by simp)
      rw [encInj_eq, hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a < l.length := by rw [hl]; exact Finset.mem_range.mp ha
      have hmem : l.getD a 0 ∈ range n :=
        Finset.mem_range.mpr (hlt _ (getD_mem_of_lt l 0 a ha'))
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left hmem, zero_add]

theorem encRow_eq (W : ℕ) : ∀ (row : List ℕ) (i : ℕ),
    encRow W row i = ∑ j ∈ range row.length, row.getD j 0 * W ^ (i + j) := by
  intro row
  induction row with
  | nil => intro i; simp [encRow]
  | cons x xs ih =>
    intro i
    rw [encRow, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_cons_succ]
      congr 2
      ring

theorem encMat_eq (W n : ℕ) : ∀ (B : List (List ℕ)) (off : ℕ), (∀ row ∈ B, row.length = n) →
    encMat W n B off
      = ∑ a ∈ range B.length, ∑ j ∈ range n, (B.getD a []).getD j 0 * W ^ (off + a * n + j) := by
  intro B
  induction B with
  | nil => intro off _; simp [encMat]
  | cons row rows ih =>
    intro off hB
    rw [encMat, ih (off + n) fun r hr => hB r (by simp [hr]), encRow_eq, hB row (by simp),
      List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_cons_succ]
      congr 2
      ring
    · simp

theorem getD2_le_sumMap2 : ∀ (B : List (List ℕ)) (a j : ℕ),
    (B.getD a []).getD j 0 ≤ sumMap2 (fun x => x) B := by
  intro B
  induction B with
  | nil => intro a j; simp
  | cons row rows ih =>
    intro a j
    have hs : sumMap (fun x => x) row = vsum row := by
      rw [sumMap_eq, vsum_eq, List.map_id']
    cases a with
    | zero =>
      rw [List.getD_cons_zero, sumMap2, hs]
      exact (getD_le_vsum row j).trans (Nat.le_add_right _ _)
    | succ a =>
      rw [List.getD_cons_succ, sumMap2]
      exact (ih a j).trans (Nat.le_add_left _ _)

/-- The check of the marginals. -/
theorem margOK_sound (n N : ℕ) (B : List (List ℕ)) (counts : List ℕ)
    (hB : ∀ row ∈ B, row.length = n)
    (h : margOK n N (exactBase n N B counts) B counts
      (travGo n (exactBase n N B counts) B [] 0 0 (counts, 0, 0)) = true) :
    (posInj n B).length = counts.length ∧ ∀ a < B.length, ∀ j < n,
      (n - 1) * margN a j (posInj n B) counts = N * (B.getD a []).getD j 0 := by
  rw [travGo_posInj] at h
  unfold margOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  replace h1 := Nat.eq_of_beq_eq_true h1
  replace h2 := Nat.eq_of_beq_eq_true h2
  refine ⟨h1, ?_⟩
  set W := exactBase n N B counts with hW
  have hvalid : ∀ l ∈ posInj n B, l.length = B.length ∧ ∀ x ∈ l, x < n :=
    fun l hl => ⟨(posInj_mem n B l hl).1, (posInj_mem n B l hl).2.1⟩
  rw [code_eq W n B.length _ _ hvalid, encMat_eq W n B 0 hB, Finset.mul_sum, Finset.mul_sum]
    at h2
  have h3 : ∑ a ∈ range B.length, ∑ j ∈ range n,
        ((n - 1) * margN a j (posInj n B) counts) * W ^ (a * n + j)
      = ∑ a ∈ range B.length, ∑ j ∈ range n,
        (N * (B.getD a []).getD j 0) * W ^ (a * n + j) := by
    convert h2 using 2 with a _ a _
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zero_add]
      ring
  refine digits2_unique W n B.length _ _ ?_ ?_ h3
  · intro a _ j _
    have := margN_le a j (posInj n B) counts
    calc (n - 1) * margN a j (posInj n B) counts ≤ (n - 1) * vsum counts :=
          Nat.mul_le_mul_left _ this
      _ < W := by rw [hW, exactBase]; omega
  · intro a _ j _
    have := getD2_le_sumMap2 B a j
    calc N * (B.getD a []).getD j 0 ≤ N * sumMap2 (fun x => x) B := Nat.mul_le_mul_left _ this
      _ < W := by rw [hW, exactBase]; omega

end Sec11
end Structural
end Minc24
