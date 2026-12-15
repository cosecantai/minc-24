/-
Section 11, "Blocks": sums over injections, and the recursion that computes them.
-/
import Minc24.Structural.Sec11.Check.Lists

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-- The sum of `∏_a x a (φ a)` over the injections `φ` that avoid the column `j`. -/
def av {s n : ℕ} (x : Fin s → Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ φ : Fin s → Fin n with (Function.Injective φ ∧ ∀ a, φ a ≠ j), ∏ a, x a (φ a)

theorem av_zero {n : ℕ} (x : Fin 0 → Fin n → ℕ) (j : Fin n) : av x j = 1 := by
  unfold av
  rw [Finset.sum_filter]
  simp [Function.injective_of_subsingleton]

theorem sum_avoid_split {s n : ℕ} (y : Fin n → ℕ) (ψ : Fin s → Fin n) (j : Fin n)
    (hψ : Function.Injective ψ) (hj : ∀ a, ψ a ≠ j) :
    (∑ i with (i ≠ j ∧ i ∉ Set.range ψ), y i) + ∑ b, y (ψ b) = ∑ i with i ≠ j, y i := by
  classical
  have h1 : ∑ b, y (ψ b) = ∑ i with (i ≠ j ∧ i ∈ Set.range ψ), y i := by
    have : (univ.filter fun i => i ≠ j ∧ i ∈ Set.range ψ) = univ.image ψ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Set.mem_range, mem_image]
      constructor
      · rintro ⟨_, b, rfl⟩; exact ⟨b, rfl⟩
      · rintro ⟨b, rfl⟩; exact ⟨hj b, b, rfl⟩
    rw [this, Finset.sum_image (fun a _ b _ h => hψ h)]
  rw [h1, add_comm]
  have := Finset.sum_filter_add_sum_filter_not (univ.filter fun i => i ≠ j) (fun i => i ∈ Set.range ψ) y
  rw [Finset.filter_filter, Finset.filter_filter] at this
  exact this

theorem prod_update_mul {s n : ℕ} (x : Fin s → Fin n → ℕ) (y : Fin n → ℕ) (b : Fin s)
    (ψ : Fin s → Fin n) :
    ∏ a, (Function.update x b (fun i => x b i * y i)) a (ψ a) = (∏ a, x a (ψ a)) * y (ψ b) := by
  classical
  have : ∀ a, (Function.update x b (fun i => x b i * y i)) a (ψ a)
      = x a (ψ a) * (if a = b then y (ψ b) else 1) := by
    intro a
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  simp_rw [this]
  rw [Finset.prod_mul_distrib]
  simp

/-- The recursion that adds one row. -/
theorem av_cons {s n : ℕ} (y : Fin n → ℕ) (x : Fin s → Fin n → ℕ) (j : Fin n) :
    av (Fin.cons y x : Fin (s + 1) → Fin n → ℕ) j
        + ∑ b, av (Function.update x b (fun i => x b i * y i)) j
      = (∑ i with i ≠ j, y i) * av x j := by
  classical
  have h1 : av (Fin.cons y x : Fin (s + 1) → Fin n → ℕ) j
      = ∑ ψ : Fin s → Fin n with (Function.Injective ψ ∧ ∀ a, ψ a ≠ j),
          (∑ i with (i ≠ j ∧ i ∉ Set.range ψ), y i) * ∏ a, x a (ψ a) := by
    unfold av
    rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    by_cases hψ : Function.Injective ψ ∧ ∀ a, ψ a ≠ j
    · rw [ite_eq_left hψ, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.consEquiv_apply, Fin.cons_injective_iff, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ, Fin.prod_univ_succ]
      by_cases hi : i ≠ j ∧ i ∉ Set.range ψ
      · rw [ite_eq_left hi, ite_eq_left ⟨⟨hi.2, hψ.1⟩, hi.1, hψ.2⟩]
      · rw [ite_eq_right hi, ite_eq_right]
        rintro ⟨⟨h1, _⟩, h2, _⟩
        exact hi ⟨h2, h1⟩
    · rw [ite_eq_right hψ]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Fin.consEquiv_apply, Fin.cons_injective_iff, Fin.forall_fin_succ, Fin.cons_zero,
        Fin.cons_succ]
      rw [ite_eq_right]
      rintro ⟨⟨_, h1⟩, _, h2⟩
      exact hψ ⟨h1, h2⟩
  have h2 : ∑ b, av (Function.update x b (fun i => x b i * y i)) j
      = ∑ ψ : Fin s → Fin n with (Function.Injective ψ ∧ ∀ a, ψ a ≠ j),
          (∑ b, y (ψ b)) * ∏ a, x a (ψ a) := by
    unfold av
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [prod_update_mul, mul_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  unfold av
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ hψ => ?_
  rw [mem_filter] at hψ
  rw [← add_mul, sum_avoid_split y ψ j hψ.2.1 hψ.2.2]

theorem insertNth_injective_iff {s n : ℕ} (p : Fin (s + 1)) (i : Fin n) (ψ : Fin s → Fin n) :
    Function.Injective (Fin.insertNth p i ψ : Fin (s + 1) → Fin n)
      ↔ Function.Injective ψ ∧ ∀ b, ψ b ≠ i := by
  constructor
  · intro h
    refine ⟨fun b b' hb => ?_, fun b hb => ?_⟩
    · have := @h (p.succAbove b) (p.succAbove b') (by simpa using hb)
      exact Fin.succAbove_right_injective this
    · have := @h (p.succAbove b) p (by simpa using hb)
      exact Fin.succAbove_ne p b this
  · rintro ⟨h1, h2⟩ a a' haa
    rcases Fin.eq_self_or_eq_succAbove p a with rfl | ⟨b, rfl⟩
    · rcases Fin.eq_self_or_eq_succAbove a a' with rfl | ⟨b', rfl⟩
      · rfl
      · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at haa
        exact absurd haa.symm (h2 b')
    · rcases Fin.eq_self_or_eq_succAbove p a' with rfl | ⟨b', rfl⟩
      · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at haa
        exact absurd haa (h2 b)
      · simp only [Fin.insertNth_apply_succAbove] at haa
        rw [h1 haa]

/-- The sum over the injections with a prescribed value. -/
theorem sum_inj_fixed {s n : ℕ} (x : Fin (s + 1) → Fin n → ℕ) (p : Fin (s + 1)) (j : Fin n) :
    ∑ φ : Fin (s + 1) → Fin n with (Function.Injective φ ∧ φ p = j), ∏ a, x a (φ a)
      = x p j * av (fun b => x (p.succAbove b)) j := by
  classical
  unfold av
  rw [Finset.sum_filter, ← (Fin.insertNthEquiv (fun _ => Fin n) p).sum_comp,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, insertNth_injective_iff,
      Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_succAbove, and_true]
  · intro i _ hi
    rw [ite_eq_right]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    exact fun h => hi h.2
  · simp

/-! ### The list recursion -/

theorem toFn_cons (y : List ℕ) (xs : List (List ℕ)) (s n : ℕ) :
    toFn (y :: xs) (s + 1) n = Fin.cons (fun j : Fin n => y.getD j 0) (toFn xs s n) := by
  funext a j
  refine Fin.cases ?_ (fun a => ?_) a <;> simp [toFn]

theorem toFn_set (L : List (List ℕ)) (s n : ℕ) (b : Fin s) (hb : b < L.length) (v : List ℕ) :
    toFn (L.set b v) s n = Function.update (toFn L s n) b (fun j => v.getD j 0) := by
  funext a j
  by_cases h : a = b
  · subst h
    simp [toFn, List.getD_eq_getElem?_getD, hb]
  · have h' : (b : ℕ) ≠ a := fun h' => h (Fin.ext h'.symm)
    simp [toFn, Function.update_of_ne h, List.getD_eq_getElem?_getD, List.getElem?_set_ne h']

theorem toFn_eraseIdx (L : List (List ℕ)) (s n : ℕ) (p : Fin (s + 1)) :
    toFn (L.eraseIdx p) s n = fun b => toFn L (s + 1) n (p.succAbove b) := by
  funext b j
  simp only [toFn, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  by_cases h : (b : ℕ) < p
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt p b (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc p b (by simpa [Fin.le_def] using h)]
    rfl

theorem sum_ne_eq {n : ℕ} (y : Fin n → ℕ) (j : Fin n) :
    ∑ i with i ≠ j, y i = (∑ i, y i) - y j := by
  have := Finset.add_sum_erase univ y (mem_univ j)
  rw [Finset.filter_ne']
  omega

theorem subRepl_getD (g : List (List ℕ) → List ℕ) (y : List ℕ) (j n : ℕ) :
    ∀ (post pre : List (List ℕ)) (A : List ℕ), A.length = n →
      (∀ b < post.length,
        (g ((pre ++ post).set (pre.length + b) (vmul (post.getD b []) y))).length = n) →
      (subRepl g y pre post A).length = n ∧
      (subRepl g y pre post A).getD j 0 = A.getD j 0 -
        ∑ b ∈ range post.length,
          (g ((pre ++ post).set (pre.length + b) (vmul (post.getD b []) y))).getD j 0 := by
  intro post
  induction post with
  | nil => intro pre A hA _; simp [subRepl, hA]
  | cons x post ih =>
    intro pre A hA hg
    have h0 : (pre ++ x :: post).set (pre.length + 0) (vmul ((x :: post).getD 0 []) y)
        = pre ++ vmul x y :: post := by
      simp
    have hs : ∀ b, ((pre ++ [x]) ++ post).set ((pre ++ [x]).length + b) (vmul (post.getD b []) y)
        = (pre ++ x :: post).set (pre.length + (b + 1)) (vmul ((x :: post).getD (b + 1) []) y) := by
      intro b
      simp [List.append_assoc, add_assoc, add_comm 1 b]
    have hg0 := hg 0 (by simp)
    rw [h0] at hg0
    have hA' : (vsub A (g (pre ++ vmul x y :: post))).length = n := by
      rw [vsub_length, hA, hg0, min_self]
    have := ih (pre ++ [x]) (vsub A (g (pre ++ vmul x y :: post))) hA' (by
      intro b hb
      rw [hs b]
      exact hg (b + 1) (by simpa using hb))
    rw [subRepl]
    refine ⟨this.1, ?_⟩
    rw [this.2, vsub_getD _ _ (by rw [hA, hg0]), List.length_cons, Finset.sum_range_succ', h0,
      Nat.sub_sub, add_comm]
    simp only [hs]

theorem gT_spec (n : ℕ) : ∀ (s : ℕ) (L : List (List ℕ)), L.length = s + 1 →
    (∀ row ∈ L, row.length = n) →
    (gT s L).length = n ∧ ∀ j : Fin n, (gT s L).getD j 0 = av (toFn L (s + 1) n) j := by
  intro s
  induction s with
  | zero =>
    intro L hL hrows
    obtain ⟨y, rfl⟩ : ∃ y, L = [y] := List.length_eq_one_iff.mp hL
    have hy : y.length = n := hrows y (by simp)
    refine ⟨by simp [gT, hy], fun j => ?_⟩
    have hj : (j : ℕ) < y.length := by rw [hy]; exact j.2
    have h1 := av_cons (fun i : Fin n => y.getD i 0) (toFn [] 0 n) j
    rw [av_zero, Fin.sum_univ_zero, add_zero, mul_one, sum_ne_eq, ← toFn_cons,
      ← vsum_eq_fin y n hy] at h1
    rw [h1]
    simp [gT, List.getD_eq_getElem?_getD, hj]
  | succ s ih =>
    intro L hL hrows
    obtain ⟨y, xs, rfl⟩ : ∃ y xs, L = y :: xs := List.exists_cons_of_length_eq_add_one hL
    have hxs : xs.length = s + 1 := by simpa using hL
    have hy : y.length = n := hrows y (by simp)
    have hxrows : ∀ row ∈ xs, row.length = n := fun r hr => hrows r (by simp [hr])
    obtain ⟨hl, hg⟩ := ih xs hxs hxrows
    -- the rows with one row multiplied by `y`
    have hLb : ∀ b < xs.length,
        (xs.set b (vmul (xs.getD b []) y)).length = s + 1 ∧
        ∀ row ∈ xs.set b (vmul (xs.getD b []) y), row.length = n := by
      intro b hb
      refine ⟨by simpa using hxs, fun row hrow => ?_⟩
      rcases List.mem_or_eq_of_mem_set hrow with h | h
      · exact hxrows row h
      · rw [h, vmul_length, row_length hxrows b hb, hy, min_self]
    have hA : (mulSub (vsum y) y (gT s xs)).length = n := by
      rw [mulSub_length, hy, hl, min_self]
    have hsub := fun j => subRepl_getD (gT s) y j n xs [] (mulSub (vsum y) y (gT s xs)) hA (by
      intro b hb
      simp only [List.nil_append, List.length_nil, zero_add]
      exact (ih _ (hLb b hb).1 (hLb b hb).2).1)
    rw [gT]
    refine ⟨(hsub 0).1, fun j => ?_⟩
    rw [(hsub j).2, mulSub_getD _ _ _ (by rw [hy, hl]), hg j, toFn_cons]
    have h1 := av_cons (fun i : Fin n => y.getD i 0) (toFn xs (s + 1) n) j
    rw [sum_ne_eq, ← vsum_eq_fin y n hy] at h1
    have h2 : ∑ b ∈ range xs.length,
        (gT s (xs.set b (vmul (xs.getD b []) y))).getD j 0
        = ∑ b : Fin (s + 1), av (Function.update (toFn xs (s + 1) n) b
            (fun i => toFn xs (s + 1) n b i * y.getD i 0)) j := by
      rw [hxs, ← Fin.sum_univ_eq_sum_range
        (fun b => (gT s (xs.set b (vmul (xs.getD b []) y))).getD j 0) (s + 1)]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb : (b : ℕ) < xs.length := by rw [hxs]; exact b.2
      rw [(ih _ (hLb b hb).1 (hLb b hb).2).2 j, toFn_set _ _ _ _ hb]
      congr 2
      funext i
      rw [vmul_getD]
      rfl
    simp only [List.nil_append, List.length_nil, zero_add]
    rw [h2]
    omega

theorem gS_spec (n : ℕ) (s : ℕ) (L : List (List ℕ)) (hL : L.length = s)
    (hrows : ∀ row ∈ L, row.length = n) :
    (gS n s L).length = n ∧ ∀ j : Fin n, (gS n s L).getD j 0 = av (toFn L s n) j := by
  cases s with
  | zero =>
    refine ⟨by simp [gS], fun j => ?_⟩
    rw [av_zero]
    simp [gS, List.getD_eq_getElem?_getD]
  | succ s => exact gT_spec n s L hL hrows

theorem nintGo_getD (n s : ℕ) : ∀ (post pre : List (List ℕ)),
    (nintGo n s pre post).length = post.length ∧ ∀ a < post.length,
      (nintGo n s pre post).getD a []
        = vmul (post.getD a []) (gS n s ((pre ++ post).eraseIdx (pre.length + a))) := by
  intro post
  induction post with
  | nil => intro pre; simp [nintGo]
  | cons x post ih =>
    intro pre
    obtain ⟨h1, h2⟩ := ih (pre ++ [x])
    refine ⟨by simp [nintGo, h1], fun a ha => ?_⟩
    cases a with
    | zero =>
      simp [nintGo, List.eraseIdx_append_of_length_le]
    | succ a =>
      have := h2 a (by simpa using ha)
      simp only [nintGo, List.getD_cons_succ, this]
      congr 2
      simp [List.append_assoc, add_assoc, add_comm 1 a]

/-- The rows of `nint`. -/
theorem nint_spec (n s : ℕ) (X : List (List ℕ)) (hX : X.length = s + 1)
    (hrows : ∀ row ∈ X, row.length = n) (a : Fin (s + 1)) (j : Fin n) :
    ((nint n X).getD a []).getD j 0
      = ∑ φ : Fin (s + 1) → Fin n with (Function.Injective φ ∧ φ a = j),
          ∏ b, toFn X (s + 1) n b (φ b) := by
  have ha : (a : ℕ) < X.length := by rw [hX]; exact a.2
  have h := (nintGo_getD n (X.length - 1) X []).2 a ha
  have hE : (X.eraseIdx a).length = s := by
    rw [List.length_eraseIdx_of_lt ha, hX]; rfl
  have hErows : ∀ row ∈ X.eraseIdx a, row.length = n :=
    fun r hr => hrows r (List.mem_of_mem_eraseIdx hr)
  rw [nint, h, vmul_getD, sum_inj_fixed, ← toFn_eraseIdx]
  simp only [List.nil_append, List.length_nil, zero_add, hX, Nat.add_sub_cancel]
  rw [(gS_spec n s _ hE hErows).2 j]
  rfl

theorem nint_length (n : ℕ) (X : List (List ℕ)) : (nint n X).length = X.length :=
  (nintGo_getD n (X.length - 1) X []).1

theorem nint_shape (n s : ℕ) (X : List (List ℕ)) (hX : X.length = s + 1)
    (hrows : ∀ row ∈ X, row.length = n) : ∀ row ∈ nint n X, row.length = n := by
  intro row hrow
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hrow
  rw [nint_length] at ha
  have h := (nintGo_getD n (X.length - 1) X []).2 a ha
  have hE : (X.eraseIdx a).length = s := by
    rw [List.length_eraseIdx_of_lt ha, hX]; rfl
  have hErows : ∀ row ∈ X.eraseIdx a, row.length = n :=
    fun r hr => hrows r (List.mem_of_mem_eraseIdx hr)
  have h' : (nint n X)[a] = (nint n X).getD a [] := by
    rw [List.getD_eq_getElem _ _ (by rw [nint_length]; exact ha)]
  rw [h', nint, h, vmul_length, row_length hrows a ha]
  simp only [List.nil_append, List.length_nil, zero_add, hX, Nat.add_sub_cancel]
  rw [(gS_spec n s _ hE hErows).1, min_self]

end Sec11
end Structural
end Minc24
