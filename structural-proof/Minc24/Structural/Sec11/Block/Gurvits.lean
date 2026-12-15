/-
Section 11, block capacity bound, part 1: the Gurvits step for nonnegative matrices with the
degree bounded by the support of the eliminated column, and its iteration along a list.

* `qpoly_natDegree_le_supp` : the degree of `qpoly W S j0` is at most the number of nonzero
  entries of the column `j0`;
* `qpoly_roots_real'`       : real-rootedness when only the columns different from `j0` are
  positive (the column `j0` is nonnegative);
* `gurvits_step_supp`       : the Gurvits step with the factor `gur (min d s)`;
* `elim_list`               : elimination of the columns of a list.
-/
import Mathlib
import Minc24.Capacity

set_option linter.unusedSectionVars false

open Finset Function Polynomial

namespace Minc24
namespace Structural
namespace Sec11

open Minc24.Cap

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The degree of `qpoly W S j0` is at most the number of nonzero entries of the column `j0`. -/
theorem qpoly_natDegree_le_supp (W : I → I → ℝ) (S : Finset I) (j0 : I) :
    (qpoly W S j0).natDegree ≤ #{i | W i j0 ≠ 0} := by
  unfold qpoly
  refine natDegree_sum_le_of_forall_le _ _ fun f _ => ?_
  by_cases h : ∏ i, W i (f i) = 0
  · rw [h]; simp
  · refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    unfold fib
    apply Finset.card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [← ne_eq, Finset.prod_ne_zero_iff] at h
    have := h i (mem_univ _)
    rwa [hi] at this

/-- **Real-rootedness** when the column `j0` is only nonnegative: the other columns are positive
and there is a column `j1 ≠ j0` outside `S`. -/
theorem qpoly_roots_real' (W : I → I → ℝ) (S : Finset I) (j0 : I) (hj0 : j0 ∉ S)
    (hW : ∀ i j, j ≠ j0 → 0 < W i j) (hW0 : ∀ i, 0 ≤ W i j0) (j1 : I) (hj1 : j1 ∉ S)
    (hj10 : j1 ≠ j0) (hcard : S.card ≤ Fintype.card I) (a : ℂ)
    (ha : ((qpoly W S j0).map Complex.ofRealHom).IsRoot a) : a.im = 0 ∧ a.re ≤ 0 := by
  rw [qpoly_map, IsRoot, qpoly_eval] at ha
  have key : ∀ u : ℂ, 0 < u.re → (u * a).re ≤ 0 := by
    intro u hu
    by_contra hcon
    push Not at hcon
    refine qq_ne_zero S _ u ?_ ?_ ?_ hcard ha
    · intro j hj i
      have hjne : j ≠ j0 := fun h => hj0 (h ▸ hj)
      rw [ite_eq_right hjne]
      simp [hW i j hjne]
    · intro j hj i
      by_cases hjj : j = j0
      · rw [ite_eq_left hjj]
        subst hjj
        rcases (hW0 i).eq_or_lt with h0 | hpos
        · left
          rw [← h0]
          simp
        · right
          have : u * (Complex.ofRealHom (W i j) * a) = ((W i j : ℝ) : ℂ) * (u * a) := by
            simp only [Complex.ofRealHom_eq_coe]; ring
          rw [this, Complex.re_ofReal_mul]
          exact mul_pos hpos hcon
      · right
        rw [ite_eq_right hjj]
        have : u * Complex.ofRealHom (W i j) = ((W i j : ℝ) : ℂ) * u := by
          simp only [Complex.ofRealHom_eq_coe]; ring
        rw [this, Complex.re_ofReal_mul]
        exact mul_pos (hW i j hjj) hu
    · intro i
      refine ⟨j1, hj1, ?_⟩
      rw [ite_eq_right hj10]
      simp [(hW i j1 hj10).ne']
  have h1 := key 1 (by simp)
  rw [one_mul] at h1
  refine ⟨?_, h1⟩
  by_contra him
  have h2 := key (1 + ((a.re - 1) / a.im : ℝ) * Complex.I) (by simp)
  have e : ((1 + ((a.re - 1) / a.im : ℝ) * Complex.I) * a).re
      = a.re - (a.re - 1) / a.im * a.im := by
    simp [Complex.add_re, Complex.mul_re]
  rw [e, div_mul_cancel₀ _ him] at h2
  linarith

/-- `gur 0 = gur 1 = 1`. -/
theorem gur_of_le_one {m : ℕ} (hm : m ≤ 1) : gur m = 1 := by
  rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> simp [h, gur]

/-- **Gurvits step** for a nonnegative matrix: eliminating the column `j0` costs the factor
`gur (min d s)`, where `d` is the number of columns not yet eliminated and `s` is the number of
nonzero entries of the column `j0`. -/
theorem gurvits_step_supp (A : I → I → ℝ) (hA : ∀ i j, 0 ≤ A i j) (T : Finset I) (j0 : I)
    (hj0 : j0 ∉ T) (hne : ∃ i, A i j0 ≠ 0) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (h : ∀ x : I → ℝ, (∀ j, 0 < x j) →
      Γ * ∏ j ∈ Tᶜ, x j ≤ qq (fun i j => A i j * (if j ∈ T then 1 else x j)) T) :
    ∀ x : I → ℝ, (∀ j, 0 < x j) →
      gur (min (Fintype.card I - T.card) #{i | A i j0 ≠ 0}) * Γ * ∏ j ∈ (insert j0 T)ᶜ, x j
        ≤ qq (fun i j => A i j * (if j ∈ insert j0 T then 1 else x j)) (insert j0 T) := by
  intro x hx
  set W' : I → I → ℝ := fun i j => A i j * (if j ∈ insert j0 T then 1 else x j) with hW'
  have hW'nn : ∀ i j, 0 ≤ W' i j := by
    intro i j
    simp only [hW']
    split_ifs
    · simpa using hA i j
    · exact mul_nonneg (hA i j) (hx j).le
  have hW'j0 : ∀ i, W' i j0 = A i j0 := by
    intro i
    simp [hW']
  have hTcard : T.card < Fintype.card I := Finset.card_lt_univ_of_notMem hj0
  have hj0C : j0 ∈ Tᶜ := by simpa using hj0
  set Γ' : ℝ := Γ * ∏ j ∈ (insert j0 T)ᶜ, x j with hΓ'def
  have hΓ' : 0 ≤ Γ' := mul_nonneg hΓ (Finset.prod_nonneg fun j _ => (hx j).le)
  -- the capacity hypothesis in terms of the column `j0`
  have hcap : ∀ t : ℝ, 0 < t →
      Γ' * t ≤ qq (fun i j => if j = j0 then W' i j * t else W' i j) T := by
    intro t ht
    have e : (fun i j => if j = j0 then W' i j * t else W' i j)
        = fun i j => A i j * (if j ∈ T then 1 else update x j0 t j) := by
      funext i j
      by_cases hj : j = j0
      · subst hj; simp [hW', hj0]
      · simp only [hW', Finset.mem_insert, hj, false_or, update_of_ne hj, ite_false]
    rw [e]
    have h1 := h (update x j0 t) (fun j => by
      by_cases hj : j = j0
      · subst hj; simpa using ht
      · rw [update_of_ne hj]; exact hx j)
    have e2 : ∏ j ∈ Tᶜ, update x j0 t j = t * ∏ j ∈ (insert j0 T)ᶜ, x j := by
      rw [← Finset.mul_prod_erase _ _ hj0C, update_self, Finset.compl_insert]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [e2] at h1
    calc Γ' * t = Γ * (t * ∏ j ∈ (insert j0 T)ᶜ, x j) := by rw [hΓ'def]; ring
      _ ≤ _ := h1
  have hgoal : gur (min (Fintype.card I - T.card) #{i | A i j0 ≠ 0}) * Γ
        * ∏ j ∈ (insert j0 T)ᶜ, x j
      = gur (min (Fintype.card I - T.card) #{i | A i j0 ≠ 0}) * Γ' := by
    rw [hΓ'def]; ring
  rw [hgoal]
  by_cases hd : Fintype.card I - T.card = 1
  · -- `j0` is the last column
    rw [hd, gur_of_le_one (Nat.min_le_left _ _), one_mul]
    have huniv : insert j0 T = univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hj0]
      omega
    have h1 := hcap 1 one_pos
    simp only [mul_one, ite_self] at h1
    refine h1.trans (le_of_eq ?_)
    unfold qq
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hf j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hf.fib_eq_of_range hj0 (fun i => by rw [huniv]; exact mem_univ _), hd]
      · exact hf j hj
    · intro hf j hj
      exact hf j (Finset.mem_insert_of_mem hj)
  · -- the general case: perturb the columns different from `j0`
    have hd2 : 2 ≤ Fintype.card I - T.card := by omega
    obtain ⟨j1, -, hj1⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert j0 T) (t := univ)
      (by rw [Finset.card_insert_of_notMem hj0, Finset.card_univ]; omega)
    have hj1j0 : j1 ≠ j0 := fun h => hj1 (h ▸ Finset.mem_insert_self _ _)
    have hj1T : j1 ∉ T := fun h => hj1 (Finset.mem_insert_of_mem h)
    have hs : 1 ≤ #{i | A i j0 ≠ 0} := by
      obtain ⟨i, hi⟩ := hne
      exact Finset.card_pos.mpr ⟨i, by simpa using hi⟩
    set Wε : ℝ → I → I → ℝ := fun ε i j => W' i j + ε * (if j = j0 then 0 else 1) with hWε
    have main : ∀ ε : ℝ, 0 < ε →
        gur (min (Fintype.card I - T.card) #{i | A i j0 ≠ 0}) * Γ'
          ≤ qq (Wε ε) (insert j0 T) := by
      intro ε hε
      have hWεnn : ∀ i j, 0 ≤ Wε ε i j := by
        intro i j
        simp only [hWε]
        split_ifs
        · simpa using hW'nn i j
        · simpa using add_nonneg (hW'nn i j) hε.le
      have hWεj0 : ∀ i, Wε ε i j0 = A i j0 := by
        intro i
        simp [hWε, hW'j0]
      have hdeg : (qpoly (Wε ε) T j0).natDegree
          ≤ min (Fintype.card I - T.card) #{i | A i j0 ≠ 0} := by
        refine le_min (qpoly_natDegree_le _ T j0 hj0) ?_
        have := qpoly_natDegree_le_supp (Wε ε) T j0
        simp only [hWεj0] at this
        exact this
      have key := gurvits (qpoly (Wε ε) T j0)
        (min (Fintype.card I - T.card) #{i | A i j0 ≠ 0}) (by omega) hdeg
        (qpoly_coeff_nonneg (Wε ε) hWεnn T j0)
        (qpoly_roots_real' (Wε ε) T j0 hj0
          (fun i j hj => by
            simp only [hWε, ite_eq_right hj, mul_one]
            exact add_pos_of_nonneg_of_pos (hW'nn i j) hε)
          (fun i => hWεnn i j0) j1 hj1T hj1j0 hTcard.le)
        Γ' hΓ' (by
          intro t ht
          rw [qpoly_eval]
          refine (hcap t ht).trans (qq_mono _ _ ?_ ?_ T)
          · intro i j
            show 0 ≤ (if j = j0 then W' i j * t else W' i j)
            split_ifs
            · exact mul_nonneg (hW'nn i j) ht.le
            · exact hW'nn i j
          · intro i j
            show (if j = j0 then W' i j * t else W' i j)
              ≤ (if j = j0 then Wε ε i j * t else Wε ε i j)
            by_cases hj : j = j0
            · simp [hWε, hj]
            · simp only [hWε, ite_eq_right hj, mul_one]
              linarith)
      rw [qpoly_coeff_one] at key
      exact key
    have hcont : Continuous fun ε : ℝ => qq (Wε ε) (insert j0 T) := by
      unfold qq
      simp only [hWε]
      fun_prop
    have h0 : qq (Wε 0) (insert j0 T) = qq W' (insert j0 T) := by
      congr 1
      funext i j
      simp [hWε]
    rw [← h0]
    exact ge_of_tendsto ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) fun ε hε => main ε hε)

/-- **Iteration**: the columns outside `T` are eliminated in the order of the list `l`.  The
index offset `k` is there for the induction. -/
theorem elim_list (A : I → I → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hne : ∀ j, ∃ i, A i j ≠ 0) :
    ∀ (l : List I) (k : ℕ) (T : Finset I) (Γ : ℝ), 0 ≤ Γ → l.Nodup → (∀ j, j ∈ l ↔ j ∉ T) →
      (∀ x : I → ℝ, (∀ j, 0 < x j) →
        Γ * ∏ j ∈ Tᶜ, x j ≤ qq (fun i j => A i j * (if j ∈ T then 1 else x j)) T) →
      ((l.zipIdx k).map fun p => gur (min (l.length + k - p.2) #{i | A i p.1 ≠ 0})).prod * Γ
        ≤ qq A univ := by
  intro l
  induction l with
  | nil =>
    intro k T Γ _ _ hmem h
    have hT : T = univ := by
      ext j
      have := hmem j
      simp only [List.not_mem_nil, false_iff, not_not] at this
      simp [this]
    subst hT
    have h1 := h (fun _ => 1) (fun _ => one_pos)
    simpa using h1
  | cons j0 l IH =>
    intro k T Γ hΓ hnd hmem h
    have hj0 : j0 ∉ T := (hmem j0).mp List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hcard : Fintype.card I - T.card = l.length + 1 := by
      have e : Tᶜ = (j0 :: l).toFinset := by
        ext j
        simp only [mem_compl, List.mem_toFinset]
        exact (hmem j).symm
      rw [← Finset.card_compl, e, List.toFinset_card_of_nodup hnd, List.length_cons]
    have step := gurvits_step_supp A hA T j0 hj0 (hne j0) Γ hΓ h
    rw [hcard] at step
    have hmem' : ∀ j, j ∈ l ↔ j ∉ insert j0 T := by
      intro j
      have := hmem j
      simp only [List.mem_cons] at this
      simp only [Finset.mem_insert, not_or]
      constructor
      · intro hj
        exact ⟨fun hjj => hnd'.1 (hjj ▸ hj), (this.mp (Or.inr hj))⟩
      · rintro ⟨hjj, hjT⟩
        exact (this.mpr hjT).resolve_left hjj
    have key := IH (k + 1) (insert j0 T) (gur (min (l.length + 1) #{i | A i j0 ≠ 0}) * Γ)
      (mul_nonneg (gur_nonneg _) hΓ) hnd'.2 hmem' step
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons]
    have e1 : (j0 :: l).length + k - k = l.length + 1 := by simp
    have e2 : (j0 :: l).length + k = l.length + (k + 1) := by simp; omega
    simp only [e1]
    rw [e2]
    calc gur (min (l.length + 1) #{i | A i j0 ≠ 0})
          * ((l.zipIdx (k + 1)).map fun p =>
              gur (min (l.length + (k + 1) - p.2) #{i | A i p.1 ≠ 0})).prod * Γ
        = ((l.zipIdx (k + 1)).map fun p =>
              gur (min (l.length + (k + 1) - p.2) #{i | A i p.1 ≠ 0})).prod
            * (gur (min (l.length + 1) #{i | A i j0 ≠ 0}) * Γ) := by ring
      _ ≤ _ := key

end Sec11
end Structural
end Minc24
