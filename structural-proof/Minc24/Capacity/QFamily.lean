/-
Capacity lower bound, part C: the family `qq W S`.

For a matrix `W : I → C → R` and a set `S` of columns,

  `qq W S = ∑_{f : I → C, every column of S is hit exactly once} ∏_i W i (f i)`.

So `qq W ∅ = ∏_i ∑_j W i j`, `qq W univ = per W`, and in general `qq W S` is the coefficient of
`∏_{j ∈ S} s_j` in `∏_i (∑_j W i j s_j)` at `s_j = 1` for `j ∉ S`.

Main results:
* `qpoly`: the dependence on one column (outside `S`) as a polynomial; its coefficient of
  `X` is `qq W (insert j0 S)`;
* `qq_ne_zero`: non-vanishing when the columns of `S` are positive and the other entries lie in
  an open half-plane (or vanish);
* `qpoly_roots_real`: real-rootedness for positive matrices.
-/
import Minc24.Capacity.Gurvits

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Minc24.Cap

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- The number of rows which `f` sends to the column `j`. -/
def fib (f : I → C) (j : C) : ℕ := #{i | f i = j}

/-- `f` hits every column of `S` exactly once. -/
def Hits (S : Finset C) (f : I → C) : Prop := ∀ j ∈ S, fib f j = 1

instance (S : Finset C) : DecidablePred (Hits (I := I) S) := fun f => by
  unfold Hits; infer_instance

theorem fib_eq_one_iff (f : I → C) (j : C) : fib f j = 1 ↔ ∃! i, f i = j := by
  unfold fib
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · have : a ∈ ({i | f i = j} : Finset I) := by rw [ha]; simp
      simpa using this
    · intro y hy
      have : y ∈ ({a} : Finset I) := by rw [← ha]; simp [hy]
      simpa using this
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact hu y
    · rintro rfl; exact ha

theorem fib_sum (f : I → C) (T : Finset C) : ∑ j ∈ T, fib f j = #{i | f i ∈ T} := by
  have h : Set.MapsTo f ↑({i | f i ∈ T} : Finset I) ↑T := by
    intro i hi
    simpa using hi
  rw [card_eq_sum_card_fiberwise h]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold fib
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨h ▸ hj, h⟩
  · exact fun h => h.2

theorem Hits.fib_add_card {S : Finset C} {f : I → C} (h : Hits S f) {j0 : C} (hj0 : j0 ∉ S) :
    fib f j0 + S.card = #{i | f i ∈ insert j0 S} := by
  rw [← fib_sum, Finset.sum_insert hj0, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul,
    mul_one]

theorem Hits.fib_le {S : Finset C} {f : I → C} (h : Hits S f) {j0 : C} (hj0 : j0 ∉ S) :
    fib f j0 ≤ Fintype.card I - S.card := by
  have := h.fib_add_card hj0
  have h2 : #{i | f i ∈ insert j0 S} ≤ Fintype.card I := Finset.card_le_univ _
  omega

theorem Hits.range_of_fib_eq {S : Finset C} {f : I → C} (h : Hits S f) {j0 : C} (hj0 : j0 ∉ S)
    (hcard : S.card ≤ Fintype.card I) (hfib : fib f j0 = Fintype.card I - S.card) (i : I) :
    f i ∈ insert j0 S := by
  have h1 := h.fib_add_card hj0
  have h2 : #{i | f i ∈ insert j0 S} = Fintype.card I := by omega
  rw [Finset.card_eq_iff_eq_univ] at h2
  have : i ∈ ({i | f i ∈ insert j0 S} : Finset I) := by rw [h2]; exact mem_univ _
  simpa using this

theorem Hits.fib_eq_of_range {S : Finset C} {f : I → C} (h : Hits S f) {j0 : C} (hj0 : j0 ∉ S)
    (hr : ∀ i, f i ∈ insert j0 S) : fib f j0 = Fintype.card I - S.card := by
  have h1 := h.fib_add_card hj0
  have h2 : ({i | f i ∈ insert j0 S} : Finset I) = univ := by
    ext i; simp only [mem_filter, mem_univ, true_and, iff_true]; exact hr i
  rw [h2, Finset.card_univ] at h1
  omega

/-- There is an `f` which hits every column of `S` once and sends all other rows to `j0`. -/
theorem exists_hits (S : Finset C) (j0 : C) (hj0 : j0 ∉ S) (hcard : S.card ≤ Fintype.card I) :
    ∃ f : I → C, Hits S f ∧ ∀ i, f i ∈ insert j0 S := by
  classical
  obtain ⟨e⟩ : Nonempty (↥S ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  refine ⟨fun i => if h : ∃ j : ↥S, e j = i then ((Classical.choose h : ↥S) : C) else j0, ?_, ?_⟩
  · intro j hj
    rw [fib_eq_one_iff]
    refine ⟨e ⟨j, hj⟩, ?_, ?_⟩
    · have h : ∃ j' : ↥S, e j' = e ⟨j, hj⟩ := ⟨_, rfl⟩
      simp only [dite_eq_left h]
      have := e.injective (Classical.choose_spec h)
      rw [this]
    · intro y hy
      by_cases h : ∃ j' : ↥S, e j' = y
      · simp only [dite_eq_left h] at hy
        have h1 : Classical.choose h = ⟨j, hj⟩ := Subtype.ext hy
        rw [← Classical.choose_spec h, h1]
      · simp only [dite_eq_right h] at hy
        exact absurd (hy ▸ hj) hj0
  · intro i
    by_cases h : ∃ j' : ↥S, e j' = i
    · simp only [dite_eq_left h]
      exact Finset.mem_insert_of_mem (Classical.choose h).2
    · simp only [dite_eq_right h]
      exact Finset.mem_insert_self _ _

section Semiring

variable {R : Type*} [CommSemiring R]

/-- The partial permanent: sum over the maps `f` hitting every column of `S` exactly once. -/
def qq (W : I → C → R) (S : Finset C) : R := ∑ f : I → C with Hits S f, ∏ i, W i (f i)

theorem qq_empty (W : I → C → R) : qq W ∅ = ∏ i, ∑ j, W i j := by
  unfold qq
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset C)) W
  rw [Fintype.piFinset_univ] at h
  rw [h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp [Hits]

theorem map_qq {R' : Type*} [CommSemiring R'] (φ : R →+* R') (W : I → C → R) (S : Finset C) :
    φ (qq W S) = qq (fun i j => φ (W i j)) S := by
  simp [qq, map_sum, map_prod]

theorem hits_univ_iff (f : I → I) : Hits univ f ↔ Function.Bijective f := by
  rw [Function.bijective_iff_existsUnique]
  unfold Hits
  simp only [mem_univ, true_implies, fib_eq_one_iff]

theorem qq_univ_eq_permanent (A : Matrix I I R) : qq (fun i j => A i j) univ = A.permanent := by
  rw [← Matrix.permanent_transpose]
  unfold qq Matrix.permanent
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm I) _ => (σ : I → I)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    exact (hits_univ_iff _).mpr σ.bijective
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f ((hits_univ_iff f).mp hf), mem_univ _, rfl⟩
  · intro σ _
    rfl

/-- The dependence of `qq W S` on the column `j0`, scaled by `X`. -/
noncomputable def qpoly (W : I → C → R) (S : Finset C) (j0 : C) : R[X] :=
  ∑ f : I → C with Hits S f, Polynomial.C (∏ i, W i (f i)) * X ^ fib f j0

theorem qpoly_eval (W : I → C → R) (S : Finset C) (j0 : C) (t : R) :
    (qpoly W S j0).eval t = qq (fun i j => if j = j0 then W i j * t else W i j) S := by
  unfold qpoly qq
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  have h : ∀ i, (if f i = j0 then W i (f i) * t else W i (f i))
      = W i (f i) * (if f i = j0 then t else 1) := by
    intro i; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  rfl

theorem qpoly_coeff (W : I → C → R) (S : Finset C) (j0 : C) (k : ℕ) :
    (qpoly W S j0).coeff k = ∑ f : I → C with (Hits S f ∧ fib f j0 = k), ∏ i, W i (f i) := by
  unfold qpoly
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩

theorem qpoly_coeff_one (W : I → C → R) (S : Finset C) (j0 : C) :
    (qpoly W S j0).coeff 1 = qq W (insert j0 S) := by
  rw [qpoly_coeff]
  unfold qq
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h2
    · exact h1 j hj
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_insert_of_mem hj), h _ (Finset.mem_insert_self _ _)⟩

theorem qpoly_natDegree_le (W : I → C → R) (S : Finset C) (j0 : C) (hj0 : j0 ∉ S) :
    (qpoly W S j0).natDegree ≤ Fintype.card I - S.card := by
  unfold qpoly
  refine natDegree_sum_le_of_forall_le _ _ fun f hf => ?_
  have hf' : Hits S f := by simpa using hf
  exact (natDegree_C_mul_X_pow_le _ _).trans (hf'.fib_le hj0)

theorem qpoly_map {R' : Type*} [CommSemiring R'] (φ : R →+* R') (W : I → C → R) (S : Finset C)
    (j0 : C) : (qpoly W S j0).map φ = qpoly (fun i j => φ (W i j)) S j0 := by
  simp [qpoly, Polynomial.map_sum, Polynomial.map_prod]

end Semiring

theorem qq_nonneg (W : I → C → ℝ) (hW : ∀ i j, 0 ≤ W i j) (S : Finset C) : 0 ≤ qq W S :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW _ _

theorem qq_mono (W W' : I → C → ℝ) (hW : ∀ i j, 0 ≤ W i j) (hWW' : ∀ i j, W i j ≤ W' i j)
    (S : Finset C) : qq W S ≤ qq W' S :=
  Finset.sum_le_sum fun _ _ => Finset.prod_le_prod₀ (fun _ _ => hW _ _) fun _ _ => hWW' _ _

theorem qpoly_coeff_nonneg (W : I → C → ℝ) (hW : ∀ i j, 0 ≤ W i j) (S : Finset C) (j0 : C)
    (k : ℕ) : 0 ≤ (qpoly W S j0).coeff k := by
  rw [qpoly_coeff]
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hW _ _

/-! ### Non-vanishing -/

/-- The top coefficient of `qpoly` is a positive real when the columns in `insert j0 S` are
positive. -/
theorem qpoly_top_coeff_ne_zero (W : I → C → ℂ) (S : Finset C) (j0 : C) (hj0 : j0 ∉ S)
    (hpos : ∀ j ∈ insert j0 S, ∀ i, (W i j).im = 0 ∧ 0 < (W i j).re)
    (hcard : S.card ≤ Fintype.card I) :
    (qpoly W S j0).coeff (Fintype.card I - S.card) ≠ 0 := by
  rw [qpoly_coeff]
  have hterm : ∀ f ∈ ({f | Hits S f ∧ fib f j0 = Fintype.card I - S.card} : Finset (I → C)),
      ∏ i, W i (f i) = ((∏ i, (W i (f i)).re : ℝ) : ℂ) := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hpos (f i) (hf.1.range_of_fib_eq hj0 hcard hf.2 i) i
    exact Complex.ext rfl (by simp [this.1])
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  apply ne_of_gt
  apply Finset.sum_pos
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    exact Finset.prod_pos fun i _ => (hpos (f i) (hf.1.range_of_fib_eq hj0 hcard hf.2 i) i).2
  · obtain ⟨f, hf1, hf2⟩ := exists_hits (I := I) S j0 hj0 hcard
    exact ⟨f, by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hf1, hf1.fib_eq_of_range hj0 hf2⟩⟩

/-- Openness of the half-plane condition for finitely many points. -/
theorem exists_eps {κ : Type*} [Finite κ] (c : κ → ℂ) (u : ℂ)
    (h : ∀ k, c k = 0 ∨ 0 < (u * c k).re) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k, (c k = 0 ∨ 0 < (u * (1 + ε * Complex.I) * c k).re) ∧
      (c k = 0 ∨ 0 < (u * (1 - ε * Complex.I) * c k).re) := by
  have h1 : ∀ k, ∀ᶠ ε : ℝ in nhds 0, (c k = 0 ∨ 0 < (u * (1 + ε * Complex.I) * c k).re) ∧
      (c k = 0 ∨ 0 < (u * (1 - ε * Complex.I) * c k).re) := by
    intro k
    rcases h k with h0 | hpos
    · exact Filter.Eventually.of_forall fun ε => ⟨Or.inl h0, Or.inl h0⟩
    · have c1 : Continuous fun ε : ℝ => (u * (1 + ε * Complex.I) * c k).re := by fun_prop
      have c2 : Continuous fun ε : ℝ => (u * (1 - ε * Complex.I) * c k).re := by fun_prop
      have e1 := (c1.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using hpos))
      have e2 := (c2.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using hpos))
      filter_upwards [e1, e2] with ε h1 h2 using ⟨Or.inr h1, Or.inr h2⟩
  have h2 := Filter.eventually_all.mpr h1
  have h3 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ∀ k,
      (c k = 0 ∨ 0 < (u * (1 + ε * Complex.I) * c k).re) ∧
      (c k = 0 ∨ 0 < (u * (1 - ε * Complex.I) * c k).re) :=
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => hε).and
      (h2.filter_mono nhdsWithin_le_nhds)
  exact h3.exists

/-- **Non-vanishing.** If the columns of `S` are positive reals, all other entries are zero or
lie in a common open half-plane, and each row has a nonzero entry outside `S`, then
`qq W S ≠ 0`. -/
theorem qq_ne_zero : ∀ (S : Finset C) (W : I → C → ℂ) (u : ℂ),
    (∀ j ∈ S, ∀ i, (W i j).im = 0 ∧ 0 < (W i j).re) →
    (∀ j, j ∉ S → ∀ i, W i j = 0 ∨ 0 < (u * W i j).re) →
    (∀ i, ∃ j, j ∉ S ∧ W i j ≠ 0) → S.card ≤ Fintype.card I → qq W S ≠ 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro W u _ hW hrow _
    rw [qq_empty, Finset.prod_ne_zero_iff]
    intro i _ hzero
    have hpos : 0 < (u * ∑ j, W i j).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_pos'
      · intro j _
        rcases hW j (Finset.notMem_empty j) i with h | h
        · rw [h]; simp
        · exact h.le
      · obtain ⟨j, _, hj⟩ := hrow i
        exact ⟨j, mem_univ _, (hW j (Finset.notMem_empty _) i).resolve_left hj⟩
    rw [hzero] at hpos
    simp at hpos
  | insert j0 S hj0 IH =>
    intro W u hS hW hrow hcard
    rw [Finset.card_insert_of_notMem hj0] at hcard
    have hI : 0 < Fintype.card I := by omega
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hI
    obtain ⟨j1, hj1, hne1⟩ := hrow i0
    have hu : u ≠ 0 := by
      rintro rfl
      have := (hW j1 hj1 i0).resolve_left hne1
      simp at this
    rw [← qpoly_coeff_one]
    -- the induction hypothesis, applied to the column `j0` scaled by `t`
    have hIH : ∀ (t u' : ℂ), (t = 0 ∨ 0 < (u' * t).re) →
        (∀ j, j ∉ insert j0 S → ∀ i, W i j = 0 ∨ 0 < (u' * W i j).re) →
        (qpoly W S j0).eval t ≠ 0 := by
      intro t u' ht hW'
      rw [qpoly_eval]
      apply IH _ u'
      · intro j hj i
        have hjne : j ≠ j0 := fun h => hj0 (h ▸ hj)
        rw [ite_eq_right hjne]
        exact hS j (Finset.mem_insert_of_mem hj) i
      · intro j hj i
        by_cases hjj : j = j0
        · subst hjj
          rw [ite_eq_left rfl]
          rcases ht with rfl | ht
          · left; simp
          · right
            obtain ⟨him, hre⟩ := hS j (Finset.mem_insert_self _ _) i
            have e : W i j = ((W i j).re : ℂ) := Complex.ext rfl (by simp [him])
            rw [e, ← mul_assoc, mul_comm u', mul_assoc, Complex.re_ofReal_mul]
            exact mul_pos hre ht
        · rw [ite_eq_right hjj]
          exact hW' j (by simp [hjj, hj]) i
      · intro i
        obtain ⟨j, hj, hne⟩ := hrow i
        have hjj : j ≠ j0 := fun h => hj (h ▸ Finset.mem_insert_self _ _)
        refine ⟨j, fun h => hj (Finset.mem_insert_of_mem h), ?_⟩
        rw [ite_eq_right hjj]
        exact hne
      · omega
    obtain ⟨ε, hε, hεs⟩ := exists_eps
      (fun p : I × C => if p.2 ∈ insert j0 S then 0 else W p.1 p.2) u (by
        rintro ⟨i, j⟩
        by_cases hj : j ∈ insert j0 S
        · left; simp [hj]
        · simp only [ite_eq_right hj]; exact hW j hj i)
    have hW1 : ∀ j, j ∉ insert j0 S → ∀ i,
        W i j = 0 ∨ 0 < (u * (1 + ε * Complex.I) * W i j).re := by
      intro j hj i
      have := (hεs (i, j)).1
      simpa only [ite_eq_right hj] using this
    have hW2 : ∀ j, j ∉ insert j0 S → ∀ i,
        W i j = 0 ∨ 0 < (u * (1 - ε * Complex.I) * W i j).re := by
      intro j hj i
      have := (hεs (i, j)).2
      simpa only [ite_eq_right hj] using this
    refine coeff_one_ne_zero_of_roots _ (hIH 0 u (Or.inl rfl) hW) ?_
      (u * (1 + ε * Complex.I)) (u * (1 - ε * Complex.I)) ?_ ?_
    · have := le_natDegree_of_ne_zero
        (qpoly_top_coeff_ne_zero W S j0 hj0 hS (by omega))
      omega
    · intro c h1 h2
      have e1 : (u * (1 + ε * Complex.I) * c).re = (u * c).re - ε * (u * c).im := by
        have : u * (1 + ε * Complex.I) * c = u * c + (ε : ℂ) * (Complex.I * (u * c)) := by ring
        rw [this]
        simp
        ring
      have e2 : (u * (1 - ε * Complex.I) * c).re = (u * c).re + ε * (u * c).im := by
        have : u * (1 - ε * Complex.I) * c = u * c - (ε : ℂ) * (Complex.I * (u * c)) := by ring
        rw [this]
        simp
        ring
      rw [e1] at h1
      rw [e2] at h2
      have hre : (u * c).re = 0 := by linarith
      have him : (u * c).im = 0 := by
        have : ε * (u * c).im = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hε.ne'
        · exact h
      have : u * c = 0 := Complex.ext hre him
      exact (mul_eq_zero.mp this).resolve_left hu
    · intro a ha
      constructor
      · by_contra hcon
        push Not at hcon
        exact hIH a _ (Or.inr hcon) hW1 ha
      · by_contra hcon
        push Not at hcon
        exact hIH a _ (Or.inr hcon) hW2 ha

/-- **Real-rootedness.** For a positive real matrix, the polynomial `qpoly W S j0` has only
real nonpositive roots. -/
theorem qpoly_roots_real (W : I → C → ℝ) (hW : ∀ i j, 0 < W i j) (S : Finset C) (j0 : C)
    (hj0 : j0 ∉ S) (hcard : S.card ≤ Fintype.card I) (a : ℂ)
    (ha : ((qpoly W S j0).map Complex.ofRealHom).IsRoot a) : a.im = 0 ∧ a.re ≤ 0 := by
  rw [qpoly_map, IsRoot, qpoly_eval] at ha
  have key : ∀ u : ℂ, 0 < u.re → (u * a).re ≤ 0 := by
    intro u hu
    by_contra hcon
    push Not at hcon
    have hane : a ≠ 0 := by
      rintro rfl
      simp at hcon
    refine qq_ne_zero S _ u ?_ ?_ ?_ hcard ha
    · intro j hj i
      have hjne : j ≠ j0 := fun h => hj0 (h ▸ hj)
      rw [ite_eq_right hjne]
      simp [hW i j]
    · intro j hj i
      right
      by_cases hjj : j = j0
      · rw [ite_eq_left hjj]
        have : u * (Complex.ofRealHom (W i j) * a) = ((W i j : ℝ) : ℂ) * (u * a) := by
          simp only [Complex.ofRealHom_eq_coe]; ring
        rw [this, Complex.re_ofReal_mul]
        exact mul_pos (hW i j) hcon
      · rw [ite_eq_right hjj]
        have : u * Complex.ofRealHom (W i j) = ((W i j : ℝ) : ℂ) * u := by
          simp only [Complex.ofRealHom_eq_coe]; ring
        rw [this, Complex.re_ofReal_mul]
        exact mul_pos (hW i j) hu
    · intro i
      refine ⟨j0, hj0, ?_⟩
      rw [ite_eq_left rfl]
      refine mul_ne_zero ?_ hane
      simp [(hW i j0).ne']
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

end Minc24.Cap
