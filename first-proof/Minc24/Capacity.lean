/-
Proposition 3.1 of the paper: the capacity lower bound on selected columns.

  `per A ≥ v_{n-k} ∏_{j ∈ K} ∏_i (1 - A_ij)^(1 - A_ij)`

for a doubly stochastic `A` and a set `K` of `k < n` columns.

The proof follows Section 3 of the paper, restructured so that no multivariate stability theory
is needed:

* `Capacity/Pair.lean`   : the pair lemma (Lemma 3.2) and its iteration over one column;
* `Capacity/Gurvits.lean`: the univariate Gurvits lemma (Lemma 3.3);
* `Capacity/QFamily.lean`: the polynomials `Ψ` (here `qq W S`), their non-vanishing on
  half-planes and real-rootedness;
* `Capacity/Column.lean` : the dependence of `qq W S` on one column;
* this file: the two capacity inductions and the limit to general doubly stochastic matrices.
-/
import Minc24.Capacity.Column

open Finset Function

namespace Minc24

namespace Cap

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Part II: eliminating the columns of `K` (pair lemma) -/

/-- Capacity invariant for the elimination of the columns in `S`. The matrix `V` holds the
variables: `V i j = 1` on eliminated columns; on the other columns the variable `V i j` carries
the exponent `A i j`. -/
theorem partII (A : I → I → ℝ) (hA : ∀ i j, 0 < A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) :
    ∀ S : Finset I, S.card < Fintype.card I → ∀ V : I → I → ℝ, (∀ i j, 0 < V i j) →
      (∀ j ∈ S, ∀ i, V i j = 1) →
      (∏ j ∈ S, ∏ i, (1 - A i j) ^ (1 - A i j)) * ∏ j ∈ Sᶜ, ∏ i, V i j ^ A i j
        ≤ qq (fun i j => A i j * V i j) S := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ V hV _
    rw [Finset.prod_empty, one_mul, Finset.compl_empty, qq_empty, Finset.prod_comm]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ =>
      Real.rpow_nonneg (hV i j).le _) fun i _ => ?_
    exact Real.geom_mean_le_arith_mean_weighted univ (A i) (V i) (fun j _ => (hA i j).le)
      (hrow i) (fun j _ => (hV i j).le)
  | insert j S hj IH =>
    intro hcard V hV hV1
    rw [Finset.card_insert_of_notMem hj] at hcard
    have hcardS : S.card < Fintype.card I := by omega
    -- another column
    obtain ⟨j1, -, hj1⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert j S) (t := univ) (by rw [Finset.card_insert_of_notMem hj, Finset.card_univ]; omega)
    have hj1j : j1 ≠ j := fun h => hj1 (h ▸ Finset.mem_insert_self _ _)
    have hj1S : j1 ∉ S := fun h => hj1 (Finset.mem_insert_of_mem h)
    have hA1 : ∀ i, A i j < 1 := by
      intro i
      have h1 : ∑ j' ∈ ({j, j1} : Finset I), A i j' ≤ ∑ j', A i j' :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j' _ _ => (hA i j').le
      rw [Finset.sum_pair hj1j.symm, hrow i] at h1
      have := hA i j1
      linarith
    set W : I → I → ℝ := fun i j' => A i j' * V i j' with hWdef
    have hWpos : ∀ i j', 0 < W i j' := fun i j' => mul_pos (hA i j') (hV i j')
    have hWnn : ∀ i j', 0 ≤ W i j' := fun i j' => (hWpos i j').le
    set a : I → ℝ := fun i => A i j with hadef
    have ha0 : ∀ i, 0 < a i := fun i => hA i j
    have ha0' : ∀ i, 0 ≤ a i := fun i => (ha0 i).le
    set Γ : ℝ := (∏ j' ∈ S, ∏ i, (1 - A i j') ^ (1 - A i j'))
      * ∏ j' ∈ (insert j S)ᶜ, ∏ i, V i j' ^ A i j' with hΓ
    have hjC : j ∈ Sᶜ := by simpa using hj
    have key := one_column a ha0 hA1 (hcol j) (fun ζ => qq (colMat W j a ζ) S)
      (fun ζ i t => colMat_affine W S j a ζ i t)
      (fun ζ hζ => colMat_N0 hWnn S j ha0' hζ)
      (fun ζ i hζ => colMat_N1 hWnn S j ha0' hζ i)
      (fun ζ i i' hne hζ => colMat_N2 hWnn S j ha0' hζ i i' hne)
      (fun ζ i i' hne hζ => colMat_ray W hWnn S (fun j' _ i => hWpos i j') j hj
        (fun i => ⟨j1, hj1S, hj1j, hWpos i j1⟩) a ha0 hcardS.le ζ hζ i i' hne)
      Γ (by
        intro ζ hζ
        have h := IH hcardS (fun i j' => if j' = j then ζ i else V i j')
          (fun i j' => by
            show 0 < (if j' = j then ζ i else V i j')
            split_ifs
            · exact hζ i
            · exact hV i j')
          (fun j' hj' i => by
            have hne : j' ≠ j := fun h => hj (h ▸ hj')
            show (if j' = j then ζ i else V i j') = 1
            rw [ite_eq_right hne]
            exact hV1 j' (Finset.mem_insert_of_mem hj') i)
        have e1 : (fun i j' => A i j' * (if j' = j then ζ i else V i j')) = colMat W j a ζ := by
          funext i j'
          simp only [colMat, hWdef, hadef]
          split_ifs with h
          · rw [h]
          · rfl
        have e2 : ∏ j' ∈ Sᶜ, ∏ i, (if j' = j then ζ i else V i j') ^ A i j'
            = (∏ i, ζ i ^ a i) * ∏ j' ∈ (insert j S)ᶜ, ∏ i, V i j' ^ A i j' := by
          rw [← Finset.mul_prod_erase _ _ hjC, Finset.compl_insert]
          congr 1
          · simp [hadef]
          · refine Finset.prod_congr rfl fun j' hj' => ?_
            have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
            simp [hne]
        rw [e1, e2] at h
        calc Γ * ∏ r, ζ r ^ a r
            = (∏ j' ∈ S, ∏ i, (1 - A i j') ^ (1 - A i j'))
              * ((∏ i, ζ i ^ a i) * ∏ j' ∈ (insert j S)ᶜ, ∏ i, V i j' ^ A i j') := by
              rw [hΓ]; ring
          _ ≤ _ := h)
    rw [sum_single_sub] at key
    have e3 : (fun i j' => if j' = j then a i else W i j') = fun i j' => A i j' * V i j' := by
      funext i j'
      split_ifs with h
      · rw [h, hV1 j (Finset.mem_insert_self _ _) i, mul_one]
      · rfl
    rw [e3] at key
    rw [Finset.prod_insert hj]
    calc (∏ i, (1 - A i j) ^ (1 - A i j)) * (∏ j' ∈ S, ∏ i, (1 - A i j') ^ (1 - A i j'))
          * ∏ j' ∈ (insert j S)ᶜ, ∏ i, V i j' ^ A i j'
        = (∏ r, (1 - a r) ^ (1 - a r)) * Γ := by rw [hΓ]; ring
      _ ≤ _ := key

/-! ### Part I: eliminating the remaining columns (Gurvits) -/

theorem gurvits_step (A : I → I → ℝ) (hA : ∀ i j, 0 < A i j) (T : Finset I) (j0 : I)
    (hj0 : j0 ∉ T) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (h : ∀ x : I → ℝ, (∀ j, 0 < x j) →
      Γ * ∏ j ∈ Tᶜ, x j ≤ qq (fun i j => A i j * (if j ∈ T then 1 else x j)) T) :
    ∀ x : I → ℝ, (∀ j, 0 < x j) →
      gur (Fintype.card I - T.card) * Γ * ∏ j ∈ (insert j0 T)ᶜ, x j
        ≤ qq (fun i j => A i j * (if j ∈ insert j0 T then 1 else x j)) (insert j0 T) := by
  intro x hx
  set W' : I → I → ℝ := fun i j => A i j * (if j ∈ insert j0 T then 1 else x j) with hW'
  have hW'pos : ∀ i j, 0 < W' i j := by
    intro i j
    simp only [hW']
    split_ifs
    · simpa using hA i j
    · exact mul_pos (hA i j) (hx j)
  have hTcard : T.card < Fintype.card I := Finset.card_lt_univ_of_notMem hj0
  have hj0C : j0 ∈ Tᶜ := by simpa using hj0
  have hΓ' : 0 ≤ Γ * ∏ j ∈ (insert j0 T)ᶜ, x j :=
    mul_nonneg hΓ (Finset.prod_nonneg fun j _ => (hx j).le)
  have key := gurvits (qpoly W' T j0) (Fintype.card I - T.card) (by omega)
    (qpoly_natDegree_le W' T j0 hj0) (qpoly_coeff_nonneg W' (fun i j => (hW'pos i j).le) T j0)
    (qpoly_roots_real W' hW'pos T j0 hj0 hTcard.le) (Γ * ∏ j ∈ (insert j0 T)ᶜ, x j) hΓ' (by
      intro t ht
      rw [qpoly_eval]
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
      calc (Γ * ∏ j ∈ (insert j0 T)ᶜ, x j) * t = Γ * (t * ∏ j ∈ (insert j0 T)ᶜ, x j) := by ring
        _ ≤ _ := h1)
  rw [qpoly_coeff_one] at key
  calc gur (Fintype.card I - T.card) * Γ * ∏ j ∈ (insert j0 T)ᶜ, x j
      = gur (Fintype.card I - T.card) * (Γ * ∏ j ∈ (insert j0 T)ᶜ, x j) := by ring
    _ ≤ _ := key

theorem partI (A : I → I → ℝ) (hA : ∀ i j, 0 < A i j) (K : Finset I) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (h : ∀ x : I → ℝ, (∀ j, 0 < x j) →
      Γ * ∏ j ∈ Kᶜ, x j ≤ qq (fun i j => A i j * (if j ∈ K then 1 else x j)) K) :
    ∀ D : Finset I, Disjoint K D → ∀ x : I → ℝ, (∀ j, 0 < x j) →
      vdw (Fintype.card I - K.card) * Γ * ∏ j ∈ (K ∪ D)ᶜ, x j
        ≤ vdw (Fintype.card I - (K ∪ D).card)
          * qq (fun i j => A i j * (if j ∈ K ∪ D then 1 else x j)) (K ∪ D) := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ x hx
    rw [Finset.union_empty]
    have := h x hx
    calc vdw (Fintype.card I - K.card) * Γ * ∏ j ∈ Kᶜ, x j
        = vdw (Fintype.card I - K.card) * (Γ * ∏ j ∈ Kᶜ, x j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (vdw_pos _).le
  | insert j0 D hj0 IH =>
    intro hdisj x hx
    have hj0K : j0 ∉ K := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self _ _)
    have hdisj' : Disjoint K D := hdisj.mono_right (Finset.subset_insert _ _)
    have hj0T : j0 ∉ K ∪ D := by simp [hj0K, hj0]
    rw [Finset.union_insert]
    have IH' := IH hdisj'
    generalize K ∪ D = T at hj0T IH' ⊢
    have hTcard : T.card < Fintype.card I := Finset.card_lt_univ_of_notMem hj0T
    have hv := vdw_pos (Fintype.card I - T.card)
    have step := gurvits_step A hA T j0 hj0T
      (vdw (Fintype.card I - K.card) * Γ / vdw (Fintype.card I - T.card))
      (div_nonneg (mul_nonneg (vdw_pos _).le hΓ) hv.le) (by
        intro x hx
        rw [div_mul_eq_mul_div, div_le_iff₀' hv]
        exact IH' x hx) x hx
    rw [Finset.card_insert_of_notMem hj0T]
    have hsucc : Fintype.card I - T.card = (Fintype.card I - (T.card + 1)) + 1 := by omega
    have hvs : vdw (Fintype.card I - T.card)
        = gur (Fintype.card I - T.card) * vdw (Fintype.card I - (T.card + 1)) := by
      have := vdw_succ (Fintype.card I - (T.card + 1))
      rw [← hsucc] at this
      exact this
    calc vdw (Fintype.card I - K.card) * Γ * ∏ j ∈ (insert j0 T)ᶜ, x j
        = vdw (Fintype.card I - (T.card + 1)) * (gur (Fintype.card I - T.card)
            * (vdw (Fintype.card I - K.card) * Γ / vdw (Fintype.card I - T.card))
            * ∏ j ∈ (insert j0 T)ᶜ, x j) := by
          have e : vdw (Fintype.card I - (T.card + 1)) * (gur (Fintype.card I - T.card)
              * (vdw (Fintype.card I - K.card) * Γ / vdw (Fintype.card I - T.card))
              * ∏ j ∈ (insert j0 T)ᶜ, x j)
              = (gur (Fintype.card I - T.card) * vdw (Fintype.card I - (T.card + 1)))
                * (vdw (Fintype.card I - K.card) * Γ) / vdw (Fintype.card I - T.card)
                * ∏ j ∈ (insert j0 T)ᶜ, x j := by ring
          rw [e, ← hvs]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left step (vdw_pos _).le

/-- The capacity bound for positive doubly stochastic matrices, in terms of `qq`. -/
theorem capacity_pos (A : I → I → ℝ) (hA : ∀ i j, 0 < A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) (K : Finset I) (hK : K.card < Fintype.card I) :
    vdw (Fintype.card I - K.card) * ∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j) ≤ qq A univ := by
  have hA1 : ∀ i j, A i j ≤ 1 := by
    intro i j
    rw [← hrow i]
    exact Finset.single_le_sum (f := fun j => A i j) (fun j _ => (hA i j).le) (Finset.mem_univ j)
  have h2 : ∀ x : I → ℝ, (∀ j, 0 < x j) →
      (∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j)) * ∏ j ∈ Kᶜ, x j
        ≤ qq (fun i j => A i j * (if j ∈ K then 1 else x j)) K := by
    intro x hx
    have := partII A hA hrow hcol K hK (fun _ j => if j ∈ K then 1 else x j)
      (fun i j => by
        show 0 < (if j ∈ K then (1 : ℝ) else x j)
        split_ifs
        · exact one_pos
        · exact hx j)
      (fun j hj i => by simp [hj])
    have e : ∏ j ∈ Kᶜ, ∏ i, (if j ∈ K then (1 : ℝ) else x j) ^ A i j = ∏ j ∈ Kᶜ, x j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjK : j ∉ K := by simpa using hj
      simp only [ite_eq_right hjK]
      rw [← Real.rpow_sum_of_pos (hx j), hcol j, Real.rpow_one]
    rw [e] at this
    exact this
  have hΓ : 0 ≤ ∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j) :=
    Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (by linarith [hA1 i j]) _
  have h1 := partI A hA K _ hΓ h2 Kᶜ disjoint_compl_right (fun _ => 1) (fun _ => one_pos)
  rw [Finset.union_compl, Finset.compl_univ, Finset.prod_empty, mul_one, Finset.card_univ,
    Nat.sub_self, vdw_zero, one_mul] at h1
  have e : (fun i j => A i j * (if j ∈ (univ : Finset I) then 1 else (1 : ℝ))) = A := by
    funext i j; simp
  rw [e] at h1
  exact h1

/-! ### The limit to general doubly stochastic matrices -/

/-- `x ↦ x^x` on `[0, ∞)` agrees with the continuous function `exp (x log x)`. -/
theorem rpow_self_eq (x : ℝ) (hx : 0 ≤ x) : x ^ x = Real.exp (x * Real.log x) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [Real.rpow_def_of_pos h, mul_comm]

end Cap

open Cap in
/-- **Proposition 3.1** (capacity lower bound on selected columns). -/
theorem capacity : CapacityStatement := by
  intro n A K hA hrow hcol hK
  have hn : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hA1 : ∀ i j, A i j ≤ 1 := by
    intro i j
    rw [← hrow i]
    exact Finset.single_le_sum (f := fun j => A i j) (fun j _ => hA i j) (Finset.mem_univ j)
  -- the perturbed matrix
  set B : ℝ → Fin n → Fin n → ℝ := fun ε i j => (1 - ε) * A i j + ε / n with hB
  have hBpos : ∀ ε, 0 < ε → ε ≤ 1 → ∀ i j, 0 < B ε i j := by
    intro ε h0 h1 i j
    have h2 : 0 ≤ (1 - ε) * A i j := mul_nonneg (by linarith) (hA i j)
    have h3 : 0 < ε / n := by positivity
    simp only [hB]
    linarith
  have hBrow : ∀ ε i, ∑ j, B ε i j = 1 := by
    intro ε i
    simp only [hB]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrow i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hBcol : ∀ ε j, ∑ i, B ε i j = 1 := by
    intro ε j
    simp only [hB]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcol j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hBle : ∀ ε, 0 < ε → ε ≤ 1 → ∀ i j, B ε i j ≤ 1 := by
    intro ε h0 h1 i j
    rw [← hBrow ε i]
    exact Finset.single_le_sum (f := fun j => B ε i j) (fun j _ => (hBpos ε h0 h1 i j).le)
      (Finset.mem_univ j)
  -- both sides as continuous functions of `ε`
  set g : ℝ → ℝ := fun ε => vdw (n - K.card)
    * ∏ j ∈ K, ∏ i, Real.exp ((1 - B ε i j) * Real.log (1 - B ε i j)) with hg
  set r : ℝ → ℝ := fun ε => ∑ σ : Equiv.Perm (Fin n), ∏ i, B ε (σ i) i with hr
  have hgc : Continuous g := by
    have hBc : ∀ i j, Continuous fun ε => B ε i j := by
      intro i j
      simp only [hB]
      fun_prop
    simp only [hg]
    refine continuous_const.mul (continuous_finsetProd _ fun j _ =>
      continuous_finsetProd _ fun i _ => ?_)
    exact Real.continuous_exp.comp
      (Real.continuous_mul_log.comp (continuous_const.sub (hBc i j)))
  have hrc : Continuous r := by
    simp only [hr, hB]
    fun_prop
  have hle : ∀ ε, 0 < ε → ε ≤ 1 → g ε ≤ r ε := by
    intro ε h0 h1
    have h := capacity_pos (B ε) (hBpos ε h0 h1) (hBrow ε) (hBcol ε) K (by simpa using hK)
    rw [Fintype.card_fin] at h
    have e1 : g ε = vdw (n - K.card) * ∏ j ∈ K, ∏ i, (1 - B ε i j) ^ (1 - B ε i j) := by
      simp only [hg]
      congr 1
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
      rw [rpow_self_eq _ (by linarith [hBle ε h0 h1 i j])]
    have e2 : r ε = qq (B ε) univ := by
      have := qq_univ_eq_permanent (Matrix.of (B ε))
      simp only [Matrix.of_apply] at this
      rw [this]
      rfl
    rw [e1, e2]
    exact h
  have hg0 : g 0 = vdw (n - K.card) * ∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j) := by
    simp only [hg, hB]
    congr 1
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    rw [rpow_self_eq _ (by linarith [hA1 i j])]
    simp
  have hr0 : r 0 = A.permanent := by
    simp only [hr, hB]
    unfold Matrix.permanent
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
    simp
  rw [← hg0, ← hr0]
  refine le_of_tendsto_of_tendsto ((hgc.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hrc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun ε hε => hle ε hε.1 hε.2)

end Minc24

#print axioms Minc24.capacity
