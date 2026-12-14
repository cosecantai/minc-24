/-
Step 4 of the proof of Proposition 8.1: the operator norm of `M = Y_i D Y_jᵀ`.
-/
import Minc24.Structural.Split.Gram

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

open Tail (Qm Qm_transpose Qm_mul_Qm)

variable {n : ℕ}

theorem sum_prod_mul_prod {a : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin a → Fin n) :
    ∑ x : Fin a → Fin n, (∏ s, A (u s) (x s)) * ∏ s, B (x s) (v s)
      = ∏ s, (A * B) (u s) (v s) := by
  simp only [Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib.symm

theorem mulVec_sum_fun {α β ι : Type*} [Fintype β] (A : Matrix α β ℝ) (s : Finset ι)
    (f : ι → β → ℝ) :
    A *ᵥ (fun y => ∑ t ∈ s, f t y) = fun x => ∑ t ∈ s, (A *ᵥ f t) x := by
  funext x
  show ∑ y, A x y * ∑ t ∈ s, f t y = ∑ t ∈ s, ∑ y, A x y * f t y
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The tensor `y_S` without normalisation: `Yh a x S = ∑_u ∏_s Q(x_s, u_s)` over the orderings
`u` of `S`. -/
noncomputable def Yh (a : ℕ) (x : Fin a → Fin n) (S : Finset (Fin n)) : ℝ :=
  ∑ u : Fin a → Fin n, (∏ s, Qm n (x s) (u s)) * ordE a u S

theorem Yh_eq_zero {a : ℕ} (x : Fin a → Fin n) {S : Finset (Fin n)} (hS : S.card ≠ a) :
    Yh a x S = 0 := by
  unfold Yh
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [ordE_eq_zero u hS, mul_zero]

theorem Yh_gram (hn : n ≠ 0) (a : ℕ) (S S' : Finset (Fin n)) :
    ∑ x : Fin a → Fin n, Yh a x S * Yh a x S' = perE (Qm n) a S S' := by
  unfold Yh perE
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : ∀ x : Fin a → Fin n,
      (∏ s, Qm n (x s) (u s)) * ordE a u S * ((∏ s, Qm n (x s) (v s)) * ordE a v S')
        = ordE a u S * ordE a v S' * ((∏ s, (Qm n)ᵀ (u s) (x s)) * ∏ s, Qm n (x s) (v s)) := by
    intro x
    simp only [Matrix.transpose_apply]
    ring
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, sum_prod_mul_prod, Qm_transpose,
    Qm_mul_Qm hn]

/-- The disjointness matrix. -/
def DJ : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := fun T S => if Disjoint S T then 1 else 0

/-- The Gram matrix. -/
noncomputable def GM (a : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  fun S S' => perE (Qm n) a S S'

/-- The lift `ψ_a` as a function on all subsets. -/
def lift (a : ℕ) (ψ : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun S => if S.card = a then zeta ψ S else 0

theorem DJ_transpose : (DJ : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)ᵀ = DJ := by
  ext T S
  simp only [DJ, Matrix.transpose_apply, disjoint_comm]

theorem DJ_lift {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (a : ℕ) (hta : t ≤ a)
    (T : Finset (Fin n)) :
    (DJ *ᵥ lift a ψ) T = (-1) ^ t * ((n - T.card - t).choose (a - t) : ℝ) * zeta ψ T := by
  rw [← h.sum_disjoint_card_zeta T a hta, Finset.sum_filter]
  show ∑ S, DJ T S * lift a ψ S = _
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h1 : S.card = a <;> by_cases h2 : Disjoint S T <;> simp [DJ, lift, h1, h2]

theorem GM_eq_zero (a : ℕ) (g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) (hS : S.card ≠ a) :
    (GM a *ᵥ g) S = 0 := by
  show ∑ S', GM a S S' * g S' = 0
  refine Finset.sum_eq_zero fun S' _ => ?_
  rw [GM, perE_eq_zero _ _ _ _ (fun h => hS h.1), zero_mul]

theorem GM_congr (a : ℕ) {g g' : Finset (Fin n) → ℝ} (hgg : ∀ S, S.card = a → g S = g' S) :
    GM a *ᵥ g = GM a *ᵥ g' := by
  funext S
  show ∑ S', GM a S S' * g S' = ∑ S', GM a S S' * g' S'
  refine Finset.sum_congr rfl fun S' _ => ?_
  by_cases hS' : S'.card = a
  · rw [hgg S' hS']
  · rw [GM, perE_eq_zero _ _ _ _ (fun h => hS' h.2), zero_mul, zero_mul]

theorem GM_lift {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (a : ℕ) (hat : a + t ≤ n)
    (S : Finset (Fin n)) :
    (GM a *ᵥ lift a ψ) S = (a.factorial : ℝ) * (gJ n a t : ℝ) * lift a ψ S := by
  by_cases hS : S.card = a
  · rw [GM_congr a (g' := zeta ψ) (fun S' hS' => by simp [lift, hS'])]
    show ∑ S', perE (Qm n) a S S' * zeta ψ S' = _
    rw [gram_zeta h a hat S hS, lift, ifp hS]
  · rw [GM_eq_zero a _ S hS, lift, ifn hS, mul_zero]

/-- The eigenvalue of `D Γ_j Dᵀ` on the lifts of `K_t` to the `i`-subsets. -/
noncomputable def cK (n i j t : ℕ) : ℝ :=
  (j.factorial : ℝ) * (gJ n j t : ℝ) * ((n - j - t).choose (i - t) : ℝ)
    * ((n - i - t).choose (j - t) : ℝ)

/-- The eigenvalue of `D Γ_j Dᵀ Γ_i`. -/
noncomputable def cT (n i j t : ℕ) : ℝ := cK n i j t * ((i.factorial : ℝ) * (gJ n i t : ℝ))

theorem K_lift {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (i j : ℕ) (hti : t ≤ i)
    (hij : i ≤ j) (hn : i + j ≤ n) (S : Finset (Fin n)) (hS : S.card = i) :
    (DJ *ᵥ (GM j *ᵥ (DJ *ᵥ lift i ψ))) S = cK n i j t * zeta ψ S := by
  set d : ℝ := (-1) ^ t * ((n - j - t).choose (i - t) : ℝ) with hd
  have h1 : GM j *ᵥ (DJ *ᵥ lift i ψ) = GM j *ᵥ (d • lift j ψ) := by
    refine GM_congr j fun T hT => ?_
    rw [DJ_lift h i hti T, hT]
    simp [lift, hT, hd]
  have h2 : GM j *ᵥ (d • lift j ψ)
      = (d * ((j.factorial : ℝ) * (gJ n j t : ℝ))) • lift j ψ := by
    rw [Matrix.mulVec_smul]
    funext T
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [GM_lift h j (by omega) T]
    ring
  rw [h1, h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, DJ_lift h j (by omega) S, hS, cK]
  have hsq : ((-1 : ℝ) ^ t) * ((-1) ^ t) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hd]
  linear_combination ((j.factorial : ℝ) * (gJ n j t : ℝ) * ((n - j - t).choose (i - t) : ℝ)
    * ((n - i - t).choose (j - t) : ℝ) * zeta ψ S) * hsq

theorem quadY (hn : n ≠ 0) (a : ℕ) (θ : Finset (Fin n) → ℝ) :
    ∑ x : Fin a → Fin n, (∑ S, Yh a x S * θ S) ^ 2 = ∑ S, θ S * (GM a *ᵥ θ) S := by
  have : ∀ S, θ S * (GM a *ᵥ θ) S
      = ∑ S', ∑ x : Fin a → Fin n, (Yh a x S * θ S) * (Yh a x S' * θ S') := by
    intro S
    show θ S * ∑ S', GM a S S' * θ S' = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [GM, ← Yh_gram hn, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl fun S _ => this S]
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]

theorem K_quad_eq (hn : n ≠ 0) (j : ℕ) (f : Finset (Fin n) → ℝ) :
    ∑ S, f S * (DJ *ᵥ (GM j *ᵥ (DJ *ᵥ f))) S
      = ∑ y : Fin j → Fin n, (∑ T, Yh j y T * (DJ *ᵥ f) T) ^ 2 := by
  have h1 := sum_mulVec_mul DJ (GM j *ᵥ (DJ *ᵥ f)) f
  rw [DJ_transpose] at h1
  rw [quadY hn j (DJ *ᵥ f), Finset.sum_congr rfl fun S _ => mul_comm (f S) _, h1]
  exact Finset.sum_congr rfl fun T _ => mul_comm _ _

theorem lift_K_quad {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (i j : ℕ) (hti : t ≤ i)
    (hij : i ≤ j) (hn : i + j ≤ n) :
    ∑ S, lift i ψ S * (DJ *ᵥ (GM j *ᵥ (DJ *ᵥ lift i ψ))) S
      = cK n i j t * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta ψ S ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.card = i
  · rw [K_lift h i j hti hij hn S hS, lift, ifp hS, ifp hS]; ring
  · rw [lift, ifn hS, ifn hS, zero_mul, mul_zero]

theorem lift_G_quad {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (i : ℕ) (hat : i + t ≤ n) :
    ∑ S, lift i ψ S * (GM i *ᵥ lift i ψ) S
      = ((i.factorial : ℝ) * (gJ n i t : ℝ))
        * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta ψ S ^ 2 := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [GM_lift h i hat S]
  by_cases hS : S.card = i
  · rw [lift, ifp hS, ifp hS]; ring
  · rw [lift, ifn hS, ifn hS, zero_mul, mul_zero]

theorem sum_orth (i : ℕ) (h2i : 2 * i ≤ n) (κ : ℕ → Finset (Fin n) → ℝ)
    (hκ : ∀ t, t ≤ i → Harm t (κ t)) (a b : ℕ → ℝ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i),
        (∑ t' ∈ range (i + 1), a t' * zeta (κ t') S) * (∑ t ∈ range (i + 1), b t * zeta (κ t) S)
      = ∑ t ∈ range (i + 1), a t * b t
          * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta (κ t) S ^ 2 := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' ht' => ?_
  have ht'i : t' ≤ i := by have := Finset.mem_range.mp ht'; omega
  rw [Finset.sum_comm, Finset.sum_eq_single t']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  · intro t ht hne
    have hti : t ≤ i := by have := Finset.mem_range.mp ht; omega
    have h0 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i),
        zeta (κ t') S * zeta (κ t) S = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (hκ t hti).orthogonal (hκ t' ht'i) hlt i hti (by omega)
        rw [← this]
        exact Finset.sum_congr rfl fun S _ => mul_comm _ _
      · exact (hκ t' ht'i).orthogonal (hκ t hti) hgt i ht'i (by omega)
    calc ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i),
          a t' * zeta (κ t') S * (b t * zeta (κ t) S)
        = a t' * b t * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i),
            zeta (κ t') S * zeta (κ t) S := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
      _ = 0 := by rw [h0, mul_zero]
  · intro h; exact absurd ht' h

/-- The map `M = Y_i D Y_jᵀ` (without the normalisations). -/
noncomputable def Mmat (i j : ℕ) : Matrix (Fin i → Fin n) (Fin j → Fin n) ℝ :=
  fun x y => ∑ T : Finset (Fin n), ∑ S : Finset (Fin n), Yh j y T * (DJ T S * Yh i x S)

theorem Mmat_transpose_mulVec (i j : ℕ) (z : (Fin i → Fin n) → ℝ) (y : Fin j → Fin n) :
    ((Mmat i j)ᵀ *ᵥ z) y
      = ∑ T, Yh j y T * (DJ *ᵥ (fun S => ∑ x : Fin i → Fin n, Yh i x S * z x)) T := by
  show ∑ x, Mmat i j x y * z x
    = ∑ T, Yh j y T * ∑ S, DJ T S * ∑ x : Fin i → Fin n, Yh i x S * z x
  simp only [Mmat, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring

/-- Step 4: `‖Mᵀ z‖² ≤ max_t (c_t γ_t) ‖z‖²`, the maximum being attained at some `t ≤ i`. -/
theorem Mmat_opBound (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hn : i + j ≤ n) :
    ∃ t, t ≤ i ∧ 0 ≤ cT n i j t ∧ OpBoundSq (Mmat (n := n) i j)ᵀ (cT n i j t) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image (range (i + 1)) (fun t => cT n i j t)
    ⟨0, by simp⟩
  have ht0' : t0 ≤ i := by have := Finset.mem_range.mp ht0; omega
  -- nonnegativity of `c_t N_t` and `γ_t N_t`
  have hKnn : ∀ (t : ℕ) (ψ : Finset (Fin n) → ℝ), Harm t ψ → t ≤ i →
      0 ≤ cK n i j t * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta ψ S ^ 2 := by
    intro t ψ h hti
    rw [← lift_K_quad h i j hti hij hn, K_quad_eq hn0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGnn : ∀ (t : ℕ) (ψ : Finset (Fin n) → ℝ), Harm t ψ → t ≤ i →
      0 ≤ ((i.factorial : ℝ) * (gJ n i t : ℝ))
        * ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta ψ S ^ 2 := by
    intro t ψ h hti
    rw [← lift_G_quad h i (by omega), ← quadY hn0]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the maximum is nonnegative: test with the constant function
  have hm0 : 0 ≤ cT n i j t0 := by
    set ψ0 : Finset (Fin n) → ℝ := fun Z => if Z = ∅ then 1 else 0 with hψ0
    have hH : Harm 0 ψ0 := by
      refine ⟨fun Z hZ => ?_, fun S => ?_⟩
      · simp only [hψ0]
        rw [ifn]
        intro h; exact hZ (by rw [h]; rfl)
      · unfold Dn
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [hψ0]
        rw [ifn (Finset.insert_ne_empty x S)]
    have hz : ∀ S : Finset (Fin n), zeta ψ0 S = 1 := by
      intro S
      unfold zeta
      rw [Finset.sum_eq_single ∅]
      · simp [hψ0]
      · intro Z _ hZ; simp [hψ0, hZ]
      · intro h; exact absurd (Finset.empty_mem_powerset S) h
    have hNpos : 0 < ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta ψ0 S ^ 2 := by
      simp only [hz, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : (univ.filter (fun S : Finset (Fin n) => S.card = i)).card = n.choose i := by
        have h1 : univ.filter (fun S : Finset (Fin n) => S.card = i)
            = (univ : Finset (Fin n)).powersetCard i := by
          ext S; simp [Finset.mem_powersetCard]
        rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hc]
      exact_mod_cast Nat.choose_pos (by omega)
    have h1 := hKnn 0 ψ0 hH (Nat.zero_le _)
    have h2 := hGnn 0 ψ0 hH (Nat.zero_le _)
    have h3 : 0 ≤ cK n i j 0 := nonneg_of_mul_nonneg_left h1 hNpos
    have h4 : 0 ≤ (i.factorial : ℝ) * (gJ n i 0 : ℝ) := nonneg_of_mul_nonneg_left h2 hNpos
    have h5 : 0 ≤ cT n i j 0 := mul_nonneg h3 h4
    exact h5.trans (hmax 0 (by simp))
  refine ⟨t0, ht0', hm0, fun z => ?_⟩
  set φ : Finset (Fin n) → ℝ := fun S => ∑ x : Fin i → Fin n, Yh i x S * z x with hφdef
  have hφsupp : ∀ S : Finset (Fin n), S.card ≠ i → φ S = 0 := by
    intro S hS
    simp only [hφdef]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Yh_eq_zero x hS, zero_mul]
  obtain ⟨κ, hκ, hdec⟩ := exists_decomp i φ hφsupp
  have hφ : φ = fun S => ∑ t ∈ range (i + 1), lift i (κ t) S := by
    funext S
    by_cases hS : S.card = i
    · rw [hdec S hS]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [lift, ifp hS]
    · rw [hφsupp S hS]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [lift, ifn hS]
  set NN : ℕ → ℝ := fun t =>
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i), zeta (κ t) S ^ 2 with hNN
  set X : ℝ := ∑ y, ((Mmat (n := n) i j)ᵀ *ᵥ z) y ^ 2 with hX
  set Z : ℝ := ∑ x, z x ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `χ = K φ` on the `i`-sets
  set χ : Finset (Fin n) → ℝ := fun S => ∑ t ∈ range (i + 1), cK n i j t * lift i (κ t) S
    with hχ
  have hKφ : ∀ S : Finset (Fin n), S.card = i →
      (DJ *ᵥ (GM j *ᵥ (DJ *ᵥ φ))) S = χ S := by
    intro S hS
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hφ, mulVec_sum_fun]
    simp only [hχ]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hti : t ≤ i := by have := Finset.mem_range.mp ht; omega
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, K_lift (hκ t hti) i j hti hij hn S hS,
      lift, ifp hS]
  have hX1 : X = ∑ S, φ S * χ S := by
    have h1 : X = ∑ S, φ S * (DJ *ᵥ (GM j *ᵥ (DJ *ᵥ φ))) S := by
      rw [K_quad_eq hn0, hX]
      exact Finset.sum_congr rfl fun y _ => by rw [Mmat_transpose_mulVec]
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S.card = i
    · rw [hKφ S hS]
    · rw [hφsupp S hS, zero_mul, zero_mul]
  -- first evaluation: `X = ∑ c_t N_t`
  have hX2 : X = ∑ t ∈ range (i + 1), cK n i j t * NN t := by
    have h1 : ∑ S, φ S * χ S
        = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i),
            (∑ t' ∈ range (i + 1), (1 : ℝ) * zeta (κ t') S)
              * (∑ t ∈ range (i + 1), cK n i j t * zeta (κ t) S) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S.card = i
      · rw [ifp hS, hdec S hS]
        simp only [hχ, lift, ifp hS, one_mul]
      · rw [ifn hS, hφsupp S hS, zero_mul]
    rw [hX1, h1, sum_orth i (by omega) κ hκ]
    exact Finset.sum_congr rfl fun t _ => by rw [one_mul]
  -- second evaluation: `‖Y_i χ‖² = ∑ c_t² γ_t N_t`
  have hY : ∑ x : Fin i → Fin n, (∑ S, Yh i x S * χ S) ^ 2
      = ∑ t ∈ range (i + 1), cK n i j t * cT n i j t * NN t := by
    have hG : ∀ S : Finset (Fin n), (GM i *ᵥ χ) S
        = ∑ t ∈ range (i + 1), cT n i j t * lift i (κ t) S := by
      intro S
      have h1 : χ = fun S => ∑ t ∈ range (i + 1), (cK n i j t • lift i (κ t)) S := by
        funext S; simp only [hχ, Pi.smul_apply, smul_eq_mul]
      rw [h1, mulVec_sum_fun]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hti : t ≤ i := by have := Finset.mem_range.mp ht; omega
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, GM_lift (hκ t hti) i (by omega) S, cT]
      ring
    rw [quadY hn0]
    have h2 : ∑ S, χ S * (GM i *ᵥ χ) S
        = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = i),
            (∑ t' ∈ range (i + 1), cK n i j t' * zeta (κ t') S)
              * (∑ t ∈ range (i + 1), cT n i j t * zeta (κ t) S) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hG S]
      by_cases hS : S.card = i
      · simp only [hχ, lift, ifp hS]
      · rw [ifn hS]
        have : χ S = 0 := by
          simp only [hχ]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [lift, ifn hS, mul_zero]
        rw [this, zero_mul]
    rw [h2, sum_orth i (by omega) κ hκ]
  -- Cauchy–Schwarz
  have hX3 : X = ∑ x : Fin i → Fin n, z x * ∑ S, Yh i x S * χ S := by
    rw [hX1]
    simp only [hφdef, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun S _ => by ring
  have hcs : X ^ 2 ≤ Z * ∑ x : Fin i → Fin n, (∑ S, Yh i x S * χ S) ^ 2 := by
    rw [hX3]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hle : ∑ t ∈ range (i + 1), cK n i j t * cT n i j t * NN t ≤ cT n i j t0 * X := by
    rw [hX2, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hti : t ≤ i := by have := Finset.mem_range.mp ht; omega
    have h1 : 0 ≤ cK n i j t * NN t := hKnn t (κ t) (hκ t hti) hti
    have h2 : cT n i j t ≤ cT n i j t0 := hmax t ht
    calc cK n i j t * cT n i j t * NN t = cT n i j t * (cK n i j t * NN t) := by ring
      _ ≤ cT n i j t0 * (cK n i j t * NN t) := mul_le_mul_of_nonneg_right h2 h1
  rw [hY] at hcs
  have hfin : X ^ 2 ≤ Z * (cT n i j t0 * X) := hcs.trans (mul_le_mul_of_nonneg_left hle hZ0)
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : X * X ≤ (cT n i j t0 * Z) * X := by nlinarith
    exact le_of_mul_le_mul_right this h0

end Split
end Structural
end Minc24
