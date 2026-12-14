/-
Capacity lower bound, part D: the dependence of `qq W S` on the entries of one column.

For `j ∉ S` the function `ζ ↦ qq (colMat W j a ζ) S` (column `j` replaced by `a i * ζ i`) is
affine in each `ζ i`, has nonnegative coefficients, is Rayleigh, and its "linear part"
`∑_i (F(e_i) - F(0))` is `qq` of the matrix with column `j` replaced by `a`, with `j` added
to `S`.  These are the hypotheses of `one_column`.
-/
import Minc24.Capacity.QFamily
import Minc24.Capacity.Pair

set_option linter.unusedSectionVars false

open Finset Function

namespace Minc24.Cap

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- The matrix `W` with the column `j` replaced by `i ↦ a i * ζ i`. -/
def colMat {R : Type*} [Mul R] (W : I → C → R) (j : C) (a ζ : I → R) : I → C → R :=
  fun i j' => if j' = j then a i * ζ i else W i j'

section Ring

variable {R : Type*} [CommRing R]

/-- `qq` is affine in each row. -/
theorem qq_row_affine (W W0 W1 : I → C → R) (S : Finset C) (i : I) (t : R)
    (h0 : ∀ i', i' ≠ i → W0 i' = W i') (h1 : ∀ i', i' ≠ i → W1 i' = W i')
    (hi : ∀ j, W i j = W0 i j + t * (W1 i j - W0 i j)) :
    qq W S = qq W0 S + t * (qq W1 S - qq W0 S) := by
  unfold qq
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have e : ∀ V : I → C → R,
      ∏ i', V i' (f i') = V i (f i) * ∏ i' ∈ univ.erase i, V i' (f i') := fun V =>
    (Finset.mul_prod_erase univ (fun i' => V i' (f i')) (mem_univ i)).symm
  have e0 : ∏ i' ∈ univ.erase i, W0 i' (f i') = ∏ i' ∈ univ.erase i, W i' (f i') :=
    Finset.prod_congr rfl fun i' hi' => by rw [h0 i' (Finset.ne_of_mem_erase hi')]
  have e1 : ∏ i' ∈ univ.erase i, W1 i' (f i') = ∏ i' ∈ univ.erase i, W i' (f i') :=
    Finset.prod_congr rfl fun i' hi' => by rw [h1 i' (Finset.ne_of_mem_erase hi')]
  rw [e W, e W0, e W1, hi, e0, e1]
  ring

theorem colMat_affine (W : I → C → R) (S : Finset C) (j : C) (a ζ : I → R) (i : I) (t : R) :
    qq (colMat W j a (update ζ i t)) S = qq (colMat W j a (update ζ i 0)) S
      + t * (qq (colMat W j a (update ζ i 1)) S - qq (colMat W j a (update ζ i 0)) S) := by
  apply qq_row_affine _ _ _ S i t
  · intro i' hi'
    funext j'
    simp only [colMat, update_of_ne hi']
  · intro i' hi'
    funext j'
    simp only [colMat, update_of_ne hi']
  · intro j'
    simp only [colMat, update_self]
    split_ifs <;> ring

theorem prod_colMat (W : I → C → R) (j : C) (a ζ : I → R) (f : I → C) :
    ∏ i, colMat W j a ζ i (f i)
      = (∏ i, (if f i = j then a i else W i (f i))) * ∏ i with f i = j, ζ i := by
  have h : ∀ i, colMat W j a ζ i (f i)
      = (if f i = j then a i else W i (f i)) * (if f i = j then ζ i else 1) := by
    intro i; simp only [colMat]; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

theorem fiber_sum (f : I → C) (j : C) :
    ∑ i, ((∏ i' with f i' = j, (Pi.single i (1 : R) : I → R) i')
        - ∏ i' with f i' = j, (0 : I → R) i') = if fib f j = 1 then 1 else 0 := by
  unfold fib
  set Φ : Finset I := {i' | f i' = j} with hΦ
  rcases Nat.lt_trichotomy (#Φ) 1 with h | h | h
  · have h0 : Φ = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0]
    simp
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h
    rw [hb]
    simp [Pi.single_apply]
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨b, hb, hbi⟩ := Finset.exists_mem_ne h i
    rw [Finset.prod_eq_zero hb (Pi.single_eq_of_ne hbi _), Finset.prod_eq_zero hb rfl, sub_zero]

/-- The linear part of `ζ ↦ qq (colMat W j a ζ) S`. -/
theorem sum_single_sub (W : I → C → R) (S : Finset C) (j : C) (a : I → R) :
    ∑ i, (qq (colMat W j a (Pi.single i 1)) S - qq (colMat W j a 0) S)
      = qq (fun i j' => if j' = j then a i else W i j') (insert j S) := by
  rw [← qpoly_coeff_one, qpoly_coeff]
  unfold qq
  simp_rw [prod_colMat, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fiber_sum, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]

end Ring

/-! ### Real matrices: nonnegativity of the coefficients -/

theorem update_nonneg' {ζ : I → ℝ} (hζ : ∀ r, 0 ≤ ζ r) (i : I) {t : ℝ} (ht : 0 ≤ t) :
    ∀ r, 0 ≤ update ζ i t r := by
  intro r
  by_cases h : r = i
  · subst h; simpa using ht
  · rw [update_of_ne h]; exact hζ r

theorem colMat_nonneg {W : I → C → ℝ} (hW : ∀ i j, 0 ≤ W i j) (j : C) {a ζ : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hζ : ∀ i, 0 ≤ ζ i) : ∀ i j', 0 ≤ colMat W j a ζ i j' := by
  intro i j'
  simp only [colMat]
  split_ifs
  · exact mul_nonneg (ha i) (hζ i)
  · exact hW i j'

theorem colMat_N0 {W : I → C → ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset C) (j : C) {a ζ : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hζ : ∀ i, 0 ≤ ζ i) : 0 ≤ qq (colMat W j a ζ) S :=
  qq_nonneg _ (colMat_nonneg hW j ha hζ) S

theorem colMat_N1 {W : I → C → ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset C) (j : C) {a ζ : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hζ : ∀ i, 0 ≤ ζ i) (i : I) :
    qq (colMat W j a (update ζ i 0)) S ≤ qq (colMat W j a (update ζ i 1)) S := by
  apply qq_mono _ _ (colMat_nonneg hW j ha (update_nonneg' hζ i le_rfl))
  intro r j'
  simp only [colMat]
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ (ha r)
    by_cases h : r = i
    · subst h; simp
    · rw [update_of_ne h, update_of_ne h]
  · exact le_rfl

/-- Supermodularity of `qq` in two rows. -/
theorem qq_two_rows (W00 W10 W01 W11 : I → C → ℝ) (S : Finset C) (i i' : I) (hne : i ≠ i')
    (hnn : ∀ r j, 0 ≤ W00 r j)
    (hrest : ∀ r, r ≠ i → r ≠ i' → W10 r = W00 r ∧ W01 r = W00 r ∧ W11 r = W00 r)
    (hi : W01 i = W00 i ∧ W11 i = W10 i) (hi' : W10 i' = W00 i' ∧ W11 i' = W01 i')
    (hmi : ∀ j, W00 i j ≤ W10 i j) (hmi' : ∀ j, W00 i' j ≤ W01 i' j) :
    qq W10 S + qq W01 S ≤ qq W11 S + qq W00 S := by
  unfold qq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  have hi'mem : i' ∈ univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  have e : ∀ V : I → C → ℝ, ∏ r, V r (f r)
      = V i (f i) * (V i' (f i') * ∏ r ∈ (univ.erase i).erase i', V r (f r)) := fun V => by
    rw [Finset.mul_prod_erase (univ.erase i) (fun r => V r (f r)) hi'mem,
      Finset.mul_prod_erase univ (fun r => V r (f r)) (mem_univ i)]
  have hr : ∀ V : I → C → ℝ, (∀ r, r ≠ i → r ≠ i' → V r = W00 r) →
      ∏ r ∈ (univ.erase i).erase i', V r (f r) = ∏ r ∈ (univ.erase i).erase i', W00 r (f r) := by
    intro V hV
    refine Finset.prod_congr rfl fun r hr => ?_
    have h1 := Finset.ne_of_mem_erase hr
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
    rw [hV r h2 h1]
  rw [e W10, e W01, e W11, e W00, hr W10 fun r h1 h2 => (hrest r h1 h2).1,
    hr W01 fun r h1 h2 => (hrest r h1 h2).2.1, hr W11 fun r h1 h2 => (hrest r h1 h2).2.2,
    hi.1, hi.2, hi'.1, hi'.2]
  have hc : 0 ≤ ∏ r ∈ (univ.erase i).erase i', W00 r (f r) :=
    Finset.prod_nonneg fun r _ => hnn r _
  have hx := hmi (f i)
  have hy := hmi' (f i')
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) hc]

theorem colMat_N2 {W : I → C → ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset C) (j : C) {a ζ : I → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hζ : ∀ i, 0 ≤ ζ i) (i i' : I) (hne : i ≠ i') :
    qq (colMat W j a (update (update ζ i 1) i' 0)) S
        + qq (colMat W j a (update (update ζ i 0) i' 1)) S
      ≤ qq (colMat W j a (update (update ζ i 1) i' 1)) S
        + qq (colMat W j a (update (update ζ i 0) i' 0)) S := by
  apply qq_two_rows _ _ _ _ S i i' hne
  · exact colMat_nonneg hW j ha (update_nonneg' (update_nonneg' hζ i le_rfl) i' le_rfl)
  · intro r h1 h2
    refine ⟨?_, ?_, ?_⟩ <;>
    · funext j'
      simp only [colMat, update_of_ne h2, update_of_ne h1]
  · constructor <;>
    · funext j'
      simp only [colMat, update_of_ne hne]
  · constructor <;>
    · funext j'
      simp only [colMat, update_self]
  · intro j'
    simp only [colMat, update_of_ne hne, update_self]
    split_ifs
    · exact mul_le_mul_of_nonneg_left zero_le_one (ha i)
    · exact le_rfl
  · intro j'
    simp only [colMat, update_self]
    split_ifs
    · exact mul_le_mul_of_nonneg_left zero_le_one (ha i')
    · exact le_rfl

/-! ### The Rayleigh property -/

theorem ofReal_update (ζ : I → ℝ) (i : I) (t : ℝ) :
    (fun r => ((update ζ i t r : ℝ) : ℂ)) = update (fun r => (ζ r : ℂ)) i (t : ℂ) := by
  funext r
  by_cases h : r = i
  · subst h; simp
  · simp [update_of_ne h]

theorem colMat_cast (W : I → C → ℝ) (j : C) (a ζ : I → ℝ) :
    (fun r j' => ((colMat W j a ζ r j' : ℝ) : ℂ))
      = colMat (fun r j' => (W r j' : ℂ)) j (fun r => (a r : ℂ)) (fun r => (ζ r : ℂ)) := by
  funext r j'
  simp only [colMat]
  split_ifs
  · push_cast; rfl
  · rfl

theorem qq_colMat_cast (W : I → C → ℝ) (S : Finset C) (j : C) (a ζ : I → ℝ) (i i' : I)
    (α β : ℝ) :
    qq (colMat (fun r j' => (W r j' : ℂ)) j (fun r => (a r : ℂ))
        (update (update (fun r => (ζ r : ℂ)) i (α : ℂ)) i' (β : ℂ))) S
      = ((qq (colMat W j a (update (update ζ i α) i' β)) S : ℝ) : ℂ) := by
  rw [← ofReal_update, ← ofReal_update, ← colMat_cast]
  exact (map_qq Complex.ofRealHom _ S).symm

theorem colMat_ray (W : I → C → ℝ) (hW : ∀ i j, 0 ≤ W i j) (S : Finset C)
    (hS : ∀ j' ∈ S, ∀ i, 0 < W i j') (j : C) (hj : j ∉ S)
    (hrow : ∀ i, ∃ j', j' ∉ S ∧ j' ≠ j ∧ 0 < W i j') (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hcard : S.card ≤ Fintype.card I) (ζ : I → ℝ) (hζ : ∀ r, 0 ≤ ζ r) (i i' : I)
    (hne : i ≠ i') :
    qq (colMat W j a (update (update ζ i 0) i' 0)) S
        * qq (colMat W j a (update (update ζ i 1) i' 1)) S
      ≤ qq (colMat W j a (update (update ζ i 1) i' 0)) S
        * qq (colMat W j a (update (update ζ i 0) i' 1)) S := by
  have ha' : ∀ r, 0 ≤ a r := fun r => (ha r).le
  let G : ℂ → ℂ → ℂ := fun α β => qq (colMat (fun r j' => (W r j' : ℂ)) j (fun r => (a r : ℂ))
        (update (update (fun r => (ζ r : ℂ)) i α) i' β)) S
  have hG : ∀ α β, G α β = qq (colMat (fun r j' => (W r j' : ℂ)) j (fun r => (a r : ℂ))
        (update (update (fun r => (ζ r : ℂ)) i α) i' β)) S := fun _ _ => rfl
  have c00 : G 0 0 = ((qq (colMat W j a (update (update ζ i 0) i' 0)) S : ℝ) : ℂ) := by
    have := qq_colMat_cast W S j a ζ i i' 0 0
    rw [Complex.ofReal_zero] at this
    exact this
  have c10 : G 1 0 = ((qq (colMat W j a (update (update ζ i 1) i' 0)) S : ℝ) : ℂ) := by
    have := qq_colMat_cast W S j a ζ i i' 1 0
    rw [Complex.ofReal_zero, Complex.ofReal_one] at this
    exact this
  have c01 : G 0 1 = ((qq (colMat W j a (update (update ζ i 0) i' 1)) S : ℝ) : ℂ) := by
    have := qq_colMat_cast W S j a ζ i i' 0 1
    rw [Complex.ofReal_zero, Complex.ofReal_one] at this
    exact this
  have c11 : G 1 1 = ((qq (colMat W j a (update (update ζ i 1) i' 1)) S : ℝ) : ℂ) := by
    have := qq_colMat_cast W S j a ζ i i' 1 1
    rw [Complex.ofReal_one] at this
    exact this
  have hb : ∀ α β, G α β = G α 0 + β * (G α 1 - G α 0) := fun α β =>
    colMat_affine _ S j _ (update (fun r => (ζ r : ℂ)) i α) i' β
  have hα : ∀ α β, G α β = G 0 β + α * (G 1 β - G 0 β) := by
    intro α β
    have := colMat_affine (fun r j' => (W r j' : ℂ)) S j (fun r => (a r : ℂ))
      (update (fun r => (ζ r : ℂ)) i' β) i α
    have hc : ∀ α β : ℂ, update (update (fun r => (ζ r : ℂ)) i' β) i α
        = update (update (fun r => (ζ r : ℂ)) i α) i' β := fun α β => by
      rw [update_comm hne.symm]
    rw [hc, hc, hc] at this
    exact this
  apply ray_of_nonvanishing (colMat_N0 hW S j ha' (update_nonneg' (update_nonneg' hζ i le_rfl)
    i' le_rfl))
  · have := colMat_N1 hW S j ha' (update_nonneg' hζ i' le_rfl) i
    have hc : ∀ α β : ℝ, update (update ζ i' β) i α = update (update ζ i α) i' β :=
      fun α β => by rw [update_comm hne.symm]
    rw [hc, hc] at this
    exact this
  · exact colMat_N1 hW S j ha' (update_nonneg' hζ i le_rfl) i'
  · exact colMat_N2 hW S j ha' hζ i i' hne
  · intro z hz
    rw [← c00, ← c10, ← c01, ← c11]
    have hexp : G Complex.I z = G 0 0 + Complex.I * (G 1 0 - G 0 0) + z * (G 0 1 - G 0 0)
        + Complex.I * z * (G 1 1 - G 1 0 - G 0 1 + G 0 0) := by
      rw [hb Complex.I z, hα Complex.I 0, hα Complex.I 1]
      ring
    rw [← hexp, hG]
    -- non-vanishing
    set ε : ℝ := z.im / (|z.re| + 1) with hε
    have hεpos : 0 < ε := by positivity
    set u : ℂ := (ε : ℂ) - Complex.I with hu
    have hure : u.re = ε := by simp [hu]
    have huim : u.im = -1 := by simp [hu]
    have factA : ∀ x : ℝ, 0 ≤ x → (x : ℂ) = 0 ∨ 0 < (u * (x : ℂ)).re := by
      intro x hx
      rcases hx.eq_or_lt with h | h
      · left; rw [← h]; simp
      · right; rw [Complex.re_mul_ofReal, hure]; positivity
    have factB : 0 < (u * z).re := by
      rw [Complex.mul_re, hure, huim]
      have h1 : ε * |z.re| < z.im := by
        rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg z.re]
      nlinarith [neg_abs_le z.re]
    have factC : (u * Complex.I).re = 1 := by
      rw [Complex.mul_re, hure, huim]; simp
    refine qq_ne_zero S _ u ?_ ?_ ?_ hcard
    · intro j' hj' r
      have hjne : j' ≠ j := fun h => hj (h ▸ hj')
      simp only [colMat, ite_eq_right hjne]
      exact ⟨by simp, by simpa using hS j' hj' r⟩
    · intro j' hj' r
      by_cases hjj : j' = j
      · simp only [colMat, ite_eq_left hjj]
        by_cases hr' : r = i'
        · subst hr'
          rw [update_self]
          right
          have : u * ((a r : ℂ) * z) = ((a r : ℝ) : ℂ) * (u * z) := by ring
          rw [this, Complex.re_ofReal_mul]
          exact mul_pos (ha r) factB
        · rw [update_of_ne hr']
          by_cases hr : r = i
          · subst hr
            rw [update_self]
            right
            have : u * ((a r : ℂ) * Complex.I) = ((a r : ℝ) : ℂ) * (u * Complex.I) := by ring
            rw [this, Complex.re_ofReal_mul, factC, mul_one]
            exact ha r
          · rw [update_of_ne hr]
            have := factA (a r * ζ r) (mul_nonneg (ha' r) (hζ r))
            rwa [Complex.ofReal_mul] at this
      · simp only [colMat, ite_eq_right hjj]
        exact factA _ (hW r j')
    · intro r
      obtain ⟨j', h1, h2, h3⟩ := hrow r
      refine ⟨j', h1, ?_⟩
      simp only [colMat, ite_eq_right h2]
      exact_mod_cast h3.ne'

end Minc24.Cap
