/-
Section 11, block capacity bound, part 2: the capacity inequality for a block of columns.

For a doubly stochastic `A`, block columns `κ a` (`a : B`) and a probability distribution `ν` on
the maps `φ : B → I` (rows hit by the block columns), supported on injections and with marginals
`A i (κ a)`, two applications of the weighted AM–GM inequality give, for all positive `x`,

  `(∏ i, R i ^ R i) * (∏ φ, (w φ / ν φ) ^ ν φ) * ∏ j ∈ Kᶜ, x j ≤ qq (A ⬝ x) K`,

where `K` is the set of block columns, `R i = 1 - ∑ a, A i (κ a)` and
`w φ = ∏ a, A (φ a) (κ a)` (`block_amgm`).
-/
import Mathlib
import Minc24.Capacity

set_option linter.unusedSectionVars false

open Finset Function

namespace Minc24
namespace Structural
namespace Sec11

open Minc24.Cap

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-! ### Expansion of `qq W K` over the maps `φ` -/

/-- `φ a` is the unique row which `f` sends to the block column `κ a`. -/
def Compat (κ φ : B → I) (f : I → I) : Prop := ∀ i a, f i = κ a ↔ i = φ a

instance (κ φ : B → I) : DecidablePred (Compat κ φ) := fun f => by
  unfold Compat; infer_instance

/-- The columns allowed for the row `i` when the block columns hit the rows `φ`. -/
def allowed (κ φ : B → I) (i : I) : Finset I := {j | ∀ a, j = κ a ↔ i = φ a}

theorem piFinset_allowed (κ φ : B → I) :
    Fintype.piFinset (allowed κ φ) = ({f | Compat κ φ f} : Finset (I → I)) := by
  ext f
  rw [Fintype.mem_piFinset, Finset.mem_filter]
  simp only [allowed, mem_filter, mem_univ, true_and, Compat]

theorem sum_compat (κ : B → I) (f : I → I) (c : ℝ) :
    ∑ φ : B → I, (if Compat κ φ f then c else 0)
      = if Hits (univ.image κ) f then c else 0 := by
  by_cases hH : Hits (univ.image κ) f
  · have hex : ∀ a, ∃! i, f i = κ a := fun a =>
      (fib_eq_one_iff f (κ a)).mp (hH _ (Finset.mem_image_of_mem _ (mem_univ a)))
    choose φ0 hφ0 using fun a => (hex a).exists
    have hc0 : Compat κ φ0 f := by
      intro i a
      exact ⟨fun h => (hex a).unique h (hφ0 a), fun h => h ▸ hφ0 a⟩
    rw [ite_eq_left hH, Finset.sum_eq_single φ0]
    · rw [ite_eq_left hc0]
    · intro φ _ hne
      rw [ite_eq_right]
      intro hc
      apply hne
      funext a
      exact (hex a).unique ((hc (φ a) a).mpr rfl) (hφ0 a)
    · intro h
      exact absurd (mem_univ _) h
  · rw [ite_eq_right hH]
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [ite_eq_right]
    intro hc
    apply hH
    intro j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
    rw [fib_eq_one_iff]
    exact ⟨φ a, (hc _ a).mpr rfl, fun y hy => (hc y a).mp hy⟩

/-- `qq W K` as a sum over the maps `φ` from the block columns to the rows. -/
theorem qq_expand (W : I → I → ℝ) (κ : B → I) :
    qq W (univ.image κ) = ∑ φ : B → I, ∏ i, ∑ j ∈ allowed κ φ i, W i j := by
  have h1 : ∀ φ : B → I, ∏ i, ∑ j ∈ allowed κ φ i, W i j
      = ∑ f : I → I, (if Compat κ φ f then ∏ i, W i (f i) else 0) := by
    intro φ
    rw [Finset.prod_univ_sum, piFinset_allowed, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [sum_compat]
  unfold qq
  rw [Finset.sum_filter]

theorem allowed_apply (κ φ : B → I) (hκ : Injective κ) (hφ : Injective φ) (a : B) :
    allowed κ φ (φ a) = {κ a} := by
  ext j
  simp only [allowed, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    exact (h a).mpr rfl
  · rintro rfl a'
    exact ⟨fun h => congrArg φ (hκ h), fun h => congrArg κ (hφ h)⟩

theorem allowed_of_notMem (κ φ : B → I) (i : I) (hi : i ∉ univ.image φ) :
    allowed κ φ i = (univ.image κ)ᶜ := by
  ext j
  simp only [allowed, mem_filter, mem_univ, true_and, mem_compl, mem_image, not_exists]
  have hi' : ∀ a, i ≠ φ a := by
    intro a h
    exact hi (h ▸ Finset.mem_image_of_mem _ (mem_univ a))
  constructor
  · intro h a ha
    exact hi' a ((h a).mp ha.symm)
  · intro h a
    exact ⟨fun hj => absurd hj.symm (h a), fun hia => absurd hia (hi' a)⟩

/-- The summand of `qq_expand` for an injective `φ`. -/
theorem prod_allowed (W : I → I → ℝ) (κ φ : B → I) (hκ : Injective κ) (hφ : Injective φ) :
    ∏ i, ∑ j ∈ allowed κ φ i, W i j
      = (∏ a, W (φ a) (κ a)) * ∏ i ∈ (univ.image φ)ᶜ, ∑ j ∈ (univ.image κ)ᶜ, W i j := by
  rw [← Finset.prod_mul_prod_compl (univ.image φ), Finset.prod_image fun a _ b _ h => hφ h]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [allowed_apply κ φ hκ hφ, Finset.sum_singleton]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [allowed_of_notMem κ φ i (by simpa using hi)]

/-! ### The two AM–GM inequalities -/

/-- The mass of the `φ` avoiding the row `i` is `1 - ∑ a, A i (κ a)`. -/
theorem sum_avoid (ν : (B → I) → ℝ) (hνinj : ∀ φ, ν φ ≠ 0 → Injective φ)
    (hνsum : ∑ φ, ν φ = 1) (m : B → I → ℝ) (hmarg : ∀ a i, ∑ φ with φ a = i, ν φ = m a i)
    (i : I) :
    ∑ φ : B → I, (if i ∈ univ.image φ then 0 else ν φ) = 1 - ∑ a, m a i := by
  have h1 : ∀ φ : B → I, (if i ∈ univ.image φ then 0 else ν φ)
      = ν φ - ∑ a, (if φ a = i then ν φ else 0) := by
    intro φ
    by_cases h0 : ν φ = 0
    · simp [h0]
    · have hinj := hνinj φ h0
      by_cases hi : i ∈ univ.image φ
      · obtain ⟨a0, -, rfl⟩ := Finset.mem_image.mp hi
        rw [ite_eq_left hi, Finset.sum_eq_single a0]
        · simp
        · intro a _ hne
          rw [ite_eq_right]
          exact fun h => hne (hinj h)
        · intro h
          exact absurd (mem_univ _) h
      · rw [ite_eq_right hi, Finset.sum_eq_zero, sub_zero]
        intro a _
        rw [ite_eq_right]
        intro h
        exact hi (h ▸ Finset.mem_image_of_mem _ (mem_univ a))
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, hνsum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, hmarg]

/-- The AM–GM inequality for one row: `R ^ R * ∏ j ∈ S, x j ^ p j ≤ (∑ j ∈ S, p j * x j) ^ R`
when `R = ∑ j ∈ S, p j`. -/
theorem row_amgm (S : Finset I) (p x : I → ℝ) (hp : ∀ j ∈ S, 0 ≤ p j) (hx : ∀ j, 0 < x j) :
    (∑ j ∈ S, p j) ^ (∑ j ∈ S, p j) * ∏ j ∈ S, x j ^ p j
      ≤ (∑ j ∈ S, p j * x j) ^ (∑ j ∈ S, p j) := by
  set R : ℝ := ∑ j ∈ S, p j with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg hp
  rcases hR0.eq_or_lt with h0 | hpos
  · have hz : ∀ j ∈ S, p j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp h0.symm
    rw [← h0, Real.rpow_zero, Real.rpow_zero, one_mul]
    refine le_of_eq (Finset.prod_eq_one fun j hj => ?_)
    rw [hz j hj, Real.rpow_zero]
  · have hw : ∑ j ∈ S, p j / R = 1 := by
      rw [← Finset.sum_div, ← hR, div_self hpos.ne']
    have hG := Real.geom_mean_le_arith_mean_weighted S (fun j => p j / R) x
      (fun j hj => div_nonneg (hp j hj) hR0) hw (fun j _ => (hx j).le)
    have hGnn : 0 ≤ ∏ j ∈ S, x j ^ (p j / R) :=
      Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _
    have e1 : ∑ j ∈ S, p j / R * x j = (∑ j ∈ S, p j * x j) / R := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, le_div_iff₀ hpos] at hG
    have e2 : (∏ j ∈ S, x j ^ (p j / R)) ^ R = ∏ j ∈ S, x j ^ p j := by
      rw [← Real.finsetProd_rpow _ _ (fun j _ => Real.rpow_nonneg (hx j).le _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_mul (hx j).le, div_mul_cancel₀ _ hpos.ne']
    calc R ^ R * ∏ j ∈ S, x j ^ p j
        = ((∏ j ∈ S, x j ^ (p j / R)) * R) ^ R := by
          rw [Real.mul_rpow hGnn hR0, e2, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hGnn hR0) hG hR0

/-- **Step 1** of the block capacity bound: the capacity inequality after the elimination of the
block columns. -/
theorem block_amgm (A : I → I → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) (κ : B → I) (hκ : Injective κ) (ν : (B → I) → ℝ)
    (hν0 : ∀ φ, 0 ≤ ν φ) (hνinj : ∀ φ, ν φ ≠ 0 → Injective φ) (hνsum : ∑ φ, ν φ = 1)
    (hmarg : ∀ a i, ∑ φ with φ a = i, ν φ = A i (κ a)) (x : I → ℝ) (hx : ∀ j, 0 < x j) :
    (∏ i, (1 - ∑ a, A i (κ a)) ^ (1 - ∑ a, A i (κ a)))
        * (∏ φ, ((∏ a, A (φ a) (κ a)) / ν φ) ^ ν φ) * ∏ j ∈ (univ.image κ)ᶜ, x j
      ≤ qq (fun i j => A i j * (if j ∈ univ.image κ then 1 else x j)) (univ.image κ) := by
  set K : Finset I := univ.image κ with hK
  set W : I → I → ℝ := fun i j => A i j * (if j ∈ K then 1 else x j) with hW
  set R : I → ℝ := fun i => 1 - ∑ a, A i (κ a) with hR
  set w : (B → I) → ℝ := fun φ => ∏ a, A (φ a) (κ a) with hw
  set b : I → ℝ := fun i => ∑ j ∈ Kᶜ, A i j * x j with hb
  set e : (B → I) → I → ℝ := fun φ i => if i ∈ univ.image φ then 0 else ν φ with he
  set P : (B → I) → ℝ := fun φ => ∏ i, ∑ j ∈ allowed κ φ i, W i j with hP
  have hWnn : ∀ i j, 0 ≤ W i j := by
    intro i j
    simp only [hW]
    split_ifs
    · simpa using hA i j
    · exact mul_nonneg (hA i j) (hx j).le
  have hbnn : ∀ i, 0 ≤ b i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j).le
  have hwnn : ∀ φ, 0 ≤ w φ := fun φ => Finset.prod_nonneg fun a _ => hA _ _
  have hPnn : ∀ φ, 0 ≤ P φ := fun φ =>
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => hWnn i j
  have henn : ∀ φ i, 0 ≤ e φ i := by
    intro φ i
    simp only [he]
    split_ifs
    · exact le_rfl
    · exact hν0 φ
  -- the summand for an injective `φ`
  have hPinj : ∀ φ, Injective φ → P φ = w φ * ∏ i ∈ (univ.image φ)ᶜ, b i := by
    intro φ hφ
    simp only [hP]
    rw [prod_allowed W κ φ hκ hφ]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      simp [hW, hK]
    · refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      have hjK : j ∉ K := by simpa using hj
      simp [hW, hjK]
  -- the row sums outside the block
  have hRsum : ∀ i, ∑ j ∈ Kᶜ, A i j = R i := by
    intro i
    have h1 := Finset.sum_add_sum_compl K (fun j => A i j)
    rw [hrow i, hK, Finset.sum_image fun a _ b _ h => hκ h] at h1
    simp only [hR]
    linarith
  have hesum : ∀ i, ∑ φ, e φ i = R i := fun i =>
    sum_avoid ν hνinj hνsum (fun a i => A i (κ a)) hmarg i
  -- factorisation of one factor of the geometric mean
  have hfac : ∀ φ, (P φ / ν φ) ^ ν φ = (w φ / ν φ) ^ ν φ * ∏ i, b i ^ e φ i := by
    intro φ
    by_cases h0 : ν φ = 0
    · simp [he, h0]
    · have hφ := hνinj φ h0
      have e1 : ∏ i, b i ^ e φ i = (∏ i ∈ (univ.image φ)ᶜ, b i) ^ ν φ := by
        rw [← Finset.prod_mul_prod_compl (univ.image φ),
          ← Real.finsetProd_rpow _ _ (fun i _ => hbnn i)]
        rw [Finset.prod_eq_one, one_mul]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hi' : i ∉ univ.image φ := by simpa using hi
          simp only [he, ite_eq_right hi']
        · intro i hi
          simp only [he, ite_eq_left hi, Real.rpow_zero]
      rw [e1, hPinj φ hφ, mul_div_right_comm,
        Real.mul_rpow (div_nonneg (hwnn φ) (hν0 φ)) (Finset.prod_nonneg fun i _ => hbnn i)]
  -- the inequality for one row
  have hrowineq : ∀ i, R i ^ R i * ∏ j ∈ Kᶜ, x j ^ A i j ≤ ∏ φ, b i ^ e φ i := by
    intro i
    rw [← Real.rpow_sum_of_nonneg (hbnn i) (fun φ _ => henn φ i), hesum i]
    have := row_amgm Kᶜ (fun j => A i j) x (fun j _ => hA i j) hx
    simp only [hRsum i] at this
    exact this
  have hxprod : ∏ i, ∏ j ∈ Kᶜ, x j ^ A i j = ∏ j ∈ Kᶜ, x j := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_sum_of_pos (hx j), hcol j, Real.rpow_one]
  have hqnn : 0 ≤ ∏ φ, (w φ / ν φ) ^ ν φ :=
    Finset.prod_nonneg fun φ _ => Real.rpow_nonneg (div_nonneg (hwnn φ) (hν0 φ)) _
  have hAG := Real.geom_mean_le_arith_mean_weighted univ ν (fun φ => P φ / ν φ)
    (fun φ _ => hν0 φ) hνsum (fun φ _ => div_nonneg (hPnn φ) (hν0 φ))
  have hsum : ∑ φ, ν φ * (P φ / ν φ) ≤ ∑ φ, P φ := by
    refine Finset.sum_le_sum fun φ _ => ?_
    by_cases h0 : ν φ = 0
    · rw [h0, zero_mul]; exact hPnn φ
    · rw [mul_div_cancel₀ _ h0]
  calc (∏ i, R i ^ R i) * (∏ φ, (w φ / ν φ) ^ ν φ) * ∏ j ∈ Kᶜ, x j
      = (∏ φ, (w φ / ν φ) ^ ν φ) * ∏ i, (R i ^ R i * ∏ j ∈ Kᶜ, x j ^ A i j) := by
        rw [Finset.prod_mul_distrib, hxprod]; ring
    _ ≤ (∏ φ, (w φ / ν φ) ^ ν φ) * ∏ i, ∏ φ, b i ^ e φ i := by
        refine mul_le_mul_of_nonneg_left ?_ hqnn
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => hrowineq i
        refine mul_nonneg (Real.rpow_nonneg ?_ _)
          (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _)
        rw [← hRsum i]
        exact Finset.sum_nonneg fun j _ => hA i j
    _ = ∏ φ, (P φ / ν φ) ^ ν φ := by
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun φ _ => (hfac φ).symm
    _ ≤ ∑ φ, ν φ * (P φ / ν φ) := hAG
    _ ≤ ∑ φ, P φ := hsum
    _ = qq W K := (qq_expand W κ).symm

end Sec11
end Structural
end Minc24
