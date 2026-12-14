/-
Banach's theorem (finite-dimensional case): a symmetric multilinear form on a finite-dimensional
real inner product space and its restriction to the diagonal have the same norm.
(Lemma 6.1 of the paper, general part.)
-/
import Mathlib

open Finset Function
open scoped RealInnerProductSpace

namespace Minc24
namespace Structural
namespace Banach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equality case of the Cauchy–Schwarz inequality for a linear functional: if `|f| ≤ M` on the
unit sphere and `|f y| = M` at a unit vector `y`, then `f = f y • ⟪y, ·⟫`. -/
theorem functional_eq [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) (M : ℝ) (y : E) (hy : ‖y‖ = 1)
    (hf : ∀ w, ‖w‖ = 1 → |f w| ≤ M) (hfy : |f y| = M) (v : E) : f v = f y * ⟪y, v⟫ := by
  have hM : 0 ≤ M := hfy ▸ abs_nonneg _
  have hf' : ∀ w, |f w| ≤ M * ‖w‖ := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have := hf (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm] at this
      calc |f w| = ‖w‖ * (‖w‖⁻¹ * |f w|) := by field_simp
        _ ≤ ‖w‖ * M := by gcongr
        _ = M * ‖w‖ := mul_comm _ _
  set g : E := (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap f) with hg
  have hgi : ∀ x, ⟪g, x⟫ = f x := fun x => by
    rw [hg, InnerProductSpace.toDual_symm_apply]; rfl
  have h1 : ‖g‖ ^ 2 ≤ M * ‖g‖ := by
    have := hf' g
    rw [← hgi g, real_inner_self_eq_norm_sq] at this
    exact (le_abs_self _).trans this
  have h2 : ‖g‖ ≤ M := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg g]
  have h3 : ‖g - f y • y‖ ^ 2 = ‖g‖ ^ 2 - (f y) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, hgi, norm_smul, hy, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h4 : g = f y • y := by
    have h5 : ‖g - f y • y‖ ^ 2 ≤ 0 := by
      rw [h3, ← sq_abs (f y), hfy]
      nlinarith [norm_nonneg g]
    have h6 : ‖g - f y • y‖ = 0 := by
      nlinarith [norm_nonneg (g - f y • y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h6)
  rw [← hgi v, h4, inner_smul_left]
  simp

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_update (g : ι → E) (j : ι) (z : E) :
    ∑ t, update g j z t = ∑ t, g t + (z - g j) := by
  rw [Finset.sum_update_of_mem (mem_univ j), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase univ g (mem_univ j)]
  abel

/-- The key computation: at a maximizer `x` of `|Φ|` on unit tuples,
`Φ(…, x_i + x_j, …, x_i + x_j, …) = Φ(x) ‖x_i + x_j‖²`. -/
theorem merge_value [FiniteDimensional ℝ E] (Φ : (Π _ : ι, E) →ₘₗ[ℝ] ℝ)
    (hsymm : ∀ (σ : Equiv.Perm ι) (v : ι → E), Φ (v ∘ σ) = Φ v)
    (M : ℝ) (hM : ∀ w : ι → E, (∀ t, ‖w t‖ = 1) → |Φ w| ≤ M)
    (x : ι → E) (hx : ∀ t, ‖x t‖ = 1) (hxM : |Φ x| = M) (i j : ι) (hij : i ≠ j) :
    Φ (update (update x i (x i + x j)) j (x i + x j)) = Φ x * ‖x i + x j‖ ^ 2 := by
  have hupd : ∀ (l : ι) (w : E), ‖w‖ = 1 → ∀ t, ‖update x l w t‖ = 1 := by
    intro l w hw t
    by_cases h : t = l
    · subst h; simpa using hw
    · simpa [h] using hx t
  have h1 : Φ (update x j (x i)) = Φ x * ⟪x j, x i⟫ := by
    have := functional_eq (Φ.toLinearMap x j) M (x j) (hx j)
      (fun w hw => hM _ (hupd j w hw)) (by simpa using hxM) (x i)
    simpa using this
  have h2 : Φ (update x i (x j)) = Φ x * ⟪x i, x j⟫ := by
    have := functional_eq (Φ.toLinearMap x i) M (x i) (hx i)
      (fun w hw => hM _ (hupd i w hw)) (by simpa using hxM) (x j)
    simpa using this
  have h3 : update (update x i (x j)) j (x i) = x ∘ Equiv.swap i j := by
    funext t
    by_cases htj : t = j
    · subst htj; simp
    · by_cases hti : t = i
      · subst hti; simp [hij]
      · simp [htj, hti, Equiv.swap_apply_of_ne_of_ne hti htj]
  have e1 : Φ (update (update x i (x i + x j)) j (x i + x j))
      = Φ (update (update x i (x i + x j)) j (x i)) + Φ (update (update x i (x i + x j)) j (x j)) :=
    Φ.map_update_add _ _ _ _
  have e2 : Φ (update (update x i (x i + x j)) j (x i))
      = Φ (update x j (x i)) + Φ (update (update x i (x j)) j (x i)) := by
    have c1 : update (update x j (x i)) i (x i) = update x j (x i) := by
      rw [update_comm hij.symm (x i) (x i) x, update_eq_self]
    rw [update_comm hij (x i + x j) (x i) x, Φ.map_update_add, c1,
      update_comm hij.symm (x i) (x j) x]
  have e3 : Φ (update (update x i (x i + x j)) j (x j))
      = Φ x + Φ (update x i (x j)) := by
    have c1 : update (update x j (x j)) i (x i) = x := by
      rw [update_eq_self, update_eq_self]
    have c2 : update (update x j (x j)) i (x j) = update x i (x j) := by
      rw [update_eq_self]
    rw [update_comm hij (x i + x j) (x j) x, Φ.map_update_add, c1, c2]
  rw [e1, e2, e3, h3, hsymm, h1, h2, norm_add_sq_real, hx i, hx j, real_inner_comm (x i) (x j)]
  ring

/-- Banach's theorem on unit tuples. -/
theorem banach_unit [FiniteDimensional ℝ E] [Nonempty ι] (Φ : (Π _ : ι, E) →ₘₗ[ℝ] ℝ)
    (hcont : Continuous fun v : ι → E => Φ v)
    (hsymm : ∀ (σ : Equiv.Perm ι) (v : ι → E), Φ (v ∘ σ) = Φ v)
    (C : ℝ) (hC : ∀ x : E, ‖x‖ = 1 → |Φ fun _ => x| ≤ C)
    (v : ι → E) (hv : ∀ t, ‖v t‖ = 1) : |Φ v| ≤ C := by
  classical
  -- the compact set of unit tuples
  set S : Set (ι → E) := Set.pi Set.univ fun _ => Metric.sphere (0 : E) 1 with hS
  have hSmem : ∀ w : ι → E, w ∈ S ↔ ∀ t, ‖w t‖ = 1 := by
    intro w; simp [hS, Set.mem_pi]
  have hScomp : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  obtain ⟨x0, hx0S, hx0⟩ := hScomp.exists_isMaxOn ⟨v, (hSmem v).2 hv⟩
    (continuous_abs.comp hcont).continuousOn
  set M : ℝ := |Φ x0| with hMdef
  have hM : ∀ w : ι → E, (∀ t, ‖w t‖ = 1) → |Φ w| ≤ M := fun w hw => hx0 ((hSmem w).2 hw)
  -- the compact set of maximizers
  set T : Set (ι → E) := S ∩ {w | |Φ w| = M} with hT
  have hTcomp : IsCompact T :=
    hScomp.inter_right (isClosed_eq (continuous_abs.comp hcont) continuous_const)
  have hcs : Continuous fun w : ι → E => ‖∑ t, w t‖ :=
    continuous_norm.comp (continuous_finsetSum _ fun t _ => continuous_apply t)
  obtain ⟨x, hxT, hxmax⟩ := hTcomp.exists_isMaxOn ⟨x0, hx0S, rfl⟩ hcs.continuousOn
  have hx : ∀ t, ‖x t‖ = 1 := (hSmem x).1 hxT.1
  have hxM : |Φ x| = M := hxT.2
  have hmax : ∀ w : ι → E, (∀ t, ‖w t‖ = 1) → |Φ w| = M → ‖∑ t, w t‖ ^ 2 ≤ ‖∑ t, x t‖ ^ 2 := by
    intro w hw hwM
    have : ‖∑ t, w t‖ ≤ ‖∑ t, x t‖ := hxmax ⟨(hSmem w).2 hw, hwM⟩
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  set s : E := ∑ t, x t with hs
  -- flipping a sign
  have hflip : ∀ i, 1 ≤ ⟪s, x i⟫ := by
    intro i
    have hw : ∀ t, ‖update x i (-x i) t‖ = 1 := by
      intro t
      by_cases h : t = i
      · subst h; simpa using hx t
      · simpa [h] using hx t
    have hwM : |Φ (update x i (-x i))| = M := by
      rw [Φ.map_update_neg, update_eq_self, abs_neg, hxM]
    have := hmax _ hw hwM
    rw [sum_update, ← hs] at this
    have e : s + (-x i - x i) = s - (2 : ℝ) • x i := by rw [two_smul]; abel
    rw [e, norm_sub_sq_real, inner_smul_right, norm_smul, hx i] at this
    norm_num at this
    linarith
  -- any two of the vectors are equal
  have heq : ∀ i j, x i = x j := by
    intro i j
    by_cases hij' : i = j
    · rw [hij']
    have hij : i ≠ j := hij'
    have hval := merge_value Φ hsymm M hM x hx hxM i j hij
    set a : E := x i + x j with ha
    set c : ℝ := ‖a‖ with hc
    have hsa : 2 ≤ ⟪s, a⟫ := by
      rw [ha, inner_add_right]; linarith [hflip i, hflip j]
    have hc2 : c ≤ 2 := by
      have := norm_add_le (x i) (x j)
      rw [hx i, hx j] at this
      rw [hc, ha]; linarith
    have hcpos : 0 < c := by
      rw [hc, norm_pos_iff]
      rintro h0
      rw [h0, inner_zero_right] at hsa
      linarith
    set z : E := c⁻¹ • a with hz
    have hzn : ‖z‖ = 1 := by
      rw [hz, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos, ← hc,
        inv_mul_cancel₀ hcpos.ne']
    have hw : ∀ t, ‖update (update x i z) j z t‖ = 1 := by
      intro t
      by_cases htj : t = j
      · subst htj; simpa using hzn
      · by_cases hti : t = i
        · subst hti; simpa [htj] using hzn
        · simpa [htj, hti] using hx t
    have hΦw : Φ (update (update x i z) j z) = Φ x := by
      rw [hz, Φ.map_update_smul, update_comm hij, Φ.map_update_smul, update_comm hij.symm, hval]
      simp only [RingHom.id_apply, smul_eq_mul]
      field_simp
    have hwM : |Φ (update (update x i z) j z)| = M := by rw [hΦw, hxM]
    have := hmax _ hw hwM
    rw [sum_update, sum_update, ← hs, update_of_ne hij.symm] at this
    have e : s + (z - x i) + (z - x j) = s + (2 / c - 1) • a := by
      rw [hz, ha, sub_smul, one_smul, div_eq_mul_inv, mul_smul, two_smul]
      abel
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, ← hc, Real.norm_eq_abs] at this
    have hd : 0 ≤ 2 / c - 1 := by
      rw [sub_nonneg, le_div_iff₀ hcpos]; linarith
    rw [abs_of_nonneg hd] at this
    have hd0 : 2 / c - 1 = 0 := by
      by_contra hne
      have hdpos : 0 < 2 / c - 1 := lt_of_le_of_ne hd (Ne.symm hne)
      nlinarith [mul_pos hdpos hcpos, mul_le_mul_of_nonneg_left hsa hd]
    have hc2' : c = 2 := by
      field_simp at hd0
      linarith
    -- parallelogram law
    have hpar : ‖x i - x j‖ ^ 2 = 0 := by
      have h1 := norm_add_sq_real (x i) (x j)
      have h2 := norm_sub_sq_real (x i) (x j)
      rw [← ha, ← hc, hc2', hx i, hx j] at h1
      rw [hx i, hx j] at h2
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hpar))
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hxc : x = fun _ => x i0 := funext fun t => heq t i0
  calc |Φ v| ≤ M := hM v hv
    _ = |Φ x| := hxM.symm
    _ = |Φ fun _ => x i0| := by rw [← hxc]
    _ ≤ C := hC _ (hx i0)

/-- Banach's theorem: if `|Φ(x,…,x)| ≤ C` for all unit vectors `x`, then
`|Φ(v_1,…,v_k)| ≤ C ∏ ‖v_t‖`. -/
theorem banach [FiniteDimensional ℝ E] [Nonempty ι] (Φ : (Π _ : ι, E) →ₘₗ[ℝ] ℝ)
    (hcont : Continuous fun v : ι → E => Φ v)
    (hsymm : ∀ (σ : Equiv.Perm ι) (v : ι → E), Φ (v ∘ σ) = Φ v)
    (C : ℝ) (hC : ∀ x : E, ‖x‖ = 1 → |Φ fun _ => x| ≤ C)
    (v : ι → E) : |Φ v| ≤ C * ∏ t, ‖v t‖ := by
  by_cases h0 : ∃ t, v t = 0
  · obtain ⟨t, ht⟩ := h0
    rw [Φ.map_coord_zero t ht, Finset.prod_eq_zero (mem_univ t) (by simp [ht])]
    simp
  · push Not at h0
    have hpos : ∀ t, 0 < ‖v t‖ := fun t => norm_pos_iff.mpr (h0 t)
    obtain ⟨u, hu, hvu⟩ : ∃ u : ι → E, (∀ t, ‖u t‖ = 1) ∧ ∀ t, v t = ‖v t‖ • u t := by
      refine ⟨fun t => ‖v t‖⁻¹ • v t, fun t => ?_, fun t => ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos t).ne']
      · rw [smul_smul, mul_inv_cancel₀ (hpos t).ne', one_smul]
    have hb := banach_unit Φ hcont hsymm C hC u hu
    have hP : 0 ≤ ∏ t, ‖v t‖ := Finset.prod_nonneg fun t _ => norm_nonneg _
    have hΦ : Φ v = (∏ t, ‖v t‖) * Φ u := by
      calc Φ v = Φ (fun t => ‖v t‖ • u t) := congrArg Φ (funext hvu)
        _ = (∏ t, ‖v t‖) * Φ u := by rw [Φ.map_smul_univ]; simp
    rw [hΦ, abs_mul, abs_of_nonneg hP, mul_comm]
    exact mul_le_mul_of_nonneg_right hb hP

end Banach
end Structural
end Minc24
