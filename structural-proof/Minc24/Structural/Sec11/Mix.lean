/-
Section 11: the correction of a tilted distribution by mixing (used for `n = 11`).

The tilted distribution `μ` has marginals `q` which are only approximately equal to `P`.
If `α q ≤ P` and `α (1 - ∑ q) ≤ 1 - ∑ P`, the residual `(P - α q)/(1 - α)` is a nonnegative
matrix with row sums `1` and column sums at most `1`, hence (Birkhoff) the matrix of marginals
of a distribution `ν'` on injections; `ν = α μ + (1 - α) ν'` has the marginals `P`, and its
entropy term is bounded below by concavity.
-/
import Mathlib
import Minc24.Structural.Sec11.Defs

open Finset Matrix

namespace Minc24
namespace Structural
namespace Sec11

/-! ### Birkhoff's theorem for rectangular matrices -/

/-- A nonnegative `r × n` matrix (`r < n`) with row sums `1` and column sums at most `1` is the
matrix of marginals of a probability distribution on the injections `Fin r → Fin n`. -/
theorem birkhoff_rect {n r : ℕ} (hr : r < n) (ρ : Fin r → Fin n → ℝ) (h0 : ∀ a j, 0 ≤ ρ a j)
    (hrow : ∀ a, ∑ j, ρ a j = 1) (hcol : ∀ j, ∑ a, ρ a j ≤ 1) :
    ∃ ν : (Fin r → Fin n) → ℝ, (∀ φ, 0 ≤ ν φ) ∧ (∀ φ, ν φ ≠ 0 → Function.Injective φ) ∧
      ∑ φ, ν φ = 1 ∧ ∀ a j, ∑ φ with φ a = j, ν φ = ρ a j := by
  obtain ⟨m, hm⟩ : ∃ m, n = r + m := ⟨n - r, by omega⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnm : (n : ℝ) = r + m := by exact_mod_cast hm
  let e : Fin n ≃ Fin r ⊕ Fin m := (finCongr hm).trans finSumFinEquiv.symm
  let M : Matrix (Fin r ⊕ Fin m) (Fin r ⊕ Fin m) ℝ := fun x k =>
    Sum.elim (fun a => ρ a (e.symm k)) (fun _ => (1 - ∑ a, ρ a (e.symm k)) / m) x
  have hM : M ∈ doublyStochastic ℝ (Fin r ⊕ Fin m) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | b) k
      · exact h0 _ _
      · exact div_nonneg (sub_nonneg.mpr (hcol _)) hm0.le
    · rintro (a | b)
      · show ∑ k, ρ a (e.symm k) = 1
        rw [Equiv.sum_comp e.symm (fun j => ρ a j)]
        exact hrow a
      · show ∑ k, (1 - ∑ a, ρ a (e.symm k)) / (m : ℝ) = 1
        rw [Equiv.sum_comp e.symm (fun j => (1 - ∑ a, ρ a j) / (m : ℝ)), ← Finset.sum_div,
          Finset.sum_sub_distrib, Finset.sum_comm]
        simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        rw [hnm, add_sub_cancel_left, div_self hm0.ne']
    · intro k
      rw [Fintype.sum_sum_type]
      show ∑ a, ρ a (e.symm k) + ∑ _b : Fin m, (1 - ∑ a, ρ a (e.symm k)) / (m : ℝ) = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let res : Equiv.Perm (Fin r ⊕ Fin m) → (Fin r → Fin n) := fun σ a => e.symm (σ (Sum.inl a))
  refine ⟨fun φ => ∑ σ with res σ = φ, w σ, ?_, ?_, ?_, ?_⟩
  · intro φ
    exact Finset.sum_nonneg fun σ _ => hw0 σ
  · intro φ hφ
    obtain ⟨σ, hσ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφ
    rw [Finset.mem_filter] at hσ
    rw [← hσ.2]
    intro a b hab
    simpa [res] using hab
  · show ∑ φ, ∑ σ with res σ = φ, w σ = 1
    rw [Finset.sum_fiberwise]
    exact hw1
  · intro a j
    show ∑ φ with φ a = j, ∑ σ with res σ = φ, w σ = ρ a j
    have h1 : ∑ φ with φ a = j, ∑ σ with res σ = φ, w σ = ∑ σ with res σ a = j, w σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun σ => res σ a = j)
        (t := Finset.univ.filter fun φ : Fin r → Fin n => φ a = j) (g := res)
        (fun σ hσ => by simpa using hσ) w]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.mem_filter] at hφ
      constructor
      · intro h; exact ⟨by rw [h]; exact hφ.2, h⟩
      · intro h; exact h.2
    have h2 : ρ a j = M (Sum.inl a) (e j) := by simp [M]
    rw [h1, h2, ← hwM, Finset.sum_filter]
    simp only [Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : (res σ a = j) ↔ (σ (Sum.inl a) = e j) := by
      simp only [res]
      rw [Equiv.symm_apply_eq]
    simp only [this]

/-! ### The tilted distribution -/

section Tilt
variable {n r : ℕ} {P z : Fin r → Fin n → ℝ}

theorem tiltW_nonneg (hP : ∀ a j, 0 ≤ P a j) (hz : ∀ a j, 0 < z a j) (φ : Fin r → Fin n) :
    0 ≤ tiltW P z φ := by
  unfold tiltW
  split_ifs
  · exact Finset.prod_nonneg fun a _ => mul_nonneg (hP _ _) (hz _ _).le
  · exact le_rfl

theorem tiltQ_nonneg (hP : ∀ a j, 0 ≤ P a j) (hz : ∀ a j, 0 < z a j) (hZ : 0 < tiltZ P z)
    (a : Fin r) (j : Fin n) : 0 ≤ tiltQ P z a j :=
  div_nonneg (Finset.sum_nonneg fun φ _ => tiltW_nonneg hP hz φ) hZ.le

theorem sum_tiltQ (hZ : 0 < tiltZ P z) (a : Fin r) : ∑ j, tiltQ P z a j = 1 := by
  unfold tiltQ
  rw [← Finset.sum_div, Finset.sum_fiberwise, ← tiltZ, div_self hZ.ne']

end Tilt

/-- Summation of a function of one coordinate against a distribution. -/
theorem sum_mul_coord {n r : ℕ} (μ : (Fin r → Fin n) → ℝ) (f : Fin n → ℝ) (a : Fin r) :
    ∑ φ, μ φ * f (φ a) = ∑ j, (∑ φ with φ a = j, μ φ) * f j := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun φ : Fin r → Fin n => φ a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [(Finset.mem_filter.mp hφ).2]

/-! ### The entropy term -/

/-- `g_w(t) = t log (w/t)`. -/
noncomputable def gfun (w t : ℝ) : ℝ := t * Real.log (w / t)

theorem gfun_eq {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    gfun w t = t * Real.log w + Real.negMulLog t := by
  unfold gfun Real.negMulLog
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · rw [Real.log_div hw.ne' ht.ne']
    ring

/-- Concavity of `g_w`. -/
theorem gfun_concave {w s t α : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) (ht : 0 ≤ t) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : α * gfun w s + (1 - α) * gfun w t ≤ gfun w (α * s + (1 - α) * t) := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [gfun]
  · have h1 : 0 ≤ 1 - α := by linarith
    have hst : 0 ≤ α * s + (1 - α) * t := add_nonneg (mul_nonneg hα0 hs) (mul_nonneg h1 ht)
    rw [gfun_eq hw hs, gfun_eq hw ht, gfun_eq hw hst]
    have := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr ht) hα0 h1
      (by ring)
    simp only [smul_eq_mul] at this
    nlinarith

/-- The entropy term of the tilted distribution. -/
theorem gfun_tilt {n r : ℕ} {P z : Fin r → Fin n → ℝ} (hP : ∀ a j, 0 ≤ P a j)
    (hz : ∀ a j, 0 < z a j) (hZ : 0 < tiltZ P z) (φ : Fin r → Fin n) :
    gfun (∏ a, P a (φ a)) (tiltW P z φ / tiltZ P z)
      = tiltW P z φ / tiltZ P z * (Real.log (tiltZ P z) - ∑ a, Real.log (z a (φ a))) := by
  by_cases hφ : Function.Injective φ
  · have hW : tiltW P z φ = (∏ a, P a (φ a)) * ∏ a, z a (φ a) := by
      simp only [tiltW, hφ, ↓reduceIte, Finset.prod_mul_distrib]
    have hzp : 0 < ∏ a, z a (φ a) := Finset.prod_pos fun a _ => hz _ _
    rcases (Finset.prod_nonneg fun a _ => hP a (φ a) :
        0 ≤ ∏ a, P a (φ a)).eq_or_lt with h | h
    · rw [hW, ← h]
      simp [gfun]
    · unfold gfun
      congr 1
      rw [hW]
      have h1 : (∏ a, P a (φ a)) / (((∏ a, P a (φ a)) * ∏ a, z a (φ a)) / tiltZ P z)
          = tiltZ P z / ∏ a, z a (φ a) := by
        field_simp
      rw [h1, Real.log_div hZ.ne' hzp.ne', Real.log_prod fun a _ => (hz a (φ a)).ne']
  · have hW : tiltW P z φ = 0 := by
      simp only [tiltW, hφ, ↓reduceIte]
    rw [hW]
    simp [gfun]

/-! ### The mixing lemma -/

theorem mix : MixStatement := by
  intro n r P z α c hr hP hProw hPcol hz hα0 hα1 hc hPc hZ hdom1 hdom2
  set Z := tiltZ P z with hZdef
  set q := tiltQ P z with hqdef
  have h1α : 0 < 1 - α := by linarith
  have hq0 : ∀ a j, 0 ≤ q a j := tiltQ_nonneg hP hz hZ
  have hqrow : ∀ a, ∑ j, q a j = 1 := sum_tiltQ hZ
  -- the tilted distribution
  set μ : (Fin r → Fin n) → ℝ := fun φ => tiltW P z φ / Z with hμ
  have hμ0 : ∀ φ, 0 ≤ μ φ := fun φ => div_nonneg (tiltW_nonneg hP hz φ) hZ.le
  have hμinj : ∀ φ, μ φ ≠ 0 → Function.Injective φ := by
    intro φ h
    by_contra hφ
    apply h
    simp only [hμ, tiltW, hφ, ↓reduceIte, zero_div]
  have hμsum : ∑ φ, μ φ = 1 := by
    simp only [hμ]
    rw [← Finset.sum_div, ← tiltZ, div_self hZ.ne']
  have hμmarg : ∀ a j, ∑ φ with φ a = j, μ φ = q a j := by
    intro a j
    simp only [hμ]
    rw [← Finset.sum_div]
    rfl
  -- the residual
  set ρ : Fin r → Fin n → ℝ := fun a j => (P a j - α * q a j) / (1 - α) with hρ
  have hρ0 : ∀ a j, 0 ≤ ρ a j := fun a j =>
    div_nonneg (sub_nonneg.mpr (hdom1 a j)) h1α.le
  have hρrow : ∀ a, ∑ j, ρ a j = 1 := by
    intro a
    simp only [hρ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hProw a, hqrow a, mul_one,
      div_self h1α.ne']
  have hρcol : ∀ j, ∑ a, ρ a j ≤ 1 := by
    intro j
    simp only [hρ]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, div_le_one h1α]
    linarith [hdom2 j]
  obtain ⟨ν', hν0, hνinj, hνsum, hνmarg⟩ := birkhoff_rect hr ρ hρ0 hρrow hρcol
  refine ⟨fun φ => α * μ φ + (1 - α) * ν' φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    exact add_nonneg (mul_nonneg hα0.le (hμ0 φ)) (mul_nonneg h1α.le (hν0 φ))
  · intro φ h
    by_cases h1 : μ φ = 0
    · apply hνinj
      intro h2
      apply h
      simp only [h1, h2, mul_zero, add_zero]
    · exact hμinj φ h1
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμsum, hνsum]
    ring
  · intro a j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμmarg, hνmarg]
    simp only [hρ]
    field_simp
    ring
  · -- the entropy inequality
    have hconc : ∀ φ, α * gfun (∏ a, P a (φ a)) (μ φ) + (1 - α) * gfun (∏ a, P a (φ a)) (ν' φ)
        ≤ (α * μ φ + (1 - α) * ν' φ)
          * Real.log ((∏ a, P a (φ a)) / (α * μ φ + (1 - α) * ν' φ)) := fun φ =>
      gfun_concave (Finset.prod_nonneg fun a _ => hP a (φ a)) (hμ0 φ) (hν0 φ) hα0.le hα1.le
    -- the tilted part
    have hpart1 : ∑ φ, gfun (∏ a, P a (φ a)) (μ φ)
        = Real.log Z - ∑ a, ∑ j, q a j * Real.log (z a j) := by
      have h1 : ∀ φ, gfun (∏ a, P a (φ a)) (μ φ)
          = μ φ * Real.log Z - ∑ a, μ φ * Real.log (z a (φ a)) := fun φ => by
        rw [gfun_tilt hP hz hZ φ, mul_sub, Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hμsum, one_mul, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_mul_coord μ (fun j => Real.log (z a j)) a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hμmarg]
    -- the residual part
    have hpart2 : ∀ φ, ν' φ * (r * Real.log c) ≤ gfun (∏ a, P a (φ a)) (ν' φ) := by
      intro φ
      rcases (hν0 φ).eq_or_lt with h | h
      · rw [← h]; simp [gfun]
      · unfold gfun
        apply mul_le_mul_of_nonneg_left _ h.le
        have hPge : ∀ a, c ≤ P a (φ a) := by
          intro a
          rcases hPc a (φ a) with h0 | h0
          · exfalso
            have h2 : ν' φ ≤ ρ a (φ a) := by
              rw [← hνmarg a (φ a)]
              exact Finset.single_le_sum (f := ν') (fun ψ _ => hν0 ψ)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, rfl⟩)
            have h3 : ρ a (φ a) ≤ 0 := by
              simp only [hρ, h0]
              apply div_nonpos_of_nonpos_of_nonneg _ h1α.le
              nlinarith [hq0 a (φ a)]
            linarith
          · exact h0
        have hw : c ^ r ≤ ∏ a, P a (φ a) := by
          calc c ^ r = ∏ _a : Fin r, c := by simp
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc.le) fun a _ => hPge a
        have hν1 : ν' φ ≤ 1 := by
          rw [← hνsum]
          exact Finset.single_le_sum (f := ν') (fun ψ _ => hν0 ψ) (Finset.mem_univ φ)
        have hcr : 0 < c ^ r := pow_pos hc r
        have h4 : c ^ r ≤ (∏ a, P a (φ a)) / ν' φ := by
          rw [le_div_iff₀ h]
          nlinarith
        calc (r : ℝ) * Real.log c = Real.log (c ^ r) := by rw [Real.log_pow]
          _ ≤ _ := Real.log_le_log hcr h4
    calc α * (Real.log Z - ∑ a, ∑ j, q a j * Real.log (z a j)) + (1 - α) * (r * Real.log c)
        = α * ∑ φ, gfun (∏ a, P a (φ a)) (μ φ) + (1 - α) * ∑ φ, ν' φ * (r * Real.log c) := by
          rw [hpart1, ← Finset.sum_mul, hνsum, one_mul]
      _ ≤ α * ∑ φ, gfun (∏ a, P a (φ a)) (μ φ)
            + (1 - α) * ∑ φ, gfun (∏ a, P a (φ a)) (ν' φ) := by
          have := Finset.sum_le_sum fun φ (_ : φ ∈ Finset.univ) => hpart2 φ
          nlinarith
      _ = ∑ φ, (α * gfun (∏ a, P a (φ a)) (μ φ) + (1 - α) * gfun (∏ a, P a (φ a)) (ν' φ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun φ _ => hconc φ

/-- A distribution with the marginals `P` charges only maps `φ` with `∏ a, P a (φ a) > 0`
(so the entropy term `ν φ * log ((∏ a, P a (φ a)) / ν φ)` is the logarithm of
`((∏ a, P a (φ a)) / ν φ) ^ ν φ` for every `φ`). -/
theorem prod_pos_of_marginals {n r : ℕ} {P : Fin r → Fin n → ℝ} {ν : (Fin r → Fin n) → ℝ}
    (hν0 : ∀ φ, 0 ≤ ν φ) (hmarg : ∀ a j, ∑ φ with φ a = j, ν φ = P a j) (φ : Fin r → Fin n)
    (h : ν φ ≠ 0) : 0 < ∏ a, P a (φ a) := by
  refine Finset.prod_pos fun a _ => ?_
  rw [← hmarg a (φ a)]
  exact lt_of_lt_of_le (lt_of_le_of_ne (hν0 φ) (Ne.symm h))
    (Finset.single_le_sum (f := ν) (fun ψ _ => hν0 ψ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, rfl⟩))

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.mix
