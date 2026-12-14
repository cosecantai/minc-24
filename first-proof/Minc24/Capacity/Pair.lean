/-
Capacity lower bound, part A: pure real analysis.

* `pair_lemma`  : elimination of a pair of variables (Lemma 3.2 of the paper, real part);
* `ray_of_nonvanishing` : the Rayleigh inequality of a bi-affine form without zeros in the
  product of two upper half-planes;
* `one_column` : the one-column lemma, obtained by iterating `pair_lemma`.
-/
import Minc24.Defs

open Finset

namespace Minc24.Cap

/-- Lemma 3.2 (real part): eliminating a pair of variables. -/
theorem pair_lemma {c00 c10 c01 c11 b Γ : ℝ} (h10 : 0 ≤ c10) (h01 : 0 ≤ c01)
    (h11 : 0 ≤ c11) (hray : c00 * c11 ≤ c10 * c01) (hb0 : 0 < b) (hb1 : b < 1)
    (H : ∀ z w : ℝ, 0 < z → 0 < w →
      Γ * (z ^ b * w ^ (1 - b)) ≤ c00 + c10 * z + c01 * w + c11 * z * w) :
    b ^ b * (1 - b) ^ (1 - b) * Γ ≤ c10 + c01 := by
  have hb1' : 0 < 1 - b := by linarith
  set G := b ^ b * (1 - b) ^ (1 - b) * Γ with hG
  have key : ∀ t : ℝ, 0 < t →
      G * t ≤ c00 + (c10 * b + c01 * (1 - b)) * t + c11 * (b * (1 - b)) * t ^ 2 := by
    intro t ht
    have h := H (t * b) (t * (1 - b)) (by positivity) (by positivity)
    have e : (t * b) ^ b * (t * (1 - b)) ^ (1 - b) = t * (b ^ b * (1 - b) ^ (1 - b)) := by
      rw [Real.mul_rpow ht.le hb0.le, Real.mul_rpow ht.le hb1'.le]
      have h1 : t ^ b * t ^ (1 - b) = t := by
        rw [← Real.rpow_add ht]; simp
      calc t ^ b * b ^ b * (t ^ (1 - b) * (1 - b) ^ (1 - b))
          = (t ^ b * t ^ (1 - b)) * (b ^ b * (1 - b) ^ (1 - b)) := by ring
        _ = _ := by rw [h1]
    rw [e] at h
    calc G * t = Γ * (t * (b ^ b * (1 - b) ^ (1 - b))) := by rw [hG]; ring
      _ ≤ _ := h
      _ = _ := by ring
  by_contra hcon
  push Not at hcon
  set X := G - (c10 * b + c01 * (1 - b)) with hX
  have hY : 0 ≤ c10 * (1 - b) + c01 * b := by positivity
  have hXY : c10 * (1 - b) + c01 * b < X := by rw [hX]; linarith
  have hXpos : 0 < X := lt_of_le_of_lt hY hXY
  have key' : ∀ t : ℝ, 0 < t → X * t ≤ c00 + c11 * (b * (1 - b)) * t ^ 2 := by
    intro t ht
    have := key t ht
    rw [hX]; linarith
  have hq : 0 < b * (1 - b) := by positivity
  rcases h11.eq_or_lt with h | h
  · -- c11 = 0
    have h0 := key' ((|c00| + 1) / X) (by positivity)
    rw [← h] at h0
    have : X * ((|c00| + 1) / X) = |c00| + 1 := by field_simp
    rw [this] at h0
    have := le_abs_self c00
    linarith
  · have hd : 0 < 2 * (c11 * (b * (1 - b))) := by positivity
    have h0 := key' (X / (2 * (c11 * (b * (1 - b))))) (by positivity)
    have e1 : X * (X / (2 * (c11 * (b * (1 - b))))) = X ^ 2 / (2 * (c11 * (b * (1 - b)))) := by
      ring
    have e2 : c11 * (b * (1 - b)) * (X / (2 * (c11 * (b * (1 - b))))) ^ 2
        = X ^ 2 / (4 * (c11 * (b * (1 - b)))) := by
      field_simp; ring
    rw [e1, e2] at h0
    have h3 : X ^ 2 ≤ 4 * (c11 * (b * (1 - b))) * c00 := by
      have h4 : X ^ 2 / (2 * (c11 * (b * (1 - b)))) - X ^ 2 / (4 * (c11 * (b * (1 - b))))
          = X ^ 2 / (4 * (c11 * (b * (1 - b)))) := by field_simp; ring
      have h5 : X ^ 2 / (4 * (c11 * (b * (1 - b)))) ≤ c00 := by linarith
      rw [div_le_iff₀ (by positivity)] at h5
      linarith
    have h6 : (c10 * (1 - b) + c01 * b) ^ 2 < X ^ 2 := by
      apply pow_lt_pow_left₀ hXY hY (by norm_num)
    have h7 : 4 * (c10 * c01) * (b * (1 - b)) ≤ (c10 * (1 - b) + c01 * b) ^ 2 := by
      nlinarith [sq_nonneg (c10 * (1 - b) - c01 * b)]
    have h8 : 4 * (c11 * (b * (1 - b))) * c00 ≤ 4 * (c10 * c01) * (b * (1 - b)) := by
      nlinarith [mul_le_mul_of_nonneg_right hray hq.le]
    linarith

/-- A real bi-affine form with nonnegative coefficients and no zero in `{i} × (upper half-plane)`
satisfies the Rayleigh inequality.  The form is given by its four values at `{0,1}²`. -/
theorem ray_of_nonvanishing {F00 F10 F01 F11 : ℝ} (h00 : 0 ≤ F00) (h10 : F00 ≤ F10)
    (h01 : F00 ≤ F01) (h11 : F10 + F01 ≤ F11 + F00)
    (H : ∀ z : ℂ, 0 < z.im →
      (F00 : ℂ) + Complex.I * ((F10 : ℂ) - F00) + z * ((F01 : ℂ) - F00)
        + Complex.I * z * ((F11 : ℂ) - F10 - F01 + F00) ≠ 0) :
    F00 * F11 ≤ F10 * F01 := by
  by_contra hcon
  push Not at hcon
  set b00 := F00
  set b10 := F10 - F00 with hb10
  set b01 := F01 - F00 with hb01
  set b11 := F11 - F10 - F01 + F00 with hb11
  have p10 : 0 ≤ b10 := by rw [hb10]; linarith
  have p01 : 0 ≤ b01 := by rw [hb01]; linarith
  have p11 : 0 ≤ b11 := by rw [hb11]; linarith
  have hlt : b10 * b01 < b00 * b11 := by
    rw [hb10, hb01, hb11]; nlinarith
  have q11 : 0 < b11 := by
    rcases p11.eq_or_lt with h | h
    · rw [← h] at hlt; nlinarith [mul_nonneg p10 p01]
    · exact h
  have q00 : 0 < b00 := by
    rcases h00.eq_or_lt with h | h
    · exfalso
      have : b00 = 0 := h.symm
      rw [this] at hlt; nlinarith [mul_nonneg p10 p01]
    · exact h
  -- the zero
  set d : ℂ := (b01 : ℂ) + Complex.I * b11 with hd
  have hdne : d ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hd] at this
    exact q11.ne' this
  set z : ℂ := -((b00 : ℂ) + Complex.I * b10) / d with hz
  have hzim : 0 < z.im := by
    have e : z = -((b00 : ℂ) + Complex.I * b10) * (starRingEnd ℂ d) / (Complex.normSq d : ℂ) := by
      rw [hz, div_eq_div_iff hdne (by exact_mod_cast (Complex.normSq_pos.mpr hdne).ne')]
      rw [Complex.normSq_eq_conj_mul_self, mul_assoc]
    have him : z.im = (b00 * b11 - b10 * b01) / Complex.normSq d := by
      rw [e, Complex.div_ofReal_im]
      congr 1
      simp [hd]
      ring
    rw [him]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hdne)
  apply H z hzim
  have e1 : (F10 : ℂ) - F00 = (b10 : ℂ) := by rw [hb10]; push_cast; ring
  have e2 : (F01 : ℂ) - F00 = (b01 : ℂ) := by rw [hb01]; push_cast; ring
  have e3 : (F11 : ℂ) - F10 - F01 + F00 = (b11 : ℂ) := by rw [hb11]; push_cast; ring
  rw [e1, e2, e3]
  have : (b00 : ℂ) + Complex.I * b10 + z * d = 0 := by
    rw [hz]; field_simp; ring
  calc (b00 : ℂ) + Complex.I * b10 + z * b01 + Complex.I * z * b11
      = (b00 : ℂ) + Complex.I * b10 + z * d := by rw [hd]; ring
    _ = 0 := this

section OneColumn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Function

/-- The one-column lemma. `F` is affine in each coordinate, has "nonnegative coefficients"
(`N0`, `N1`, `N2`) and is Rayleigh (`RAY`) at nonnegative points. -/
theorem one_column (a : ι → ℝ) (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hsum : ∑ i, a i = 1)
    (F : (ι → ℝ) → ℝ)
    (MA : ∀ (z : ι → ℝ) (i : ι) (t : ℝ),
      F (update z i t) = F (update z i 0) + t * (F (update z i 1) - F (update z i 0)))
    (N0 : ∀ z : ι → ℝ, (∀ r, 0 ≤ z r) → 0 ≤ F z)
    (N1 : ∀ (z : ι → ℝ) (i : ι), (∀ r, 0 ≤ z r) → F (update z i 0) ≤ F (update z i 1))
    (N2 : ∀ (z : ι → ℝ) (i i' : ι), i ≠ i' → (∀ r, 0 ≤ z r) →
      F (update (update z i 1) i' 0) + F (update (update z i 0) i' 1)
        ≤ F (update (update z i 1) i' 1) + F (update (update z i 0) i' 0))
    (RAY : ∀ (z : ι → ℝ) (i i' : ι), i ≠ i' → (∀ r, 0 ≤ z r) →
      F (update (update z i 0) i' 0) * F (update (update z i 1) i' 1)
        ≤ F (update (update z i 1) i' 0) * F (update (update z i 0) i' 1))
    (Γ : ℝ) (H : ∀ z : ι → ℝ, (∀ r, 0 < z r) → Γ * ∏ r, z r ^ a r ≤ F z) :
    (∏ r, (1 - a r) ^ (1 - a r)) * Γ ≤ ∑ i, (F (Pi.single i 1) - F 0) := by
  -- the invariant
  have Inv : ∀ I' : Finset ι, ∀ z u : ι → ℝ, (∀ r ∈ I', z r = 0) → (∀ r, r ∉ I' → 0 < z r) →
      (∀ r, r ∉ I' → 0 < u r) →
      Γ * (∏ r ∈ I', (1 - a r) ^ (1 - a r)) * ∏ r ∈ I'ᶜ, (z r * u r) ^ a r
        ≤ (∏ r ∈ I'ᶜ, a r ^ a r) *
          (F z * ∑ r ∈ I'ᶜ, u r + ∑ i0 ∈ I', (F (update z i0 1) - F z)) := by
    intro I'
    induction I' using Finset.induction_on with
    | empty =>
      intro z u _ hz hu
      have hz' : ∀ r, 0 < z r := fun r => hz r (by simp)
      have hu' : ∀ r, 0 < u r := fun r => hu r (by simp)
      simp only [Finset.prod_empty, mul_one, Finset.compl_empty, Finset.sum_empty, add_zero]
      have h1 := H z hz'
      have h2 : ∏ r, (u r / a r) ^ a r ≤ ∑ r, a r * (u r / a r) :=
        Real.geom_mean_le_arith_mean_weighted univ a (fun r => u r / a r)
          (fun r _ => (ha0 r).le) hsum (fun r _ => (div_pos (hu' r) (ha0 r)).le)
      have h3 : ∑ r, a r * (u r / a r) = ∑ r, u r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have := (ha0 r).ne'
        field_simp
      have h4 : ∏ r, (u r / a r) ^ a r = (∏ r, u r ^ a r) / ∏ r, a r ^ a r := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Real.div_rpow (hu' r).le (ha0 r).le]
      have hapos : 0 < ∏ r, a r ^ a r :=
        Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (ha0 r) _
      rw [h4, h3, div_le_iff₀ hapos] at h2
      have h5 : ∏ r, (z r * u r) ^ a r = (∏ r, z r ^ a r) * ∏ r, u r ^ a r := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Real.mul_rpow (hz' r).le (hu' r).le]
      rw [h5]
      have hu0 : 0 ≤ ∏ r, u r ^ a r :=
        Finset.prod_nonneg fun r _ => Real.rpow_nonneg (hu' r).le _
      have hF0 : 0 ≤ F z := N0 z fun r => (hz' r).le
      calc Γ * ((∏ r, z r ^ a r) * ∏ r, u r ^ a r)
          = (Γ * ∏ r, z r ^ a r) * ∏ r, u r ^ a r := by ring
        _ ≤ F z * ((∑ r, u r) * ∏ r, a r ^ a r) :=
            mul_le_mul h1 h2 hu0 hF0
        _ = _ := by ring
    | insert i I' hi IH =>
      intro z u hz0 hzpos hupos
      have hzi : z i = 0 := hz0 i (Finset.mem_insert_self _ _)
      have hznn : ∀ r, 0 ≤ z r := by
        intro r
        by_cases hr : r ∈ insert i I'
        · rw [hz0 r hr]
        · exact (hzpos r hr).le
      have hz0' : ∀ r ∈ I', z r = 0 := fun r hr => hz0 r (Finset.mem_insert_of_mem hr)
      have upd0 : ∀ r ∈ insert i I', update z r 0 = z := by
        intro r hr
        have := update_eq_self r z
        rwa [hz0 r hr] at this
      have hiC : i ∈ I'ᶜ := by simpa using hi
      have hcompl : (insert i I')ᶜ = I'ᶜ.erase i := Finset.compl_insert
      set P := F z with hP
      set P' := F (update z i 1) - F z with hP'
      set U := ∑ r ∈ (insert i I')ᶜ, u r with hU
      set R := ∑ i0 ∈ I', (F (update z i0 1) - F z) with hR
      set R' := ∑ i0 ∈ I', ((F (update (update z i0 1) i 1) - F (update z i 1))
        - (F (update z i0 1) - F z)) with hR'
      set Pp := ∏ r ∈ (insert i I')ᶜ, (z r * u r) ^ a r with hPp
      set κ' := ∏ r ∈ (insert i I')ᶜ, a r ^ a r with hκ'
      set Cst := Γ * ∏ r ∈ I', (1 - a r) ^ (1 - a r) with hCst
      have hκ'pos : 0 < κ' := Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (ha0 r) _
      have haipos : 0 < a i ^ a i := Real.rpow_pos_of_pos (ha0 i) _
      have hUnn : 0 ≤ U := Finset.sum_nonneg fun r hr => (hupos r (by simpa using hr)).le
      have hPnn : 0 ≤ P := N0 z hznn
      have hP'nn : 0 ≤ P' := by
        have := N1 z i hznn
        rw [upd0 i (Finset.mem_insert_self _ _)] at this
        rw [hP']; linarith
      have hRnn : 0 ≤ R := by
        refine Finset.sum_nonneg fun i0 hi0 => ?_
        have := N1 z i0 hznn
        rw [upd0 i0 (Finset.mem_insert_of_mem hi0)] at this
        linarith
      have hne : ∀ i0 ∈ I', i ≠ i0 := fun i0 hi0 h => hi (h ▸ hi0)
      have hR'nn : 0 ≤ R' := by
        refine Finset.sum_nonneg fun i0 hi0 => ?_
        have := N2 z i i0 (hne i0 hi0) hznn
        have e0 : update z i 0 = z := by rw [← hzi, update_eq_self]
        have e1 : update z i0 0 = z := by rw [← hz0' i0 hi0, update_eq_self]
        have e2 : update (update z i 1) i0 0 = update z i 1 := by
          rw [update_comm (hne i0 hi0), e1]
        rw [e0, e1, e2, update_comm (hne i0 hi0)] at this
        linarith
      -- the Rayleigh condition
      have hray : P * (P' * U + R') ≤ P' * (P * U + R) := by
        have : P * R' ≤ P' * R := by
          rw [hR', hR, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i0 hi0 => ?_
          have h := RAY z i i0 (hne i0 hi0) hznn
          have e0 : update z i 0 = z := by rw [← hzi, update_eq_self]
          have e1 : update z i0 0 = z := by rw [← hz0' i0 hi0, update_eq_self]
          have e2 : update (update z i 1) i0 0 = update z i 1 := by
            rw [update_comm (hne i0 hi0), e1]
          rw [e0, e1, e2, update_comm (hne i0 hi0)] at h
          rw [hP, hP']
          nlinarith
        nlinarith
      -- the two-variable inequality
      have hpair : ∀ s w : ℝ, 0 < s → 0 < w →
          Cst * Pp / (a i ^ a i * κ') * (s ^ a i * w ^ (1 - a i))
            ≤ P + P' * s + (P * U + R) * w + (P' * U + R') * s * w := by
        intro s w hs hw
        have hzs : ∀ r ∈ I', update z i s r = 0 := by
          intro r hr
          rw [update_of_ne (by rintro rfl; exact hi hr)]
          exact hz0' r hr
        have hzspos : ∀ r, r ∉ I' → 0 < update z i s r := by
          intro r hr
          by_cases hri : r = i
          · rw [hri, update_self]; exact hs
          · rw [update_of_ne hri]
            exact hzpos r (by simp [hri, hr])
        have huwpos : ∀ r, r ∉ I' → 0 < update u i (1 / w) r := by
          intro r hr
          by_cases hri : r = i
          · rw [hri, update_self]; positivity
          · rw [update_of_ne hri]
            exact hupos r (by simp [hri, hr])
        have h := IH (update z i s) (update u i (1 / w)) hzs hzspos huwpos
        -- rewrite the pieces
        have e1 : ∏ r ∈ I'ᶜ, (update z i s r * update u i (1 / w) r) ^ a r
            = (s * (1 / w)) ^ a i * Pp := by
          rw [← Finset.mul_prod_erase _ _ hiC, update_self, update_self, hPp, hcompl]
          congr 1
          refine Finset.prod_congr rfl fun r hr => ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          rw [update_of_ne hri, update_of_ne hri]
        have e2 : ∏ r ∈ I'ᶜ, a r ^ a r = a i ^ a i * κ' := by
          rw [← Finset.mul_prod_erase _ _ hiC, hκ', hcompl]
        have e3 : ∑ r ∈ I'ᶜ, update u i (1 / w) r = 1 / w + U := by
          rw [← Finset.add_sum_erase _ _ hiC, update_self, hU, hcompl]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          rw [update_of_ne hri]
        have e4 : F (update z i s) = P + s * P' := by
          have := MA z i s
          rw [this]
          have e0 : update z i 0 = z := by rw [← hzi, update_eq_self]
          rw [e0]
        have e5 : ∑ i0 ∈ I', (F (update (update z i s) i0 1) - F (update z i s))
            = R + s * R' := by
          rw [hR, hR', Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i0 hi0 => ?_
          have hne' := hne i0 hi0
          have h1 := MA (update z i0 1) i s
          have e00 : update (update z i0 1) i 0 = update z i0 1 := by
            rw [update_comm hne'.symm, upd0 i (Finset.mem_insert_self _ _)]
          rw [e00] at h1
          rw [update_comm hne' s 1 z, h1, e4, hP']
          ring
        rw [e1, e2, e3, e5, e4] at h
        have e6 : (s * (1 / w)) ^ a i * w = s ^ a i * w ^ (1 - a i) := by
          rw [Real.mul_rpow hs.le (by positivity), Real.rpow_sub hw, Real.rpow_one,
            one_div, Real.inv_rpow hw.le]
          have := (Real.rpow_pos_of_pos hw (a i)).ne'
          field_simp
        have hden : 0 < a i ^ a i * κ' := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden, ← e6]
        have h' := mul_le_mul_of_nonneg_right h hw.le
        calc Cst * Pp * ((s * (1 / w)) ^ a i * w)
            = Cst * ((s * (1 / w)) ^ a i * Pp) * w := by ring
          _ ≤ a i ^ a i * κ' * ((P + s * P') * (1 / w + U) + (R + s * R')) * w := h'
          _ = (P + P' * s + (P * U + R) * w + (P' * U + R') * s * w) * (a i ^ a i * κ') := by
              field_simp
              ring
      have hconc := pair_lemma hP'nn (by positivity) (by positivity) hray (ha0 i) (ha1 i) hpair
      -- conclude
      have hden : 0 < a i ^ a i * κ' := by positivity
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have e7 : a i ^ a i * (1 - a i) ^ (1 - a i) * (Cst * Pp / (a i ^ a i * κ'))
          = (1 - a i) ^ (1 - a i) * Cst * Pp / κ' := by
        field_simp
      rw [e7, div_le_iff₀ hκ'pos] at hconc
      calc Γ * ((1 - a i) ^ (1 - a i) * ∏ r ∈ I', (1 - a r) ^ (1 - a r)) * Pp
          = (1 - a i) ^ (1 - a i) * Cst * Pp := by rw [hCst]; ring
        _ ≤ (P' + (P * U + R)) * κ' := hconc
        _ = _ := by rw [hP']; ring
  have h := Inv univ 0 0 (fun _ _ => rfl) (fun r hr => absurd (Finset.mem_univ r) hr)
    (fun r hr => absurd (Finset.mem_univ r) hr)
  simp only [Finset.compl_univ, Finset.prod_empty, mul_one, Finset.sum_empty, mul_zero,
    zero_add, one_mul] at h
  calc (∏ r, (1 - a r) ^ (1 - a r)) * Γ = Γ * ∏ r, (1 - a r) ^ (1 - a r) := by ring
    _ ≤ _ := h
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl

end OneColumn

end Minc24.Cap
