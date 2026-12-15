/-
Section 11, "Blocks": soundness of the checker for the tilt certificates (order 11).
-/
import Minc24.Structural.Sec11.Check.Inj
import Minc24.Structural.Sec11.Check.Core

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-! ### The tilted weights in terms of integers -/

/-- The total of the integer weights. -/
def zint {r n : ℕ} (x : Fin r → Fin n → ℕ) : ℕ :=
  ∑ φ : Fin r → Fin n with Function.Injective φ, ∏ a, x a (φ a)

/-- The marginals of the integer weights. -/
def nmarg {r n : ℕ} (x : Fin r → Fin n → ℕ) (a : Fin r) (j : Fin n) : ℕ :=
  ∑ φ : Fin r → Fin n with (Function.Injective φ ∧ φ a = j), ∏ b, x b (φ b)

theorem zint_eq_sum_nmarg {r n : ℕ} (x : Fin r → Fin n → ℕ) (a : Fin r) :
    zint x = ∑ j, nmarg x a j := by
  unfold zint nmarg
  rw [← Finset.sum_fiberwise
    (s := univ.filter fun φ : Fin r → Fin n => Function.Injective φ) (g := fun φ => φ a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]

theorem tiltW_eq {r n : ℕ} (k : ℝ) (u w : Fin r → Fin n → ℕ) (φ : Fin r → Fin n) :
    tiltW (fun a j => (u a j : ℝ) / k) (fun a j => (w a j : ℝ)) φ
      = ((if Function.Injective φ then ∏ a, u a (φ a) * w a (φ a) else 0 : ℕ) : ℝ) / k ^ r := by
  unfold tiltW
  split_ifs with h
  · push_cast
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp

theorem tiltZ_eq {r n : ℕ} (k : ℝ) (u w : Fin r → Fin n → ℕ) :
    tiltZ (fun a j => (u a j : ℝ) / k) (fun a j => (w a j : ℝ))
      = (zint (fun a j => u a j * w a j) : ℝ) / k ^ r := by
  unfold tiltZ zint
  simp_rw [tiltW_eq]
  rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_filter]

theorem tiltSum_eq {r n : ℕ} (k : ℝ) (u w : Fin r → Fin n → ℕ) (a : Fin r) (j : Fin n) :
    ∑ φ with φ a = j, tiltW (fun a j => (u a j : ℝ) / k) (fun a j => (w a j : ℝ)) φ
      = (nmarg (fun a j => u a j * w a j) a j : ℝ) / k ^ r := by
  unfold nmarg
  simp_rw [tiltW_eq]
  rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h1 : φ a = j <;> by_cases h2 : Function.Injective φ <;> simp [h1, h2]

theorem tiltQ_eq {r n : ℕ} (k : ℝ) (hk : 0 < k) (u w : Fin r → Fin n → ℕ) (a : Fin r)
    (j : Fin n) :
    tiltQ (fun a j => (u a j : ℝ) / k) (fun a j => (w a j : ℝ)) a j
      = (nmarg (fun a j => u a j * w a j) a j : ℝ) / (zint (fun a j => u a j * w a j) : ℝ) := by
  unfold tiltQ
  rw [tiltSum_eq, tiltZ_eq, div_div_div_cancel_right₀ (pow_pos hk r).ne']

/-! ### The logarithmic inequality -/

/-- The entropy part of the inequality for the tilt certificates. -/
theorem tilt_entropy_bound {r n : ℕ} (k Z : ℕ) (hk : 1 ≤ k) (hZ : 1 ≤ Z)
    (Nm w : Fin r → Fin n → ℕ) (hw : ∀ a j, 1 ≤ w a j) :
    ((9999 * k * (Z * logLo Z) : ℕ) : ℝ)
        - ((10000 * k * Z * (r * logHi k)
            + 9999 * k * ∑ a, ∑ j, Nm a j * logHiK 7 (w a j) : ℕ) : ℝ)
      ≤ ((10000 * Z : ℕ) : ℝ) * (k : ℝ) * LS
        * (9999 / 10000 * (Real.log ((Z : ℝ) / (k : ℝ) ^ r)
              - ∑ a, ∑ j, (Nm a j : ℝ) / (Z : ℝ) * Real.log (w a j))
            + (1 - 9999 / 10000) * ((r : ℝ) * Real.log (1 / (k : ℝ)))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hZR : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  have a1 := logLo_le Z hZ
  have a2 := le_logHi k hk
  set T : ℝ := ∑ a, ∑ j, (Nm a j : ℝ) * Real.log (w a j) with hT
  set TH : ℝ := ∑ a, ∑ j, (Nm a j : ℝ) * (logHiK 7 (w a j) : ℝ) with hTH
  have a3 : LS * T ≤ TH := by
    rw [hT, hTH, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (le_logHiK 7 (w a j) (hw a j))
      (Nat.cast_nonneg (Nm a j) : (0 : ℝ) ≤ (Nm a j : ℝ))
    linarith
  have e1 : ∑ a, ∑ j, (Nm a j : ℝ) / (Z : ℝ) * Real.log (w a j) = T / Z := by
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : Real.log ((Z : ℝ) / (k : ℝ) ^ r) = Real.log Z - r * Real.log k := by
    rw [Real.log_div hZR.ne' (pow_pos hkR r).ne', Real.log_pow]
  have e3 : Real.log (1 / (k : ℝ)) = -Real.log k := by
    rw [one_div, Real.log_inv]
  rw [e1, e2, e3]
  have e4 : ((10000 * Z : ℕ) : ℝ) * (k : ℝ) * LS
        * (9999 / 10000 * (Real.log Z - r * Real.log k - T / Z)
            + (1 - 9999 / 10000) * ((r : ℝ) * -Real.log k))
      = 9999 * k * Z * (LS * Real.log Z) - 10000 * k * Z * r * (LS * Real.log k)
        - 9999 * k * (LS * T) := by
    push_cast
    field_simp
    ring
  rw [e4]
  have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 9999 * (k : ℝ) * Z)
  have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 10000 * (k : ℝ) * Z * r)
  have b3 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 9999 * (k : ℝ))
  push_cast
  rw [← hTH]
  linarith

/-! ### Soundness -/

theorem checkTilt_sound_aux (hBlock : BlockVdwStatement) (hMix : MixStatement) (n : ℕ)
    (B z : List (List ℕ)) (h : checkTilt n B z = true) {r : ℕ}
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (hU : LineSum U (n - 1)) (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) :
    numDerangements n < U.permanent := by
  unfold checkTilt at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, shapeOK_iff, allPos2_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hr1⟩, hrn⟩, hBs⟩, hzl⟩, hzs⟩, hzp⟩, haux⟩ := h
  unfold checkTiltAux at haux
  simp only [Bool.and_eq_true, Nat.blt_eq] at haux
  obtain ⟨⟨⟨hZpos, hdom⟩, hres⟩, hlt⟩ := haux
  have hBl := hB.1
  replace hzl := Nat.eq_of_beq_eq_true hzl
  rw [hBl] at hr1 hrn hzl hlt
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hk1 : 1 ≤ n - 1 := by omega
  have hkR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
  -- the weights
  have hXl : (vmul2 B z).length = s + 1 := by rw [vmul2_length, hBl, hzl, min_self]
  have hXs : ∀ row ∈ vmul2 B z, row.length = n := vmul2_shape n B z hBs hzs
  set w : Fin (s + 1) → Fin n → ℕ := toFn z (s + 1) n with hw
  set u : Fin (s + 1) → Fin n → ℕ := fun a j => U (ρ a) j with hu
  have hx : toFn (vmul2 B z) (s + 1) n = fun a j => u a j * w a j := by
    funext a j
    simp only [toFn, vmul2_getD, hw, hu]
    rw [hB.2 a j]
  set x : Fin (s + 1) → Fin n → ℕ := fun a j => u a j * w a j with hxdef
  have hNl : (nint n (vmul2 B z)).length = s + 1 := by rw [nint_length, hXl]
  have hNs : ∀ row ∈ nint n (vmul2 B z), row.length = n := nint_shape n s _ hXl hXs
  have hNg : ∀ (a : Fin (s + 1)) (j : Fin n),
      ((nint n (vmul2 B z)).getD a []).getD j 0 = nmarg x a j := by
    intro a j
    rw [nint_spec n s _ hXl hXs a j, hx]
    rfl
  have hZ : vsum ((nint n (vmul2 B z)).headD []) = zint x := by
    have h0 : (nint n (vmul2 B z)).headD []
        = (nint n (vmul2 B z)).getD ((0 : Fin (s + 1)) : ℕ) [] := by
      cases nint n (vmul2 B z) <;> simp
    rw [h0, vsum_eq_fin _ n (row_length hNs _ (by rw [hNl]; exact (0 : Fin (s + 1)).2)),
      zint_eq_sum_nmarg x 0]
    exact Finset.sum_congr rfl fun j _ => hNg 0 j
  rw [hZ] at hZpos hdom hres hlt
  have hZR : (0 : ℝ) < (zint x : ℝ) := by exact_mod_cast hZpos
  -- the hypotheses of the mixing lemma
  set P : Fin (s + 1) → Fin n → ℝ := fun a j => (u a j : ℝ) / ((n - 1 : ℕ) : ℝ) with hP
  set zz : Fin (s + 1) → Fin n → ℝ := fun a j => (w a j : ℝ) with hzz
  have hwpos : ∀ a j, 0 < w a j := by
    intro a j
    have ha : (a : ℕ) < z.length := by rw [hzl]; exact a.2
    have hrow := getD_mem_of_lt z [] a ha
    have hj : (j : ℕ) < (z.getD a []).length := by rw [hzs _ hrow]; exact j.2
    exact hzp _ hrow _ (getD_mem_of_lt _ 0 j hj)
  have hP0 : ∀ a j, 0 ≤ P a j := fun a j => div_nonneg (Nat.cast_nonneg _) hkR.le
  have hProw : ∀ a, ∑ j, P a j = 1 := fun a => by
    simp only [hP, hu]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.1 (ρ a), div_self hkR.ne']
  have hcsum := sel_col_le U ρ hU hρ
  have hPcol : ∀ j, ∑ a, P a j ≤ 1 := fun j => by
    simp only [hP, hu]
    rw [← Finset.sum_div, ← Nat.cast_sum, div_le_one hkR]
    exact_mod_cast hcsum j
  have hzpos : ∀ a j, 0 < zz a j := fun a j => by
    simp only [hzz]; exact_mod_cast hwpos a j
  have hPc : ∀ a j, P a j = 0 ∨ 1 / ((n - 1 : ℕ) : ℝ) ≤ P a j := by
    intro a j
    rcases Nat.eq_zero_or_pos (u a j) with h0 | h1
    · left; simp only [hP]; rw [h0]; simp
    · right
      simp only [hP]
      have : (1 : ℝ) ≤ (u a j : ℝ) := by exact_mod_cast h1
      gcongr
  have hQ : ∀ a j, tiltQ P zz a j = (nmarg x a j : ℝ) / (zint x : ℝ) :=
    fun a j => tiltQ_eq _ hkR u w a j
  have hTZ : tiltZ P zz = (zint x : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (s + 1) := tiltZ_eq _ u w
  have hTZpos : 0 < tiltZ P zz := by rw [hTZ]; positivity
  have hdomR : ∀ a j, (9999 / 10000 : ℝ) * tiltQ P zz a j ≤ P a j := by
    intro a j
    have h1 := leScaled2_getD _ _ _ _ hdom a j
    rw [hNg a j, hB.2 a j] at h1
    have h2 : (9999 : ℝ) * ((n - 1 : ℕ) : ℝ) * (nmarg x a j : ℝ)
        ≤ 10000 * (zint x : ℝ) * (U (ρ a) j : ℝ) := by exact_mod_cast h1
    rw [hQ a j]
    simp only [hP, hu]
    rw [mul_div_assoc', div_le_div_iff₀ hZR hkR]
    linarith
  have hresR : ∀ j, (9999 / 10000 : ℝ) * (1 - ∑ a, tiltQ P zz a j) ≤ 1 - ∑ a, P a j := by
    intro j
    have h1 := resOK_getD _ _ _ _ hres j
    rw [colSums_getD n B hBs (s + 1) hBl j, colSums_getD n _ hNs (s + 1) hNl j] at h1
    have e1 : ∑ a : Fin (s + 1), toFn B (s + 1) n a j = ∑ a, u a j :=
      Finset.sum_congr rfl fun a _ => hB.2 a j
    have e2 : ∑ a : Fin (s + 1), toFn (nint n (vmul2 B z)) (s + 1) n a j = ∑ a, nmarg x a j :=
      Finset.sum_congr rfl fun a _ => hNg a j
    rw [e1, e2] at h1
    have h2 : (9999 : ℝ) * ((n - 1 : ℕ) : ℝ) * (zint x : ℝ)
        ≤ 10000 * (zint x : ℝ) * (((n - 1 : ℕ) : ℝ) - ∑ a, (u a j : ℝ))
          + 9999 * ((n - 1 : ℕ) : ℝ) * ∑ a, (nmarg x a j : ℝ) := by
      have h3 : ((9999 * (n - 1) * zint x : ℕ) : ℝ)
          ≤ ((10000 * zint x * (n - 1 - ∑ a, u a j) + 9999 * (n - 1) * ∑ a, nmarg x a j : ℕ) : ℝ) :=
        by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_sub (hcsum j), Nat.cast_sum, Nat.cast_sum] at h3
      exact_mod_cast h3
    have e3 : ∑ a, tiltQ P zz a j = (∑ a, (nmarg x a j : ℝ)) / (zint x : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => hQ a j
    have e4 : ∑ a, P a j = (∑ a, (u a j : ℝ)) / ((n - 1 : ℕ) : ℝ) := by
      simp only [hP]
      rw [Finset.sum_div]
    rw [e3, e4]
    have e5 : (1 : ℝ) - (∑ a, (nmarg x a j : ℝ)) / (zint x : ℝ)
        = ((zint x : ℝ) - ∑ a, (nmarg x a j : ℝ)) / (zint x : ℝ) := by
      field_simp
    have e6 : (1 : ℝ) - (∑ a, (u a j : ℝ)) / ((n - 1 : ℕ) : ℝ)
        = (((n - 1 : ℕ) : ℝ) - ∑ a, (u a j : ℝ)) / ((n - 1 : ℕ) : ℝ) := by
      field_simp
    rw [e5, e6, mul_div_assoc', div_le_div_iff₀ hZR hkR]
    linarith
  obtain ⟨ν, hν0, hνinj, hνsum, hνm, hνE⟩ := hMix n (s + 1) P zz (9999 / 10000)
    (1 / ((n - 1 : ℕ) : ℝ)) hrn hP0 hProw hPcol hzpos (by norm_num) (by norm_num)
    (by positivity) hPc hTZpos hdomR hresR
  -- the logarithmic inequality
  have hsz : sumZip2 (fun t => logHiK 7 t) (nint n (vmul2 B z)) z
      = ∑ a : Fin (s + 1), ∑ j : Fin n, nmarg x a j * logHiK 7 (w a j) := by
    rw [sumZip2_eq_fin _ n _ _ hNs hzs (s + 1) hNl hzl]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [toFn_apply, hNg a j]
  rw [hsz, Nat.add_assoc] at hlt
  have hpe := tilt_entropy_bound (r := s + 1) (n := n) (n - 1) (zint x) hk1 hZpos (nmarg x) w
    hwpos
  have hEeq : (9999 / 10000 : ℝ) * (Real.log (tiltZ P zz)
        - ∑ a, ∑ j, tiltQ P zz a j * Real.log (zz a j))
      + (1 - 9999 / 10000) * (((s + 1 : ℕ) : ℝ) * Real.log (1 / ((n - 1 : ℕ) : ℝ)))
      = 9999 / 10000 * (Real.log ((zint x : ℝ) / ((n - 1 : ℕ) : ℝ) ^ (s + 1))
              - ∑ a, ∑ j, (nmarg x a j : ℝ) / (zint x : ℝ) * Real.log (w a j))
            + (1 - 9999 / 10000) * (((s + 1 : ℕ) : ℝ) * Real.log (1 / ((n - 1 : ℕ) : ℝ))) := by
    rw [hTZ]
    simp only [hQ]
    rfl
  rw [← hEeq] at hpe
  exact block_final hBlock hn hrn U ρ hU hρ B hB hBs ν hν0 hνinj hνsum hνm _ hνE
    (10000 * zint x) (by omega) _ _ hlt hpe

end Sec11
end Structural
end Minc24
