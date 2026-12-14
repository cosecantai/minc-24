/-
Lemma 6.5, first claim: the bound `e_k(y)² ≤ (n/(n-k))^(n-k) / k^k` for centered unit vectors,
by the arithmetic-geometric mean inequality and the discrete form of Cauchy's coefficient
estimate (roots of unity filter).
-/
import Minc24.Structural.Defs

open Finset

namespace Minc24
namespace Structural
namespace Envelope

/-! ## The arithmetic-geometric mean inequality -/

theorem prod_le_mean_pow {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ((∑ i, a i) / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ) (fun _ : Fin n => (1 : ℝ) / n) a
    (fun i _ => by positivity) (by simp; field_simp) (fun i _ => ha i)
  have h0 : 0 ≤ ∏ i, a i ^ ((1 : ℝ) / n) :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (ha i) _)
  have h2 := pow_le_pow_left₀ h0 h n
  have h3 : (∏ i, a i ^ ((1 : ℝ) / n)) ^ n = ∏ i, a i := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ha i), one_div, inv_mul_cancel₀ hn'.ne',
      Real.rpow_one]
  rw [h3] at h2
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## Roots of unity filter -/

theorem root_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (d : ℕ) :
    ∑ m ∈ range N, (ζ ^ d) ^ m = if N ∣ d then (N : ℂ) else 0 := by
  split_ifs with h
  · have : ζ ^ d = 1 := (hζ.pow_eq_one_iff_dvd d).2 h
    simp [this]
  · have h1 : ζ ^ d ≠ 1 := fun e => h ((hζ.pow_eq_one_iff_dvd d).1 e)
    rw [geom_sum_eq h1]
    have : (ζ ^ d) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [this]
    simp

theorem filter_identity {n : ℕ} (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (t : ℝ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (n + 1)) :
    ∑ m ∈ range (n + 1), ζ ^ (m * (n + 1 - k)) * ∏ j, (1 + ((t : ℂ) * ζ ^ m) * (x j : ℂ))
      = ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * ((esym k x : ℝ) : ℂ) := by
  simp_rw [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ S ∈ (univ : Finset (Fin n)).powerset,
      ∑ m ∈ range (n + 1), ζ ^ (m * (n + 1 - k)) * ∏ j ∈ S, ((t : ℂ) * ζ ^ m) * (x j : ℂ)
        = if S.card = k then ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * ∏ j ∈ S, (x j : ℂ) else 0 := by
    intro S _
    have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hm : ∀ m, ζ ^ (m * (n + 1 - k)) * ∏ j ∈ S, ((t : ℂ) * ζ ^ m) * (x j : ℂ)
        = ((t : ℂ) ^ S.card * ∏ j ∈ S, (x j : ℂ)) * (ζ ^ (n + 1 - k + S.card)) ^ m := by
      intro m
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [hm, ← Finset.mul_sum, root_sum hζ]
    have hdvd : (n + 1 ∣ n + 1 - k + S.card) ↔ S.card = k := by
      constructor
      · rintro ⟨c, hc⟩
        have hc1 : c = 1 := by
          rcases c with _ | _ | c
          · omega
          · rfl
          · exfalso
            have : (n + 1) * (c + 1 + 1) = (n + 1) * c + 2 * (n + 1) := by ring
            omega
        subst hc1
        omega
      · intro h
        rw [h]
        exact ⟨1, by omega⟩
    simp only [hdvd]
    split_ifs with hc
    · rw [hc]
      ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  unfold esym
  push_cast
  rw [Finset.mul_sum]

/-! ## The product on a circle -/

theorem norm_prod_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (h0 : ∑ j, x j = 0)
    (h1 : ∑ j, x j ^ 2 = 1) (z : ℂ) :
    ‖∏ j, (1 + z * (x j : ℂ))‖ ^ 2 ≤ (1 + ‖z‖ ^ 2 / n) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_prod, ← Finset.prod_pow]
  have h : ∀ j, ‖1 + z * (x j : ℂ)‖ ^ 2 = 1 + 2 * z.re * x j + ‖z‖ ^ 2 * x j ^ 2 := by
    intro j
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    ring
  refine (prod_le_mean_pow hn _ (fun j => by positivity)).trans (le_of_eq ?_)
  congr 1
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1]
  simp
  field_simp

/-- Cauchy's estimate for the coefficient `e_k(x)` of `∏ (1 + z x_j)` on the circle `|z| = t`. -/
theorem esym_mul_pow_le {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ)
    (h0 : ∑ j, x j = 0) (h1 : ∑ j, x j ^ 2 = 1) (t : ℝ) (ht : 0 ≤ t) :
    |esym k x| * t ^ k ≤ Real.sqrt ((1 + t ^ 2 / n) ^ n) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))) (n + 1) :=
    Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  generalize Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) = ζ at hζ
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have key := filter_identity k hk x t hζ
  have hb : ∀ m ∈ range (n + 1),
      ‖ζ ^ (m * (n + 1 - k)) * ∏ j, (1 + ((t : ℂ) * ζ ^ m) * (x j : ℂ))‖
        ≤ Real.sqrt ((1 + t ^ 2 / n) ^ n) := by
    intro m _
    rw [norm_mul, norm_pow, hnorm, one_pow, one_mul]
    apply Real.le_sqrt_of_sq_le
    have := norm_prod_le hn x h0 h1 ((t : ℂ) * ζ ^ m)
    rwa [norm_mul, norm_pow, hnorm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs] at this
  have h2 := norm_sum_le_of_le (range (n + 1)) hb
  rw [key] at h2
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_nonneg ht] at h2
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h3 : ((n + 1 : ℕ) : ℝ) * (|esym k x| * t ^ k)
      ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt ((1 + t ^ 2 / n) ^ n) := by
    calc ((n + 1 : ℕ) : ℝ) * (|esym k x| * t ^ k) = ((n + 1 : ℕ) : ℝ) * t ^ k * |esym k x| := by
          ring
      _ ≤ _ := h2
  exact le_of_mul_le_mul_left h3 hpos

theorem esym_sq_mul_pow_le {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ)
    (h0 : ∑ j, x j = 0) (h1 : ∑ j, x j ^ 2 = 1) (u : ℝ) (hu : 0 ≤ u) :
    esym k x ^ 2 * u ^ k ≤ (1 + u / n) ^ n := by
  have h := esym_mul_pow_le hn k hk x h0 h1 (Real.sqrt u) (Real.sqrt_nonneg u)
  rw [Real.sq_sqrt hu] at h
  have hpos : (0 : ℝ) ≤ (1 + u / n) ^ n := by positivity
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt hpos] at h2
  calc esym k x ^ 2 * u ^ k = (|esym k x| * Real.sqrt u ^ k) ^ 2 := by
        rw [mul_pow, sq_abs, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hu]
    _ ≤ _ := h2

/-! ## The bound -/

/-- `e^Δ = (n/(n-k))^(n-k)` (which is `1` if `k = n`). -/
noncomputable def Dexp (n k : ℕ) : ℝ := ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k)

/-- The square of the bound for `e_k` on centered unit vectors: `e^Δ / k^k`. -/
noncomputable def Ebd (n k : ℕ) : ℝ := Dexp n k / (k : ℝ) ^ k

theorem Dexp_self (n : ℕ) : Dexp n n = 1 := by simp [Dexp]

theorem Dexp_pos {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : 0 < Dexp n k := by
  unfold Dexp
  rcases hk.eq_or_lt with rfl | hlt
  · simp
  · have : 0 < n - k := by omega
    positivity

theorem esym_sq_le {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (x : Fin n → ℝ)
    (h0 : ∑ j, x j = 0) (h1 : ∑ j, x j ^ 2 = 1) : esym k x ^ 2 ≤ Ebd n k := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  rcases hk.eq_or_lt with rfl | hlt
  · -- `k = n`: the product of the coordinates
    have he : esym k x = ∏ j, x j := by
      unfold esym
      have : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
        have := Finset.powersetCard_self (Finset.univ : Finset (Fin k))
        simpa using this
      rw [this, Finset.sum_singleton]
    rw [he, ← Finset.prod_pow]
    refine (prod_le_mean_pow hn _ (fun j => sq_nonneg _)).trans (le_of_eq ?_)
    rw [h1, Ebd, Dexp_self, div_pow, one_pow]
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have hm : 0 < m := by omega
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h := esym_sq_mul_pow_le hn k hk x h0 h1 (((k + m : ℕ) : ℝ) * k / m) (by positivity)
    have e1 : 1 + ((k + m : ℕ) : ℝ) * k / m / ((k + m : ℕ) : ℝ) = ((k + m : ℕ) : ℝ) / m := by
      push_cast
      field_simp
      ring
    rw [e1] at h
    have e2 : Ebd (k + m) k = (((k + m : ℕ) : ℝ) / m) ^ m / (k : ℝ) ^ k := by
      simp [Ebd, Dexp]
    rw [e2, le_div_iff₀ (by positivity)]
    have hq : (0 : ℝ) < (((k + m : ℕ) : ℝ) / m) ^ k := by positivity
    rw [← mul_le_mul_iff_left₀ hq]
    calc esym k x ^ 2 * (k : ℝ) ^ k * (((k + m : ℕ) : ℝ) / m) ^ k
        = esym k x ^ 2 * (((k + m : ℕ) : ℝ) * k / m) ^ k := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          ring
      _ ≤ (((k + m : ℕ) : ℝ) / m) ^ (k + m) := h
      _ = _ := by rw [pow_add]; ring

theorem Dexp_le_exp {n k : ℕ} (hk : k ≤ n) : Dexp n k ≤ Real.exp k := by
  rcases hk.eq_or_lt with rfl | hlt
  · rw [Dexp_self]
    exact Real.one_le_exp (by positivity)
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have hm : 0 < m := by omega
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e : Dexp (k + m) k = (((k + m : ℕ) : ℝ) / m) ^ m := by simp [Dexp]
    rw [e]
    have h1 : ((k + m : ℕ) : ℝ) / m ≤ Real.exp ((k : ℝ) / m) := by
      have := Real.add_one_le_exp ((k : ℝ) / m)
      refine le_trans (le_of_eq ?_) this
      push_cast
      field_simp
    calc (((k + m : ℕ) : ℝ) / m) ^ m ≤ Real.exp ((k : ℝ) / m) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp k := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp

theorem Ebd_le {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) : Ebd n k ≤ (Real.exp 1 / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
  rw [Ebd, div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Dexp_le_exp hk).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, mul_one]

theorem Ebd_nonneg {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : 0 ≤ Ebd n k := by
  have := Dexp_pos hn hk
  unfold Ebd
  positivity

/-- The sharper form of the first claim of Lemma 6.5. -/
theorem centeredBound_Ebd {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    CenteredBound n k (Real.sqrt (Ebd n k)) := fun x h0 h1 =>
  Real.abs_le_sqrt (esym_sq_le hk1 hk x h0 h1)

end Envelope
end Structural
end Minc24
