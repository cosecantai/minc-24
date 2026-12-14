/-
Section 9 of the paper, soundness of the checker: the numbers `E_{n,k}²`.
The coefficients `u_k = [z^k] (1 + (n-i) z)^i (1 - i z)^{n-i}` satisfy
`k u_k = -(k-1)(n-2i) u_{k-1} - (n+2-k) i (n-i) u_{k-2}`, and `normsL n` is the list of the
maxima over `1 ≤ i ≤ n/2` of `u_k² / (n i (n-i))^k`.
-/
import Minc24.Structural.Cells.Caps

open Polynomial

namespace Minc24
namespace Structural
namespace Cells

/-! ### The recurrence -/

theorem coeff_lin_pow (a : ℤ) (i j : ℕ) :
    ((1 + C a * X : ℤ[X]) ^ i).coeff j = (i.choose j : ℤ) * a ^ j := by
  have h : (1 + C a * X : ℤ[X]) ^ i = ((1 + X) ^ i).comp (C a * X) := by simp
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow]

/-- The polynomial `(1 + (n-i) z)^i (1 - i z)^{n-i}`. -/
noncomputable def twoPoly (n i : ℕ) : ℤ[X] :=
  (1 + C ((n : ℤ) - i) * X) ^ i * (1 + C (-(i : ℤ)) * X) ^ (n - i)

theorem twoCoef_eq_coeff (n i k : ℕ) : twoCoef n i k = (twoPoly n i).coeff k := by
  unfold twoPoly
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold twoCoef
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_lin_pow, coeff_lin_pow]

theorem lin_ode (A B : ℤ[X]) (hA : derivative A = 0) (hB : derivative B = 0) (p q : ℕ) :
    (1 + A * X) * (1 + B * X) * derivative ((1 + A * X) ^ (p + 1) * (1 + B * X) ^ (q + 1))
      = (((p : ℤ[X]) + 1) * A * (1 + B * X) + ((q : ℤ[X]) + 1) * B * (1 + A * X))
          * ((1 + A * X) ^ (p + 1) * (1 + B * X) ^ (q + 1)) := by
  have da : derivative (1 + A * X) = A := by
    rw [derivative_add, derivative_one, derivative_mul, hA, derivative_X]; ring
  have db : derivative (1 + B * X) = B := by
    rw [derivative_add, derivative_one, derivative_mul, hB, derivative_X]; ring
  rw [derivative_mul, derivative_pow, derivative_pow, da, db]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

theorem twoPoly_ode (n i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) :
    (1 + C ((n : ℤ) - i) * X) * (1 + C (-(i : ℤ)) * X) * derivative (twoPoly n i)
      = C (-((n : ℤ) * ((i : ℤ) * ((n : ℤ) - i)))) * (X * twoPoly n i) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m', hm⟩ : ∃ m', n - (i' + 1) = m' + 1 := ⟨n - (i' + 1) - 1, by omega⟩
  have hn : (n : ℤ) = (i' : ℤ) + 1 + ((m' : ℤ) + 1) := by
    have : n = i' + 1 + (m' + 1) := by omega
    rw [this]; push_cast; ring
  unfold twoPoly
  rw [hm, lin_ode _ _ (by simp) (by simp), hn]
  have ha : (C ((i' : ℤ) + 1 + ((m' : ℤ) + 1) - ((i' + 1 : ℕ) : ℤ)) : ℤ[X]) = (m' : ℤ[X]) + 1 := by
    have : (i' : ℤ) + 1 + ((m' : ℤ) + 1) - ((i' + 1 : ℕ) : ℤ) = (m' : ℤ) + 1 := by push_cast; ring
    rw [this]; simp
  have hb : (C (-((i' + 1 : ℕ) : ℤ)) : ℤ[X]) = -((i' : ℤ[X]) + 1) := by simp
  have hc : (C (-(((i' : ℤ) + 1 + ((m' : ℤ) + 1)) * (((i' + 1 : ℕ) : ℤ)
      * ((i' : ℤ) + 1 + ((m' : ℤ) + 1) - ((i' + 1 : ℕ) : ℤ))))) : ℤ[X])
      = -(((i' : ℤ[X]) + 1 + ((m' : ℤ[X]) + 1)) * (((i' : ℤ[X]) + 1) * ((m' : ℤ[X]) + 1))) := by
    have : (i' : ℤ) + 1 + ((m' : ℤ) + 1) - ((i' + 1 : ℕ) : ℤ) = (m' : ℤ) + 1 := by push_cast; ring
    rw [this]; simp
  rw [ha, hb, hc]
  ring

theorem twoCoef_zero (n i : ℕ) : twoCoef n i 0 = 1 := by
  unfold twoCoef
  simp

theorem twoCoef_one (n i : ℕ) (hi : i ≤ n) : twoCoef n i 1 = 0 := by
  unfold twoCoef
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
    Nat.choose_one_right, pow_one, Nat.sub_self, one_mul]
  rw [Nat.cast_sub hi]
  ring

/-- The recurrence (in the form used by the computation). -/
theorem twoCoef_rec (n i j : ℕ) (hi1 : 1 ≤ i) (hin : i < n) :
    ((j : ℤ) + 2) * twoCoef n i (j + 2)
      = -((j : ℤ) + 1) * ((n : ℤ) - 2 * i) * twoCoef n i (j + 1)
        - ((n : ℤ) - j) * ((i : ℤ) * ((n : ℤ) - i)) * twoCoef n i j := by
  have h : ((1 + C ((n : ℤ) - i) * X) * (1 + C (-(i : ℤ)) * X) * derivative (twoPoly n i)).coeff (j + 1)
      = (C (-((n : ℤ) * ((i : ℤ) * ((n : ℤ) - i)))) * (X * twoPoly n i)).coeff (j + 1) := by
    rw [twoPoly_ode n i hi1 hin]
  have e : (1 + C ((n : ℤ) - i) * X) * (1 + C (-(i : ℤ)) * X) * derivative (twoPoly n i)
      = derivative (twoPoly n i) + C ((n : ℤ) - i + -(i : ℤ)) * (X * derivative (twoPoly n i))
        + C (((n : ℤ) - i) * -(i : ℤ)) * (X * (X * derivative (twoPoly n i))) := by
    simp only [C_add, C_mul]
    ring
  rw [e] at h
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative] at h
  have h2 : (X * derivative (twoPoly n i)).coeff j = (twoPoly n i).coeff j * (j : ℤ) := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  rw [h2] at h
  simp only [twoCoef_eq_coeff]
  push_cast at h
  have e2 : j + 1 + 1 = j + 2 := rfl
  rw [e2] at h
  linear_combination h

/-! ### One pass of the computation -/

/-- The fraction `u_k² / (n i (n-i))^k`. -/
def tcFrac (n i k : ℕ) : ℕ × ℕ := ((twoCoef n i k).natAbs ^ 2, (n * (i * (n - i))) ^ k)

theorem signed_div {A B k : ℕ} {t : ℤ} (hk : 0 < k) (h : (A : ℤ) - B = k * t) :
    (((A - B) / k : ℕ) : ℤ) - ((B - A) / k : ℕ) = t ∧ (A - B) / k + (B - A) / k = t.natAbs := by
  rcases le_total B A with hBA | hAB
  · have ht : 0 ≤ t := by
      have : (0 : ℤ) ≤ k * t := by rw [← h]; omega
      have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      exact nonneg_of_mul_nonneg_right this hk'
    obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht
    have h1 : A - B = k * t' := by
      have : ((A - B : ℕ) : ℤ) = ((k * t' : ℕ) : ℤ) := by
        rw [Nat.cast_sub hBA]; push_cast; exact h
      exact_mod_cast this
    have h2 : B - A = 0 := by omega
    rw [h1, h2, Nat.mul_div_cancel_left _ hk]
    simp
  · have ht : t ≤ 0 := by
      have : (k : ℤ) * t ≤ 0 := by rw [← h]; omega
      have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      exact nonpos_of_mul_nonpos_right this hk'
    obtain ⟨t', rfl⟩ : ∃ t' : ℕ, t = -(t' : ℤ) := ⟨t.natAbs, by omega⟩
    have h1 : B - A = k * t' := by
      have : ((B - A : ℕ) : ℤ) = ((k * t' : ℕ) : ℤ) := by
        rw [Nat.cast_sub hAB]; push_cast; linarith
      exact_mod_cast this
    have h2 : A - B = 0 := by omega
    rw [h1, h2, Nat.mul_div_cancel_left _ hk]
    simp

theorem eFold_eq (n i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) (h2i : 2 * i ≤ n) :
    ∀ (acc : List (ℕ × ℕ)) (k up un vp vn den : ℕ), 2 ≤ k → k + acc.length ≤ n + 1 →
      (up : ℤ) - un = twoCoef n i (k - 2) → (vp : ℤ) - vn = twoCoef n i (k - 1) →
      den = (n * (i * (n - i))) ^ (k - 1) →
      eFold n (n - 2 * i) (i * (n - i)) (n * (i * (n - i))) acc k up un vp vn den
        = List.zipWith maxFrac acc ((List.range acc.length).map fun j => tcFrac n i (k + j)) := by
  intro acc
  induction acc with
  | nil => intros; rfl
  | cons a as ih =>
    intro k up un vp vn den hk hlen hu hv hden
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [List.length_cons] at hlen
    have hrec := twoCoef_rec n i j hi1 hin
    simp only [Nat.add_sub_cancel] at hu
    have hv' : (vp : ℤ) - vn = twoCoef n i (j + 1) := hv
    have hAB : (((j + 2 - 1) * (n - 2 * i) * vn + (n + 2 - (j + 2)) * (i * (n - i)) * un : ℕ) : ℤ)
        - (((j + 2 - 1) * (n - 2 * i) * vp + (n + 2 - (j + 2)) * (i * (n - i)) * up : ℕ) : ℤ)
        = ((j + 2 : ℕ) : ℤ) * twoCoef n i (j + 2) := by
      have e1 : j + 2 - 1 = j + 1 := rfl
      have e2 : n + 2 - (j + 2) = n - j := by omega
      rw [e1, e2]
      push_cast
      rw [Nat.cast_sub (by omega : j ≤ n), Nat.cast_sub (by omega : 2 * i ≤ n),
        Nat.cast_sub (by omega : i ≤ n)]
      push_cast
      rw [hrec, ← hu, ← hv']
      ring
    obtain ⟨hw1, hw2⟩ := signed_div (by omega : 0 < j + 2) hAB
    rw [eFold]
    rw [ih (j + 2 + 1) vp vn _ _ _ (by omega) (by omega) hv hw1
      (by subst hden; exact (pow_succ _ _).symm),
      hw2, List.length_cons, List.range_succ_eq_map, List.map_cons, List.zipWith_cons_cons,
      List.map_map]
    congr 2
    · unfold tcFrac
      rw [hden, ← pow_succ]
      rfl
    · apply List.map_congr_left
      intro x _
      simp only [Function.comp]
      congr 1
      omega

/-! ### The list of the maxima -/

/-- `E_{n,k}²` as a fraction: the maximum over `1 ≤ i ≤ n/2` of `u_k² / (n i (n-i))^k`. -/
def eSpec (n k : ℕ) : ℕ × ℕ :=
  (List.range (n / 2)).foldl (fun a i => maxFrac a (tcFrac n (i + 1) k)) (0, 1)

theorem foldl_zipWith_rows {α β : Type*} (f : α → α → α) (F : β → ℕ → α) (m : ℕ) :
    ∀ (L : List β) (g : ℕ → α),
      L.foldl (fun acc i => List.zipWith f acc ((List.range m).map (F i))) ((List.range m).map g)
        = (List.range m).map fun j => L.foldl (fun a i => f a (F i j)) (g j) := by
  intro L
  induction L with
  | nil => intro g; rfl
  | cons i L ih =>
    intro g
    rw [List.foldl_cons, List.zipWith_map, List.zipWith_self, ih]
    rfl

theorem normsL_eq (n : ℕ) : normsL n = (List.range (n - 1)).map fun j => eSpec n (j + 2) := by
  unfold normsL
  have h0 : List.replicate (n - 1) ((0, 1) : ℕ × ℕ) = (List.range (n - 1)).map fun _ => (0, 1) := by
    rw [List.map_const', List.length_range]
  rw [h0]
  have key : ∀ (L : List ℕ) (g : ℕ → ℕ × ℕ), (∀ i ∈ L, i + 1 ≤ n / 2) →
      L.foldl (fun acc i => eFold n (n - 2 * (i + 1)) ((i + 1) * (n - (i + 1)))
          (n * ((i + 1) * (n - (i + 1)))) acc 2 1 0 0 0 (n * ((i + 1) * (n - (i + 1)))))
        ((List.range (n - 1)).map g)
      = L.foldl (fun acc i => List.zipWith maxFrac acc
          ((List.range (n - 1)).map fun j => tcFrac n (i + 1) (j + 2))) ((List.range (n - 1)).map g) := by
    intro L
    induction L with
    | nil => intros; rfl
    | cons i L ih =>
      intro g hL
      have hi : i + 1 ≤ n / 2 := hL i (by simp)
      have h2i : 2 * (i + 1) ≤ n := by omega
      rw [List.foldl_cons, List.foldl_cons]
      have h1 := eFold_eq n (i + 1) (by omega) (by omega) h2i ((List.range (n - 1)).map g)
        2 1 0 0 0 (n * ((i + 1) * (n - (i + 1)))) le_rfl
        (by rw [List.length_map, List.length_range]; omega)
        (by simp [twoCoef_zero]) (by simp [twoCoef_one n (i + 1) (by omega)]) (by simp)
      rw [h1, List.length_map, List.length_range, List.zipWith_map, List.zipWith_self]
      have h3 := ih (fun j => maxFrac (g j) (tcFrac n (i + 1) (2 + j)))
        (fun x hx => hL x (by simp [hx]))
      rw [List.zipWith_map, List.zipWith_self]
      have e : (fun j => maxFrac (g j) (tcFrac n (i + 1) (j + 2)))
          = (fun j => maxFrac (g j) (tcFrac n (i + 1) (2 + j))) := by
        funext j; rw [Nat.add_comm j 2]
      rw [e]
      exact h3
  rw [key _ _ (fun i hi => by have := List.mem_range.mp hi; omega),
    foldl_zipWith_rows maxFrac (fun i j => tcFrac n (i + 1) (j + 2))]
  rfl

theorem eFrac_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) : eFrac n k = eSpec n k := by
  unfold eFrac
  rw [normsL_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  omega

/-! ### Properties of the maxima -/

theorem maxFrac_spec (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, 0 < q.2) :
    ∀ a : ℕ × ℕ, 0 < a.2 →
      0 < (L.foldl maxFrac a).2 ∧ a.1 * (L.foldl maxFrac a).2 ≤ (L.foldl maxFrac a).1 * a.2 ∧
        ∀ q ∈ L, q.1 * (L.foldl maxFrac a).2 ≤ (L.foldl maxFrac a).1 * q.2 := by
  induction L with
  | nil => intro a ha; exact ⟨ha, le_rfl, by simp⟩
  | cons q L ih =>
    intro a ha
    have hq : 0 < q.2 := hL q (by simp)
    have hm : 0 < (maxFrac a q).2 := by
      unfold maxFrac; split_ifs <;> assumption
    have h1 : a.1 * (maxFrac a q).2 ≤ (maxFrac a q).1 * a.2 := by
      unfold maxFrac; split_ifs with h
      · exact h.le
      · exact le_rfl
    have h2 : q.1 * (maxFrac a q).2 ≤ (maxFrac a q).1 * q.2 := by
      unfold maxFrac; split_ifs with h
      · exact le_rfl
      · exact Nat.le_of_not_lt h
    obtain ⟨r1, r2, r3⟩ := ih (fun x hx => hL x (by simp [hx])) (maxFrac a q) hm
    rw [List.foldl_cons]
    set R := L.foldl maxFrac (maxFrac a q) with hR
    have trans : ∀ p : ℕ × ℕ, p.1 * (maxFrac a q).2 ≤ (maxFrac a q).1 * p.2 →
        p.1 * R.2 ≤ R.1 * p.2 := by
      intro p hp
      have : p.1 * R.2 * (maxFrac a q).2 ≤ R.1 * p.2 * (maxFrac a q).2 := by
        calc p.1 * R.2 * (maxFrac a q).2 = p.1 * (maxFrac a q).2 * R.2 := by ring
          _ ≤ (maxFrac a q).1 * p.2 * R.2 := Nat.mul_le_mul_right _ hp
          _ = (maxFrac a q).1 * R.2 * p.2 := by ring
          _ ≤ R.1 * (maxFrac a q).2 * p.2 := Nat.mul_le_mul_right _ r2
          _ = R.1 * p.2 * (maxFrac a q).2 := by ring
      exact Nat.le_of_mul_le_mul_right this hm
    refine ⟨r1, trans a h1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact trans p h2
    · exact r3 p hp

theorem eSpec_spec (n k : ℕ) :
    0 < (eSpec n k).2 ∧ ∀ i, 1 ≤ i → 2 * i ≤ n →
      (twoCoef n i k).natAbs ^ 2 * (eSpec n k).2 ≤ (eSpec n k).1 * (n * (i * (n - i))) ^ k := by
  have e : eSpec n k = ((List.range (n / 2)).map fun i => tcFrac n (i + 1) k).foldl maxFrac (0, 1) := by
    unfold eSpec
    rw [List.foldl_map]
  have hL : ∀ q ∈ (List.range (n / 2)).map fun i => tcFrac n (i + 1) k, 0 < q.2 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have := List.mem_range.mp hi
    unfold tcFrac
    have h1 : 0 < n - (i + 1) := by omega
    have h2 : 0 < n := by omega
    simp only
    positivity
  obtain ⟨h1, -, h3⟩ := maxFrac_spec _ hL (0, 1) (by norm_num)
  rw [← e] at h1 h3
  refine ⟨h1, ?_⟩
  intro i hi1 hi2
  have := h3 (tcFrac n i k) (List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), by
    congr 1; omega⟩)
  exact this

/-- `E_{n,k}` is bounded by the square root of the fraction computed by the checker. -/
theorem centered_bound (htv : TwoValueStatement) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    CenteredBound n k (Real.sqrt (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ))) := by
  intro x hx0 hx1
  obtain ⟨i, hi1, hi2, hi⟩ := htv n k x hk2 hkn hx0 hx1
  obtain ⟨hpos, hmax⟩ := eSpec_spec n k
  apply Real.abs_le_sqrt
  refine hi.trans ?_
  have hD : (0 : ℝ) < ((eSpec n k).2 : ℝ) := by exact_mod_cast hpos
  have hni : (0 : ℝ) < (n : ℝ) * i * ((n : ℝ) - i) := by
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have h2 : 2 * (i : ℝ) ≤ n := by exact_mod_cast hi2
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < (n : ℝ) - i := by linarith
    positivity
  rw [div_le_div_iff₀ (by positivity) hD]
  have h := hmax i hi1 hi2
  have hR : (((twoCoef n i k).natAbs ^ 2 * (eSpec n k).2 : ℕ) : ℝ)
      ≤ (((eSpec n k).1 * (n * (i * (n - i))) ^ k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hR
  rw [Nat.cast_sub (by omega : i ≤ n)] at hR
  have e1 : ((twoCoef n i k).natAbs : ℝ) ^ 2 = (twoCoef n i k : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [e1] at hR
  have e2 : (n : ℝ) * i * ((n : ℝ) - i) = (n : ℝ) * ((i : ℝ) * ((n : ℝ) - i)) := by ring
  rw [e2]
  exact hR

end Cells
end Structural
end Minc24
