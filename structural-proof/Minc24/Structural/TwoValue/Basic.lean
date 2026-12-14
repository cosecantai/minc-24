/-
Lemma 6.2 (`lem:twovalues`), auxiliary results: a maximizer of `± e_k` on the centered unit
vectors can be chosen with at most two distinct coordinates, and the value of `e_k²` at such a
vector.

The perturbation of the paper (`p ± η g` with `p = g h`) is carried out with `h` the cubic factor
of three pairwise distinct coordinates, and the secondary potential is `e_3²`.
-/
import Minc24.Structural.Defs

open Finset Polynomial

namespace Minc24
namespace Structural
namespace TwoValue

/-! ## Perturbing a cubic with three distinct real roots -/

/-- If `a, b, c` are pairwise distinct reals there is `η > 0` such that both `e₃ + η` and
`e₃ - η` are values of `e₃` at real triples with the same `e₁` and `e₂`. -/
theorem cubic_perturb (a b c : ℝ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ η : ℝ, 0 < η ∧ ∀ σ : ℝ, (σ = η ∨ σ = -η) → ∃ a' b' c' : ℝ,
      a' + b' + c' = a + b + c ∧ a' * b' + a' * c' + b' * c' = a * b + a * c + b * c ∧
      a' * b' * c' = a * b * c + σ := by
  set D : ℝ → ℝ :=
    fun t => (a + b + c - t) ^ 2 - 4 * (a * b + a * c + b * c - t * (a + b + c - t)) with hD
  set h : ℝ → ℝ := fun t => (t - a) * (t - b) * (t - c) with hh
  have hDc : Continuous D := by fun_prop
  have hhc : Continuous h := by fun_prop
  have hDa : 0 < D a := by
    have h1 : D a = (b - c) ^ 2 := by simp only [hD]; ring
    rw [h1]; have := sub_ne_zero.mpr hbc; positivity
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ t, |t - a| < δ → 0 < D t := by
    have h1 := (hDc.continuousAt (x := a)).eventually (lt_mem_nhds hDa)
    rw [Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, h2⟩ := h1
    exact ⟨δ, hδ, fun t ht => h2 (by rwa [Real.dist_eq])⟩
  have hab' : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hac' : 0 < |a - c| := abs_pos.mpr (sub_ne_zero.mpr hac)
  set s := min (δ / 2) (min (|a - b| / 2) (|a - c| / 2)) with hs
  have hs0 : 0 < s := by
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsb : s < |a - b| :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hsc : s < |a - c| :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hsb2 : s ^ 2 < (a - b) ^ 2 := by
    rw [← sq_abs (a - b)]; exact pow_lt_pow_left₀ hsb hs0.le (by norm_num)
  have hsc2 : s ^ 2 < (a - c) ^ 2 := by
    rw [← sq_abs (a - c)]; exact pow_lt_pow_left₀ hsc hs0.le (by norm_num)
  have hprod : h (a - s) * h (a + s) < 0 := by
    have h1 : h (a - s) * h (a + s)
        = -(s ^ 2 * (((a - b) ^ 2 - s ^ 2) * ((a - c) ^ 2 - s ^ 2))) := by
      simp only [hh]; ring
    rw [h1]
    have : 0 < s ^ 2 * (((a - b) ^ 2 - s ^ 2) * ((a - c) ^ 2 - s ^ 2)) :=
      mul_pos (pow_pos hs0 2) (mul_pos (by linarith) (by linarith))
    linarith
  have hm0 : h (a - s) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hp0 : h (a + s) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod; exact lt_irrefl _ hprod
  refine ⟨min |h (a - s)| |h (a + s)|, lt_min (abs_pos.mpr hm0) (abs_pos.mpr hp0), ?_⟩
  intro σ hσ
  have hσabs : |σ| ≤ |h (a - s)| ∧ |σ| ≤ |h (a + s)| := by
    have hpos : 0 ≤ min |h (a - s)| |h (a + s)| := le_min (abs_nonneg _) (abs_nonneg _)
    rcases hσ with rfl | rfl
    · rw [abs_of_nonneg hpos]; exact ⟨min_le_left _ _, min_le_right _ _⟩
    · rw [abs_neg, abs_of_nonneg hpos]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hmem : σ ∈ Set.uIcc (h (a - s)) (h (a + s)) := by
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have hpp : 0 < h (a + s) := by
        by_contra hcon
        have : 0 ≤ h (a - s) * h (a + s) := mul_nonneg_of_nonpos_of_nonpos hneg.le (not_lt.mp hcon)
        linarith
      left
      rw [abs_of_neg hneg, abs_of_pos hpp] at hσabs
      exact ⟨by linarith [neg_abs_le σ, hσabs.1], by linarith [le_abs_self σ, hσabs.2]⟩
    · have hpp : h (a + s) < 0 := by
        by_contra hcon
        have : 0 ≤ h (a - s) * h (a + s) := mul_nonneg hpos.le (not_lt.mp hcon)
        linarith
      right
      rw [abs_of_pos hpos, abs_of_neg hpp] at hσabs
      exact ⟨by linarith [neg_abs_le σ, hσabs.2], by linarith [le_abs_self σ, hσabs.1]⟩
  obtain ⟨t, ht, hht⟩ := intermediate_value_uIcc hhc.continuousOn hmem
  rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
  have hDt : 0 < D t := hδD t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDt.le
  refine ⟨t, ((a + b + c - t) + Real.sqrt (D t)) / 2, ((a + b + c - t) - Real.sqrt (D t)) / 2,
    by ring, ?_, ?_⟩
  · have e1 : t * (((a + b + c - t) + Real.sqrt (D t)) / 2)
        + t * (((a + b + c - t) - Real.sqrt (D t)) / 2)
        + ((a + b + c - t) + Real.sqrt (D t)) / 2 * (((a + b + c - t) - Real.sqrt (D t)) / 2)
        = t * (a + b + c - t) + ((a + b + c - t) ^ 2 - Real.sqrt (D t) ^ 2) / 4 := by ring
    rw [e1, hsq]; simp only [hD]; ring
  · have e1 : t * (((a + b + c - t) + Real.sqrt (D t)) / 2)
        * (((a + b + c - t) - Real.sqrt (D t)) / 2)
        = t * (((a + b + c - t) ^ 2 - Real.sqrt (D t) ^ 2) / 4) := by ring
    rw [e1, hsq, ← hht]; simp only [hD, hh]; ring

/-! ## The generating polynomial -/

/-- `∏_j (1 + x_j z)`. -/
noncomputable def gen {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ j, (1 + C (x j) * X)

theorem coeff_gen {n : ℕ} (x : Fin n → ℝ) (m : ℕ) : (gen x).coeff m = esym m x := by
  classical
  unfold gen esym
  rw [Finset.prod_one_add, finsetSum_coeff]
  have h1 : ∀ t : Finset (Fin n), (∏ i ∈ t, (C (x i) * X : ℝ[X])).coeff m
      = if t.card = m then ∏ i ∈ t, x i else 0 := by
    intro t
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [Finset.sum_congr rfl (fun t _ => h1 t), ← Finset.sum_filter, Finset.powersetCard_eq_filter]

@[to_additive]
theorem prod_three {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ j, f j = f a * f b * f c * ∏ j ∈ ((univ.erase a).erase b).erase c, f j := by
  rw [← Finset.mul_prod_erase univ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase (univ.erase a) f (a := b) (by simp [hab.symm]),
    ← Finset.mul_prod_erase ((univ.erase a).erase b) f (a := c) (by simp [hac.symm, hbc.symm])]
  simp only [mul_assoc]

/-! ## Perturbing three coordinates -/

/-- Replace the coordinates `a, b, c` of `x` by `a', b', c'`. -/
def pert {n : ℕ} (x : Fin n → ℝ) (a b c : Fin n) (a' b' c' : ℝ) : Fin n → ℝ :=
  fun j => if j = a then a' else if j = b then b' else if j = c then c' else x j

theorem pert_rest {n : ℕ} (x : Fin n → ℝ) (a b c : Fin n) (a' b' c' : ℝ) {j : Fin n}
    (hj : j ∈ ((univ.erase a).erase b).erase c) : pert x a b c a' b' c' j = x j := by
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
  simp [pert, hj.1, hj.2.1, hj.2.2]

theorem pert_a {n : ℕ} (x : Fin n → ℝ) (a b c : Fin n) (a' b' c' : ℝ) :
    pert x a b c a' b' c' a = a' := by simp [pert]

theorem pert_b {n : ℕ} (x : Fin n → ℝ) {a b : Fin n} (c : Fin n) (a' b' c' : ℝ) (hab : a ≠ b) :
    pert x a b c a' b' c' b = b' := by simp [pert, hab.symm]

theorem pert_c {n : ℕ} (x : Fin n → ℝ) {a b c : Fin n} (a' b' c' : ℝ) (hac : a ≠ c)
    (hbc : b ≠ c) : pert x a b c a' b' c' c = c' := by simp [pert, hac.symm, hbc.symm]

theorem cubic_expand (a b c : ℝ) :
    (1 + C a * X) * (1 + C b * X) * (1 + C c * X)
      = (1 + C (a + b + c) * X + C (a * b + a * c + b * c) * X ^ 2 + C (a * b * c) * X ^ 3 :
          ℝ[X]) := by
  simp only [map_add, map_mul]; ring

/-- Changing three coordinates with pairwise distinct indices, keeping their `e₁` and `e₂` and
adding `σ` to their `e₃`, keeps `∑ x` and `∑ x²` and adds `σ g_m` to `e_m`, with `g₃ = 1`. -/
theorem pert_spec {n : ℕ} (x : Fin n → ℝ) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ g : ℕ → ℝ, g 3 = 1 ∧ ∀ σ a' b' c' : ℝ, a' + b' + c' = x a + x b + x c →
      a' * b' + a' * c' + b' * c' = x a * x b + x a * x c + x b * x c →
      a' * b' * c' = x a * x b * x c + σ →
      ∑ j, pert x a b c a' b' c' j = ∑ j, x j ∧
      ∑ j, pert x a b c a' b' c' j ^ 2 = ∑ j, x j ^ 2 ∧
      ∀ m, esym m (pert x a b c a' b' c') = esym m x + σ * g m := by
  set G : ℝ[X] := ∏ j ∈ ((univ.erase a).erase b).erase c, (1 + C (x j) * X) with hG
  refine ⟨fun m => (X ^ 3 * G).coeff m, ?_, ?_⟩
  · show (X ^ 3 * G).coeff 3 = 1
    rw [coeff_X_pow_mul']
    simp [hG, coeff_zero_eq_eval_zero, eval_prod]
  · intro σ a' b' c' h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_three _ hab hac hbc, sum_three x hab hac hbc, pert_a, pert_b _ _ _ _ _ hab,
        pert_c _ _ _ _ hac hbc, h1]
      congr 1
      exact Finset.sum_congr rfl fun j hj => pert_rest x a b c a' b' c' hj
    · rw [sum_three _ hab hac hbc, sum_three (fun j => x j ^ 2) hab hac hbc, pert_a,
        pert_b _ _ _ _ _ hab, pert_c _ _ _ _ hac hbc]
      have e : a' ^ 2 + b' ^ 2 + c' ^ 2 = x a ^ 2 + x b ^ 2 + x c ^ 2 := by
        have e1 : a' ^ 2 + b' ^ 2 + c' ^ 2
            = (a' + b' + c') ^ 2 - 2 * (a' * b' + a' * c' + b' * c') := by ring
        rw [e1, h1, h2]; ring
      rw [e]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [pert_rest x a b c a' b' c' hj]
    · intro m
      have hgen : gen (pert x a b c a' b' c') = gen x + C σ * (X ^ 3 * G) := by
        unfold gen
        rw [prod_three _ hab hac hbc, prod_three (fun j => (1 + C (x j) * X : ℝ[X])) hab hac hbc,
          pert_a, pert_b _ _ _ _ _ hab, pert_c _ _ _ _ hac hbc, cubic_expand, cubic_expand, h1, h2,
          h3]
        have e : ∏ j ∈ ((univ.erase a).erase b).erase c, (1 + C (pert x a b c a' b' c' j) * X)
            = G :=
          Finset.prod_congr rfl fun j hj => by rw [pert_rest x a b c a' b' c' hj]
        rw [e, ← hG]
        simp only [map_add]
        ring
      rw [← coeff_gen, hgen, coeff_add, coeff_C_mul, coeff_gen]

/-! ## Compactness and the extremal vector -/

/-- The centered unit vectors. -/
def S (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ j, x j = 0 ∧ ∑ j, x j ^ 2 = 1}

theorem continuous_esym {n : ℕ} (m : ℕ) : Continuous (fun x : Fin n → ℝ => esym m x) := by
  unfold esym
  exact continuous_finsetSum _ fun T _ => continuous_finsetProd _ fun j _ => continuous_apply j

theorem isCompact_S (n : ℕ) : IsCompact (S n) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1))) ?_ ?_
  · have h1 : IsClosed {x : Fin n → ℝ | ∑ j, x j = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {x : Fin n → ℝ | ∑ j, x j ^ 2 = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · intro x hx j _
    have h1 : x j ^ 2 ≤ 1 := by
      rw [← hx.2]
      exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ j)
    exact ⟨by nlinarith, by nlinarith⟩

/-- For every `ε` there is a maximizer of `ε e_k` on the centered unit vectors that takes at most
two distinct values. -/
theorem exists_extremal (n k : ℕ) (ε : ℝ) (hne : (S n).Nonempty) :
    ∃ x0 ∈ S n, (∀ x ∈ S n, ε * esym k x ≤ ε * esym k x0) ∧
      ∀ a b c, x0 a ≠ x0 b → x0 a ≠ x0 c → x0 b ≠ x0 c → False := by
  have hf : Continuous (fun x : Fin n → ℝ => ε * esym k x) :=
    continuous_const.mul (continuous_esym k)
  obtain ⟨x1, hx1S, hx1⟩ := (isCompact_S n).exists_isMaxOn hne hf.continuousOn
  set S' : Set (Fin n → ℝ) := S n ∩ {x | ε * esym k x = ε * esym k x1} with hS'
  have hS'c : IsCompact S' := (isCompact_S n).inter_right (isClosed_eq hf continuous_const)
  have hS'ne : S'.Nonempty := ⟨x1, hx1S, rfl⟩
  have hΦ : Continuous (fun x : Fin n → ℝ => esym 3 x ^ 2) := (continuous_esym 3).pow 2
  obtain ⟨x0, hx0S', hx0⟩ := hS'c.exists_isMaxOn hS'ne hΦ.continuousOn
  have hx0eq : ε * esym k x0 = ε * esym k x1 := hx0S'.2
  have hmax : ∀ x ∈ S n, ε * esym k x ≤ ε * esym k x0 := by
    intro x hx; rw [hx0eq]; exact hx1 hx
  refine ⟨x0, hx0S'.1, hmax, ?_⟩
  intro a b c hab hac hbc
  have hab' : a ≠ b := fun h => hab (by rw [h])
  have hac' : a ≠ c := fun h => hac (by rw [h])
  have hbc' : b ≠ c := fun h => hbc (by rw [h])
  obtain ⟨η, hη, hηp⟩ := cubic_perturb (x0 a) (x0 b) (x0 c) hab hac hbc
  obtain ⟨g, hg3, hg⟩ := pert_spec x0 hab' hac' hbc'
  obtain ⟨a1, b1, c1, h11, h12, h13⟩ := hηp η (Or.inl rfl)
  obtain ⟨a2, b2, c2, h21, h22, h23⟩ := hηp (-η) (Or.inr rfl)
  obtain ⟨hs1, hq1, he1⟩ := hg η a1 b1 c1 h11 h12 h13
  obtain ⟨hs2, hq2, he2⟩ := hg (-η) a2 b2 c2 h21 h22 h23
  have hy1S : pert x0 a b c a1 b1 c1 ∈ S n := ⟨hs1.trans hx0S'.1.1, hq1.trans hx0S'.1.2⟩
  have hy2S : pert x0 a b c a2 b2 c2 ∈ S n := ⟨hs2.trans hx0S'.1.1, hq2.trans hx0S'.1.2⟩
  have hm1 := hmax _ hy1S
  have hm2 := hmax _ hy2S
  rw [he1 k] at hm1
  rw [he2 k] at hm2
  have hεg : ε * (η * g k) = 0 := by nlinarith
  have hy1S' : pert x0 a b c a1 b1 c1 ∈ S' :=
    ⟨hy1S, by
      show ε * esym k (pert x0 a b c a1 b1 c1) = ε * esym k x1
      rw [he1 k, ← hx0eq]; linarith⟩
  have hy2S' : pert x0 a b c a2 b2 c2 ∈ S' :=
    ⟨hy2S, by
      show ε * esym k (pert x0 a b c a2 b2 c2) = ε * esym k x1
      rw [he2 k, ← hx0eq]; linarith⟩
  have hΦ1 : esym 3 (pert x0 a b c a1 b1 c1) ^ 2 ≤ esym 3 x0 ^ 2 := hx0 hy1S'
  have hΦ2 : esym 3 (pert x0 a b c a2 b2 c2) ^ 2 ≤ esym 3 x0 ^ 2 := hx0 hy2S'
  rw [he1 3, hg3] at hΦ1
  rw [he2 3, hg3] at hΦ2
  nlinarith [mul_pos hη hη]

/-! ## Two-valued vectors -/

theorem coeff_one_add_C_mul_X_pow (α : ℝ) (i j : ℕ) :
    ((1 + C α * X : ℝ[X]) ^ i).coeff j = (i.choose j : ℝ) * α ^ j := by
  have h : (1 + C α * X : ℝ[X]) ^ i = ((1 + X) ^ i).comp (C α * X) := by simp
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow]

theorem twoCoef_cast (n i k : ℕ) :
    (twoCoef n i k : ℝ) = ∑ j ∈ Finset.range (k + 1),
      ((i.choose j : ℝ) * ((n : ℝ) - i) ^ j)
        * (((n - i).choose (k - j) : ℝ) * (-(i : ℝ)) ^ (k - j)) := by
  unfold twoCoef; push_cast; rfl

theorem two_val_core (n k i : ℕ) (hi : 1 ≤ i) (hin : i < n) (α β : ℝ)
    (h1 : (i : ℝ) * α + ((n : ℝ) - i) * β = 0)
    (h2 : (i : ℝ) * α ^ 2 + ((n : ℝ) - i) * β ^ 2 = 1) :
    (((1 + C α * X : ℝ[X]) ^ i * (1 + C β * X) ^ (n - i)).coeff k) ^ 2
      = (twoCoef n i k : ℝ) ^ 2 / ((n : ℝ) * i * ((n : ℝ) - i)) ^ k := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hni : (0 : ℝ) < (n : ℝ) - i := by
    have : (i : ℝ) < n := by exact_mod_cast hin
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set u : ℝ := -β / i with hu
  have hβ : β = -(i : ℝ) * u := by rw [hu]; field_simp
  have hα : α = ((n : ℝ) - i) * u := by
    have e : (i : ℝ) * α = (i : ℝ) * (((n : ℝ) - i) * u) := by rw [hβ] at h1; linarith
    exact mul_left_cancel₀ hi0.ne' e
  have hu2 : u ^ 2 * ((n : ℝ) * i * ((n : ℝ) - i)) = 1 := by
    rw [hα, hβ] at h2; linear_combination h2
  have hcoef : ((1 + C α * X : ℝ[X]) ^ i * (1 + C β * X) ^ (n - i)).coeff k
      = u ^ k * twoCoef n i k := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, twoCoef_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow, hα, hβ]
    have e : u ^ k = u ^ j * u ^ (k - j) := by rw [← pow_add]; congr 1; omega
    rw [e, mul_pow, mul_pow]; ring
  have hpow : (u ^ k) ^ 2 * ((n : ℝ) * i * ((n : ℝ) - i)) ^ k = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow, hu2, one_pow]
  rw [hcoef, mul_pow, eq_div_iff (by positivity)]
  linear_combination (twoCoef n i k : ℝ) ^ 2 * hpow

theorem two_val_aux (n k : ℕ) (x : Fin n → ℝ) (hx : x ∈ S n) (α β : ℝ) (hαβ : α ≠ β)
    (h : ∀ j, x j = α ∨ x j = β) (j0 j1 : Fin n) (h0 : x j0 = α) (h1 : x j1 = β) :
    1 ≤ (univ.filter fun j => x j = α).card ∧
    (univ.filter fun j => x j = α).card + (univ.filter fun j => x j = β).card = n ∧
    esym k x ^ 2 = (twoCoef n (univ.filter fun j => x j = α).card k : ℝ) ^ 2
      / ((n : ℝ) * (univ.filter fun j => x j = α).card
          * ((n : ℝ) - (univ.filter fun j => x j = α).card)) ^ k := by
  classical
  set I := univ.filter fun j => x j = α with hI
  have hJ : (univ.filter fun j => x j = β) = univ.filter fun j => ¬ x j = α := by
    refine Finset.filter_congr fun j _ => ?_
    constructor
    · intro hb ha; exact hαβ (ha.symm.trans hb)
    · intro ha; exact (h j).resolve_left ha
  have hcard : I.card + (univ.filter fun j => ¬ x j = α).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun j => x j = α)
    simpa using this
  have hi1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨j0, by simp [hI, h0]⟩
  have hJ1 : 1 ≤ (univ.filter fun j => ¬ x j = α).card :=
    Finset.card_pos.mpr ⟨j1, by simp [h1, hαβ.symm]⟩
  have hin : I.card < n := by omega
  have hJc : (univ.filter fun j => ¬ x j = α).card = n - I.card := by omega
  refine ⟨hi1, by rw [hJ]; exact hcard, ?_⟩
  have hJr : (((univ.filter fun j => ¬ x j = α).card : ℕ) : ℝ) = (n : ℝ) - I.card := by
    rw [hJc, Nat.cast_sub hin.le]
  have hgen : gen x = (1 + C α * X) ^ I.card * (1 + C β * X) ^ (n - I.card) := by
    unfold gen
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => x j = α), ← hJc]
    congr 1
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by
        rw [(h j).resolve_left (Finset.mem_filter.mp hj).2]
  have hs1 : (I.card : ℝ) * α + ((n : ℝ) - I.card) * β = 0 := by
    rw [← hx.1, ← Finset.sum_filter_add_sum_filter_not univ (fun j => x j = α), ← hJr]
    congr 1
    · rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    · rw [Finset.sum_congr rfl fun j hj => (h j).resolve_left (Finset.mem_filter.mp hj).2,
        Finset.sum_const, nsmul_eq_mul]
  have hs2 : (I.card : ℝ) * α ^ 2 + ((n : ℝ) - I.card) * β ^ 2 = 1 := by
    rw [← hx.2, ← Finset.sum_filter_add_sum_filter_not univ (fun j => x j = α), ← hJr]
    congr 1
    · rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
        nsmul_eq_mul]
    · rw [Finset.sum_congr rfl fun j hj => by
          rw [(h j).resolve_left (Finset.mem_filter.mp hj).2],
        Finset.sum_const, nsmul_eq_mul]
  rw [← coeff_gen, hgen]
  exact two_val_core n k I.card hi1 hin α β hs1 hs2

theorem two_val (n k : ℕ) (x : Fin n → ℝ) (hx : x ∈ S n)
    (h3 : ∀ a b c, x a ≠ x b → x a ≠ x c → x b ≠ x c → False) :
    ∃ i : ℕ, 1 ≤ i ∧ 2 * i ≤ n ∧
      esym k x ^ 2 = (twoCoef n i k : ℝ) ^ 2 / ((n : ℝ) * i * ((n : ℝ) - i)) ^ k := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := hx.2; simp at this
    · exact h
  let j0 : Fin n := ⟨0, hn⟩
  have hex : ∃ j1, x j1 ≠ x j0 := by
    by_contra hcon
    push Not at hcon
    have hs := hx.1
    rw [Finset.sum_congr rfl fun j _ => hcon j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    have h0 : x j0 = 0 := by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      exact (mul_eq_zero.mp hs).resolve_left this
    have hq := hx.2
    rw [Finset.sum_congr rfl fun j _ => by rw [hcon j, h0]] at hq
    simp at hq
  obtain ⟨j1, hj1⟩ := hex
  have h2 : ∀ j, x j = x j0 ∨ x j = x j1 := by
    intro j
    by_contra hcon
    push Not at hcon
    exact h3 j j0 j1 hcon.1 hcon.2 hj1.symm
  obtain ⟨ha1, ha2, ha3⟩ := two_val_aux n k x hx (x j0) (x j1) hj1.symm h2 j0 j1 rfl rfl
  obtain ⟨hb1, hb2, hb3⟩ := two_val_aux n k x hx (x j1) (x j0) hj1 (fun j => (h2 j).symm) j1 j0
    rfl rfl
  by_cases hle : 2 * (univ.filter fun j => x j = x j0).card ≤ n
  · exact ⟨_, ha1, hle, ha3⟩
  · exact ⟨_, hb1, by omega, hb3⟩

end TwoValue
end Structural
end Minc24
