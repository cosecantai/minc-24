/-
Capacity lower bound, part B: univariate polynomials.

* `gurvits` : the univariate Gurvits lemma (Lemma 3.3 of the paper);
* `coeff_one_ne_zero_of_roots` : a polynomial whose roots lie in the intersection of two closed
  half-planes (with independent normals), and with `P 0 ≠ 0`, `deg P ≥ 1`, has `P'(0) ≠ 0`;
* `vdw_succ` : `v_{k+1} = g(k+1) v_k`.
-/
import Minc24.Defs

open Polynomial

namespace Minc24.Cap

/-! ### Products of linear factors -/

theorem prodXaddC_coeff_zero {K : Type*} [CommSemiring K] (s : Multiset K) :
    (s.map fun b => X + C b).prod.coeff 0 = s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_coeff_zero, ih]; simp

theorem XaddC_mul_coeff_one {K : Type*} [CommSemiring K] (b : K) (q : K[X]) :
    ((X + C b) * q).coeff 1 = q.coeff 0 + b * q.coeff 1 := by
  rw [add_mul, coeff_add, coeff_C_mul]
  have := coeff_X_mul q 0
  rw [zero_add] at this
  rw [this]

theorem prodXaddC_coeff_one {K : Type*} [Field K] (s : Multiset K) (hs : ∀ b ∈ s, b ≠ 0) :
    (s.map fun b => X + C b).prod.coeff 1 = s.prod * (s.map fun b => b⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons b s ih =>
    have hb : b ≠ 0 := hs b (Multiset.mem_cons_self _ _)
    have ih' := ih fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [XaddC_mul_coeff_one, ih', prodXaddC_coeff_zero]
    field_simp

theorem prodXaddC_eval {K : Type*} [CommSemiring K] (s : Multiset K) (t : K) :
    (s.map fun b => X + C b).prod.eval t = (s.map fun b => t + b).prod := by
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun b _ => ?_
  simp

theorem prod_add_eq {K : Type*} [Field K] (s : Multiset K) (hs : ∀ b ∈ s, b ≠ 0) (t : K) :
    (s.map fun b => t + b).prod = s.prod * (s.map fun b => 1 + t * b⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb : b ≠ 0 := hs b (Multiset.mem_cons_self _ _)
    have ih' := ih fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [ih']
    field_simp
    ring

/-! ### The arithmetic-geometric mean inequality, padded -/

theorem mul_pow_le_pow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (k : ℕ) :
    x * y ^ k ≤ ((x + k * y) / (k + 1)) ^ (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have ha : -2 ≤ (x - y) / ((k + 1) * y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hy.le]
  have hB := one_add_mul_le_pow ha (k + 1)
  have e1 : 1 + ((k + 1 : ℕ) : ℝ) * ((x - y) / ((k + 1) * y)) = x / y := by
    push_cast; field_simp; ring
  have e2 : 1 + (x - y) / ((k + 1) * y) = ((x + k * y) / (k + 1)) / y := by
    field_simp; ring
  rw [e1, e2, div_pow, le_div_iff₀ (by positivity)] at hB
  calc x * y ^ k = x / y * y ^ (k + 1) := by field_simp; ring
    _ ≤ _ := hB

theorem amgm_multiset (s : Multiset ℝ) : ∀ m : ℕ, (∀ b ∈ s, 0 ≤ b) → s.card ≤ m →
    (s.map fun b => 1 + b).prod ≤ (1 + s.sum / m) ^ m := by
  induction s using Multiset.induction_on with
  | empty => intro m _ _; simp
  | cons b s ih =>
    intro m hs hcard
    have hb : 0 ≤ b := hs b (Multiset.mem_cons_self _ _)
    have hs' : ∀ c ∈ s, 0 ≤ c := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.card_cons] at hcard
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk : s.card ≤ k := by omega
    have ih' := ih k hs' hk
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have hsum : 0 ≤ s.sum := Multiset.sum_nonneg hs'
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have : s = 0 := Multiset.card_eq_zero.mp (by omega)
      subst this
      simp
    · have hkr : (0 : ℝ) < k := by exact_mod_cast hpos
      have hy : 0 < 1 + s.sum / k := by positivity
      have hprod : 0 ≤ (s.map fun b => 1 + b).prod :=
        Multiset.prod_nonneg fun c hc => by
          obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hc
          have := hs' d hd
          linarith
      calc (1 + b) * (s.map fun b => 1 + b).prod
          ≤ (1 + b) * (1 + s.sum / k) ^ k := by
            apply mul_le_mul_of_nonneg_left ih' (by linarith)
        _ ≤ (((1 + b) + k * (1 + s.sum / k)) / (k + 1)) ^ (k + 1) :=
            mul_pow_le_pow _ _ (by linarith) hy k
        _ = _ := by
            congr 1
            push_cast
            field_simp
            ring

/-! ### `gur` and `vdw` -/

theorem gur_succ (k : ℕ) : gur (k + 1) = ((k : ℝ) / (k + 1)) ^ k := by
  simp [gur]

theorem gur_nonneg (m : ℕ) : 0 ≤ gur m := by
  rcases m with _ | k
  · simp [gur]
  · rw [gur_succ]; positivity

theorem gur_le_one (m : ℕ) : gur m ≤ 1 := by
  rcases m with _ | k
  · simp [gur]
  · rw [gur_succ]
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]
    linarith

theorem vdw_zero : vdw 0 = 1 := by simp [vdw]

theorem vdw_pos (m : ℕ) : 0 < vdw m := by
  unfold vdw
  rcases m with _ | k
  · simp
  · positivity

theorem vdw_succ (k : ℕ) : vdw (k + 1) = gur (k + 1) * vdw k := by
  rw [gur_succ]
  unfold vdw
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0; simp
  · have hkr : (0 : ℝ) < k := by exact_mod_cast hpos
    rw [Nat.factorial_succ]
    push_cast
    rw [div_pow]
    field_simp
    ring

/-! ### The univariate Gurvits lemma -/

theorem gurvits_core (L : ℝ) (hL : 0 < L) (s : Multiset ℝ) (hs : ∀ b ∈ s, 0 ≤ b) (m : ℕ)
    (hm : 1 ≤ m) (hcard : s.card ≤ m) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (H : ∀ t : ℝ, 0 < t → Γ * t ≤ L * (s.map fun b => X + C b).prod.eval t) :
    gur m * Γ ≤ L * (s.map fun b => X + C b).prod.coeff 1 := by
  by_cases h0 : (0 : ℝ) ∈ s
  · -- a zero root: divide by `t` and let `t → 0`
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem h0
    simp only [Multiset.map_cons, Multiset.prod_cons] at H ⊢
    rw [XaddC_mul_coeff_one, zero_mul, add_zero]
    set q : ℝ[X] := (s'.map fun b => X + C b).prod with hq
    have H' : ∀ t : ℝ, 0 < t → Γ ≤ L * q.eval t := by
      intro t ht
      have := H t ht
      rw [eval_mul] at this
      simp only [map_zero, add_zero, eval_X] at this
      have h2 : Γ * t ≤ (L * q.eval t) * t := by linarith
      exact le_of_mul_le_mul_right h2 ht
    have hcont : Filter.Tendsto (fun t : ℝ => L * q.eval t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (L * q.eval 0)) := by
      have : Continuous fun t : ℝ => L * q.eval t := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hle : Γ ≤ L * q.eval 0 :=
      ge_of_tendsto hcont (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => H' t ht)
    rw [← coeff_zero_eq_eval_zero] at hle
    calc gur m * Γ ≤ 1 * Γ := mul_le_mul_of_nonneg_right (gur_le_one m) hΓ
      _ = Γ := one_mul _
      _ ≤ _ := hle
  · have hs0 : ∀ b ∈ s, b ≠ 0 := fun b hb h => h0 (h ▸ hb)
    have hspos : ∀ b ∈ s, 0 < b := fun b hb => lt_of_le_of_ne (hs b hb) (hs0 b hb).symm
    rw [prodXaddC_coeff_one s hs0]
    set σ := (s.map fun b => b⁻¹).sum with hσ
    have hσnn : 0 ≤ σ := Multiset.sum_nonneg fun c hc => by
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hc
      exact (inv_pos.mpr (hspos d hd)).le
    have hprodpos : 0 < s.prod := Multiset.prod_pos hspos
    set c0 := L * s.prod with hc0
    have hc0pos : 0 < c0 := by positivity
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have H' : ∀ t : ℝ, 0 < t → Γ * t ≤ c0 * (1 + t * σ / m) ^ m := by
      intro t ht
      have h1 := H t ht
      rw [prodXaddC_eval, prod_add_eq s hs0] at h1
      have h2 := amgm_multiset (s.map fun b => t * b⁻¹) m (fun c hc => by
        obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hc
        have := inv_pos.mpr (hspos d hd)
        positivity) (by rwa [Multiset.card_map])
      rw [Multiset.map_map] at h2
      have h3 : (s.map fun b => t * b⁻¹).sum = t * σ := by
        rw [hσ, Multiset.sum_map_mul_left]
      rw [h3] at h2
      calc Γ * t ≤ L * (s.prod * (s.map fun b => 1 + t * b⁻¹).prod) := h1
        _ = c0 * (s.map ((fun b => 1 + b) ∘ fun b => t * b⁻¹)).prod := by rw [hc0]; ring_nf; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc0pos.le
    have goal_eq : L * (s.prod * σ) = c0 * σ := by rw [hc0]; ring
    rw [goal_eq]
    rcases hσnn.eq_or_lt with hσ0 | hσpos
    · -- σ = 0
      rw [← hσ0, mul_zero]
      have hΓ0 : Γ ≤ 0 := by
        by_contra hcon
        push Not at hcon
        have := H' (c0 / Γ + 1) (by positivity)
        rw [← hσ0] at this
        simp only [mul_zero, zero_div, add_zero, one_pow, mul_one] at this
        have e : Γ * (c0 / Γ + 1) = c0 + Γ := by field_simp
        rw [e] at this
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (gur_nonneg m) hΓ0
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        rw [gur_succ]
        simp only [pow_zero, one_mul]
        by_contra hcon
        push Not at hcon
        have hd : 0 < Γ - c0 * σ := by linarith
        have := H' (c0 / (Γ - c0 * σ) + 1) (by positivity)
        simp only [zero_add, Nat.cast_one, div_one, pow_one] at this
        have e : (Γ - c0 * σ) * (c0 / (Γ - c0 * σ) + 1) = c0 + (Γ - c0 * σ) := by field_simp
        nlinarith
      · have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
        rw [gur_succ]
        have h := H' (((k : ℝ) + 1) / (k * σ)) (by positivity)
        have e1 : 1 + ((k : ℝ) + 1) / (k * σ) * σ / ((k + 1 : ℕ) : ℝ) = ((k : ℝ) + 1) / k := by
          push_cast; field_simp
        rw [e1] at h
        have hr : 0 < ((k : ℝ) / (k + 1)) ^ (k + 1) := by positivity
        have h2 := mul_le_mul_of_nonneg_left h hr.le
        have e2 : ((k : ℝ) / (k + 1)) ^ (k + 1) * (c0 * (((k : ℝ) + 1) / k) ^ (k + 1)) = c0 := by
          rw [mul_comm c0, ← mul_assoc, ← mul_pow]
          have : (k : ℝ) / (k + 1) * (((k : ℝ) + 1) / k) = 1 := by field_simp
          rw [this, one_pow, one_mul]
        rw [e2] at h2
        have e3 : ((k : ℝ) / (k + 1)) ^ (k + 1) * (Γ * (((k : ℝ) + 1) / (k * σ)))
            = ((k : ℝ) / (k + 1)) ^ k * Γ / σ := by
          rw [pow_succ]; field_simp
        rw [e3, div_le_iff₀ hσpos] at h2
        exact h2

/-- Lemma 3.3 (univariate form). A real polynomial of degree at most `m` with nonnegative
coefficients and only real nonpositive roots: passing to the coefficient of `t` keeps at
least the fraction `g(m)` of `inf_{t>0} p(t)/t`. -/
theorem gurvits (p : ℝ[X]) (m : ℕ) (hm : 1 ≤ m) (hdeg : p.natDegree ≤ m)
    (hcoef : ∀ k, 0 ≤ p.coeff k)
    (hroots : ∀ a : ℂ, (p.map Complex.ofRealHom).IsRoot a → a.im = 0 ∧ a.re ≤ 0)
    (Γ : ℝ) (hΓ : 0 ≤ Γ) (H : ∀ t : ℝ, 0 < t → Γ * t ≤ p.eval t) :
    gur m * Γ ≤ p.coeff 1 := by
  by_cases hp : p = 0
  · subst hp
    have := H 1 one_pos
    simp only [mul_one, eval_zero] at this
    have hΓ0 : Γ = 0 := le_antisymm this hΓ
    simp [hΓ0]
  set q : ℂ[X] := p.map Complex.ofRealHom with hq
  have hq0 : q ≠ 0 := by
    rw [hq]
    exact (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hp
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  set s : Multiset ℝ := q.roots.map fun a => -a.re with hs
  have hprod : (q.roots.map fun a => X - C a).prod
      = ((s.map fun b => X + C b).prod).map Complex.ofRealHom := by
    rw [Polynomial.map_multiset_prod, hs, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    have hroot := (mem_roots hq0).mp ha
    have him := (hroots a hroot).1
    have ha' : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    show X - C a = Polynomial.map Complex.ofRealHom (X + C (-a.re))
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_neg,
      Complex.ofRealHom_eq_coe, ← ha', map_neg, sub_eq_add_neg]
  have hlc : q.leadingCoeff = Complex.ofRealHom p.leadingCoeff := by
    rw [hq, leadingCoeff_map]
  have hpeq : p = C p.leadingCoeff * (s.map fun b => X + C b).prod := by
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
    rw [Polynomial.map_mul, Polynomial.map_C, ← hprod, ← hlc]
    exact hsplit
  have hLpos : 0 < p.leadingCoeff :=
    lt_of_le_of_ne (hcoef _) (leadingCoeff_ne_zero.mpr hp).symm
  have hsnn : ∀ b ∈ s, 0 ≤ b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    have hroot := (mem_roots hq0).mp ha
    have := (hroots a hroot).2
    linarith
  have hcard : s.card ≤ m := by
    rw [hs, Multiset.card_map]
    calc q.roots.card ≤ q.natDegree := card_roots' q
      _ = p.natDegree := by rw [hq, natDegree_map]
      _ ≤ m := hdeg
  have h := gurvits_core p.leadingCoeff hLpos s hsnn m hm hcard Γ hΓ (by
    intro t ht
    have := H t ht
    rw [hpeq, eval_mul, eval_C] at this
    exact this)
  calc gur m * Γ ≤ _ := h
    _ = p.coeff 1 := by
      conv_rhs => rw [hpeq]
      rw [coeff_C_mul]

/-! ### Roots in two half-planes -/

theorem coeff_one_ne_zero_of_roots (P : ℂ[X]) (h0 : P.eval 0 ≠ 0) (hdeg : 1 ≤ P.natDegree)
    (u1 u2 : ℂ) (hind : ∀ c : ℂ, (u1 * c).re = 0 → (u2 * c).re = 0 → c = 0)
    (hroots : ∀ a : ℂ, P.IsRoot a → (u1 * a).re ≤ 0 ∧ (u2 * a).re ≤ 0) : P.coeff 1 ≠ 0 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at h0
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hrne : ∀ a ∈ P.roots, a ≠ 0 := by
    rintro a ha rfl
    exact h0 ((mem_roots hP0).mp ha)
  set s : Multiset ℂ := P.roots.map fun a => -a with hs
  have hsne : ∀ b ∈ s, b ≠ 0 := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact neg_ne_zero.mpr (hrne a ha)
  have hprod : (P.roots.map fun a => X - C a).prod = (s.map fun b => X + C b).prod := by
    rw [hs, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [sub_eq_add_neg]
  intro hc
  rw [hsplit, hprod, coeff_C_mul, prodXaddC_coeff_one s hsne] at hc
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hsprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hsne 0 h rfl
  have hsum : (s.map fun b => b⁻¹).sum = 0 := by
    rcases mul_eq_zero.mp hc with h | h
    · exact absurd h hlc
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hsprod
      · exact h
  have hsum' : (P.roots.map fun a => a⁻¹).sum = 0 := by
    rw [hs, Multiset.map_map] at hsum
    have : (P.roots.map ((fun b => b⁻¹) ∘ fun a => -a)) = P.roots.map fun a => -a⁻¹ := by
      refine Multiset.map_congr rfl fun a _ => ?_
      simp [inv_neg]
    rw [this, Multiset.sum_map_neg, neg_eq_zero] at hsum
    exact hsum
  -- a root exists
  have hcard : 0 < P.roots.card := by
    rw [splits_iff_card_roots.mp (IsAlgClosed.splits P)]
    exact hdeg
  obtain ⟨a0, ha0⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha0
  -- the functionals
  have key : ∀ u : ℂ, (∀ a : ℂ, P.IsRoot a → (u * a).re ≤ 0) →
      (u * (starRingEnd ℂ) a0⁻¹).re = 0 := by
    intro u hu
    let φ : ℂ →+ ℝ := Complex.reAddGroupHom.comp
      ((AddMonoidHom.mulLeft u).comp (starRingEnd ℂ).toAddMonoidHom)
    have hφ : ∀ c, φ c = (u * (starRingEnd ℂ) c).re := fun c => rfl
    have hneg : ∀ a ∈ P.roots, φ a⁻¹ ≤ 0 := by
      intro a ha
      have hroot := (mem_roots hP0).mp ha
      rw [hφ, Complex.inv_def, map_mul, Complex.conj_conj, Complex.conj_ofReal, ← mul_assoc,
        Complex.re_mul_ofReal]
      exact mul_nonpos_of_nonpos_of_nonneg (hu a hroot)
        (inv_nonneg.mpr (Complex.normSq_nonneg a))
    have h1 : φ (P.roots.map fun a => a⁻¹).sum = 0 := by rw [hsum', map_zero]
    rw [map_multiset_sum, Multiset.map_map, ht, Multiset.map_cons, Multiset.sum_cons] at h1
    have h2 : (t.map (fun a => φ a⁻¹)).sum ≤ 0 := by
      have := Multiset.sum_map_le_sum_map (s := t) (fun a => φ a⁻¹) (fun _ => (0 : ℝ))
        (fun a ha => hneg a (by rw [ht]; exact Multiset.mem_cons_of_mem ha))
      simpa using this
    have h3 : φ a0⁻¹ ≤ 0 := hneg a0 ha0
    have h4 : φ a0⁻¹ = 0 := by
      simp only [Function.comp_apply] at h1
      linarith
    rw [hφ] at h4
    exact h4
  have k1 := key u1 fun a ha => (hroots a ha).1
  have k2 := key u2 fun a ha => (hroots a ha).2
  have := hind _ k1 k2
  rw [map_eq_zero, inv_eq_zero] at this
  exact hrne a0 ha0 this

end Minc24.Cap
