/-
Evaluation of the weighted sums over all `k`-tuples of rows by exponential generating functions:
`∑_i ∏_m γ_m(cnt i m) = k! [z^k] ∏_m egf(γ_m)`.
-/
import Minc24.Structural.Tail.Comb

open Finset PowerSeries

namespace Minc24
namespace Structural
namespace Tail

variable {n : ℕ}

/-- The exponential generating function of a sequence. -/
noncomputable def egf (u : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun h => u h / h.factorial

theorem coeff_egf (u : ℕ → ℝ) (h : ℕ) : coeff h (egf u) = u h / h.factorial := coeff_mk _ _

theorem constantCoeff_egf (u : ℕ → ℝ) : constantCoeff (egf u) = u 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf]
  simp

theorem derivative_egf (u : ℕ → ℝ) : d⁄dX (egf u) = egf (fun h => u (h + 1)) := by
  ext h
  rw [coeff_derivative, coeff_egf, coeff_egf, Nat.factorial_succ]
  push_cast
  field_simp

theorem derivative_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → PowerSeries ℝ) :
    d⁄dX (∏ m ∈ s, f m) = ∑ m ∈ s, d⁄dX (f m) * ∏ m' ∈ s.erase m, f m' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro m hm
      have hne : a ≠ m := by rintro rfl; exact ha hm
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring

/-- The weighted sum over all `k`-tuples is `k!` times a coefficient of a product of exponential
generating functions. -/
theorem sum_W_eq (k : ℕ) : ∀ γ : Fin n → ℕ → ℝ,
    ∑ i : Fin k → Fin n, W γ i = (k.factorial : ℝ) * coeff k (∏ m, egf (γ m)) := by
  induction k with
  | zero =>
    intro γ
    simp only [W_zero]
    rw [Finset.sum_const, coeff_zero_eq_constantCoeff_apply, map_prod]
    simp [constantCoeff_egf]
  | succ k ih =>
    intro γ
    rw [sum_cons]
    simp only [W_cons_update, ih]
    rw [← Finset.mul_sum]
    have hd : coeff (k + 1) (∏ m, egf (γ m)) * ((k : ℝ) + 1)
        = coeff k (d⁄dX (∏ m, egf (γ m))) := (coeff_derivative _ _).symm
    rw [Nat.factorial_succ]
    push_cast
    rw [show ((k : ℝ) + 1) * (k.factorial : ℝ) * coeff (k + 1) (∏ m, egf (γ m))
        = (k.factorial : ℝ) * (coeff (k + 1) (∏ m, egf (γ m)) * ((k : ℝ) + 1)) by ring,
      hd, derivative_prod, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m₀ _
    congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ m₀), Function.update_self, derivative_egf]
    congr 1
    apply Finset.prod_congr rfl
    intro m hm
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

/-- Multiplication by an exponential generating function is the binomial convolution. -/
theorem fact_coeff_egf_mul (u : ℕ → ℝ) (Q : PowerSeries ℝ) (k : ℕ) :
    (k.factorial : ℝ) * coeff k (egf u * Q)
      = ∑ h ∈ range (k + 1),
          (k.choose h : ℝ) * u h * (((k - h).factorial : ℝ) * coeff (k - h) Q) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hle : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have e : (k.factorial : ℝ) = k.choose h * h.factorial * (k - h).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  rw [coeff_egf, e]
  field_simp

theorem sum_range_split (G : ℕ → ℝ) (hG : G 1 = 0) (k : ℕ) :
    ∑ h ∈ range (k + 1), G h = G 0 + ∑ h ∈ Icc 2 k, G h := by
  have h1 : ∀ h ∈ range (k + 1),
      G h = (if h = 0 then G 0 else 0) + (if 2 ≤ h then G h else 0) := by
    intro h _
    rcases h with _ | _ | h
    · simp
    · simp [hG]
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (by simp),
    ← Finset.sum_filter]
  congr 2
  ext h
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

/-- `fcoef` is `k! [z^k] ∏ f(t z)`. -/
theorem fcoef_eq (L : List ℝ) : ∀ k, fcoef L k
    = (k.factorial : ℝ) * coeff k ((L.map fun t => egf (fun h => gab h * t ^ h)).prod) := by
  induction L with
  | nil =>
    intro k
    rw [List.map_nil, List.prod_nil, coeff_one]
    show (if k = 0 then (1 : ℝ) else 0) = _
    rcases k with _ | k <;> simp
  | cons t ts ih =>
    intro k
    have h1 : fcoef (t :: ts) k = fstep t (fcoef ts) k := rfl
    rw [h1, List.map_cons, List.prod_cons, fact_coeff_egf_mul, sum_range_split]
    · unfold fstep
      congr 1
      · simp [gab_zero, ih]
      · apply Finset.sum_congr rfl
        intro h hh
        have h2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
        have hg : gab h = ((h - 1 : ℕ) : ℝ) := by
          unfold gab
          rw [ite_eq_right (by omega), Nat.cast_sub (by omega)]
          simp
        rw [ih, hg]
        ring
    · simp [gab_one]

theorem sum_W_gab (τ : Fin n → ℝ) (k : ℕ) :
    ∑ i : Fin k → Fin n, W (fun m h => gab h * τ m ^ h) i = fcoef (List.ofFn τ) k := by
  rw [fcoef_eq, List.map_ofFn, List.prod_ofFn, sum_W_eq]
  rfl

/-! ### Elementary symmetric polynomials -/

theorem prod_one_add_C_mul (x : Fin n → ℝ) (φ : PowerSeries ℝ) :
    ∏ m, (1 + C (x m) * φ) = ∑ b ∈ range (n + 1), C (esym b x) * φ ^ b := by
  rw [Finset.prod_one_add, Finset.sum_powerset,
    Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro b _
  unfold esym
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2, map_prod]

theorem esym_eq_zero (x : Fin n → ℝ) {k : ℕ} (hk : n < k) : esym k x = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

theorem coeff_prod_one_add_X (x : Fin n → ℝ) (k : ℕ) :
    coeff k (∏ m, (1 + C (x m) * (X : PowerSeries ℝ))) = esym k x := by
  rw [prod_one_add_C_mul, map_sum]
  simp only [coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [esym_eq_zero]
    simpa using h

theorem esym_zero (x : Fin n → ℝ) : esym 0 x = 1 := by
  simp [esym]

theorem esym_succ_succ (x : Fin (n + 1) → ℝ) (k : ℕ) :
    esym (k + 1) x = esym (k + 1) (fun m => x m.succ) + x 0 * esym k (fun m => x m.succ) := by
  rw [← coeff_prod_one_add_X, ← coeff_prod_one_add_X, ← coeff_prod_one_add_X, Fin.prod_univ_succ,
    add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

theorem esym_fin_zero_succ (x : Fin 0 → ℝ) (k : ℕ) : esym (k + 1) x = 0 :=
  esym_eq_zero x (Nat.succ_pos k)

theorem egf_aInj (ρ : ℝ) : egf (fun h => aInj h * ρ ^ h) = 1 + C ρ * X := by
  ext h
  rw [coeff_egf, map_add, coeff_C_mul, coeff_one, coeff_X]
  rcases h with _ | _ | h
  · simp [aInj]
  · simp [aInj]
  · simp [aInj]

theorem sum_W_aInj (ρ : Fin n → ℝ) (k : ℕ) :
    ∑ i : Fin k → Fin n, W (fun m h => aInj h * ρ m ^ h) i = (k.factorial : ℝ) * esym k ρ := by
  rw [sum_W_eq]
  simp only [egf_aInj]
  rw [coeff_prod_one_add_X]

/-! ### The numbers `S_{k,b}` -/

theorem Spart_eq_zero (b : ℕ) : ∀ k, k < 2 * b → Spart b k = 0 := by
  induction b with
  | zero => intro k hk; omega
  | succ b ih =>
    intro k hk
    rw [Spart]
    apply Finset.sum_eq_zero
    intro h hh
    rw [ih (k - h) (by have := Finset.mem_Icc.mp hh; omega), mul_zero]

theorem Spart_succ_succ (b k : ℕ) :
    Spart (b + 1) (k + 1) = ∑ j ∈ range (k + 1), k.choose j * j * Spart b (k - j) := by
  rw [Spart, Finset.sum_range_succ']
  have h1 : Icc 2 (k + 1) = Ico 2 (k + 2) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [h1, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.choose_zero_right, mul_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have e1 : k + 1 - 1 = k := by omega
  have e2 : 2 + j - 1 = j + 1 := by omega
  have e3 : k + 1 - (2 + j) = k - (j + 1) := by omega
  rw [e1, e2, e3]

/-- `ψ(h) = (h-1) s^(h-2)` for `h ≥ 2`. -/
noncomputable def psi (s : ℝ) (h : ℕ) : ℝ := if h < 2 then 0 else ((h : ℝ) - 1) * s ^ (h - 2)

/-- `φ(z) = ∑_{h ≥ 2} (h-1) s^(h-2) z^h / h!`. -/
noncomputable def phi (s : ℝ) : PowerSeries ℝ := egf (psi s)

/-- `k! [z^k] φ^b = b! S_{k,b} s^(k-2b)`. -/
theorem coeff_phi_pow (s : ℝ) (b : ℕ) : ∀ k,
    (k.factorial : ℝ) * coeff k (phi s ^ b) = b.factorial * Spart b k * s ^ (k - 2 * b) := by
  induction b with
  | zero =>
    intro k
    rw [pow_zero, coeff_one]
    rcases k with _ | k <;> simp [Spart]
  | succ b ih =>
    intro k
    rcases k with _ | k
    · rw [coeff_zero_eq_constantCoeff_apply, map_pow, phi, constantCoeff_egf]
      simp [psi, Spart]
    · have hd : coeff (k + 1) (phi s ^ (b + 1)) * ((k : ℝ) + 1)
          = coeff k (d⁄dX (phi s ^ (b + 1))) := (coeff_derivative _ _).symm
      have hder : d⁄dX (phi s ^ (b + 1))
          = C ((b : ℝ) + 1) * (egf (fun h => psi s (h + 1)) * phi s ^ b) := by
        rw [derivative_pow, phi, derivative_egf, Nat.add_sub_cancel]
        have : ((b + 1 : ℕ) : PowerSeries ℝ) = C ((b : ℝ) + 1) := by
          rw [← Nat.cast_add_one, map_natCast]
        rw [this]
        ring
      rw [Nat.factorial_succ]
      push_cast
      rw [show ((k : ℝ) + 1) * (k.factorial : ℝ) * coeff (k + 1) (phi s ^ (b + 1))
          = (k.factorial : ℝ) * (coeff (k + 1) (phi s ^ (b + 1)) * ((k : ℝ) + 1)) by ring,
        hd, hder, coeff_C_mul, mul_left_comm, fact_coeff_egf_mul, Spart_succ_succ]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih]
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp [psi]
      · by_cases hl : k - j < 2 * b
        · rw [Spart_eq_zero b _ hl]
          simp
        · have hpsi : psi s (j + 1) = (j : ℝ) * s ^ (j - 1) := by
            unfold psi
            rw [ite_eq_right (by omega)]
            push_cast
            ring
          have hpow : s ^ (j - 1) * s ^ (k - j - 2 * b) = s ^ (k + 1 - 2 * (b + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          have hb : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * b.factorial := by
            rw [Nat.factorial_succ]
            push_cast
            ring
          rw [hpsi, ← hpow, hb]
          ring

theorem egf_delta (x s : ℝ) :
    egf (fun h => (if h = 0 then 1 else 0) + x * psi s h) = 1 + C x * phi s := by
  ext h
  rw [coeff_egf, map_add, coeff_C_mul, coeff_one, phi, coeff_egf]
  rcases h with _ | h
  · simp
  · simp
    ring

/-- The weighted sum for the weights `[h = 0] + x_m ψ(h)`. -/
theorem sum_W_delta (x : Fin n → ℝ) (s : ℝ) (k : ℕ) :
    ∑ i : Fin k → Fin n, W (fun m h => (if h = 0 then 1 else 0) + x m * psi s h) i
      = ∑ b ∈ range (n + 1), esym b x * (b.factorial * Spart b k * s ^ (k - 2 * b)) := by
  rw [sum_W_eq]
  simp only [egf_delta]
  rw [prod_one_add_C_mul, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [coeff_C_mul, mul_left_comm, coeff_phi_pow]

end Tail
end Structural
end Minc24
