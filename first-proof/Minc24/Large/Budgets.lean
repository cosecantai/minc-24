/-
Orders `n ≥ 625`, Steps 1 and 2: budgets, the admissible `q`, and the bounds for the spectral
norm of `B`.
-/
import Minc24.Profile
import Minc24.Energy
import Minc24.Large.Pure

open Finset Matrix

namespace Minc24
namespace Large

variable {n : ℕ}

/-! ### Step 1: budgets -/

/-- For `n > 80` the cap is at most the closed form of (9.1). -/
theorem two_cap_le (hn : 625 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hk : 25 * k ≤ n) :
    2 * (cap n k : ℚ)
      ≤ (n : ℚ) * (626 / 625) + 625 / 1152 * (((k : ℚ) - 1) * ((k : ℚ) - 2)) := by
  have hx : (625 : ℚ) ≤ n := by exact_mod_cast hn
  have hκ : 25 * (k : ℚ) ≤ n := by exact_mod_cast hk
  have hP : (0 : ℚ) ≤ ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this; norm_num
    · have : (2 : ℚ) ≤ k := by exact_mod_cast h
      apply mul_nonneg <;> linarith
  have hφ0 : (0 : ℚ) ≤ 3 / ((n + 1).factorial : ℚ) := by positivity
  have hφ : 3 / ((n + 1).factorial : ℚ) * (10000 * (n : ℚ) ^ 2) ≤ 1 := by
    have h := factorial_lb hn
    have h' : (30000 : ℚ) * (n : ℚ) ^ 2 ≤ ((n + 1).factorial : ℚ) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  have hcapTop : capTop n k = 1 / (2 * ((n : ℚ) - 1)) + 3 / ((n + 1).factorial : ℚ)
      + (((k : ℚ) - 1) * ((k : ℚ) - 2)) / (4 * ((n : ℚ) - k) * ((n : ℚ) - k + 1)) := by
    unfold capTop
    split_ifs with h
    · omega
    · rfl
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have h2 : (0 : ℚ) < (n : ℚ) - k := by linarith
  have hnonneg : 0 ≤ capTop n k * ((n : ℚ) - 1) ^ 3 / n := by
    rw [hcapTop]
    have a1 : (0 : ℚ) ≤ 1 / (2 * ((n : ℚ) - 1)) := by positivity
    have a3 : (0 : ℚ) ≤ (((k : ℚ) - 1) * ((k : ℚ) - 2)) / (4 * ((n : ℚ) - k) * ((n : ℚ) - k + 1)) :=
      div_nonneg hP (by positivity)
    have a4 : (0 : ℚ) ≤ ((n : ℚ) - 1) ^ 3 := by positivity
    exact div_nonneg (mul_nonneg (add_nonneg (add_nonneg a1 hφ0) a3) a4) (by linarith)
  have hfl : (cap n k : ℚ) ≤ capTop n k * ((n : ℚ) - 1) ^ 3 / n := Nat.floor_le hnonneg
  have := cap_expr_le hx hκ hP hφ0 hφ
  rw [← hcapTop] at this
  linarith

section matrix
variable {U : Matrix (Fin n) (Fin n) ℕ}

/-- (9.1): `2 H_k ≤ n (1 + 1/625) + (1/2)(25/24)² (k-1)(k-2)`. -/
theorem two_topSum_le (hbud : BudgetStatement) (hn : 625 ≤ n) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) {k : ℕ} (hk1 : 1 ≤ k) (hk : 25 * k ≤ n) :
    2 * (topSum (rowCost U) k : ℝ)
        ≤ (n : ℝ) * (626 / 625) + 625 / 1152 * (((k : ℝ) - 1) * ((k : ℝ) - 2)) ∧
      2 * (topSum (colCost U) k : ℝ)
        ≤ (n : ℝ) * (626 / 625) + 625 / 1152 * (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
  obtain ⟨hr, hc⟩ := hbud n U k (by omega) hU hper hk1 (by omega)
  have hcap := two_cap_le hn hk1 hk
  have hcap' : 2 * (cap n k : ℝ)
      ≤ (n : ℝ) * (626 / 625) + 625 / 1152 * (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
    have := (Rat.cast_le (K := ℝ)).mpr hcap
    push_cast at this
    exact this
  have hr' : (topSum (rowCost U) k : ℝ) ≤ cap n k := by exact_mod_cast hr
  have hc' : (topSum (colCost U) k : ℝ) ≤ cap n k := by exact_mod_cast hc
  constructor <;> linarith

theorem rowCost_le_cost (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) : rowCost U i ≤ cost U := by
  rw [cost_eq_sum_rowCost]
  exact Finset.single_le_sum (f := rowCost U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem colCost_le_cost (U : Matrix (Fin n) (Fin n) ℕ) (j : Fin n) : colCost U j ≤ cost U := by
  rw [cost_eq_sum_colCost]
  exact Finset.single_le_sum (f := colCost U) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- The admissible `q` of Step 1. -/
noncomputable def qOf (n : ℕ) (H : ℝ) : ℝ :=
  min (101 / 100 / (n : ℝ)) ((1 + 2 * H) / ((n : ℝ) - 1) ^ 2)

theorem qOf_nonneg (n : ℕ) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ qOf n H := by
  unfold qOf
  exact le_min (by positivity) (by positivity)

theorem sum_sq_le_mul_sum {ι : Type*} [Fintype ι] (r : ι → ℝ) (q : ℝ) (h0 : ∀ i, 0 ≤ r i)
    (hq : ∀ i, r i ≤ q) : ∑ i, r i ^ 2 ≤ q * ∑ i, r i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hq i) (h0 i)

/-- A line with half-cost `h ≤ H`, `2h ≤ n(1+1/625)` has squared length at most `q`. -/
theorem line_le_qOf (hn : 625 ≤ n) {h H : ℕ} (hh : 2 * (h : ℝ) ≤ (n : ℝ) * (626 / 625))
    (hH : h ≤ H) :
    (((n : ℝ) - 1) / n + 2 * (h : ℝ)) / ((n : ℝ) - 1) ^ 2 ≤ qOf n H := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hH' : (h : ℝ) ≤ H := by exact_mod_cast hH
  unfold qOf
  apply le_min
  · exact line_energy_le hn' hh
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have : ((n : ℝ) - 1) / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

/-- `q = min(1.01/n, (1+2H)/d²)` is admissible in the core inequality. -/
theorem q_admissible (hbud : BudgetStatement) (hn : 625 ≤ n) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) :
    (∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ qOf n (cost U) * uOf n (cost U)) ∧
      (∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ qOf n (cost U) * uOf n (cost U)) := by
  obtain ⟨hr1, hc1⟩ := two_topSum_le hbud hn hU hper (k := 1) le_rfl (by omega)
  simp only [Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero] at hr1 hc1
  have hn2 : 2 ≤ n := by omega
  constructor
  · have hle : ∀ i, ∑ j, Bmat n U i j ^ 2 ≤ qOf n (cost U) := by
      intro i
      rw [Bmat_row_energy hn2 U hU i]
      apply line_le_qOf hn _ (rowCost_le_cost U i)
      have : (rowCost U i : ℝ) ≤ topSum (rowCost U) 1 := by
        exact_mod_cast le_topSum_one (rowCost U) i
      linarith
    have h := sum_sq_le_mul_sum (fun i => ∑ j, Bmat n U i j ^ 2) (qOf n (cost U))
      (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _) hle
    rwa [Bmat_energy hn2 U hU] at h
  · have hle : ∀ j, ∑ i, Bmat n U i j ^ 2 ≤ qOf n (cost U) := by
      intro j
      rw [Bmat_col_energy hn2 U hU j]
      apply line_le_qOf hn _ (colCost_le_cost U j)
      have : (colCost U j : ℝ) ≤ topSum (colCost U) 1 := by
        exact_mod_cast le_topSum_one (colCost U) j
      linarith
    have h := sum_sq_le_mul_sum (fun j => ∑ i, Bmat n U i j ^ 2) (qOf n (cost U))
      (fun j => Finset.sum_nonneg fun i _ => sq_nonneg _) hle
    rwa [Finset.sum_comm, Bmat_energy hn2 U hU] at h

/-- `H ≤ n H_k / k`. -/
theorem cost_mul_le (U : Matrix (Fin n) (Fin n) ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (cost U : ℝ) * k ≤ n * (topSum (rowCost U) k : ℝ) := by
  have h := sum_le_topSum_add (rowCost U) hk1 (by simpa using hk)
  rw [Fintype.card_fin, ← cost_eq_sum_rowCost] at h
  set T := topSum (rowCost U) k with hT
  have h1 : (cost U : ℝ) ≤ T + ((n - k : ℕ) : ℝ) * ((T / k : ℕ) : ℝ) := by exact_mod_cast h
  have h2 : ((T / k : ℕ) : ℝ) ≤ (T : ℝ) / k := Nat.cast_div_le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [Nat.cast_sub hk] at h1
  have h3 : ((n : ℝ) - k) * ((T / k : ℕ) : ℝ) ≤ ((n : ℝ) - k) * ((T : ℝ) / k) :=
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hkn)
  have h4 : (cost U : ℝ) ≤ n * T / k := by
    calc (cost U : ℝ) ≤ T + ((n : ℝ) - k) * ((T : ℝ) / k) := by linarith
      _ = n * T / k := by field_simp; ring
  rwa [le_div_iff₀ hk0] at h4

end matrix

/-! ### `k = ⌊√n⌋` -/

theorem sqrt_data (hn : 625 ≤ n) :
    25 ≤ Real.sqrt n ∧ Real.sqrt n ^ 2 = n ∧ 1 ≤ Nat.sqrt n ∧ 25 * Nat.sqrt n ≤ n ∧
      Nat.sqrt n < n ∧ Real.sqrt n - 1 < (Nat.sqrt n : ℝ) ∧ (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hk25 : 25 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hk2 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  have hk3 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  set k := Nat.sqrt n with hk
  have h25k : 25 * k ≤ n := by nlinarith
  refine ⟨?_, Real.sq_sqrt (Nat.cast_nonneg n), by omega, h25k, by omega, ?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
    linarith
  · have : Real.sqrt n < (k : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact_mod_cast hk3
    linarith
  · rw [Real.le_sqrt (Nat.cast_nonneg k) (Nat.cast_nonneg n)]
    exact_mod_cast hk2

section matrix2
variable {U : Matrix (Fin n) (Fin n) ℕ}

/-- (9.1) for `k = ⌊√n⌋`, in the variables `s = √n`, `κ = k`. -/
theorem topSum_sqrt_le (hbud : BudgetStatement) (hn : 625 ≤ n) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) :
    (topSum (rowCost U) (Nat.sqrt n) : ℝ)
        ≤ Real.sqrt n ^ 2 * (626 / 625 + 625 / 1152 * ((Nat.sqrt n : ℝ) ^ 2 / Real.sqrt n ^ 2)) / 2 ∧
      (topSum (colCost U) (Nat.sqrt n) : ℝ)
        ≤ Real.sqrt n ^ 2 * (626 / 625 + 625 / 1152 * ((Nat.sqrt n : ℝ) ^ 2 / Real.sqrt n ^ 2)) / 2 := by
  obtain ⟨hs, hss, hk1, h25k, hkn, hκ1, hκ2⟩ := sqrt_data hn
  obtain ⟨hr, hc⟩ := two_topSum_le hbud hn hU hper hk1 h25k
  set k := Nat.sqrt n with hk
  set s := Real.sqrt n with hsdef
  have hκ : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hs0 : (0 : ℝ) < s := by linarith
  have e : s ^ 2 * (626 / 625 + 625 / 1152 * ((k : ℝ) ^ 2 / s ^ 2)) / 2
      = ((n : ℝ) * (626 / 625) + 625 / 1152 * (k : ℝ) ^ 2) / 2 := by
    rw [← hss]; field_simp
  rw [e]
  have hP : ((k : ℝ) - 1) * ((k : ℝ) - 2) ≤ (k : ℝ) ^ 2 := by nlinarith
  constructor <;> linarith

/-- `√n · u < 1.66`. -/
theorem uOf_mul_sqrt_le (hbud : BudgetStatement) (hn : 625 ≤ n) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) :
    uOf n (cost U) * Real.sqrt n ≤ 166 / 100 := by
  obtain ⟨hs, hss, hk1, h25k, hkn, hκ1, hκ2⟩ := sqrt_data hn
  obtain ⟨hr, -⟩ := topSum_sqrt_le hbud hn hU hper
  have hc := cost_mul_le U hk1 hkn.le
  have hH0 : (0 : ℝ) ≤ (cost U : ℝ) := Nat.cast_nonneg _
  have key := su_le hs hκ1 hκ2 hH0 (by
    rw [hss] at hr ⊢
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)
    linarith)
  rw [hss] at key
  unfold uOf
  exact key

/-- (9.2): a bound `e` for the spectral norm of `B` with `e √n ≤ 2.10`. -/
theorem opBound_one (hB : OpNormBStatement) (hcont : ContinuousStatement) (hbud : BudgetStatement)
    (hn : 625 ≤ n) (hU : LineSum U (n - 1)) (hper : U.permanent ≤ numDerangements n) :
    ∃ e : ℝ, OpBound (Bmat n U) e ∧ e * Real.sqrt n ≤ 21 / 10 := by
  obtain ⟨hs, hss, hk1, h25k, hkn, hκ1, hκ2⟩ := sqrt_data hn
  obtain ⟨hr, hc⟩ := topSum_sqrt_le hbud hn hU hper
  set k := Nat.sqrt n with hk
  set s := Real.sqrt n with hsdef
  set V := s ^ 2 * (626 / 625 + 625 / 1152 * ((k : ℝ) ^ 2 / s ^ 2)) / 2 with hV
  have hκ0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hside : (k : ℝ) ≤ 1 + 2 * V / k + k / 2 := by
    have hb : (0 : ℝ) ≤ 625 / 1152 * ((k : ℝ) ^ 2 / s ^ 2) := by positivity
    have h2V : (k : ℝ) ^ 2 ≤ 2 * V := by
      have hks : (k : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hκ0.le hκ2 2
      have : s ^ 2 * 1 ≤ s ^ 2 * (626 / 625 + 625 / 1152 * ((k : ℝ) ^ 2 / s ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hV]; linarith
    have : (k : ℝ) ≤ 2 * V / k := by
      rw [le_div_iff₀ hκ0]; nlinarith
    linarith
  have hD := hcont n U k V hU hk1 hkn hr hc hside
  have hBb := hB n U _ (by omega) hU hD
  refine ⟨_, hBb, ?_⟩
  rw [← hss]
  exact theta1_le hs hκ1 hκ2

/-- (9.3): if `ξ ≤ 3/4`, the spectral norm of `B` is at most `(5/4 + 2√H)/d`. -/
theorem opBound_two (hB : OpNormBStatement) (hcont : ContinuousStatement)
    (hn : 625 ≤ n) (hU : LineSum U (n - 1)) (hH1 : 1 ≤ cost U)
    (hH : (cost U : ℝ) ≤ 3 / 4 * n) :
    OpBound (Bmat n U) ((5 / 4 + 2 * Real.sqrt (cost U)) / ((n : ℝ) - 1)) := by
  have hn' : (625 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hH1' : (1 : ℝ) ≤ (cost U : ℝ) := by exact_mod_cast hH1
  set y := Real.sqrt (cost U) with hy
  have hyy : y ^ 2 = (cost U : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy1 : 1 ≤ y := Real.one_le_sqrt.mpr hH1'
  set k := ⌈2 * y⌉₊ with hk
  have h1 : 2 * y ≤ (k : ℝ) := Nat.le_ceil _
  have h2 : (k : ℝ) < 2 * y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkn : k < n := by
    have h2y : 2 * y ≤ (n : ℝ) - 1 := by
      apply le_of_sq_le_sq _ hd.le
      nlinarith
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨hside, hW⟩ := ceil_facts hyy hy1 h1 h2
  have hr : (topSum (rowCost U) k : ℝ) ≤ (cost U : ℝ) := by
    have := topSum_le_sum (rowCost U) k
    rw [← cost_eq_sum_rowCost] at this
    exact_mod_cast this
  have hc : (topSum (colCost U) k : ℝ) ≤ (cost U : ℝ) := by
    have := topSum_le_sum (colCost U) k
    rw [← cost_eq_sum_colCost] at this
    exact_mod_cast this
  have hD := hcont n U k (cost U) hU hk1 hkn hr hc hside
  have hBb := hB n U _ (by omega) hU hD
  exact hBb.mono (div_le_div_of_nonneg_right hW hd.le)

end matrix2

end Large
end Minc24
