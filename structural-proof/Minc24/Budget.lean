/-
The integer budget (Corollary 4.2 of the paper, with explicit integer caps):
if `per U ≤ D_n`, the `k` largest half-costs on either side sum to at most `C_k = cap n k`.
-/
import Minc24.Budget.LogBound

open Finset Matrix

namespace Minc24

/-! ### The budget inequality (4.2) -/

/-- Inequality (4.2), in logarithmic form: for a set `K` of `k < n` columns,
`(n/d³) ∑_{j ∈ K} h_j ≤ log (T / (v_{n-k} g(d)^k))`. -/
theorem colSum_le_log (hcap : CapacityStatement) {n : ℕ} (hn : 3 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) (K : Finset (Fin n)) (hK : K.card < n) :
    (n : ℝ) / ((n : ℝ) - 1) ^ 3 * ((∑ j ∈ K, colCost U j : ℕ) : ℝ)
      ≤ Real.log (ellArg n K.card) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hg : 0 < gur (n - 1) := gur_pos (by omega)
  set A : Matrix (Fin n) (Fin n) ℝ := fun i j => (U i j : ℝ) / ((n : ℝ) - 1) with hA
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => div_nonneg (Nat.cast_nonneg _) hd0.le
  have hrow : ∀ i, ∑ j, A i j = 1 := fun i => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.1 i, hdcast, div_self hd0.ne']
  have hcol : ∀ j, ∑ i, A i j = 1 := fun j => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.2 j, hdcast, div_self hd0.ne']
  have hperA : A.permanent = (U.permanent : ℝ) / ((n : ℝ) - 1) ^ n := by
    simp only [Matrix.permanent, hA]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := hcap n A K hA0 hrow hcol hK
  -- the per-column entropy bound
  have hcolb : ∀ j, gur (n - 1) * Real.exp ((n : ℝ) / ((n : ℝ) - 1) ^ 3 * (colCost U j : ℝ))
      ≤ ∏ i, (1 - A i j) ^ (1 - A i j) := by
    intro j
    have := column_entropy (d := n - 1) (by omega) (fun i => U i j) (hU.2 j)
    rw [hdcast, sub_add_cancel] at this
    exact this
  set X := (n : ℝ) / ((n : ℝ) - 1) ^ 3 * ((∑ j ∈ K, colCost U j : ℕ) : ℝ) with hX
  have hprod : gur (n - 1) ^ K.card * Real.exp X
      ≤ ∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j) := by
    calc gur (n - 1) ^ K.card * Real.exp X
        = ∏ j ∈ K, (gur (n - 1) * Real.exp ((n : ℝ) / ((n : ℝ) - 1) ^ 3 * (colCost U j : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum, hX]
          push_cast
          rfl
      _ ≤ _ := Finset.prod_le_prod₀ (fun j _ => mul_nonneg hg.le (Real.exp_pos _).le)
          (fun j _ => hcolb j)
  have hD : (U.permanent : ℝ) ≤ numDerangements n := by exact_mod_cast hper
  have h5 : vdw (n - K.card) * (gur (n - 1) ^ K.card * Real.exp X)
      ≤ (numDerangements n : ℝ) / ((n : ℝ) - 1) ^ n :=
    calc vdw (n - K.card) * (gur (n - 1) ^ K.card * Real.exp X)
        ≤ vdw (n - K.card) * ∏ j ∈ K, ∏ i, (1 - A i j) ^ (1 - A i j) :=
          mul_le_mul_of_nonneg_left hprod (vdw_pos _).le
      _ ≤ A.permanent := h
      _ = (U.permanent : ℝ) / ((n : ℝ) - 1) ^ n := hperA
      _ ≤ _ := div_le_div_of_nonneg_right hD (pow_pos hd0 n).le
  have h6 : Real.exp X ≤ ellArg n K.card := by
    unfold ellArg
    rw [le_div_iff₀ (mul_pos (vdw_pos _) (pow_pos hg _))]
    linarith
  calc X = Real.log (Real.exp X) := (Real.log_exp X).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos X) h6

/-! ### The caps -/

/-- The exact rational value of `T / (v_{n-k} g(d)^k)`. -/
def ellQ (n k : ℕ) : ℚ :=
  (numDerangements n : ℚ) / ((n : ℚ) - 1) ^ n
    * (((n - k : ℕ) : ℚ) ^ (n - k) / (n - k).factorial)
    / ((((n : ℚ) - 2) / ((n : ℚ) - 1)) ^ ((n - 2) * k))

theorem capTop_eq (n k : ℕ) :
    capTop n k = if n ≤ 80 then
      (ellQ n k - 1) - (ellQ n k - 1) ^ 2 / 2 + (ellQ n k - 1) ^ 3 / 3
    else
      1 / (2 * ((n : ℚ) - 1)) + 3 / ((n + 1).factorial : ℚ)
        + (((k : ℚ) - 1) * ((k : ℚ) - 2)) / (4 * ((n : ℚ) - k) * ((n : ℚ) - k + 1)) := rfl

theorem ellArg_eq_cast {n k : ℕ} (hn : 3 ≤ n) : ellArg n k = (ellQ n k : ℝ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hdcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have he : n - 1 - 1 = n - 2 := by omega
  unfold ellArg ellQ vdw gur
  rw [hdcast, he]
  push_cast
  have ha : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := (vdw_pos (n - k)).ne' ∘ fun h => by
    unfold vdw; rw [h, div_zero]
  have hf : ((n - k).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have e : (n : ℝ) - 1 - 1 = (n : ℝ) - 2 := by ring
  rw [e, pow_mul]
  field_simp

theorem ellArg_pos {n k : ℕ} (hn : 3 ≤ n) : 0 < ellArg n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < numDerangements n := by exact_mod_cast numDerangements_pos (by omega)
  unfold ellArg
  have := vdw_pos (n - k)
  have := gur_pos (show 2 ≤ n - 1 by omega)
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  positivity

/-- The rational caps are upper bounds for the right side of (4.2). -/
theorem log_ellArg_le_capTop {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk : k < n) :
    Real.log (ellArg n k) ≤ (capTop n k : ℝ) := by
  rw [capTop_eq]
  split_ifs with h
  · have hpos := ellArg_pos (k := k) hn
    rw [ellArg_eq_cast hn] at hpos ⊢
    have := log_one_add_le_cubic (v := (ellQ n k : ℝ) - 1) (by linarith)
    rw [add_sub_cancel] at this
    push_cast
    exact this
  · have := log_ellArg_le hn hk1 hk
    push_cast
    exact this

theorem sum_le_cap {n k S : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk : k < n)
    (h : (n : ℝ) / ((n : ℝ) - 1) ^ 3 * (S : ℝ) ≤ Real.log (ellArg n k)) : S ≤ cap n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 := h.trans (log_ellArg_le_capTop hn hk1 hk)
  unfold cap
  apply Nat.le_floor
  have h2 : (S : ℝ) ≤ (capTop n k : ℝ) * ((n : ℝ) - 1) ^ 3 / n := by
    rw [le_div_iff₀ hn0]
    have := mul_le_mul_of_nonneg_right h1 (pow_pos hd0 3).le
    have e : (n : ℝ) / ((n : ℝ) - 1) ^ 3 * (S : ℝ) * ((n : ℝ) - 1) ^ 3 = (S : ℝ) * n := by
      field_simp
    linarith
  exact_mod_cast h2

/-! ### The main statements -/

theorem budget (hcap : CapacityStatement) : BudgetStatement := by
  intro n U k hn hU hper hk1 hk
  have col : ∀ V : Matrix (Fin n) (Fin n) ℕ, LineSum V (n - 1) →
      V.permanent ≤ numDerangements n → topSum (colCost V) k ≤ cap n k := by
    intro V hV hperV
    rw [topSum_le_iff]
    intro K hK
    have := colSum_le_log hcap hn V hV hperV K (by omega)
    rw [hK] at this
    exact sum_le_cap hn hk1 hk this
  refine ⟨?_, col U hU hper⟩
  have := col Uᵀ hU.transpose (by rw [Matrix.permanent_transpose]; exact hper)
  rwa [colCost_transpose] at this

end Minc24

#print axioms Minc24.tau_bound
#print axioms Minc24.budget
