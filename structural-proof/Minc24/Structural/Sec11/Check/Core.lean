/-
Section 11, "Blocks": from the block capacity bound (Lemma 11.5) and an inequality between
logarithms to `per U > D_n`.  This is the part of the soundness proofs that is common to the
two checkers.
-/
import Minc24.Structural.Sec11.Check.Lists

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-! ### Derangement numbers -/

theorem derPair_eq (m : ℕ) : derPair m = (numDerangements m, numDerangements (m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [derPair, ih]
    simp [numDerangements_add_two]

theorem derN_eq (n : ℕ) : derN n = numDerangements n := by
  unfold derN
  rw [derPair_eq]

theorem numDer_pos {n : ℕ} (hn : 2 ≤ n) : 0 < numDerangements n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    rw [numDerangements_add_two]
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ ih)

/-! ### The entropy term -/

/-- A distribution vanishes where one of its marginals vanishes. -/
theorem marg_pos {r n : ℕ} (P : Fin r → Fin n → ℝ) (ν : (Fin r → Fin n) → ℝ)
    (hν0 : ∀ φ, 0 ≤ ν φ) (hνm : ∀ a j, ∑ φ with φ a = j, ν φ = P a j)
    (φ : Fin r → Fin n) (hφ : ν φ ≠ 0) (a : Fin r) : 0 < P a (φ a) := by
  have h1 : ν φ ≤ ∑ ψ with ψ a = φ a, ν ψ :=
    Finset.single_le_sum (f := ν) (fun ψ _ => hν0 ψ) (by simp)
  rw [hνm] at h1
  exact lt_of_lt_of_le (lt_of_le_of_ne (hν0 φ) (Ne.symm hφ)) h1

/-- `∑ ν log (w/ν) = ∑ P log P - ∑ ν log ν` for a distribution `ν` with the marginals `P`. -/
theorem entropy_split {r n : ℕ} (P : Fin r → Fin n → ℝ) (ν : (Fin r → Fin n) → ℝ)
    (hν0 : ∀ φ, 0 ≤ ν φ) (hνm : ∀ a j, ∑ φ with φ a = j, ν φ = P a j) :
    ∑ φ, ν φ * Real.log ((∏ a, P a (φ a)) / ν φ)
      = ∑ a, ∑ j, P a j * Real.log (P a j) - ∑ φ, ν φ * Real.log (ν φ) := by
  have h1 : ∀ φ, ν φ * Real.log ((∏ a, P a (φ a)) / ν φ)
      = ∑ a, ν φ * Real.log (P a (φ a)) - ν φ * Real.log (ν φ) := by
    intro φ
    by_cases h0 : ν φ = 0
    · simp [h0]
    · have hp := marg_pos P ν hν0 hνm φ h0
      rw [Real.log_div (Finset.prod_ne_zero_iff.mpr fun a _ => (hp a).ne') h0,
        Real.log_prod (fun a _ => (hp a).ne'), mul_sub, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_fiberwise (s := univ) (g := fun φ : Fin r → Fin n => φ a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∀ φ ∈ univ.filter (fun φ : Fin r → Fin n => φ a = j),
      ν φ * Real.log (P a (φ a)) = ν φ * Real.log (P a j) := by
    intro φ hφ
    rw [(Finset.mem_filter.mp hφ).2]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, hνm]

/-! ### The capacity bound in logarithmic form -/

/-- The column sums of the selected rows are at most `n - 1`. -/
theorem sel_col_le {n r : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (hU : LineSum U (n - 1)) (hρ : Function.Injective ρ) (j : Fin n) :
    ∑ a, U (ρ a) j ≤ n - 1 := by
  rw [← hU.2 j]
  calc ∑ a, U (ρ a) j = ∑ i ∈ univ.image ρ, U i j := by
        rw [Finset.sum_image (fun a _ b _ h => hρ h)]
    _ ≤ ∑ i, U i j := Finset.sum_le_sum_of_subset (subset_univ _)

/-- From Lemma 11.5 for `A = U/(n-1)` and a distribution `ν` with the marginals of the selected
rows: if the logarithm of the bound is larger than `log D_n`, then `per U > D_n`.  `E` is a
lower bound for the entropy term. -/
theorem block_core (hBlock : BlockVdwStatement) {n r : ℕ} (hn : 2 ≤ n) (hr : r < n)
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n) (hU : LineSum U (n - 1))
    (hρ : Function.Injective ρ)
    (ν : (Fin r → Fin n) → ℝ) (hν0 : ∀ φ, 0 ≤ ν φ)
    (hνinj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (hνsum : ∑ φ, ν φ = 1)
    (hνm : ∀ a j, ∑ φ with φ a = j, ν φ = (U (ρ a) j : ℝ) / ((n - 1 : ℕ) : ℝ))
    (E : ℝ)
    (hE : E ≤ ∑ φ, ν φ * Real.log ((∏ a, (U (ρ a) (φ a) : ℝ) / ((n - 1 : ℕ) : ℝ)) / ν φ))
    (c : Fin n → ℕ) (hc : ∀ j, c j = n - 1 - ∑ a, U (ρ a) j)
    (h : 0 < Real.log (((n - 1 : ℕ) : ℝ) ^ n * ((n - r).factorial : ℝ))
        - Real.log ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r))
        + ∑ j, ((c j : ℝ) / ((n - 1 : ℕ) : ℝ))
            * (Real.log (c j : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))
        + E) :
    numDerangements n < U.permanent := by
  set k : ℝ := ((n - 1 : ℕ) : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast (by omega : 0 < n - 1)
  set A : Matrix (Fin n) (Fin n) ℝ := fun i j => (U i j : ℝ) / k with hA
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => div_nonneg (Nat.cast_nonneg _) hk0.le
  have hrow : ∀ i, ∑ j, A i j = 1 := fun i => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.1 i, div_self hk0.ne']
  have hcol : ∀ j, ∑ i, A i j = 1 := fun j => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.2 j, div_self hk0.ne']
  have hperA : A.permanent = (U.permanent : ℝ) / k ^ n := by
    simp only [Matrix.permanent, hA]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB := hBlock n r A ρ ν hA0 hrow hcol hr hρ hν0 hνinj hνsum hνm
  -- the columns
  have hcsum : ∀ j, ∑ a, U (ρ a) j ≤ n - 1 := sel_col_le U ρ hU hρ
  have hκ : ∀ j, 1 - ∑ a, A (ρ a) j = (c j : ℝ) / k := by
    intro j
    simp only [hA]
    rw [← Finset.sum_div, hc j, Nat.cast_sub (hcsum j), Nat.cast_sum, ← hk]
    field_simp
  set S1 : ℝ := ∑ j, ((c j : ℝ) / k) * (Real.log (c j : ℝ) - Real.log k) with hS1
  set S2 : ℝ := ∑ φ, ν φ * Real.log ((∏ a, A (ρ a) (φ a)) / ν φ) with hS2
  have hK : ∏ j, (1 - ∑ a, A (ρ a) j) ^ (1 - ∑ a, A (ρ a) j) = Real.exp S1 := by
    rw [hS1, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hκ j]
    rcases Nat.eq_zero_or_pos (c j) with h0 | hpos
    · rw [h0]; simp
    · have hcp : (0 : ℝ) < (c j : ℝ) := by exact_mod_cast hpos
      rw [Real.rpow_def_of_pos (div_pos hcp hk0), Real.log_div hcp.ne' hk0.ne', mul_comm]
  have hN : ∏ φ, ((∏ a, A (ρ a) (φ a)) / ν φ) ^ ν φ = Real.exp S2 := by
    rw [hS2, Real.exp_sum]
    refine Finset.prod_congr rfl fun φ _ => ?_
    by_cases h0 : ν φ = 0
    · rw [h0]; simp
    · have hνpos := lt_of_le_of_ne (hν0 φ) (Ne.symm h0)
      have hw : 0 < ∏ a, A (ρ a) (φ a) :=
        Finset.prod_pos fun a _ => marg_pos (fun a j => A (ρ a) j) ν hν0 hνm φ h0 a
      rw [Real.rpow_def_of_pos (div_pos hw hνpos), mul_comm]
  rw [hK, hN] at hB
  -- the numbers
  have hm : 1 ≤ n - r := by omega
  have hD : (0 : ℝ) < (numDerangements n : ℝ) := by exact_mod_cast numDer_pos hn
  have hmm : (0 : ℝ) < ((n - r : ℕ) : ℝ) ^ (n - r) := by
    have : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast hm
    positivity
  have hfac : (0 : ℝ) < ((n - r).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hkn : (0 : ℝ) < k ^ n := by positivity
  have h1 : 1 < Real.exp (Real.log (k ^ n * ((n - r).factorial : ℝ))
      - Real.log ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r)) + S1 + E) :=
    Real.one_lt_exp_iff.mpr h
  rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log (by positivity)] at h1
  have h2 : Real.exp E ≤ Real.exp S2 := Real.exp_le_exp.mpr hE
  have h3 : (numDerangements n : ℝ) < (U.permanent : ℝ) := by
    have h4 : (numDerangements n : ℝ)
        < k ^ n * (vdw (n - r) * Real.exp S1 * Real.exp S2) := by
      have h5 : k ^ n * (vdw (n - r) * Real.exp S1 * Real.exp S2)
          = (numDerangements n : ℝ) * (k ^ n * ((n - r).factorial : ℝ)
            / ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r)) * Real.exp S1
              * Real.exp S2) := by
        unfold vdw
        field_simp
      rw [h5]
      have h6 : k ^ n * ((n - r).factorial : ℝ)
            / ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r)) * Real.exp S1 * Real.exp E
          ≤ k ^ n * ((n - r).factorial : ℝ)
            / ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r)) * Real.exp S1
              * Real.exp S2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith
    have h7 : k ^ n * (vdw (n - r) * Real.exp S1 * Real.exp S2) ≤ (U.permanent : ℝ) := by
      have := mul_le_mul_of_nonneg_left hB hkn.le
      rw [hperA] at this
      rwa [mul_div_cancel₀ _ hkn.ne'] at this
    exact lt_of_lt_of_le h4 h7
  exact_mod_cast h3

/-! ### The logarithmic inequality with enclosures -/

theorem mul_logLo_le (x : ℕ) : (x : ℝ) * (logLo x : ℝ) ≤ x * (LS * Real.log x) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (logLo_le x h) (Nat.cast_nonneg _)

/-- The part of the logarithmic inequality that is common to both checkers, in abstract
form. -/
theorem common_bound_aux (k M : ℕ) (hk : 1 ≤ k) (X Y : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (n : ℕ)
    (c : Fin n → ℕ) :
    ((M * (k * logLo X + ∑ j, c j * logLo (c j)) : ℕ) : ℝ)
        - ((M * (k * logHi Y + (∑ j, c j) * logHi k) : ℕ) : ℝ)
      ≤ M * k * LS * (Real.log X - Real.log Y
          + ∑ j, ((c j : ℝ) / k) * (Real.log (c j) - Real.log k)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have a1 := logLo_le X hX
  have a2 := le_logHi Y hY
  have a3 : ∑ j, (c j : ℝ) * (logLo (c j) : ℝ) ≤ ∑ j, (c j : ℝ) * (LS * Real.log (c j)) :=
    Finset.sum_le_sum fun j _ => mul_logLo_le (c j)
  have a4 := le_logHi k hk
  have e1 : ∑ j, ((c j : ℝ) / k) * (Real.log (c j) - Real.log k)
      = (∑ j, (c j : ℝ) * Real.log (c j) - (∑ j, (c j : ℝ)) * Real.log k) / k := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e2 : ∑ j, (c j : ℝ) * (LS * Real.log (c j)) = LS * ∑ j, (c j : ℝ) * Real.log (c j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e2] at a3
  rw [e1]
  push_cast
  set T1 : ℝ := ∑ j, (c j : ℝ) * Real.log (c j)
  set T0 : ℝ := ∑ j, (c j : ℝ)
  set L1 : ℝ := ∑ j, (c j : ℝ) * (logLo (c j) : ℝ)
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hT0 : 0 ≤ T0 := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg hM hkR.le)
  have b2 := mul_le_mul_of_nonneg_left a2 (mul_nonneg hM hkR.le)
  have b3 := mul_le_mul_of_nonneg_left a3 hM
  have b4 := mul_le_mul_of_nonneg_left a4 (mul_nonneg hM hT0)
  have e3 : (M : ℝ) * k * LS * (Real.log X - Real.log Y + (T1 - T0 * Real.log k) / k)
      = M * k * (LS * Real.log X) - M * k * (LS * Real.log Y) + M * (LS * T1)
        - M * T0 * (LS * Real.log k) := by
    field_simp
    ring
  rw [e3]
  linarith

/-- The part of the logarithmic inequality that is common to both checkers. -/
theorem common_bound {n r : ℕ} (hn : 2 ≤ n) (hr : r < n) (M : ℕ) (cs : List ℕ)
    (hcs : cs.length = n) :
    (commonPos n r M cs : ℝ) - (commonNeg n r M cs : ℝ)
      ≤ M * ((n - 1 : ℕ) : ℝ) * LS
        * (Real.log (((n - 1 : ℕ) : ℝ) ^ n * ((n - r).factorial : ℝ))
          - Real.log ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r))
          + ∑ j : Fin n, (((n - 1 - cs.getD j 0 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
              * (Real.log ((n - 1 - cs.getD j 0 : ℕ) : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) := by
  have hk : 1 ≤ n - 1 := by omega
  have hX : 1 ≤ (n - 1) ^ n * (n - r).factorial :=
    Nat.mul_pos (Nat.pow_pos hk) (Nat.factorial_pos _)
  have hY : 1 ≤ derN n * (n - r) ^ (n - r) := by
    rw [derN_eq]
    exact Nat.mul_pos (numDer_pos hn) (Nat.pow_pos (by omega))
  have h := common_bound_aux (n - 1) M hk _ _ hX hY n (fun j => n - 1 - cs.getD j 0)
  have eP : commonPos n r M cs = M * ((n - 1) * logLo ((n - 1) ^ n * (n - r).factorial)
      + ∑ j : Fin n, (n - 1 - cs.getD j 0) * logLo (n - 1 - cs.getD j 0)) := by
    unfold commonPos
    rw [sumMap_eq_fin _ cs n hcs]
  have eN : commonNeg n r M cs = M * ((n - 1) * logHi (derN n * (n - r) ^ (n - r))
      + (∑ j : Fin n, (n - 1 - cs.getD j 0)) * logHi (n - 1)) := by
    unfold commonNeg
    rw [sumMap_eq_fin _ cs n hcs]
  rw [eP, eN]
  simp only [Nat.cast_mul, Nat.cast_pow, derN_eq] at h ⊢
  exact h

/-- The form of `block_core` used by the checkers: `pe - ne` is a lower bound for the entropy
term multiplied by `M * (n-1) * LS`. -/
theorem block_final (hBlock : BlockVdwStatement) {n r : ℕ} (hn : 2 ≤ n) (hr : r < n)
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n) (hU : LineSum U (n - 1))
    (hρ : Function.Injective ρ) (B : List (List ℕ)) (hB : IsBlock U ρ B)
    (hshape : ∀ row ∈ B, row.length = n)
    (ν : (Fin r → Fin n) → ℝ) (hν0 : ∀ φ, 0 ≤ ν φ)
    (hνinj : ∀ φ, ν φ ≠ 0 → Function.Injective φ) (hνsum : ∑ φ, ν φ = 1)
    (hνm : ∀ a j, ∑ φ with φ a = j, ν φ = (U (ρ a) j : ℝ) / ((n - 1 : ℕ) : ℝ))
    (E : ℝ)
    (hE : E ≤ ∑ φ, ν φ * Real.log ((∏ a, (U (ρ a) (φ a) : ℝ) / ((n - 1 : ℕ) : ℝ)) / ν φ))
    (M : ℕ) (hM : 0 < M) (pe ne : ℕ)
    (hlt : commonNeg n r M (colSums n B) + ne < commonPos n r M (colSums n B) + pe)
    (hpe : (pe : ℝ) - (ne : ℝ) ≤ M * ((n - 1 : ℕ) : ℝ) * LS * E) :
    numDerangements n < U.permanent := by
  have hcl := colSums_length n B hshape
  have hcg : ∀ j : Fin n, (colSums n B).getD j 0 = ∑ a, U (ρ a) j := by
    intro j
    rw [colSums_getD n B hshape r hB.1 j]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hB.2 a j
  have hcb := common_bound hn hr M (colSums n B) hcl
  have hk0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlt' : (commonNeg n r M (colSums n B) : ℝ) + ne < commonPos n r M (colSums n B) + pe := by
    exact_mod_cast hlt
  refine block_core hBlock hn hr U ρ hU hρ ν hν0 hνinj hνsum hνm E hE
    (fun j => n - 1 - (colSums n B).getD j 0) (fun j => by rw [hcg j]) ?_
  set Q : ℝ := Real.log (((n - 1 : ℕ) : ℝ) ^ n * ((n - r).factorial : ℝ))
          - Real.log ((numDerangements n : ℝ) * ((n - r : ℕ) : ℝ) ^ (n - r))
          + ∑ j : Fin n, (((n - 1 - (colSums n B).getD j 0 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
              * (Real.log ((n - 1 - (colSums n B).getD j 0 : ℕ) : ℝ)
                - Real.log ((n - 1 : ℕ) : ℝ)) with hQ
  have hpos : 0 < (M : ℝ) * ((n - 1 : ℕ) : ℝ) * LS * (Q + E) := by
    rw [mul_add]
    linarith
  have hc : 0 < (M : ℝ) * ((n - 1 : ℕ) : ℝ) * LS := by
    have := LS_pos
    positivity
  exact (mul_pos_iff_of_pos_left hc).mp hpos

end Sec11
end Structural
end Minc24
