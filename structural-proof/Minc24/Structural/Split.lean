/-
Proposition 8.1 (the split inequality): for a centred matrix `B` with `‖B‖_op² ≤ h ‖B‖_F²`,
`a_k |S_k(B)| / k! ≤ r^k L_{ij} sqrt(H*_i H*_j)` for `k = i + j`.

The proof is spread over the folder `Minc24/Structural/Split/`:
* `Generic`  : Cauchy–Schwarz for quadratic forms (`quad_form_bound`), linear algebra;
* `Johnson`  : harmonic functions on the Boolean lattice, the lifts `zeta`;
* `Gram`     : the Gram matrix of the projected ordered indicators and its action on lifts;
* `OpNorm`   : the operator bound for `M = Y_i D Y_jᵀ` (`Mmat_opBound`);
* `Sym`      : symmetrised tensor powers `Zs B a`, factorisation and Frobenius norm;
* `Spec`     : spectral reduction to a diagonal matrix;
* `Hsym`     : the bound of complete homogeneous polynomials by `Hstar`;
* `StepA`    : the tuple sum as a quadratic form.
-/
import Minc24.Structural.Split.StepA

open Finset Matrix

namespace Minc24.Structural

open Split

/-- `‖Sym^a B‖_F² ≤ ‖B‖_F^{2a} H*_a(h, N)`. -/
theorem Split.frob2_Zs_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (N : ℕ) (hh : 0 < h)
    (hN1 : (N : ℝ) * h ≤ 1) (hN2 : 1 < ((N : ℝ) + 1) * h) (hB : OpBoundSq B (h * frob2 B))
    (a : ℕ) : frob2 (Zs B a) ≤ frob2 B ^ a * Hstar h N a := by
  obtain ⟨lam, h0, h1, hsum, hTh⟩ := exists_spectral B (h * frob2 B) hB
  rw [frob2_Zs, hTh a, Theta_diagonal, sum_stab_eq]
  have hb := h_bound lam h (frob2 B) N hh (frob2_nonneg B) hN1 hN2 h0 h1 hsum a
  have hfac : (a.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hfac, one_mul]
  exact hb

/-- The constant of the operator bound, normalised, is `Lterm`. -/
theorem Split.cT_eq_Lterm (n i j t : ℕ) :
    aCoef n (i + j) / ((i + j).factorial : ℝ) * cT n i j t = (Lterm n i j t : ℝ) := by
  have hc : (((i + j).choose i : ℕ) : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ)
      = ((i + j).factorial : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hc0 : (((i + j).choose i : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (i + j).choose i := Nat.choose_pos (Nat.le_add_right i j)
    positivity
  have hi0 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
  have hn0 : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold aCoef cT cK Lterm
  push_cast
  rw [← hc]
  field_simp

/-- **Proposition 8.1** (split inequality). -/
theorem split : SplitStatement := by
  intro n i j B h N hi hij hn hrow hcol hh hN1 hN2 hB
  obtain ⟨t, hti, hc0, hop⟩ := Mmat_opBound (n := n) i j hi hij hn
  refine ⟨t, hti, ?_⟩
  have hq := quad_form_bound (Mmat i j) (Zs B i) (Zs B j) (cT n i j t) hc0 hop
  rw [← tupleSum_eq_quad B hrow hcol i j] at hq
  have hi' := frob2_Zs_le B h N hh hN1 hN2 hB i
  have hj' := frob2_Zs_le B h N hh hN1 hN2 hB j
  have hF : 0 ≤ frob2 B := frob2_nonneg B
  have hs : Real.sqrt (frob2 (Zs B i)) * Real.sqrt (frob2 (Zs B j))
      ≤ Real.sqrt (frob2 B ^ (i + j)) * Real.sqrt (Hstar h N i * Hstar h N j) := by
    have hnn : 0 ≤ frob2 B ^ i * Hstar h N i := (frob2_nonneg _).trans hi'
    have e : Real.sqrt (frob2 B ^ (i + j)) * Real.sqrt (Hstar h N i * Hstar h N j)
        = Real.sqrt (frob2 B ^ i * Hstar h N i) * Real.sqrt (frob2 B ^ j * Hstar h N j) := by
      rw [← Real.sqrt_mul (pow_nonneg hF _), ← Real.sqrt_mul hnn]
      congr 1
      ring
    rw [e]
    exact mul_le_mul (Real.sqrt_le_sqrt hi') (Real.sqrt_le_sqrt hj') (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have hL := cT_eq_Lterm n i j t
  have ha : 0 ≤ aCoef n (i + j) / ((i + j).factorial : ℝ) := by
    unfold aCoef
    positivity
  have hLnn : 0 ≤ (Lterm n i j t : ℝ) := by
    rw [← hL]
    exact mul_nonneg ha hc0
  calc aCoef n (i + j) * |tupleSum (i + j) B| / ((i + j).factorial : ℝ)
      = aCoef n (i + j) / ((i + j).factorial : ℝ) * |tupleSum (i + j) B| := by ring
    _ ≤ aCoef n (i + j) / ((i + j).factorial : ℝ)
          * (cT n i j t * Real.sqrt (frob2 (Zs B i)) * Real.sqrt (frob2 (Zs B j))) :=
        mul_le_mul_of_nonneg_left hq ha
    _ = (Lterm n i j t : ℝ)
          * (Real.sqrt (frob2 (Zs B i)) * Real.sqrt (frob2 (Zs B j))) := by
        rw [← hL]
        ring
    _ ≤ (Lterm n i j t : ℝ)
          * (Real.sqrt (frob2 B ^ (i + j)) * Real.sqrt (Hstar h N i * Hstar h N j)) :=
        mul_le_mul_of_nonneg_left hs hLnn
    _ = Real.sqrt (frob2 B ^ (i + j)) * (Lterm n i j t : ℝ)
          * Real.sqrt (Hstar h N i * Hstar h N j) := by ring

end Minc24.Structural

#print axioms Minc24.Structural.split
