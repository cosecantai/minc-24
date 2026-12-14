/-
Lemma 6.5 (envelope): `E_{n,k} ≤ (e/k)^{k/2}` and `a_k |σ_k(B)| ≤ 3 √k b_*^k r^k`.
-/
import Minc24.Structural.Envelope.Esym
import Minc24.Structural.Envelope.FBound
import Minc24.Structural.Envelope.Numeric

open Finset

namespace Minc24
namespace Structural

/-- Lemma 6.5, first claim. -/
theorem envelopeE : EnvelopeEStatement := by
  intro n k hk2 hkn x h0 h1
  have h := Envelope.esym_sq_le (by omega) hkn x h0 h1
  exact Real.abs_le_sqrt (h.trans (Envelope.Ebd_le (by omega) hkn))

/-- Lemma 6.5, second claim (from the second bound of Proposition 6.3). -/
theorem envelope (htp : TailProdStatement) : EnvelopeStatement := by
  intro n k B hk2 hkn hrow hcol
  have hn : 0 < n := by omega
  have hk' : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hR0 : 0 ≤ frob2 B := by
    unfold frob2
    positivity
  rcases hR0.eq_or_lt with hz | hpos
  · -- `B = 0`
    have hB : ∀ i j, B i j = 0 := by
      intro i j
      have h1 : ∑ i, ∑ j, B i j ^ 2 = 0 := hz.symm
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (B i j)))).1 h1 i (Finset.mem_univ i)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (B i j))).1 h2 j (Finset.mem_univ j)
      exact (pow_eq_zero_iff two_ne_zero).1 h3
    have ht : tupleSum k B = 0 := by
      unfold tupleSum
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) (hB _ _)
    rw [ht, abs_zero, mul_zero, zero_div]
    positivity
  · set R := frob2 B with hRdef
    set b : ℝ := if 2 * k ≤ n then (5 / 3 : ℝ) else 12 / 5 with hbdef
    have hb0 : 0 ≤ b := by
      rw [hbdef]
      split_ifs <;> norm_num
    let t : Fin n → ℝ := fun i => Real.sqrt (∑ j, B i j ^ 2)
    have ht0 : ∀ i, 0 ≤ t i := fun i => Real.sqrt_nonneg _
    have ht2 : ∀ i, t i ^ 2 = ∑ j, B i j ^ 2 := fun i =>
      Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hsum : ∑ i, t i ^ 2 = R := by
      simp_rw [ht2]
      rfl
    have hts : ∀ u ∈ List.ofFn t, 0 ≤ u := by
      intro u hu
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      exact ht0 i
    have hE0 : 0 ≤ Envelope.Ebd n k := Envelope.Ebd_nonneg hn hkn
    -- Proposition 6.3
    have h1 := htp n k B (Real.sqrt (Envelope.Ebd n k)) t hk2 hkn hrow hcol
      (Envelope.centeredBound_Ebd (by omega) hkn) ht0 (fun i => (ht2 i).ge)
    have hf0 : 0 ≤ fcoef (List.ofFn t) k := fcoef_nonneg hts k
    have hX0 : 0 ≤ |tupleSum k B| / (k.factorial : ℝ) := by positivity
    -- the generating function bound at `s² = k/(2r²)`
    have hs2 : Real.sqrt ((k : ℝ) / (2 * R)) ^ 2 = (k : ℝ) / (2 * R) :=
      Real.sq_sqrt (by positivity)
    have h2 := Envelope.fcoef_mul_pow_le t ht0 (Real.sqrt_nonneg ((k : ℝ) / (2 * R))) k
    rw [hsum, hs2] at h2
    have e1 : (k : ℝ) / (2 * R) * R = (k : ℝ) / 2 := by
      field_simp
    rw [e1] at h2
    have h3 : fcoef (List.ofFn t) k ^ 2 * ((k : ℝ) / (2 * R)) ^ k
        ≤ (k.factorial : ℝ) ^ 2 * Real.exp 1 ^ k := by
      have h4 := pow_le_pow_left₀ (by positivity) h2 2
      calc fcoef (List.ofFn t) k ^ 2 * ((k : ℝ) / (2 * R)) ^ k
          = (fcoef (List.ofFn t) k * Real.sqrt ((k : ℝ) / (2 * R)) ^ k) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hs2]
        _ ≤ ((k.factorial : ℝ) * Real.exp ((k : ℝ) / 2)) ^ 2 := h4
        _ = (k.factorial : ℝ) ^ 2 * Real.exp 1 ^ k := by
            rw [mul_pow, Real.exp_one_pow, sq (Real.exp _), ← Real.exp_add]
            congr 2
            ring
    have h5 : fcoef (List.ofFn t) k ^ 2
        ≤ (k.factorial : ℝ) ^ 2 * (Real.exp 1 ^ k * (2 : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
      have hq : (0 : ℝ) < ((k : ℝ) / (2 * R)) ^ k := by positivity
      rw [← mul_le_mul_iff_left₀ hq]
      refine h3.trans (le_of_eq ?_)
      rw [div_pow, mul_pow]
      field_simp
    -- square of the bound of Proposition 6.3
    have h6 : (|tupleSum k B| / (k.factorial : ℝ)) ^ 2
        ≤ Envelope.Ebd n k * fcoef (List.ofFn t) k ^ 2 := by
      have h7 := pow_le_pow_left₀ hX0 h1 2
      rwa [mul_pow, Real.sq_sqrt hE0] at h7
    have hnum := Envelope.numeric (n := n) (k := k) (by omega) hkn
    have hA := Envelope.aCoef_nonneg n k
    have hsq : (aCoef n k * |tupleSum k B| / (k.factorial : ℝ)) ^ 2
        ≤ 9 * k * (b ^ k) ^ 2 * R ^ k := by
      calc (aCoef n k * |tupleSum k B| / (k.factorial : ℝ)) ^ 2
          = aCoef n k ^ 2 * (|tupleSum k B| / (k.factorial : ℝ)) ^ 2 := by ring
        _ ≤ aCoef n k ^ 2 * (Envelope.Ebd n k * fcoef (List.ofFn t) k ^ 2) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ ≤ aCoef n k ^ 2 * (Envelope.Ebd n k * ((k.factorial : ℝ) ^ 2
              * (Real.exp 1 ^ k * (2 : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hE0) (by positivity)
        _ = aCoef n k ^ 2 * Envelope.Ebd n k * ((k.factorial : ℝ) ^ 2
              * (Real.exp 1 ^ k * (2 : ℝ) ^ k / (k : ℝ) ^ k)) * R ^ k := by ring
        _ ≤ 9 * k * (b ^ k) ^ 2 * R ^ k :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
    have hL0 : 0 ≤ aCoef n k * |tupleSum k B| / (k.factorial : ℝ) := by positivity
    have hR0' : 0 ≤ 3 * Real.sqrt k * b ^ k * Real.sqrt (R ^ k) := by positivity
    rw [← sq_le_sq₀ hL0 hR0']
    refine hsq.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk'.le, Real.sq_sqrt (by positivity)]
    norm_num

end Structural
end Minc24

#print axioms Minc24.Structural.envelopeE
#print axioms Minc24.Structural.envelope
