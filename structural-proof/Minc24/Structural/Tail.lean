/-
Proposition 6.3 and Corollary 6.4: the bounds for the terms of higher degree which follow from
the polarization constant (Banach's lemma is the hypothesis `PolarStatement`).

* `tailFirst`: `a_k |σ_k(B)| ≤ E r^k n^{k/2}`;
* `tailProd`:  `|σ_k(B)| ≤ E k! [z^k] ∏_i f(t_i z)`;
* `tailS`:     `|σ_k(B)| ≤ r² E ∑_b (S_{k,b}/a_b) μ^{(k-2b)/2} R^{2b-2}`.

The proof writes `σ_k(B)` as the sum over the injective `k`-tuples `i` of rows of the polarization
`ẽ_k(B_{i_1},…,B_{i_k})` (`rowPolar`).  This function of `i` is centered in every argument, so
the sum over the injective tuples is a weighted sum over all tuples
(`Tail.sum_embedding_eq_sum_om`, in `Tail/Comb.lean`); the weighted sums of products are
evaluated by exponential generating functions (`Tail/Series.lean`), and Maclaurin's inequality
is proved in `Tail/Maclaurin.lean`.
-/
import Minc24.Structural.Tail.Maclaurin

open Finset Matrix

namespace Minc24
namespace Structural
namespace Tail

variable {n k : ℕ}

/-- The polarization of `e_k` on the rows `i_1,…,i_k` of `B`. -/
noncomputable def rowPolar (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin k → Fin n) : ℝ :=
  polar (fun t => B (i t))

theorem tupleSum_div (B : Matrix (Fin n) (Fin n) ℝ) :
    tupleSum k B / k.factorial = ∑ e : Fin k ↪ Fin n, rowPolar B e := by
  unfold tupleSum rowPolar polar
  rw [Finset.sum_div]

theorem rowPolar_centered (B : Matrix (Fin n) (Fin n) ℝ) (hcol : ∀ j, ∑ i, B i j = 0)
    (t : Fin k) (i : Fin k → Fin n) : ∑ m, rowPolar B (Function.update i t m) = 0 := by
  unfold rowPolar polar
  rw [← Finset.sum_div, Finset.sum_comm]
  have h0 : ∀ j : Fin k ↪ Fin n, ∑ m, ∏ s, B (Function.update i t m s) (j s) = 0 := by
    intro j
    have h1 : ∀ m, ∏ s, B (Function.update i t m s) (j s)
        = B m (j t) * ∏ s ∈ univ.erase t, B (i s) (j s) := by
      intro m
      rw [← Finset.mul_prod_erase univ _ (mem_univ t), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro s hs
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    simp only [h1]
    rw [← Finset.sum_mul, hcol, zero_mul]
  rw [Finset.sum_eq_zero (fun j _ => h0 j), zero_div]

/-- The Euclidean norm of row `m`. -/
noncomputable def rho (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) : ℝ :=
  Real.sqrt (∑ j, B m j ^ 2)

theorem rho_nonneg (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) : 0 ≤ rho B m := Real.sqrt_nonneg _

theorem rho_sq (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n) : rho B m ^ 2 = ∑ j, B m j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_rowPolar_le (hp : PolarStatement) (B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, B i j = 0) (E : ℝ) (hk : 1 ≤ k) (hE : CenteredBound n k E)
    (i : Fin k → Fin n) : |rowPolar B i| ≤ E * ∏ t, rho B (i t) :=
  hp n k E (fun t => B (i t)) hk hE (fun t => hrow (i t))

/-- A bound for `|e_k|` on the centered unit vectors is nonnegative (`n ≥ 2`). -/
theorem centeredBound_nonneg {E : ℝ} (hn : 2 ≤ n) (hE : CenteredBound n k E) : 0 ≤ E := by
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [hi0, hi1] at this
  set c : ℝ := Real.sqrt (1 / 2) with hc
  have hc2 : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let x : Fin n → ℝ := fun j => (if j = i0 then c else 0) + (if j = i1 then -c else 0)
  have hsum : ∑ j, x j = 0 := by
    simp only [x]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hsq : ∑ j, x j ^ 2 = 1 := by
    have h1 : ∀ j, x j ^ 2 = (if j = i0 then c ^ 2 else 0) + (if j = i1 then c ^ 2 else 0) := by
      intro j
      simp only [x]
      by_cases h0 : j = i0
      · have : j ≠ i1 := by rw [h0]; exact h01
        simp [h0, h01]
      · by_cases h1 : j = i1
        · simp [h1, h01.symm]
        · simp [h0, h1]
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    rw [hc2]
    norm_num
  exact (abs_nonneg _).trans (hE x hsum hsq)

theorem aCoef_pos (hn : 0 < n) (b : ℕ) : 0 < aCoef n b := by
  unfold aCoef
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

/-- `C(n,b) y^b b! / n^b = y^b / a_b`. -/
theorem choose_mul_div_pow (hn : 0 < n) {b : ℕ} (hb : b ≤ n) (y : ℝ) :
    (n.choose b : ℝ) * (y / n) ^ b * b.factorial = y ^ b / aCoef n b := by
  unfold aCoef
  have h1 : (n.choose b : ℝ) * b.factorial * (n - b).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hf : ((n - b).factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow, ← h1]
  field_simp

theorem frob2_eq_sum_rho_sq (B : Matrix (Fin n) (Fin n) ℝ) : frob2 B = ∑ m, rho B m ^ 2 := by
  unfold frob2
  simp only [rho_sq]

theorem frob2_nonneg (B : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frob2 B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The common first step: `|σ_k(B)|` is at most `E` times the weighted sum over all tuples. -/
theorem abs_tupleSum_le (hp : PolarStatement) (B : Matrix (Fin n) (Fin n) ℝ) (E : ℝ)
    (hk : 1 ≤ k) (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0)
    (hE : CenteredBound n k E) :
    |tupleSum k B| / k.factorial
      ≤ E * ∑ i : Fin k → Fin n, W (fun m h => gab h * rho B m ^ h) i := by
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [← abs_of_pos hf, ← abs_div, tupleSum_div]
  exact abs_sum_embedding_le _ (rowPolar_centered B hcol) E (rho B)
    (abs_rowPolar_le hp B hrow E hk hE)

end Tail

open Tail

/-- Proposition 6.3, first bound. -/
theorem tailFirst (hp : PolarStatement) : TailFirstStatement := by
  intro n k B E hk hkn hrow _ hE
  have hn : 0 < n := by omega
  have hE0 : 0 ≤ E := centeredBound_nonneg (by omega) hE
  have hf : (0 : ℝ) < k.factorial := by positivity
  have hρ0 : ∀ m, 0 ≤ rho B m := rho_nonneg B
  have h1 : |tupleSum k B| / k.factorial ≤ E * ((k.factorial : ℝ) * esym k (rho B)) := by
    rw [← abs_of_pos hf, ← abs_div, abs_of_pos hf, tupleSum_div, ← sum_W_aInj]
    exact abs_sum_embedding_le' _ E (rho B) (abs_rowPolar_le hp B hrow E (by omega) hE)
  have h2 := maclaurin n (rho B) hρ0 k
  have hS0 : 0 ≤ ∑ m, rho B m := Finset.sum_nonneg fun m _ => hρ0 m
  have hS : (∑ m, rho B m) ^ 2 ≤ n * frob2 B := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := rho B)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [frob2_eq_sum_rho_sq]
    exact this
  have hSk : (∑ m, rho B m) ^ k ≤ Real.sqrt ((n : ℝ) ^ k * frob2 B ^ k) := by
    apply Real.le_sqrt_of_sq_le
    calc ((∑ m, rho B m) ^ k) ^ 2 = ((∑ m, rho B m) ^ 2) ^ k := by ring
      _ ≤ ((n : ℝ) * frob2 B) ^ k := pow_le_pow_left₀ (sq_nonneg _) hS k
      _ = (n : ℝ) ^ k * frob2 B ^ k := mul_pow _ _ _
  have ha : aCoef n k * ((k.factorial : ℝ) * ((n.choose k : ℝ) * ((∑ m, rho B m) / n) ^ k))
      = (∑ m, rho B m) ^ k := by
    have h3 := choose_mul_div_pow hn hkn (∑ m, rho B m)
    have h4 : aCoef n k ≠ 0 := (aCoef_pos hn k).ne'
    rw [show (k.factorial : ℝ) * ((n.choose k : ℝ) * ((∑ m, rho B m) / n) ^ k)
        = (n.choose k : ℝ) * ((∑ m, rho B m) / n) ^ k * k.factorial by ring, h3]
    field_simp
  have haC : 0 ≤ aCoef n k := (aCoef_pos hn k).le
  calc aCoef n k * |tupleSum k B| / k.factorial
      = aCoef n k * (|tupleSum k B| / k.factorial) := by ring
    _ ≤ aCoef n k * (E * ((k.factorial : ℝ) * esym k (rho B))) :=
        mul_le_mul_of_nonneg_left h1 haC
    _ ≤ aCoef n k * (E * ((k.factorial : ℝ)
          * ((n.choose k : ℝ) * ((∑ m, rho B m) / n) ^ k))) := by
        apply mul_le_mul_of_nonneg_left _ haC
        apply mul_le_mul_of_nonneg_left _ hE0
        exact mul_le_mul_of_nonneg_left h2 hf.le
    _ = E * (∑ m, rho B m) ^ k := by rw [← ha]; ring
    _ ≤ E * Real.sqrt ((n : ℝ) ^ k * frob2 B ^ k) := mul_le_mul_of_nonneg_left hSk hE0

/-- Proposition 6.3, second bound. -/
theorem tailProd (hp : PolarStatement) : TailProdStatement := by
  intro n k B E t hk hkn hrow hcol hE ht0 ht
  have hE0 : 0 ≤ E := centeredBound_nonneg (by omega) hE
  have hρt : ∀ m, rho B m ≤ t m := by
    intro m
    unfold rho
    rw [← Real.sqrt_sq (ht0 m)]
    exact Real.sqrt_le_sqrt (ht m)
  refine (abs_tupleSum_le hp B E (by omega) hrow hcol hE).trans ?_
  rw [← sum_W_gab]
  apply mul_le_mul_of_nonneg_left _ hE0
  apply Finset.sum_le_sum
  intro i _
  apply W_mono
  · intro m h
    exact mul_nonneg (gab_nonneg h) (pow_nonneg (rho_nonneg B m) h)
  · intro m h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_nonneg B m) (hρt m) h) (gab_nonneg h)

/-- Corollary 6.4, second bound. -/
theorem tailS (hp : PolarStatement) : TailSStatement := by
  intro n k B E μ R2 hk hkn hrow hcol hE hμ hR
  have hn : 0 < n := by omega
  have hE0 : 0 ≤ E := centeredBound_nonneg (by omega) hE
  set s : ℝ := Real.sqrt μ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set x : Fin n → ℝ := fun m => ∑ j, B m j ^ 2 with hx
  have hx0 : ∀ m, 0 ≤ x m := fun m => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hρs : ∀ m, rho B m ≤ s := fun m => Real.sqrt_le_sqrt (hμ m)
  have hρsq : ∀ m, rho B m ^ 2 = x m := fun m => rho_sq B m
  have hr0 : 0 ≤ frob2 B := frob2_nonneg B
  -- comparison of the weights
  have hw : ∀ m h, gab h * rho B m ^ h ≤ (if h = 0 then 1 else 0) + x m * psi s h := by
    intro m h
    rcases h with _ | _ | h
    · simp [gab, psi]
    · simp [gab, psi]
    · have hg : gab (h + 2) = ((h + 2 : ℕ) : ℝ) - 1 := by simp [gab]
      have hpsi : psi s (h + 2) = (((h + 2 : ℕ) : ℝ) - 1) * s ^ h := by simp [psi]
      have hg0 : 0 ≤ ((h + 2 : ℕ) : ℝ) - 1 := by rw [← hg]; exact gab_nonneg _
      have hpow : rho B m ^ (h + 2) ≤ x m * s ^ h := by
        rw [pow_add, ← hρsq, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rho_nonneg B m) (hρs m) h)
          (sq_nonneg _)
      rw [hg, hpsi, ite_eq_right (by omega), zero_add]
      calc (((h + 2 : ℕ) : ℝ) - 1) * rho B m ^ (h + 2)
          ≤ (((h + 2 : ℕ) : ℝ) - 1) * (x m * s ^ h) := mul_le_mul_of_nonneg_left hpow hg0
        _ = x m * ((((h + 2 : ℕ) : ℝ) - 1) * s ^ h) := by ring
  have h2 : ∑ i : Fin k → Fin n, W (fun m h => gab h * rho B m ^ h) i
      ≤ ∑ b ∈ range (n + 1), esym b x * (b.factorial * Spart b k * s ^ (k - 2 * b)) := by
    rw [← sum_W_delta]
    apply Finset.sum_le_sum
    intro i _
    apply W_mono _ _ _ hw
    intro m h
    exact mul_nonneg (gab_nonneg h) (pow_nonneg (rho_nonneg B m) h)
  have hfrob : ∑ m, x m = frob2 B := rfl
  have h3 : ∑ b ∈ range (n + 1), esym b x * (b.factorial * Spart b k * s ^ (k - 2 * b))
      ≤ frob2 B * ∑ b ∈ Finset.Icc 1 (k / 2),
          (Spart b k : ℝ) / aCoef n b * s ^ (k - 2 * b) * R2 ^ (b - 1) := by
    rw [Finset.mul_sum]
    have hsub : Finset.Icc 1 (k / 2) ⊆ range (n + 1) := by
      intro b hb
      rw [Finset.mem_Icc] at hb
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      have hbn : b ≤ n := by omega
      have hmac := maclaurin n x hx0 b
      rw [hfrob] at hmac
      have hid := choose_mul_div_pow hn hbn (frob2 B)
      have haC : 0 < aCoef n b := aCoef_pos hn b
      have hpow : frob2 B ^ b ≤ frob2 B * R2 ^ (b - 1) := by
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        rw [pow_succ', Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hR c) hr0
      have hnn : (0 : ℝ) ≤ (b.factorial : ℝ) * Spart b k * s ^ (k - 2 * b) := by positivity
      have hnn2 : (0 : ℝ) ≤ (Spart b k : ℝ) * s ^ (k - 2 * b) / aCoef n b := by positivity
      calc esym b x * (b.factorial * Spart b k * s ^ (k - 2 * b))
          ≤ ((n.choose b : ℝ) * (frob2 B / n) ^ b)
              * (b.factorial * Spart b k * s ^ (k - 2 * b)) :=
            mul_le_mul_of_nonneg_right hmac hnn
        _ = frob2 B ^ b * ((Spart b k : ℝ) * s ^ (k - 2 * b) / aCoef n b) := by
            rw [show ((n.choose b : ℝ) * (frob2 B / n) ^ b)
                  * (b.factorial * Spart b k * s ^ (k - 2 * b))
                = ((n.choose b : ℝ) * (frob2 B / n) ^ b * b.factorial)
                  * (Spart b k * s ^ (k - 2 * b)) by ring, hid]
            ring
        _ ≤ (frob2 B * R2 ^ (b - 1)) * ((Spart b k : ℝ) * s ^ (k - 2 * b) / aCoef n b) :=
            mul_le_mul_of_nonneg_right hpow hnn2
        _ = frob2 B * ((Spart b k : ℝ) / aCoef n b * s ^ (k - 2 * b) * R2 ^ (b - 1)) := by
            ring
    · intro b _ hb
      have hS : Spart b k = 0 := by
        rcases Nat.eq_zero_or_pos b with h0 | hpos
        · subst h0
          have : k ≠ 0 := by omega
          simp [Spart, this]
        · apply Spart_eq_zero
          rw [Finset.mem_Icc] at hb
          omega
      rw [hS]
      simp
  calc |tupleSum k B| / k.factorial
      ≤ E * ∑ i : Fin k → Fin n, W (fun m h => gab h * rho B m ^ h) i :=
        abs_tupleSum_le hp B E (by omega) hrow hcol hE
    _ ≤ E * (frob2 B * ∑ b ∈ Finset.Icc 1 (k / 2),
          (Spart b k : ℝ) / aCoef n b * s ^ (k - 2 * b) * R2 ^ (b - 1)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hE0
    _ = frob2 B * (E * ∑ b ∈ Finset.Icc 1 (k / 2),
          (Spart b k : ℝ) / aCoef n b * s ^ (k - 2 * b) * R2 ^ (b - 1)) := by ring

end Structural
end Minc24

#print axioms Minc24.Structural.tailFirst
#print axioms Minc24.Structural.tailProd
#print axioms Minc24.Structural.tailS
