/-
Section 7 of the structural proof (orders `n ≥ 200`): Lemma 7.3 (the loss function) and the
scaling argument of Lemma 7.4.
-/
import Minc24.Structural.Defs
import Minc24.Floor.Moments

open Finset Matrix

namespace Minc24
namespace Structural
namespace Large

/-! ## The coefficients `a_k` -/

theorem aCoef_zero' (n : ℕ) : aCoef n 0 = 1 := by
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [aCoef, this]

theorem aCoef_succ {n k : ℕ} (hk : k < n) :
    aCoef n (k + 1) = aCoef n k * ((n : ℝ) / ((n : ℝ) - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  have e1 : k + 1 + m - (k + 1) = m := by omega
  have e2 : k + 1 + m - k = m + 1 := by omega
  unfold aCoef
  rw [e1, e2, Nat.factorial_succ]
  have h1 : ((k + 1 + m).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (((k + 1 + m : ℕ) : ℝ) - k) = (m : ℝ) + 1 := by push_cast; ring
  rw [h2]
  have h3 : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem aCoef_ge_one {n : ℕ} : ∀ {k : ℕ}, k ≤ n → 1 ≤ aCoef n k
  | 0, _ => by rw [aCoef_zero']
  | k + 1, hk => by
    have ih := aCoef_ge_one (n := n) (k := k) (by omega)
    rw [aCoef_succ (by omega)]
    have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n by omega)
    have h1 : 1 ≤ (n : ℝ) / ((n : ℝ) - k) := by
      rw [le_div_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ k := by positivity
      linarith
    nlinarith

theorem aCoef_pos {n k : ℕ} (hk : k ≤ n) : 0 < aCoef n k :=
  lt_of_lt_of_le one_pos (aCoef_ge_one hk)

/-- `a_k` at `n = 200`. -/
noncomputable def A (k : ℕ) : ℝ := ∏ j ∈ range k, (200 : ℝ) / (200 - (j : ℝ))

theorem A_nonneg {k : ℕ} (hk : k ≤ 200) : 0 ≤ A k := by
  unfold A
  apply Finset.prod_nonneg
  intro j hj
  have : (j : ℝ) < 200 := by exact_mod_cast (show j < 200 by have := mem_range.mp hj; omega)
  apply div_nonneg <;> linarith

/-- The numbers `a_k` decrease with `n`. -/
theorem aCoef_le_A {n : ℕ} (hn : 200 ≤ n) : ∀ {k : ℕ}, k ≤ 200 → aCoef n k ≤ A k
  | 0, _ => by rw [aCoef_zero']; simp [A]
  | k + 1, hk => by
    have ih := aCoef_le_A hn (k := k) (by omega)
    have hk1 : (k : ℝ) + 1 ≤ 200 := by exact_mod_cast hk
    have hn' : (200 : ℝ) ≤ n := by exact_mod_cast hn
    have hk0 : (0 : ℝ) ≤ k := by positivity
    rw [aCoef_succ (by omega)]
    have e : A (k + 1) = A k * ((200 : ℝ) / (200 - (k : ℝ))) := by
      unfold A; rw [Finset.prod_range_succ]
    rw [e]
    have h1 : (n : ℝ) / ((n : ℝ) - k) ≤ (200 : ℝ) / (200 - (k : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h0 : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - k) := by
      apply div_nonneg <;> linarith
    exact mul_le_mul ih h1 h0 (A_nonneg (by omega))

theorem aCoef_two' {n : ℕ} (hn : 2 ≤ n) : aCoef n 2 = (n : ℝ) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [aCoef_succ (by omega), aCoef_succ (by omega), aCoef_zero']
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

theorem aCoef_three' {n : ℕ} (hn : 3 ≤ n) :
    aCoef n 3 = (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [aCoef_succ (by omega), aCoef_succ (by omega), aCoef_succ (by omega), aCoef_zero']
  have h1 : (n : ℝ) ≠ 0 := by linarith
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (n : ℝ) - 2 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

/-! ## The geometric series -/

/-- `F(b,c,R)`, with `sc` an upper bound for `√c`. -/
noncomputable def Fg (sc b : ℝ) (c : ℕ) (R : ℝ) : ℝ :=
  3 * sc * b ^ c * R ^ (c - 2) / (1 - b * R * (1 + 1 / (2 * (c : ℝ))))

theorem sqrt_le_geo {c k : ℕ} (hc : 1 ≤ c) (hk : c ≤ k) {sc : ℝ} (hsc0 : 0 ≤ sc)
    (hsc : (c : ℝ) ≤ sc ^ 2) :
    Real.sqrt k ≤ sc * (1 + 1 / (2 * (c : ℝ))) ^ (k - c) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hx : (0 : ℝ) ≤ 1 / (2 * (c : ℝ)) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, ← pow_mul, mul_comm (k - c) 2, pow_mul]
  have h1 : 1 + 1 / (c : ℝ) ≤ (1 + 1 / (2 * (c : ℝ))) ^ 2 := by
    have e : (1 + 1 / (2 * (c : ℝ))) ^ 2 = 1 + 1 / (c : ℝ) + (1 / (2 * (c : ℝ))) ^ 2 := by
      field_simp; ring
    rw [e]; nlinarith [sq_nonneg (1 / (2 * (c : ℝ)))]
  have h2 : 1 + ((k - c : ℕ) : ℝ) * (1 / (c : ℝ)) ≤ (1 + 1 / (c : ℝ)) ^ (k - c) :=
    one_add_mul_le_pow (by have : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
                           linarith) _
  have h3 : (1 + 1 / (c : ℝ)) ^ (k - c) ≤ ((1 + 1 / (2 * (c : ℝ))) ^ 2) ^ (k - c) :=
    pow_le_pow_left₀ (by positivity) h1 _
  have e : (k : ℝ) = (c : ℝ) * (1 + ((k - c : ℕ) : ℝ) * (1 / (c : ℝ))) := by
    rw [Nat.cast_sub hk]; field_simp; ring
  have h4 : (1 : ℝ) ≤ ((1 + 1 / (2 * (c : ℝ))) ^ 2) ^ (k - c) :=
    one_le_pow₀ (by nlinarith)
  calc (k : ℝ) = (c : ℝ) * (1 + ((k - c : ℕ) : ℝ) * (1 / (c : ℝ))) := e
    _ ≤ (c : ℝ) * ((1 + 1 / (2 * (c : ℝ))) ^ 2) ^ (k - c) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hc0.le
    _ ≤ sc ^ 2 * ((1 + 1 / (2 * (c : ℝ))) ^ 2) ^ (k - c) :=
        mul_le_mul_of_nonneg_right hsc (by positivity)

theorem geo_tail {c N : ℕ} (hc : 2 ≤ c) {sc b R : ℝ} (hsc0 : 0 ≤ sc) (hsc : (c : ℝ) ≤ sc ^ 2)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hρ : b * R * (1 + 1 / (2 * (c : ℝ))) < 1) :
    ∑ k ∈ Icc c N, 3 * Real.sqrt k * b ^ k * R ^ (k - 2) ≤ Fg sc b c R := by
  set ρ : ℝ := b * R * (1 + 1 / (2 * (c : ℝ))) with hρdef
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hρ0 : 0 ≤ ρ := by positivity
  have hterm : ∀ k ∈ Icc c N, 3 * Real.sqrt k * b ^ k * R ^ (k - 2)
      ≤ 3 * sc * b ^ c * R ^ (c - 2) * ρ ^ (k - c) := by
    intro k hk
    have hk' := (mem_Icc.mp hk).1
    have h1 := sqrt_le_geo (by omega) hk' hsc0 hsc
    have e1 : b ^ k = b ^ c * b ^ (k - c) := by rw [← pow_add]; congr 1; omega
    have e2 : R ^ (k - 2) = R ^ (c - 2) * R ^ (k - c) := by rw [← pow_add]; congr 1; omega
    rw [e1, e2, hρdef, mul_pow, mul_pow]
    have h2 : 0 ≤ b ^ c * b ^ (k - c) * (R ^ (c - 2) * R ^ (k - c)) := by positivity
    calc 3 * Real.sqrt k * (b ^ c * b ^ (k - c)) * (R ^ (c - 2) * R ^ (k - c))
        = Real.sqrt k * (3 * (b ^ c * b ^ (k - c) * (R ^ (c - 2) * R ^ (k - c)))) := by ring
      _ ≤ sc * (1 + 1 / (2 * (c : ℝ))) ^ (k - c)
          * (3 * (b ^ c * b ^ (k - c) * (R ^ (c - 2) * R ^ (k - c)))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hgeo : ∑ k ∈ Icc c N, ρ ^ (k - c) ≤ 1 / (1 - ρ) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1 - c) hρ0 hρ
    simpa using this
  calc ∑ k ∈ Icc c N, 3 * Real.sqrt k * b ^ k * R ^ (k - 2)
      ≤ ∑ k ∈ Icc c N, 3 * sc * b ^ c * R ^ (c - 2) * ρ ^ (k - c) := Finset.sum_le_sum hterm
    _ = 3 * sc * b ^ c * R ^ (c - 2) * ∑ k ∈ Icc c N, ρ ^ (k - c) := by rw [Finset.mul_sum]
    _ ≤ 3 * sc * b ^ c * R ^ (c - 2) * (1 / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = Fg sc b c R := by unfold Fg; rw [mul_one_div]

/-! ## The loss function -/

/-- The upper bound `(11/(4k))^{k/2}` for `E_{n,k}`. -/
noncomputable def cE (k : ℕ) : ℝ := Real.sqrt ((11 / (4 * (k : ℝ))) ^ k)

/-- `∑_b S_{k,b} m^{k-2b} R^{2b-2}`. -/
noncomputable def midTerm (k : ℕ) (R m : ℝ) : ℝ :=
  ∑ b ∈ Icc 1 (k / 2), (Spart b k : ℝ) * m ^ (k - 2 * b) * R ^ (2 * b - 2)

/-- The loss function `𝓛(n,R,m)` of Section 7 (with rational upper bounds for `√13`, `√100`). -/
noncomputable def Lloss (n : ℕ) (R m : ℝ) : ℝ :=
  2 * aCoef n 3 / (3 * (n : ℝ)) + 5 / 4 * aCoef n 4 * m ^ 2
    + ∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k R m
    + Fg (361 / 100) (5 / 3) 13 R + Fg 10 (12 / 5) 100 R

theorem cE_nonneg (k : ℕ) : 0 ≤ cE k := Real.sqrt_nonneg _

theorem midTerm_nonneg (k : ℕ) {R m : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m) : 0 ≤ midTerm k R m := by
  unfold midTerm
  exact Finset.sum_nonneg fun b _ => by positivity

theorem frob2_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frob2 B := by
  unfold frob2
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem sqrt_pow_le {u R : ℝ} (hu : 0 ≤ u) (hR : 0 ≤ R) (huR : u ≤ R ^ 2) {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (u ^ k) ≤ u * R ^ (k - 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : u ^ k = u ^ 2 * u ^ (k - 2) := by rw [← pow_add]; congr 1; omega
  have e2 : (u * R ^ (k - 2)) ^ 2 = u ^ 2 * (R ^ 2) ^ (k - 2) := by ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huR _) (by positivity)

/-- Degrees `5 ≤ k ≤ 12` (in fact any `k ≥ 2`): the second bound of Corollary 6.4. -/
theorem mid_bound (hts : TailSStatement) (henvE : EnvelopeEStatement) {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (hrow0 : ∀ i, ∑ j, B i j = 0)
    (hcol0 : ∀ j, ∑ i, B i j = 0) {R m : ℝ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hrow : ∀ i, ∑ j, B i j ^ 2 ≤ m ^ 2) (hfrob : frob2 B ≤ R ^ 2) :
    aCoef n k * |tupleSum k B| / k.factorial ≤ frob2 B * (aCoef n k * cE k * midTerm k R m) := by
  have h := hts n k B (Real.sqrt ((Real.exp 1 / k) ^ k)) (m ^ 2) (R ^ 2) hk hkn hrow0 hcol0
    (henvE n k hk hkn) hrow hfrob
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hE : Real.sqrt ((Real.exp 1 / k) ^ k) ≤ cE k := by
    unfold cE
    apply Real.sqrt_le_sqrt
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ hk0 (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hsum : ∑ b ∈ Icc 1 (k / 2),
      (Spart b k : ℝ) / aCoef n b * Real.sqrt (m ^ 2) ^ (k - 2 * b) * (R ^ 2) ^ (b - 1)
      ≤ midTerm k R m := by
    unfold midTerm
    apply Finset.sum_le_sum
    intro b hb
    have hb' := mem_Icc.mp hb
    have hbk : 2 * b ≤ k := by have := Nat.div_mul_le_self k 2; omega
    rw [Real.sqrt_sq hm, ← pow_mul, show 2 * (b - 1) = 2 * b - 2 by omega]
    have h1 : (Spart b k : ℝ) / aCoef n b ≤ (Spart b k : ℝ) :=
      div_le_self (by positivity) (aCoef_ge_one (by omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
      (by positivity)
  have hs0 : 0 ≤ ∑ b ∈ Icc 1 (k / 2),
      (Spart b k : ℝ) / aCoef n b * Real.sqrt (m ^ 2) ^ (k - 2 * b) * (R ^ 2) ^ (b - 1) := by
    apply Finset.sum_nonneg
    intro b _
    have : 0 ≤ aCoef n b := by unfold aCoef; positivity
    positivity
  have h2 : Real.sqrt ((Real.exp 1 / k) ^ k) * ∑ b ∈ Icc 1 (k / 2),
      (Spart b k : ℝ) / aCoef n b * Real.sqrt (m ^ 2) ^ (k - 2 * b) * (R ^ 2) ^ (b - 1)
      ≤ cE k * midTerm k R m :=
    mul_le_mul hE hsum hs0 (cE_nonneg k)
  have ha : 0 ≤ aCoef n k := by unfold aCoef; positivity
  calc aCoef n k * |tupleSum k B| / k.factorial
      = aCoef n k * (|tupleSum k B| / k.factorial) := by rw [mul_div_assoc]
    _ ≤ aCoef n k * (frob2 B * (cE k * midTerm k R m)) :=
        mul_le_mul_of_nonneg_left
          (h.trans (mul_le_mul_of_nonneg_left h2 (frob2_nonneg B))) ha
    _ = _ := by ring

/-- Degrees `k ≥ 13`: the envelope. -/
theorem high_bound (henv : EnvelopeStatement) {n k : ℕ} (hn : 200 ≤ n) (hk : 13 ≤ k)
    (hkn : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (hrow0 : ∀ i, ∑ j, B i j = 0)
    (hcol0 : ∀ j, ∑ i, B i j = 0) {R : ℝ} (hR : 0 ≤ R) (hfrob : frob2 B ≤ R ^ 2) :
    aCoef n k * |tupleSum k B| / k.factorial
      ≤ frob2 B * (3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * R ^ (k - 2)
        + if 100 ≤ k then 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * R ^ (k - 2) else 0) := by
  have h := henv n k B (by omega) hkn hrow0 hcol0
  have hs := sqrt_pow_le (frob2_nonneg B) hR hfrob (k := k) (by omega)
  have hf := frob2_nonneg B
  by_cases h2 : 2 * k ≤ n
  · simp only [h2, ↓reduceIte] at h
    have h3 : 3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * Real.sqrt (frob2 B ^ k)
        ≤ 3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * (frob2 B * R ^ (k - 2)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h4 : 0 ≤ frob2 B *
        (if 100 ≤ k then 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * R ^ (k - 2) else 0) := by
      apply mul_nonneg hf
      split_ifs <;> positivity
    rw [mul_add]
    calc aCoef n k * |tupleSum k B| / k.factorial
        ≤ 3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * (frob2 B * R ^ (k - 2)) := h.trans h3
      _ = frob2 B * (3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * R ^ (k - 2)) := by ring
      _ ≤ _ := le_add_of_nonneg_right h4
  · simp only [h2, ↓reduceIte] at h
    have hk100 : 100 ≤ k := by omega
    simp only [hk100, ↓reduceIte]
    have h3 : 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * Real.sqrt (frob2 B ^ k)
        ≤ 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * (frob2 B * R ^ (k - 2)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h4 : 0 ≤ frob2 B * (3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * R ^ (k - 2)) := by positivity
    rw [mul_add]
    calc aCoef n k * |tupleSum k B| / k.factorial
        ≤ 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * (frob2 B * R ^ (k - 2)) := h.trans h3
      _ = frob2 B * (3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * R ^ (k - 2)) := by ring
      _ ≤ _ := le_add_of_nonneg_left h4

/-- The sum of the terms of degree `≥ 5`. -/
theorem tail_sum_le (hts : TailSStatement) (henvE : EnvelopeEStatement) (henv : EnvelopeStatement)
    {n : ℕ} (hn : 200 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (hrow0 : ∀ i, ∑ j, B i j = 0)
    (hcol0 : ∀ j, ∑ i, B i j = 0) {R m : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1 / 3) (hm : 0 ≤ m)
    (hrow : ∀ i, ∑ j, B i j ^ 2 ≤ m ^ 2) (hfrob : frob2 B ≤ R ^ 2) :
    ∑ k ∈ Icc 5 n, aCoef n k * |tupleSum k B| / k.factorial
      ≤ frob2 B * (∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k R m
        + Fg (361 / 100) (5 / 3) 13 R + Fg 10 (12 / 5) 100 R) := by
  have hf := frob2_nonneg B
  have hsplit : ∑ k ∈ Icc 5 n, aCoef n k * |tupleSum k B| / k.factorial
      = ∑ k ∈ Icc 5 12, aCoef n k * |tupleSum k B| / k.factorial
        + ∑ k ∈ Icc 13 n, aCoef n k * |tupleSum k B| / k.factorial := by
    rw [← Finset.Ico_add_one_right_eq_Icc 5 n, ← Finset.Ico_add_one_right_eq_Icc 5 12,
      ← Finset.Ico_add_one_right_eq_Icc 13 n]
    exact (Finset.sum_Ico_consecutive _ (by norm_num) (by omega)).symm
  have h1 : ∑ k ∈ Icc 5 12, aCoef n k * |tupleSum k B| / k.factorial
      ≤ frob2 B * ∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k R m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := mem_Icc.mp hk
    exact mid_bound hts henvE (by omega) (by omega) B hrow0 hcol0 hR hm hrow hfrob
  have h2 : ∑ k ∈ Icc 13 n, aCoef n k * |tupleSum k B| / k.factorial
      ≤ frob2 B * (∑ k ∈ Icc 13 n, 3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * R ^ (k - 2)
        + ∑ k ∈ Icc 13 n,
          if 100 ≤ k then 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * R ^ (k - 2) else 0) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := mem_Icc.mp hk
    exact high_bound henv hn hk'.1 hk'.2 B hrow0 hcol0 hR hfrob
  have h3 : ∑ k ∈ Icc 13 n, 3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * R ^ (k - 2)
      ≤ Fg (361 / 100) (5 / 3) 13 R :=
    geo_tail (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR (by norm_num; nlinarith)
  have h4 : (∑ k ∈ Icc 13 n,
      if 100 ≤ k then 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * R ^ (k - 2) else 0)
      ≤ Fg 10 (12 / 5) 100 R := by
    rw [← Finset.sum_filter]
    have hsub : (Icc 13 n).filter (fun k => 100 ≤ k) ⊆ Icc 100 n := by
      intro k hk
      rw [Finset.mem_filter, mem_Icc] at hk
      exact mem_Icc.mpr ⟨hk.2, hk.1.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity).trans ?_
    exact geo_tail (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR
      (by norm_num; nlinarith)
  rw [hsplit]
  calc _ ≤ frob2 B * ∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k R m
        + frob2 B * (∑ k ∈ Icc 13 n, 3 * Real.sqrt k * (5 / 3 : ℝ) ^ k * R ^ (k - 2)
          + ∑ k ∈ Icc 13 n,
            if 100 ≤ k then 3 * Real.sqrt k * (12 / 5 : ℝ) ^ k * R ^ (k - 2) else 0) :=
        add_le_add h1 h2
    _ ≤ frob2 B * ∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k R m
        + frob2 B * (Fg (361 / 100) (5 / 3) 13 R + Fg 10 (12 / 5) 100 R) := by
        gcongr
    _ = _ := by ring

/-- Lemma 7.3 (loss). -/
theorem loss (hexp : ExpansionStatement) (hfa : FloorAStatement) (hts : TailSStatement)
    (henvE : EnvelopeEStatement) (henv : EnvelopeStatement) {n : ℕ} (hn : 200 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) {R m : ℝ} (hR : 0 ≤ R)
    (hR1 : R ≤ 1 / 3) (hm : 0 ≤ m) (hr : uOf n (cost U) ≤ R ^ 2)
    (hrow : ∀ i, ∑ j, Bmat n U i j ^ 2 ≤ m ^ 2) (hcol : ∀ j, ∑ i, Bmat n U i j ^ 2 ≤ m ^ 2) :
    1 + uOf n (cost U) * (aCoef n 2 / 2 - Lloss n R m)
      ≤ (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial) := by
  have h1 := hexp n U (by omega) hU
  obtain ⟨h3, h4⟩ := hfa n U (m ^ 2) (by omega) hU hrow hcol
  have hfrob : frob2 (Bmat n U) = uOf n (cost U) := Bmat_energy (by omega) U hU
  have hu0 : 0 ≤ uOf n (cost U) := by rw [← hfrob]; exact frob2_nonneg _
  have hsum := tail_sum_le hts henvE henv hn (Bmat n U) (Bmat_row_sum (by omega) U hU)
    (Bmat_col_sum (by omega) U hU) hR hR1 hm hrow (by rw [hfrob]; exact hr)
  rw [hfrob] at hsum
  have ha3 : 0 ≤ aCoef n 3 := by unfold aCoef; positivity
  have ha4 : 0 ≤ aCoef n 4 := by unfold aCoef; positivity
  have h3' := mul_le_mul_of_nonneg_left h3 ha3
  have h4' := mul_le_mul_of_nonneg_left h4 ha4
  have h5 : 0 ≤ aCoef n 4 * (uOf n (cost U) * (uOf n (cost U) / 8)) := by positivity
  unfold Lloss
  generalize uOf n (cost U) = u at *
  generalize tupleSum 3 (Bmat n U) / 6 = T3 at *
  generalize tupleSum 4 (Bmat n U) / 24 = T4 at *
  generalize ∑ k ∈ Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial = S at *
  generalize ∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k R m = M at *
  have e1 : aCoef n 3 * -(2 * u / (3 * (n : ℝ))) = -(u * (2 * aCoef n 3 / (3 * (n : ℝ)))) := by
    ring
  have e2 : u * (aCoef n 2 / 2 - (2 * aCoef n 3 / (3 * (n : ℝ)) + 5 / 4 * aCoef n 4 * m ^ 2 + M
      + Fg (361 / 100) (5 / 3) 13 R + Fg 10 (12 / 5) 100 R))
      = aCoef n 2 * u / 2 - u * (2 * aCoef n 3 / (3 * (n : ℝ)))
        - (aCoef n 4 * (u * (5 * m ^ 2 / 4)))
        - u * (M + Fg (361 / 100) (5 / 3) 13 R + Fg 10 (12 / 5) 100 R) := by ring
  have e3 : aCoef n 4 * (u * (u / 8 - 5 * m ^ 2 / 4))
      = aCoef n 4 * (u * (u / 8)) - aCoef n 4 * (u * (5 * m ^ 2 / 4)) := by ring
  rw [e1] at h3'
  rw [e3] at h4'
  rw [e2]
  linarith

/-! ## Scaling -/

/-- `𝓛` without its cubic term, at `n = 200`. -/
noncomputable def Lrest (R m : ℝ) : ℝ :=
  5 / 4 * A 4 * m ^ 2 + ∑ k ∈ Icc 5 12, A k * cE k * midTerm k R m
    + Fg (361 / 100) (5 / 3) 13 R + Fg 10 (12 / 5) 100 R

theorem midTerm_scale {k : ℕ} (hk : 2 ≤ k) (R m s : ℝ) :
    midTerm k (R * s) (m * s) = s ^ (k - 2) * midTerm k R m := by
  unfold midTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' := mem_Icc.mp hb
  have hbk : 2 * b ≤ k := by have := Nat.div_mul_le_self k 2; omega
  have e : s ^ (k - 2) = s ^ (k - 2 * b) * s ^ (2 * b - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [e, mul_pow, mul_pow]
  ring

theorem Fg_scale {sc b : ℝ} {c : ℕ} (hc : 4 ≤ c) (hsc : 0 ≤ sc) (hb : 0 ≤ b) {R s : ℝ}
    (hR : 0 ≤ R) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hρ : b * R * (1 + 1 / (2 * (c : ℝ))) < 1) :
    Fg sc b c (R * s) ≤ s ^ 2 * Fg sc b c R := by
  unfold Fg
  rw [← mul_div_assoc]
  have hc0 : (0 : ℝ) ≤ 1 + 1 / (2 * (c : ℝ)) := by positivity
  have h1 : s ^ (c - 2) ≤ s ^ 2 := pow_le_pow_of_le_one hs hs1 (by omega)
  apply div_le_div₀ (by positivity) _ (by linarith)
  · have : b * (R * s) * (1 + 1 / (2 * (c : ℝ))) ≤ b * R * (1 + 1 / (2 * (c : ℝ))) := by
      have : b * (R * s) ≤ b * R := by
        apply mul_le_mul_of_nonneg_left _ hb
        nlinarith
      exact mul_le_mul_of_nonneg_right this hc0
    linarith
  · rw [mul_pow]
    calc 3 * sc * b ^ c * (R ^ (c - 2) * s ^ (c - 2))
        = (3 * sc * b ^ c * R ^ (c - 2)) * s ^ (c - 2) := by ring
      _ ≤ (3 * sc * b ^ c * R ^ (c - 2)) * s ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

theorem Lloss_scale {n : ℕ} (hn : 200 ≤ n) {R m s : ℝ} (hR : 0 ≤ R) (hR1 : R ≤ 1 / 3)
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Lloss n (R * s) (m * s) ≤ 2 * aCoef n 3 / (3 * (n : ℝ)) + s ^ 2 * Lrest R m := by
  unfold Lloss Lrest
  have h4 : 5 / 4 * aCoef n 4 * (m * s) ^ 2 ≤ s ^ 2 * (5 / 4 * A 4 * m ^ 2) := by
    have := aCoef_le_A hn (k := 4) (by norm_num)
    have h0 : 0 ≤ 5 / 4 * (m * s) ^ 2 := by positivity
    calc 5 / 4 * aCoef n 4 * (m * s) ^ 2 = aCoef n 4 * (5 / 4 * (m * s) ^ 2) := by ring
      _ ≤ A 4 * (5 / 4 * (m * s) ^ 2) := mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  have hmid : ∑ k ∈ Icc 5 12, aCoef n k * cE k * midTerm k (R * s) (m * s)
      ≤ s ^ 2 * ∑ k ∈ Icc 5 12, A k * cE k * midTerm k R m := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := mem_Icc.mp hk
    rw [midTerm_scale (by omega)]
    have h1 : s ^ (k - 2) ≤ s ^ 2 := pow_le_pow_of_le_one hs hs1 (by omega)
    have h2 := aCoef_le_A hn (k := k) (by omega)
    have h3 := midTerm_nonneg k hR hm
    have h5 := cE_nonneg k
    have ha : 0 ≤ aCoef n k := by unfold aCoef; positivity
    calc aCoef n k * cE k * (s ^ (k - 2) * midTerm k R m)
        = aCoef n k * (cE k * midTerm k R m * s ^ (k - 2)) := by ring
      _ ≤ A k * (cE k * midTerm k R m * s ^ 2) := by
          apply mul_le_mul h2 _ (by positivity) (A_nonneg (by omega))
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hF1 : Fg (361 / 100) (5 / 3) 13 (R * s) ≤ s ^ 2 * Fg (361 / 100) (5 / 3) 13 R :=
    Fg_scale (by norm_num) (by norm_num) (by norm_num) hR hs hs1 (by norm_num; nlinarith)
  have hF2 : Fg 10 (12 / 5) 100 (R * s) ≤ s ^ 2 * Fg 10 (12 / 5) 100 R :=
    Fg_scale (by norm_num) (by norm_num) (by norm_num) hR hs hs1 (by norm_num; nlinarith)
  rw [mul_add, mul_add, mul_add]
  linarith

end Large
end Structural
end Minc24
