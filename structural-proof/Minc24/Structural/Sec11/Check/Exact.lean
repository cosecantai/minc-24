/-
Section 11, "Blocks": soundness of the checker for the exact coupling certificates
(orders 9 and 10).
-/
import Minc24.Structural.Sec11.Check.PosInj
import Minc24.Structural.Sec11.Check.Core

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-! ### The distribution given by the counts -/

/-- The count of the injection `l`. -/
def cntOf : List (List ℕ) → List ℕ → List ℕ → ℕ
  | p :: P, c :: cs, l => if p = l then c else cntOf P cs l
  | _, _, _ => 0

theorem cntOf_eq_zero (P : List (List ℕ)) (cs : List ℕ) (l : List ℕ) (h : l ∉ P) :
    cntOf P cs l = 0 := by
  induction P generalizing cs with
  | nil => simp [cntOf]
  | cons p P ih =>
    cases cs with
    | nil => simp [cntOf]
    | cons c cs =>
      rw [cntOf, ite_eq_right (fun hp => h (by simp [hp])), ih cs (fun hl => h (by simp [hl]))]

/-- The function given by a list. -/
def toInj {n : ℕ} (hn : 0 < n) (r : ℕ) (l : List ℕ) : Fin r → Fin n :=
  fun a => ⟨l.getD a 0 % n, Nat.mod_lt _ hn⟩

/-- The list of the values of a function. -/
def keyOf {r n : ℕ} (φ : Fin r → Fin n) : List ℕ := List.ofFn fun a => (φ a : ℕ)

theorem keyOf_toInj {n : ℕ} (hn : 0 < n) (r : ℕ) (l : List ℕ) (hl : l.length = r)
    (hlt : ∀ x ∈ l, x < n) : keyOf (toInj hn r l) = l := by
  apply List.ext_getElem
  · simp [keyOf, hl]
  · intro i h1 h2
    simp only [keyOf, List.getElem_ofFn, toInj]
    rw [List.getD_eq_getElem _ _ h2, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem h2))]

theorem toInj_keyOf {n : ℕ} (hn : 0 < n) {r : ℕ} (φ : Fin r → Fin n) :
    toInj hn r (keyOf φ) = φ := by
  funext a
  apply Fin.ext
  simp only [toInj, keyOf]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, Nat.mod_eq_of_lt (φ a).2]

theorem keyOf_eq_iff {n : ℕ} (hn : 0 < n) {r : ℕ} (l : List ℕ) (hl : l.length = r)
    (hlt : ∀ x ∈ l, x < n) (φ : Fin r → Fin n) : l = keyOf φ ↔ φ = toInj hn r l :=
  ⟨fun h => by rw [h, toInj_keyOf], fun h => by rw [h, keyOf_toInj hn r l hl hlt]⟩

/-- Sums over all functions of quantities that depend on the count. -/
theorem sum_cntOf {r n : ℕ} (hn : 0 < n) (F : (Fin r → Fin n) → ℕ → ℝ) (hF : ∀ φ, F φ 0 = 0) :
    ∀ (P : List (List ℕ)) (cs : List ℕ), P.Nodup →
      (∀ l ∈ P, l.length = r ∧ ∀ x ∈ l, x < n) →
      ∑ φ, F φ (cntOf P cs (keyOf φ))
        = (List.zipWith (fun l c => F (toInj hn r l) c) P cs).sum := by
  intro P
  induction P with
  | nil => intro cs _ _; simp [cntOf, hF]
  | cons p P ih =>
    intro cs hnd hv
    cases cs with
    | nil => simp [cntOf, hF]
    | cons c cs =>
      rw [List.nodup_cons] at hnd
      obtain ⟨hp, hpl⟩ := hv p (by simp)
      rw [List.zipWith_cons_cons, List.sum_cons,
        ← ih cs hnd.2 (fun l hl => hv l (by simp [hl]))]
      have key : ∀ φ, F φ (cntOf (p :: P) (c :: cs) (keyOf φ))
          = (if φ = toInj hn r p then F (toInj hn r p) c else 0)
            + F φ (cntOf P cs (keyOf φ)) := by
        intro φ
        rw [cntOf]
        by_cases h : φ = toInj hn r p
        · have h' : p = keyOf φ := (keyOf_eq_iff hn p hp hpl φ).mpr h
          rw [ite_eq_left h', ite_eq_left h, ← h', cntOf_eq_zero P cs p hnd.1, hF, add_zero, h]
        · have h' : ¬ p = keyOf φ := fun h' => h ((keyOf_eq_iff hn p hp hpl φ).mp h')
          rw [ite_eq_right h', ite_eq_right h, zero_add]
      simp_rw [key]
      rw [Finset.sum_add_distrib]
      simp

theorem zipWith_marg {r n : ℕ} (hn : 0 < n) (a : Fin r) (j : Fin n) :
    ∀ (P : List (List ℕ)) (cs : List ℕ), (∀ l ∈ P, l.length = r ∧ ∀ x ∈ l, x < n) →
      (List.zipWith (fun l c => if toInj hn r l a = j then ((c : ℕ) : ℝ) else 0) P cs).sum
        = (margN a j P cs : ℝ) := by
  intro P
  induction P with
  | nil => intro cs _; simp [margN]
  | cons l P ih =>
    intro cs hv
    cases cs with
    | nil => simp [margN]
    | cons c cs =>
      obtain ⟨hl, hlt⟩ := hv l (by simp)
      have ha : (a : ℕ) < l.length := by rw [hl]; exact a.2
      have hiff : toInj hn r l a = j ↔ l.getD a 0 = j := by
        rw [Fin.ext_iff]
        simp only [toInj]
        rw [Nat.mod_eq_of_lt (hlt _ (getD_mem_of_lt l 0 a ha))]
      rw [List.zipWith_cons_cons, List.sum_cons, ih cs (fun l' hl' => hv l' (by simp [hl'])),
        margN]
      by_cases h : l.getD a 0 = j
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; push_cast; ring
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; push_cast; ring

theorem zipWith_snd (g : ℕ → ℝ) : ∀ (P : List (List ℕ)) (cs : List ℕ), P.length = cs.length →
    (List.zipWith (fun _ c => g c) P cs).sum = (cs.map g).sum := by
  intro P
  induction P with
  | nil => intro cs h; cases cs with
    | nil => simp
    | cons c cs => simp at h
  | cons p P ih =>
    intro cs h
    cases cs with
    | nil => simp at h
    | cons c cs =>
      rw [List.zipWith_cons_cons, List.sum_cons, ih cs (by simpa using h), List.map_cons,
        List.sum_cons]

/-! ### The logarithmic inequality -/

theorem counts_bound (k N : ℕ) (hN : 1 ≤ N) : ∀ cs : List ℕ,
    (k : ℝ) * ((vsum cs : ℝ) * (logLo N : ℝ)) - k * (sumMap (fun c => c * logHiK 5 c) cs : ℝ)
      ≤ N * k * LS * (-(cs.map fun c : ℕ => ((c : ℝ) / N) * Real.log ((c : ℝ) / N)).sum) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have a1 := logLo_le N hN
  intro cs
  induction cs with
  | nil => simp [vsum, sumMap]
  | cons c cs ih =>
    have step : (k : ℝ) * ((c : ℝ) * (logLo N : ℝ)) - k * ((c : ℝ) * (logHiK 5 c : ℝ))
        ≤ N * k * LS * (-(((c : ℝ) / N) * Real.log ((c : ℝ) / N))) := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · simp [h0]
      · have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hpos
        have a2 := le_logHiK 5 c hpos
        rw [Real.log_div hcR.ne' hNR.ne']
        have e : (N : ℝ) * k * LS * (-(((c : ℝ) / N) * (Real.log c - Real.log N)))
            = k * c * (LS * Real.log N) - k * c * (LS * Real.log c) := by
          field_simp
          ring
        rw [e]
        have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ (k : ℝ) * c)
        have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ (k : ℝ) * c)
        linarith
    simp only [vsum, sumMap, List.map_cons, List.sum_cons]
    push_cast
    linarith

theorem plogp_bound (k N : ℕ) (hk : 1 ≤ k) {r n : ℕ} (u : Fin r → Fin n → ℕ) :
    (N : ℝ) * ((∑ a, ∑ j, u a j * logLo (u a j) : ℕ) : ℝ)
        - N * (((∑ a, ∑ j, u a j : ℕ) : ℝ) * (logHi k : ℝ))
      ≤ N * k * LS * ∑ a, ∑ j, ((u a j : ℝ) / k) * Real.log ((u a j : ℝ) / k) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have a2 := le_logHi k hk
  have key : ∀ a j, (u a j : ℝ) * (logLo (u a j) : ℝ) - (u a j : ℝ) * (logHi k : ℝ)
      ≤ k * LS * (((u a j : ℝ) / k) * Real.log ((u a j : ℝ) / k)) := by
    intro a j
    rcases Nat.eq_zero_or_pos (u a j) with h0 | hpos
    · simp [h0]
    · have huR : (0 : ℝ) < (u a j : ℝ) := by exact_mod_cast hpos
      have a1 := logLo_le (u a j) hpos
      rw [Real.log_div huR.ne' hkR.ne']
      have e : (k : ℝ) * LS * (((u a j : ℝ) / k) * (Real.log (u a j) - Real.log k))
          = u a j * (LS * Real.log (u a j)) - u a j * (LS * Real.log k) := by
        field_simp
      rw [e]
      have b1 := mul_le_mul_of_nonneg_left a1 huR.le
      have b2 := mul_le_mul_of_nonneg_left a2 huR.le
      linarith
  have hsum : ∑ a, ∑ j, ((u a j : ℝ) * (logLo (u a j) : ℝ) - (u a j : ℝ) * (logHi k : ℝ))
      ≤ ∑ a, ∑ j, (k : ℝ) * LS * (((u a j : ℝ) / k) * Real.log ((u a j : ℝ) / k)) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => key a j
  have e1 : ∑ a, ∑ j, ((u a j : ℝ) * (logLo (u a j) : ℝ) - (u a j : ℝ) * (logHi k : ℝ))
      = ((∑ a, ∑ j, u a j * logLo (u a j) : ℕ) : ℝ)
        - ((∑ a, ∑ j, u a j : ℕ) : ℝ) * (logHi k : ℝ) := by
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_mul]
  have e2 : ∑ a, ∑ j, (k : ℝ) * LS * (((u a j : ℝ) / k) * Real.log ((u a j : ℝ) / k))
      = k * LS * ∑ a, ∑ j, ((u a j : ℝ) / k) * Real.log ((u a j : ℝ) / k) := by
    simp only [Finset.mul_sum]
  rw [e1, e2] at hsum
  have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
  linarith

/-! ### Soundness -/

theorem checkExact_sound_aux (hBlock : BlockVdwStatement) (n N : ℕ) (B : List (List ℕ))
    (counts : List ℕ) (h : checkExact n N B counts = true) {r : ℕ}
    (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (hU : LineSum U (n - 1)) (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) :
    numDerangements n < U.permanent := by
  unfold checkExact at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, shapeOK_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hr1⟩, hrn⟩, hN⟩, hBs⟩, hmarg⟩, hlt⟩ := h
  obtain ⟨hlen, hm⟩ := margOK_sound n N B counts hBs hmarg
  have hBl := hB.1
  rw [hBl] at hr1 hrn hlt hm
  have hn0 : 0 < n := by omega
  have hk1 : 1 ≤ n - 1 := by omega
  have hkR : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hvalid : ∀ l ∈ posInj n B, l.length = r ∧ ∀ x ∈ l, x < n := fun l hl =>
    ⟨by rw [(posInj_mem n B l hl).1, hBl], (posInj_mem n B l hl).2.1⟩
  have hnd : (posInj n B).Nodup := posInj_nodup n B
  set ν : (Fin r → Fin n) → ℝ :=
    fun φ => (cntOf (posInj n B) counts (keyOf φ) : ℝ) / N with hν
  have hν0 : ∀ φ, 0 ≤ ν φ := fun φ => div_nonneg (Nat.cast_nonneg _) hNR.le
  have hνinj : ∀ φ, ν φ ≠ 0 → Function.Injective φ := by
    intro φ hφ
    have h1 : keyOf φ ∈ posInj n B := by
      by_contra hc
      apply hφ
      simp only [hν]
      rw [cntOf_eq_zero _ counts _ hc]
      simp
    have h2 := (posInj_mem n B _ h1).2.2
    rw [keyOf, List.nodup_ofFn] at h2
    exact fun a b hab => h2 (by simp [hab])
  have hνm : ∀ a j, ∑ φ with φ a = j, ν φ = (U (ρ a) j : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    intro a j
    have h1 := sum_cntOf hn0 (fun φ c => if φ a = j then ((c : ℕ) : ℝ) else 0)
      (by intro φ; simp) (posInj n B) counts hnd hvalid
    rw [zipWith_marg hn0 a j _ counts hvalid] at h1
    have h2 := hm a a.2 j j.2
    rw [hB.2 a j] at h2
    have h3 : ((n - 1 : ℕ) : ℝ) * (margN a j (posInj n B) counts : ℝ) = N * (U (ρ a) j : ℝ) := by
      exact_mod_cast h2
    simp only [hν]
    rw [← Finset.sum_div, Finset.sum_filter, h1, div_eq_div_iff hNR.ne' hkR.ne']
    linarith
  have hνsum : ∑ φ, ν φ = 1 := by
    have a0 : Fin r := ⟨0, by omega⟩
    rw [← Finset.sum_fiberwise (s := univ) (g := fun φ : Fin r → Fin n => φ a0) (f := ν)]
    simp_rw [hνm a0]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.1 (ρ a0), div_self hkR.ne']
  -- the entropy term
  have hsplit := entropy_split (fun a j => (U (ρ a) j : ℝ) / ((n - 1 : ℕ) : ℝ)) ν hν0 hνm
  have hent : ∑ φ, ν φ * Real.log (ν φ)
      = (counts.map fun c : ℕ => ((c : ℝ) / N) * Real.log ((c : ℝ) / N)).sum := by
    have h1 := sum_cntOf hn0 (fun _ c => ((c : ℝ) / N) * Real.log ((c : ℝ) / N))
      (by intro φ; simp) (posInj n B) counts hnd hvalid
    rw [zipWith_snd _ _ counts hlen] at h1
    exact h1
  rw [Nat.add_assoc, Nat.add_assoc] at hlt
  refine block_final hBlock hn hrn U ρ hU hρ B hB hBs ν hν0 hνinj hνsum hνm _ hsplit.ge N hN
    _ _ hlt ?_
  rw [hent]
  have e1 : sumMap2 (fun x => x * logLo x) B
      = ∑ a : Fin r, ∑ j : Fin n, U (ρ a) j * logLo (U (ρ a) j) := by
    rw [sumMap2_eq_fin _ n B hBs r hBl]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [toFn_apply, hB.2 a j]
  have e2 : sumMap2 (fun x => x) B = ∑ a : Fin r, ∑ j : Fin n, U (ρ a) j := by
    rw [sumMap2_eq_fin _ n B hBs r hBl]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [toFn_apply, hB.2 a j]
  rw [e1, e2]
  have b1 := plogp_bound (n - 1) N hk1 (fun (a : Fin r) (j : Fin n) => U (ρ a) j)
  have b2 := counts_bound (n - 1) N hN counts
  push_cast at b1 b2 ⊢
  linarith

end Sec11
end Structural
end Minc24
