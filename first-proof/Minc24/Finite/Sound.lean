/-
Soundness of the checker: an accepted band cannot contain the half-cost of a matrix with
`per U ≤ D_n`, hence `checkOrder n = true` implies the strict theorem at order `n`.
-/
import Minc24.Finite.OpBounds
import Minc24.Finite.TailEval

open Finset

namespace Minc24
namespace Finite

/-! ### The parameter `q` -/

/-- The real version of `qQ`. -/
noncomputable def qR (n : ℕ) (H s : ℝ) : ℝ :=
  ((n : ℝ) * (((n : ℝ) - 1) / n) ^ 2 + 4 * (((n : ℝ) - 1) / n) * H + 4 * s)
    / (((n : ℝ) - 1) ^ 2 * (((n : ℝ) - 1) + 2 * H))

theorem qQ_cast (n : ℕ) (H s : ℚ) : ((qQ n H s : ℚ) : ℝ) = qR n H s := by
  unfold qQ qR
  push_cast
  rfl

theorem qQ_nonneg {n : ℕ} (hn : 1 ≤ n) {H s : ℚ} (hH : 0 ≤ H) (hs : 0 ≤ s) : 0 ≤ qQ n H s := by
  have h1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  unfold qQ
  generalize (n : ℚ) - 1 = d at h1 ⊢
  positivity

theorem energy_sq_le {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℕ) (H : ℕ) (hf : ∑ i, f i = H) (s : ℝ)
    (hs : ((∑ i, f i ^ 2 : ℕ) : ℝ) ≤ s) :
    ∑ i, ((((n : ℝ) - 1) / n + 2 * (f i : ℝ)) / ((n : ℝ) - 1) ^ 2) ^ 2
      ≤ qR n H s * uOf n H := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have e1 : ∀ i, ((((n : ℝ) - 1) / n + 2 * (f i : ℝ)) / ((n : ℝ) - 1) ^ 2) ^ 2
      = ((((n : ℝ) - 1) / n) ^ 2 + 4 * (((n : ℝ) - 1) / n) * (f i : ℝ) + 4 * (f i : ℝ) ^ 2)
        / ((n : ℝ) - 1) ^ 4 := by
    intro i; field_simp; ring
  simp_rw [e1]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum : ∑ i, (f i : ℝ) = H := by
    rw [← hf]; push_cast; rfl
  have hsq : ∑ i, (f i : ℝ) ^ 2 ≤ s := by
    push_cast at hs; exact hs
  rw [hsum]
  have e2 : qR n H s * uOf n H
      = ((n : ℝ) * (((n : ℝ) - 1) / n) ^ 2 + 4 * (((n : ℝ) - 1) / n) * H + 4 * s)
        / ((n : ℝ) - 1) ^ 4 := by
    have hdH : ((n : ℝ) - 1) + 2 * H ≠ 0 := by linarith
    unfold qR uOf
    field_simp
  rw [e2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem qR_mono {n : ℕ} (hn : 2 ≤ n) {H H' m κ : ℝ} (hH : 0 ≤ H) (hHH' : H ≤ H')
    (hκ : 8 * κ ≤ 4 * m * ((n : ℝ) - 1) + 2 * (((n : ℝ) - 1) / n) * ((n : ℝ) - 1)) :
    qR n H (m * H + κ) ≤ qR n H' (m * H' + κ) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have e : ∀ X : ℝ, 0 ≤ X → qR n X (m * X + κ) = 1 / ((n : ℝ) - 1) ^ 2
      * ((((n : ℝ) * (((n : ℝ) - 1) / n) ^ 2 + 4 * κ) + (4 * (((n : ℝ) - 1) / n) + 4 * m) * X)
        / (((n : ℝ) - 1) + 2 * X)) := by
    intro X hX
    have hdX : ((n : ℝ) - 1) + 2 * X ≠ 0 := by linarith
    unfold qR
    field_simp
    ring
  rw [e H hH, e H' (hH.trans hHH')]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply linfrac_mono hd hH hHH'
  have e3 : (n : ℝ) * (((n : ℝ) - 1) / n) ^ 2 = (((n : ℝ) - 1) / n) * ((n : ℝ) - 1) := by
    field_simp
  rw [e3]
  linarith

theorem Side.q_le {n K : ℕ} {c : ℕ → ℕ} {f : Fin n → ℕ} {H : ℕ} (hs : Side n K c f H)
    (hn : 5 ≤ n) (hK : 1 ≤ K) {lo hi : ℕ} (hlo : lo ≤ H) (hhi : H ≤ hi) :
    ∑ i, ((((n : ℝ) - 1) / n + 2 * (f i : ℝ)) / ((n : ℝ) - 1) ^ 2) ^ 2
      ≤ ((qQ n hi (sqB n K c lo hi) : ℚ) : ℝ) * uOf n H := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (0 : ℝ) ≤ ((n : ℝ) - 1) / n := by positivity
  have hu : 0 ≤ uOf n H := (uOf_pos (by omega) H).le
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hHhi : (H : ℝ) ≤ hi := by exact_mod_cast hhi
  rw [qQ_cast]
  by_cases hr : refinedB n K c lo = true
  · have hsq := refined_sumsq f (hs.refined hlo hr).1 (hs.refined hlo hr).2
    rw [hs.sum_eq] at hsq
    have h1 := energy_sq_le (by omega) f H hs.sum_eq ((1 : ℝ) * H + 2) (by exact_mod_cast (by omega))
    have h2 : qR n H (1 * H + 2) ≤ qR n hi (1 * hi + 2) := by
      apply qR_mono (by omega) hH0 hHhi
      nlinarith
    have e : ((sqB n K c lo hi : ℕ) : ℚ) = ((hi + 2 : ℕ) : ℚ) := by
      unfold sqB; simp only [hr, ↓reduceIte]
    rw [e]
    push_cast
    have e' : ((hi : ℝ) + 2) = 1 * (hi : ℝ) + 2 := by ring
    rw [e']
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hu)
  · have hsq := hs.sumsq_le hK hhi
    have h1 := energy_sq_le (by omega) f H hs.sum_eq (((min hi (c 1) : ℕ) : ℝ) * H + 0)
      (by rw [add_zero]; exact_mod_cast hsq)
    have h2 : qR n H (((min hi (c 1) : ℕ) : ℝ) * H + 0)
        ≤ qR n hi (((min hi (c 1) : ℕ) : ℝ) * hi + 0) := by
      apply qR_mono (by omega) hH0 hHhi
      have : (0 : ℝ) ≤ ((min hi (c 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg this hd.le, mul_nonneg hx hd.le]
    have e : ((sqB n K c lo hi : ℕ) : ℚ) = ((min hi (c 1) * hi : ℕ) : ℚ) := by
      unfold sqB; simp only [hr, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    push_cast
    have e' : ((min (hi : ℝ) (c 1 : ℝ)) * (hi : ℝ)) = (min (hi : ℝ) (c 1 : ℝ)) * (hi : ℝ) + 0 := by
      ring
    rw [e']
    push_cast at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hu)

/-! ### Casts of the rational formulas -/

theorem uQ_cast (n : ℕ) (H : ℚ) : ((uQ n H : ℚ) : ℝ) = uOf n H := by
  unfold uQ uOf
  push_cast
  rfl

theorem FfloorQ_cast {n : ℕ} (hn : 4 ≤ n) {tauq : ℚ} (htau : (tauq : ℝ) = tau n) (H q : ℚ) :
    ((FfloorQ n tauq H q : ℚ) : ℝ) = Ffloor n H q := by
  unfold FfloorQ Ffloor a2Q a3Q a4Q uQ M3Q M4Q uOf M3minus M4minus
  rw [aCoef_two hn, aCoef_three hn, aCoef_four hn, ← htau]
  push_cast
  rfl

/-! ### The consequence of the core inequality -/

theorem core_le (hcore : CoreStatement) {n : ℕ} (hn : 5 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) (hper : U.permanent ≤ numDerangements n) (q e : ℝ)
    (he : OpBound (Bmat n U) e)
    (hqr : ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U))
    (hqc : ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ q * uOf n (cost U)) :
    Ffloor n (cost U) q ≤ Rtail n (uOf n (cost U)) q e := by
  have h := hcore n U q e hn hU he hqr hqc
  have hu := uOf_pos (by omega : 2 ≤ n) (cost U)
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < ((n : ℝ) - 1) ^ n * n.factorial := mul_pos (pow_pos hd n) (by positivity)
  have hle : (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial) ≤ tau n := by
    unfold tau
    apply div_le_div_of_nonneg_right _ hden.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hper
  by_contra hcon
  have hcon := not_le.mp hcon
  have := mul_pos hu (sub_pos.mpr hcon)
  linarith

/-! ### One band -/

theorem band_sound (hcore : CoreStatement) (hB : OpNormBStatement) (hrec : RecursionStatement)
    (hw : WeightedStatement) (ht : TypesStatement) {n : ℕ} (hn : 9 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) {tauq : ℚ} (htau : (tauq : ℝ) = tau n)
    (htau1 : 1 < tauq) {K : ℕ} {c : ℕ → ℕ} (hK1 : 1 ≤ K) (hKn : K < n)
    (hrow : Side n K c (rowCost U) (cost U)) (hcol : Side n K c (colCost U) (cost U))
    {cl : List ℕ} (hcl : cl = (List.range' 1 K).map c)
    {lo hi : ℕ} (hlo : lo ≤ cost U) (hhi : cost U ≤ hi)
    (hok : bandOK n tauq K c cl (coefList (coefP n) n) (coefList (coefQ n) n)
      (coefList (coefS n) n) lo hi = true) : False := by
  unfold bandOK at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hz, hacc⟩ := hok
  have h9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have h9q : (9 : ℚ) ≤ n := by exact_mod_cast hn
  -- the rational comparison
  have hfr : tailUB (coefList (coefP n) n) (coefList (coefQ n) n) (coefList (coefS n) n)
        (WD n K c cl lo hi / ((n : ℚ) - 1)) (qQ n hi (sqB n K c lo hi)) (uQ n hi)
      < FfloorQ n tauq lo (qQ n hi (sqB n K c lo hi)) := by
    have hlt : ⌈tailUB (coefList (coefP n) n) (coefList (coefQ n) n) (coefList (coefS n) n)
        (WD n K c cl lo hi / ((n : ℚ) - 1)) (qQ n hi (sqB n K c lo hi)) (uQ n hi) * (GRID : ℚ)⌉
        < ⌊FfloorQ n tauq lo (qQ n hi (sqB n K c lo hi)) * (GRID : ℚ)⌋ := by
      simp only [bandVals, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hacc
      rcases hacc with h | ⟨-, h⟩
      · have h := of_decide_eq_true h
        have : (0 : ℤ) ≤ ((GRID / (3 * n) : ℕ) : ℤ) := Int.natCast_nonneg _
        omega
      · exact of_decide_eq_true h
    have h1 := Int.le_ceil (tailUB (coefList (coefP n) n) (coefList (coefQ n) n)
        (coefList (coefS n) n) (WD n K c cl lo hi / ((n : ℚ) - 1)) (qQ n hi (sqB n K c lo hi))
        (uQ n hi) * (GRID : ℚ))
    have h2 := Int.floor_le (FfloorQ n tauq lo (qQ n hi (sqB n K c lo hi)) * (GRID : ℚ))
    have h3 : ((⌈tailUB (coefList (coefP n) n) (coefList (coefQ n) n) (coefList (coefS n) n)
        (WD n K c cl lo hi / ((n : ℚ) - 1)) (qQ n hi (sqB n K c lo hi)) (uQ n hi) * (GRID : ℚ)⌉ : ℤ) : ℚ)
        < ((⌊FfloorQ n tauq lo (qQ n hi (sqB n K c lo hi)) * (GRID : ℚ)⌋ : ℤ) : ℚ) := by
      exact_mod_cast hlt
    have hG : (0 : ℚ) < (GRID : ℚ) := by unfold GRID; positivity
    exact lt_of_mul_lt_mul_right (h1.trans_lt (h3.trans_le h2)) hG.le
  generalize hq : qQ n hi (sqB n K c lo hi) = q at hfr
  generalize he : WD n K c cl lo hi / ((n : ℚ) - 1) = e at hfr
  -- the operator bound
  have hWD := WD_sound hrec hw ht (by omega) U hU hrow hcol hKn hlo hhi hcl hz
  have hBe := hB n U _ (by omega) hU hWD
  have heR : (e : ℝ) = ((WD n K c cl lo hi : ℚ) : ℝ) / ((n : ℝ) - 1) := by
    rw [← he]; push_cast; rfl
  rw [← heR] at hBe
  have he0 : 0 ≤ e := by
    have : (0 : ℚ) ≤ WD n K c cl lo hi := by exact_mod_cast hWD.1
    rw [← he]
    apply div_nonneg this
    linarith
  -- the hypothesis on `q`
  have hqrow : ∑ i, (∑ j, Bmat n U i j ^ 2) ^ 2 ≤ (q : ℝ) * uOf n (cost U) := by
    simp_rw [Bmat_row_energy (by omega : 2 ≤ n) U hU]
    rw [← hq]
    exact hrow.q_le (by omega) hK1 hlo hhi
  have hqcol : ∑ j, (∑ i, Bmat n U i j ^ 2) ^ 2 ≤ (q : ℝ) * uOf n (cost U) := by
    simp_rw [Bmat_col_energy (by omega : 2 ≤ n) U hU]
    rw [← hq]
    exact hcol.q_le (by omega) hK1 hlo hhi
  have hq0 : 0 ≤ q := by
    rw [← hq]
    exact qQ_nonneg (by omega) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcore' := core_le hcore (by omega) U hU hper (q : ℝ) (e : ℝ) hBe hqrow hqcol
  -- monotonicity of the floor
  have htau1R : 1 ≤ tau n := by
    rw [← htau]; exact_mod_cast htau1.le
  have hmono := Ffloor_mono (n := n) (by omega) htau1R (H := (lo : ℝ)) (H' := (cost U : ℝ))
    (Nat.cast_nonneg lo) (by exact_mod_cast hlo) (q : ℝ)
  -- the tail
  have hu0 : (0 : ℚ) ≤ uQ n hi := by
    have : (0 : ℝ) ≤ ((uQ n hi : ℚ) : ℝ) := by
      rw [uQ_cast]; push_cast; exact (uOf_pos (by omega) hi).le
    exact_mod_cast this
  have htail := Rtail_le_tailUB (n := n) (by omega) (e := e) (q := q) (u' := uQ n hi)
    (u := uOf n (cost U)) he0 hq0
    (by rw [uQ_cast]; push_cast; exact uOf_mono (by omega) (by exact_mod_cast hhi)) hu0
  have hF := FfloorQ_cast (n := n) (by omega) htau (lo : ℚ) q
  have hfrR : ((tailUB (coefList (coefP n) n) (coefList (coefQ n) n) (coefList (coefS n) n)
        e q (uQ n hi) : ℚ) : ℝ) < ((FfloorQ n tauq lo q : ℚ) : ℝ) := by
    exact_mod_cast hfr
  rw [hF, Rat.cast_natCast] at hfrR
  linarith

/-! ### The bisection -/

theorem visit_sound (ok : ℕ → ℕ → Bool) : ∀ (fuel lo hi : ℕ), visit ok fuel lo hi = true →
    ∀ H, lo ≤ H → H ≤ hi → ∃ lo' hi', lo' ≤ H ∧ H ≤ hi' ∧ ok lo' hi' = true := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h H h1 h2; exact ⟨lo, hi, h1, h2, h⟩
  | succ f ih =>
    intro lo hi h H h1 h2
    rw [visit] at h
    by_cases hok : ok lo hi = true
    · exact ⟨lo, hi, h1, h2, hok⟩
    · by_cases heq : lo = hi
      · subst heq
        simp [hok] at h
      · simp only [hok, heq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        by_cases hm : H ≤ (lo + hi) / 2
        · exact ih _ _ h.1 H h1 hm
        · exact ih _ _ h.2 H (by omega) h2

/-! ### One order -/

theorem derPair_eq (m : ℕ) : derPair m = (numDerangements m, numDerangements (m + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [derPair, ih]
    simp [numDerangements_add_two]

theorem der_eq (n : ℕ) : der n = numDerangements n := by
  unfold der
  rw [derPair_eq]

theorem tauQ_cast (n : ℕ) : ((tauQ n (der n) : ℚ) : ℝ) = tau n := by
  unfold tauQ tau
  rw [der_eq]
  push_cast
  rfl

theorem capD_eq (n k : ℕ) : capD n (der n) k = cap n k := by
  rw [der_eq]
  rfl

theorem orderOK_sound (hcore : CoreStatement) (hB : OpNormBStatement)
    (hrec : RecursionStatement) (hw : WeightedStatement) (ht : TypesStatement)
    (hbud : BudgetStatement) {n : ℕ} (hn : 9 ≤ n) {tauq : ℚ} (htau : (tauq : ℝ) = tau n)
    {K : ℕ} (hK1 : 1 ≤ K) (hKn : K < n)
    (h : orderOK n tauq K ((List.range' 1 K).map (cap n)) (coefList (coefP n) n)
      (coefList (coefQ n) n) (coefList (coefS n) n) = true) : StrictOn n := by
  intro U hU hcost
  by_contra hcon
  have hper : U.permanent ≤ numDerangements n := not_lt.mp hcon
  unfold orderOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨htau1, hvis⟩ := h
  generalize hc : (fun k => ((List.range' 1 K).map (cap n)).getD (k - 1) 0) = c at hvis
  have hck : ∀ k, 1 ≤ k → k ≤ K → c k = cap n k := by
    intro k hk1 hk
    rw [← hc]
    have e : 1 + (k - 1) = k := by omega
    simp [List.getD_eq_getElem?_getD, show k - 1 < K by omega, e]
  have hcl : (List.range' 1 K).map (cap n) = (List.range' 1 K).map c := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range'_1] at hk
    exact (hck k hk.1 (by omega)).symm
  have hrow : Side n K c (rowCost U) (cost U) :=
    ⟨(cost_eq_sum_rowCost U).symm, fun k hk1 hk => by
      rw [hck k hk1 hk]; exact (hbud n U k (by omega) hU hper hk1 (by omega)).1⟩
  have hcol : Side n K c (colCost U) (cost U) :=
    ⟨(cost_eq_sum_colCost U).symm, fun k hk1 hk => by
      rw [hck k hk1 hk]; exact (hbud n U k (by omega) hU hper hk1 (by omega)).2⟩
  obtain ⟨lo, hi, h1, h2, hok⟩ :=
    visit_sound _ _ _ _ hvis (cost U) hcost (hrow.le_hmax hKn hK1)
  exact band_sound hcore hB hrec hw ht hn U hU hper htau htau1 hK1 hKn hrow hcol hcl h1 h2 hok

/-- Soundness of the checker. -/
theorem checkOrder_sound (hcore : CoreStatement) (hB : OpNormBStatement)
    (hrec : RecursionStatement) (hw : WeightedStatement) (ht : TypesStatement)
    (hbud : BudgetStatement) (n : ℕ) (hn : 9 ≤ n) (h : checkOrder n = true) : StrictOn n := by
  unfold checkOrder at h
  have hcap : capD n (der n) = cap n := funext (capD_eq n)
  simp only [coefTriples_P, coefTriples_Q, coefTriples_S, hcap] at h
  refine orderOK_sound hcore hB hrec hw ht hbud hn (tauQ_cast n) (K := numCaps n) ?_ ?_ h
  · unfold numCaps
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  · unfold numCaps
    exact lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)

theorem checkRange_spec {lo len : ℕ} (h : checkRange lo len = true) (n : ℕ) (h1 : lo ≤ n)
    (h2 : n < lo + len) : checkOrder n = true := by
  unfold checkRange at h
  have := (List.all_eq_true.mp h) (n - lo) (List.mem_range.mpr (by omega))
  rwa [show lo + (n - lo) = n by omega] at this

end Finite
end Minc24
