/-
Section 9 of the paper, soundness of the checker for the profile cells (orders `12 ≤ n ≤ 19`):
`checkSmall n = true → StrictOn n` and `checkSpecial n = true → StrictOn n`.
-/
import Minc24.Structural.Cells.Pack
import Minc24.Structural.Cells.Mid

open Finset Matrix

namespace Minc24
namespace Structural
namespace Cells

open Minc24.Finite (der tauQ hmax visit a2Q a3Q a4Q Side)

/-! ### The enumeration of the profiles -/

theorem getD_tail (l : List ℕ) (j : ℕ) : l.tail.getD j 0 = l.getD (j + 1) 0 := by
  cases l <;> simp

theorem mem_enum : ∀ (m v V : ℕ) (caps p : List ℕ), p.length = m → p.Pairwise (· ≥ ·) →
    (∀ x ∈ p, x ≤ v) →
    (∀ j, j < caps.length → j < m → V + (p.take (j + 1)).sum ≤ caps.getD j 0) →
    p ∈ enum m v V caps := by
  intro m
  induction m with
  | zero =>
    intro v V caps p hlen _ _ _
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [enum]
  | succ m ih =>
    intro v V caps p hlen hsort hv hcaps
    obtain ⟨w, p', rfl⟩ : ∃ w p', p = w :: p' := by
      cases p with
      | nil => simp at hlen
      | cons w p' => exact ⟨w, p', rfl⟩
    rw [List.pairwise_cons] at hsort
    unfold enum
    rw [List.mem_flatMap]
    refine ⟨w, ?_, List.mem_map.mpr ⟨p', ?_, rfl⟩⟩
    · cases caps with
      | nil =>
        simp only
        rw [List.mem_range]
        have := hv w (by simp)
        omega
      | cons c cs =>
        have h0 := hcaps 0 (by simp) (by omega)
        simp only [zero_add, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
          List.getD_cons_zero, add_zero] at h0
        simp only
        have hVc : V ≤ c := by omega
        simp only [hVc, ↓reduceIte, List.mem_range]
        exact Nat.lt_succ_of_le (le_min (hv w (by simp)) (by omega))
    · apply ih
      · simpa using hlen
      · exact hsort.2
      · intro x hx; exact hsort.1 x hx
      · intro j hj hjm
        rw [getD_tail]
        have := hcaps (j + 1) (by rw [List.length_tail] at hj; omega) (by omega)
        simp only [List.take_succ_cons, List.sum_cons] at this
        omega

/-- The sorted list of the values of `f`. -/
theorem exists_sorted_list {n : ℕ} (f : Fin n → ℕ) :
    ∃ p : List ℕ, p.Perm (List.ofFn f) ∧ p.Pairwise (· ≥ ·) ∧
      ∀ k ≤ n, (p.take k).sum = topSum f k := by
  have h := exists_sorted f
  rw [Fintype.card_fin] at h
  obtain ⟨σ, hanti, hσ⟩ := h
  refine ⟨List.ofFn (f ∘ σ), Equiv.Perm.ofFn_comp_perm σ f, ?_, ?_⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact hanti hij.le
  · intro k hk
    rw [List.sum_take_ofFn, hσ k hk, Finset.sum_filter]
    rfl

theorem capList_length (n D : ℕ) : (capList n D).length = numCaps n := by
  unfold capList
  simp

theorem mem_of_perm_ofFn {n : ℕ} {f : Fin n → ℕ} {p : List ℕ} (hperm : p.Perm (List.ofFn f))
    {x : ℕ} (hx : x ∈ p) : ∃ i, f i = x :=
  List.mem_ofFn.mp (hperm.mem_iff.mp hx)

/-- The sorted list of the half-costs of a side is one of the profiles of the cell. -/
theorem profile_mem {n K : ℕ} {cl : List ℕ} (hcl : cl.length = K) (hK1 : 1 ≤ K) (_hKn : K < n)
    {f : Fin n → ℕ} {H : ℕ} (hs : Side n K (capFn cl) f H) {p : List ℕ}
    (hperm : p.Perm (List.ofFn f)) (hsort : p.Pairwise (· ≥ ·))
    (htake : ∀ k ≤ n, (p.take k).sum = topSum f k) : p ∈ cellOf (profiles n cl) H := by
  have hlen : p.length = n := by rw [hperm.length_eq, List.length_ofFn]
  have hsum : p.sum = H := by
    have h1 := htake n le_rfl
    rw [List.take_of_length_le (by omega)] at h1
    have e := topSum_card f
    rw [Fintype.card_fin] at e
    rw [h1, e, hs.sum_eq]
  unfold cellOf
  rw [List.mem_filter]
  refine ⟨?_, by simpa using hsum⟩
  unfold profiles
  apply mem_enum _ _ _ _ _ hlen hsort
  · intro x hx
    obtain ⟨i, rfl⟩ := mem_of_perm_ofFn hperm hx
    have h1 := le_topSum_one f i
    have h2 := hs.cap 1 le_rfl hK1
    have h3 : capFn cl 1 = cl.headD 0 := by
      unfold capFn
      cases cl <;> simp
    omega
  · intro j hj hjn
    rw [zero_add, htake (j + 1) (by omega)]
    have := hs.cap (j + 1) (by omega) (by omega)
    simpa [capFn] using this

/-! ### Square roots of rational numbers -/

theorem le_rootQ_of_sq_le {X : ℝ} {y : ℚ} (h : X ^ 2 ≤ (y : ℝ)) : X ≤ (rootQ y : ℝ) / TICK := by
  have hy : (0 : ℝ) ≤ (y : ℝ) := (sq_nonneg X).trans h
  have hy' : 0 ≤ y := by exact_mod_cast hy
  have hnum : 0 ≤ y.num := Rat.num_nonneg.mpr hy'
  unfold rootQ
  apply le_root_of_sq_le _ y.den_pos
  have e : ((y.num.toNat : ℕ) : ℝ) = ((y.num : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  rw [e, ← Rat.cast_def]
  exact h

/-! ### The bounds for one term of the tail -/

theorem le_min_mul {x a b c : ℝ} (h1 : x ≤ a * c) (h2 : x ≤ b * c) : x ≤ min a b * c := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem first_sq_le (ht1 : TailFirstStatement) (htv : TwoValueStatement) {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) :
    (aCoef n k * |tupleSum k B| / k.factorial) ^ 2
      ≤ (n : ℝ) ^ k * (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) * frob2 B ^ k := by
  obtain ⟨hDpos, -⟩ := eSpec_spec n k
  have hD : (0 : ℝ) < ((eSpec n k).2 : ℝ) := by exact_mod_cast hDpos
  have hE := centered_bound htv hk2 hkn
  have h := ht1 n k B _ hk2 hkn hrow hcol hE
  have hr0 : 0 ≤ frob2 B := by unfold frob2; positivity
  have h0 : 0 ≤ aCoef n k * |tupleSum k B| / k.factorial := by
    have := Finite.aCoef_nonneg n k
    positivity
  refine (pow_le_pow_left₀ h0 h 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

theorem prod_sq_le (htp : TailProdStatement) (htv : TwoValueStatement) {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) (T : Fin n → ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hT : ∀ i, ∑ j, B i j ^ 2 ≤ u * ((T i : ℝ) / TICK) ^ 2) {val : ℕ}
    (hval : fcoefN (List.ofFn T) k ≤ val) :
    (aCoef n k * |tupleSum k B| / k.factorial) ^ 2
      ≤ (aCoef n k * ((val : ℝ) / (TICK : ℝ) ^ k)) ^ 2
          * (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) * u ^ k := by
  obtain ⟨hDpos, -⟩ := eSpec_spec n k
  have hD : (0 : ℝ) < ((eSpec n k).2 : ℝ) := by exact_mod_cast hDpos
  have hE := centered_bound htv hk2 hkn
  have hE2 : Real.sqrt (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) ^ 2
      = ((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ) := Real.sq_sqrt (by positivity)
  have hE0 : 0 ≤ Real.sqrt (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) := Real.sqrt_nonneg _
  generalize Real.sqrt (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) = E at hE hE2 hE0
  have hTICK : (0 : ℝ) < (TICK : ℝ) := by exact_mod_cast TICK_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt u / TICK := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hc2 : c ^ 2 = u / (TICK : ℝ) ^ 2 := by rw [hc, div_pow, Real.sq_sqrt hu]
  have h := htp n k B E (fun i => c * (T i : ℝ)) hk2 hkn hrow hcol hE (fun i => by positivity)
    (fun i => by
      have := hT i
      rw [mul_pow, hc2]
      refine this.trans (le_of_eq ?_)
      rw [div_pow]; ring)
  have hl : List.ofFn (fun i => c * (T i : ℝ))
      = ((List.ofFn T).map fun t : ℕ => (t : ℝ)).map fun t => c * t := by
    rw [List.map_ofFn, List.map_ofFn]
    rfl
  rw [hl, fcoef_map_mul, fcoefN_cast] at h
  have hvalR : (fcoefN (List.ofFn T) k : ℝ) ≤ (val : ℝ) := by exact_mod_cast hval
  have h2 : |tupleSum k B| / k.factorial ≤ E * (c ^ k * (val : ℝ)) :=
    h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvalR (pow_nonneg hc0 k)) hE0)
  have ha := Finite.aCoef_nonneg n k
  have h3 : aCoef n k * |tupleSum k B| / k.factorial ≤ aCoef n k * (E * (c ^ k * (val : ℝ))) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 ha
  have h0 : 0 ≤ aCoef n k * |tupleSum k B| / k.factorial := by positivity
  refine (pow_le_pow_left₀ h0 h3 2).trans (le_of_eq ?_)
  have hck : (c ^ k) ^ 2 = u ^ k / ((TICK : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, hc2, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  rw [mul_pow, mul_pow, mul_pow, hck, hE2]
  field_simp

/-! ### The split bound -/

theorem chooseF_eq (n k : ℕ) : chooseF n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

theorem list_sum_range' {M : Type*} [AddCommMonoid M] (F : ℕ → M) (s m : ℕ) :
    ((List.range' s m).map F).sum = ∑ l ∈ Finset.Ico s (s + m), F l := by
  rw [List.range'_eq_map_range, List.map_map, list_sum_range, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  rfl

theorem hstarQ_cast (h : ℚ) (N k : ℕ) : ((hstarQ h N k : ℚ) : ℝ) = Hstar (h : ℝ) N k := by
  unfold hstarQ Hstar
  rw [list_sum_range]
  push_cast
  apply Finset.sum_congr rfl
  intro m _
  rw [chooseF_eq]

theorem Hstar_nonneg {h : ℝ} {N : ℕ} (hh : 0 ≤ h) (hN : (N : ℝ) * h ≤ 1) (k : ℕ) :
    0 ≤ Hstar h N k := by
  unfold Hstar
  apply Finset.sum_nonneg
  intro m _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh _))
    (pow_nonneg (by linarith) _)

theorem gJQ_eq (n a t : ℕ) : gJQ n a t = gJ n a t := by
  unfold gJQ gJ
  rw [list_sum_range']
  have hI : Finset.Ico t (t + (a + 1 - t)) = Finset.Icc t a := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hI]
  apply Finset.sum_congr rfl
  intro l _
  rw [chooseF_eq, chooseF_eq]

theorem LtermQ_eq {n i j : ℕ} (hij : i + j ≤ n) (t : ℕ) : LtermQ n i j t = Lterm n i j t := by
  unfold LtermQ Lterm aQ
  rw [gJQ_eq, gJQ_eq, chooseF_eq, chooseF_eq, chooseF_eq]
  have h := Nat.factorial_mul_descFactorial hij
  have h' : (n.factorial : ℚ) = ((n - (i + j)).factorial : ℚ) * (n.descFactorial (i + j) : ℚ) := by
    exact_mod_cast h.symm
  have h1 : ((n - (i + j)).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (n.descFactorial (i + j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  have e : (n : ℚ) ^ (i + j) / (n.descFactorial (i + j) : ℚ)
      = (n : ℚ) ^ (i + j) * ((n - (i + j)).factorial : ℚ) / (n.factorial : ℚ) := by
    rw [h']
    field_simp
  rw [e]

theorem splitQ_spec {n k : ℕ} (hkn : k ≤ n) {t : ℕ} (ht : t ≤ k / 2) :
    0 ≤ splitQ n k ∧ Lterm n (k / 2) (k - k / 2) t ≤ splitQ n k := by
  unfold splitQ
  have h := le_foldl_max (fun x : ℚ => x)
    ((List.range (k / 2 + 1)).map fun t => LtermQ n (k / 2) (k - k / 2) t) 0
  refine ⟨h.1, ?_⟩
  rw [← LtermQ_eq (by omega : k / 2 + (k - k / 2) ≤ n)]
  exact h.2 _ (List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩)

theorem split_sq_le (hsplit : SplitStatement) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0)
    {h : ℚ} {N : ℕ} (hh : 0 < h) (hN1 : (N : ℚ) * h ≤ 1) (hN2 : 1 < ((N : ℚ) + 1) * h)
    (hop : OpBoundSq B ((h : ℝ) * frob2 B)) :
    (aCoef n k * |tupleSum k B| / k.factorial) ^ 2
      ≤ ((splitY n k h N : ℚ) : ℝ) * frob2 B ^ k := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hN1R : (N : ℝ) * (h : ℝ) ≤ 1 := by exact_mod_cast hN1
  have hN2R : (1 : ℝ) < ((N : ℝ) + 1) * (h : ℝ) := by exact_mod_cast hN2
  have hij : k / 2 + (k - k / 2) = k := by omega
  obtain ⟨t, ht, hb⟩ := hsplit n (k / 2) (k - k / 2) B (h : ℝ) N (by omega) (by omega) (by omega)
    hrow hcol hhR hN1R hN2R hop
  rw [hij] at hb
  obtain ⟨hS0, hLS⟩ := splitQ_spec hkn ht
  have hS0R : (0 : ℝ) ≤ ((splitQ n k : ℚ) : ℝ) := by exact_mod_cast hS0
  have hLSR : ((Lterm n (k / 2) (k - k / 2) t : ℚ) : ℝ) ≤ ((splitQ n k : ℚ) : ℝ) := by
    exact_mod_cast hLS
  have hr0 : 0 ≤ frob2 B := by unfold frob2; positivity
  have hHH : 0 ≤ Hstar (h : ℝ) N (k / 2) * Hstar (h : ℝ) N (k - k / 2) :=
    mul_nonneg (Hstar_nonneg hhR.le hN1R _) (Hstar_nonneg hhR.le hN1R _)
  have h0 : 0 ≤ aCoef n k * |tupleSum k B| / k.factorial := by
    have := Finite.aCoef_nonneg n k
    positivity
  have h1 : aCoef n k * |tupleSum k B| / k.factorial
      ≤ Real.sqrt (frob2 B ^ k) * ((splitQ n k : ℚ) : ℝ)
        * Real.sqrt (Hstar (h : ℝ) N (k / 2) * Hstar (h : ℝ) N (k - k / 2)) :=
    hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLSR (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ h0 h1 2).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hHH]
  unfold splitY
  push_cast
  rw [hstarQ_cast, hstarQ_cast]
  ring

/-- The spectral bound of Lemma 8.3 for `B`. -/
theorem op_bound (hopcap : OpCapStatement) (hB : OpNormBStatement) {n : ℕ} (hn : 2 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) {m O : ℕ} (hm6 : 2 * m ≤ 6)
    (hmn : 2 * m + 1 ≤ n) (hr : ∀ i, rowCost U i ≤ m) (hc : ∀ j, colCost U j ≤ m)
    (hOr : ∀ b : ℕ, b ≤ 2 * m / 6 →
      (2 * m + 1 - 3 * b) + 2 * topSum (rowCost U) (2 * m + 1 - 3 * b) + b * (2 * m + 1) ≤ O)
    (hOc : ∀ b : ℕ, b ≤ 2 * m / 6 →
      (2 * m + 1 - 3 * b) + 2 * topSum (colCost U) (2 * m + 1 - 3 * b) + b * (2 * m + 1) ≤ O)
    {h : ℝ} (hO : (O : ℝ) ≤ h * ((n : ℝ) - 1 + 2 * (cost U : ℝ))) :
    OpBoundSq (Bmat n U) (h * frob2 (Bmat n U)) := by
  have h1 := hopcap n U (2 * m) O hU hm6 hmn (fun i => by have := hr i; omega)
    (fun j => by have := hc j; omega) hOr hOc
  have h2 := hB n U (Real.sqrt O) hn hU
    (h1.opBound (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (Nat.cast_nonneg _)]))
  refine h2.2.mono ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hfrob : frob2 (Bmat n U) = uOf n (cost U) := Bmat_energy hn U hU
  rw [hfrob]
  unfold uOf
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hO (by positivity)

theorem le_opOf (P : List (List ℕ)) (m : ℕ) {p : List ℕ} (hp : p ∈ P) {b : ℕ}
    (hb : b ≤ 2 * m / 6) :
    (2 * m + 1 - 3 * b) + 2 * (p.take (2 * m + 1 - 3 * b)).sum + b * (2 * m + 1) ≤ opOf P m := by
  unfold opOf
  refine (le_foldl_of_step _ (fun a q => ?_) P 0).2 p hp _ (fun a => ?_)
  · exact (le_foldl_max (fun b => (2 * m + 1 - 3 * b) + 2 * (q.take (2 * m + 1 - 3 * b)).sum
      + b * (2 * m + 1)) (List.range (2 * m / 6 + 1)) a).1
  · exact (le_foldl_max (fun b => (2 * m + 1 - 3 * b) + 2 * (p.take (2 * m + 1 - 3 * b)).sum
      + b * (2 * m + 1)) (List.range (2 * m / 6 + 1)) a).2 b (List.mem_range.mpr (by omega))

/-! ### The budget -/

theorem smallBudget_cast {n : ℕ} (hn : 4 ≤ n) (tauq : ℚ) (H s : ℕ) :
    ((smallBudget n tauq (2 * H) s : ℚ) : ℝ)
      = aCoef n 2 / 2 + (1 - (tauq : ℝ) + 2 * aCoef n 3 * C3 n (2 * (H : ℝ)) / 3
          + aCoef n 4 * (uOf n (H : ℝ) ^ 2 / 8 - 5 * Lq n (2 * (H : ℝ)) (s : ℝ) / 4
            + 3 * C4 n (2 * (H : ℝ)) / 2)) / uOf n (H : ℝ) := by
  rw [Finite.aCoef_two hn, Finite.aCoef_three hn, Finite.aCoef_four hn]
  unfold smallBudget a2Q a3Q a4Q C3 C4 Lq uOf
  push_cast
  ring

theorem sum_sq_le_s2Of {n : ℕ} (f : Fin n → ℕ) {P : List (List ℕ)} {p : List ℕ} (hp : p ∈ P)
    (hperm : p.Perm (List.ofFn f)) : ∑ i, (2 * (f i : ℝ)) ^ 2 ≤ (s2Of P : ℝ) := by
  have h1 : (p.map fun h => (2 * h) ^ 2).sum ≤ s2Of P :=
    (le_foldl_max (fun p : List ℕ => (p.map fun h => (2 * h) ^ 2).sum) P 0).2 p hp
  have h2 : (p.map fun h => (2 * h) ^ 2).sum = ∑ i, (2 * f i) ^ 2 := by
    rw [(hperm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h2] at h1
  have : ((∑ i, (2 * f i) ^ 2 : ℕ) : ℝ) ≤ (s2Of P : ℝ) := by exact_mod_cast h1
  push_cast at this
  exact this

/-! ### A cell -/

theorem small_cell_sound (hexp : ExpansionStatement) (hfb : FloorBStatement)
    (htv : TwoValueStatement) (ht1 : TailFirstStatement) (htp : TailProdStatement)
    {n : ℕ} (hn : 5 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) {tauq : ℚ} (htau : (tauq : ℝ) = tau n)
    {P : List (List ℕ)} {pr pc : List ℕ} (hpr : pr ∈ P) (hpc : pc ∈ P)
    (hrperm : pr.Perm (List.ofFn (rowCost U))) (hcperm : pc.Perm (List.ofFn (colCost U)))
    (sp : Option (ℚ × ℕ))
    (hsp : ∀ hN, sp = some hN → ∀ k, 5 ≤ k → k ≤ n →
      (aCoef n k * |tupleSum k (Bmat n U)| / k.factorial) ^ 2
        ≤ ((splitY n k hN.1 hN.2 : ℚ) : ℝ) * frob2 (Bmat n U) ^ k)
    {X : ℕ} (hpack : packOK (wTab n (cost U) 1) X P = true)
    (hok : ((smallVals n tauq (normsL n) (cost U) P sp X (wTab n (cost U) X)).2 : ℤ)
      < (smallVals n tauq (normsL n) (cost U) P sp X (wTab n (cost U) X)).1) : False := by
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hTICK : (0 : ℝ) < (TICK : ℝ) := by exact_mod_cast TICK_pos
  set H := cost U with hH
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  -- the matrix `B`
  have hBrow := Bmat_row_sum (by omega : 2 ≤ n) U hU
  have hBcol := Bmat_col_sum (by omega : 2 ≤ n) U hU
  have hfrob : frob2 (Bmat n U) = uOf n (H : ℝ) := Bmat_energy (by omega) U hU
  have hupos : 0 < uOf n (H : ℝ) := Finite.uOf_pos' (by omega) hH0
  have hu : uOf n (H : ℝ) = ((n : ℝ) - 1 + 2 * (H : ℝ)) / ((n : ℝ) - 1) ^ 2 := rfl
  -- the rows
  have hT : ∀ i, ∑ j, Bmat n U i j ^ 2
      ≤ uOf n (H : ℝ) * ((thetaT n H (rowCost U i) : ℝ) / TICK) ^ 2 := by
    intro i
    rw [Bmat_row_energy (by omega) U hU i]
    have hy : 0 < n * (n - 1 + 2 * H) := Nat.mul_pos (by omega) (by omega)
    have h1 := sqrt_le_root (n * (2 * rowCost U i) + (n - 1)) hy
    have h2 : ((n * (2 * rowCost U i) + (n - 1) : ℕ) : ℝ) / ((n * (n - 1 + 2 * H) : ℕ) : ℝ)
        ≤ ((thetaT n H (rowCost U i) : ℝ) / TICK) ^ 2 := by
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h3
    have h4 : (((n : ℝ) - 1) / n + 2 * (rowCost U i : ℝ)) / ((n : ℝ) - 1) ^ 2
        = uOf n (H : ℝ) * (((n * (2 * rowCost U i) + (n - 1) : ℕ) : ℝ)
          / ((n * (n - 1 + 2 * H) : ℕ) : ℝ)) := by
      rw [hu]
      push_cast
      rw [hcast]
      have : (n : ℝ) - 1 + 2 * (H : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left h2 hupos.le
  -- the products
  have hprH : ∀ h ∈ pr, h ≤ H := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_of_perm_ofFn hrperm hx
    rw [hH, cost_eq_sum_rowCost]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hprlen : pr.length = n := by rw [hrperm.length_eq, List.length_ofFn]
  set vals := valsC n (wTab n H X) X (X ^ (n + 1)) P with hvals
  have hval : ∀ k, k ≤ n →
      fcoefN (List.ofFn fun i => thetaT n H (rowCost U i)) k ≤ valOf n k (vals.getD k 0) := by
    intro k hk
    have e : (List.ofFn fun i => thetaT n H (rowCost U i))
        = (List.ofFn (rowCost U)).map (thetaT n H) := by
      rw [List.map_ofFn]; rfl
    rw [e, ← fcoefN_perm (hrperm.map _) k]
    exact fcoefN_le_valOf n H X P hpack pr hpr hprH hprlen hk
  -- the terms of the tail
  have hterm : ∀ k, 5 ≤ k → k ≤ n →
      (aCoef n k * |tupleSum k (Bmat n U)| / k.factorial) ^ 2
        ≤ ((smallY n k (vals.getD k 0) (eSpec n k) sp : ℚ) : ℝ) * uOf n (H : ℝ) ^ k := by
    intro k hk5 hkn
    have hA := first_sq_le ht1 htv (by omega : 2 ≤ k) hkn (Bmat n U) hBrow hBcol
    have hBd := prod_sq_le htp htv (by omega : 2 ≤ k) hkn (Bmat n U) hBrow hBcol
      (fun i => thetaT n H (rowCost U i)) hupos.le hT (hval k hkn)
    rw [hfrob] at hA
    have hplain : (aCoef n k * |tupleSum k (Bmat n U)| / k.factorial) ^ 2
        ≤ ((plainY n k (valOf n k (vals.getD k 0)) (eSpec n k) : ℚ) : ℝ) * uOf n (H : ℝ) ^ k := by
      unfold plainY aQ
      push_cast
      rw [← aCoef_eq_div hkn, mul_assoc]
      refine le_min_mul ?_ ?_
      · rw [← mul_assoc]; exact hA
      · rw [← mul_assoc]; exact hBd
    cases sp with
    | none => exact hplain
    | some hN =>
      have hS := hsp hN rfl k hk5 hkn
      rw [hfrob] at hS
      show _ ≤ ((min (plainY n k (valOf n k (vals.getD k 0)) (eSpec n k))
        (splitY n k hN.1 hN.2) : ℚ) : ℝ) * uOf n (H : ℝ) ^ k
      rw [Rat.cast_min]
      exact le_min_mul hplain hS
  -- the tail
  obtain ⟨uq, huq⟩ : ∃ uq : ℚ, uq = ((n : ℚ) - 1 + 2 * H) / ((n : ℚ) - 1) ^ 2 := ⟨_, rfl⟩
  have huqR : (uq : ℝ) = uOf n (H : ℝ) := by rw [huq, hu]; push_cast; rfl
  set T := smallTail n uq vals (normsL n) sp with hTdef
  have htail : ∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ uOf n (H : ℝ) * ((T : ℝ) / TICK) := by
    have hI : Finset.Icc 5 n = Finset.Ico 5 (5 + (n - 4)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hTdef]
    unfold smallTail
    rw [list_sum_range', ← hI]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hE : (normsL n).getD (k - 2) (0, 1) = eSpec n k := eFrac_eq (by omega) hk.2
    rw [hE]
    have h1 := hterm k hk.1 hk.2
    have h0 : 0 ≤ aCoef n k * |tupleSum k (Bmat n U)| / k.factorial := by
      have := Finite.aCoef_nonneg n k
      positivity
    rw [← div_le_iff₀' hupos]
    apply le_rootQ_of_sq_le
    push_cast
    rw [huqR, div_pow, div_le_iff₀ (pow_pos hupos 2)]
    refine h1.trans (le_of_eq ?_)
    have : uOf n (H : ℝ) ^ k = uOf n (H : ℝ) ^ (k - 2) * uOf n (H : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [this]; ring
  -- the expansion and the floors
  have he := hexp n U hn hU
  obtain ⟨h3, h4⟩ := hfb n U (s2Of P : ℝ) hn hU (sum_sq_le_s2Of _ hpr hrperm)
    (sum_sq_le_s2Of _ hpc hcperm)
  rw [← hH] at he h3 h4
  have hperR : (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial) ≤ (tauq : ℝ) := by
    rw [htau]
    unfold tau
    have : (U.permanent : ℝ) ≤ (numDerangements n : ℝ) := by exact_mod_cast hper
    gcongr
  have ha3 := Finite.aCoef_nonneg n 3
  have ha4 := Finite.aCoef_nonneg n 4
  -- the check
  unfold smallVals at hok
  rw [← huq, ← hvals, ← hTdef] at hok
  have hokR : ((T : ℤ) : ℝ) < ((⌊smallBudget n tauq (2 * H) (s2Of P) * (TICK : ℚ)⌋ : ℤ) : ℝ) := by
    exact_mod_cast hok
  have hfl : ((⌊smallBudget n tauq (2 * H) (s2Of P) * (TICK : ℚ)⌋ : ℤ) : ℝ)
      ≤ ((smallBudget n tauq (2 * H) (s2Of P) : ℚ) : ℝ) * (TICK : ℝ) := by
    have h := Int.floor_le (smallBudget n tauq (2 * H) (s2Of P) * (TICK : ℚ))
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    refine le_trans (le_of_eq ?_) (le_trans h' (le_of_eq ?_))
    · push_cast; rfl
    · push_cast; rfl
  rw [smallBudget_cast (by omega)] at hfl
  set Z := 1 - (tauq : ℝ) + 2 * aCoef n 3 * C3 n (2 * (H : ℝ)) / 3
    + aCoef n 4 * (uOf n (H : ℝ) ^ 2 / 8 - 5 * Lq n (2 * (H : ℝ)) (s2Of P : ℝ) / 4
      + 3 * C4 n (2 * (H : ℝ)) / 2) with hZ
  have hZ1 : aCoef n 2 * uOf n (H : ℝ) / 2 + Z ≤ uOf n (H : ℝ) * ((T : ℝ) / TICK) := by
    have e3 : aCoef n 3 * (2 / 3 * C3 n (2 * (H : ℝ))) ≤ aCoef n 3 * (tupleSum 3 (Bmat n U) / 6) :=
      mul_le_mul_of_nonneg_left h3 ha3
    have e4 : aCoef n 4 * (uOf n (H : ℝ) ^ 2 / 8 - 5 / 4 * Lq n (2 * (H : ℝ)) (s2Of P : ℝ)
        + 3 / 2 * C4 n (2 * (H : ℝ))) ≤ aCoef n 4 * (tupleSum 4 (Bmat n U) / 24) :=
      mul_le_mul_of_nonneg_left h4 ha4
    have : Z = 1 - (tauq : ℝ) + aCoef n 3 * (2 / 3 * C3 n (2 * (H : ℝ)))
        + aCoef n 4 * (uOf n (H : ℝ) ^ 2 / 8 - 5 / 4 * Lq n (2 * (H : ℝ)) (s2Of P : ℝ)
          + 3 / 2 * C4 n (2 * (H : ℝ))) := by rw [hZ]; ring
    rw [this]
    linarith
  have hZ2 : aCoef n 2 / 2 + Z / uOf n (H : ℝ) ≤ (T : ℝ) / TICK := by
    have e : aCoef n 2 / 2 + Z / uOf n (H : ℝ)
        = (aCoef n 2 * uOf n (H : ℝ) / 2 + Z) / uOf n (H : ℝ) := by
      field_simp
    rw [e, div_le_iff₀ hupos]
    linarith
  have := (le_div_iff₀ hTICK).mp hZ2
  have hTc : ((T : ℤ) : ℝ) = (T : ℝ) := by push_cast; rfl
  linarith

/-! ### An order -/

/-- Soundness of the checker for the profile cells.  The bound of Section 8 is needed only if
`special` is not `none`. -/
theorem smallOrder_sound (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfb : FloorBStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (htp : TailProdStatement) {n : ℕ} (hn : 5 ≤ n) (special : Option (ℕ × ℚ × ℕ))
    (hspecial : special = none ∨ (SplitStatement ∧ OpCapStatement ∧ OpNormBStatement))
    (h : smallOrderOK n (der n) (capList n (der n)) special = true) : StrictOn n := by
  intro U hU hcost
  by_contra hcon
  have hper : U.permanent ≤ numDerangements n := not_lt.mp hcon
  unfold smallOrderOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcaps, htau1⟩, hcells⟩ := h
  have hK1 : 1 ≤ numCaps n := one_le_numCaps (by omega)
  have hKn : numCaps n < n := numCaps_lt (by omega)
  have hrow : Side n (numCaps n) (capFn (capList n (der n))) (rowCost U) (cost U) :=
    ⟨(cost_eq_sum_rowCost U).symm, fun k hk1 hk =>
      (capsOK_sound hbud (by omega) U hU hper hcaps hk1 hk).1⟩
  have hcol : Side n (numCaps n) (capFn (capList n (der n))) (colCost U) (cost U) :=
    ⟨(cost_eq_sum_colCost U).symm, fun k hk1 hk =>
      (capsOK_sound hbud (by omega) U hU hper hcaps hk1 hk).2⟩
  have hHmax := hrow.le_hmax hKn hK1
  -- the cell
  unfold smallCellsOK at hcells
  rw [List.all_eq_true] at hcells
  have hcell := hcells (cost U - 1) (List.mem_range.mpr (by
    have : cost U ≤ hmax n (numCaps n) (fun k => (capList n (der n)).getD (k - 1) 0) := hHmax
    omega))
  have e1 : cost U - 1 + 1 = cost U := by omega
  rw [e1] at hcell
  unfold smallOK smallOK1 at hcell
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcell
  obtain ⟨⟨hextra, hpack⟩, hok⟩ := hcell
  -- the profiles
  obtain ⟨pr, hrperm, hrsort, hrtake⟩ := exists_sorted_list (rowCost U)
  obtain ⟨pc, hcperm, hcsort, hctake⟩ := exists_sorted_list (colCost U)
  set P := cellOf (profiles n (capList n (der n))) (cost U) with hP
  have hpr : pr ∈ P := profile_mem (capList_length n _) hK1 hKn hrow hrperm hrsort hrtake
  have hpc : pc ∈ P := profile_mem (capList_length n _) hK1 hKn hcol hcperm hcsort hctake
  refine small_cell_sound hexp hfb htv ht1 htp hn U hU hper (Finite.tauQ_cast n) hpr hpc hrperm
    hcperm (spOf special (cost U)) ?_ hpack hok
  -- the bound of Section 8
  intro hN hspv k hk5 hkn
  rw [hspv] at hextra
  have hne : special ≠ none := by
    intro h0
    rw [h0] at hspv
    simp [spOf] at hspv
  obtain ⟨hsplit, hopcap, hB⟩ := hspecial.resolve_left hne
  simp only at hextra
  unfold extraOK at hextra
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hextra
  obtain ⟨⟨⟨⟨⟨hm6, hmn⟩, hO⟩, hh⟩, hN1⟩, hN2⟩ := hextra
  have hhead : ∀ (f : Fin n → ℕ) {p : List ℕ}, p ∈ P →
      (∀ k ≤ n, (p.take k).sum = topSum f k) → ∀ i, f i ≤ maxHead P := by
    intro f p hp htake i
    have h1 := le_topSum_one f i
    rw [← htake 1 (by omega)] at h1
    have h2 : (p.take 1).sum = p.headD 0 := by cases p <;> simp
    rw [h2] at h1
    exact h1.trans ((le_foldl_max (fun p : List ℕ => p.headD 0) P 0).2 p hp)
  have hOR : ((opOf P (maxHead P) : ℕ) : ℝ) ≤ (hN.1 : ℝ) * ((n : ℝ) - 1 + 2 * (cost U : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr hO
    push_cast at this
    exact this
  have hop := op_bound hopcap hB (by omega : 2 ≤ n) U hU hm6 hmn (hhead _ hpr hrtake)
    (hhead _ hpc hctake)
    (fun b hb => by
      rw [← hrtake (2 * maxHead P + 1 - 3 * b) (by omega)]
      exact le_opOf P (maxHead P) hpr hb)
    (fun b hb => by
      rw [← hctake (2 * maxHead P + 1 - 3 * b) (by omega)]
      exact le_opOf P (maxHead P) hpc hb) hOR
  exact split_sq_le hsplit (by omega) hkn (Bmat n U) (Bmat_row_sum (by omega) U hU)
    (Bmat_col_sum (by omega) U hU) hh hN1 hN2 hop

/-- Soundness of the checker at the orders without the bound of Section 8. -/
theorem checkSmall_sound (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfb : FloorBStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (htp : TailProdStatement) {n : ℕ} (hn : 5 ≤ n) (h : checkSmall n = true) : StrictOn n :=
  smallOrder_sound hbud hexp hfb htv ht1 htp hn none (Or.inl rfl) h

/-- Soundness of the checker at the orders with the bound of Section 8. -/
theorem checkSpecial_sound (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfb : FloorBStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (htp : TailProdStatement) (hsplit : SplitStatement) (hopcap : OpCapStatement)
    (hB : OpNormBStatement) {n : ℕ} (hn : 5 ≤ n) (h : checkSpecial n = true) : StrictOn n :=
  smallOrder_sound hbud hexp hfb htv ht1 htp hn (SPECIAL n) (Or.inr ⟨hsplit, hopcap, hB⟩) h

end Cells
end Structural
end Minc24
