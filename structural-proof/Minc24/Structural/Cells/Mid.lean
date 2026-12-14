/-
Section 9 of the paper, soundness of the checker for the interval cells (orders `20 ≤ n ≤ 199`):
`checkMid n = true → StrictOn n`.
-/
import Minc24.Structural.Cells.SPart
import Minc24.Finite.Sound
import Minc24.Floor.Moments

open Finset Matrix

namespace Minc24
namespace Structural
namespace Cells

open Minc24.Finite (der tauQ hmax visit a2Q a3Q a4Q Side)

/-! ### Lists -/

theorem drop_map_range {α : Type*} (f : ℕ → α) (m a : ℕ) :
    ((List.range m).map f).drop a = (List.range (m - a)).map fun j => f (a + j) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_map, List.getElem?_map]
  by_cases h : a + i < m
  · rw [List.getElem?_range h, List.getElem?_range (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    rfl

theorem list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem midZip_eq (n : ℕ) (R : ℕ → List ℕ) (Ee : ℕ → ℕ × ℕ) : ∀ (m k : ℕ),
    midZip n ((List.range m).map fun j => R (k + j)) ((List.range m).map fun j => Ee (k + j)) k
        (n.descFactorial k)
      = (List.range m).map fun j => (k + j, R (k + j), n.descFactorial (k + j), Ee (k + j)) := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    have hR : ((fun j => R (k + j)) ∘ Nat.succ) = fun j => R (k + 1 + j) := by
      funext j; simp only [Function.comp]; congr 1; omega
    have hE : ((fun j => Ee (k + j)) ∘ Nat.succ) = fun j => Ee (k + 1 + j) := by
      funext j; simp only [Function.comp]; congr 1; omega
    have hA : ((fun j => (k + j, R (k + j), n.descFactorial (k + j), Ee (k + j))) ∘ Nat.succ)
        = fun j => (k + 1 + j, R (k + 1 + j), n.descFactorial (k + 1 + j), Ee (k + 1 + j)) := by
      funext j
      simp only [Function.comp]
      have : k + j.succ = k + 1 + j := by omega
      rw [this]
    have e : n.descFactorial k * (n - k) = n.descFactorial (k + 1) := by
      rw [Nat.descFactorial_succ, mul_comm]
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_cons, List.map_map,
      List.map_map, List.map_map, hR, hE, hA, midZip, e, ih (k + 1)]
    rfl

theorem midData_eq (n : ℕ) : midData n = (List.range (n - 4)).map fun j =>
    (5 + j, rowT n (5 + j), n.descFactorial (5 + j), eSpec n (5 + j)) := by
  unfold midData
  rw [sRows_table, normsL_eq, drop_map_range, drop_map_range]
  have e1 : n - 1 - 3 = n - 4 := by omega
  have e2 : n * (n - 1) * (n - 2) * (n - 3) * (n - 4) = n.descFactorial 5 := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  have h1 : (fun j => rowT n (1 + (4 + j))) = fun j => rowT n (5 + j) := by
    funext j; congr 1; omega
  have h2 : (fun j => eSpec n (3 + j + 2)) = fun j => eSpec n (5 + j) := by
    funext j; congr 1; omega
  rw [e1, e2, h1, h2]
  exact midZip_eq n (rowT n) (eSpec n) (n - 4) 5

/-! ### Horner's rule -/

/-- `∑_i c_i g^{m-1-i} v^i` for the list `c_0, …, c_{m-1}`. -/
def hsum (g v : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c * g ^ cs.length + v * hsum g v cs

theorem hornerGo_eq (g v : ℕ) : ∀ (l : List ℕ) (A w : ℕ),
    hornerGo g v l A w = A * g ^ l.length + w * hsum g v l
  | [], A, w => by simp [hornerGo, hsum]
  | c :: cs, A, w => by
    rw [hornerGo, hornerGo_eq g v cs, hsum, List.length_cons]; ring

theorem hsum_range (g v : ℕ) : ∀ (m : ℕ) (c : ℕ → ℕ),
    hsum g v ((List.range m).map c) = ∑ i ∈ Finset.range m, c i * g ^ (m - 1 - i) * v ^ i := by
  intro m
  induction m with
  | zero => intro c; rfl
  | succ m ih =>
    intro c
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hsum, ih, Finset.sum_range_succ',
      List.length_map, List.length_range, Finset.mul_sum, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp, Nat.succ_eq_add_one]
      have : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
      rw [this]; ring
    · simp

theorem horner_row (n k G Y : ℕ) :
    hornerGo G Y (rowT n k) 0 1
      = ∑ i ∈ Finset.range (k / 2), Tn n k (i + 1) * G ^ (k / 2 - 1 - i) * Y ^ i := by
  rw [hornerGo_eq]
  unfold rowT
  rw [hsum_range]
  simp

/-! ### The bound for the half-cost of a line -/

theorem profile_line_le {n : ℕ} (f : Fin n → ℕ) (i : Fin n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (n - k) * f i + (k - 1) * ∑ j, f j ≤ (n - 1) * topSum f k := by
  obtain ⟨b, hanti, hb⟩ := exists_profile f
  simp only [Fintype.card_fin] at hb
  have h1 : f i ≤ b 0 := by
    have := le_topSum_one f i
    rw [hb 1 (by omega)] at this
    simpa using this
  have h2 : ∑ j, f j ≤ topSum f k + (n - k) * b k := by
    have := profile_tail_le b hanti hk
    rw [← hb n le_rfl, ← hb k hk] at this
    have e := topSum_card f
    rw [Fintype.card_fin] at e
    rw [← e]; exact this
  have h3 : b 0 + (k - 1) * b k ≤ topSum f k := by
    rw [hb k hk]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, add_comm]
    apply Nat.add_le_add_right
    calc k' * b (k' + 1) = ∑ _j ∈ Finset.range k', b (k' + 1) := by simp
      _ ≤ ∑ j ∈ Finset.range k', b (j + 1) :=
        Finset.sum_le_sum fun j hj => hanti (by have := Finset.mem_range.mp hj; omega)
  calc (n - k) * f i + (k - 1) * ∑ j, f j
      ≤ (n - k) * b 0 + (k - 1) * (topSum f k + (n - k) * b k) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = (k - 1) * topSum f k + (n - k) * (b 0 + (k - 1) * b k) := by ring
    _ ≤ (k - 1) * topSum f k + (n - k) * topSum f k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
    _ = (n - 1) * topSum f k := by
        rw [← add_mul]; congr 1; omega

theorem side_le_lineCap {n K : ℕ} {c : ℕ → ℕ} {f : Fin n → ℕ} {H : ℕ} (hs : Side n K c f H)
    (hKn : K < n) {lo hi : ℕ} (hlo : lo ≤ H) (hhi : H ≤ hi) (i : Fin n) :
    f i ≤ lineCap n K c lo hi := by
  unfold lineCap
  apply Finite.le_foldl_min
  · rw [← hs.sum_eq] at hhi
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hhi
  · intro j hj
    rw [List.mem_range] at hj
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 := profile_line_le f i (show 1 ≤ j + 1 by omega) (by omega)
    rw [hs.sum_eq, Nat.add_sub_cancel] at h1
    have h2 := hs.cap (j + 1) (by omega) (by omega)
    have h3 : (n - 1) * topSum f (j + 1) ≤ (n - 1) * c (j + 1) := Nat.mul_le_mul_left _ h2
    have h4 : j * lo ≤ j * H := Nat.mul_le_mul_left _ hlo
    rw [mul_comm]
    omega

/-! ### The bound of a term of the tail -/

theorem aCoef_eq_div {n k : ℕ} (hk : k ≤ n) :
    aCoef n k = (n : ℝ) ^ k / (n.descFactorial k : ℝ) := by
  unfold aCoef
  have h := Nat.factorial_mul_descFactorial hk
  have h' : (n.factorial : ℝ) = ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) := by
    exact_mod_cast h.symm
  have h1 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.descFactorial k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  rw [h']
  field_simp

theorem term_eq {n S D g y d s : ℝ} (i e q : ℕ) (hn : n ≠ 0) (hd : d ≠ 0) (hD : D ≠ 0)
    (hs : s ^ 2 = g / (n * d ^ 2)) :
    S / (n ^ (i + 1) / D) * s ^ (q + 2 * e) * (y / d ^ 2) ^ i
      = s ^ q * (S * D * (n * g) ^ e * (n * y) ^ i)
          / (n ^ (2 * e + 2 * i + 1) * d ^ (2 * e + 2 * i)) := by
  have e1 : n ^ (2 * e + 2 * i + 1) = n ^ e * n ^ e * (n ^ i * n ^ i) * n := by ring
  have e2 : d ^ (2 * e + 2 * i) = (d ^ e) ^ 2 * (d ^ i) ^ 2 := by ring
  have e3 : (g / (n * d ^ 2)) ^ e = g ^ e / (n ^ e * (d ^ e) ^ 2) := by
    rw [div_pow, mul_pow]; congr 2; ring
  have e4 : (y / d ^ 2) ^ i = y ^ i / (d ^ i) ^ 2 := by
    rw [div_pow]; congr 1; ring
  rw [pow_add s, pow_mul s, hs, e1, e2, e3, e4, pow_succ n i, mul_pow n g, mul_pow n y]
  have h1 : n ^ e ≠ 0 := pow_ne_zero _ hn
  have h2 : n ^ i ≠ 0 := pow_ne_zero _ hn
  have h3 : d ^ e ≠ 0 := pow_ne_zero _ hd
  have h4 : d ^ i ≠ 0 := pow_ne_zero _ hd
  generalize n ^ e = ne at *
  generalize n ^ i = ni at *
  generalize d ^ e = de at *
  generalize d ^ i = di at *
  field_simp

/-- The sum of Corollary 6.4 in the form computed by the checker. -/
theorem tailS_sum {n k : ℕ} (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) (g y : ℕ) {d s : ℝ}
    (hd : 0 < d) (hs : s ^ 2 = (g : ℝ) / ((n : ℝ) * d ^ 2)) :
    ∑ b ∈ Finset.Icc 1 (k / 2),
        (Spart b k : ℝ) / aCoef n b * s ^ (k - 2 * b) * ((y : ℝ) / d ^ 2) ^ (b - 1)
      = s ^ (k - 2 * (k / 2)) * (hornerGo (n * g) (n * y) (rowT n k) 0 1 : ℝ)
          / ((n : ℝ) ^ (2 * (k / 2) - 1) * d ^ (2 * (k / 2) - 2)) := by
  rw [horner_row]
  have hI : Finset.Icc 1 (k / 2) = Finset.Ico 1 (1 + k / 2) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  obtain ⟨e, he⟩ : ∃ e, k / 2 = i + 1 + e := ⟨k / 2 - (i + 1), by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, k = 2 * (k / 2) + q := ⟨k - 2 * (k / 2), by omega⟩
  have e0 : 1 + i = i + 1 := Nat.add_comm 1 i
  have e1 : k - 2 * (i + 1) = q + 2 * e := by omega
  have e2 : k - 2 * (k / 2) = q := by omega
  have e3 : k / 2 - 1 - i = e := by omega
  have e4 : 2 * (k / 2) - 1 = 2 * e + 2 * i + 1 := by omega
  have e5 : 2 * (k / 2) - 2 = 2 * e + 2 * i := by omega
  have e6 : i + 1 - 1 = i := by omega
  have hnr : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hD : (n.descFactorial (i + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  rw [e0, e1, e2, e3, e4, e5, e6, aCoef_eq_div (by omega : i + 1 ≤ n)]
  unfold Tn
  push_cast
  exact term_eq i e q hnr hd.ne' hD hs

theorem sq_form {n perm A g d s : ℝ} (k a c q : ℕ) (hn : n ≠ 0) (hd : d ≠ 0) (hp : perm ≠ 0)
    (hs : s ^ 2 = g / (n * d ^ 2)) :
    (n ^ k / perm * (s ^ q * A / (n ^ a * d ^ c))) ^ 2
      = (A * n ^ k) ^ 2 * (g / (n * d ^ 2)) ^ q / ((n ^ a * perm) ^ 2 * d ^ (2 * c)) := by
  have h1 : (s ^ q) ^ 2 = (g / (n * d ^ 2)) ^ q := by
    rw [← hs, ← pow_mul, ← pow_mul, mul_comm]
  have h2 : (n ^ k / perm * (s ^ q * A / (n ^ a * d ^ c))) ^ 2
      = (s ^ q) ^ 2 * ((A * n ^ k) ^ 2 / ((n ^ a * perm) ^ 2 * d ^ (2 * c))) := by
    rw [pow_mul d]
    field_simp
    ring
  rw [h2, h1]
  ring

/-- Numerator of the square of the second bound. -/
def sNum (n g y k : ℕ) (row : List ℕ) : ℕ :=
  if k % 2 = 1 then (hornerGo (n * g) (n * y) row 0 1 * n ^ k) ^ 2 * g
  else (hornerGo (n * g) (n * y) row 0 1 * n ^ k) ^ 2

/-- Denominator of the square of the second bound (without the power of `d`). -/
def sDen (n k perm : ℕ) : ℕ :=
  if k % 2 = 1 then (n ^ (2 * (k / 2) - 1) * perm) ^ 2 * n else (n ^ (2 * (k / 2) - 1) * perm) ^ 2

theorem midTerm_eq (n g y k : ℕ) (row : List ℕ) (perm eN eD : ℕ) :
    midTerm n g y (k, row, perm, eN, eD)
      = if n ^ k * y ^ (k - 2) * sDen n k perm < sNum n g y k row
        then root (n ^ k * y ^ (k - 2) * eN) (eD * (n - 1) ^ (2 * (k - 2)))
        else root (sNum n g y k row * eN) (sDen n k perm * eD * (n - 1) ^ (2 * (k - 2))) := rfl

/-- Both bounds of Corollary 6.4 for the term of degree `k`, in ticks. -/
theorem midTerm_sound (ht1 : TailFirstStatement) (hts : TailSStatement) (htv : TwoValueStatement)
    {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) (g y : ℕ)
    (hμ : ∀ i, ∑ j, B i j ^ 2 ≤ (g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2))
    (hy : frob2 B ≤ (y : ℝ) / ((n : ℝ) - 1) ^ 2) :
    aCoef n k * |tupleSum k B| / k.factorial
      ≤ frob2 B * ((midTerm n g y (k, rowT n k, n.descFactorial k, eSpec n k) : ℝ) / TICK) := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨hDpos, -⟩ := eSpec_spec n k
  have hD : (0 : ℝ) < ((eSpec n k).2 : ℝ) := by exact_mod_cast hDpos
  have hE := centered_bound htv hk2 hkn
  have hE2 : Real.sqrt (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) ^ 2
      = ((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ) := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) = E at hE hE2
  have hr0 : 0 ≤ frob2 B := by unfold frob2; positivity
  have hdn : 0 < (n - 1) ^ (2 * (k - 2)) := pow_pos (by omega) _
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hperm : 0 < n.descFactorial k :=
    Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  have hpermR : (n.descFactorial k : ℝ) ≠ 0 := by positivity
  rw [midTerm_eq]
  split_ifs with hif
  · -- the first bound
    have h1 := ht1 n k B E hk2 hkn hrow hcol hE
    refine h1.trans ?_
    have e : (n : ℝ) ^ k * frob2 B ^ k = frob2 B ^ 2 * ((n : ℝ) ^ k * frob2 B ^ (k - 2)) := by
      have : frob2 B ^ k = frob2 B ^ 2 * frob2 B ^ (k - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0, mul_comm E, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr0
    apply le_root_of_sq_le _ (Nat.mul_pos hDpos hdn)
    rw [mul_pow, Real.sq_sqrt (by positivity), hE2]
    push_cast
    rw [hcast]
    have hpow : frob2 B ^ (k - 2) ≤ ((y : ℝ) / ((n : ℝ) - 1) ^ 2) ^ (k - 2) :=
      pow_le_pow_left₀ hr0 hy _
    rw [div_pow, ← pow_mul] at hpow
    calc (n : ℝ) ^ k * frob2 B ^ (k - 2) * (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ))
        ≤ (n : ℝ) ^ k * ((y : ℝ) ^ (k - 2) / ((n : ℝ) - 1) ^ (2 * (k - 2)))
            * (((eSpec n k).1 : ℝ) / ((eSpec n k).2 : ℝ)) := by gcongr
      _ = _ := by field_simp
  · -- the second bound
    have hμ0 : 0 ≤ (g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by positivity
    have hs := Real.sq_sqrt hμ0
    have h1 := hts n k B E _ ((y : ℝ) / ((n : ℝ) - 1) ^ 2) hk2 hkn hrow hcol hE hμ hy
    rw [tailS_sum (by omega) hk2 hkn g y hd hs] at h1
    have ha := Finite.aCoef_nonneg n k
    have h2 : aCoef n k * |tupleSum k B| / k.factorial
        = aCoef n k * (|tupleSum k B| / k.factorial) := by ring
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 ha).trans ?_
    rw [← mul_assoc, mul_comm (aCoef n k), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hr0
    have hsDen : 0 < sDen n k (n.descFactorial k) := by
      have hp : 0 < n ^ (2 * (k / 2) - 1) * n.descFactorial k :=
        Nat.mul_pos (pow_pos (by omega) _) hperm
      unfold sDen
      split_ifs
      · exact Nat.mul_pos (pow_pos hp 2) (by omega)
      · exact pow_pos hp 2
    apply le_root_of_sq_le _ (Nat.mul_pos (Nat.mul_pos hsDen hDpos) hdn)
    rw [aCoef_eq_div hkn]
    generalize hA : (hornerGo (n * g) (n * y) (rowT n k) 0 1 : ℝ) = A
    have h3 : ((n : ℝ) ^ k / (n.descFactorial k : ℝ) * (E * (Real.sqrt ((g : ℝ) /
          ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) ^ (k - 2 * (k / 2)) * A
            / ((n : ℝ) ^ (2 * (k / 2) - 1) * ((n : ℝ) - 1) ^ (2 * (k / 2) - 2))))) ^ 2
        = E ^ 2 * ((n : ℝ) ^ k / (n.descFactorial k : ℝ) * (Real.sqrt ((g : ℝ) /
          ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) ^ (k - 2 * (k / 2)) * A
            / ((n : ℝ) ^ (2 * (k / 2) - 1) * ((n : ℝ) - 1) ^ (2 * (k / 2) - 2)))) ^ 2 := by ring
    rw [h3, hE2, sq_form k _ _ _ hn0 hd.ne' hpermR hs]
    apply le_of_eq
    rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
    · have e2 : k - 2 * (k / 2) = 0 := by omega
      have e5 : 2 * (2 * (k / 2) - 2) = 2 * (k - 2) := by omega
      have hne : ¬ k % 2 = 1 := by omega
      simp only [sNum, sDen, hne, ↓reduceIte]
      rw [e2, e5]
      push_cast
      rw [hcast, hA]
      field_simp
    · have e2 : k - 2 * (k / 2) = 1 := by omega
      have e5 : 2 * (k - 2) = 2 * (2 * (k / 2) - 2) + 2 := by omega
      simp only [sNum, sDen, hpar, ↓reduceIte]
      rw [e2, e5]
      push_cast
      rw [hcast, hA]
      field_simp
      ring

/-! ### A cell -/

theorem mid_cell_sound (hexp : ExpansionStatement) (hfa : FloorAStatement)
    (htv : TwoValueStatement) (ht1 : TailFirstStatement) (hts : TailSStatement)
    {n : ℕ} (hn : 5 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (hper : U.permanent ≤ numDerangements n) {tauq : ℚ} (htau : (tauq : ℝ) = tau n)
    (htau1 : 1 < tauq) {K : ℕ} {c : ℕ → ℕ} (hKn : K < n)
    (hrow : Side n K c (rowCost U) (cost U)) (hcol : Side n K c (colCost U) (cost U))
    {lo hi : ℕ} (hlo : lo ≤ cost U) (hhi : cost U ≤ hi)
    (hok : midOK n tauq K c (midData n) lo hi = true) : False := by
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- the numbers of the cell
  set m := lineCap n K c lo hi with hm
  set g := midG n K c lo hi with hg
  have hgR : (g : ℝ) = (n : ℝ) * (2 * (m : ℝ)) + ((n : ℝ) - 1) := by
    rw [hg]; unfold midG; push_cast; rw [hcast]
  set x := n - 1 + 2 * lo with hx
  set y := n - 1 + 2 * hi with hy
  have hxR : (x : ℝ) = (n : ℝ) - 1 + 2 * (lo : ℝ) := by rw [hx]; push_cast; rw [hcast]
  have hyR : (y : ℝ) = (n : ℝ) - 1 + 2 * (hi : ℝ) := by rw [hy]; push_cast; rw [hcast]
  set r2 := uOf n (cost U) with hr2
  have hloR : (lo : ℝ) ≤ (cost U : ℝ) := by exact_mod_cast hlo
  have hhiR : (cost U : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  have hxpos : (0 : ℝ) < x := by rw [hxR]; have : (0 : ℝ) ≤ lo := Nat.cast_nonneg _; linarith
  have hr2lo : (x : ℝ) / ((n : ℝ) - 1) ^ 2 ≤ r2 := by
    rw [hr2, hxR]; unfold uOf; gcongr
  have hr2hi : r2 ≤ (y : ℝ) / ((n : ℝ) - 1) ^ 2 := by
    rw [hr2, hyR]; unfold uOf; gcongr
  have hr2pos : 0 < r2 := lt_of_lt_of_le (by positivity) hr2lo
  -- the matrix `B`
  have hBrow := Bmat_row_sum (by omega : 2 ≤ n) U hU
  have hBcol := Bmat_col_sum (by omega : 2 ≤ n) U hU
  have hfrob : frob2 (Bmat n U) = r2 := Bmat_energy (by omega) U hU
  have hline : ∀ v : ℕ, v ≤ m →
      (((n : ℝ) - 1) / n + 2 * (v : ℝ)) / ((n : ℝ) - 1) ^ 2
        ≤ (g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
    intro v hv
    have hvR : (v : ℝ) ≤ (m : ℝ) := by exact_mod_cast hv
    have e : (g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)
        = (((n : ℝ) - 1) / n + 2 * (m : ℝ)) / ((n : ℝ) - 1) ^ 2 := by
      rw [hgR]; field_simp; ring
    rw [e]
    gcongr
  have hμrow : ∀ i, ∑ j, Bmat n U i j ^ 2 ≤ (g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
    intro i
    rw [Bmat_row_energy (by omega) U hU i]
    exact hline _ (side_le_lineCap hrow hKn hlo hhi i)
  have hμcol : ∀ j, ∑ i, Bmat n U i j ^ 2 ≤ (g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
    intro j
    rw [Bmat_col_energy (by omega) U hU j]
    exact hline _ (side_le_lineCap hcol hKn hlo hhi j)
  -- the expansion and the floors
  have he := hexp n U hn hU
  obtain ⟨h3, h4⟩ := hfa n U _ hn hU hμrow hμcol
  rw [← hr2] at he h3 h4
  -- the tail
  set T := ((midData n).map (midTerm n g y)).sum with hT
  have htail : ∑ k ∈ Finset.Icc 5 n, aCoef n k * |tupleSum k (Bmat n U)| / k.factorial
      ≤ r2 * ((T : ℝ) / TICK) := by
    have hI : Finset.Icc 5 n = Finset.Ico 5 (5 + (n - 4)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hT, midData_eq, List.map_map, list_sum_range, hI, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    have := midTerm_sound ht1 hts htv (by omega : 2 ≤ n) (by omega : 2 ≤ 5 + j)
      (by omega : 5 + j ≤ n) (Bmat n U) hBrow hBcol g y hμrow (by rw [hfrob]; exact hr2hi)
    rw [hfrob] at this
    exact this
  -- the permanent
  have hperR : (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial) ≤ (tauq : ℝ) := by
    rw [htau]
    unfold tau
    have : (U.permanent : ℝ) ≤ (numDerangements n : ℝ) := by exact_mod_cast hper
    gcongr
  have htau1R : (1 : ℝ) < (tauq : ℝ) := by exact_mod_cast htau1
  have ha3 := Finite.aCoef_nonneg n 3
  have ha4 := Finite.aCoef_nonneg n 4
  -- the check
  unfold midOK midVals at hok
  simp only [decide_eq_true_eq] at hok
  rw [← hg, ← hx, ← hy, ← hT] at hok
  have hokR : ((T : ℤ) : ℝ) < ((midBase n tauq x g : ℤ) : ℝ) := by exact_mod_cast hok
  have hfl : ((midBase n tauq x g : ℤ) : ℝ)
      ≤ (aCoef n 2 / 2 - ((tauq : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 / x - 2 * aCoef n 3 / (3 * n)
          + aCoef n 4 * ((x : ℝ) / (8 * ((n : ℝ) - 1) ^ 2)
            - 5 * g / (4 * n * ((n : ℝ) - 1) ^ 2))) * (TICK : ℝ) := by
    have h := Int.floor_le ((a2Q n / 2 - (tauq - 1) * ((n : ℚ) - 1) ^ 2 / x - 2 * a3Q n / (3 * n)
      + a4Q n * ((x : ℚ) / (8 * ((n : ℚ) - 1) ^ 2) - 5 * g / (4 * n * ((n : ℚ) - 1) ^ 2)))
        * (TICK : ℚ))
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    rw [Finite.aCoef_two (by omega), Finite.aCoef_three (by omega), Finite.aCoef_four (by omega)]
    unfold midBase
    refine le_trans (le_of_eq ?_) (le_trans h' (le_of_eq ?_))
    · push_cast; rfl
    · unfold a2Q a3Q a4Q; push_cast; rfl
  have hTICK : (0 : ℝ) < (TICK : ℝ) := by exact_mod_cast TICK_pos
  -- arithmetic
  set W := aCoef n 2 / 2 - 2 * aCoef n 3 / (3 * n)
    + aCoef n 4 * (r2 / 8 - 5 * ((g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) / 4) - (T : ℝ) / TICK with hW
  have hW1 : r2 * W ≤ (tauq : ℝ) - 1 := by
    have e3 : aCoef n 3 * -(2 * r2 / (3 * n)) ≤ aCoef n 3 * (tupleSum 3 (Bmat n U) / 6) :=
      mul_le_mul_of_nonneg_left h3 ha3
    have e4 : aCoef n 4 * (r2 * (r2 / 8 - 5 * ((g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) / 4))
        ≤ aCoef n 4 * (tupleSum 4 (Bmat n U) / 24) := mul_le_mul_of_nonneg_left h4 ha4
    have : r2 * W = aCoef n 2 * r2 / 2 + aCoef n 3 * -(2 * r2 / (3 * n))
        + aCoef n 4 * (r2 * (r2 / 8 - 5 * ((g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) / 4))
        - r2 * ((T : ℝ) / TICK) := by rw [hW]; ring
    rw [this]
    linarith
  have hW2 : W ≤ ((tauq : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 / x := by
    have h1 : W ≤ ((tauq : ℝ) - 1) / r2 := by
      rw [le_div_iff₀ hr2pos, mul_comm]; exact hW1
    refine h1.trans ?_
    have h2 : ((tauq : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 / x
        = ((tauq : ℝ) - 1) / ((x : ℝ) / ((n : ℝ) - 1) ^ 2) := by
      field_simp
    rw [h2]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity) hr2lo
  have hW3 : aCoef n 4 * ((x : ℝ) / (8 * ((n : ℝ) - 1) ^ 2)) ≤ aCoef n 4 * (r2 / 8) := by
    apply mul_le_mul_of_nonneg_left _ ha4
    have : (x : ℝ) / (8 * ((n : ℝ) - 1) ^ 2) = (x : ℝ) / ((n : ℝ) - 1) ^ 2 / 8 := by
      field_simp
    rw [this]
    linarith
  have hfin : (aCoef n 2 / 2 - ((tauq : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 / x - 2 * aCoef n 3 / (3 * n)
      + aCoef n 4 * ((x : ℝ) / (8 * ((n : ℝ) - 1) ^ 2)
        - 5 * g / (4 * n * ((n : ℝ) - 1) ^ 2))) ≤ (T : ℝ) / TICK := by
    have e : 5 * (g : ℝ) / (4 * n * ((n : ℝ) - 1) ^ 2)
        = 5 * ((g : ℝ) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)) / 4 := by
      field_simp
    rw [e]
    rw [hW] at hW2
    linarith
  have := (le_div_iff₀ hTICK).mp hfin
  have hTc : ((T : ℤ) : ℝ) = (T : ℝ) := by push_cast; rfl
  linarith

/-! ### An order -/

/-- Soundness of the checker for the interval cells. -/
theorem checkMid_sound (hbud : BudgetExpStatement) (hexp : ExpansionStatement)
    (hfa : FloorAStatement) (htv : TwoValueStatement) (ht1 : TailFirstStatement)
    (hts : TailSStatement) {n : ℕ} (hn : 5 ≤ n) (h : checkMid n = true) : StrictOn n := by
  intro U hU hcost
  by_contra hcon
  have hper : U.permanent ≤ numDerangements n := not_lt.mp hcon
  unfold checkMid midOrderOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcaps, htau1⟩, hvis⟩ := h
  have hrow : Side n (numCaps n) (capFn (capList n (der n))) (rowCost U) (cost U) :=
    ⟨(cost_eq_sum_rowCost U).symm, fun k hk1 hk =>
      (capsOK_sound hbud (by omega) U hU hper hcaps hk1 hk).1⟩
  have hcol : Side n (numCaps n) (capFn (capList n (der n))) (colCost U) (cost U) :=
    ⟨(cost_eq_sum_colCost U).symm, fun k hk1 hk =>
      (capsOK_sound hbud (by omega) U hU hper hcaps hk1 hk).2⟩
  obtain ⟨lo, hi, h1, h2, hok⟩ :=
    Finite.visit_sound _ _ _ _ hvis (cost U) hcost
      (hrow.le_hmax (numCaps_lt (by omega)) (one_le_numCaps (by omega)))
  exact mid_cell_sound hexp hfa htv ht1 hts hn U hU hper (Finite.tauQ_cast n) htau1
    (numCaps_lt (by omega)) hrow hcol h1 h2 hok

end Cells
end Structural
end Minc24
