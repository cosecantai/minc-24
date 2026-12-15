/-
Lemma 11.4 (small excess): soundness of the checker `good` of a rectangle.
-/
import Minc24.Structural.Sec11.SmallExcess.Check
import Minc24.Structural.Sec11.SmallExcess.Expansion
import Minc24.Budget.LogBound

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess

open Finset Polynomial

/-! ### Coefficient lists -/

/-- The polynomial with the coefficients `p`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | x :: xs => C x + X * toPoly xs

theorem toPoly_padd : ∀ p q : List ℤ, toPoly (padd p q) = toPoly p + toPoly q
  | [], q => by simp [padd, toPoly]
  | x :: p, [] => by simp [padd, toPoly]
  | x :: p, y :: q => by
    simp only [padd, toPoly, toPoly_padd p q, C_add]
    ring

theorem toPoly_mulLinAux (l : ℤ) : ∀ (prev : ℤ) (p : List ℤ),
    toPoly (mulLinAux l prev p) = C (l * prev) + (1 + C l * X) * toPoly p
  | prev, [] => by simp [mulLinAux, toPoly]
  | prev, x :: xs => by
    simp only [mulLinAux, toPoly, toPoly_mulLinAux l x xs, C_add, C_mul]
    ring

theorem toPoly_mulLin (l : ℤ) (p : List ℤ) : toPoly (mulLin l p) = (1 + C l * X) * toPoly p := by
  unfold mulLin
  split_ifs with h
  · simp [h]
  · rw [toPoly_mulLinAux]; simp

theorem toPoly_map_mul (w : ℤ) : ∀ p : List ℤ, toPoly (p.map (w * ·)) = C w * toPoly p
  | [] => by simp [toPoly]
  | x :: xs => by
    simp only [List.map_cons, toPoly, toPoly_map_mul w xs, C_mul]
    ring

theorem toPoly_smulShift (w : ℤ) (p : List ℤ) : toPoly (smulShift w p) = C w * X * toPoly p := by
  simp only [smulShift, toPoly, toPoly_map_mul, C_0]
  ring

theorem toPoly_append_replicate (p : List ℤ) (k : ℕ) :
    toPoly (p ++ List.replicate k 0) = toPoly p := by
  induction p with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.nil_append] at ih
      simp [List.replicate_succ, toPoly, ih]
  | cons x xs ih => simp only [List.cons_append, toPoly, ih]

/-! ### The polynomial of a rectangle -/

/-- The weight of an unmatched row. -/
noncomputable def uC (c : ℕ) (row : List ℕ) : ℤ[X] := 1 + C (rowL c row) * X

/-- The weight of an unmatched column. -/
noncomputable def vC (ellp : List ℤ) (j : ℕ) : ℤ[X] := 1 + C (ellp.getD j 0) * X

/-- The weight of a matched pair. -/
noncomputable def wC (row : List ℕ) (j : ℕ) : ℤ[X] := C (1 - (row.getD j 1 : ℤ)) * X

theorem toFinset_erase_of_nodup {l : List ℕ} (h : l.Nodup) (j : ℕ) :
    (l.erase j).toFinset = l.toFinset.erase j := by
  ext x
  simp [h.mem_erase_iff]

theorem toPoly_foldr_cols (ellp : List ℤ) : ∀ l : List ℕ, l.Nodup →
    toPoly (l.foldr (fun j p => mulLin (ellp.getD j 0) p) [1]) = ∏ j ∈ l.toFinset, vC ellp j
  | [], _ => by simp [toPoly]
  | j :: l, h => by
    rw [List.foldr_cons, toPoly_mulLin, toPoly_foldr_cols ellp l (List.nodup_cons.mp h).2,
      List.toFinset_cons, Finset.prod_insert (by simpa using (List.nodup_cons.mp h).1)]
    rfl

theorem toPoly_foldr_row (row : List ℕ) (g : ℕ → List ℤ) (init : List ℤ) : ∀ l : List ℕ,
    l.Nodup →
    toPoly (l.foldr (fun j acc => if row.getD j 1 = 1 then acc
        else padd (smulShift (1 - (row.getD j 1 : ℤ)) (g j)) acc) init)
      = toPoly init + ∑ j ∈ l.toFinset, wC row j * toPoly (g j)
  | [], _ => by simp
  | j :: l, h => by
    rw [List.foldr_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using (List.nodup_cons.mp h).1)]
    have ih := toPoly_foldr_row row g init l (List.nodup_cons.mp h).2
    split_ifs with h1
    · rw [ih, wC, h1]; simp
    · rw [toPoly_padd, toPoly_smulShift, ih, wC]; ring

/-- The checker computes the sum over the partial matchings of the rectangle. -/
theorem toPoly_Fc (c : ℕ) (ellp : List ℤ) : ∀ (rows : List (List ℕ)) (avail : List ℕ),
    avail.Nodup →
    toPoly (Fc c ellp rows avail) = matchSum (uC c) (vC ellp) wC rows avail.toFinset
  | [], avail, h => by
    simp only [Fc, matchSum]
    exact toPoly_foldr_cols ellp avail h
  | row :: rest, avail, h => by
    simp only [Fc, matchSum]
    rw [toPoly_foldr_row row (fun j => Fc c ellp rest (avail.erase j)) _ avail h, toPoly_mulLin,
      toPoly_Fc c ellp rest avail h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toPoly_Fc c ellp rest (avail.erase j) (h.erase j), toFinset_erase_of_nodup h]

/-! ### The expansion in derangement numbers -/

/-- `∑_j h_j (1 + X)^j (-X)^(m - j)` for the list `h_0, …, h_m`. -/
noncomputable def ev2 : List ℤ → ℤ[X]
  | [] => 0
  | h :: hs => C h * (-X) ^ hs.length + (1 + X) * ev2 hs

theorem length_mul1p : ∀ (p : ℤ) (acc : List ℤ), (mul1p p acc).length = acc.length + 1
  | p, [] => rfl
  | p, x :: xs => by simp [mul1p, length_mul1p x xs]

theorem ev2_mul1p : ∀ (p : ℤ) (acc : List ℤ),
    ev2 (mul1p p acc) = C p * (-X) ^ acc.length + ev2 acc
  | p, [] => by simp [mul1p, ev2]
  | p, x :: xs => by
    simp only [mul1p, ev2, ev2_mul1p x xs, length_mul1p, List.length_cons, C_add]
    ring

theorem length_toD : ∀ (fs acc : List ℤ) (s : ℤ), (toD acc s fs).length = acc.length + fs.length
  | [], acc, s => by simp [toD]
  | f :: fs, acc, s => by
    simp only [toD, length_toD fs, length_mul1p, List.length_cons]
    ring

theorem ev2_toD : ∀ (fs acc : List ℤ) (s : ℤ), s = (-1) ^ acc.length →
    ev2 (toD acc s fs) = ev2 acc + X ^ acc.length * toPoly fs
  | [], acc, s, _ => by simp [toD, toPoly]
  | f :: fs, acc, s, hs => by
    simp only [toD]
    rw [ev2_toD fs (mul1p (s * f) acc) (-s) (by rw [length_mul1p, pow_succ, hs]; ring),
      ev2_mul1p, length_mul1p, toPoly, hs]
    have h1 : (C ((-1 : ℤ) ^ acc.length * f) : ℤ[X]) * (-X) ^ acc.length
        = C f * X ^ acc.length := by
      rw [C_mul, C_pow, C_neg, C_1, neg_pow (X : ℤ[X])]
      have h2 : ((-1 : ℤ[X]) ^ acc.length) * ((-1 : ℤ[X]) ^ acc.length) = 1 := by
        rw [← mul_pow]; simp
      linear_combination (C f * X ^ acc.length) * h2
    rw [h1]
    ring

/-- `∑_j h_j D_{t+j}`. -/
def DS : List ℤ → ℕ → ℤ
  | [], _ => 0
  | h :: hs, t => h * (numDerangements t : ℤ) + DS hs (t + 1)

theorem Phi_mul_neg_X_pow (m : ℕ) (p : ℤ[X]) : ∀ k : ℕ, Phi (m + k) (p * (-X) ^ k) = Phi m p
  | 0 => by simp
  | k + 1 => by
    have h : p * (-X) ^ (k + 1) = X * (-(p * (-X) ^ k)) := by ring
    rw [← add_assoc, h, Phi_X_mul, Phi_neg, neg_neg, Phi_mul_neg_X_pow m p k]

theorem Phi_ev2 : ∀ (hs : List ℤ) (t n : ℕ), n + 1 = t + hs.length →
    Phi n ((1 + X) ^ t * ev2 hs) = DS hs t
  | [], t, n, _ => by simp [ev2, DS, Phi_zero]
  | h :: hs, t, n, hn => by
    simp only [List.length_cons] at hn
    have hn' : n = t + hs.length := by omega
    have h1 : (1 + X : ℤ[X]) ^ t * ev2 (h :: hs)
        = C h * ((1 + X) ^ t * (-X) ^ hs.length) + (1 + X) ^ (t + 1) * ev2 hs := by
      simp only [ev2]; ring
    rw [h1, Phi_add, Phi_C_mul, Phi_ev2 hs (t + 1) n (by omega), DS, hn', Phi_mul_neg_X_pow,
      Phi_one_add_X_pow]

theorem length_decLast : ∀ hs : List ℤ, (decLast hs).length = hs.length
  | [] => rfl
  | [h] => rfl
  | h :: h' :: hs => by simp [decLast, length_decLast (h' :: hs)]

theorem DS_decLast : ∀ (hs : List ℤ) (t : ℕ), hs ≠ [] →
    DS (decLast hs) t = DS hs t - (numDerangements (t + hs.length - 1) : ℤ)
  | [], _, h => absurd rfl h
  | [h], t, _ => by simp [decLast, DS]; ring
  | h :: h' :: hs, t, _ => by
    simp only [decLast, DS]
    have := DS_decLast (h' :: hs) (t + 1) (by simp)
    simp only [DS, List.length_cons] at this ⊢
    rw [this, show t + 1 + (hs.length + 1) - 1 = t + (hs.length + 1 + 1) - 1 by omega]
    ring

theorem dot_range' : ∀ (vs : List ℤ) (t len : ℕ), vs.length ≤ len →
    dot vs ((List.range' t len).map fun k => (numDerangements k : ℤ)) = DS vs t
  | [], _, _, _ => by simp [dot, DS]
  | v :: vs, t, 0, h => by simp at h
  | v :: vs, t, len + 1, h => by
    simp only [List.range'_succ, List.map_cons, dot, DS]
    rw [dot_range' vs (t + 1) len (by simpa using h)]

theorem dtab_eq : dtab = (List.range' 0 20).map fun k => (numDerangements k : ℤ) := by
  simp [dtab, List.range', numDerangements]

theorem dtab_tail_eq : dtab.tail = (List.range' 1 19).map fun k => (numDerangements k : ℤ) := by
  simp [dtab, List.range', numDerangements]

theorem numDerangements_succ_ge (s : ℕ) :
    (s : ℤ) * (numDerangements s : ℤ) ≤ (numDerangements (s + 1) : ℤ) := by
  rcases s with _ | s
  · simp
  · rw [numDerangements_add_two]
    push_cast
    have h1 : (0 : ℤ) ≤ (numDerangements s : ℤ) := Int.natCast_nonneg _
    have h2 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
    nlinarith

theorem horner_sound (t : ℕ) (ht : 2 ≤ t) : ∀ (rest W : List ℤ) (z : ℤ),
    horner rest (rest.length - 1) z = true →
    z * (numDerangements (t + rest.length) : ℤ) ≤ DS W (t + rest.length) →
    0 < DS (rest.reverse ++ W) t
  | [], W, z, h, hz => by
    simp only [horner, decide_eq_true_eq] at h
    simp only [List.length_nil, add_zero] at hz
    have hD : (0 : ℤ) < (numDerangements t : ℤ) := by exact_mod_cast numDerangements_pos ht
    simpa using lt_of_lt_of_le (mul_pos h hD) hz
  | v :: rest, W, z, h, hz => by
    simp only [horner, List.length_cons, Nat.add_sub_cancel, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hz0, h⟩ := h
    simp only [List.length_cons] at hz
    have key : (v + (2 + (rest.length : ℤ)) * z) * (numDerangements (t + rest.length) : ℤ)
        ≤ DS (v :: W) (t + rest.length) := by
      simp only [DS]
      have h1 := numDerangements_succ_ge (t + rest.length)
      have h2 : (0 : ℤ) ≤ (numDerangements (t + rest.length) : ℤ) := Int.natCast_nonneg _
      have h3 : (2 : ℤ) + rest.length ≤ ((t + rest.length : ℕ) : ℤ) := by push_cast; omega
      have h4 : (2 + (rest.length : ℤ)) * (numDerangements (t + rest.length) : ℤ)
          ≤ (numDerangements (t + rest.length + 1) : ℤ) :=
        le_trans (mul_le_mul_of_nonneg_right h3 h2) h1
      have h5 := mul_le_mul_of_nonneg_left h4 hz0
      rw [show t + (rest.length + 1) = t + rest.length + 1 by ring] at hz
      nlinarith
    have := horner_sound t ht rest (v :: W) _ h key
    simpa using this

/-- **Soundness of the test of a rectangle.**  If `good c X` then for every `t` the value of
`Φ` at `(1 + X)^t F` exceeds the derangement number. -/
theorem good_sound (c : ℕ) (X : List (List ℕ)) (h : good c X = true) (t : ℕ) :
    (numDerangements (t + ((X.length : ℤ) + (colL c X).sum).toNat) : ℤ)
      < Phi (t + ((X.length : ℤ) + (colL c X).sum).toNat)
          ((1 + Polynomial.X) ^ t * toPoly (Fc c (colL c X) X (List.range c))) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlen, hm⟩, h0⟩, h1⟩, hh⟩ := h
  set m := ((X.length : ℤ) + (colL c X).sum).toNat with hmdef
  set f := Fc c (colL c X) X (List.range c) with hf
  set fs := f ++ List.replicate (m + 1 - f.length) 0 with hfs
  set hs := toD [] 1 fs with hhs
  have hfsl : fs.length = m + 1 := by
    rw [hfs, List.length_append, List.length_replicate]; omega
  have hhsl : hs.length = m + 1 := by rw [hhs, length_toD, hfsl]; simp
  have hev : ev2 hs = toPoly f := by
    rw [hhs, ev2_toD fs [] 1 (by simp), hfs, toPoly_append_replicate]; simp [ev2]
  have hne : hs ≠ [] := by
    intro hc; rw [hc] at hhsl; simp at hhsl
  have hPhi : Phi (t + m) ((1 + Polynomial.X) ^ t * toPoly f) = DS hs t := by
    rw [← hev]; exact Phi_ev2 hs t (t + m) (by rw [hhsl]; ring)
  have hgap : DS (decLast hs) t = DS hs t - (numDerangements (t + m) : ℤ) := by
    rw [DS_decLast hs t hne, hhsl]; rfl
  have hvl : (decLast hs).length = m + 1 := by rw [length_decLast, hhsl]
  have hpos : 0 < DS (decLast hs) t := by
    rcases t with _ | _ | t
    · rw [← dot_range' (decLast hs) 0 20 (by omega), ← dtab_eq]; exact h0
    · rw [← dot_range' (decLast hs) 1 19 (by omega), ← dtab_tail_eq]; exact h1
    · have := horner_sound (t + 2) (by omega) (decLast hs).reverse [] 0
        (by rw [List.length_reverse]; exact hh) (by simp [DS])
      simpa using this
  rw [hPhi]
  linarith

end SmallExcess
end Sec11
end Structural
end Minc24
