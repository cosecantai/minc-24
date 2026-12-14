/-
Combinatorics of one line (row or column) of `U`: the support of the corresponding line of
`Δ = J - U`.
-/
import Minc24.OpNorm.Basic

open Finset Matrix

namespace Minc24

theorem entry_abs_eq (m : ℕ) :
    |1 - (m : ℝ)| = (if m ≠ 1 then (1 : ℝ) else 0) + ((m - 2 : ℕ) : ℝ) := by
  rcases m with _ | _ | k
  · simp
  · simp
  · have h : (1 : ℝ) - ((k + 1 + 1 : ℕ) : ℝ) = -(k + 1) := by push_cast; ring
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
    simp
    ring

theorem entry_count_le (m : ℕ) :
    (if m ≠ 1 then 1 else 0) + 3 * (m - 2) + m ≤ 2 * m.choose 2 + 1 := by
  rcases m with _ | _ | k
  · simp
  · simp
  · rw [two_mul_choose_two]
    have h1 : k + 1 + 1 ≠ 1 := by omega
    have h2 : k + 1 + 1 - 2 = k := by omega
    simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, h2]
    have e : (k + 1 + 1) * (k + 1) = k * k + 3 * k + 2 := by ring
    have := Nat.le_mul_self k
    omega

theorem three_mul_le_choose (m : ℕ) : 3 * (m - 2) ≤ m.choose 2 := by
  rcases m with _ | _ | k
  · simp
  · simp
  · have h := two_mul_choose_two (k + 1)
    have h2 : k + 1 + 1 - 2 = k := by omega
    rw [h2]
    have e : (k + 1 + 1) * (k + 1) = k * k + 3 * k + 2 := by ring
    have h3 : 3 * k ≤ k * k + 2 := by
      rcases Nat.lt_or_ge k 3 with hk | hk
      · interval_cases k <;> simp
      · have := Nat.mul_le_mul_right k hk
        omega
    omega

/-- The line of `Δ` attached to a line `m` of `U` (entries summing to `card - 1`):
`∑ |Δ_j| q_j` is a sum of `q` over the support `K` plus the excess terms `(m_j - 2) q_j`,
and `|K| + 3 l ≤ 2 v + 1`, `3 l ≤ v`, where `l = ∑ (m_j - 2)` and `v` is the half-cost. -/
theorem line_abs_sum {κ : Type*} [Fintype κ] (m : κ → ℕ)
    (hm : ∑ j, m j + 1 = Fintype.card κ) :
    ∃ K : Finset κ,
      (∀ q : κ → ℝ, ∑ j, |1 - (m j : ℝ)| * q j
          = ∑ j ∈ K, q j + ∑ j, ((m j - 2 : ℕ) : ℝ) * q j) ∧
      1 ≤ K.card ∧ K.card + 3 * ∑ j, (m j - 2) ≤ 2 * (∑ j, (m j).choose 2) + 1 ∧
      3 * ∑ j, (m j - 2) ≤ ∑ j, (m j).choose 2 := by
  classical
  refine ⟨Finset.univ.filter (fun j => m j ≠ 1), ?_, ?_, ?_, ?_⟩
  · intro q
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [entry_abs_eq]
    by_cases hj : m j = 1 <;> simp [hj, add_mul]
  · rw [Nat.succ_le_iff, Finset.card_pos]
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    have h1 : ∑ j, m j = Fintype.card κ := by
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun j hj => by simpa using hcon hj
    omega
  · rw [Finset.card_filter]
    have h1 : ∑ j, ((if m j ≠ 1 then 1 else 0) + 3 * (m j - 2) + m j)
        ≤ ∑ j, (2 * (m j).choose 2 + 1) :=
      Finset.sum_le_sum fun j _ => entry_count_le (m j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at h1
    omega
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => three_mul_le_choose (m j)

/-- Row analysis for the weighted-lines lemma. -/
theorem line_weighted {κ : Type*} [Fintype κ] (m c : κ → ℕ)
    (hm : ∑ j, m j + 1 = Fintype.card κ) (V : ℕ → ℕ) (hV : Monotone V)
    (hc : ∀ j, c j ≤ V 1) (hK : ∀ K : Finset κ, 1 ≤ K.card → ∑ j ∈ K, c j ≤ V K.card)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ l : ℕ, 3 * l ≤ ∑ j, (m j).choose 2 ∧
      ∑ j, |1 - (m j : ℝ)| * (w + c j)
        ≤ ((2 * (∑ j, (m j).choose 2) + 1 - 2 * l : ℕ) : ℝ) * w
          + (V (min (Fintype.card κ) (2 * (∑ j, (m j).choose 2) + 1 - 3 * l)) : ℝ)
          + (l : ℝ) * (V 1 : ℝ) := by
  obtain ⟨K, hid, hK1, hK2, hl⟩ := line_abs_sum m hm
  refine ⟨∑ j, (m j - 2), hl, ?_⟩
  rw [hid]
  have e1 : ∑ j ∈ K, (w + (c j : ℝ)) = (K.card : ℝ) * w + ((∑ j ∈ K, c j : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib]
    simp
  have e2 : ∑ j, ((m j - 2 : ℕ) : ℝ) * (w + (c j : ℝ))
      = ((∑ j, (m j - 2) : ℕ) : ℝ) * w + ((∑ j, (m j - 2) * c j : ℕ) : ℝ) := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ j ∈ K, c j ≤ V (min (Fintype.card κ) (2 * (∑ j, (m j).choose 2) + 1
      - 3 * ∑ j, (m j - 2))) := by
    refine (hK K hK1).trans (hV (le_min K.card_le_univ ?_))
    omega
  have h2 : ∑ j, (m j - 2) * c j ≤ (∑ j, (m j - 2)) * V 1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hc j)
  have h3 : K.card + ∑ j, (m j - 2) ≤ 2 * (∑ j, (m j).choose 2) + 1 - 2 * ∑ j, (m j - 2) := by
    omega
  have h1' : ((∑ j ∈ K, c j : ℕ) : ℝ) ≤ (V (min (Fintype.card κ)
      (2 * (∑ j, (m j).choose 2) + 1 - 3 * ∑ j, (m j - 2))) : ℝ) := by exact_mod_cast h1
  have h2' : ((∑ j, (m j - 2) * c j : ℕ) : ℝ) ≤ ((∑ j, (m j - 2) : ℕ) : ℝ) * (V 1 : ℝ) := by
    exact_mod_cast h2
  have h3' : (K.card : ℝ) + ((∑ j, (m j - 2) : ℕ) : ℝ)
      ≤ ((2 * (∑ j, (m j).choose 2) + 1 - 2 * ∑ j, (m j - 2) : ℕ) : ℝ) := by exact_mod_cast h3
  have h4 := mul_le_mul_of_nonneg_right h3' hw
  rw [e1, e2]
  linarith

end Minc24
