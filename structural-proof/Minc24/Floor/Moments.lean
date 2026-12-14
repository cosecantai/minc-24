/-
Section 5 of the paper, part (E3): the moments of `B = U/d - J/n` (line sums, energies,
and the integer floors of Lemma 5.3 for the third and fourth moments).
-/
import Minc24.Defs
open Finset Matrix
namespace Minc24

theorem Floor.lineSum_sum_real {n : ℕ} {U : Matrix (Fin n) (Fin n) ℕ} (hU : LineSum U (n - 1))
    (hn : 1 ≤ n) (i : Fin n) : ∑ j, (U i j : ℝ) = (n : ℝ) - 1 := by
  have := hU.1 i
  rw [← Nat.cast_sum, this, Nat.cast_sub hn, Nat.cast_one]

/-- rows and columns of B sum to zero -/
theorem Bmat_row_sum {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (i : Fin n) : ∑ j, Bmat n U i j = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Bmat, Finset.sum_sub_distrib, ← Finset.sum_div, Floor.lineSum_sum_real hU (by omega) i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem Bmat_col_sum {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (j : Fin n) : ∑ i, Bmat n U i j = 0 :=
  Bmat_row_sum hn Uᵀ (⟨hU.2, hU.1⟩) j

/-- squared length of a row of B:  (x + 2h)/d²  with x = d/n -/
theorem Bmat_row_energy {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) (i : Fin n) :
    ∑ j, Bmat n U i j ^ 2
      = (((n:ℝ) - 1) / n + 2 * (rowCost U i : ℝ)) / ((n:ℝ) - 1) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs := Floor.lineSum_sum_real hU (by omega) i
  have key : ∀ j, Bmat n U i j ^ 2 = (2 * ((U i j).choose 2 : ℝ) + (1 - 2 * ((n : ℝ) - 1) / n) * (U i j : ℝ)
      + (((n : ℝ) - 1) / n) ^ 2) / ((n : ℝ) - 1) ^ 2 := by
    intro j
    rw [Nat.cast_choose_two, Bmat]
    field_simp
    ring
  simp only [key, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hs, rowCost,
    Nat.cast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem Bmat_col_energy {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) (j : Fin n) :
    ∑ i, Bmat n U i j ^ 2
      = (((n:ℝ) - 1) / n + 2 * (colCost U j : ℝ)) / ((n:ℝ) - 1) ^ 2 :=
  Bmat_row_energy hn Uᵀ (⟨hU.2, hU.1⟩) j

/-- u = (d + 2H)/d² -/
theorem Bmat_energy {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    ∑ i, ∑ j, Bmat n U i j ^ 2 = uOf n (cost U) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [Bmat_row_energy hn U hU, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, uOf]
  have : ((cost U : ℕ) : ℝ) = ∑ i, (rowCost U i : ℝ) := by
    rw [← Nat.cast_sum]; rfl
  rw [this]
  field_simp

namespace Floor

theorem cube_ge (m : ℕ) (x : ℝ) :
    (m : ℝ) * (1 - x) ^ 3 - (1 - (m : ℝ)) * x ^ 3 + 6 * (m.choose 2 : ℝ) * (1 - x)
      ≤ ((m : ℝ) - x) ^ 3 := by
  rw [Nat.cast_choose_two]
  have h : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rcases m with _ | _ | k
    · simp
    · simp
    · push_cast
      have : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1) * ((k : ℝ) + 1 + 1 - 2)
          = ((k : ℝ) + 2) * ((k : ℝ) + 1) * k := by ring
      rw [this]; positivity
  nlinarith [h]

theorem fourth_ge (m : ℕ) (x : ℝ) (hx1 : x ≤ 1) :
    (m : ℝ) * (1 - x) ^ 4 + (1 - (m : ℝ)) * x ^ 4 + 2 * (m.choose 2 : ℝ)
      ≤ ((m : ℝ) - x) ^ 4 := by
  rw [Nat.cast_choose_two]
  have h : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) *
      (((m : ℝ) - 1) * ((m : ℝ) - 2) + (1 - x) * (4 * (m : ℝ) - 2 - 6 * x)) := by
    rcases m with _ | _ | k
    · simp
    · simp
    · push_cast
      have h1 : 0 ≤ 1 - x := by linarith
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h2 : 0 ≤ 4 * ((k : ℝ) + 1 + 1) - 2 - 6 * x := by linarith
      have h3 : 0 ≤ ((k : ℝ) + 1 + 1 - 1) * ((k : ℝ) + 1 + 1 - 2) := by
        have : ((k : ℝ) + 1 + 1 - 1) * ((k : ℝ) + 1 + 1 - 2) = ((k : ℝ) + 1) * k := by ring
        rw [this]; positivity
      have h4 : 0 ≤ ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1) := by
        have : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 1 - 1) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by ring
        rw [this]; positivity
      exact mul_nonneg h4 (add_nonneg h3 (mul_nonneg h1 h2))
  nlinarith [h]

theorem sum_affine {n : ℕ} (hn : 1 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (c1 c0 c2 : ℝ) :
    ∑ i, ∑ j, (c1 * (U i j : ℝ) + c0 + c2 * ((U i j).choose 2 : ℝ))
      = c1 * ((n : ℝ) * ((n : ℝ) - 1)) + (n : ℝ) * (n : ℝ) * c0 + c2 * (cost U : ℝ) := by
  have hc : ((cost U : ℕ) : ℝ) = ∑ i, ∑ j, ((U i j).choose 2 : ℝ) := by
    simp only [cost, Nat.cast_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, lineSum_sum_real hU hn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
  ring

/-- Lemma 5.3, third moment. -/
theorem M3_ge {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    M3minus n (cost U) ≤ ∑ i, ∑ j, Bmat n U i j ^ 3 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd' : (n : ℝ) - 1 ≠ 0 := hd.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((n : ℝ) - 1) / n := ⟨_, rfl⟩
  have key : ∀ i j, ((1 - x) ^ 3 + x ^ 3) / ((n : ℝ) - 1) ^ 3 * (U i j : ℝ) + -x ^ 3 / ((n : ℝ) - 1) ^ 3
      + 6 * (1 - x) / ((n : ℝ) - 1) ^ 3 * ((U i j).choose 2 : ℝ) ≤ Bmat n U i j ^ 3 := by
    intro i j
    have h := cube_ge (U i j) x
    have e : Bmat n U i j = ((U i j : ℝ) - x) / ((n : ℝ) - 1) := by
      rw [Bmat, hx]; field_simp
    rw [e, div_pow, le_div_iff₀ (pow_pos hd _)]
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j)
  rw [sum_affine (by omega) U hU, M3minus, hx]
  field_simp
  ring

/-- Lemma 5.3, fourth moment. -/
theorem M4_ge {n : ℕ} (hn : 2 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    M4minus n (cost U) ≤ ∑ i, ∑ j, Bmat n U i j ^ 4 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hd : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd' : (n : ℝ) - 1 ≠ 0 := hd.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((n : ℝ) - 1) / n := ⟨_, rfl⟩
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hn0]; linarith
  have key : ∀ i j, ((1 - x) ^ 4 - x ^ 4) / ((n : ℝ) - 1) ^ 4 * (U i j : ℝ) + x ^ 4 / ((n : ℝ) - 1) ^ 4
      + 2 / ((n : ℝ) - 1) ^ 4 * ((U i j).choose 2 : ℝ) ≤ Bmat n U i j ^ 4 := by
    intro i j
    have h := fourth_ge (U i j) x hx1
    have e : Bmat n U i j = ((U i j : ℝ) - x) / ((n : ℝ) - 1) := by
      rw [Bmat, hx]; field_simp
    rw [e, div_pow, le_div_iff₀ (pow_pos hd _)]
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j)
  rw [sum_affine (by omega) U hU, M4minus, hx]
  field_simp
  ring

end Floor

end Minc24
