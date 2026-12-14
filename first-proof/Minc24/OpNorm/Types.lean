/-
Lemma 5.5 (line types).
-/
import Minc24.OpNorm.Line

open Finset Matrix

namespace Minc24

/-- `W = (3 + √17)/2`, the positive root of `W² - 3W - 2`. -/
noncomputable def typeW : ℝ := (3 + Real.sqrt 17) / 2

/-- `y = W(W-1)/4 = W/(W-2)`. -/
noncomputable def typeY : ℝ := typeW * (typeW - 1) / 4

/-- The weight of a line of half-cost `c ≤ 2`. -/
noncomputable def typeWt (c : ℕ) : ℝ := if c = 0 then 1 else if c = 1 then typeY else typeW

theorem typeW_sq : typeW ^ 2 = 3 * typeW + 2 := by
  unfold typeW
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]

theorem typeW_gt : 3 < typeW := by
  have h : (3 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold typeW; linarith

theorem typeW_lt : typeW < 5 := by
  have h : Real.sqrt 17 < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold typeW; linarith

theorem typeW_pos : 0 < typeW := by linarith [typeW_gt]

theorem one_le_typeY : 1 ≤ typeY := by
  unfold typeY; nlinarith [typeW_gt]

theorem typeY_le : typeY ≤ typeW := by
  unfold typeY; nlinarith [typeW_gt, typeW_lt]

theorem typeW_add_two : typeW + 2 * typeY = typeW * typeY := by
  unfold typeY
  linear_combination (-(typeW / 4)) * typeW_sq

theorem typeW_add_four : typeW + 4 * typeY = typeW * typeW := by
  unfold typeY; ring

theorem typeWt_pos (c : ℕ) : 0 < typeWt c := by
  unfold typeWt
  split_ifs
  · exact one_pos
  · linarith [one_le_typeY]
  · exact typeW_pos

theorem typeWt_le_W (c : ℕ) : typeWt c ≤ typeW := by
  unfold typeWt
  split_ifs
  · linarith [typeW_gt]
  · exact typeY_le
  · exact le_rfl

theorem typeWt_le_Y {c : ℕ} (hc : c ≤ 2) (hc2 : c ≠ 2) : typeWt c ≤ typeY := by
  unfold typeWt
  split_ifs
  · exact one_le_typeY
  · exact le_rfl
  · omega

theorem typeW_mul_typeWt {v : ℕ} (hv : v ≤ 2) :
    typeW + 2 * (v : ℝ) * typeY = typeW * typeWt v := by
  interval_cases v
  · simp [typeWt]
  · simp [typeWt, typeW_add_two]
  · simp only [typeWt]; norm_num; linarith [typeW_add_four]

theorem sum_typeWt_le {κ : Type*} [Fintype κ] (c : κ → ℕ) (hc : ∀ j, c j ≤ 2)
    (huniq : ∀ j j', c j = 2 → c j' = 2 → j = j') (K : Finset κ) (hK : 1 ≤ K.card) :
    ∑ j ∈ K, typeWt (c j) ≤ typeW + ((K.card - 1 : ℕ) : ℝ) * typeY := by
  classical
  by_cases hex : ∃ j0 ∈ K, c j0 = 2
  · obtain ⟨j0, hj0, hc0⟩ := hex
    rw [← Finset.add_sum_erase K _ hj0]
    have h1 : ∑ j ∈ K.erase j0, typeWt (c j) ≤ (K.erase j0).card • typeY := by
      refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
      refine typeWt_le_Y (hc j) fun hcj => ?_
      exact (Finset.mem_erase.mp hj).1 (huniq j j0 hcj hc0)
    rw [Finset.card_erase_of_mem hj0, nsmul_eq_mul] at h1
    linarith [typeWt_le_W (c j0)]
  · push Not at hex
    have h1 : ∑ j ∈ K, typeWt (c j) ≤ K.card • typeY :=
      Finset.sum_le_card_nsmul _ _ _ fun j hj => typeWt_le_Y (hc j) (hex j hj)
    rw [nsmul_eq_mul] at h1
    have e : (K.card : ℝ) = ((K.card - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hK]; simp
    rw [e] at h1
    linarith [typeY_le]

/-- The Schur-test condition for one line. -/
theorem line_types {κ : Type*} [Fintype κ] (m c : κ → ℕ)
    (hm : ∑ j, m j + 1 = Fintype.card κ) (hv : ∑ j, (m j).choose 2 ≤ 2) (hc : ∀ j, c j ≤ 2)
    (huniq : ∀ j j', c j = 2 → c j' = 2 → j = j') :
    ∑ j, |1 - (m j : ℝ)| * typeWt (c j) ≤ typeW * typeWt (∑ j, (m j).choose 2) := by
  obtain ⟨K, hid, hK1, hK2, hl⟩ := line_abs_sum m hm
  have hl0 : ∑ j, (m j - 2) = 0 := by omega
  have hz : ∀ j, m j - 2 = 0 := fun j => (Finset.sum_eq_zero_iff.mp hl0) j (Finset.mem_univ j)
  rw [hid, ← typeW_mul_typeWt hv]
  have h0 : ∑ j, ((m j - 2 : ℕ) : ℝ) * typeWt (c j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hz j]; simp
  rw [h0, add_zero]
  refine (sum_typeWt_le c hc huniq K hK1).trans ?_
  have h1 : K.card - 1 ≤ 2 * ∑ j, (m j).choose 2 := by omega
  have h2 : ((K.card - 1 : ℕ) : ℝ) ≤ 2 * ((∑ j, (m j).choose 2 : ℕ) : ℝ) := by exact_mod_cast h1
  nlinarith [one_le_typeY]

theorem types : TypesStatement := by
  intro n U h hr hc hur huc
  have hW : (3 + Real.sqrt 17) / 2 = typeW := rfl
  rw [hW]
  refine ⟨typeW_pos.le, ?_⟩
  have key := schur_test (Dmat n U) (fun i => typeWt (rowCost U i))
    (fun j => typeWt (colCost U j)) typeW typeW (fun j => typeWt_pos _) typeW_pos.le ?_ ?_
  · rwa [← sq] at key
  · intro i
    exact line_types (fun j => U i j) (colCost U) (by rw [Fintype.card_fin]; exact h.row_nat i)
      (hr i) hc huc
  · intro j
    exact line_types (fun i => U i j) (rowCost U) (by rw [Fintype.card_fin]; exact h.col_nat j)
      (hc j) hr hur

end Minc24
