/-
Lemma 5.4 (weighted lines).
-/
import Minc24.OpNorm.Line

open Finset Matrix

namespace Minc24

theorem weighted : WeightedStatement := by
  intro n U V w W h hV hVr hVc hw hW
  have hW1 : 1 ≤ W := by
    have h0 := hW 0 0 (Nat.zero_le _) (by norm_num)
    have hv : (0 : ℝ) ≤ V (min n 1) := Nat.cast_nonneg _
    simp only [mul_zero, zero_add, Nat.sub_zero, Nat.cast_one, one_mul, Nat.cast_zero,
      zero_mul, add_zero] at h0
    by_contra hcon
    push Not at hcon
    nlinarith
  have hcr : ∀ i, rowCost U i ≤ V 1 := fun i =>
    (le_topSum_one' _ i).trans (hVr 1 le_rfl (Fin.pos i))
  have hcc : ∀ j, colCost U j ≤ V 1 := fun j =>
    (le_topSum_one' _ j).trans (hVc 1 le_rfl (Fin.pos j))
  have hKr : ∀ K : Finset (Fin n), 1 ≤ K.card → ∑ i ∈ K, rowCost U i ≤ V K.card := fun K hK =>
    (sum_le_topSum _ K).trans (hVr _ hK (K.card_le_univ.trans_eq (Fintype.card_fin n)))
  have hKc : ∀ K : Finset (Fin n), 1 ≤ K.card → ∑ j ∈ K, colCost U j ≤ V K.card := fun K hK =>
    (sum_le_topSum _ K).trans (hVc _ hK (K.card_le_univ.trans_eq (Fintype.card_fin n)))
  refine ⟨by linarith, ?_⟩
  have key := schur_test (Dmat n U) (fun i => w + rowCost U i) (fun j => w + colCost U j) W W
    (fun j => by positivity) (by linarith) ?_ ?_
  · rwa [← sq] at key
  · intro i
    obtain ⟨l, hl, hle⟩ := line_weighted (fun j => U i j) (colCost U)
      (by rw [Fintype.card_fin]; exact h.row_nat i) V hV hcc hKc w hw.le
    rw [Fintype.card_fin] at hle
    exact hle.trans (hW (rowCost U i) l (hcr i) hl)
  · intro j
    obtain ⟨l, hl, hle⟩ := line_weighted (fun i => U i j) (rowCost U)
      (by rw [Fintype.card_fin]; exact h.col_nat j) V hV hcr hKr w hw.le
    rw [Fintype.card_fin] at hle
    exact hle.trans (hW (colCost U j) l (hcc j) hl)

end Minc24
