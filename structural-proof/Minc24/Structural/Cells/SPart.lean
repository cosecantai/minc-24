/-
Section 9 of the paper, soundness of the checker: the numbers `S_{k,b}`.
The three-term recurrence `S_{k+1,b} = k S_{k,b} - k b S_{k-1,b} + k S_{k-1,b-1}` (proved with the
exponential generating functions `G_b = φ^b/b!`, `φ = (z-1) e^z + 1`), and the table of the
numbers `S_{k,b} n(n-1)⋯(n-b+1)` computed by `sRows`.
-/
import Minc24.Structural.Cells.TwoCoef
import Minc24.Structural.FCoef

open PowerSeries

namespace Minc24
namespace Structural
namespace Cells

/-! ### The generating functions -/

/-- `e^z`. -/
noncomputable def psE : ℚ⟦X⟧ := PowerSeries.mk fun k => (1 : ℚ) / k.factorial

/-- `G_b = ∑_k S_{k,b} z^k/k!`. -/
noncomputable def psG (b : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun k => (Spart b k : ℚ) / k.factorial

/-- `φ = (z-1) e^z + 1`. -/
noncomputable def psPhi : ℚ⟦X⟧ := (X - 1) * psE + 1

theorem ps_ext {f g : ℚ⟦X⟧} (hD : d⁄dX f = d⁄dX g) (h0 : coeff 0 f = coeff 0 g) : f = g := by
  ext n
  rcases n with _ | n
  · exact h0
  · have h := congrArg (coeff n) hD
    rw [coeff_derivative, coeff_derivative] at h
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hn h

theorem coeff_psE (k : ℕ) : coeff k psE = (1 : ℚ) / k.factorial := by
  unfold psE; rw [coeff_mk]

theorem coeff_psG (b k : ℕ) : coeff k (psG b) = (Spart b k : ℚ) / k.factorial := by
  unfold psG; rw [coeff_mk]

theorem psG_zero : psG 0 = 1 := by
  ext k
  rw [coeff_psG, Spart_zero_left, coeff_one]
  rcases k with _ | k
  · simp
  · simp

theorem coeff_zero_psPhi : coeff 0 psPhi = 0 := by
  unfold psPhi
  rw [sub_mul, one_mul, map_add, map_sub, coeff_zero_X_mul, coeff_psE, coeff_zero_one]
  simp

theorem coeff_succ_psPhi (m : ℕ) :
    coeff (m + 1) psPhi = (1 : ℚ) / m.factorial - 1 / (m + 1).factorial := by
  unfold psPhi
  rw [sub_mul, one_mul, map_add, map_sub, coeff_succ_X_mul, coeff_psE, coeff_psE, coeff_one]
  simp

theorem deriv_psPhi : d⁄dX psPhi = X * psE := by
  ext k
  rw [coeff_derivative, coeff_succ_psPhi]
  rcases k with _ | m
  · rw [coeff_zero_X_mul]; simp
  · rw [coeff_succ_X_mul, coeff_psE]
    have h1 : ((m + 1).factorial : ℚ) = (m + 1) * m.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : ((m + 1 + 1).factorial : ℚ) = (m + 2) * ((m + 1) * m.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
    rw [h1, h2]
    push_cast
    field_simp
    ring

theorem deriv_psG (b : ℕ) : d⁄dX (psG (b + 1)) = X * (psE * psG b) := by
  ext k
  rw [coeff_derivative, coeff_psG]
  rcases k with _ | m
  · rw [coeff_zero_X_mul, Spart_succ]
    simp
  · rw [coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Spart_succ]
    have hI : Finset.Icc 2 (m + 1 + 1) = Finset.Ico 2 (2 + (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_psE, coeff_psG]
    have e2 : 2 + i - 1 = i + 1 := by omega
    have e3 : m + 1 + 1 - (2 + i) = m - i := by omega
    rw [e2, e3]
    have hc := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ m + 1 by omega)
    have e4 : m + 1 - (i + 1) = m - i := by omega
    rw [e4] at hc
    have hc' : ((m + 1).choose (i + 1) : ℚ) * ((i + 1) * i.factorial) * (m - i).factorial
        = (m + 1).factorial := by
      rw [← hc, Nat.factorial_succ]; push_cast; ring
    have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((m - i).factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have h4 : ((m + 1 + 1).factorial : ℚ) = (m + 2) * (m + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h4, ← hc']
    push_cast
    have h5 : ((m + 1).choose (i + 1) : ℚ) ≠ 0 := by
      have : 0 < (m + 1).choose (i + 1) := Nat.choose_pos (by omega)
      positivity
    field_simp
    ring

/-- `(b+1) G_{b+1} = φ G_b`. -/
theorem psG_succ (b : ℕ) : ((b : ℚ⟦X⟧) + 1) * psG (b + 1) = psPhi * psG b := by
  have h0 : ∀ b : ℕ, coeff 0 (((b : ℚ⟦X⟧) + 1) * psG (b + 1)) = coeff 0 (psPhi * psG b) := by
    intro b
    have e : ((b : ℚ⟦X⟧) + 1) = C ((b : ℚ) + 1) := by simp
    rw [e, coeff_C_mul, coeff_psG, Spart_succ, coeff_mul]
    simp [coeff_zero_psPhi]
  have hd : ∀ b : ℕ, d⁄dX (((b : ℚ⟦X⟧) + 1) * psG (b + 1))
      = ((b : ℚ⟦X⟧) + 1) * (X * (psE * psG b)) := by
    intro b
    have e : ((b : ℚ⟦X⟧) + 1) = C ((b : ℚ) + 1) := by simp
    rw [e, Derivation.leibniz, derivative_C, deriv_psG]
    simp
  induction b with
  | zero =>
    apply ps_ext _ (h0 0)
    rw [hd, psG_zero, mul_one, Derivation.leibniz, deriv_psPhi, derivative_one]
    simp
  | succ b ih =>
    apply ps_ext _ (h0 (b + 1))
    rw [hd, Derivation.leibniz, deriv_psPhi, deriv_psG]
    simp only [smul_eq_mul]
    have : psPhi * (X * (psE * psG b)) = X * psE * (((b : ℚ⟦X⟧) + 1) * psG (b + 1)) := by
      rw [ih]; ring
    push_cast
    linear_combination -this

/-- The three-term recurrence. -/
theorem Spart_three_rat (b j : ℕ) :
    (Spart (b + 1) (j + 2) : ℚ)
      = ((j : ℚ) + 1) * (Spart (b + 1) (j + 1) - ((b : ℚ) + 1) * Spart (b + 1) j + Spart b j) := by
  have h1 := deriv_psG b
  have h2 := psG_succ b
  have key : d⁄dX (psG (b + 1))
      = X * d⁄dX (psG (b + 1)) - C ((b : ℚ) + 1) * (X * psG (b + 1)) + X * psG b := by
    have e : (C ((b : ℚ) + 1) : ℚ⟦X⟧) = (b : ℚ⟦X⟧) + 1 := by simp
    rw [e, h1]
    unfold psPhi at h2
    linear_combination X * h2
  have hk := congrArg (coeff (j + 1)) key
  rw [map_add, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_derivative, coeff_derivative, coeff_psG, coeff_psG, coeff_psG, coeff_psG] at hk
  have f1 : ((j + 1).factorial : ℚ) = (j + 1) * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have f2 : ((j + 1 + 1).factorial : ℚ) = (j + 2) * ((j + 1) * j.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f0 : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [f1, f2] at hk
  push_cast at hk
  field_simp at hk
  have hj : ((j : ℚ) + 2) ≠ 0 := by positivity
  apply mul_right_cancel₀ hj
  linear_combination hk

theorem Spart_three (b j : ℕ) :
    Spart (b + 1) (j + 2) + (j + 1) * (b + 1) * Spart (b + 1) j
      = (j + 1) * (Spart (b + 1) (j + 1) + Spart b j) := by
  have h := Spart_three_rat b j
  have : ((Spart (b + 1) (j + 2) + (j + 1) * (b + 1) * Spart (b + 1) j : ℕ) : ℚ)
      = (((j + 1) * (Spart (b + 1) (j + 1) + Spart b j) : ℕ) : ℚ) := by
    push_cast
    rw [h]
    ring
  exact_mod_cast this

/-! ### The table -/

/-- `T_{k,b} = S_{k,b} n(n-1)⋯(n-b+1)`. -/
def Tn (n k b : ℕ) : ℕ := Spart b k * n.descFactorial b

/-- The row `(T_{k,b})_{1 ≤ b ≤ k/2}`. -/
def rowT (n k : ℕ) : List ℕ := (List.range (k / 2)).map fun j => Tn n k (j + 1)

theorem rowT_length (n k : ℕ) : (rowT n k).length = k / 2 := by
  unfold rowT; simp

theorem rowT_getD (n k i : ℕ) : (rowT n k).getD i 0 = Tn n k (i + 1) := by
  unfold rowT
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : i < k / 2
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]
    unfold Tn
    rw [Spart_eq_zero_of_lt _ _ (by omega)]
    simp

theorem headD_drop (l : List ℕ) (i : ℕ) : (l.drop i).headD 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

theorem Tn_step (n j b : ℕ) :
    (j + 1) * (Tn n (j + 1) (b + 1) + (n + 1 - (b + 1)) * Tn n j b)
        - (j + 1) * (b + 1) * Tn n j (b + 1) = Tn n (j + 2) (b + 1) := by
  apply Nat.sub_eq_of_eq_add
  unfold Tn
  have h := Spart_three b j
  have e : n + 1 - (b + 1) = n - b := by omega
  rw [e, Nat.descFactorial_succ]
  calc (j + 1) * (Spart (b + 1) (j + 1) * ((n - b) * n.descFactorial b)
        + (n - b) * (Spart b j * n.descFactorial b))
      = ((j + 1) * (Spart (b + 1) (j + 1) + Spart b j)) * ((n - b) * n.descFactorial b) := by ring
    _ = (Spart (b + 1) (j + 2) + (j + 1) * (b + 1) * Spart (b + 1) j)
          * ((n - b) * n.descFactorial b) := by rw [h]
    _ = _ := by ring

theorem sStep_eq (n j : ℕ) : ∀ (f b : ℕ),
    sStep n (j + 1) f (b + 1) ((rowT n (j + 1)).drop b) ((rowT n j).drop b) (Tn n j b)
      = (List.range f).map fun i => Tn n (j + 2) (b + 1 + i) := by
  intro f
  induction f with
  | zero => intro b; rfl
  | succ f ih =>
    intro b
    rw [sStep, headD_drop, headD_drop, rowT_getD, rowT_getD, Tn_step, List.tail_drop,
      List.tail_drop, ih (b + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    congr 1
    omega

theorem sStep_row (n j : ℕ) :
    sStep n (j + 1) ((j + 1 + 1) / 2) 1 (rowT n (j + 1)) (rowT n j) (if j + 1 = 1 then 1 else 0)
      = rowT n (j + 2) := by
  have h := sStep_eq n j ((j + 1 + 1) / 2) 0
  have e : (if j + 1 = 1 then 1 else 0) = Tn n j 0 := by
    unfold Tn
    rw [Spart_zero_left]
    by_cases hj : j = 0 <;> simp [hj]
  rw [e]
  simp only [List.drop_zero, Nat.zero_add] at h
  rw [h]
  unfold rowT
  apply List.map_congr_left
  intro i _
  congr 1
  omega

theorem sRows_eq (n : ℕ) : ∀ (f j : ℕ),
    sRows n f (j + 1) (rowT n (j + 1)) (rowT n j) = (List.range f).map fun i => rowT n (j + 1 + i) := by
  intro f
  induction f with
  | zero => intro j; rfl
  | succ f ih =>
    intro j
    rw [sRows, sStep_row, ih (j + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    congr 1
    omega

theorem sRows_table (n : ℕ) :
    sRows n n 1 [] [] = (List.range n).map fun i => rowT n (1 + i) := by
  have h := sRows_eq n n 0
  have e1 : rowT n 1 = [] := rfl
  have e0 : rowT n 0 = [] := rfl
  rw [e1, e0] at h
  rw [h]

end Cells
end Structural
end Minc24
