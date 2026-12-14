/-
Maclaurin's inequality `e_k(x) ≤ C(n,k) (∑ x / n)^k` for nonnegative `x`, by induction on `n`.
-/
import Minc24.Structural.Tail.Series

open Finset

namespace Minc24
namespace Structural
namespace Tail

/-- `(k+1) u^k v ≤ k u^(k+1) + v^(k+1)` for `u, v ≥ 0`. -/
theorem amgm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    ((k : ℝ) + 1) * u ^ k * v ≤ k * u ^ (k + 1) + v ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ (u ^ (k + 1) - v ^ (k + 1)) * (u - v) := by
      rcases le_total u v with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ hu h _)) (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv h _)) (sub_nonneg.mpr h)
    have h2 := mul_le_mul_of_nonneg_left ih hu
    have e1 : (u ^ (k + 1) - v ^ (k + 1)) * (u - v)
        = u ^ (k + 1 + 1) + v ^ (k + 1 + 1) - u ^ (k + 1) * v - u * v ^ (k + 1) := by ring
    have e2 : u * (((k : ℝ) + 1) * u ^ k * v) = ((k : ℝ) + 1) * u ^ (k + 1) * v := by ring
    have e3 : u * ((k : ℝ) * u ^ (k + 1) + v ^ (k + 1))
        = (k : ℝ) * u ^ (k + 1 + 1) + u * v ^ (k + 1) := by ring
    rw [e1] at h1
    rw [e2, e3] at h2
    push_cast
    linarith

/-- Maclaurin's inequality. -/
theorem maclaurin : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ m, 0 ≤ x m) → ∀ k : ℕ,
    esym k x ≤ (n.choose k : ℝ) * ((∑ m, x m) / n) ^ k := by
  intro n
  induction n with
  | zero =>
    intro x _ k
    rcases k with _ | k
    · simp [esym_zero]
    · simp [esym_fin_zero_succ]
  | succ n ih =>
    intro x hx k
    rcases k with _ | k
    · simp [esym_zero]
    · set x' : Fin n → ℝ := fun m => x m.succ with hx'
      have hx'0 : ∀ m, 0 ≤ x' m := fun m => hx _
      set S' : ℝ := ∑ m, x' m with hS'
      have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun m _ => hx'0 m
      set u : ℝ := S' / n with hu
      set v : ℝ := (∑ m, x m) / ((n + 1 : ℕ) : ℝ) with hv
      have hu0 : 0 ≤ u := div_nonneg hS'0 (Nat.cast_nonneg n)
      have hv0 : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun m _ => hx m) (Nat.cast_nonneg _)
      have hnu : (n : ℝ) * u = S' := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          simp [hS']
        · have : (n : ℝ) ≠ 0 := by positivity
          rw [hu]
          field_simp
      have hy : x 0 = ((n : ℝ) + 1) * v - n * u := by
        rw [hnu, hv, Fin.sum_univ_succ]
        push_cast
        field_simp
        ring
      have hy0 : 0 ≤ x 0 := hx 0
      rw [esym_succ_succ]
      have e1 := ih x' hx'0 (k + 1)
      have e2 := ih x' hx'0 k
      have e3 : esym (k + 1) x' + x 0 * esym k x'
          ≤ (n.choose (k + 1) : ℝ) * u ^ (k + 1) + x 0 * ((n.choose k : ℝ) * u ^ k) :=
        add_le_add e1 (mul_le_mul_of_nonneg_left e2 hy0)
      refine e3.trans ?_
      rw [hy]
      have h1 : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (n.choose k : ℝ) * ((n : ℝ) - k) := by
        rcases le_or_gt k n with hkn | hkn
        · have := Nat.choose_succ_right_eq n k
          rw [← Nat.cast_sub hkn]
          exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hkn, Nat.choose_eq_zero_of_lt (by omega)]
          simp
      have h2 : ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) = ((n : ℝ) + 1) * (n.choose k : ℝ) := by
        have := Nat.add_one_mul_choose_eq n k
        exact_mod_cast this.symm
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ hk1
      have e4 : ((n.choose (k + 1) : ℝ) * u ^ (k + 1)
            + (((n : ℝ) + 1) * v - n * u) * ((n.choose k : ℝ) * u ^ k)) * ((k : ℝ) + 1)
          = (n.choose k : ℝ) * ((n : ℝ) + 1) * (((k : ℝ) + 1) * u ^ k * v - k * u ^ (k + 1)) := by
        have : (n.choose (k + 1) : ℝ) * u ^ (k + 1) * ((k : ℝ) + 1)
            = (n.choose k : ℝ) * ((n : ℝ) - k) * u ^ (k + 1) := by
          rw [← h1]; ring
        rw [add_mul, this]
        ring
      have e5 : ((n + 1).choose (k + 1) : ℝ) * v ^ (k + 1) * ((k : ℝ) + 1)
          = (n.choose k : ℝ) * ((n : ℝ) + 1) * v ^ (k + 1) := by
        rw [mul_right_comm, h2]; ring
      rw [e4, e5]
      exact mul_le_mul_of_nonneg_left (by linarith [amgm u v hu0 hv0 k]) (by positivity)

end Tail
end Structural
end Minc24
