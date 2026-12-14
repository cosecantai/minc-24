/-
Corollary 5.2 (the integer recursion).
-/
import Minc24.OpNorm.Heavy

open Finset Matrix

namespace Minc24

theorem sqrt_le_sqrt_sub_two_add_one (m : ℕ) : Nat.sqrt m ≤ Nat.sqrt (m - 2) + 1 := by
  have h := Nat.lt_succ_sqrt' (m - 2)
  have h2 : Nat.sqrt m < Nat.sqrt (m - 2) + 2 := by
    rw [Nat.sqrt_lt']
    simp only [Nat.succ_eq_add_one] at h
    have h' : m < ((m - 2).sqrt + 1) ^ 2 + 2 := by omega
    generalize (m - 2).sqrt = a at h'
    have e : (a + 2) ^ 2 = (a + 1) ^ 2 + 2 * a + 3 := by ring
    omega
  omega

theorem recPhi_mono (z : ℕ) : Monotone (fun s => s + 1 + Nat.sqrt (z - 2 * s)) := by
  apply monotone_nat_of_le_succ
  intro s
  have h := sqrt_le_sqrt_sub_two_add_one (z - 2 * s)
  have e : z - 2 * (s + 1) = z - 2 * s - 2 := by omega
  show s + 1 + Nat.sqrt (z - 2 * s) ≤ s + 1 + 1 + Nat.sqrt (z - 2 * (s + 1))
  rw [e]
  omega

/-- If `‖Δ‖² ≤ z` fails, the partial sums `S_j` dominate the recursion `recS z`. -/
theorem recS_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℕ} (h : LineSum U (n - 1)) (z : ℕ)
    (hz : ¬ OpBoundSq (Dmat n U) z) :
    ∀ j ≤ n, recS z j ≤ j + topSum (rowCost U) j + topSum (colCost U) j := by
  intro j
  induction j with
  | zero => intro _; simp [recS]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    obtain ⟨ρ, γ, hρ, hγ, hop⟩ := heavy_sorted h j (by omega)
    have hlt : z < 2 * (j + topSum (rowCost U) j + topSum (colCost U) j) + (1 + ρ + γ) ^ 2 := by
      by_contra hcon
      push Not at hcon
      exact hz (hop.mono (by exact_mod_cast hcon))
    have hpos : 0 < (1 + ρ + γ) ^ 2 := by positivity
    have hsq : Nat.sqrt (z - 2 * (j + topSum (rowCost U) j + topSum (colCost U) j))
        < 1 + ρ + γ := by
      rw [Nat.sqrt_lt']; omega
    have hm := recPhi_mono z ih'
    simp only at hm
    show recS z j + 1 + Nat.sqrt (z - 2 * recS z j) ≤ _
    rw [hρ, hγ]
    omega

theorem recursion : RecursionStatement := by
  intro n U z j h hj hlt
  by_contra hz
  have := recS_le h z hz j hj
  omega

end Minc24
