/-
The half-cost zero case: `U = J - Π`, and `per (J - Π) = D_n`.
Reduction of the main theorem to the strict statement `StrictOn n` for `n ≥ 3`.
-/
import Minc24.Profile

open Finset Matrix

namespace Minc24

variable {n : ℕ}

/-- The matrix `J - Π_σ`. -/
def complPerm (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if σ i = j then 0 else 1

theorem cost_complPerm (σ : Equiv.Perm (Fin n)) : cost (complPerm σ) = 0 := by
  unfold cost complPerm
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  split_ifs <;> simp

theorem lineSum_complPerm (σ : Equiv.Perm (Fin n)) : LineSum (complPerm σ) (n - 1) := by
  constructor
  · intro i
    simp only [complPerm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.univ.filter fun j => ¬ σ i = j) = Finset.univ.erase (σ i) := by
      ext j; simp [eq_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  · intro j
    simp only [complPerm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have : (Finset.univ.filter fun i => ¬ σ i = j) = Finset.univ.erase (σ.symm j) := by
      ext i; simp [Equiv.eq_symm_apply]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

/-- `per (J - Π) = D_n`. -/
theorem permanent_complPerm (σ : Equiv.Perm (Fin n)) :
    (complPerm σ).permanent = numDerangements n := by
  classical
  have h1 : ∀ τ : Equiv.Perm (Fin n),
      (∏ i, complPerm σ (τ i) i) = if σ * τ ∈ derangements (Fin n) then 1 else 0 := by
    intro τ
    by_cases h : σ * τ ∈ derangements (Fin n)
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      have := h i
      simp only [complPerm]
      rw [if_neg]
      simpa using this
    · rw [if_neg h]
      simp only [derangements, Set.mem_setOf_eq, not_forall, not_not] at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [complPerm]
      rw [if_pos]
      simpa using hi
  unfold Matrix.permanent
  simp_rw [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) => σ * τ ∈ derangements (Fin n)).card
      = Fintype.card (derangements (Fin n)) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun τ => ⟨σ * τ.1, τ.2⟩
        invFun := fun ρ => ⟨σ⁻¹ * ρ.1, by simpa using ρ.2⟩
        left_inv := fun τ => by simp
        right_inv := fun ρ => by simp }
  rw [h2, card_derangements_eq_numDerangements]
  simp

theorem entry_le_one_of_cost_eq_zero (U : Matrix (Fin n) (Fin n) ℕ) (h0 : cost U = 0)
    (i j : Fin n) : U i j ≤ 1 := by
  unfold cost at h0
  have h1 := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_univ _)
  by_contra hcon
  have : 2 ≤ U i j := by omega
  have := Nat.choose_pos this
  omega

/-- If the half-cost vanishes then `U = J - Π`. -/
theorem exists_perm_of_cost_eq_zero (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    (h0 : cost U = 0) : ∃ σ : Equiv.Perm (Fin n), U = complPerm σ := by
  classical
  have hle := entry_le_one_of_cost_eq_zero U h0
  -- every row has exactly one zero
  have hrow : ∀ i, ∃! j, U i j = 0 := by
    intro i
    have hs : ∑ j, (1 - U i j) = 1 := by
      have h1 : ∑ j, (1 - U i j) + ∑ j, U i j = n := by
        rw [← Finset.sum_add_distrib]
        have : ∀ j ∈ (Finset.univ : Finset (Fin n)), 1 - U i j + U i j = 1 := by
          intro j _; have := hle i j; omega
        rw [Finset.sum_congr rfl this]; simp
      rw [hU.1 i] at h1
      have hn : 0 < n := Fin.pos i
      omega
    have hcard : (Finset.univ.filter fun j => U i j = 0).card = 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← hs]
      apply Finset.sum_congr rfl
      intro j _
      have := hle i j
      split_ifs with h <;> omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j, ?_, ?_⟩
    · have : j ∈ Finset.univ.filter fun j => U i j = 0 := by rw [hj]; simp
      simpa using this
    · intro j' hj'
      have : j' ∈ Finset.univ.filter fun j => U i j = 0 := by simpa using hj'
      rw [hj] at this
      simpa using this
  have hcol : ∀ j, ∃! i, U i j = 0 := by
    intro j
    have hs : ∑ i, (1 - U i j) = 1 := by
      have h1 : ∑ i, (1 - U i j) + ∑ i, U i j = n := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 - U i j + U i j = 1 := by
          intro i _; have := hle i j; omega
        rw [Finset.sum_congr rfl this]; simp
      rw [hU.2 j] at h1
      have hn : 0 < n := Fin.pos j
      omega
    have hcard : (Finset.univ.filter fun i => U i j = 0).card = 1 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← hs]
      apply Finset.sum_congr rfl
      intro i _
      have := hle i j
      split_ifs with h <;> omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    refine ⟨i, ?_, ?_⟩
    · have : i ∈ Finset.univ.filter fun i => U i j = 0 := by rw [hi]; simp
      simpa using this
    · intro i' hi'
      have : i' ∈ Finset.univ.filter fun i => U i j = 0 := by simpa using hi'
      rw [hi] at this
      simpa using this
  choose f hf hfu using hrow
  have hinj : Function.Injective f := by
    intro i i' hii
    obtain ⟨i0, _, hi0⟩ := hcol (f i)
    have e1 := hi0 i (hf i)
    have e2 := hi0 i' (by rw [hii]; exact hf i')
    rw [e1, e2]
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  ext i j
  simp only [complPerm, Equiv.ofBijective_apply]
  split_ifs with h
  · rw [← h]; exact hf i
  · have h1 := hle i j
    have h2 : U i j ≠ 0 := fun h0' => h (hfu i j h0').symm
    omega

/-- For `n ≤ 2` the half-cost is always zero. -/
theorem cost_eq_zero_of_le_two (hn : n ≤ 2) (U : Matrix (Fin n) (Fin n) ℕ)
    (hU : LineSum U (n - 1)) : cost U = 0 := by
  unfold cost
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  have h1 : U i j ≤ ∑ j, U i j :=
    Finset.single_le_sum (f := fun j => U i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [hU.1 i] at h1
  have : U i j ≤ 1 := by omega
  interval_cases U i j <;> simp

/-- **Reduction.** The main theorem follows from the strict statement for all `n ≥ 3`. -/
theorem main_of_strict (hstrict : ∀ n : ℕ, 3 ≤ n → StrictOn n) (n : ℕ)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) :
    numDerangements n ≤ U.permanent ∧
      (U.permanent = numDerangements n ↔ ∃ σ : Equiv.Perm (Fin n), U = complPerm σ) := by
  by_cases h0 : cost U = 0
  · obtain ⟨σ, rfl⟩ := exists_perm_of_cost_eq_zero U hU h0
    rw [permanent_complPerm]
    exact ⟨le_rfl, fun _ => ⟨σ, rfl⟩, fun _ => rfl⟩
  · have hn : 3 ≤ n := by
      by_contra hcon
      exact h0 (cost_eq_zero_of_le_two (by omega) U hU)
    have hlt := hstrict n hn U hU (Nat.one_le_iff_ne_zero.mpr h0)
    refine ⟨hlt.le, fun h => absurd h hlt.ne', ?_⟩
    rintro ⟨σ, rfl⟩
    exact absurd (cost_complPerm σ) h0

end Minc24
