/-
Lemma 11.4 (small excess): the expansion `per (J - D) = ∑_k (-1)^k (n - k)! m_k(D)` of the
permanent in the coefficients of the matching polynomial of `D`.
-/
import Minc24.Structural.Sec11.SmallExcess.Matching

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess

open Finset Polynomial

/-! ### The Laplace expansion of the permanent -/

section Lap

variable {α β R : Type*} [DecidableEq β] [CommRing R]

/-- The sum over the injections `f` of the rows `L` into the columns `T` of `∏ A i (f i)`. -/
def lap (A : α → β → R) : List α → Finset β → R
  | [], _ => 1
  | i :: L, T => ∑ j ∈ T, A i j * lap A L (T.erase j)

theorem lap_eq_sum [Fintype β] (A : α → β → R) : ∀ (L : List α) (T : Finset β),
    lap A L T = ∑ f : Fin L.length → β,
      if Function.Injective f ∧ ∀ a, f a ∈ T then ∏ a, A (L.get a) (f a) else 0
  | [], T => by
    simp only [lap, List.length_nil]
    rw [Fintype.sum_unique, ite_eq_left ⟨Function.injective_of_subsingleton _, fun a => a.elim0⟩]
    simp
  | i :: L, T => by
    simp only [lap]
    show _ = ∑ f : Fin (L.length + 1) → β,
      if Function.Injective f ∧ ∀ a, f a ∈ T then ∏ a, A ((i :: L).get a) (f a) else 0
    rw [← (Fin.consEquiv (fun _ : Fin (L.length + 1) => β)).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (j : β) (f : Fin L.length → β),
        (if Function.Injective (Fin.cons j f : Fin (L.length + 1) → β)
            ∧ ∀ a, (Fin.cons j f : Fin (L.length + 1) → β) a ∈ T
          then ∏ a, A ((i :: L).get a) ((Fin.cons j f : Fin (L.length + 1) → β) a) else 0)
        = if j ∈ T then A i j * (if Function.Injective f ∧ ∀ a, f a ∈ T.erase j
            then ∏ a, A (L.get a) (f a) else 0) else 0 := by
      intro j f
      have hiff : (Function.Injective (Fin.cons j f : Fin (L.length + 1) → β)
            ∧ ∀ a, (Fin.cons j f : Fin (L.length + 1) → β) a ∈ T)
          ↔ (j ∈ T ∧ (Function.Injective f ∧ ∀ a, f a ∈ T.erase j)) := by
        rw [Fin.cons_injective_iff, Fin.forall_fin_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Set.mem_range, not_exists, Finset.mem_erase]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨h3, h2, fun a => ⟨h1 a, h4 a⟩⟩
        · rintro ⟨h3, h2, h4⟩
          exact ⟨⟨fun a => (h4 a).1, h2⟩, h3, fun a => (h4 a).2⟩
      by_cases hj : j ∈ T
      · rw [ite_eq_left hj]
        by_cases hc : Function.Injective f ∧ ∀ a, f a ∈ T.erase j
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr ⟨hj, hc⟩)]
          exact (Fin.prod_univ_succ (fun a : Fin (L.length + 1) =>
            A ((i :: L).get a) ((Fin.cons j f : Fin (L.length + 1) → β) a))).trans (by simp)
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mp h).2), mul_zero]
      · rw [ite_eq_right hj, ite_eq_right (fun h => hj (hiff.mp h).1)]
    show _ = ∑ j : β, ∑ f : Fin L.length → β,
      if Function.Injective (Fin.cons j f : Fin (L.length + 1) → β)
            ∧ ∀ a, (Fin.cons j f : Fin (L.length + 1) → β) a ∈ T
          then ∏ a, A ((i :: L).get a) ((Fin.cons j f : Fin (L.length + 1) → β) a) else 0
    simp_rw [key]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.mul_sum]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j _ => by rw [lap_eq_sum A L (T.erase j)]

/-- The permanent by the Laplace recursion along any list of the rows. -/
theorem lap_eq_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (L : List (Fin n))
    (hnd : L.Nodup) (hall : ∀ i, i ∈ L) : lap (fun i j => A i j) L univ = A.permanent := by
  classical
  rw [lap_eq_sum, ← Matrix.permanent_transpose]
  simp only [Matrix.permanent, Matrix.transpose_apply, Finset.mem_univ, implies_true, and_true]
  rw [← Finset.sum_filter]
  set e : Fin L.length ≃ Fin n := hnd.getEquivOfForallMemList L hall with he
  have hcard : Fintype.card (Fin L.length) = Fintype.card (Fin n) := Fintype.card_congr e
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => fun a => σ (e a)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact σ.injective.comp e.injective
  · intro σ _ τ _ h
    refine Equiv.ext fun i => ?_
    have := congrFun h (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩
    refine ⟨e.symm.trans (Equiv.ofBijective f hb), Finset.mem_univ _, ?_⟩
    funext a
    simp
  · intro σ _
    rw [← e.prod_comp]
    rfl

end Lap

/-! ### The functional `Φ_n` -/

/-- `Φ_n(p) = ∑_{k ≤ n} (-1)^k (n - k)! p_k`. -/
def Phi (n : ℕ) (p : ℤ[X]) : ℤ :=
  ∑ k ∈ range (n + 1), (-1) ^ k * ((n - k).factorial : ℤ) * p.coeff k

theorem Phi_zero (n : ℕ) : Phi n 0 = 0 := by simp [Phi]

theorem Phi_add (n : ℕ) (p q : ℤ[X]) : Phi n (p + q) = Phi n p + Phi n q := by
  simp only [Phi, coeff_add, mul_add, Finset.sum_add_distrib]

theorem Phi_C_mul (n : ℕ) (a : ℤ) (p : ℤ[X]) : Phi n (C a * p) = a * Phi n p := by
  simp only [Phi, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Phi_neg (n : ℕ) (p : ℤ[X]) : Phi n (-p) = -Phi n p := by
  simp only [Phi, coeff_neg, mul_neg, Finset.sum_neg_distrib]

theorem Phi_sub (n : ℕ) (p q : ℤ[X]) : Phi n (p - q) = Phi n p - Phi n q := by
  rw [sub_eq_add_neg, Phi_add, Phi_neg, sub_eq_add_neg]

theorem Phi_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℤ[X]) :
    Phi n (∑ i ∈ s, f i) = ∑ i ∈ s, Phi n (f i) := by
  simp only [Phi, finsetSum_coeff, Finset.mul_sum]
  exact Finset.sum_comm

theorem Phi_X_mul (n : ℕ) (p : ℤ[X]) : Phi (n + 1) (X * p) = -Phi n p := by
  simp only [Phi]
  rw [Finset.sum_range_succ', coeff_X_mul_zero, mul_zero, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_X_mul, Nat.add_sub_add_right, pow_succ]
  ring

theorem Phi_succ_of_natDegree_le (n : ℕ) (p : ℤ[X]) (hp : p.natDegree ≤ n) :
    Phi n (C ((n : ℤ) + 1) * p - X * derivative p) = Phi (n + 1) p := by
  have hc : ∀ k, (C ((n : ℤ) + 1) * p - X * derivative p).coeff k
      = ((n : ℤ) + 1 - k) * p.coeff k := by
    intro k
    rw [coeff_sub, coeff_C_mul]
    rcases k with _ | k
    · rw [coeff_X_mul_zero]; push_cast; ring
    · rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [Phi]
  rw [Finset.sum_range_succ _ (n + 1), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
    add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hc, show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
  push_cast [Nat.cast_sub hk']
  ring

theorem Phi_one_add_X_pow (n : ℕ) : Phi n ((1 + X) ^ n) = numDerangements n := by
  rw [numDerangements_sum, Phi]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_one_add_X_pow, mul_assoc]
  congr 1
  have h1 := Nat.factorial_mul_ascFactorial k (n - k)
  rw [Nat.add_sub_cancel' hk'] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hk'
  have h3 : k.factorial * ((n - k).factorial * n.choose k)
      = k.factorial * (k + 1).ascFactorial (n - k) := by
    rw [h1, ← h2]; ring
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k) h3
  exact_mod_cast h4

/-! ### The matching polynomial -/

section MatchPoly

variable {α β : Type*} [DecidableEq β]

/-- The matching polynomial of `D` on the rows `L` and the columns `T`: the sum over the partial
matchings of `∏ (D i j X)`. -/
noncomputable def matchPoly (D : α → β → ℤ) (L : List α) (T : Finset β) : ℤ[X] :=
  matchSum (fun _ => 1) (fun _ => 1) (fun i j => C (D i j) * X) L T

variable (D : α → β → ℤ)

theorem matchPoly_nil (T : Finset β) : matchPoly D [] T = 1 := by
  simp [matchPoly, matchSum]

theorem matchPoly_cons (i : α) (L : List α) (T : Finset β) :
    matchPoly D (i :: L) T
      = matchPoly D L T + ∑ j ∈ T, C (D i j) * X * matchPoly D L (T.erase j) := by
  simp [matchPoly, matchSum]

theorem natDegree_matchPoly_le : ∀ (L : List α) (T : Finset β),
    (matchPoly D L T).natDegree ≤ L.length
  | [], T => by simp [matchPoly_nil]
  | i :: L, T => by
    rw [matchPoly_cons, List.length_cons]
    refine natDegree_add_le_of_degree_le ((natDegree_matchPoly_le L T).trans (Nat.le_succ _))
      (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_)
    rw [mul_assoc]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := natDegree_X_le (R := ℤ)
    have h2 := natDegree_matchPoly_le L (T.erase j)
    omega

theorem sum_matchPoly_erase : ∀ (L : List α) (T : Finset β),
    ∑ j ∈ T, matchPoly D L (T.erase j)
      = C (T.card : ℤ) * matchPoly D L T - X * derivative (matchPoly D L T)
  | [], T => by
    simp only [matchPoly_nil, Finset.sum_const, derivative_one, mul_zero, sub_zero, mul_one]
    simp
  | i :: L, T => by
    simp only [matchPoly_cons, Finset.sum_add_distrib]
    rw [sum_matchPoly_erase L T]
    have hswap : ∑ j ∈ T, ∑ j' ∈ T.erase j, C (D i j') * X * matchPoly D L ((T.erase j).erase j')
        = ∑ j' ∈ T, C (D i j') * X * ∑ j ∈ T.erase j', matchPoly D L ((T.erase j').erase j) := by
      rw [Finset.sum_comm' (t' := T) (s' := fun j' => T.erase j')]
      · refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.erase_right_comm]
      · intro j j'
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨fun h => h2 h.symm, h1⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h1 h.symm, h3⟩
    rw [hswap, Finset.sum_congr rfl (fun j' hj' => by
      rw [sum_matchPoly_erase L (T.erase j'), Finset.card_erase_of_mem hj'])]
    simp only [derivative_add, derivative_sum, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    have hcast : ∀ j' ∈ T, (((T.card - 1 : ℕ) : ℤ)) = (T.card : ℤ) - 1 := by
      intro j' hj'
      have : 1 ≤ T.card := Finset.card_pos.mpr ⟨j', hj'⟩
      push_cast [Nat.cast_sub this]; ring
    rw [Finset.sum_congr rfl (fun j' hj' => by rw [hcast j' hj'])]
    simp only [C_sub, C_1]
    have key : ∀ x ∈ T, C (D i x) * X * ((C (T.card : ℤ) - 1) * matchPoly D L (T.erase x)
          - X * derivative (matchPoly D L (T.erase x)))
        = C (T.card : ℤ) * (C (D i x) * X * matchPoly D L (T.erase x))
          - (X * (C (D i x) * matchPoly D L (T.erase x))
            + X * (C (D i x) * X * derivative (matchPoly D L (T.erase x)))) := fun x _ => by ring
    rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring

/-- `per (J - D)` in terms of the matching polynomial, in the recursive form. -/
theorem lap_eq_Phi : ∀ (L : List α) (T : Finset β), L.length = T.card →
    lap (fun i j => 1 - D i j) L T = Phi T.card (matchPoly D L T)
  | [], T, h => by
    simp only [List.length_nil] at h
    simp [lap, matchPoly_nil, ← h, Phi]
  | i :: L, T, h => by
    simp only [List.length_cons] at h
    have hcard : ∀ j ∈ T, L.length = (T.erase j).card := by
      intro j hj
      rw [Finset.card_erase_of_mem hj]; omega
    simp only [lap]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [lap_eq_Phi L (T.erase j) (hcard j hj), ← hcard j hj]), ← h, matchPoly_cons, Phi_add,
      ← Phi_succ_of_natDegree_le _ _ (natDegree_matchPoly_le D L T)]
    have h1 : C ((L.length : ℤ) + 1) * matchPoly D L T - X * derivative (matchPoly D L T)
        = ∑ j ∈ T, matchPoly D L (T.erase j) := by
      rw [sum_matchPoly_erase, ← h]; push_cast; rfl
    have h2 : ∑ j ∈ T, C (D i j) * X * matchPoly D L (T.erase j)
        = X * ∑ j ∈ T, C (D i j) * matchPoly D L (T.erase j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, Phi_X_mul, Phi_sum, Phi_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Phi_C_mul]; ring

end MatchPoly

/-- **(L1)** `per U = Φ_n(μ_D)` for `D = J - U`, where the matching polynomial is computed along
any list of the rows. -/
theorem permanent_eq_Phi {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (L : List (Fin n))
    (hnd : L.Nodup) (hall : ∀ i, i ∈ L) :
    (U.permanent : ℤ) = Phi n (matchPoly (fun i j => 1 - (U i j : ℤ)) L univ) := by
  have h := lap_eq_Phi (fun i j : Fin n => 1 - (U i j : ℤ)) L univ (by
    rw [Finset.card_univ, Fintype.card_fin]
    have := Fintype.card_congr (hnd.getEquivOfForallMemList L hall)
    simpa using this)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  have h2 := lap_eq_permanent (fun i j : Fin n => (U i j : ℤ)) L hnd hall
  simp only [sub_sub_cancel]
  rw [h2]
  simp [Matrix.permanent]

end SmallExcess
end Sec11
end Structural
end Minc24
