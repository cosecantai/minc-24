/-
The permanent as a digit of a product of integers (Kronecker substitution).

For a matrix `V` with nonnegative integer entries and a base `B` larger than the product of the
row sums, the permanent of `V` is the digit of `B ^ (2 ^ n - 1)` in the base-`B` expansion of
`∏ i, ∑ j, V i j * B ^ (2 ^ j)`.  The point is that `2 ^ n - 1` is a sum of `n` powers of two
with exponents `< n` in exactly one way (all exponents distinct).
-/
import Minc24.Profile

open Finset Matrix

namespace Minc24
namespace Small

/-- If `n` powers of two (counted by `c`) with exponents `< n` sum to `2 ^ n - 1`, each exponent
occurs exactly once. -/
theorem pow_two_count_aux : ∀ (n : ℕ) (c : ℕ → ℕ), ∑ j ∈ range n, c j ≤ n →
    ∑ j ∈ range n, c j * 2 ^ j = 2 ^ n - 1 → ∀ j < n, c j = 1 := by
  intro n
  induction n with
  | zero => intro c _ _ j hj; omega
  | succ n ih =>
    intro c hs he
    rw [Finset.sum_range_succ'] at hs he
    have h2 : ∑ j ∈ range n, c (j + 1) * 2 ^ (j + 1) = 2 * ∑ j ∈ range n, c (j + 1) * 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [h2, pow_zero, mul_one, pow_succ] at he
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rcases n with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty] at he hs
      intro j hj
      have : j = 0 := by omega
      subst this
      omega
    · set S := ∑ j ∈ range (m + 1), c (j + 1) * 2 ^ j with hS
      set T := ∑ j ∈ range (m + 1), c (j + 1) with hT
      set a := c 0 / 2 with ha
      let c' : ℕ → ℕ := fun j => c (j + 1) + if j = 0 then a else 0
      have hc's : ∑ j ∈ range (m + 1), c' j = T + a := by
        simp only [c', Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq' (range (m + 1)) 0 (fun _ => a)]
        simp only [Finset.mem_range, Nat.succ_pos, ite_true]
        rw [hT]
      have hc'e : ∑ j ∈ range (m + 1), c' j * 2 ^ j = S + a := by
        simp only [c', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' (range (m + 1)) 0 (fun j => a * 2 ^ j)]
        simp only [Finset.mem_range, Nat.succ_pos, ite_true, pow_zero, mul_one]
        rw [hS]
      have h1 := ih c' (by rw [hc's]; omega) (by rw [hc'e]; omega)
      have hsum : ∑ j ∈ range (m + 1), c' j = m + 1 := by
        rw [Finset.sum_congr rfl fun j hj => h1 j (Finset.mem_range.mp hj)]
        simp
      have ha0 : a = 0 := by omega
      intro j hj
      rcases j with _ | j
      · omega
      · have := h1 j (by omega)
        simp only [c', ha0] at this
        simpa using this

theorem sum_range_two_pow (n : ℕ) : ∑ j ∈ range n, 2 ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- The exponent `∑ i, 2 ^ f i` equals `2 ^ n - 1` exactly for the bijections `f`. -/
theorem sum_two_pow_eq_iff {n : ℕ} (f : Fin n → Fin n) :
    ∑ i, 2 ^ (f i : ℕ) = 2 ^ n - 1 ↔ Function.Bijective f := by
  constructor
  · intro h
    apply Function.Surjective.bijective_of_finite
    let c : ℕ → ℕ := fun j => (univ.filter fun i : Fin n => (f i : ℕ) = j).card
    have hmaps : ∀ i ∈ (univ : Finset (Fin n)), (f i : ℕ) ∈ range n := fun i _ =>
      Finset.mem_range.mpr (f i).isLt
    have hs : ∑ j ∈ range n, c j = n := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n => (f i : ℕ))
        (s := univ) (t := range n) (fun i hi => hmaps i (by simp))
      simpa using this.symm
    have he : ∑ j ∈ range n, c j * 2 ^ j = 2 ^ n - 1 := by
      rw [← h, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => 2 ^ j)
        (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
      simp [c]
    have h1 := pow_two_count_aux n c hs.le he
    intro j
    have hj := h1 j j.isLt
    have hne : (univ.filter fun i : Fin n => (f i : ℕ) = j).Nonempty := by
      rw [← Finset.card_pos]; simp only [c] at hj; omega
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Fin.ext (Finset.mem_filter.mp hi).2⟩
  · intro h
    rw [h.sum_comp (fun j : Fin n => 2 ^ (j : ℕ)), Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) n,
      sum_range_two_pow]

/-- Sum over the bijections of `∏ i, V i (f i)` is the permanent. -/
theorem sum_bijective_eq_permanent {n : ℕ} (V : Matrix (Fin n) (Fin n) ℕ) :
    ∑ f ∈ (univ : Finset (Fin n → Fin n)).filter Function.Bijective, ∏ i, V i (f i)
      = V.permanent := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩
  · intro σ _
    rfl

/-- **Kronecker substitution for the permanent.** -/
theorem kron_digit {n : ℕ} (V : Matrix (Fin n) (Fin n) ℕ) (B : ℕ)
    (hB : ∏ i, ∑ j, V i j < B) :
    (∏ i, ∑ j, V i j * B ^ (2 ^ (j : ℕ))) / B ^ (2 ^ n - 1) % B = V.permanent := by
  classical
  set K := 2 ^ n - 1 with hK
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  let c : (Fin n → Fin n) → ℕ := fun f => ∏ i, V i (f i)
  let e : (Fin n → Fin n) → ℕ := fun f => ∑ i, 2 ^ (f i : ℕ)
  have hT : ∑ f : Fin n → Fin n, c f = ∏ i, ∑ j, V i j := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n))) (fun i j => V i j)
    rw [Fintype.piFinset_univ] at this
    exact this.symm
  have hexp : ∏ i, ∑ j, V i j * B ^ (2 ^ (j : ℕ)) = ∑ f : Fin n → Fin n, c f * B ^ e f := by
    have := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset (Fin n)))
      (fun i j => V i j * B ^ (2 ^ (j : ℕ)))
    rw [Fintype.piFinset_univ] at this
    rw [this]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  -- split the sum according to the exponent
  have hsplit : ∑ f : Fin n → Fin n, c f * B ^ e f
      = ∑ f ∈ univ.filter (fun f => e f < K), c f * B ^ e f
        + (∑ f ∈ univ.filter (fun f => e f = K), c f * B ^ e f
          + ∑ f ∈ univ.filter (fun f => K < e f), c f * B ^ e f) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun f => e f < K)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun f => ¬ e f < K)
      (fun f => e f = K)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  -- the low part
  have hlow : ∑ f ∈ univ.filter (fun f => e f < K), c f * B ^ e f < B ^ K := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [Finset.sum_eq_zero]
      · exact Nat.pow_pos hBpos
      · intro f hf
        have := (Finset.mem_filter.mp hf).2
        omega
    · calc ∑ f ∈ univ.filter (fun f => e f < K), c f * B ^ e f
          ≤ ∑ f ∈ univ.filter (fun f => e f < K), c f * B ^ (K - 1) := by
            refine Finset.sum_le_sum fun f hf => ?_
            have := (Finset.mem_filter.mp hf).2
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBpos (by omega))
        _ ≤ ∑ f : Fin n → Fin n, c f * B ^ (K - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∏ i, ∑ j, V i j) * B ^ (K - 1) := by rw [← Finset.sum_mul, hT]
        _ < B * B ^ (K - 1) := Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos hBpos)
        _ = B ^ K := by rw [← pow_succ']; congr 1; omega
  -- the middle part
  have hmid : ∑ f ∈ univ.filter (fun f => e f = K), c f * B ^ e f = B ^ K * V.permanent := by
    rw [← sum_bijective_eq_permanent, Finset.mul_sum]
    have hfil : (univ.filter fun f : Fin n → Fin n => e f = K)
        = univ.filter Function.Bijective := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact sum_two_pow_eq_iff f
    rw [hfil]
    refine Finset.sum_congr rfl fun f hf => ?_
    have : e f = K := (sum_two_pow_eq_iff f).mpr (Finset.mem_filter.mp hf).2
    rw [this, mul_comm]
  -- the high part
  have hhigh : ∃ C, ∑ f ∈ univ.filter (fun f => K < e f), c f * B ^ e f = B ^ K * (B * C) := by
    have : B ^ (K + 1) ∣ ∑ f ∈ univ.filter (fun f => K < e f), c f * B ^ e f := by
      refine Finset.dvd_sum fun f hf => ?_
      have := (Finset.mem_filter.mp hf).2
      exact Dvd.dvd.mul_left (pow_dvd_pow B (by omega)) _
    obtain ⟨C, hC⟩ := this
    exact ⟨C, by rw [hC, pow_succ, mul_assoc]⟩
  obtain ⟨C, hC⟩ := hhigh
  have hper : V.permanent < B := by
    refine lt_of_le_of_lt ?_ hB
    rw [← sum_bijective_eq_permanent, ← hT]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [hexp, hsplit, hmid, hC, ← Nat.mul_add, Nat.add_mul_div_left _ _ (Nat.pow_pos hBpos),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hper]

end Small
end Minc24
