/-
Combinatorial facts about the half-costs of one side (rows or columns) that the band checker
uses: `H_max`, the bounds for the sums of squares, the prefix bounds `V_j`, and the sharper
facts for `n = 10`.
-/
import Minc24.Finite.Checker
import Minc24.Profile

open Finset

namespace Minc24
namespace Finite

theorem le_foldl_min {α : Type*} (f : α → ℕ) (t : ℕ) : ∀ (L : List α) (a : ℕ), t ≤ a →
    (∀ x ∈ L, t ≤ f x) → t ≤ L.foldl (fun acc x => min acc (f x)) a
  | [], _, ha, _ => ha
  | x :: L, a, ha, h => by
    rw [List.foldl_cons]
    exact le_foldl_min f t L _ (le_min ha (h x (by simp))) (fun y hy => h y (by simp [hy]))

/-- The data of one side: the half-costs `f` sum to `H` and obey the caps `c 1, …, c K`. -/
structure Side (n K : ℕ) (c : ℕ → ℕ) (f : Fin n → ℕ) (H : ℕ) : Prop where
  sum_eq : ∑ i, f i = H
  cap : ∀ k, 1 ≤ k → k ≤ K → topSum f k ≤ c k

section
variable {n K : ℕ} {c : ℕ → ℕ} {f : Fin n → ℕ} {H : ℕ}

theorem Side.le_bound (hs : Side n K c f H) (hKn : K < n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ K) :
    H ≤ c k + (n - k) * (c k / k) := by
  have h1 := sum_le_topSum_add f hk1 (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, hs.sum_eq] at h1
  have h2 := hs.cap k hk1 hk
  exact h1.trans (Nat.add_le_add h2 (Nat.mul_le_mul_left _ (Nat.div_le_div_right h2)))

theorem Side.le_hmax (hs : Side n K c f H) (hKn : K < n) (hK : 1 ≤ K) : H ≤ hmax n K c := by
  unfold hmax
  apply le_foldl_min
  · exact hs.le_bound hKn le_rfl hK
  · intro i hi
    rw [List.mem_range] at hi
    exact hs.le_bound hKn (by omega) (by omega)

theorem Side.top_le_min (hs : Side n K c f H) {hi : ℕ} (hH : H ≤ hi) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ K) : topSum f k ≤ min hi (c k) :=
  le_min ((topSum_le_sum f k).trans (hs.sum_eq.le.trans hH)) (hs.cap k hk1 hk)

theorem Side.sumsq_le (hs : Side n K c f H) (hK : 1 ≤ K) {hi : ℕ} (hH : H ≤ hi) :
    ∑ i, f i ^ 2 ≤ min hi (c 1) * H := by
  have h := sum_sq_le_topSum_one_mul f
  rw [hs.sum_eq] at h
  exact h.trans (Nat.mul_le_mul_right _ (hs.top_le_min hH le_rfl hK))

end

/-! ### The sharper facts for `n = 10` -/

section Refined
variable {n : ℕ} (f : Fin n → ℕ)

theorem refined_le_two (h1 : topSum f 1 ≤ 3) (h2 : topSum f 2 ≤ 3) (h4 : 4 ≤ ∑ i, f i) :
    ∀ i, f i ≤ 2 := by
  intro i
  by_contra hcon
  have hi3 : 3 ≤ f i := by omega
  have hz : ∀ b ∈ Finset.univ, b ≠ i → f b = 0 := by
    intro b _ hb
    have := sum_le_topSum f {i, b}
    rw [Finset.card_pair (Ne.symm hb), Finset.sum_pair (Ne.symm hb)] at this
    omega
  have hsum := Finset.sum_eq_single i hz (by simp)
  have := le_topSum_one f i
  omega

theorem refined_unique (h2 : topSum f 2 ≤ 3) :
    ∀ i i', f i = 2 → f i' = 2 → i = i' := by
  intro i i' hi hi'
  by_contra hne
  have := sum_le_topSum f {i, i'}
  rw [Finset.card_pair hne, Finset.sum_pair hne] at this
  omega

theorem card_filter_two_le (huniq : ∀ i i', f i = 2 → f i' = 2 → i = i') (S : Finset (Fin n)) :
    (S.filter fun i => f i = 2).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem refined_sumsq (hle : ∀ i, f i ≤ 2) (huniq : ∀ i i', f i = 2 → f i' = 2 → i = i') :
    ∑ i, f i ^ 2 ≤ ∑ i, f i + 2 := by
  have h1 : ∀ i, f i ^ 2 ≤ f i + (if f i = 2 then 2 else 0) := by
    intro i
    have := hle i
    interval_cases f i <;> simp
  have h2 : ∑ i, (if f i = 2 then 2 else 0) = (Finset.univ.filter fun i => f i = 2).card * 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have h3 := card_filter_two_le f huniq Finset.univ
  calc ∑ i, f i ^ 2 ≤ ∑ i, (f i + (if f i = 2 then 2 else 0)) := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ i, f i + (Finset.univ.filter fun i => f i = 2).card * 2 := by
        rw [Finset.sum_add_distrib, h2]
    _ ≤ ∑ i, f i + 2 := by omega

theorem refined_top (hle : ∀ i, f i ≤ 2) (huniq : ∀ i i', f i = 2 → f i' = 2 → i = i') (j : ℕ) :
    topSum f j ≤ j + 1 := by
  rw [topSum_le_iff]
  intro S hS
  have h1 : ∀ i, f i ≤ 1 + (if f i = 2 then 1 else 0) := by
    intro i
    have := hle i
    interval_cases f i <;> simp
  have h2 : ∑ i ∈ S, (if f i = 2 then 1 else 0) = (S.filter fun i => f i = 2).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have h3 := card_filter_two_le f huniq S
  calc ∑ i ∈ S, f i ≤ ∑ i ∈ S, (1 + (if f i = 2 then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = S.card + (S.filter fun i => f i = 2).card := by
        rw [Finset.sum_add_distrib, h2, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ j + 1 := by omega

end Refined

theorem refinedB_iff (n K : ℕ) (c : ℕ → ℕ) (lo : ℕ) :
    refinedB n K c lo = true ↔ n = 10 ∧ 4 ≤ lo ∧ 2 ≤ K ∧ c 1 = 3 ∧ c 2 = 3 := by
  simp [refinedB, and_assoc]

theorem Side.refined {n K : ℕ} {c : ℕ → ℕ} {f : Fin n → ℕ} {H : ℕ} (hs : Side n K c f H)
    {lo : ℕ} (hlo : lo ≤ H) (hr : refinedB n K c lo = true) :
    (∀ i, f i ≤ 2) ∧ (∀ i i', f i = 2 → f i' = 2 → i = i') := by
  obtain ⟨-, h4, hK, hc1, hc2⟩ := (refinedB_iff n K c lo).mp hr
  have h1 : topSum f 1 ≤ 3 := hc1 ▸ hs.cap 1 le_rfl (by omega)
  have h2 : topSum f 2 ≤ 3 := hc2 ▸ hs.cap 2 (by omega) hK
  exact ⟨refined_le_two f h1 h2 (by rw [hs.sum_eq]; omega), refined_unique f h2⟩

/-! ### The prefix bounds -/

theorem Vrec_succ (n lo hi K : ℕ) (c : ℕ → ℕ) (r : Bool) (j : ℕ) :
    Vrec n lo hi K c r (j + 1)
      = if r = true then
          min (if 1 ≤ j then min (capBound n lo hi K c (j + 1))
            (Vrec n lo hi K c r j + Vrec n lo hi K c r j / j) else capBound n lo hi K c (j + 1))
            (j + 2)
        else (if 1 ≤ j then min (capBound n lo hi K c (j + 1))
            (Vrec n lo hi K c r j + Vrec n lo hi K c r j / j) else capBound n lo hi K c (j + 1)) :=
  rfl

section
variable {n K : ℕ} {c : ℕ → ℕ} {f : Fin n → ℕ} {H : ℕ}

theorem Side.top_le_capBound (hs : Side n K c f H) (hKn : K < n) {lo hi : ℕ} (hlo : lo ≤ H)
    (hhi : H ≤ hi) (j : ℕ) : topSum f j ≤ capBound n lo hi K c j := by
  unfold capBound
  apply le_foldl_min
  · exact (topSum_le_sum f _).trans (hs.sum_eq.le.trans hhi)
  · intro i hi'
    rw [List.mem_range] at hi'
    have hkK : j + i ≤ K := by omega
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    rcases Nat.eq_zero_or_pos (j + i) with h0 | hpos
    · have hj0 : j = 0 := by omega
      have hi0 : i = 0 := by omega
      subst hj0; subst hi0
      rw [topSum_zero]; exact Nat.zero_le _
    have hcap := hs.cap (j + i) hpos hkK
    have hP : (n - (j + i)) * flo n lo c (j + i) ≤ lo - c (j + i) + (n - (j + i) - 1) := by
      unfold flo
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    have htop := topSum_le_sum f (j + i)
    rw [hs.sum_eq] at htop
    have hfl : topSum f (j + i) + (n - (j + i)) * flo n lo c (j + i)
        < ∑ i, f i + (n - (j + i)) := by
      rw [hs.sum_eq]
      by_cases hlc : lo ≤ c (j + i)
      · have hz : flo n lo c (j + i) = 0 := by
          unfold flo
          apply Nat.div_eq_of_lt
          omega
        rw [hz]
        omega
      · omega
    have key := topSum_add_mul_le f (j := j) (k := j + i) (m := flo n lo c (j + i)) (by omega)
      (by rw [hcard]; omega) (by rw [hcard]; exact hfl)
    have e : j + i - j = i := by omega
    rw [e] at key
    omega

/-- The numbers `V_j` bound the sums of the `j` largest half-costs. -/
theorem Side.top_le_V (hs : Side n K c f H) (hKn : K < n) {lo hi : ℕ} (hlo : lo ≤ H)
    (hhi : H ≤ hi) (r : Bool) (hr : r = true → ∀ j, topSum f j ≤ j + 1) :
    ∀ j, j ≤ n → topSum f j ≤ Vrec n lo hi K c r j := by
  intro j
  induction j with
  | zero => intro _; rw [topSum_zero]; exact Nat.zero_le _
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hcb := hs.top_le_capBound hKn hlo hhi (j + 1)
    have hb : topSum f (j + 1) ≤ (if 1 ≤ j then min (capBound n lo hi K c (j + 1))
        (Vrec n lo hi K c r j + Vrec n lo hi K c r j / j) else capBound n lo hi K c (j + 1)) := by
      split_ifs with h1
      · refine le_min hcb ?_
        have := topSum_succ_le f h1 (by rw [Fintype.card_fin]; omega)
        exact this.trans (Nat.add_le_add ihj (Nat.div_le_div_right ihj))
      · exact hcb
    rw [Vrec_succ]
    cases r with
    | true =>
      simp only [↓reduceIte]
      exact le_min hb (hr rfl (j + 1))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hb

end

end Finite
end Minc24
