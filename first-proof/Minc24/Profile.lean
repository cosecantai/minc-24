/-
Elementary facts about half-costs and about `topSum` (sums of the `k` largest values).
-/
import Minc24.Defs

open Finset Matrix

namespace Minc24

section Cost
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rowCost_transpose (U : Matrix ι κ ℕ) : rowCost Uᵀ = colCost U := rfl

theorem colCost_transpose (U : Matrix ι κ ℕ) : colCost Uᵀ = rowCost U := rfl

theorem cost_eq_sum_rowCost (U : Matrix ι κ ℕ) : cost U = ∑ i, rowCost U i := rfl

theorem cost_eq_sum_colCost (U : Matrix ι κ ℕ) : cost U = ∑ j, colCost U j := by
  unfold cost colCost
  exact Finset.sum_comm

theorem cost_transpose (U : Matrix ι κ ℕ) : cost Uᵀ = cost U := by
  rw [cost_eq_sum_rowCost, rowCost_transpose, cost_eq_sum_colCost]

theorem LineSum.transpose {U : Matrix ι ι ℕ} {d : ℕ} (h : LineSum U d) : LineSum Uᵀ d :=
  ⟨h.2, h.1⟩

end Cost

section TopSum
variable {ι : Type*} [Fintype ι]

/-- A sum over any `k` indices is at most `topSum f k`. -/
theorem sum_le_topSum (f : ι → ℕ) (K : Finset ι) : ∑ i ∈ K, f i ≤ topSum f K.card := by
  unfold topSum
  exact Finset.le_sup (f := fun K => ∑ i ∈ K, f i) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)

theorem topSum_le_iff (f : ι → ℕ) (k c : ℕ) :
    topSum f k ≤ c ↔ ∀ K : Finset ι, K.card = k → ∑ i ∈ K, f i ≤ c := by
  unfold topSum
  rw [Finset.sup_le_iff]
  constructor
  · intro h K hK
    exact h K (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK⟩)
  · intro h K hK
    exact h K (Finset.mem_powersetCard.mp hK).2

/-- For an antitone sequence on `Fin n`, an initial segment maximises the sum among sets of the
same size. -/
theorem sum_le_sum_initial {n : ℕ} (a : Fin n → ℕ) (ha : Antitone a) (S : Finset (Fin n)) :
    ∑ i ∈ S, a i ≤ ∑ i : Fin n, if (i : ℕ) < S.card then a i else 0 := by
  classical
  set k := S.card with hk
  set T : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < k with hT
  have hTsum : (∑ i : Fin n, if (i : ℕ) < k then a i else 0) = ∑ i ∈ T, a i := by
    rw [hT, Finset.sum_filter]
  rw [hTsum]
  have hkn : k ≤ n := by
    have := Finset.card_le_univ S
    simpa using this
  have hTcard : T.card = k := by
    rw [hT]
    have : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) = Finset.univ.map
        ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hi; exact ⟨⟨i, hi⟩, by ext; simp⟩
      · rintro ⟨j, rfl⟩; simp
    rw [this, Finset.card_map]; simp
  -- split both sums along S ∩ T
  have h1 : ∑ i ∈ S, a i = ∑ i ∈ S ∩ T, a i + ∑ i ∈ S \ T, a i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T).symm, Finset.union_comm,
      Finset.sdiff_union_inter]
  have h2 : ∑ i ∈ T, a i = ∑ i ∈ S ∩ T, a i + ∑ i ∈ T \ S, a i := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T S).symm,
      Finset.union_comm, Finset.sdiff_union_inter]
  rw [h1, h2]
  apply Nat.add_le_add_left
  have hc : (S \ T).card = (T \ S).card := by
    have e1 := Finset.card_sdiff_add_card_inter S T
    have e2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at e2
    omega
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have : T = ∅ := by
      rw [hT]; ext i; simp [hk0]
    have hS : S = ∅ := Finset.card_eq_zero.mp (hk ▸ hk0)
    simp [this, hS]
  · -- threshold value
    let t := a ⟨k - 1, by omega⟩
    have hle : ∀ i ∈ S \ T, a i ≤ t := by
      intro i hi
      rw [Finset.mem_sdiff, hT] at hi
      have : ¬ (i : ℕ) < k := by simpa using hi.2
      apply ha
      rw [Fin.le_def]; simp; omega
    have hge : ∀ i ∈ T \ S, t ≤ a i := by
      intro i hi
      rw [Finset.mem_sdiff, hT] at hi
      have : (i : ℕ) < k := by simpa using hi.1
      apply ha
      rw [Fin.le_def]; simp; omega
    calc ∑ i ∈ S \ T, a i ≤ ∑ _i ∈ S \ T, t := Finset.sum_le_sum hle
      _ = (S \ T).card * t := by simp
      _ = (T \ S).card * t := by rw [hc]
      _ = ∑ _i ∈ T \ S, t := by simp
      _ ≤ ∑ i ∈ T \ S, a i := Finset.sum_le_sum hge

/-- A sorted (non-increasing) enumeration of the values of `f`, whose initial segments realise
`topSum`. -/
theorem exists_sorted (f : ι → ℕ) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι, Antitone (f ∘ σ) ∧
      ∀ k ≤ Fintype.card ι,
        topSum f k = ∑ i : Fin (Fintype.card ι), if (i : ℕ) < k then f (σ i) else 0 := by
  classical
  set n := Fintype.card ι with hn
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin n → ℕ := f ∘ e
  let σ : Fin n ≃ ι := (Fin.revPerm.trans (Tuple.sort g)).trans e
  have hanti : Antitone (f ∘ σ) := by
    intro i j hij
    have hm := Tuple.monotone_sort g
    have : Fin.rev j ≤ Fin.rev i := Fin.rev_le_rev.mpr hij
    have := hm this
    simpa [σ, g, Function.comp] using this
  refine ⟨σ, hanti, ?_⟩
  intro k hk
  apply le_antisymm
  · rw [topSum_le_iff]
    intro K hK
    -- transport K to Fin n
    have h := sum_le_sum_initial (f ∘ σ) hanti (K.map σ.symm.toEmbedding)
    rw [Finset.card_map, hK] at h
    refine le_trans (le_of_eq ?_) h
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    simp
  · let T : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) < k
    have hTcard : T.card = k := by
      have : T = Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hi; exact ⟨⟨i, hi⟩, by ext; simp⟩
        · rintro ⟨j, rfl⟩; simp
      rw [this, Finset.card_map]; simp
    have h := sum_le_topSum f (T.map σ.toEmbedding)
    rw [Finset.card_map, hTcard, Finset.sum_map] at h
    refine le_trans (le_of_eq ?_) h
    simp only [T]
    rw [Finset.sum_filter]
    rfl

/-- `ℕ`-indexed sorted profile. -/
theorem exists_profile (f : ι → ℕ) :
    ∃ b : ℕ → ℕ, Antitone b ∧ ∀ k ≤ Fintype.card ι, topSum f k = ∑ i ∈ Finset.range k, b i := by
  classical
  obtain ⟨σ, hanti, hσ⟩ := exists_sorted f
  refine ⟨fun i => if h : i < Fintype.card ι then f (σ ⟨i, h⟩) else 0, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j < Fintype.card ι
    · have hi : i < Fintype.card ι := lt_of_le_of_lt hij hj
      have h := hanti (show (⟨i, hi⟩ : Fin (Fintype.card ι)) ≤ ⟨j, hj⟩ from hij)
      simpa [hj, hi] using h
    · simp [hj]
  · intro k hk
    rw [hσ k hk, Finset.sum_fin_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ hk]
    have h2 : ∑ i ∈ Finset.Ico k (Fintype.card ι), (if h : i < Fintype.card ι then
        (if ((⟨i, h⟩ : Fin (Fintype.card ι)) : ℕ) < k then f (σ ⟨i, h⟩) else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      have : ¬ i < k := by omega
      simp [hi.2, this]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hin : i < Fintype.card ι := lt_of_lt_of_le hi hk
    simp [hin, hi]

theorem exists_topSum_eq (f : ι → ℕ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    ∃ K : Finset ι, K.card = k ∧ ∑ i ∈ K, f i = topSum f k := by
  classical
  have hne : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simpa using hk
  obtain ⟨K, hK, hKe⟩ := Finset.exists_mem_eq_sup _ hne (fun K => ∑ i ∈ K, f i)
  exact ⟨K, (Finset.mem_powersetCard.mp hK).2, hKe.symm⟩

theorem topSum_zero (f : ι → ℕ) : topSum f 0 = 0 := by
  unfold topSum
  simp

theorem topSum_le_sum (f : ι → ℕ) (k : ℕ) : topSum f k ≤ ∑ i, f i := by
  rw [topSum_le_iff]
  intro K _
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ K)

theorem topSum_card (f : ι → ℕ) : topSum f (Fintype.card ι) = ∑ i, f i := by
  apply le_antisymm (topSum_le_sum f _)
  have := sum_le_topSum f Finset.univ
  rwa [Finset.card_univ] at this

theorem topSum_mono (f : ι → ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Fintype.card ι) :
    topSum f j ≤ topSum f k := by
  obtain ⟨b, _, hb⟩ := exists_profile f
  rw [hb j (hjk.trans hk), hb k hk]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hjk)

theorem le_topSum_one (f : ι → ℕ) (i : ι) : f i ≤ topSum f 1 := by
  have := sum_le_topSum f {i}
  simpa using this

theorem topSum_succ_le (f : ι → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) :
    topSum f (k + 1) ≤ topSum f k + topSum f k / k := by
  obtain ⟨b, hanti, hb⟩ := exists_profile f
  rw [hb (k + 1) hk, hb k hk.le, Finset.sum_range_succ]
  apply Nat.add_le_add_left
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc b k * k = ∑ _i ∈ Finset.range k, b k := by simp [mul_comm]
    _ ≤ ∑ i ∈ Finset.range k, b i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hanti (Finset.mem_range.mp hi).le

theorem profile_tail_le (b : ℕ → ℕ) (hanti : Antitone b) {k n : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.range n, b i ≤ ∑ i ∈ Finset.range k, b i + (n - k) * b k := by
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  apply Nat.add_le_add_left
  calc ∑ i ∈ Finset.Ico k n, b i ≤ ∑ _i ∈ Finset.Ico k n, b k := by
        apply Finset.sum_le_sum
        intro i hi
        exact hanti (Finset.mem_Ico.mp hi).1
    _ = (n - k) * b k := by simp

theorem sum_le_topSum_add (f : ι → ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    ∑ i, f i ≤ topSum f k + (Fintype.card ι - k) * (topSum f k / k) := by
  obtain ⟨b, hanti, hb⟩ := exists_profile f
  rw [← topSum_card f, hb _ le_rfl, hb k hk]
  refine (profile_tail_le b hanti hk).trans ?_
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc b k * k = ∑ _i ∈ Finset.range k, b k := by simp [mul_comm]
    _ ≤ ∑ i ∈ Finset.range k, b i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hanti (Finset.mem_range.mp hi).le

theorem topSum_add_mul_le (f : ι → ℕ) {j k m : ℕ} (hjk : j ≤ k) (hk : k < Fintype.card ι)
    (hm : topSum f k + (Fintype.card ι - k) * m < ∑ i, f i + (Fintype.card ι - k)) :
    topSum f j + (k - j) * m ≤ topSum f k := by
  obtain ⟨b, hanti, hb⟩ := exists_profile f
  rw [← topSum_card f, hb _ le_rfl, hb k hk.le] at hm
  rw [hb j (hjk.trans hk.le), hb k hk.le]
  have h1 := profile_tail_le b hanti hk.le
  have hpos : 0 < Fintype.card ι - k := by omega
  have h2 : (Fintype.card ι - k) * m < (Fintype.card ι - k) * (b k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hmk : m ≤ b k := by
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  rw [← Finset.sum_range_add_sum_Ico _ hjk]
  apply Nat.add_le_add_left
  calc (k - j) * m = ∑ _i ∈ Finset.Ico j k, m := by simp
    _ ≤ ∑ i ∈ Finset.Ico j k, b i := by
      apply Finset.sum_le_sum
      intro i hi
      exact hmk.trans (hanti (Finset.mem_Ico.mp hi).2.le)

theorem sum_sq_le_topSum_one_mul (f : ι → ℕ) : ∑ i, f i ^ 2 ≤ topSum f 1 * ∑ i, f i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact Nat.mul_le_mul_right _ (le_topSum_one f i)

end TopSum

section OpBound
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem OpBoundSq.mono {M : Matrix ι κ ℝ} {c c' : ℝ} (h : OpBoundSq M c) (hc : c ≤ c') :
    OpBoundSq M c' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem OpBound.mono {M : Matrix ι κ ℝ} {c c' : ℝ} (h : OpBound M c) (hc : c ≤ c') :
    OpBound M c' :=
  ⟨h.1.trans hc, h.2.mono (pow_le_pow_left₀ h.1 hc 2)⟩

theorem OpBoundSq.opBound {M : Matrix ι κ ℝ} {z c : ℝ} (h : OpBoundSq M z) (hc : 0 ≤ c)
    (hz : z ≤ c ^ 2) : OpBound M c :=
  ⟨hc, h.mono hz⟩

end OpBound

end Minc24
