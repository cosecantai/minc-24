/-
Section 5 of the paper, part (E1): the expansion of the permanent about `J/n`,
`per (B + c J) = ∑_k c^(n-k) (n-k)! σ_k(B)`  (equation (5.2)).
-/
import Minc24.Defs
open Finset Matrix
set_option linter.unusedSectionVars false
namespace Minc24
namespace Floor

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]


/-- Any two embeddings into a finite type differ by a permutation. -/
theorem exists_perm_trans (j i : β ↪ α) : ∃ τ : Equiv.Perm α, ∀ b, τ (j b) = i b := by
  classical
  let e : {a // a ∈ Set.range j} ≃ {a // a ∈ Set.range i} :=
    (Equiv.ofInjective j j.injective).symm.trans (Equiv.ofInjective i i.injective)
  refine ⟨e.extendSubtype, fun b => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (j b) ⟨b, rfl⟩]
  have : (Equiv.ofInjective j j.injective).symm ⟨j b, ⟨b, rfl⟩⟩ = b := by
    apply j.injective
    exact Equiv.apply_ofInjective_symm j.injective ⟨j b, ⟨b, rfl⟩⟩
  simp [e, this]

theorem trans_eq_iff (j i : β ↪ α) (σ : Equiv.Perm α) :
    j.trans σ.toEmbedding = i ↔ ∀ b, σ (j b) = i b := by
  rw [DFunLike.ext_iff]; rfl

/-- the number of permutations extending a given injection -/
theorem card_fiber (j i : β ↪ α) :
    (univ.filter fun σ : Equiv.Perm α => j.trans σ.toEmbedding = i).card
      = (Fintype.card α - Fintype.card β).factorial := by
  have hle : Fintype.card β ≤ Fintype.card α := Fintype.card_le_of_embedding j
  -- all fibres have the same cardinality
  have hconst : ∀ i' : β ↪ α,
      (univ.filter fun σ : Equiv.Perm α => j.trans σ.toEmbedding = i').card
        = (univ.filter fun σ : Equiv.Perm α => j.trans σ.toEmbedding = i).card := by
    intro i'
    obtain ⟨τ, hτ⟩ := exists_perm_trans i' i
    refine Finset.card_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, trans_eq_iff, Finset.mem_coe] at hσ ⊢
      intro b
      rw [Equiv.Perm.mul_apply, hσ, hτ]
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, trans_eq_iff, Finset.mem_coe] at hσ ⊢
      intro b
      simp [Equiv.Perm.mul_apply, hσ, ← hτ]
    · intro σ _; simp
    · intro σ _; simp
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm α)))
    (t := (univ : Finset (β ↪ α))) (f := fun σ => j.trans σ.toEmbedding) (fun _ _ => mem_univ _)
  rw [Finset.sum_congr rfl (fun i' _ => hconst i'), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, Fintype.card_perm, Fintype.card_embedding_eq, smul_eq_mul,
    ← Nat.factorial_mul_descFactorial hle, mul_comm] at hsum
  exact (Nat.eq_of_mul_eq_mul_left (Nat.descFactorial_pos.mpr hle) hsum).symm

/-- Summing over all permutations a function of the restriction to the range of `j`. -/
theorem sum_perm_trans (j : β ↪ α) (g : (β ↪ α) → ℝ) :
    ∑ σ : Equiv.Perm α, g (j.trans σ.toEmbedding)
      = ((Fintype.card α - Fintype.card β).factorial : ℝ) * ∑ i : β ↪ α, g i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm α => j.trans σ.toEmbedding)
    (t := univ) (fun _ _ => mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g i) (fun σ hσ => by rw [(mem_filter.mp hσ).2]),
    Finset.sum_const, card_fiber, nsmul_eq_mul]

/-- The injective `k`-tuples enumerating a given `k`-set. -/
def embEquiv {k : ℕ} (S : Finset α) (hS : S.card = k) :
    {j : Fin k ↪ α // univ.map j = S} ≃ (Fin k ↪ S) where
  toFun j := ⟨fun s => ⟨j.1 s, (Finset.ext_iff.mp j.2 _).mp (by simp)⟩, fun a b h => j.1.injective (by simpa using h)⟩
  invFun f := ⟨f.trans (Function.Embedding.subtype _), by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_map, mem_univ, true_and] at ha
      obtain ⟨s, rfl⟩ := ha
      exact (f s).2
    · simp [hS]⟩
  left_inv j := by ext; rfl
  right_inv f := by ext; rfl

theorem card_enum {k : ℕ} (S : Finset α) (hS : S.card = k) :
    (univ.filter fun j : Fin k ↪ α => univ.map j = S).card = k.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (embEquiv S hS), Fintype.card_embedding_eq]
  simp [hS, Nat.descFactorial_self]

theorem sum_embedding_map (k : ℕ) (G : Finset α → ℝ) :
    ∑ j : Fin k ↪ α, G (univ.map j)
      = (k.factorial : ℝ) * ∑ S ∈ (univ : Finset α).powersetCard k, G S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin k ↪ α => univ.map j)
    (t := (univ : Finset α).powersetCard k)
    (fun j _ => by simp [mem_powersetCard]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G S) (fun j hj => by rw [(mem_filter.mp hj).2]),
    Finset.sum_const, card_enum S (mem_powersetCard.mp hS).2, nsmul_eq_mul]

/-- The expansion of the permanent of `B + c J` according to the set of cells taken from `B`. -/
theorem permanent_add_const (B : Matrix α α ℝ) (c : ℝ) :
    Matrix.permanent (fun i j => B i j + c) = ∑ k ∈ range (Fintype.card α + 1),
      c ^ (Fintype.card α - k) * (((Fintype.card α - k).factorial : ℝ) * tupleSum k B
        / k.factorial) := by
  -- the sum over permutations attached to a set `S` of columns
  obtain ⟨G, hG⟩ : ∃ G : Finset α → ℝ, G = fun S => ∑ σ : Equiv.Perm α, ∏ i ∈ S, B (σ i) i :=
    ⟨_, rfl⟩
  have h1 : Matrix.permanent (fun i j => B i j + c)
      = ∑ S ∈ (univ : Finset α).powerset, c ^ (Fintype.card α - S.card) * G S := by
    simp only [Matrix.permanent, Finset.prod_add, Finset.prod_const, hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, mul_comm]
  have h2 : ∀ k, (k.factorial : ℝ) * ∑ S ∈ (univ : Finset α).powersetCard k, G S
      = ((Fintype.card α - k).factorial : ℝ) * tupleSum k B := by
    intro k
    rw [← sum_embedding_map, tupleSum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := sum_perm_trans j (fun i => ∏ s, B (i s) (j s))
    rw [Fintype.card_fin] at this
    rw [← this, hG]
    show ∑ σ : Equiv.Perm α, ∏ i ∈ univ.map j, B (σ i) i = _
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_map]
    rfl
  rw [h1, Finset.sum_powerset, Finset.card_univ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (g := fun S => c ^ (Fintype.card α - k) * G S)
    (fun S hS => by rw [(mem_powersetCard.mp hS).2]), ← Finset.mul_sum]
  congr 1
  rw [eq_div_iff (by positivity), ← h2 k, mul_comm]

theorem permanent_Bmat_add (n : ℕ) (U : Matrix (Fin n) (Fin n) ℕ) :
    Matrix.permanent (fun i j => Bmat n U i j + 1 / (n : ℝ))
      = (U.permanent : ℝ) / ((n : ℝ) - 1) ^ n := by
  simp only [Matrix.permanent, Bmat, sub_add_cancel, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_sum, Nat.cast_prod, Finset.sum_div]

/-- Equation (5.2): `per A / v_n = ∑_k a_k σ_k(B)`. -/
theorem expansion (n : ℕ) (hn : 1 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) :
    (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial)
      = ∑ k ∈ range (n + 1), aCoef n k * tupleSum k (Bmat n U) / k.factorial := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h := permanent_add_const (Bmat n U) (1 / (n : ℝ))
  rw [permanent_Bmat_add, Fintype.card_fin] at h
  calc (U.permanent : ℝ) * (n : ℝ) ^ n / (((n : ℝ) - 1) ^ n * n.factorial)
      = (U.permanent : ℝ) / ((n : ℝ) - 1) ^ n * ((n : ℝ) ^ n / n.factorial) := by
        rw [div_mul_div_comm]
    _ = _ := by
        rw [h, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have e : (1 / (n : ℝ)) ^ (n - k) * (n : ℝ) ^ n = (n : ℝ) ^ k := by
          rw [one_div, inv_pow, inv_mul_eq_div, div_eq_iff (by positivity), ← pow_add]
          congr 1; omega
        have hf : (n.factorial : ℝ) ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
        rw [aCoef, ← e]
        field_simp

end Floor
end Minc24
