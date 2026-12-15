/-
Lemma 11.3 (small excess): weighted sums over the partial matchings of a list of rows into a set
of columns, defined by recursion on the list of rows, and their structure.
-/
import Mathlib

namespace Minc24
namespace Structural
namespace Sec11
namespace SmallExcess

open Finset

section MatchSum

variable {α β R : Type*} [DecidableEq β] [CommRing R]

/-- The sum over the partial matchings of the rows `L` into the columns `T` of the product of
`w i j` over the matched pairs, `u i` over the unmatched rows and `v j` over the unmatched
columns. -/
def matchSum (u : α → R) (v : β → R) (w : α → β → R) : List α → Finset β → R
  | [], T => ∏ j ∈ T, v j
  | i :: L, T => u i * matchSum u v w L T + ∑ j ∈ T, w i j * matchSum u v w L (T.erase j)

variable (u : α → R) (v : β → R) (w : α → β → R)

/-- A column which no row of `L` can use contributes the factor `v j`. -/
theorem matchSum_dead (j : β) : ∀ (L : List α) (T : Finset β), (∀ i ∈ L, w i j = 0) → j ∈ T →
    matchSum u v w L T = v j * matchSum u v w L (T.erase j)
  | [], T, _, hj => by
    simp only [matchSum]
    exact (Finset.mul_prod_erase T v hj).symm
  | i :: L, T, h, hj => by
    have hL : ∀ i' ∈ L, w i' j = 0 := fun i' hi' => h i' (List.mem_cons_of_mem _ hi')
    have hi : w i j = 0 := h i List.mem_cons_self
    simp only [matchSum]
    rw [matchSum_dead j L T hL hj, mul_add, Finset.mul_sum,
      ← Finset.sum_erase (a := j) T (by rw [hi, zero_mul])]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j' hj' => ?_
      have hj'2 : j ∈ T.erase j' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj').1.symm, hj⟩
      rw [matchSum_dead j L (T.erase j') hL hj'2, Finset.erase_right_comm]
      ring

/-- If at most one of the `d j` is nonzero then `∏ (a j + d j)` has only the terms of degree
`≤ 1` in `d`. -/
theorem prod_add_single (T : Finset β) (a d : β → R)
    (h : ∀ j ∈ T, ∀ j' ∈ T, d j ≠ 0 → d j' ≠ 0 → j = j') :
    ∏ j ∈ T, (a j + d j) = ∏ j ∈ T, a j + ∑ j ∈ T, d j * ∏ j' ∈ T.erase j, a j' := by
  by_cases h0 : ∃ j0 ∈ T, d j0 ≠ 0
  · obtain ⟨j0, hj0, hd⟩ := h0
    have hz : ∀ j ∈ T, j ≠ j0 → d j = 0 := by
      intro j hj hne
      by_contra hc
      exact hne (h j hj j0 hj0 hc hd)
    rw [Finset.sum_eq_single_of_mem j0 hj0 (fun j hj hne => by rw [hz j hj hne, zero_mul]),
      ← Finset.mul_prod_erase T _ hj0, ← Finset.mul_prod_erase T a hj0,
      Finset.prod_congr rfl (fun j hj => by
        rw [hz j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj), add_zero])]
    ring
  · have hz : ∀ j ∈ T, d j = 0 := by
      intro j hj
      by_contra hc
      exact h0 ⟨j, hj, hc⟩
    rw [Finset.sum_eq_zero (fun j hj => by rw [hz j hj, zero_mul]), add_zero]
    exact Finset.prod_congr rfl fun j hj => by rw [hz j hj, add_zero]

/-- Rows with weight `u i = 1` and at most one usable column: the sum is a product over the
columns. -/
theorem matchSum_pendant : ∀ (L : List α) (T : Finset β),
    (∀ i ∈ L, u i = 1 ∧ ∀ j j', w i j ≠ 0 → w i j' ≠ 0 → j = j') →
    matchSum u v w L T = ∏ j ∈ T, (v j + (L.map fun i => w i j).sum)
  | [], T, _ => by simp [matchSum]
  | i :: L, T, h => by
    have hL : ∀ i' ∈ L, u i' = 1 ∧ ∀ j j', w i' j ≠ 0 → w i' j' ≠ 0 → j = j' :=
      fun i' hi' => h i' (List.mem_cons_of_mem _ hi')
    obtain ⟨hu, hw⟩ := h i List.mem_cons_self
    simp only [matchSum, List.map_cons, List.sum_cons]
    rw [hu, one_mul, matchSum_pendant L T hL]
    have := prod_add_single T (fun j => v j + (L.map fun i => w i j).sum) (fun j => w i j)
      (fun j _ j' _ => hw j j')
    rw [Finset.prod_congr rfl (fun j _ => by ring :
      ∀ j ∈ T, v j + (w i j + (L.map fun i => w i j).sum)
        = (v j + (L.map fun i => w i j).sum) + w i j), this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [matchSum_pendant L (T.erase j) hL]

/-- Relabelling the rows and the columns. -/
theorem matchSum_map {α' β' : Type*} [DecidableEq β'] (u' : α' → R) (v' : β' → R)
    (w' : α' → β' → R) (ρ : α → α') (γ : β → β') : ∀ (L : List α) (T : Finset β),
    Set.InjOn γ T → (∀ i ∈ L, u i = u' (ρ i)) → (∀ j ∈ T, v j = v' (γ j)) →
    (∀ i ∈ L, ∀ j ∈ T, w i j = w' (ρ i) (γ j)) →
    matchSum u v w L T = matchSum u' v' w' (L.map ρ) (T.image γ)
  | [], T, hγ, _, hv, _ => by
    simp only [matchSum, List.map_nil]
    rw [Finset.prod_image hγ]
    exact Finset.prod_congr rfl hv
  | i :: L, T, hγ, hu, hv, hw => by
    simp only [matchSum, List.map_cons]
    rw [Finset.sum_image hγ, hu i List.mem_cons_self,
      matchSum_map u' v' w' ρ γ L T hγ (fun i' hi' => hu i' (List.mem_cons_of_mem _ hi')) hv
        (fun i' hi' => hw i' (List.mem_cons_of_mem _ hi'))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : (T.erase j).image γ = (T.image γ).erase (γ j) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        exact ⟨fun hc => hy1 (hγ hy2 hj hc), y, hy2, rfl⟩
      · rintro ⟨hne, y, hy, rfl⟩
        exact ⟨y, ⟨fun hc => hne (by rw [hc]), hy⟩, rfl⟩
    rw [hw i List.mem_cons_self j hj, ← he,
      matchSum_map u' v' w' ρ γ L (T.erase j) (hγ.mono (by simp))
        (fun i' hi' => hu i' (List.mem_cons_of_mem _ hi'))
        (fun j' hj' => hv j' (Finset.mem_of_mem_erase hj'))
        (fun i' hi' j' hj' => hw i' (List.mem_cons_of_mem _ hi') j' (Finset.mem_of_mem_erase hj'))]

/-- The reduction to the marked rows and columns.  `Lu` are rows for which the sum is a product
over the columns (`h1`), `S` are columns such that a column of `S` usable by a row of `L` is
usable by no other row. -/
theorem matchSum_reduce (v' : β → R) (Lu : List α) (S : Finset β)
    (h1 : ∀ T, matchSum u v w Lu T = ∏ j ∈ T, v' j) :
    ∀ (L : List α) (T' : Finset β), (L ++ Lu).Nodup → Disjoint T' S →
    (∀ i ∈ L, ∀ j ∈ S, w i j ≠ 0 → v j = 1 ∧ ∀ i' ∈ L ++ Lu, i' ≠ i → w i' j = 0) →
    matchSum u v w (L ++ Lu) (T' ∪ S)
      = (∏ j ∈ S, v' j) * matchSum (fun i => u i + ∑ j ∈ S, w i j) v' w L T'
  | [], T', _, hd, _ => by
    simp only [List.nil_append, matchSum]
    rw [h1, Finset.prod_union hd, mul_comm]
  | i :: L, T', hnd, hd, h => by
    have hnd' : (L ++ Lu).Nodup := (List.nodup_cons.mp hnd).2
    have hi : i ∉ L ++ Lu := (List.nodup_cons.mp hnd).1
    have hL : ∀ i' ∈ L, ∀ j ∈ S, w i' j ≠ 0 → v j = 1 ∧ ∀ i'' ∈ L ++ Lu, i'' ≠ i' → w i'' j = 0 :=
      fun i' hi' j hj hne =>
        ⟨(h i' (List.mem_cons_of_mem _ hi') j hj hne).1, fun i'' hi'' hne' =>
          (h i' (List.mem_cons_of_mem _ hi') j hj hne).2 i'' (List.mem_cons_of_mem _ hi'') hne'⟩
    simp only [List.cons_append, matchSum]
    rw [Finset.sum_union hd]
    have hS : ∀ j ∈ S, w i j * matchSum u v w (L ++ Lu) ((T' ∪ S).erase j)
        = w i j * matchSum u v w (L ++ Lu) (T' ∪ S) := by
      intro j hj
      by_cases hw : w i j = 0
      · rw [hw, zero_mul, zero_mul]
      · obtain ⟨hv, hz⟩ := h i List.mem_cons_self j hj hw
        rw [matchSum_dead u v w j (L ++ Lu) (T' ∪ S)
          (fun i' hi' => hz i' (List.mem_cons_of_mem _ hi') (fun hc => hi (hc ▸ hi')))
          (Finset.mem_union_right _ hj), hv, one_mul]
    have hT : ∀ j ∈ T', w i j * matchSum u v w (L ++ Lu) ((T' ∪ S).erase j)
        = w i j * ((∏ j ∈ S, v' j) * matchSum (fun i => u i + ∑ j ∈ S, w i j) v' w L
            (T'.erase j)) := by
      intro j hj
      have hjS : j ∉ S := fun hc => (Finset.disjoint_left.mp hd hj) hc
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hjS,
        matchSum_reduce v' Lu S h1 L (T'.erase j) hnd'
          (hd.mono_left (Finset.erase_subset _ _)) hL]
    rw [Finset.sum_congr rfl hS, Finset.sum_congr rfl hT, ← Finset.sum_mul,
      matchSum_reduce v' Lu S h1 L T' hnd' hd hL]
    have hsum : ∑ x ∈ T', w i x * ((∏ j ∈ S, v' j)
          * matchSum (fun i => u i + ∑ j ∈ S, w i j) v' w L (T'.erase x))
        = (∏ j ∈ S, v' j)
          * ∑ x ∈ T', w i x * matchSum (fun i => u i + ∑ j ∈ S, w i j) v' w L (T'.erase x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring

end MatchSum

end SmallExcess
end Sec11
end Structural
end Minc24
