/-
Step C (first part) of the two-slot tail bound: counting pairs of injective tuples with
prescribed coincidences.
-/
import Minc24.Defs

open Finset

namespace Minc24
namespace Tail

theorem ifp {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

theorem ifn {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

section Count
variable {τ γ : Type*} [Fintype τ] [DecidableEq τ] [Fintype γ] [DecidableEq γ]

theorem descFactorial_succ' (a d : ℕ) : a.descFactorial (d + 1) = a * (a - 1).descFactorial d := by
  cases a with
  | zero => simp
  | succ a => rw [Nat.succ_descFactorial_succ]; simp

/-- Injective tuples with values in `P`, with values in `P'` on the slots of `T`, and agreeing
with `t` on the slots of `S`. -/
def extSet (P P' : Finset γ) (T S : Finset τ) (t : τ → γ) : Finset (τ → γ) :=
  univ.filter fun c => Function.Injective c ∧ (∀ s, c s ∈ P) ∧ (∀ s ∈ T, c s ∈ P') ∧
    ∀ s ∈ S, c s = t s

theorem mem_extSet {P P' : Finset γ} {T S : Finset τ} {t c : τ → γ} :
    c ∈ extSet P P' T S t ↔ Function.Injective c ∧ (∀ s, c s ∈ P) ∧ (∀ s ∈ T, c s ∈ P') ∧
      ∀ s ∈ S, c s = t s := by
  simp [extSet]

theorem extSet_fiber (P P' : Finset γ) (T S : Finset τ) (t : τ → γ) (s0 : τ) (hs0 : s0 ∉ S)
    (x : γ) :
    (extSet P P' T S t).filter (fun c => c s0 = x)
      = extSet P P' T (insert s0 S) (Function.update t s0 x) := by
  ext c
  simp only [Finset.mem_filter, mem_extSet]
  constructor
  · rintro ⟨⟨hi, hP, hT, hS⟩, hx⟩
    refine ⟨hi, hP, hT, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hs hs0)]; exact hS s hs
  · rintro ⟨hi, hP, hT, hS⟩
    refine ⟨⟨hi, hP, hT, fun s hs => ?_⟩, ?_⟩
    · have := hS s (Finset.mem_insert_of_mem hs)
      rwa [Function.update_of_ne (ne_of_mem_of_not_mem hs hs0)] at this
    · have := hS s0 (Finset.mem_insert_self _ _)
      rwa [Function.update_self] at this

omit [Fintype τ] [Fintype γ] in
theorem injOn_update_insert (S : Finset τ) (t : τ → γ) (s0 : τ) (_hs0 : s0 ∉ S) (x : γ)
    (ht : Set.InjOn t S) (hx : x ∉ S.image t) :
    Set.InjOn (Function.update t s0 x) (insert s0 S : Finset τ) := by
  intro a ha b hb hab
  rw [Finset.mem_coe] at ha hb
  by_cases ha0 : a = s0
  · by_cases hb0 : b = s0
    · rw [ha0, hb0]
    · exfalso
      have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hb0
      rw [ha0, Function.update_self, Function.update_of_ne hb0] at hab
      exact hx (Finset.mem_image.mpr ⟨b, hbS, hab.symm⟩)
  · have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left ha0
    by_cases hb0 : b = s0
    · exfalso
      rw [hb0, Function.update_self, Function.update_of_ne ha0] at hab
      exact hx (Finset.mem_image.mpr ⟨a, haS, hab⟩)
    · have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hb0
      rw [Function.update_of_ne ha0, Function.update_of_ne hb0] at hab
      exact ht haS hbS hab

omit [Fintype τ] [DecidableEq τ] [Fintype γ] in
theorem card_sdiff_image (P : Finset γ) (S : Finset τ) (t : τ → γ) (ht : Set.InjOn t S)
    (hP : ∀ s ∈ S, t s ∈ P) : (P \ S.image t).card = P.card - S.card := by
  have hsub : S.image t ⊆ P := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact hP s hs
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_image_of_injOn ht]

/-- The fibre decomposition over the value at a new slot. -/
theorem card_extSet_step (P P' : Finset γ) (T S : Finset τ) (t : τ → γ) (s0 : τ) (hs0 : s0 ∉ S)
    (Q : Finset γ) (hQ : ∀ c ∈ extSet P P' T S t, c s0 ∈ Q) :
    (extSet P P' T S t).card
      = ∑ x ∈ Q, (extSet P P' T (insert s0 S) (Function.update t s0 x)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun c => c s0) (t := Q) (fun c hc => hQ c hc)]
  apply Finset.sum_congr rfl
  intro x _
  rw [extSet_fiber P P' T S t s0 hs0 x]

/-- Number of injective extensions of a partial injective tuple. -/
theorem card_extSet_empty (P P' : Finset γ) :
    ∀ (d : ℕ) (S : Finset τ) (t : τ → γ), Fintype.card τ - S.card = d → Set.InjOn t S →
      (∀ s ∈ S, t s ∈ P) →
      (extSet P P' ∅ S t).card = (P.card - S.card).descFactorial d := by
  intro d
  induction d with
  | zero =>
    intro S t hd ht hP
    have hS : S = univ := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by omega))
    subst hS
    have : extSet P P' ∅ univ t = {t} := by
      ext c
      simp only [mem_extSet, Finset.mem_singleton, Finset.mem_univ, forall_true_left]
      constructor
      · rintro ⟨_, _, _, h⟩
        exact funext h
      · rintro rfl
        refine ⟨?_, fun s => hP s (Finset.mem_univ s), by simp, fun s => rfl⟩
        intro a b hab
        exact ht (by simp) (by simp) hab
    rw [this]
    simp
  | succ d ih =>
    intro S t hd ht hP
    have hlt : S.card < (univ : Finset τ).card := by rw [Finset.card_univ]; omega
    obtain ⟨s0, _, hs0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hQ : ∀ c ∈ extSet P P' ∅ S t, c s0 ∈ P \ S.image t := by
      intro c hc
      obtain ⟨hi, hcP, _, hcS⟩ := mem_extSet.mp hc
      refine Finset.mem_sdiff.mpr ⟨hcP s0, fun h => ?_⟩
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp h
      have : s = s0 := hi (by rw [hcS s hs, hst])
      exact hs0 (this ▸ hs)
    rw [card_extSet_step P P' ∅ S t s0 hs0 _ hQ]
    have hterm : ∀ x ∈ P \ S.image t,
        (extSet P P' ∅ (insert s0 S) (Function.update t s0 x)).card
          = (P.card - S.card - 1).descFactorial d := by
      intro x hx
      obtain ⟨hxP, hxS⟩ := Finset.mem_sdiff.mp hx
      rw [ih (insert s0 S) (Function.update t s0 x)
        (by rw [Finset.card_insert_of_notMem hs0]; omega)
        (injOn_update_insert S t s0 hs0 x ht hxS) ?_, Finset.card_insert_of_notMem hs0,
        Nat.sub_sub]
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [Function.update_self]; exact hxP
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hs hs0)]; exact hP s hs
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_sdiff_image P S t ht hP, smul_eq_mul,
      descFactorial_succ']

/-- Number of injective tuples in `P` sending the slots of `T` into `P' ⊆ P` and extending a
partial injective tuple defined on `S ⊆ T`. -/
theorem card_extSet (P P' : Finset γ) (hPP : P' ⊆ P) (T : Finset τ) :
    ∀ (d : ℕ) (S : Finset τ) (t : τ → γ), S ⊆ T → T.card - S.card = d → Set.InjOn t S →
      (∀ s ∈ S, t s ∈ P') →
      (extSet P P' T S t).card
        = (P'.card - S.card).descFactorial d
          * (P.card - T.card).descFactorial (Fintype.card τ - T.card) := by
  intro d
  induction d with
  | zero =>
    intro S t hST hd ht hP
    have hS : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
    subst hS
    have : extSet P P' S S t = extSet P P' ∅ S t := by
      ext c
      simp only [mem_extSet]
      constructor
      · rintro ⟨h1, h2, _, h4⟩
        exact ⟨h1, h2, by simp, h4⟩
      · rintro ⟨h1, h2, _, h4⟩
        exact ⟨h1, h2, fun s hs => by rw [h4 s hs]; exact hP s hs, h4⟩
    rw [this, card_extSet_empty P P' _ S t rfl ht (fun s hs => hPP (hP s hs))]
    simp
  | succ d ih =>
    intro S t hST hd ht hP
    have hlt : S.card < T.card := by omega
    obtain ⟨s0, hs0T, hs0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hQ : ∀ c ∈ extSet P P' T S t, c s0 ∈ P' \ S.image t := by
      intro c hc
      obtain ⟨hi, _, hcT, hcS⟩ := mem_extSet.mp hc
      refine Finset.mem_sdiff.mpr ⟨hcT s0 hs0T, fun h => ?_⟩
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp h
      have : s = s0 := hi (by rw [hcS s hs, hst])
      exact hs0 (this ▸ hs)
    rw [card_extSet_step P P' T S t s0 hs0 _ hQ]
    have hterm : ∀ x ∈ P' \ S.image t,
        (extSet P P' T (insert s0 S) (Function.update t s0 x)).card
          = (P'.card - S.card - 1).descFactorial d
            * (P.card - T.card).descFactorial (Fintype.card τ - T.card) := by
      intro x hx
      obtain ⟨hxP, hxS⟩ := Finset.mem_sdiff.mp hx
      rw [ih (insert s0 S) (Function.update t s0 x)
        (Finset.insert_subset hs0T hST)
        (by rw [Finset.card_insert_of_notMem hs0]; omega)
        (injOn_update_insert S t s0 hs0 x ht hxS) ?_, Finset.card_insert_of_notMem hs0,
        Nat.sub_sub]
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [Function.update_self]; exact hxP
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hs hs0)]; exact hP s hs
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_sdiff_image P' S t ht hP, smul_eq_mul,
      descFactorial_succ', mul_assoc]

/-- Indicator of the injective tuples with values in `P`. -/
def ind (P : Finset γ) (c : τ → γ) : ℝ := if Function.Injective c ∧ ∀ s, c s ∈ P then 1 else 0

/-- The number of pairs of injective tuples in `R` and `C` which agree on `T`. -/
def pairCount (τ : Type*) [Fintype τ] (R C : Finset γ) (j : ℕ) : ℕ :=
  (R ∩ C).card.descFactorial j * (R.card - j).descFactorial (Fintype.card τ - j)
    * (C.card - j).descFactorial (Fintype.card τ - j)

theorem pair_count [Nonempty γ] (R C : Finset γ) (T : Finset τ) :
    ∑ r : τ → γ, ∑ c : τ → γ, ind R r * ind C c * ∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0)
      = (pairCount τ R C T.card : ℝ) := by
  set DC := (C.card - T.card).descFactorial (Fintype.card τ - T.card) with hDC
  have t0 : τ → γ := fun _ => Classical.arbitrary γ
  have inner : ∀ r : τ → γ, ∑ c : τ → γ, ind R r * ind C c
        * ∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0)
      = (if r ∈ extSet R (R ∩ C) T ∅ t0 then (1 : ℝ) else 0) * DC := by
    intro r
    have h1 : ∀ c : τ → γ, ind R r * ind C c * ∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0)
        = ind R r * (if c ∈ extSet C C ∅ T r then (1 : ℝ) else 0) := by
      intro c
      rw [Finset.prod_boole, mul_assoc]
      congr 1
      unfold ind
      by_cases h1 : Function.Injective c ∧ ∀ s, c s ∈ C
      · by_cases h2 : ∀ s ∈ T, r s = c s
        · have hm : c ∈ extSet C C ∅ T r :=
            mem_extSet.mpr ⟨h1.1, h1.2, by simp, fun s hs => (h2 s hs).symm⟩
          rw [ifp h1, ifp hm, one_mul]
          split_ifs; rfl
        · have hm : c ∉ extSet C C ∅ T r := fun hc =>
            h2 fun s hs => ((mem_extSet.mp hc).2.2.2 s hs).symm
          rw [ifp h1, ifn hm, one_mul]
          split_ifs; rfl
      · have hm : c ∉ extSet C C ∅ T r := fun hc =>
          h1 ⟨(mem_extSet.mp hc).1, (mem_extSet.mp hc).2.1⟩
        rw [ifn h1, ifn hm, zero_mul]
    rw [Finset.sum_congr rfl (fun c _ => h1 c), ← Finset.mul_sum, Finset.sum_boole]
    simp only [Finset.filter_univ_mem]
    unfold ind
    by_cases hr : Function.Injective r ∧ ∀ s, r s ∈ R
    · by_cases hrT : ∀ s ∈ T, r s ∈ C
      · have hm : r ∈ extSet R (R ∩ C) T ∅ t0 :=
          mem_extSet.mpr ⟨hr.1, hr.2, fun s hs => Finset.mem_inter.mpr ⟨hr.2 s, hrT s hs⟩,
            by simp⟩
        rw [ifp hr, ifp hm, card_extSet_empty C C _ T r rfl hr.1.injOn hrT]
      · have he : extSet C C ∅ T r = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro c hc
          obtain ⟨_, hcC, _, hcT⟩ := mem_extSet.mp hc
          exact hrT fun s hs => by rw [← hcT s hs]; exact hcC s
        have hm : r ∉ extSet R (R ∩ C) T ∅ t0 := fun hc =>
          hrT fun s hs => (Finset.mem_inter.mp ((mem_extSet.mp hc).2.2.1 s hs)).2
        rw [he, ifn hm]
        simp
    · have hm : r ∉ extSet R (R ∩ C) T ∅ t0 := fun hc =>
        hr ⟨(mem_extSet.mp hc).1, (mem_extSet.mp hc).2.1⟩
      rw [ifn hr, ifn hm]
      simp
  rw [Finset.sum_congr rfl (fun r _ => inner r), ← Finset.sum_mul, Finset.sum_boole]
  simp only [Finset.filter_univ_mem]
  rw [card_extSet R (R ∩ C) Finset.inter_subset_left T T.card ∅ t0 (Finset.empty_subset _)
    (by simp) (by simp) (by simp)]
  unfold pairCount
  push_cast
  simp only [Finset.card_empty, Nat.sub_zero, hDC]

/-- The sum over pairs of injective tuples of `∏_s (δ(r_s, c_s) + z)`. -/
theorem sum_prod_delta_add [Nonempty γ] (R C : Finset γ) (z : ℝ) :
    ∑ r : τ → γ, ∑ c : τ → γ, ind R r * ind C c * ∏ s, ((if r s = c s then (1 : ℝ) else 0) + z)
      = ∑ j ∈ range (Fintype.card τ + 1),
          (Fintype.card τ).choose j • ((pairCount τ R C j : ℝ) * z ^ (Fintype.card τ - j)) := by
  have h1 : ∀ r c : τ → γ, ∏ s, ((if r s = c s then (1 : ℝ) else 0) + z)
      = ∑ T ∈ (univ : Finset τ).powerset, (∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0))
          * z ^ (Fintype.card τ - T.card) := by
    intro r c
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_const, Finset.card_univ_sdiff]
  simp only [h1, Finset.mul_sum]
  have h2 : ∀ r : τ → γ, ∑ c : τ → γ, ∑ T ∈ (univ : Finset τ).powerset,
        ind R r * ind C c * ((∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0))
          * z ^ (Fintype.card τ - T.card))
      = ∑ T ∈ (univ : Finset τ).powerset, ∑ c : τ → γ,
        ind R r * ind C c * (∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0))
          * z ^ (Fintype.card τ - T.card) := by
    intro r
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [Finset.sum_congr rfl (fun r _ => h2 r), Finset.sum_comm]
  have h3 : ∀ T ∈ (univ : Finset τ).powerset, ∑ r : τ → γ, ∑ c : τ → γ,
        ind R r * ind C c * (∏ s ∈ T, (if r s = c s then (1 : ℝ) else 0))
          * z ^ (Fintype.card τ - T.card)
      = (pairCount τ R C T.card : ℝ) * z ^ (Fintype.card τ - T.card) := by
    intro T _
    rw [← pair_count R C T, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl h3,
    Finset.sum_powerset_apply_card (fun j => (pairCount τ R C j : ℝ) * z ^ (Fintype.card τ - j)),
    Finset.card_univ]

end Count

end Tail
end Minc24
