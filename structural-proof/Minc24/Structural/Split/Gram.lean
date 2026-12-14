/-
Orderings of subsets, the sums `perE A a S S' = a! per A[S,S']`, and the Gram matrix
`perE Q a` of the symmetrised tensors `y_S` (Step 4 of the proof of Proposition 8.1).
-/
import Minc24.Structural.Split.Johnson
import Minc24.Tail.CauchySchwarz

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

open Tail (Qm)

variable {n : ℕ}

/-! ## Orderings -/

/-- `ordE a u S = 1` if the tuple `u` is an ordering of the set `S`, and `0` otherwise. -/
def ordE (a : ℕ) (u : Fin a → Fin n) (S : Finset (Fin n)) : ℝ :=
  if Function.Injective u ∧ univ.image u = S then 1 else 0

theorem ordE_zero (u : Fin 0 → Fin n) (S : Finset (Fin n)) :
    ordE 0 u S = if S = ∅ then 1 else 0 := by
  unfold ordE
  have h1 : Function.Injective u := Function.injective_of_subsingleton u
  have h2 : (univ : Finset (Fin 0)).image u = ∅ := by simp
  rw [h2]
  by_cases hS : S = ∅
  · rw [ifp hS, ifp ⟨h1, hS.symm⟩]
  · rw [ifn hS, ifn]
    rintro ⟨_, h⟩
    exact hS h.symm

theorem image_cons (a : ℕ) (x : Fin n) (u : Fin a → Fin n) :
    (univ : Finset (Fin (a + 1))).image (Fin.cons x u : Fin (a + 1) → Fin n)
      = insert x (univ.image u) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  tauto

theorem ordE_cons (a : ℕ) (x : Fin n) (u : Fin a → Fin n) (S : Finset (Fin n)) :
    ordE (a + 1) (Fin.cons x u : Fin (a + 1) → Fin n) S
      = if x ∈ S then ordE a u (S.erase x) else 0 := by
  have hiff : (Function.Injective (Fin.cons x u : Fin (a + 1) → Fin n)
        ∧ univ.image (Fin.cons x u : Fin (a + 1) → Fin n) = S)
      ↔ (x ∈ S ∧ Function.Injective u ∧ univ.image u = S.erase x) := by
    rw [Fin.cons_injective_iff, image_cons]
    have hrange : x ∉ Set.range u ↔ x ∉ univ.image u := by simp
    rw [hrange]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by rw [← h3]; exact Finset.mem_insert_self _ _, h2,
        by rw [← h3, Finset.erase_insert h1]⟩
    · rintro ⟨hx, h2, h3⟩
      exact ⟨⟨by rw [h3]; exact Finset.notMem_erase x S, h2⟩,
        by rw [h3]; exact Finset.insert_erase hx⟩
  unfold ordE
  by_cases hx : x ∈ S
  · rw [ifp hx]
    by_cases h : Function.Injective u ∧ univ.image u = S.erase x
    · rw [ifp h, ifp (hiff.mpr ⟨hx, h⟩)]
    · rw [ifn h, ifn (fun h' => h (hiff.mp h').2)]
  · rw [ifn hx, ifn (fun h' => hx (hiff.mp h').1)]

theorem ordE_card {a : ℕ} {u : Fin a → Fin n} {S : Finset (Fin n)} (h : ordE a u S ≠ 0) :
    S.card = a := by
  unfold ordE at h
  by_cases hc : Function.Injective u ∧ univ.image u = S
  · rw [← hc.2, Finset.card_image_of_injective _ hc.1, Finset.card_univ, Fintype.card_fin]
  · rw [ifn hc] at h; exact absurd rfl h

theorem ordE_eq_zero {a : ℕ} (u : Fin a → Fin n) {S : Finset (Fin n)} (h : S.card ≠ a) :
    ordE a u S = 0 := by
  by_contra hne
  exact h (ordE_card hne)

/-- Sum over `(a+1)`-tuples: first entry and the rest. -/
theorem sum_tuple_succ {a : ℕ} (f : (Fin (a + 1) → Fin n) → ℝ) :
    ∑ u, f u = ∑ x : Fin n, ∑ u' : Fin a → Fin n, f (Fin.cons x u') := by
  rw [← (Fin.consEquiv (fun _ : Fin (a + 1) => Fin n)).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ## The sums `perE` -/

/-- `perE A a S S' = ∑ ∏_s A(u_s, v_s)` over the orderings `u` of `S` and `v` of `S'`
(`= a! per A[S,S']` if `|S| = |S'| = a`, and `0` otherwise). -/
def perE (A : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) (S S' : Finset (Fin n)) : ℝ :=
  ∑ u : Fin a → Fin n, ∑ v : Fin a → Fin n, ordE a u S * ordE a v S' * ∏ s, A (u s) (v s)

theorem perE_zero (A : Matrix (Fin n) (Fin n) ℝ) (S S' : Finset (Fin n)) :
    perE A 0 S S' = if S = ∅ ∧ S' = ∅ then 1 else 0 := by
  unfold perE
  simp only [Finset.univ_unique, Finset.sum_singleton, ordE_zero, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  by_cases h1 : S = ∅ <;> by_cases h2 : S' = ∅ <;> simp [h1, h2]

theorem perE_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) (S S' : Finset (Fin n))
    (h : ¬(S.card = a ∧ S'.card = a)) : perE A a S S' = 0 := by
  unfold perE
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  by_cases h1 : S.card = a
  · have h2 : S'.card ≠ a := fun h2 => h ⟨h1, h2⟩
    rw [ordE_eq_zero v h2, mul_zero, zero_mul]
  · rw [ordE_eq_zero u h1, zero_mul, zero_mul]

theorem perE_succ (A : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) (S S' : Finset (Fin n)) :
    perE A (a + 1) S S' = ∑ x ∈ S, ∑ y ∈ S', A x y * perE A a (S.erase x) (S'.erase y) := by
  have h1 : perE A (a + 1) S S' = ∑ x : Fin n, ∑ y : Fin n,
      if x ∈ S then (if y ∈ S' then A x y * perE A a (S.erase x) (S'.erase y) else 0) else 0 := by
    unfold perE
    rw [sum_tuple_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ u' : Fin a → Fin n,
        ∑ v : Fin (a + 1) → Fin n, ordE (a + 1) (Fin.cons x u' : Fin (a + 1) → Fin n) S
            * ordE (a + 1) v S' * ∏ s, A ((Fin.cons x u' : Fin (a + 1) → Fin n) s) (v s)
          = ∑ y : Fin n, ∑ v' : Fin a → Fin n,
              (if x ∈ S then ordE a u' (S.erase x) else 0)
                * (if y ∈ S' then ordE a v' (S'.erase y) else 0)
                * (A x y * ∏ s, A (u' s) (v' s)) := by
      intro u'
      rw [sum_tuple_succ]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v' _ => ?_
      rw [ordE_cons, ordE_cons, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_congr rfl fun u' _ => this u', Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S'
      · simp only [ifp hx, ifp hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => by ring
      · simp only [ifp hx, ifn hy, mul_zero, zero_mul, Finset.sum_const_zero]
    · simp only [ifn hx, zero_mul, Finset.sum_const_zero]
  rw [h1]
  have h2 : ∀ x : Fin n, (∑ y : Fin n,
      if x ∈ S then (if y ∈ S' then A x y * perE A a (S.erase x) (S'.erase y) else 0) else 0)
      = if x ∈ S then ∑ y ∈ S', A x y * perE A a (S.erase x) (S'.erase y) else 0 := by
    intro x
    by_cases hx : x ∈ S
    · simp only [ifp hx]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    · simp only [ifn hx, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_ite_mem, Finset.univ_inter]

/-! ## The Gram matrix -/

/-- The weight `c^(a-|F|) (a-|F|)!`. -/
def wq (c : ℝ) (a : ℕ) (F : Finset (Fin n)) : ℝ := c ^ (a - F.card) * ((a - F.card).factorial : ℝ)

/-- `per (I + c J)[S,S'] = ∑_{F ⊆ S ∩ S'} c^(a-|F|) (a-|F|)!`. -/
def qf (c : ℝ) (a : ℕ) (S S' : Finset (Fin n)) : ℝ := ∑ F ∈ (S ∩ S').powerset, wq c a F

theorem sum_powerset_erase (T : Finset (Fin n)) (y : Fin n) (g : Finset (Fin n) → ℝ) :
    ∑ F ∈ (T.erase y).powerset, g F = ∑ F ∈ T.powerset, if y ∉ F then g F else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_erase]

/-- Expansion of `per (I + c J)[S,S']` along the row `x`. -/
theorem qf_row (c : ℝ) (a : ℕ) (S S' : Finset (Fin n)) (x : Fin n) (hx : x ∈ S)
    (hS : S.card = a + 1) (hS' : S'.card = a + 1) :
    ∑ y ∈ S', ((if x = y then 1 else 0) + c) * qf c a (S.erase x) (S'.erase y)
      = qf c (a + 1) S S' := by
  set I' := S.erase x ∩ S' with hI'
  have hI'S : I' ⊆ S.erase x := Finset.inter_subset_left
  have hI'S' : I' ⊆ S' := Finset.inter_subset_right
  have hxI' : x ∉ I' := fun h => Finset.notMem_erase x S (hI'S h)
  have hcardE : (S.erase x).card = a := by rw [Finset.card_erase_of_mem hx, hS]; rfl
  have hinter : ∀ y, S.erase x ∩ S'.erase y = I'.erase y := by
    intro y
    ext z
    simp only [hI', Finset.mem_inter, Finset.mem_erase]
    tauto
  have hq : ∀ y, qf c a (S.erase x) (S'.erase y)
      = ∑ F ∈ I'.powerset, if y ∉ F then wq c a F else 0 := by
    intro y
    unfold qf
    rw [hinter, sum_powerset_erase]
  -- the part with the constant `c`
  have hc : c * ∑ y ∈ S', qf c a (S.erase x) (S'.erase y) = ∑ F ∈ I'.powerset, wq c (a + 1) F := by
    simp only [hq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFI : F ⊆ I' := Finset.mem_powerset.mp hF
    have hFS' : F ⊆ S' := hFI.trans hI'S'
    have hFc : F.card ≤ a := by
      rw [← hcardE]; exact Finset.card_le_card (hFI.trans hI'S)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_notMem_eq_sdiff,
      Finset.card_sdiff_of_subset hFS', hS']
    unfold wq
    have e : a + 1 - F.card = (a - F.card) + 1 := by omega
    rw [e, pow_succ, Nat.factorial_succ]
    push_cast
    ring
  -- the diagonal part
  have hd : ∑ y ∈ S', (if x = y then (1 : ℝ) else 0) * qf c a (S.erase x) (S'.erase y)
      = if x ∈ S' then ∑ F ∈ I'.powerset, wq c a F else 0 := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    by_cases hxS' : x ∈ S'
    · rw [ifp hxS', ifp hxS', hq]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [ifp]
      exact fun h => hxI' (Finset.mem_powerset.mp hF h)
    · rw [ifn hxS', ifn hxS']
  have hsplit : ∑ y ∈ S', ((if x = y then 1 else 0) + c) * qf c a (S.erase x) (S'.erase y)
      = ∑ y ∈ S', (if x = y then (1 : ℝ) else 0) * qf c a (S.erase x) (S'.erase y)
        + c * ∑ y ∈ S', qf c a (S.erase x) (S'.erase y) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsplit, hc, hd]
  unfold qf
  by_cases hxS' : x ∈ S'
  · rw [ifp hxS']
    have hins : S ∩ S' = insert x I' := by
      ext z
      simp only [hI', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hz : z = x
        · exact Or.inl hz
        · exact Or.inr ⟨⟨hz, h1⟩, h2⟩
      · rintro (h | h)
        · rw [h]; exact ⟨hx, hxS'⟩
        · exact ⟨h.1.2, h.2⟩
    rw [hins, Finset.sum_powerset_insert hxI', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun F hF => ?_
    have hxF : x ∉ F := fun h => hxI' (Finset.mem_powerset.mp hF h)
    unfold wq
    rw [Finset.card_insert_of_notMem hxF, Nat.add_sub_add_right]
  · rw [ifn hxS', zero_add]
    have hins : S ∩ S' = I' := by
      ext z
      simp only [hI', Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun hz => hxS' (hz ▸ h2), h1⟩, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.2, h2⟩
    rw [hins]

theorem Qm_apply' (x y : Fin n) : Qm n x y = (if x = y then 1 else 0) + -1 / (n : ℝ) := by
  simp only [Qm, Matrix.one_apply]
  ring

/-- The Gram matrix of the tensors `y_S`: `a! per Q[S,S']`. -/
theorem gram_eq (a : ℕ) (S S' : Finset (Fin n)) :
    perE (Qm n) a S S'
      = if S.card = a ∧ S'.card = a then (a.factorial : ℝ) * qf (-1 / (n : ℝ)) a S S' else 0 := by
  induction a generalizing S S' with
  | zero =>
    rw [perE_zero]
    by_cases h : S = ∅ ∧ S' = ∅
    · obtain ⟨rfl, rfl⟩ := h
      simp [qf, wq]
    · rw [ifn h, ifn]
      rintro ⟨h1, h2⟩
      exact h ⟨Finset.card_eq_zero.mp h1, Finset.card_eq_zero.mp h2⟩
  | succ a ih =>
    by_cases h : S.card = a + 1 ∧ S'.card = a + 1
    · rw [ifp h, perE_succ]
      have h1 : ∀ x ∈ S, ∑ y ∈ S', Qm n x y * perE (Qm n) a (S.erase x) (S'.erase y)
          = (a.factorial : ℝ) * qf (-1 / (n : ℝ)) (a + 1) S S' := by
        intro x hx
        rw [← qf_row (-1 / (n : ℝ)) a S S' x hx h.1 h.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hc1 : (S.erase x).card = a := by rw [Finset.card_erase_of_mem hx, h.1]; rfl
        have hc2 : (S'.erase y).card = a := by rw [Finset.card_erase_of_mem hy, h.2]; rfl
        rw [ih, ifp ⟨hc1, hc2⟩, Qm_apply']
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, h.1, Nat.factorial_succ]
      push_cast
      ring
    · rw [ifn h, perE_eq_zero _ _ _ _ h]

/-- Step 4: the Gram matrix acts on the lifts of `K_t` as multiplication by `a! g_{a,t}`. -/
theorem gram_zeta {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (a : ℕ) (hat : a + t ≤ n)
    (S : Finset (Fin n)) (hS : S.card = a) :
    ∑ S' : Finset (Fin n), perE (Qm n) a S S' * zeta ψ S'
      = (a.factorial : ℝ) * (gJ n a t : ℝ) * zeta ψ S := by
  set c : ℝ := -1 / (n : ℝ) with hc
  -- reduce to a sum over the subsets `F` of `S`
  have h1 : ∑ S' : Finset (Fin n), perE (Qm n) a S S' * zeta ψ S'
      = (a.factorial : ℝ) * ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => S'.card = a),
          ∑ F ∈ (S ∩ S').powerset, wq c a F * zeta ψ S' := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [gram_eq]
    by_cases hS' : S'.card = a
    · rw [ifp ⟨hS, hS'⟩, ifp hS', qf, mul_assoc, Finset.sum_mul]
    · rw [ifn hS', ifn (fun h' => hS' h'.2), zero_mul, mul_zero]
  have h2 : ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => S'.card = a),
        ∑ F ∈ (S ∩ S').powerset, wq c a F * zeta ψ S'
      = ∑ F ∈ S.powerset, ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => F ⊆ S' ∧ S'.card = a),
          wq c a F * zeta ψ S' := by
    refine Finset.sum_comm' ?_
    intro S' F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_inter_iff]
    tauto
  have h3 : ∀ F ∈ S.powerset, ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => F ⊆ S' ∧ S'.card = a),
        wq c a F * zeta ψ S'
      = wq c a F * ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F := by
    intro F hF
    have hFa : F.card ≤ a := by
      rw [← hS]; exact Finset.card_le_card (Finset.mem_powerset.mp hF)
    rw [← Finset.mul_sum, h.sum_superset_card_zeta a hat F hFa, mul_assoc]
  have h4 : ∑ F ∈ S.powerset, wq c a F * ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F
      = ∑ l ∈ range (a + 1), ∑ F ∈ S.powersetCard l,
          wq c a F * ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F : Finset (Fin n) => F.card)
      (t := range (a + 1))]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.powersetCard_eq_filter]
    · intro F hF
      rw [Finset.mem_range]
      have := Finset.card_le_card (Finset.mem_powerset.mp hF)
      omega
  have h5 : ∀ l ∈ range (a + 1), ∑ F ∈ S.powersetCard l,
        wq c a F * ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F
      = if t ≤ l then ((a - l).factorial : ℝ) * c ^ (a - l) * ((a - t).choose (l - t) : ℝ)
          * ((n - l - t).choose (a - l) : ℝ) * zeta ψ S else 0 := by
    intro l _
    have h6 : ∑ F ∈ S.powersetCard l,
          wq c a F * ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F
        = c ^ (a - l) * ((a - l).factorial : ℝ) * ((n - l - t).choose (a - l) : ℝ)
            * ∑ F ∈ S.powersetCard l, zeta ψ F := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun F hF => ?_
      rw [wq, (Finset.mem_powersetCard.mp hF).2]
    rw [h6]
    by_cases htl : t ≤ l
    · rw [ifp htl, sum_powersetCard_zeta h.supp S l htl, hS]
      ring
    · rw [ifn htl]
      have : ∑ F ∈ S.powersetCard l, zeta ψ F = 0 := by
        refine Finset.sum_eq_zero fun F hF => zeta_eq_zero h.supp ?_
        rw [(Finset.mem_powersetCard.mp hF).2]; omega
      rw [this, mul_zero]
  rw [h1, h2, Finset.sum_congr rfl h3, h4, Finset.sum_congr rfl h5, ← Finset.sum_filter]
  have hfil : (range (a + 1)).filter (fun l => t ≤ l) = Finset.Icc t a := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfil, mul_assoc, ← Finset.sum_mul]
  congr 2
  simp only [gJ]
  push_cast
  rfl

end Split
end Structural
end Minc24
