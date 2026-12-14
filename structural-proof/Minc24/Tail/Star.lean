/-
Step C (second part) of the two-slot tail bound: evaluation of the form
`Φ(G) = v ⬝ (G ⊗ G ⊗ Q ⊗ ⋯ ⊗ Q) v`.
-/
import Minc24.Tail.CauchySchwarz
import Minc24.Tail.Count
import Minc24.Tail.Bridge

open Finset Matrix

namespace Minc24
namespace Tail

variable {n : ℕ}

/-- Indicator of `x ≠ y`. -/
def offd (x y : Fin n) : ℝ := if x = y then 0 else 1

/-- Indicator of `x = y`. -/
def dd (x y : Fin n) : ℝ := if x = y then 1 else 0

section Decomp
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The inner sum over the remaining slots. -/
def NN (τ : Type*) [Fintype τ] [DecidableEq τ] (N : Matrix (Fin n) (Fin n) ℝ)
    (R C : Finset (Fin n)) : ℝ :=
  ∑ r : τ → Fin n, ∑ c : τ → Fin n, ind R r * ind C c * ∏ s, N (r s) (c s)

theorem injective_pair (x0 x1 : Fin n) : Function.Injective ![x0, x1] ↔ x0 ≠ x1 := by
  constructor
  · intro h heq
    have := @h 0 1 (by simp [heq])
    simp at this
  · intro h a b hab
    fin_cases a <;> fin_cases b <;> simp_all

omit [DecidableEq τ] in
theorem vinj_elim (x0 x1 : Fin n) (r : τ → Fin n) :
    vinj (Sum.elim ![x0, x1] r : Fin 2 ⊕ τ → Fin n) = offd x0 x1 * ind ({x0, x1}ᶜ) r := by
  have h : Function.Injective (Sum.elim ![x0, x1] r : Fin 2 ⊕ τ → Fin n) ↔
      x0 ≠ x1 ∧ (Function.Injective r ∧ ∀ s, r s ∈ ({x0, x1} : Finset (Fin n))ᶜ) := by
    rw [Sum.elim_injective, injective_pair]
    simp only [Fin.forall_fin_two, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, fun s hs => ?_⟩
      rcases hs with hs | hs
      · exact h3 s hs.symm
      · exact h4 s hs.symm
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun s hs => h3 s (Or.inl hs.symm), fun s hs => h3 s (Or.inr hs.symm)⟩
  unfold vinj ind offd
  by_cases h1 : x0 = x1
  · have : ¬ Function.Injective (Sum.elim ![x0, x1] r : Fin 2 ⊕ τ → Fin n) := fun hi =>
      (h.mp hi).1 h1
    rw [ifn this, ifp h1, zero_mul]
  · by_cases h2 : Function.Injective r ∧ ∀ s, r s ∈ ({x0, x1} : Finset (Fin n))ᶜ
    · rw [ifp (h.mpr ⟨h1, h2⟩), ifn h1, ifp h2, one_mul]
    · have : ¬ Function.Injective (Sum.elim ![x0, x1] r : Fin 2 ⊕ τ → Fin n) := fun hi =>
        h2 (h.mp hi).2
      rw [ifn this, ifn h1, ifn h2, mul_zero]

theorem sum_tuples (F : (Fin 2 ⊕ τ → Fin n) → ℝ) :
    ∑ a, F a = ∑ x0, ∑ x1, ∑ r : τ → Fin n, F (Sum.elim ![x0, x1] r) := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin 2) τ (Fin n)).symm,
    Fintype.sum_prod_type, ← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm,
    Fintype.sum_prod_type]
  rfl

theorem bil_XA_eq (G N : Matrix (Fin n) (Fin n) ℝ) :
    bil (XA G N : Fin 2 ⊕ τ → _) = ∑ x0, ∑ x1, ∑ y0, ∑ y1,
      offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1) * NN τ N {x0, x1}ᶜ {y0, y1}ᶜ := by
  rw [bil_expand, sum_tuples]
  apply Finset.sum_congr rfl
  intro x0 _
  apply Finset.sum_congr rfl
  intro x1 _
  have key : ∀ r : τ → Fin n, ∑ b : Fin 2 ⊕ τ → Fin n,
        vinj (Sum.elim ![x0, x1] r : Fin 2 ⊕ τ → Fin n) * vinj b
          * ∏ s, XA G N s ((Sum.elim ![x0, x1] r : Fin 2 ⊕ τ → Fin n) s) (b s)
      = ∑ y0, ∑ y1, ∑ c : τ → Fin n, offd x0 x1 * ind ({x0, x1}ᶜ) r
          * (offd y0 y1 * ind ({y0, y1}ᶜ) c) * (G x0 y0 * G x1 y1 * ∏ t, N (r t) (c t)) := by
    intro r
    rw [sum_tuples]
    refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [vinj_elim, vinj_elim, Fintype.prod_sum_type, Fin.prod_univ_two]
    simp [XA]
  rw [Finset.sum_congr rfl (fun r _ => key r), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y1 _
  unfold NN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem NN_Qm [Nonempty (Fin n)] (R C : Finset (Fin n)) :
    NN τ (Qm n) R C = ∑ j ∈ range (Fintype.card τ + 1),
      (Fintype.card τ).choose j
        • ((pairCount τ R C j : ℝ) * (-1 / (n : ℝ)) ^ (Fintype.card τ - j)) := by
  unfold NN
  rw [← sum_prod_delta_add R C (-1 / (n : ℝ))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  simp only [Qm, Matrix.one_apply]
  ring

theorem NN_Qm_nuQ [Nonempty (Fin n)] (R C : Finset (Fin n)) (hR : R.card = n - 2)
    (hC : C.card = n - 2) :
    NN τ (Qm n) R C = ((nuQ n (Fintype.card τ) (n - 2) (R ∩ C).card : ℚ) : ℝ) := by
  rw [NN_Qm]
  unfold nuQ pairCount
  rw [hR, hC]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [nsmul_eq_mul]
  ring

theorem card_compl_pair (x0 x1 : Fin n) (h : x0 ≠ x1) :
    (({x0, x1} : Finset (Fin n))ᶜ).card = n - 2 := by
  rw [Finset.card_compl, Finset.card_pair h, Fintype.card_fin]

theorem NN_card [Nonempty (Fin n)] (x0 x1 y0 y1 : Fin n) (hx : x0 ≠ x1) (hy : y0 ≠ y1) :
    NN τ (Qm n) {x0, x1}ᶜ {y0, y1}ᶜ = ((nuQ n (Fintype.card τ) (n - 2)
      (n - (({x0, x1} : Finset (Fin n)) ∪ {y0, y1}).card) : ℚ) : ℝ) := by
  rw [NN_Qm_nuQ _ _ (card_compl_pair x0 x1 hx) (card_compl_pair y0 y1 hy), ← Finset.compl_union,
    Finset.card_compl, Fintype.card_fin]

/-- The inner sum depends only on the overlap of the two pairs. -/
theorem NN_eq_W [Nonempty (Fin n)] (x0 x1 y0 y1 : Fin n) (hx : x0 ≠ x1) (hy : y0 ≠ y1) :
    NN τ (Qm n) {x0, x1}ᶜ {y0, y1}ᶜ
      = ((nuQ n (Fintype.card τ) (n - 2) (n - 4) : ℚ) : ℝ)
        + (((nuQ n (Fintype.card τ) (n - 2) (n - 3) : ℚ) : ℝ)
            - ((nuQ n (Fintype.card τ) (n - 2) (n - 4) : ℚ) : ℝ))
          * (dd x0 y0 + dd x0 y1 + dd x1 y0 + dd x1 y1)
        + (((nuQ n (Fintype.card τ) (n - 2) (n - 2) : ℚ) : ℝ)
            - 2 * ((nuQ n (Fintype.card τ) (n - 2) (n - 3) : ℚ) : ℝ)
            + ((nuQ n (Fintype.card τ) (n - 2) (n - 4) : ℚ) : ℝ))
          * (dd x0 y0 * dd x1 y1 + dd x0 y1 * dd x1 y0) := by
  rw [NN_card x0 x1 y0 y1 hx hy]
  unfold dd
  by_cases h00 : x0 = y0
  · subst h00
    by_cases h11 : x1 = y1
    · subst h11
      have hc : (({x0, x1} : Finset (Fin n)) ∪ {x0, x1}).card = 2 := by
        rw [Finset.union_self, Finset.card_pair hx]
      rw [hc, ifp rfl, ifp rfl, ifn hx, ifn (Ne.symm hx)]
      ring
    · have hc : (({x0, x1} : Finset (Fin n)) ∪ {x0, y1}).card = 3 := by
        have : (({x0, x1} : Finset (Fin n)) ∪ {x0, y1}) = {x0, x1, y1} := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [this]
        exact Finset.card_eq_three.mpr ⟨x0, x1, y1, hx, hy, h11, rfl⟩
      rw [hc, ifp rfl, ifn hy, ifn (Ne.symm hx), ifn h11]
      ring
  · by_cases h01 : x0 = y1
    · subst h01
      by_cases h10 : x1 = y0
      · subst h10
        have hc : (({x0, x1} : Finset (Fin n)) ∪ {x1, x0}).card = 2 := by
          rw [Finset.pair_comm x1 x0, Finset.union_self, Finset.card_pair hx]
        rw [hc, ifn hx, ifp rfl, ifp rfl, ifn (Ne.symm hx)]
        ring
      · have hc : (({x0, x1} : Finset (Fin n)) ∪ {y0, x0}).card = 3 := by
          have : (({x0, x1} : Finset (Fin n)) ∪ {y0, x0}) = {x0, x1, y0} := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [this]
          exact Finset.card_eq_three.mpr ⟨x0, x1, y0, hx, h00, h10, rfl⟩
        rw [hc, ifn h00, ifp rfl, ifn h10, ifn (Ne.symm hx)]
        ring
    · by_cases h10 : x1 = y0
      · subst h10
        have hc : (({x0, x1} : Finset (Fin n)) ∪ {x1, y1}).card = 3 := by
          have : (({x0, x1} : Finset (Fin n)) ∪ {x1, y1}) = {x0, x1, y1} := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [this]
          exact Finset.card_eq_three.mpr ⟨x0, x1, y1, hx, h01, hy, rfl⟩
        rw [hc, ifn h00, ifn h01, ifp rfl, ifn hy]
        ring
      · by_cases h11 : x1 = y1
        · subst h11
          have hc : (({x0, x1} : Finset (Fin n)) ∪ {y0, x1}).card = 3 := by
            have : (({x0, x1} : Finset (Fin n)) ∪ {y0, x1}) = {x0, x1, y0} := by
              ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [this]
            exact Finset.card_eq_three.mpr ⟨x0, x1, y0, hx, h00, h10, rfl⟩
          rw [hc, ifn h00, ifn h01, ifn h10, ifp rfl]
          ring
        · have hc : (({x0, x1} : Finset (Fin n)) ∪ {y0, y1}).card = 4 := by
            have : (({x0, x1} : Finset (Fin n)) ∪ {y0, y1}) = {x0, x1, y0, y1} := by
              ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [this]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hy]
            · simp [h10, h11]
            · simp [hx, h00, h01]
          rw [hc, ifn h00, ifn h01, ifn h10, ifn h11]
          ring

end Decomp

/-! ### The sums over the two pairs -/

section Sums
set_option linter.unusedSimpArgs false

theorem offd_eq (x y : Fin n) : offd x y = 1 - dd x y := by
  unfold offd dd; split_ifs <;> simp

theorem dsum_left (f : Fin n → ℝ) (x : Fin n) : ∑ y, dd x y * f y = f x := by
  simp [dd]

theorem O2 (H : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, offd a b * H a b = ∑ a, ∑ b, H a b - ∑ a, H a a := by
  simp only [offd_eq, sub_mul, one_mul, Finset.sum_sub_distrib, dsum_left]

theorem O4 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * F x0 x1 y0 y1
      = (∑ x0, ∑ x1, ∑ y0, ∑ y1, F x0 x1 y0 y1) - (∑ x, ∑ y0, ∑ y1, F x x y0 y1)
        - (∑ x0, ∑ x1, ∑ y, F x0 x1 y y) + ∑ x, ∑ y, F x x y y := by
  have h : ∀ x0 x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * F x0 x1 y0 y1
      = offd x0 x1 * (∑ y0, ∑ y1, F x0 x1 y0 y1 - ∑ y, F x0 x1 y y) := by
    intro x0 x1
    rw [← O2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    ring
  simp only [h]
  rw [O2]
  simp only [Finset.sum_sub_distrib]
  ring

variable (G : Matrix (Fin n) (Fin n) ℝ)

theorem Z2 (hcol : ∀ j, ∑ i, G i j = 0) : ∑ x, ∑ y, G x y * G y y = 0 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]

theorem Z3 (hcol : ∀ j, ∑ i, G i j = 0) : ∑ x, ∑ x1, ∑ y, G x y * G x1 y = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]

theorem S1 (hrow : ∀ i, ∑ j, G i j = 0) (hcol : ∀ j, ∑ i, G i j = 0) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * 1)
      = ∑ i, ∑ j, G i j ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hrow, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero]
  rw [Z3 G hcol]
  simp only [sq]
  ring

theorem S2 (hrow : ∀ i, ∑ j, G i j = 0) (hcol : ∀ j, ∑ i, G i j = 0) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x0 y0)
      = ∑ i, G i i ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hrow, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero]
  simp only [sq]
  ring

theorem S3' (hrow : ∀ i, ∑ j, G i j = 0) (hcol : ∀ j, ∑ i, G i j = 0) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x0 y1)
      = ∑ i, G i i ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hrow, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero]
  simp only [sq]
  ring

theorem S4 (hrow : ∀ i, ∑ j, G i j = 0) (hcol : ∀ j, ∑ i, G i j = 0) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x1 y0)
      = ∑ i, G i i ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hrow, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero]
  rw [Z2 G hcol]
  simp only [sq]
  ring

theorem S5 (hrow : ∀ i, ∑ j, G i j = 0) (hcol : ∀ j, ∑ i, G i j = 0) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x1 y1)
      = ∑ i, G i i ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hrow, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero]
  rw [Z2 G hcol]
  simp only [sq]
  ring

theorem S6 :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1
        * (G x0 y0 * G x1 y1 * (dd x0 y0 * dd x1 y1))
      = (∑ i, G i i) ^ 2 - ∑ i, G i i ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [sq]
  ring

theorem S7 (hsym : ∀ i j, G i j = G j i) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1
        * (G x0 y0 * G x1 y1 * (dd x0 y1 * dd x1 y0))
      = ∑ i, ∑ j, G i j ^ 2 - ∑ i, G i i ^ 2 := by
  rw [O4]
  simp only [dd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have : ∀ x y, G x y * G y x = G x y * G x y := fun x y => by rw [hsym y x]
  simp only [this, sq]
  ring

theorem star_sum (hsym : ∀ i j, G i j = G j i) (hrow : ∀ i, ∑ j, G i j = 0) (ν0 ν1 ν2 : ℝ) :
    ∑ x0, ∑ x1, ∑ y0, ∑ y1, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1)
        * (ν0 + (ν1 - ν0) * (dd x0 y0 + dd x0 y1 + dd x1 y0 + dd x1 y1)
          + (ν2 - 2 * ν1 + ν0) * (dd x0 y0 * dd x1 y1 + dd x0 y1 * dd x1 y0))
      = (ν2 - 2 * ν1 + 2 * ν0) * (∑ i, ∑ j, G i j ^ 2) + (8 * ν1 - 6 * ν0 - 2 * ν2) * (∑ i, G i i ^ 2)
        + (ν2 - 2 * ν1 + ν0) * (∑ i, G i i) ^ 2 := by
  have hcol : ∀ j, ∑ i, G i j = 0 := by
    intro j
    rw [← hrow j]
    exact Finset.sum_congr rfl fun i _ => hsym i j
  have e : ∀ x0 x1 y0 y1 : Fin n, offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1)
        * (ν0 + (ν1 - ν0) * (dd x0 y0 + dd x0 y1 + dd x1 y0 + dd x1 y1)
          + (ν2 - 2 * ν1 + ν0) * (dd x0 y0 * dd x1 y1 + dd x0 y1 * dd x1 y0))
      = ν0 * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * 1))
        + (ν1 - ν0) * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x0 y0))
        + (ν1 - ν0) * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x0 y1))
        + (ν1 - ν0) * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x1 y0))
        + (ν1 - ν0) * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * dd x1 y1))
        + (ν2 - 2 * ν1 + ν0)
          * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * (dd x0 y0 * dd x1 y1)))
        + (ν2 - 2 * ν1 + ν0)
          * (offd x0 x1 * offd y0 y1 * (G x0 y0 * G x1 y1 * (dd x0 y1 * dd x1 y0))) := by
    intro x0 x1 y0 y1
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [S1 G hrow hcol, S2 G hrow hcol, S3' G hrow hcol, S4 G hrow hcol, S5 G hrow hcol, S6 G,
    S7 G hsym]
  ring

end Sums

/-- The identity (★). -/
theorem star {τ : Type*} [Fintype τ] [DecidableEq τ] [Nonempty (Fin n)]
    (G : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, G i j = G j i)
    (hrow : ∀ i, ∑ j, G i j = 0) :
    bil (XA G (Qm n) : Fin 2 ⊕ τ → _)
      = (((nuQ n (Fintype.card τ) (n - 2) (n - 2) : ℚ) : ℝ)
            - 2 * ((nuQ n (Fintype.card τ) (n - 2) (n - 3) : ℚ) : ℝ)
            + 2 * ((nuQ n (Fintype.card τ) (n - 2) (n - 4) : ℚ) : ℝ)) * (∑ i, ∑ j, G i j ^ 2)
        + (8 * ((nuQ n (Fintype.card τ) (n - 2) (n - 3) : ℚ) : ℝ)
            - 6 * ((nuQ n (Fintype.card τ) (n - 2) (n - 4) : ℚ) : ℝ)
            - 2 * ((nuQ n (Fintype.card τ) (n - 2) (n - 2) : ℚ) : ℝ)) * (∑ i, G i i ^ 2)
        + (((nuQ n (Fintype.card τ) (n - 2) (n - 2) : ℚ) : ℝ)
            - 2 * ((nuQ n (Fintype.card τ) (n - 2) (n - 3) : ℚ) : ℝ)
            + ((nuQ n (Fintype.card τ) (n - 2) (n - 4) : ℚ) : ℝ)) * (∑ i, G i i) ^ 2 := by
  rw [bil_XA_eq, ← star_sum G hsym hrow]
  refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x1 _ =>
    Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun y1 _ => ?_
  by_cases hx : x0 = x1
  · simp [offd, hx]
  · by_cases hy : y0 = y1
    · simp [offd, hy]
    · rw [NN_eq_W x0 x1 y0 y1 hx hy]

end Tail
end Minc24
