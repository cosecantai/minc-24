/-
Proposition 8.1 (Split), Step A: splitting the tuple sum of `B` of order `i + j` according to
the first `i` and the last `j` slots, and rewriting it as a quadratic form
`∑ M x y * Z_i x x' * M x' y' * Z_j y y'` in the symmetrised tensor powers `Z_a = Zs B a`.
-/
import Minc24.Structural.Split.Hsym
import Minc24.Tail.Kron

open Finset Matrix

namespace Minc24.Structural.Split

variable {n : ℕ}

theorem four_sum {α β : Type*} [Fintype α] [Fintype β] (c : ℝ) (a : α → α → ℝ)
    (b : β → β → ℝ) :
    c * (∑ x, ∑ x', a x x') * (∑ y, ∑ y', b y y')
      = ∑ x, ∑ x', ∑ y, ∑ y', c * a x x' * b y y' := by
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

theorem rearr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (P : α → γ → ℝ)
    (Q : β → γ → ℝ) (D : γ → γ → ℝ) (Z₁ : α → α → ℝ) (Z₂ : β → β → ℝ) :
    ∑ T, ∑ S, ∑ T', ∑ S', D T S * D T' S' * (∑ x, ∑ x', P x S * Z₁ x x' * P x' S')
        * (∑ y, ∑ y', Q y T * Z₂ y y' * Q y' T')
      = ∑ x, ∑ x', ∑ y, ∑ y', (∑ T, ∑ S, Q y T * (D T S * P x S)) * Z₁ x x'
        * (∑ T, ∑ S, Q y' T * (D T S * P x' S)) * Z₂ y y' := by
  set F : (α × α) × (β × β) → (γ × γ) × (γ × γ) → ℝ := fun p q =>
    D q.1.1 q.1.2 * D q.2.1 q.2.2 * (P p.1.1 q.1.2 * Z₁ p.1.1 p.1.2 * P p.1.2 q.2.2)
      * (Q p.2.1 q.1.1 * Z₂ p.2.1 p.2.2 * Q p.2.2 q.2.1) with hF
  have hL : ∑ T, ∑ S, ∑ T', ∑ S', D T S * D T' S' * (∑ x, ∑ x', P x S * Z₁ x x' * P x' S')
        * (∑ y, ∑ y', Q y T * Z₂ y y' * Q y' T') = ∑ q, ∑ p, F p q := by
    simp only [Fintype.sum_prod_type, hF]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun T' _ => Finset.sum_congr rfl fun S' _ => ?_
    rw [four_sum]
  have hR : ∑ x, ∑ x', ∑ y, ∑ y', (∑ T, ∑ S, Q y T * (D T S * P x S)) * Z₁ x x'
        * (∑ T, ∑ S, Q y' T * (D T S * P x' S)) * Z₂ y y' = ∑ p, ∑ q, F p q := by
    simp only [Fintype.sum_prod_type, hF]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    have e : (∑ T, ∑ S, Q y T * (D T S * P x S)) * Z₁ x x'
        * (∑ T, ∑ S, Q y' T * (D T S * P x' S)) * Z₂ y y'
        = (Z₁ x x' * Z₂ y y') * (∑ T, ∑ S, Q y T * (D T S * P x S))
          * (∑ T, ∑ S, Q y' T * (D T S * P x' S)) := by ring
    rw [e, four_sum]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun T' _ => Finset.sum_congr rfl fun S' _ => ?_
    ring
  rw [hL, hR, Finset.sum_comm]

theorem sum_ordE_mul {a : ℕ} (u : Fin a → Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ S, f S * ordE a u S = if Function.Injective u then f (univ.image u) else 0 := by
  by_cases hu : Function.Injective u
  · rw [ifp hu, Finset.sum_eq_single (univ.image u)]
    · simp [ordE, hu]
    · intro S _ hS
      simp [ordE, hu, Ne.symm hS]
    · simp
  · rw [ifn hu]
    apply Finset.sum_eq_zero
    intro S _
    simp [ordE, hu]

theorem inj_append {i j : ℕ} (u : Fin i → Fin n) (v : Fin j → Fin n) :
    ∑ T, ∑ S, ordE j v T * (DJ T S * ordE i u S)
      = Tail.vinj (Fin.append u v) := by
  have h1 : ∀ T, ∑ S, ordE j v T * (DJ T S * ordE i u S)
      = (if Function.Injective u then DJ T (univ.image u) else 0) * ordE j v T := by
    intro T
    rw [← Finset.mul_sum, sum_ordE_mul, mul_comm]
  simp only [h1]
  rw [sum_ordE_mul, Tail.vinj]
  simp only [Fin.append_injective_iff, DJ]
  have hd : Disjoint (univ.image u) (univ.image v) ↔ ∀ a b, u a ≠ v b := by
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h a b hab
      exact h ⟨a, rfl⟩ ⟨b, hab.symm⟩
    · rintro h _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact h a b hb.symm
  by_cases hu : Function.Injective u <;> by_cases hv : Function.Injective v <;>
    by_cases hd' : ∀ a b, u a ≠ v b <;> simp [hu, hv, hd, hd']

theorem perE_eq (A : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) (S S' : Finset (Fin n)) :
    perE A a S S' = ∑ u : Fin a → Fin n, ∑ v : Fin a → Fin n,
      ordE a u S * (∏ s, A (u s) (v s)) * ordE a v S' := by
  unfold perE
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Step A + factorisation: the tuple sum as a quadratic form in the symmetrised powers. -/
theorem tupleSum_eq_quad (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0)
    (hcol : ∀ j, ∑ i, B i j = 0) (i j : ℕ) :
    tupleSum (i + j) B = ∑ x, ∑ x', ∑ y, ∑ y',
      Mmat i j x y * Zs B i x x' * Mmat i j x' y' * Zs B j y y' := by
  have h0 : tupleSum (i + j) B
      = ∑ u : Fin i → Fin n, ∑ v : Fin j → Fin n, ∑ u' : Fin i → Fin n, ∑ v' : Fin j → Fin n,
        Tail.vinj (Fin.append u v) * Tail.vinj (Fin.append u' v')
          * ∏ s, B (Fin.append u v s) (Fin.append u' v' s) := by
    rw [Tail.tupleSum_eq_bil (Equiv.refl (Fin (i + j))) B, Tail.bil_expand,
      ← Equiv.sum_comp (Fin.appendEquiv i j), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp (Fin.appendEquiv i j), Fintype.sum_prod_type]
    rfl
  have h1 : tupleSum (i + j) B
      = ∑ u : Fin i → Fin n, ∑ u' : Fin i → Fin n, ∑ v : Fin j → Fin n, ∑ v' : Fin j → Fin n,
        (∑ T, ∑ S, ordE j v T * (DJ T S * ordE i u S)) * (∏ s, B (u s) (u' s))
          * (∑ T, ∑ S, ordE j v' T * (DJ T S * ordE i u' S)) * (∏ s, B (v s) (v' s)) := by
    rw [h0]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun v' _ => ?_
    rw [inj_append, inj_append, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  have r1 := rearr (fun (u : Fin i → Fin n) S => ordE i u S) (fun (v : Fin j → Fin n) T => ordE j v T)
    (fun T S => DJ T S) (fun u u' => ∏ s, B (u s) (u' s)) (fun v v' => ∏ s, B (v s) (v' s))
  have r2 := rearr (fun (x : Fin i → Fin n) S => Yh i x S) (fun (y : Fin j → Fin n) T => Yh j y T)
    (fun T S => DJ T S) (fun x x' => Zs B i x x') (fun y y' => Zs B j y y')
  rw [h1]
  refine r1.symm.trans (Eq.trans ?_ r2)
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun T' _ => Finset.sum_congr rfl fun S' _ => ?_
  rw [← perE_eq, ← perE_eq, Zs_factor B hrow hcol, Zs_factor B hrow hcol]

end Minc24.Structural.Split
