/-
Steps 2 and 3 of the proof of Proposition 8.1: the symmetrised tensor power `Zs B a` of `B`
(the matrix of `W^{⊗a}` restricted to the symmetric tensors), the factorisation
`a! per B[S,S'] = y_Sᵀ (Zs B a) y_{S'}` and the Frobenius norm of `Zs B a`.
-/
import Minc24.Structural.Split.OpNorm

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

open Tail (Qm Qm_transpose Qm_mul_Qm Qm_mul mul_Qm)

variable {n : ℕ}

theorem sum_comp_perm {a : ℕ} (π : Equiv.Perm (Fin a)) (f : (Fin a → Fin n) → ℝ) :
    ∑ y : Fin a → Fin n, f (fun s => y (π s)) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl (Fin n))) f

theorem ordE_comp_perm (a : ℕ) (π : Equiv.Perm (Fin a)) (v : Fin a → Fin n)
    (S : Finset (Fin n)) : ordE a (fun s => v (π s)) S = ordE a v S := by
  have h1 : Function.Injective (fun s => v (π s)) ↔ Function.Injective v :=
    Equiv.injective_comp π v
  have h2 : univ.image (fun s => v (π s)) = univ.image v := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨π s, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨π.symm s, by simp⟩
  unfold ordE
  by_cases h : Function.Injective v ∧ univ.image v = S
  · rw [ifp h, ifp ⟨h1.mpr h.1, h2.trans h.2⟩]
  · rw [ifn h, ifn (fun h' => h ⟨h1.mp h'.1, h2.symm.trans h'.2⟩)]

/-- The symmetrised tensor power: `Zs B a x y = (1/a!) ∑_π ∏_s B(x_s, y_{π s})`. -/
noncomputable def Zs (B : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) :
    Matrix (Fin a → Fin n) (Fin a → Fin n) ℝ :=
  fun x y => (1 / (a.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin a), ∏ s, B (x s) (y (π s))

theorem twist_left (B : Matrix (Fin n) (Fin n) ℝ) (hcol : ∀ j, ∑ i, B i j = 0) (a : ℕ)
    (w : Fin a → Fin n) (S : Finset (Fin n)) :
    ∑ x : Fin a → Fin n, Yh a x S * ∏ s, B (x s) (w s)
      = ∑ u : Fin a → Fin n, ordE a u S * ∏ s, B (u s) (w s) := by
  unfold Yh
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∀ x : Fin a → Fin n, (∏ s, Qm n (x s) (u s)) * ordE a u S * ∏ s, B (x s) (w s)
      = ordE a u S * ((∏ s, (Qm n)ᵀ (u s) (x s)) * ∏ s, B (x s) (w s)) := by
    intro x; simp only [Matrix.transpose_apply]; ring
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, sum_prod_mul_prod, Qm_transpose,
    Qm_mul B hcol]

theorem twist_right (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0) (a : ℕ)
    (π : Equiv.Perm (Fin a)) (u : Fin a → Fin n) (S' : Finset (Fin n)) :
    ∑ y : Fin a → Fin n, (∏ s, B (u s) (y (π s))) * Yh a y S'
      = ∑ v : Fin a → Fin n, ordE a v S' * ∏ s, B (u s) (v s) := by
  unfold Yh
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ v : Fin a → Fin n,
      ∑ y : Fin a → Fin n, (∏ s, B (u s) (y (π s))) * ((∏ s, Qm n (y s) (v s)) * ordE a v S')
        = ordE a v S' * ∏ s, B (u s) (v (π s)) := by
    intro v
    have h2 : ∀ y : Fin a → Fin n,
        (∏ s, B (u s) (y (π s))) * ((∏ s, Qm n (y s) (v s)) * ordE a v S')
          = ordE a v S' * ((∏ s, B (u s) (y (π s))) * ∏ s, Qm n (y (π s)) (v (π s))) := by
      intro y
      rw [Equiv.prod_comp π (fun s => Qm n (y s) (v s))]
      ring
    rw [Finset.sum_congr rfl fun y _ => h2 y, ← Finset.mul_sum,
      sum_comp_perm π (fun y => (∏ s, B (u s) (y s)) * ∏ s, Qm n (y s) (v (π s))),
      sum_prod_mul_prod, mul_Qm B hrow]
  rw [Finset.sum_congr rfl fun v _ => h1 v]
  have h3 : ∀ v : Fin a → Fin n, ordE a v S' * ∏ s, B (u s) (v (π s))
      = ordE a (fun s => v (π s)) S' * ∏ s, B (u s) (v (π s)) := by
    intro v; rw [ordE_comp_perm]
  rw [Finset.sum_congr rfl fun v _ => h3 v,
    sum_comp_perm π (fun v => ordE a v S' * ∏ s, B (u s) (v s))]

theorem twist (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0)
    (hcol : ∀ j, ∑ i, B i j = 0) (a : ℕ) (π : Equiv.Perm (Fin a)) (S S' : Finset (Fin n)) :
    ∑ x : Fin a → Fin n, ∑ y : Fin a → Fin n,
        Yh a x S * (∏ s, B (x s) (y (π s))) * Yh a y S' = perE B a S S' := by
  rw [Finset.sum_comm]
  have h1 : ∀ y : Fin a → Fin n,
      ∑ x : Fin a → Fin n, Yh a x S * (∏ s, B (x s) (y (π s))) * Yh a y S'
        = ∑ u : Fin a → Fin n, ordE a u S * ((∏ s, B (u s) (y (π s))) * Yh a y S') := by
    intro y
    rw [← Finset.sum_mul, twist_left B hcol a (fun s => y (π s)) S, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  unfold perE
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, twist_right B hrow a π u S', Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Step 2: `a! per B[S,S'] = y_Sᵀ (Zs B a) y_{S'}` for a matrix `B` with zero line sums. -/
theorem Zs_factor (B : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i, ∑ j, B i j = 0)
    (hcol : ∀ j, ∑ i, B i j = 0) (a : ℕ) (S S' : Finset (Fin n)) :
    ∑ x : Fin a → Fin n, ∑ y : Fin a → Fin n, Yh a x S * Zs B a x y * Yh a y S'
      = perE B a S S' := by
  have h1 : ∀ (x y : Fin a → Fin n), Yh a x S * Zs B a x y * Yh a y S'
      = (1 / (a.factorial : ℝ)) * ∑ π : Equiv.Perm (Fin a),
          Yh a x S * (∏ s, B (x s) (y (π s))) * Yh a y S' := by
    intro x y
    rw [Zs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun π _ => by ring
  simp only [h1]
  simp only [← Finset.mul_sum]
  have h2 : ∑ x : Fin a → Fin n, ∑ y : Fin a → Fin n, ∑ π : Equiv.Perm (Fin a),
        Yh a x S * (∏ s, B (x s) (y (π s))) * Yh a y S'
      = ∑ π : Equiv.Perm (Fin a), perE B a S S' := by
    have e1 : ∀ x : Fin a → Fin n, ∑ y : Fin a → Fin n, ∑ π : Equiv.Perm (Fin a),
          Yh a x S * (∏ s, B (x s) (y (π s))) * Yh a y S'
        = ∑ π : Equiv.Perm (Fin a), ∑ y : Fin a → Fin n,
          Yh a x S * (∏ s, B (x s) (y (π s))) * Yh a y S' := fun x => Finset.sum_comm
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ => twist B hrow hcol a π S S'
  rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `Θ_a(G) = ∑_ρ ∑_y ∏_s G(y_s, y_{ρ s}) = a! tr(Sym^a G)`. -/
def Theta (G : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) : ℝ :=
  ∑ ρ : Equiv.Perm (Fin a), ∑ y : Fin a → Fin n, ∏ s, G (y s) (y (ρ s))

/-- Step 3: `‖Zs B a‖_F² = Θ_a(BᵀB)/a!`. -/
theorem frob2_Zs (B : Matrix (Fin n) (Fin n) ℝ) (a : ℕ) :
    frob2 (Zs B a) = (1 / (a.factorial : ℝ)) * Theta (Bᵀ * B) a := by
  have hfac : (a.factorial : ℝ) ≠ 0 := by positivity
  have h1 : frob2 (Zs B a)
      = (1 / (a.factorial : ℝ)) ^ 2 * ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin a),
          ∑ y : Fin a → Fin n, ∑ x : Fin a → Fin n,
            (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s)) := by
    have e0 : ∀ x y : Fin a → Fin n, Zs B a x y ^ 2
        = (1 / (a.factorial : ℝ)) ^ 2 * ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin a),
            (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s)) := by
      intro x y
      rw [Zs, mul_pow, sq (∑ π : Equiv.Perm (Fin a), ∏ s, B (x s) (y (π s))),
        Finset.sum_mul_sum]
    unfold frob2
    simp only [e0]
    have e1 : ∀ (g : (Fin a → Fin n) → (Fin a → Fin n) → ℝ) (c : ℝ),
        ∑ x, ∑ y, c * g x y = c * ∑ x, ∑ y, g x y := by
      intro g c; simp only [Finset.mul_sum]
    rw [e1]
    congr 1
    rw [Finset.sum_comm]
    have : ∀ y : Fin a → Fin n, ∑ x : Fin a → Fin n, ∑ π : Equiv.Perm (Fin a),
          ∑ σ : Equiv.Perm (Fin a), (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s))
        = ∑ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin a), ∑ x : Fin a → Fin n,
            (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s)) := by
      intro y
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
  have h2 : ∀ π σ : Equiv.Perm (Fin a), ∑ y : Fin a → Fin n, ∑ x : Fin a → Fin n,
        (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s))
      = ∑ y : Fin a → Fin n, ∏ s, (Bᵀ * B) (y s) (y ((π⁻¹ * σ) s)) := by
    intro π σ
    have h3 : ∀ y : Fin a → Fin n, ∑ x : Fin a → Fin n,
          (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s))
        = ∏ s, (Bᵀ * B) (y (π s)) (y (π ((π⁻¹ * σ) s))) := by
      intro y
      have := sum_prod_mul_prod Bᵀ B (fun s => y (π s)) (fun s => y (σ s))
      simp only [Matrix.transpose_apply] at this
      rw [this]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp
    rw [Finset.sum_congr rfl fun y _ => h3 y,
      sum_comp_perm π (fun y => ∏ s, (Bᵀ * B) (y s) (y ((π⁻¹ * σ) s)))]
  have h4 : ∀ π : Equiv.Perm (Fin a), ∑ σ : Equiv.Perm (Fin a), ∑ y : Fin a → Fin n,
        ∑ x : Fin a → Fin n, (∏ s, B (x s) (y (π s))) * ∏ s, B (x s) (y (σ s))
      = Theta (Bᵀ * B) a := by
    intro π
    rw [Finset.sum_congr rfl fun σ _ => h2 π σ]
    exact Equiv.sum_comp (Equiv.mulLeft π⁻¹)
      (fun ρ => ∑ y : Fin a → Fin n, ∏ s, (Bᵀ * B) (y s) (y (ρ s)))
  rw [h1, Finset.sum_congr rfl fun π _ => h4 π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Split
end Structural
end Minc24
