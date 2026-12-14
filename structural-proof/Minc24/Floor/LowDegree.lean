/-
Section 5 of the paper, part (E2): the tuple sums `k! σ_k(B)` of degree `k ≤ 4` for a real
matrix with zero row sums and zero column sums (Lemma 5.2).
-/
import Minc24.Defs
open Finset Matrix
set_option linter.unusedSectionVars false
namespace Minc24
namespace Floor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Peeling the index `0` off a sum over injective tuples. -/
theorem sum_embedding_succ (k : ℕ) (G : (Fin k ↪ ι) → ι → ℝ) :
    ∑ e : Fin (k+1) ↪ ι, G ((Equiv.embeddingFinSucc k ι e).1) (e 0)
      = ∑ e' : Fin k ↪ ι, (∑ a, G e' a - ∑ t, G e' (e' t)) := by
  classical
  rw [Fintype.sum_equiv (Equiv.embeddingFinSucc k ι)
    (fun e => G ((Equiv.embeddingFinSucc k ι e).1) (e 0))
    (fun p => G p.1 p.2.1) (fun e => rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have h1 := Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ Set.range e') (fun a => G e' a)
  have h2 : ∑ t, G e' (e' t) = ∑ a : {a // a ∈ Set.range e'}, G e' a :=
    Fintype.sum_equiv (Equiv.ofInjective e' e'.injective) _ _ (fun t => rfl)
  rw [h2, eq_sub_iff_add_eq', ← h1]
  congr 1
  convert rfl

theorem inj1 (x : ι → ℝ) : ∑ e : Fin 1 ↪ ι, x (e 0) = ∑ a, x a := by
  have := sum_embedding_succ 0 (fun (_ : Fin 0 ↪ ι) a => x a)
  simpa using this

theorem inj2 (x y : ι → ℝ) :
    ∑ e : Fin 2 ↪ ι, x (e 0) * y (e 1) = (∑ a, x a) * (∑ a, y a) - ∑ a, x a * y a := by
  have := sum_embedding_succ 1 (fun (e' : Fin 1 ↪ ι) a => x a * y (e' 0))
  have h2 := inj1 (fun b => (∑ a, x a) * y b - x b * y b)
  simp only [Fin.sum_univ_one, ← Finset.sum_mul] at this
  rw [h2] at this
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
  exact this

theorem inj3 (x y z : ι → ℝ) :
    ∑ e : Fin 3 ↪ ι, x (e 0) * y (e 1) * z (e 2) =
      (∑ a, x a) * (∑ a, y a) * (∑ a, z a) - (∑ a, x a) * (∑ a, y a * z a)
        - (∑ a, x a * y a) * (∑ a, z a) - (∑ a, y a) * (∑ a, x a * z a)
        + 2 * ∑ a, x a * y a * z a := by
  have h0 := sum_embedding_succ 2 (fun (e' : Fin 2 ↪ ι) a => x a * y (e' 0) * z (e' 1))
  have h1 := inj2 y z
  have h2 := inj2 (fun a => x a * y a) z
  have h3 := inj2 y (fun a => x a * z a)
  have e4 : ∑ a, y a * (x a * z a) = ∑ a, x a * y a * z a :=
    Finset.sum_congr rfl fun a _ => by ring
  calc ∑ e : Fin 3 ↪ ι, x (e 0) * y (e 1) * z (e 2)
      = ∑ e' : Fin 2 ↪ ι, ((∑ a, x a) * (y (e' 0) * z (e' 1)) - (x (e' 0) * y (e' 0)) * z (e' 1)
        - y (e' 0) * (x (e' 1) * z (e' 1))) := by
        refine h0.trans (Finset.sum_congr rfl fun e' _ => ?_)
        have : ∑ a, x a * y (e' 0) * z (e' 1) = (∑ a, x a) * (y (e' 0) * z (e' 1)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, Fin.sum_univ_two]; ring
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, e4]
        ring

theorem inj4 (x y z w : ι → ℝ) (hx : ∑ a, x a = 0) (hy : ∑ a, y a = 0) (hz : ∑ a, z a = 0)
    (hw : ∑ a, w a = 0) :
    ∑ e : Fin 4 ↪ ι, x (e 0) * y (e 1) * z (e 2) * w (e 3) =
      (∑ a, x a * y a) * (∑ a, z a * w a) + (∑ a, x a * z a) * (∑ a, y a * w a)
        + (∑ a, x a * w a) * (∑ a, y a * z a) - 6 * ∑ a, x a * y a * z a * w a := by
  have h0 := sum_embedding_succ 3 (fun (e' : Fin 3 ↪ ι) a => x a * y (e' 0) * z (e' 1) * w (e' 2))
  have h1 := inj3 (fun a => x a * y a) z w
  have h2 := inj3 y (fun a => x a * z a) w
  have h3 := inj3 y z (fun a => x a * w a)
  simp only [hy, hz, hw, zero_mul, mul_zero, sub_zero, zero_sub] at h1 h2 h3
  have e1 : ∑ a, y a * (x a * z a) * w a = ∑ a, x a * y a * z a * w a :=
    Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a, y a * z a * (x a * w a) = ∑ a, x a * y a * z a * w a :=
    Finset.sum_congr rfl fun a _ => by ring
  calc ∑ e : Fin 4 ↪ ι, x (e 0) * y (e 1) * z (e 2) * w (e 3)
      = ∑ e' : Fin 3 ↪ ι, (- ((x (e' 0) * y (e' 0)) * z (e' 1) * w (e' 2))
        - y (e' 0) * (x (e' 1) * z (e' 1)) * w (e' 2)
        - y (e' 0) * z (e' 1) * (x (e' 2) * w (e' 2))) := by
        refine h0.trans (Finset.sum_congr rfl fun e' _ => ?_)
        have : ∑ a, x a * y (e' 0) * z (e' 1) * w (e' 2) = 0 := by
          simp only [← Finset.sum_mul, hx, zero_mul]
        rw [this, Fin.sum_univ_three]; ring
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1, h2, h3, e1, e2]
        ring

/-! ### Low-degree tuple sums of a matrix with zero line sums -/

theorem tupleSum_zero (M : Matrix ι κ ℝ) : tupleSum 0 M = 1 := by
  simp [tupleSum]

theorem tupleSum_one (M : Matrix ι κ ℝ) (hrow : ∀ i, ∑ j, M i j = 0) : tupleSum 1 M = 0 := by
  simp only [tupleSum, Fin.prod_univ_one]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [inj1 (M (i 0))]
  exact hrow _

theorem tupleSum_two (M : Matrix ι κ ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hcol : ∀ j, ∑ i, M i j = 0) : tupleSum 2 M = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [tupleSum, Fin.prod_univ_two]
  calc ∑ i : Fin 2 ↪ ι, ∑ j : Fin 2 ↪ κ, M (i 0) (j 0) * M (i 1) (j 1)
      = ∑ i : Fin 2 ↪ ι, -∑ b, M (i 0) b * M (i 1) b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inj2 (M (i 0)) (M (i 1)), hrow, zero_mul, zero_sub]
    _ = -∑ b, ∑ i : Fin 2 ↪ ι, M (i 0) b * M (i 1) b := by
        rw [Finset.sum_neg_distrib, Finset.sum_comm]
    _ = -∑ b, -∑ a, M a b * M a b := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inj2 (fun a => M a b) (fun a => M a b), hcol, zero_mul, zero_sub]
    _ = ∑ i, ∑ j, M i j ^ 2 := by
        rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
        simp only [sq]

theorem tupleSum_three (M : Matrix ι κ ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hcol : ∀ j, ∑ i, M i j = 0) : tupleSum 3 M = 4 * ∑ i, ∑ j, M i j ^ 3 := by
  simp only [tupleSum, Fin.prod_univ_three]
  calc ∑ i : Fin 3 ↪ ι, ∑ j : Fin 3 ↪ κ, M (i 0) (j 0) * M (i 1) (j 1) * M (i 2) (j 2)
      = ∑ i : Fin 3 ↪ ι, 2 * ∑ b, M (i 0) b * M (i 1) b * M (i 2) b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inj3 (M (i 0)) (M (i 1)) (M (i 2))]
        simp only [hrow, zero_mul, mul_zero, sub_zero, zero_add]
    _ = 2 * ∑ b, ∑ i : Fin 3 ↪ ι, M (i 0) b * M (i 1) b * M (i 2) b := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = 2 * ∑ b, 2 * ∑ a, M a b * M a b * M a b := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inj3 (fun a => M a b) (fun a => M a b) (fun a => M a b)]
        simp only [hcol, zero_mul, mul_zero, sub_zero, zero_add]
    _ = 4 * ∑ i, ∑ j, M i j ^ 3 := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc]
        norm_num
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Gram matrix of the columns. -/
def gram (M : Matrix ι κ ℝ) (b b' : κ) : ℝ := ∑ a, M a b * M a b'

theorem gram_comm (M : Matrix ι κ ℝ) (b b' : κ) : gram M b b' = gram M b' b :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gram_self (M : Matrix ι κ ℝ) (b : κ) : gram M b b = ∑ a, M a b ^ 2 :=
  Finset.sum_congr rfl fun _ _ => (sq _).symm

theorem inj4_col (M : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, M i j = 0) (b1 b2 b3 b4 : κ) :
    ∑ i : Fin 4 ↪ ι, M (i 0) b1 * M (i 1) b2 * M (i 2) b3 * M (i 3) b4 =
      gram M b1 b2 * gram M b3 b4 + gram M b1 b3 * gram M b2 b4 + gram M b1 b4 * gram M b2 b3
        - 6 * ∑ a, M a b1 * M a b2 * M a b3 * M a b4 :=
  inj4 (fun a => M a b1) (fun a => M a b2) (fun a => M a b3) (fun a => M a b4)
    (hcol _) (hcol _) (hcol _) (hcol _)

theorem pieceA (M : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, M i j = 0) :
    ∑ i : Fin 4 ↪ ι, ∑ b, M (i 0) b * M (i 1) b * M (i 2) b * M (i 3) b
      = ∑ b, (3 * gram M b b ^ 2 - 6 * ∑ a, M a b ^ 4) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inj4_col M hcol b b b b]
  have : ∑ a, M a b * M a b * M a b * M a b = ∑ a, M a b ^ 4 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [this]; ring

theorem pieceB_gen (f g : (Fin 4 ↪ ι) → κ → ℝ) (r : κ → κ → ℝ)
    (h : ∀ b b', ∑ i, f i b * g i b' = r b b') :
    ∑ i, (∑ b, f i b) * (∑ b', g i b') = ∑ b, ∑ b', r b b' := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b' _ => h b b'

/-- common value of the three mixed terms -/
def mixed (M : Matrix ι κ ℝ) (b b' : κ) : ℝ :=
  gram M b b * gram M b' b' + 2 * gram M b b' ^ 2 - 6 * ∑ a, M a b ^ 2 * M a b' ^ 2

theorem pieceB1 (M : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, M i j = 0) :
    ∑ i : Fin 4 ↪ ι, gram Mᵀ (i 0) (i 1) * gram Mᵀ (i 2) (i 3) = ∑ b, ∑ b', mixed M b b' := by
  refine pieceB_gen (fun i b => M (i 0) b * M (i 1) b) (fun i b => M (i 2) b * M (i 3) b) _
    fun b b' => ?_
  have h1 : ∑ i : Fin 4 ↪ ι, M (i 0) b * M (i 1) b * (M (i 2) b' * M (i 3) b')
      = ∑ i : Fin 4 ↪ ι, M (i 0) b * M (i 1) b * M (i 2) b' * M (i 3) b' :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ a, M a b * M a b * M a b' * M a b' = ∑ a, M a b ^ 2 * M a b' ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [h1, inj4_col M hcol, h2, mixed]; ring

theorem pieceB2 (M : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, M i j = 0) :
    ∑ i : Fin 4 ↪ ι, gram Mᵀ (i 0) (i 2) * gram Mᵀ (i 1) (i 3) = ∑ b, ∑ b', mixed M b b' := by
  refine pieceB_gen (fun i b => M (i 0) b * M (i 2) b) (fun i b => M (i 1) b * M (i 3) b) _
    fun b b' => ?_
  have h1 : ∑ i : Fin 4 ↪ ι, M (i 0) b * M (i 2) b * (M (i 1) b' * M (i 3) b')
      = ∑ i : Fin 4 ↪ ι, M (i 0) b * M (i 1) b' * M (i 2) b * M (i 3) b' :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ a, M a b * M a b' * M a b * M a b' = ∑ a, M a b ^ 2 * M a b' ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [h1, inj4_col M hcol, h2, mixed, gram_comm M b' b]; ring

theorem pieceB3 (M : Matrix ι κ ℝ) (hcol : ∀ j, ∑ i, M i j = 0) :
    ∑ i : Fin 4 ↪ ι, gram Mᵀ (i 0) (i 3) * gram Mᵀ (i 1) (i 2) = ∑ b, ∑ b', mixed M b b' := by
  refine pieceB_gen (fun i b => M (i 0) b * M (i 3) b) (fun i b => M (i 1) b * M (i 2) b) _
    fun b b' => ?_
  have h1 : ∑ i : Fin 4 ↪ ι, M (i 0) b * M (i 3) b * (M (i 1) b' * M (i 2) b')
      = ∑ i : Fin 4 ↪ ι, M (i 0) b * M (i 1) b' * M (i 2) b' * M (i 3) b :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ a, M a b * M a b' * M a b' * M a b = ∑ a, M a b ^ 2 * M a b' ^ 2 :=
    Finset.sum_congr rfl fun a _ => by ring
  rw [h1, inj4_col M hcol, h2, mixed, gram_comm M b' b]; ring

theorem sum_mixed (M : Matrix ι κ ℝ) :
    ∑ b, ∑ b', mixed M b b' = (∑ i, ∑ j, M i j ^ 2) ^ 2
      + 2 * ∑ j, ∑ j', (∑ i, M i j * M i j') ^ 2 - 6 * ∑ i, (∑ j, M i j ^ 2) ^ 2 := by
  simp only [mixed, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ b, ∑ b', gram M b b * gram M b' b' = (∑ i, ∑ j, M i j ^ 2) ^ 2 := by
    rw [← Finset.sum_mul_sum, ← sq, Finset.sum_comm]
    simp only [gram_self]
  have h2 : ∑ b, ∑ b', ∑ a, M a b ^ 2 * M a b' ^ 2 = ∑ i, (∑ j, M i j ^ 2) ^ 2 := by
    have e : ∀ i, (∑ j, M i j ^ 2) ^ 2 = ∑ j, ∑ j', M i j ^ 2 * M i j' ^ 2 := fun i => by
      rw [sq, Finset.sum_mul_sum]
    simp only [e]
    exact (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm
  rw [h1]
  simp only [← Finset.mul_sum]
  rw [h2]
  rfl

theorem tupleSum_four (M : Matrix ι κ ℝ) (hrow : ∀ i, ∑ j, M i j = 0)
    (hcol : ∀ j, ∑ i, M i j = 0) :
    tupleSum 4 M = 36 * ∑ i, ∑ j, M i j ^ 4
      - 18 * (∑ i, (∑ j, M i j ^ 2) ^ 2 + ∑ j, (∑ i, M i j ^ 2) ^ 2)
      + 3 * (∑ i, ∑ j, M i j ^ 2) ^ 2 + 6 * ∑ j, ∑ j', (∑ i, M i j * M i j') ^ 2 := by
  simp only [tupleSum, Fin.prod_univ_four]
  have step : ∀ i : Fin 4 ↪ ι, ∑ j : Fin 4 ↪ κ, M (i 0) (j 0) * M (i 1) (j 1) * M (i 2) (j 2)
      * M (i 3) (j 3) = gram Mᵀ (i 0) (i 1) * gram Mᵀ (i 2) (i 3)
        + gram Mᵀ (i 0) (i 2) * gram Mᵀ (i 1) (i 3) + gram Mᵀ (i 0) (i 3) * gram Mᵀ (i 1) (i 2)
        - 6 * ∑ b, M (i 0) b * M (i 1) b * M (i 2) b * M (i 3) b := fun i =>
    inj4 (M (i 0)) (M (i 1)) (M (i 2)) (M (i 3)) (hrow _) (hrow _) (hrow _) (hrow _)
  simp only [step, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pieceA M hcol, pieceB1 M hcol, pieceB2 M hcol, pieceB3 M hcol, sum_mixed,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ b, gram M b b ^ 2 = ∑ j, (∑ i, M i j ^ 2) ^ 2 := by simp only [gram_self]
  have h2 : ∑ b, ∑ a, M a b ^ 4 = ∑ i, ∑ j, M i j ^ 4 := Finset.sum_comm
  rw [h1, h2]
  ring

/-- `tr (MᵀM)² = tr (MMᵀ)²`. -/
theorem sum_gram_sq_comm (M : Matrix ι κ ℝ) :
    ∑ j, ∑ j', (∑ i, M i j * M i j') ^ 2 = ∑ i, ∑ i', (∑ j, M i j * M i' j) ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  calc ∑ j, ∑ j', ∑ i, ∑ i', M i j * M i j' * (M i' j * M i' j')
      = ∑ j, ∑ i, ∑ i', ∑ j', M i j * M i j' * (M i' j * M i' j') := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ i', ∑ j, ∑ j', M i j * M i j' * (M i' j * M i' j') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

theorem sum_diag_le_sum_gram_sq (M : Matrix ι κ ℝ) :
    ∑ j, (∑ i, M i j ^ 2) ^ 2 ≤ ∑ j, ∑ j', (∑ i, M i j * M i j') ^ 2 := by
  refine Finset.sum_le_sum fun j _ => ?_
  have : (∑ i, M i j ^ 2) ^ 2 = (∑ i, M i j * M i j) ^ 2 := by simp only [sq]
  rw [this]
  exact Finset.single_le_sum (f := fun j' => (∑ i, M i j * M i j') ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

end Floor
end Minc24
