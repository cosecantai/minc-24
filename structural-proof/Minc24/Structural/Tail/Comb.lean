/-
Combinatorics for Proposition 6.3 (second bound): the sum of a function of `k`-tuples of rows
which is centered in every argument, over the injective tuples, equals a weighted sum over all
tuples, with weight `∏_{rows} ω(h)`, `ω(h) = (-1)^h (1 - h)`, `h` the number of positions which
carry the label of the row.
-/
import Minc24.Structural.Defs

open Finset

namespace Minc24
namespace Structural
namespace Tail

variable {n : ℕ}

/-- The number of positions of the tuple `i` which carry the label `m`. -/
def cnt {k : ℕ} (i : Fin k → Fin n) (m : Fin n) : ℕ := (univ.filter fun t => i t = m).card

theorem cnt_zero (i : Fin 0 → Fin n) (m : Fin n) : cnt i m = 0 := by
  simp [cnt]

theorem cnt_cons {k : ℕ} (m₀ : Fin n) (i : Fin k → Fin n) (m : Fin n) :
    cnt (Fin.cons m₀ i : Fin (k + 1) → Fin n) m = cnt i m + if m₀ = m then 1 else 0 := by
  unfold cnt
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> rfl

/-- The weight of a tuple: the product over the rows `m` of `a m (cnt i m)`. -/
def W {k : ℕ} (a : Fin n → ℕ → ℝ) (i : Fin k → Fin n) : ℝ := ∏ m, a m (cnt i m)

theorem W_eq_erase {k : ℕ} (a : Fin n → ℕ → ℝ) (m₀ : Fin n) (i : Fin k → Fin n) :
    W a i = a m₀ (cnt i m₀) * ∏ m ∈ univ.erase m₀, a m (cnt i m) := by
  unfold W
  rw [Finset.mul_prod_erase univ (fun m => a m (cnt i m)) (mem_univ m₀)]

theorem W_cons {k : ℕ} (a : Fin n → ℕ → ℝ) (m₀ : Fin n) (i : Fin k → Fin n) :
    W a (Fin.cons m₀ i : Fin (k + 1) → Fin n)
      = a m₀ (cnt i m₀ + 1) * ∏ m ∈ univ.erase m₀, a m (cnt i m) := by
  rw [W_eq_erase a m₀, cnt_cons, ite_eq_left rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  rw [cnt_cons, ite_eq_right (Finset.ne_of_mem_erase hm).symm, add_zero]

theorem W_cons_update {k : ℕ} (a : Fin n → ℕ → ℝ) (m₀ : Fin n) (i : Fin k → Fin n) :
    W a (Fin.cons m₀ i : Fin (k + 1) → Fin n)
      = W (Function.update a m₀ (fun h => a m₀ (h + 1))) i := by
  rw [W_cons, W_eq_erase _ m₀, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

theorem W_zero (a : Fin n → ℕ → ℝ) (i : Fin 0 → Fin n) : W a i = ∏ m, a m 0 := by
  unfold W
  simp only [cnt_zero]

/-- Sum over the `(k+1)`-tuples: first the label of position `0`. -/
theorem sum_cons {k : ℕ} (f : (Fin (k + 1) → Fin n) → ℝ) :
    ∑ i, f i = ∑ m₀, ∑ i' : Fin k → Fin n, f (Fin.cons m₀ i') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin n)) _ _ (fun _ => rfl)).symm

/-- `∏_t ρ(i_t) = ∏_m ρ_m ^ (number of positions with label m)`. -/
theorem prod_eq_prod_pow_cnt {k : ℕ} (ρ : Fin n → ℝ) (i : Fin k → Fin n) :
    ∏ t, ρ (i t) = ∏ m, ρ m ^ cnt i m := by
  rw [← Finset.prod_fiberwise univ i (fun t => ρ (i t))]
  apply Finset.prod_congr rfl
  intro m _
  rw [cnt, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

theorem W_mul_prod {k : ℕ} (a : ℕ → ℝ) (ρ : Fin n → ℝ) (i : Fin k → Fin n) :
    W (fun _ => a) i * ∏ t, ρ (i t) = W (fun m h => a h * ρ m ^ h) i := by
  rw [prod_eq_prod_pow_cnt]
  unfold W
  rw [← Finset.prod_mul_distrib]

/-! ### The binomial transform -/

/-- `binT c h a = ∑_j C(h,j) c^j a(h-j)`: multiplication of the exponential generating function
by `exp (c z)`. -/
def binT (c : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, a => a 0
  | h + 1, a => c * binT c h a + binT c h (fun j => a (j + 1))

theorem binT_succ (c : ℝ) (h : ℕ) (a : ℕ → ℝ) :
    binT c (h + 1) a = c * binT c h a + binT c h (fun j => a (j + 1)) := rfl

theorem binT_zero_fun (c : ℝ) (h : ℕ) : binT c h (fun _ => 0) = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [binT_succ, ih]; simp

theorem binT_delta (h : ℕ) : binT (-1) h (fun j => if j = 0 then 1 else 0) = (-1) ^ h := by
  induction h with
  | zero => simp [binT]
  | succ h ih =>
    rw [binT_succ, ih]
    have : (fun j : ℕ => if j + 1 = 0 then (1 : ℝ) else 0) = fun _ => 0 := by
      funext j; simp
    rw [this, binT_zero_fun]
    ring

/-- The weight sequence of the injective tuples. -/
def aInj (h : ℕ) : ℝ := if h ≤ 1 then 1 else 0

/-- `ω(h) = (-1)^h (1 - h)`. -/
def om (h : ℕ) : ℝ := binT (-1) h aInj

theorem om_eq (h : ℕ) : om h = (-1) ^ h * (1 - (h : ℝ)) := by
  unfold om
  induction h with
  | zero => simp [binT, aInj]
  | succ h ih =>
    rw [binT_succ, ih]
    have : (fun j : ℕ => aInj (j + 1)) = fun j => if j = 0 then 1 else 0 := by
      funext j; simp [aInj]
    rw [this, binT_delta]
    push_cast
    ring

/-- `|ω(h)|`: `1` for `h = 0` and `h - 1` for `h ≥ 1`. -/
def gab (h : ℕ) : ℝ := if h = 0 then 1 else (h : ℝ) - 1

theorem abs_om (h : ℕ) : |om h| = gab h := by
  rw [om_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  unfold gab
  split_ifs with h0
  · simp [h0]
  · have : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    rw [abs_of_nonpos (by linarith)]
    ring

theorem gab_nonneg (h : ℕ) : 0 ≤ gab h := by
  rw [← abs_om]; exact abs_nonneg _

theorem gab_zero : gab 0 = 1 := by simp [gab]

theorem gab_one : gab 1 = 0 := by simp [gab]

/-- Invariance of the weighted sum of a centered function under the binomial transform of the
weights. -/
theorem centered_transform (c : ℝ) (k : ℕ) : ∀ (a : Fin n → ℕ → ℝ) (Ψ : (Fin k → Fin n) → ℝ),
    (∀ t i, ∑ m, Ψ (Function.update i t m) = 0) →
    ∑ i, W (fun m h => binT c h (a m)) i * Ψ i = ∑ i, W a i * Ψ i := by
  induction k with
  | zero =>
    intro a Ψ _
    apply Finset.sum_congr rfl
    intro i _
    rw [W_zero, W_zero]
    rfl
  | succ k ih =>
    intro a Ψ hΨ
    rw [sum_cons, sum_cons]
    have key : ∀ (m₀ : Fin n) (i' : Fin k → Fin n),
        W (fun m h => binT c h (a m)) (Fin.cons m₀ i' : Fin (k + 1) → Fin n)
          = c * W (fun m h => binT c h (a m)) i'
            + W (fun m h => binT c h (Function.update a m₀ (fun j => a m₀ (j + 1)) m)) i' := by
      intro m₀ i'
      rw [W_cons, W_eq_erase _ m₀ i', W_eq_erase _ m₀ i']
      simp only [Function.update_self]
      rw [binT_succ]
      have : ∏ m ∈ univ.erase m₀,
            binT c (cnt i' m) (Function.update a m₀ (fun j => a m₀ (j + 1)) m)
          = ∏ m ∈ univ.erase m₀, binT c (cnt i' m) (a m) := by
        apply Finset.prod_congr rfl
        intro m hm
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [this]
      ring
    simp only [key, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ m₀, ∑ i' : Fin k → Fin n,
        c * W (fun m h => binT c h (a m)) i' * Ψ (Fin.cons m₀ i') = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i' _
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · simp
      · obtain ⟨m⟩ := hn
        have := hΨ 0 (Fin.cons m i')
        simp only [Fin.update_cons_zero] at this
        rw [this]; ring
    rw [h1, zero_add]
    apply Finset.sum_congr rfl
    intro m₀ _
    rw [ih (Function.update a m₀ (fun j => a m₀ (j + 1))) (fun i' => Ψ (Fin.cons m₀ i'))]
    · apply Finset.sum_congr rfl
      intro i' _
      rw [W_cons_update]
    · intro t i
      have := hΨ t.succ (Fin.cons m₀ i)
      simp only [← Fin.cons_update] at this
      exact this

/-! ### Injective tuples -/

theorem injective_iff_cnt_le_one {k : ℕ} (i : Fin k → Fin n) :
    Function.Injective i ↔ ∀ m, cnt i m ≤ 1 := by
  constructor
  · intro hinj m
    apply Finset.card_le_one.mpr
    intro s hs t ht
    rw [Finset.mem_filter] at hs ht
    exact hinj (hs.2.trans ht.2.symm)
  · intro h s t hst
    exact Finset.card_le_one.mp (h (i s)) s (by simp) t (by simp [hst])

theorem W_aInj {k : ℕ} (i : Fin k → Fin n) :
    W (fun _ => aInj) i = if Function.Injective i then 1 else 0 := by
  unfold W aInj
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  simp only [Finset.mem_univ, forall_true_left, injective_iff_cnt_le_one]

theorem sum_embedding_eq_sum_W {k : ℕ} (Ψ : (Fin k → Fin n) → ℝ) :
    ∑ e : Fin k ↪ Fin n, Ψ e = ∑ i, W (fun _ => aInj) i * Ψ i := by
  simp only [W_aInj, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := Function.Injective) _ (by simp)]
  exact (Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)) _ _
    (fun _ => rfl)).symm

/-- The key identity (proof of Proposition 6.3, second bound): for a function of `k`-tuples of
rows which is centered in every argument, the sum over the injective tuples is the sum over all
tuples with the weight `∏_m ω(cnt i m)`. -/
theorem sum_embedding_eq_sum_om {k : ℕ} (Ψ : (Fin k → Fin n) → ℝ)
    (hΨ : ∀ t i, ∑ m, Ψ (Function.update i t m) = 0) :
    ∑ e : Fin k ↪ Fin n, Ψ e = ∑ i, W (fun _ => om) i * Ψ i := by
  rw [sum_embedding_eq_sum_W]
  exact (centered_transform (-1) k (fun _ => aInj) Ψ hΨ).symm

theorem abs_W_om {k : ℕ} (i : Fin k → Fin n) : |W (fun _ => om) i| = W (fun _ => gab) i := by
  unfold W
  rw [Finset.abs_prod]
  simp only [abs_om]

theorem W_nonneg {k : ℕ} (a : Fin n → ℕ → ℝ) (ha : ∀ m h, 0 ≤ a m h) (i : Fin k → Fin n) :
    0 ≤ W a i :=
  Finset.prod_nonneg fun m _ => ha m _

theorem W_mono {k : ℕ} (a b : Fin n → ℕ → ℝ) (ha : ∀ m h, 0 ≤ a m h) (hab : ∀ m h, a m h ≤ b m h)
    (i : Fin k → Fin n) : W a i ≤ W b i :=
  Finset.prod_le_prod₀ (fun m _ => ha m _) (fun m _ => hab m _)

/-- The bound which follows from the key identity. -/
theorem abs_sum_embedding_le {k : ℕ} (Ψ : (Fin k → Fin n) → ℝ)
    (hΨ : ∀ t i, ∑ m, Ψ (Function.update i t m) = 0) (E : ℝ) (ρ : Fin n → ℝ)
    (hb : ∀ i, |Ψ i| ≤ E * ∏ t, ρ (i t)) :
    |∑ e : Fin k ↪ Fin n, Ψ e| ≤ E * ∑ i : Fin k → Fin n, W (fun m h => gab h * ρ m ^ h) i := by
  rw [sum_embedding_eq_sum_om Ψ hΨ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_W_om, ← W_mul_prod]
  calc W (fun _ => gab) i * |Ψ i| ≤ W (fun _ => gab) i * (E * ∏ t, ρ (i t)) :=
        mul_le_mul_of_nonneg_left (hb i) (W_nonneg _ (fun _ h => gab_nonneg h) i)
    _ = E * (W (fun _ => gab) i * ∏ t, ρ (i t)) := by ring

/-- The simple bound: the sum of the absolute values over the injective tuples. -/
theorem abs_sum_embedding_le' {k : ℕ} (Ψ : (Fin k → Fin n) → ℝ) (E : ℝ) (ρ : Fin n → ℝ)
    (hb : ∀ i, |Ψ i| ≤ E * ∏ t, ρ (i t)) :
    |∑ e : Fin k ↪ Fin n, Ψ e| ≤ E * ∑ i : Fin k → Fin n, W (fun m h => aInj h * ρ m ^ h) i := by
  have h1 : |∑ e : Fin k ↪ Fin n, Ψ e| ≤ ∑ e : Fin k ↪ Fin n, E * ∏ t, ρ (e t) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => hb e)
  rw [sum_embedding_eq_sum_W (fun i => E * ∏ t, ρ (i t))] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← W_mul_prod]
  ring

end Tail
end Structural
end Minc24
