/-
Elementary facts on the coefficients `fcoef` of `∏ f(t_i z)` and on the numbers `Spart`.
-/
import Minc24.Structural.Defs

open Finset

namespace Minc24
namespace Structural

/-! ## `fstep` as a binomial convolution -/

/-- The weights of `f(t z)`: `w_0 = 1`, `w_h = (h-1) t^h`. -/
def fw {R : Type*} [CommRing R] (t : R) (h : ℕ) : R :=
  if h = 0 then 1 else ((h - 1 : ℕ) : R) * t ^ h

theorem fstep_eq_sum_range {R : Type*} [CommRing R] (t : R) (c : ℕ → R) (k : ℕ) :
    fstep t c k = ∑ h ∈ Finset.range (k + 1), (k.choose h : R) * fw t h * c (k - h) := by
  unfold fstep
  have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) ∨
      (k = 0 ∧ Finset.range (k + 1) = {0} ∧ Finset.Icc 2 k = ∅) := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · right
      subst h0
      simp
    · left
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
  rcases hsplit with h | ⟨h0, h1, h2⟩
  · rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [fw, Nat.choose_zero_right, Nat.cast_one, ite_true, one_mul, Nat.sub_zero,
      one_ne_zero, ite_false, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hx2 : x ≠ 0 := by
      have := (Finset.mem_Icc.mp hx).1
      omega
    simp only [hx2, ite_false]
    ring
  · rw [h1, h2, h0]
    simp [fw]

theorem choose_mul_choose_comm (k a b : ℕ) (hab : a + b ≤ k) :
    k.choose a * (k - a).choose b = k.choose b * (k - b).choose a := by
  have key : ∀ a b : ℕ, a + b ≤ k →
      k.choose a * (k - a).choose b * (a.factorial * b.factorial * (k - a - b).factorial)
        = k.factorial := by
    intro a b hab
    have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ k by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ k - a by omega)
    calc k.choose a * (k - a).choose b * (a.factorial * b.factorial * (k - a - b).factorial)
        = k.choose a * a.factorial * ((k - a).choose b * b.factorial * (k - a - b).factorial) := by
          ring
      _ = k.factorial := by rw [h2, h1]
  have h1 := key a b hab
  have h2 := key b a (by omega)
  have h3 : k - b - a = k - a - b := by omega
  rw [h3] at h2
  have hpos : 0 < a.factorial * b.factorial * (k - a - b).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1, ← h2]
  ring

theorem fstep_comm {R : Type*} [CommRing R] (s t : R) (c : ℕ → R) :
    fstep s (fstep t c) = fstep t (fstep s c) := by
  funext k
  rw [fstep_eq_sum_range, fstep_eq_sum_range]
  simp only [fstep_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm' (s' := fun b => Finset.range (k - b + 1)) (t' := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    have hb' := Finset.mem_range.mp hb
    have ha' := Finset.mem_range.mp ha
    have h1 : k - a - b = k - b - a := by omega
    have h2 : ((k.choose a : ℕ) : R) * ((k - a).choose b : R)
        = (k.choose b : R) * ((k - b).choose a : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, choose_mul_choose_comm k a b (by omega)]
    rw [h1]
    calc (k.choose a : R) * fw s a * (((k - a).choose b : R) * fw t b * c (k - b - a))
        = ((k.choose a : R) * ((k - a).choose b : R)) * (fw s a * fw t b * c (k - b - a)) := by
          ring
      _ = ((k.choose b : R) * ((k - b).choose a : R)) * (fw s a * fw t b * c (k - b - a)) := by
          rw [h2]
      _ = _ := by ring
  · intro a b
    simp only [Finset.mem_range]
    omega

/-! ## `fcoef` -/

theorem fcoef_nil {R : Type*} [CommRing R] :
    fcoef ([] : List R) = fun k => if k = 0 then 1 else 0 := rfl

theorem fcoef_cons {R : Type*} [CommRing R] (t : R) (l : List R) :
    fcoef (t :: l) = fstep t (fcoef l) := rfl

theorem fcoef_perm {R : Type*} [CommRing R] {l₁ l₂ : List R} (h : l₁.Perm l₂) :
    fcoef l₁ = fcoef l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [fcoef_cons, fcoef_cons, ih]
  | swap x y l => simp only [fcoef_cons]; exact fstep_comm y x _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem fstep_nonneg {t : ℝ} {c : ℕ → ℝ} (ht : 0 ≤ t) (hc : ∀ k, 0 ≤ c k) (k : ℕ) :
    0 ≤ fstep t c k := by
  unfold fstep
  have := hc k
  have h2 : 0 ≤ ∑ h ∈ Finset.Icc 2 k,
      (k.choose h : ℝ) * ((h - 1 : ℕ) : ℝ) * t ^ h * c (k - h) := by
    apply Finset.sum_nonneg
    intro h _
    have := hc (k - h)
    positivity
  linarith

theorem fstep_mono {s t : ℝ} {c c' : ℕ → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hc : ∀ k, 0 ≤ c k)
    (hcc : ∀ k, c k ≤ c' k) (k : ℕ) : fstep s c k ≤ fstep t c' k := by
  unfold fstep
  apply add_le_add (hcc k)
  apply Finset.sum_le_sum
  intro h _
  have h1 := hc (k - h)
  have h2 := hcc (k - h)
  have h3 : s ^ h ≤ t ^ h := pow_le_pow_left₀ hs hst h
  have h4 : 0 ≤ s ^ h := pow_nonneg hs h
  have h5 : (0 : ℝ) ≤ (k.choose h : ℝ) * ((h - 1 : ℕ) : ℝ) := by positivity
  calc (k.choose h : ℝ) * ((h - 1 : ℕ) : ℝ) * s ^ h * c (k - h)
      = (k.choose h : ℝ) * ((h - 1 : ℕ) : ℝ) * (s ^ h * c (k - h)) := by ring
    _ ≤ (k.choose h : ℝ) * ((h - 1 : ℕ) : ℝ) * (t ^ h * c' (k - h)) := by
        apply mul_le_mul_of_nonneg_left _ h5
        exact mul_le_mul h3 h2 h1 (h4.trans h3)
    _ = _ := by ring

theorem fcoef_nonneg {l : List ℝ} (h : ∀ t ∈ l, 0 ≤ t) (k : ℕ) : 0 ≤ fcoef l k := by
  induction l generalizing k with
  | nil => rw [fcoef_nil]; dsimp only; split_ifs <;> norm_num
  | cons t l ih =>
    rw [fcoef_cons]
    exact fstep_nonneg (h t (by simp)) (fun k => ih (fun s hs => h s (by simp [hs])) k) k

theorem fcoef_mono {l₁ l₂ : List ℝ} (h : List.Forall₂ (fun a b => 0 ≤ a ∧ a ≤ b) l₁ l₂) (k : ℕ) :
    fcoef l₁ k ≤ fcoef l₂ k := by
  have key : ∀ k, 0 ≤ fcoef l₁ k ∧ fcoef l₁ k ≤ fcoef l₂ k := by
    induction h with
    | nil => exact fun k => ⟨fcoef_nonneg (by simp) k, le_rfl⟩
    | @cons a b l₁ l₂ hab hl ih =>
      intro k
      rw [fcoef_cons, fcoef_cons]
      exact ⟨fstep_nonneg hab.1 (fun k => (ih k).1) k,
        fstep_mono hab.1 hab.2 (fun k => (ih k).1) (fun k => (ih k).2) k⟩
  exact (key k).2

theorem fcoef_map_cast (l : List ℚ) (k : ℕ) :
    fcoef (l.map (fun q : ℚ => (q : ℝ))) k = ((fcoef l k : ℚ) : ℝ) := by
  induction l generalizing k with
  | nil =>
    simp only [List.map_nil, fcoef_nil]
    split_ifs <;> simp
  | cons t l ih =>
    simp only [List.map_cons, fcoef_cons, fstep]
    push_cast
    rw [ih k]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [ih (k - h)]

/-! ## `Spart` -/

theorem Spart_zero_left (k : ℕ) : Spart 0 k = if k = 0 then 1 else 0 := by
  rw [Spart]

theorem Spart_succ (b k : ℕ) :
    Spart (b + 1) k = ∑ h ∈ Finset.Icc 2 k, (k - 1).choose (h - 1) * (h - 1) * Spart b (k - h) := by
  rw [Spart]

theorem Spart_eq_zero_of_lt (b k : ℕ) (h : k < 2 * b) : Spart b k = 0 := by
  induction b generalizing k with
  | zero => omega
  | succ b ih =>
    rw [Spart_succ]
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_Icc.mp hx
    rw [ih (k - x) (by omega), mul_zero]

end Structural
end Minc24
