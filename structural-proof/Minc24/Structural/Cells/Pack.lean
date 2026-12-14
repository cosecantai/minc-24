/-
Section 9 of the paper, soundness of the checker for the profile cells: the products
`∏_l f(t_l z)` computed with packed integers (Kronecker substitution).
-/
import Minc24.Structural.Cells.CheckerSmall
import Minc24.Structural.Cells.TwoCoef
import Minc24.Structural.FCoef

open Polynomial

namespace Minc24
namespace Structural
namespace Cells

/-! ### The coefficients over the natural numbers -/

/-- The weights of `f(t z)`: `w_0 = 1`, `w_h = (h-1) t^h`. -/
def wN (j t : ℕ) : ℕ := if j = 0 then 1 else (j - 1) * t ^ j

/-- `fstep` over the natural numbers. -/
def fstepN (t : ℕ) (c : ℕ → ℕ) : ℕ → ℕ :=
  fun k => ∑ h ∈ Finset.range (k + 1), k.choose h * wN h t * c (k - h)

/-- `fcoef` over the natural numbers. -/
def fcoefN (ts : List ℕ) : ℕ → ℕ := ts.foldr fstepN (fun k => if k = 0 then 1 else 0)

theorem fcoefN_nil : fcoefN [] = fun k => if k = 0 then 1 else 0 := rfl

theorem fcoefN_cons (t : ℕ) (l : List ℕ) : fcoefN (t :: l) = fstepN t (fcoefN l) := rfl

theorem fw_cast (t h : ℕ) : fw (t : ℝ) h = (wN h t : ℝ) := by
  unfold fw wN
  split_ifs
  · simp
  · push_cast; rfl

theorem fcoefN_cast (l : List ℕ) (k : ℕ) :
    fcoef (l.map fun t : ℕ => (t : ℝ)) k = (fcoefN l k : ℝ) := by
  induction l generalizing k with
  | nil =>
    simp only [List.map_nil, fcoef_nil, fcoefN_nil]
    split_ifs <;> simp
  | cons t l ih =>
    rw [List.map_cons, fcoef_cons, fstep_eq_sum_range, fcoefN_cons]
    unfold fstepN
    push_cast
    apply Finset.sum_congr rfl
    intro h _
    rw [ih, fw_cast]

theorem fcoefN_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) (k : ℕ) : fcoefN l₁ k = fcoefN l₂ k := by
  have h1 := fcoefN_cast l₁ k
  have h2 := fcoefN_cast l₂ k
  rw [fcoef_perm (h.map _)] at h1
  exact_mod_cast h1.symm.trans h2

theorem fw_mul (c t : ℝ) (h : ℕ) : fw (c * t) h = c ^ h * fw t h := by
  unfold fw
  split_ifs with h0
  · subst h0; simp
  · rw [mul_pow]; ring

theorem fcoef_map_mul (c : ℝ) (l : List ℝ) (k : ℕ) :
    fcoef (l.map fun t => c * t) k = c ^ k * fcoef l k := by
  induction l generalizing k with
  | nil =>
    simp only [List.map_nil, fcoef_nil]
    split_ifs with h0
    · subst h0; simp
    · simp
  | cons t l ih =>
    rw [List.map_cons, fcoef_cons, fcoef_cons, fstep_eq_sum_range, fstep_eq_sum_range,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    have hk : h ≤ k := by have := Finset.mem_range.mp hh; omega
    rw [ih, fw_mul]
    have : c ^ k = c ^ h * c ^ (k - h) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring

/-! ### The factors as polynomials -/

/-- `∑_{j ≤ n} (n!/j!) w_j(t) x^j`. -/
noncomputable def Wpoly (n t : ℕ) : ℕ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (n.factorial / j.factorial * wN j t) * X ^ j

theorem Wpoly_eval (n t x : ℕ) :
    (Wpoly n t).eval x
      = ∑ j ∈ Finset.range (n + 1), n.factorial / j.factorial * wN j t * x ^ j := by
  unfold Wpoly
  simp [eval_finsetSum]

theorem Wpoly_coeff (n t j : ℕ) :
    (Wpoly n t).coeff j = if j ≤ n then n.factorial / j.factorial * wN j t else 0 := by
  unfold Wpoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem packW_eq (t X : ℕ) : ∀ (h fac acc : ℕ),
    packW t X h fac acc = acc * X ^ (h + 1)
      + ∑ j ∈ Finset.range (h + 1), fac * (h.factorial / j.factorial) * wN j t * X ^ j := by
  intro h
  induction h with
  | zero =>
    intro fac acc
    simp [packW, wN]
    ring
  | succ h ih =>
    intro fac acc
    rw [packW, ih, Finset.sum_range_succ _ (h + 1)]
    have e : ∀ j ∈ Finset.range (h + 1),
        fac * (h + 1) * (h.factorial / j.factorial) * wN j t * X ^ j
          = fac * ((h + 1).factorial / j.factorial) * wN j t * X ^ j := by
      intro j hj
      have hjh : j ≤ h := by have := Finset.mem_range.mp hj; omega
      have : (h + 1).factorial / j.factorial = (h + 1) * (h.factorial / j.factorial) := by
        rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hjh)]
      rw [this]; ring
    rw [Finset.sum_congr rfl e]
    have e2 : wN (h + 1) t = h * t ^ (h + 1) := by simp [wN]
    rw [e2, Nat.div_self (Nat.factorial_pos _)]
    ring

theorem packW_eval (n t X : ℕ) : packW t X n 1 0 = (Wpoly n t).eval X := by
  rw [packW_eq, Wpoly_eval]
  simp

/-! ### Digits -/

theorem digit_eval (X : ℕ) : ∀ (k : ℕ) (P : ℕ[X]), (∀ i, P.coeff i < X) →
    P.eval X / X ^ k % X = P.coeff k := by
  intro k
  induction k with
  | zero =>
    intro P hP
    have hev : P.eval X = (divX P).eval X * X + P.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp
    rw [hev, pow_zero, Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hP 0)]
  | succ k ih =>
    intro P hP
    have hev : P.eval X = (divX P).eval X * X + P.coeff 0 := by
      conv_lhs => rw [← divX_mul_X_add P]
      simp
    have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le _) (hP 0)
    have h1 : ((divX P).eval X * X + P.coeff 0) / X = (divX P).eval X := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt (hP 0), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hev, h1,
      ih (divX P) (fun i => by rw [coeff_divX]; exact hP _), coeff_divX]

theorem coeff_le_eval_one (P : ℕ[X]) (i : ℕ) : P.coeff i ≤ P.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases h : i ≤ P.natDegree
  · exact Finset.single_le_sum (f := fun i => P.coeff i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

theorem div_pow_mod_congr {a b X n k : ℕ} (h : a % X ^ (n + 1) = b % X ^ (n + 1)) (hk : k ≤ n) :
    a / X ^ k % X = b / X ^ k % X := by
  have key : ∀ c : ℕ, c / X ^ k % X = c % X ^ (n + 1) % X ^ (k + 1) / X ^ k := by
    intro c
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow X (by omega : k + 1 ≤ n + 1)), pow_succ,
      Nat.mod_mul_right_div_self]
  rw [key a, key b, h]

/-! ### The products -/

theorem coeff_prod (n : ℕ) : ∀ (l : List ℕ) (k : ℕ), k ≤ n →
    ((l.map (Wpoly n)).prod).coeff k * k.factorial = n.factorial ^ l.length * fcoefN l k := by
  intro l
  induction l with
  | nil =>
    intro k _
    rw [List.map_nil, List.prod_nil, coeff_one, fcoefN_nil]
    split_ifs with h
    · subst h; simp
    · simp [h]
  | cons t l ih =>
    intro k hk
    rw [List.map_cons, List.prod_cons, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul, fcoefN_cons]
    unfold fstepN
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [Wpoly_coeff]
    simp only [show i ≤ n from by omega, ↓reduceIte]
    have h1 := ih (k - i) (by omega)
    have h2 : k.factorial = k.choose i * i.factorial * (k - i).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hik).symm
    have h3 : n.factorial / i.factorial * i.factorial = n.factorial :=
      Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
    calc n.factorial / i.factorial * wN i t * ((l.map (Wpoly n)).prod).coeff (k - i) * k.factorial
        = (n.factorial / i.factorial * i.factorial) * wN i t * k.choose i
            * (((l.map (Wpoly n)).prod).coeff (k - i) * (k - i).factorial) := by rw [h2]; ring
      _ = n.factorial * wN i t * k.choose i * (n.factorial ^ l.length * fcoefN l (k - i)) := by
          rw [h3, h1]
      _ = _ := by rw [List.length_cons]; ring

theorem wTab_getD (n H X h : ℕ) (hh : h ≤ H) :
    (wTab n H X).getD h 0 = (Wpoly n (thetaT n H h)).eval X := by
  unfold wTab
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  exact packW_eval n _ X

theorem prodP_mod (n H X : ℕ) (p : List ℕ) (hp : ∀ h ∈ p, h ≤ H) :
    prodP (wTab n H X) (X ^ (n + 1)) p % X ^ (n + 1)
      = ((p.map fun h => Wpoly n (thetaT n H h)).prod).eval X % X ^ (n + 1) := by
  induction p with
  | nil => simp [prodP]
  | cons h p ih =>
    have ih' := ih (fun x hx => hp x (by simp [hx]))
    unfold prodP at ih' ⊢
    rw [List.foldr_cons, Nat.mod_mod, List.map_cons, List.prod_cons, eval_mul, Nat.mul_mod, ih',
      ← Nat.mul_mod, wTab_getD n H X h (hp h (by simp))]

theorem prodS_eq (n H : ℕ) (p : List ℕ) (hp : ∀ h ∈ p, h ≤ H) :
    prodS (wTab n H 1) p = ((p.map fun h => Wpoly n (thetaT n H h)).prod).eval 1 := by
  induction p with
  | nil => simp [prodS]
  | cons h p ih =>
    have ih' := ih (fun x hx => hp x (by simp [hx]))
    unfold prodS at ih' ⊢
    rw [List.foldr_cons, List.map_cons, List.prod_cons, eval_mul, ih',
      wTab_getD n H 1 h (hp h (by simp))]

/-- The digits of the packed product are the coefficients of the product. -/
theorem digit_prod (n H X : ℕ) (p : List ℕ) (hp : ∀ h ∈ p, h ≤ H)
    (hok : prodS (wTab n H 1) p < X) {k : ℕ} (hk : k ≤ n) :
    prodP (wTab n H X) (X ^ (n + 1)) p / X ^ k % X
      = ((p.map fun h => Wpoly n (thetaT n H h)).prod).coeff k := by
  rw [div_pow_mod_congr (prodP_mod n H X p hp) hk]
  apply digit_eval
  intro i
  rw [prodS_eq n H p hp] at hok
  exact lt_of_le_of_lt (coeff_le_eval_one _ i) hok

/-- The coefficients `fcoefN` from the digits. -/
theorem fcoefN_eq_digit (n H X : ℕ) (p : List ℕ) (hp : ∀ h ∈ p, h ≤ H) (hlen : p.length = n)
    (hok : prodS (wTab n H 1) p < X) {k : ℕ} (hk : k ≤ n) :
    fcoefN (p.map (thetaT n H)) k
      = valOf n k (prodP (wTab n H X) (X ^ (n + 1)) p / X ^ k % X) := by
  have h1 := coeff_prod n (p.map (thetaT n H)) k hk
  rw [List.map_map, List.length_map, hlen] at h1
  have h2 := digit_prod n H X p hp hok hk
  have e : (p.map (Wpoly n ∘ thetaT n H)) = p.map fun h => Wpoly n (thetaT n H h) := rfl
  rw [e, ← h2] at h1
  unfold valOf
  rw [h1, Nat.mul_div_cancel_left _ (pow_pos (Nat.factorial_pos _) _)]

/-! ### The maxima over the profiles -/

theorem le_foldl_max {α β : Type*} [LinearOrder β] (F : α → β) : ∀ (P : List α) (a : β),
    a ≤ P.foldl (fun a p => max a (F p)) a ∧ ∀ p ∈ P, F p ≤ P.foldl (fun a p => max a (F p)) a := by
  intro P
  induction P with
  | nil => intro a; exact ⟨le_rfl, by simp⟩
  | cons q P ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a (F q))
    rw [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (le_max_right _ _).trans h1
    · exact h2 p hp

theorem le_foldl_of_step {α : Type*} (step : ℕ → α → ℕ) (hmono : ∀ a p, a ≤ step a p) :
    ∀ (P : List α) (a : ℕ), a ≤ P.foldl step a ∧
      ∀ p ∈ P, ∀ x, (∀ a, x ≤ step a p) → x ≤ P.foldl step a := by
  intro P
  induction P with
  | nil => intro a; exact ⟨le_rfl, by simp⟩
  | cons q P ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (step a q)
    rw [List.foldl_cons]
    refine ⟨(hmono a q).trans h1, ?_⟩
    intro p hp x hx
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (hx a).trans h1
    · exact h2 p hp x hx

theorem valsC_getD (n : ℕ) (tab : List ℕ) (X XM : ℕ) (P : List (List ℕ)) {k : ℕ} (hk : k ≤ n) :
    (valsC n tab X XM P).getD k 0
      = P.foldl (fun a p => max a (prodP tab XM p / X ^ k % X)) 0 := by
  unfold valsC digitsOf
  have h0 : List.replicate (n + 1) (0 : ℕ) = (List.range (n + 1)).map fun _ => 0 := by
    rw [List.map_const', List.length_range]
  rw [h0, foldl_zipWith_rows max (fun p k => prodP tab XM p / X ^ k % X) (n + 1) P (fun _ => 0),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- The value used by the checker bounds the coefficients of the products of all profiles of the
cell. -/
theorem fcoefN_le_valOf (n H X : ℕ) (P : List (List ℕ)) (hP : packOK (wTab n H 1) X P = true)
    (p : List ℕ) (hpP : p ∈ P) (hp : ∀ h ∈ p, h ≤ H) (hlen : p.length = n) {k : ℕ} (hk : k ≤ n) :
    fcoefN (p.map (thetaT n H)) k
      ≤ valOf n k ((valsC n (wTab n H X) X (X ^ (n + 1)) P).getD k 0) := by
  unfold packOK at hP
  rw [List.all_eq_true] at hP
  have hok := hP p hpP
  simp only [decide_eq_true_eq] at hok
  rw [fcoefN_eq_digit n H X p hp hlen hok hk, valsC_getD n _ X _ P hk]
  unfold valOf
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  exact (le_foldl_max (fun p => prodP (wTab n H X) (X ^ (n + 1)) p / X ^ k % X) P 0).2 p hpP

end Cells
end Structural
end Minc24
