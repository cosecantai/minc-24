/-
Step 3 of the proof of Proposition 8.1: the complete homogeneous symmetric polynomial of the
eigenvalues and its bound by `H*`.
-/
import Minc24.Structural.Split.Spec

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

variable {n : ℕ}

/-- The geometric series `∑ x^m z^m = (1 - x z)^{-1}`. -/
noncomputable def geo (x : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun m => x ^ m)

/-- The multiplicities of the values of a tuple. -/
noncomputable def mult {a : ℕ} (y : Fin a → Fin n) : Fin n →₀ ℕ := ∑ s, Finsupp.single (y s) 1

theorem mult_apply {a : ℕ} (y : Fin a → Fin n) (l : Fin n) :
    mult y l = Fintype.card {s : Fin a // y s = l} := by
  unfold mult
  rw [Finset.sum_apply', Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.single_apply]

theorem mult_sum {a : ℕ} (y : Fin a → Fin n) : ∑ l, mult y l = a := by
  simp only [mult_apply, Fintype.card_subtype]
  have := Finset.card_eq_sum_card_fiberwise (f := y) (s := (univ : Finset (Fin a)))
    (t := (univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem prod_eq_prod_pow_mult {a : ℕ} (lam : Fin n → ℝ) (y : Fin a → Fin n) :
    ∏ s, lam (y s) = ∏ l, lam l ^ mult y l := by
  rw [← Finset.prod_fiberwise (univ : Finset (Fin a)) y (fun s => lam (y s))]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [mult_apply, Fintype.card_subtype, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]

/-- The number of tuples with given multiplicities is a multinomial coefficient. -/
theorem card_mult_eq (a : ℕ) (d : Fin n →₀ ℕ) (hd : ∑ l, d l = a) :
    (univ.filter (fun y : Fin a → Fin n => mult y = d)).card = d.multinomial := by
  have h1 := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d a
  have hsum : (d.sum fun _ m => m) = a := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact hd
  rw [ifp hsum] at h1
  have h2 : ((∑ i, MvPolynomial.X i : MvPolynomial (Fin n) ℕ) ^ a)
      = ∑ y : Fin a → Fin n, MvPolynomial.monomial (mult y) 1 := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold mult
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [h2, MvPolynomial.coeff_sum] at h1
  simp only [MvPolynomial.coeff_monomial] at h1
  rw [Finset.sum_boole] at h1
  exact_mod_cast h1

/-- `∑_y |Stab y| λ^y = a! h_a(λ)`. -/
theorem sum_stab_eq (lam : Fin n → ℝ) (a : ℕ) :
    ∑ y : Fin a → Fin n,
        (∏ l : Fin n, ((Fintype.card {s : Fin a // y s = l}).factorial : ℝ)) * ∏ s, lam (y s)
      = (a.factorial : ℝ) * PowerSeries.coeff a (∏ l, geo (lam l)) := by
  have hmaps : ∀ y ∈ (univ : Finset (Fin a → Fin n)),
      mult y ∈ (univ : Finset (Fin n)).finsuppAntidiag a := by
    intro y _
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨mult_sum y, Finset.subset_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, PowerSeries.coeff_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdsum : ∑ l, d l = a := (Finset.mem_finsuppAntidiag.mp hd).1
  have h1 : ∀ y ∈ univ.filter (fun y : Fin a → Fin n => mult y = d),
      (∏ l : Fin n, ((Fintype.card {s : Fin a // y s = l}).factorial : ℝ)) * ∏ s, lam (y s)
        = (∏ l : Fin n, ((d l).factorial : ℝ)) * ∏ l, lam l ^ d l := by
    intro y hy
    have hyd : mult y = d := (Finset.mem_filter.mp hy).2
    rw [prod_eq_prod_pow_mult, hyd]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mult_apply, hyd]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_mult_eq a d hdsum]
  have hspec := Nat.multinomial_spec (univ : Finset (Fin n)) d
  rw [← Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), hdsum] at hspec
  have hspec' : (∏ l : Fin n, ((d l).factorial : ℝ)) * (d.multinomial : ℝ) = (a.factorial : ℝ) := by
    exact_mod_cast hspec
  have hgeo : ∀ l : Fin n, PowerSeries.coeff (d l) (geo (lam l)) = lam l ^ d l := by
    intro l; rw [geo, PowerSeries.coeff_mk]
  rw [Finset.prod_congr rfl fun l _ => hgeo l, ← hspec']
  ring

/-! ## Coefficientwise domination -/

/-- Coefficientwise order on power series. -/
def Dom (f g : PowerSeries ℝ) : Prop := ∀ m, PowerSeries.coeff m f ≤ PowerSeries.coeff m g

/-- Nonnegative coefficients. -/
def NNc (f : PowerSeries ℝ) : Prop := ∀ m, 0 ≤ PowerSeries.coeff m f

theorem Dom.refl (f : PowerSeries ℝ) : Dom f f := fun _ => le_rfl

theorem Dom.trans {f g k : PowerSeries ℝ} (h1 : Dom f g) (h2 : Dom g k) : Dom f k :=
  fun m => (h1 m).trans (h2 m)

theorem NNc_geo {x : ℝ} (hx : 0 ≤ x) : NNc (geo x) := by
  intro m; rw [geo, PowerSeries.coeff_mk]; exact pow_nonneg hx m

theorem NNc.mul {f g : PowerSeries ℝ} (hf : NNc f) (hg : NNc g) : NNc (f * g) := by
  intro m
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)

theorem NNc_one : NNc (1 : PowerSeries ℝ) := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs <;> norm_num

theorem NNc.pow {f : PowerSeries ℝ} (hf : NNc f) (N : ℕ) : NNc (f ^ N) := by
  induction N with
  | zero => rw [pow_zero]; exact NNc_one
  | succ N ih => rw [pow_succ]; exact ih.mul hf

theorem Dom.mul_left {f g g' : PowerSeries ℝ} (hf : NNc f) (h : Dom g g') :
    Dom (f * g) (f * g') := by
  intro m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h _) (hf _)

theorem geo_zero : geo 0 = 1 := by
  ext m
  rw [geo, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases m with _ | m
  · simp
  · simp

/-- `h_m(x, y) = ∑_{i ≤ m} x^i y^(m-i)`. -/
def g2 (x y : ℝ) (m : ℕ) : ℝ := ∑ i ∈ range (m + 1), x ^ i * y ^ (m - i)

theorem coeff_geo_mul_geo (x y : ℝ) (m : ℕ) :
    PowerSeries.coeff m (geo x * geo y) = g2 x y m := by
  rw [PowerSeries.coeff_mul, g2]
  simp only [geo, PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => x ^ i * y ^ j) m

theorem g2_succ_left (x y : ℝ) (m : ℕ) : g2 x y (m + 1) = y * g2 x y m + x ^ (m + 1) := by
  rw [g2, Finset.sum_range_succ, g2, Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
  have e : m + 1 - i = (m - i) + 1 := by omega
  rw [e, pow_succ]
  ring

theorem g2_succ_right (x y : ℝ) (m : ℕ) : g2 x y (m + 1) = x * g2 x y m + y ^ (m + 1) := by
  rw [g2, Finset.sum_range_succ', g2, Finset.mul_sum, pow_zero, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : m + 1 - (i + 1) = m - i := by omega
  rw [e, pow_succ]
  ring

theorem g2_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) : 0 ≤ g2 x y m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

theorem g2_mono {x y x' y' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x') (hyy : y ≤ y') (m : ℕ) :
    g2 x y m ≤ g2 x' y' m :=
  Finset.sum_le_sum fun _ _ => mul_le_mul (pow_le_pow_left₀ hx hxx _) (pow_le_pow_left₀ hy hyy _)
    (pow_nonneg hy _) (pow_nonneg (hx.trans hxx) _)

theorem g2_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) : g2 x y m ≤ (x + y) ^ m := by
  induction m with
  | zero => simp [g2]
  | succ m ih =>
    have h1 : x ^ m ≤ (x + y) ^ m := pow_le_pow_left₀ hx (by linarith) m
    have h3 : x ^ (m + 1) = x * x ^ m := by ring
    have h4 : (x + y) ^ (m + 1) = y * (x + y) ^ m + x * (x + y) ^ m := by ring
    rw [g2_succ_left, h3, h4]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hy) (mul_le_mul_of_nonneg_left h1 hx)

/-- Spreading two variables apart (with the same sum) increases `h_m`. -/
theorem g2_spread {p q A B : ℝ} (hB : 0 ≤ B) (hBp : B ≤ p) (hBq : B ≤ q) (hpA : p ≤ A)
    (hqA : q ≤ A) (hsum : p + q = A + B) (m : ℕ) : g2 p q m ≤ g2 A B m := by
  have hp : 0 ≤ p := hB.trans hBp
  have hq : 0 ≤ q := hB.trans hBq
  have hA : 0 ≤ A := hp.trans hpA
  -- power sums
  have hpow : ∀ m : ℕ, p ^ (m + 1) + q ^ (m + 1) ≤ A ^ (m + 1) + B ^ (m + 1) := by
    intro m
    have e1 : A ^ (m + 1) - p ^ (m + 1) = (A - p) * g2 A p m := by
      have h1 := g2_succ_left A p m
      have h2 := g2_succ_right A p m
      linarith
    have e2 : q ^ (m + 1) - B ^ (m + 1) = (q - B) * g2 q B m := by
      have h1 := g2_succ_left q B m
      have h2 := g2_succ_right q B m
      linarith
    have h3 : g2 q B m ≤ g2 A p m := g2_mono hq hB hqA hBp m
    have h4 : A - p = q - B := by linarith
    have h5 : 0 ≤ q - B := by linarith
    have h6 : (q - B) * g2 q B m ≤ (q - B) * g2 A p m := mul_le_mul_of_nonneg_left h3 h5
    rw [h4] at e1
    linarith
  induction m with
  | zero => simp [g2]
  | succ m ih =>
    have h1 : 2 * g2 p q (m + 1) = p ^ (m + 1) + q ^ (m + 1) + (p + q) * g2 p q m := by
      have h1 := g2_succ_left p q m
      have h2 := g2_succ_right p q m
      linarith
    have h2 : 2 * g2 A B (m + 1) = A ^ (m + 1) + B ^ (m + 1) + (A + B) * g2 A B m := by
      have h1 := g2_succ_left A B m
      have h2 := g2_succ_right A B m
      linarith
    have h3 : (p + q) * g2 p q m ≤ (A + B) * g2 A B m := by
      rw [hsum]; exact mul_le_mul_of_nonneg_left ih (by linarith)
    have h4 := hpow m
    linarith

theorem geo_two_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Dom (geo x * geo y) (geo (x + y)) := by
  intro m
  rw [coeff_geo_mul_geo, geo, PowerSeries.coeff_mk]
  exact g2_le_add_pow hx hy m

theorem geo_spread {p q A B : ℝ} (hB : 0 ≤ B) (hBp : B ≤ p) (hBq : B ≤ q) (hpA : p ≤ A)
    (hqA : q ≤ A) (hsum : p + q = A + B) : Dom (geo p * geo q) (geo A * geo B) := by
  intro m
  rw [coeff_geo_mul_geo, coeff_geo_mul_geo]
  exact g2_spread hB hBp hBq hpA hqA hsum m

/-- The generating function of the complete homogeneous symmetric polynomials of numbers in
`[0, h]` with sum `N h + ρ` is dominated by `(1 - h z)^{-N} (1 - ρ z)^{-1}`. -/
theorem dom_main {ι : Type*} [DecidableEq ι] (h : ℝ) (hh : 0 ≤ h) (lam : ι → ℝ) (s : Finset ι) :
    ∀ (N : ℕ) (ρ : ℝ), (∀ l ∈ s, 0 ≤ lam l ∧ lam l ≤ h) → 0 ≤ ρ → ρ ≤ h →
      ∑ l ∈ s, lam l = N * h + ρ → Dom (∏ l ∈ s, geo (lam l)) (geo h ^ N * geo ρ) := by
  induction s using Finset.induction_on with
  | empty =>
    intro N ρ _ hρ0 _ hsum
    rw [Finset.sum_empty] at hsum
    have hNh : 0 ≤ (N : ℝ) * h := mul_nonneg (Nat.cast_nonneg N) hh
    have hρ : ρ = 0 := by linarith
    have hNh0 : (N : ℝ) * h = 0 := by linarith
    have hpow : geo h ^ N = 1 := by
      rcases mul_eq_zero.mp hNh0 with h1 | h1
      · have : N = 0 := by exact_mod_cast h1
        rw [this, pow_zero]
      · rw [h1, geo_zero, one_pow]
    rw [Finset.prod_empty, hpow, hρ, geo_zero, mul_one]
    exact Dom.refl 1
  | insert l0 s hl0 ih =>
    intro N ρ hlam hρ0 hρh hsum
    rw [Finset.sum_insert hl0] at hsum
    rw [Finset.prod_insert hl0]
    have hx := hlam l0 (Finset.mem_insert_self l0 s)
    have hlam' : ∀ l ∈ s, 0 ≤ lam l ∧ lam l ≤ h := fun l hl =>
      hlam l (Finset.mem_insert_of_mem hl)
    have hs0 : 0 ≤ ∑ l ∈ s, lam l := Finset.sum_nonneg fun l hl => (hlam' l hl).1
    have hgx : NNc (geo (lam l0)) := NNc_geo hx.1
    by_cases hc : lam l0 ≤ ρ
    · have h1 := ih N (ρ - lam l0) hlam' (by linarith) (by linarith) (by linarith)
      have h2 : Dom (geo (lam l0) * ∏ l ∈ s, geo (lam l))
          (geo (lam l0) * (geo h ^ N * geo (ρ - lam l0))) := Dom.mul_left hgx h1
      have h3 : geo (lam l0) * (geo h ^ N * geo (ρ - lam l0))
          = geo h ^ N * (geo (lam l0) * geo (ρ - lam l0)) := by ring
      have h4 : Dom (geo h ^ N * (geo (lam l0) * geo (ρ - lam l0))) (geo h ^ N * geo ρ) := by
        refine Dom.mul_left ((NNc_geo hh).pow N) ?_
        have := geo_two_le hx.1 (by linarith : 0 ≤ ρ - lam l0)
        rwa [add_sub_cancel] at this
      rw [h3] at h2
      exact h2.trans h4
    · have hc' : ρ < lam l0 := not_le.mp hc
      have hN : N ≠ 0 := by
        rintro rfl
        simp only [Nat.cast_zero, zero_mul, zero_add] at hsum
        linarith
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      have h1 := ih N' (ρ + h - lam l0) hlam' (by linarith) (by linarith)
        (by push_cast at hsum; linarith)
      have h2 : Dom (geo (lam l0) * ∏ l ∈ s, geo (lam l))
          (geo (lam l0) * (geo h ^ N' * geo (ρ + h - lam l0))) := Dom.mul_left hgx h1
      have h3 : geo (lam l0) * (geo h ^ N' * geo (ρ + h - lam l0))
          = geo h ^ N' * (geo (lam l0) * geo (ρ + h - lam l0)) := by ring
      have h4 : Dom (geo h ^ N' * (geo (lam l0) * geo (ρ + h - lam l0)))
          (geo h ^ N' * (geo h * geo ρ)) := by
        refine Dom.mul_left ((NNc_geo hh).pow N') ?_
        exact geo_spread hρ0 hc'.le (by linarith) hx.2 (by linarith) (by ring)
      have h5 : geo h ^ N' * (geo h * geo ρ) = geo h ^ (N' + 1) * geo ρ := by ring
      rw [h3] at h2
      rw [← h5]
      exact h2.trans h4

theorem coeff_geo_pow (x : ℝ) (N m : ℕ) :
    PowerSeries.coeff m (geo x ^ N) = ((N + m - 1).choose m : ℝ) * x ^ m := by
  rcases N with _ | d
  · rw [pow_zero, PowerSeries.coeff_one]
    rcases m with _ | m
    · simp
    · have : (0 + (m + 1) - 1).choose (m + 1) = 0 := by
        apply Nat.choose_eq_zero_of_lt; omega
      rw [this]; simp
  · have h1 : geo x = PowerSeries.rescale x (PowerSeries.mk 1) := by
      rw [PowerSeries.rescale_mk]
      simp [geo]
    rw [h1, ← map_pow, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_rescale,
      PowerSeries.coeff_mk]
    have e : d + 1 + m - 1 = d + m := by omega
    rw [e, Nat.choose_symm_add]
    ring

/-- The bound `h_a(λ) ≤ F^a H*_a`. -/
theorem h_bound (lam : Fin n → ℝ) (h F : ℝ) (N : ℕ) (hh : 0 < h) (hF : 0 ≤ F)
    (hN1 : (N : ℝ) * h ≤ 1) (hN2 : 1 < ((N : ℝ) + 1) * h) (h0 : ∀ l, 0 ≤ lam l)
    (h1 : ∀ l, lam l ≤ h * F) (hsum : ∑ l, lam l = F) (a : ℕ) :
    PowerSeries.coeff a (∏ l, geo (lam l)) ≤ F ^ a * Hstar h N a := by
  have hρ0 : 0 ≤ F * (1 - N * h) := mul_nonneg hF (by linarith)
  have hρ1 : F * (1 - N * h) ≤ h * F := by nlinarith
  have hd := dom_main (h * F) (mul_nonneg hh.le hF) lam (univ : Finset (Fin n)) N
    (F * (1 - N * h)) (fun l _ => ⟨h0 l, h1 l⟩) hρ0 hρ1 (by rw [hsum]; ring) a
  refine hd.trans (le_of_eq ?_)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (geo (h * F) ^ N) * PowerSeries.coeff j (geo (F * (1 - N * h))))
      a, Hstar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ a := by have := Finset.mem_range.mp hm; omega
  rw [coeff_geo_pow, geo, PowerSeries.coeff_mk]
  have e : F ^ a = F ^ m * F ^ (a - m) := by rw [← pow_add]; congr 1; omega
  rw [e, mul_pow, mul_pow]
  ring

end Split
end Structural
end Minc24
