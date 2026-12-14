/-
Soundness of the grid evaluation of the three tail polynomials (rounded coefficients, Horner's
rule with a ceiling after every multiplication).
-/
import Minc24.Finite.Checker
import Minc24.Finite.Mono

open Finset

namespace Minc24
namespace Finite

theorem ceil_div_spec (x b : ℕ) (hb : 0 < b) : x ≤ (x + b - 1) / b * b := by
  have h1 := Nat.div_add_mod (x + b - 1) b
  have h2 := Nat.mod_lt (x + b - 1) hb
  rw [mul_comm]
  generalize b * ((x + b - 1) / b) = P at h1 ⊢
  omega

theorem hornerN_cons (v : ℕ) (L : List ℕ) (a b : ℕ) :
    hornerN (v :: L) a b = ((hornerN L a b + v) * a + b - 1) / b := rfl

/-- Horner's rule with ceilings bounds the polynomial from above. -/
theorem hornerN_spec (a b : ℕ) (hb : 0 < b) : ∀ (N : ℕ) (cf : ℕ → ℝ) (g : ℕ → ℕ),
    (∀ t, (GRID : ℝ) * cf t ≤ g t) →
    (GRID : ℝ) * ∑ t ∈ Finset.range N, cf t * ((a : ℝ) / b) ^ (t + 1)
      ≤ hornerN ((List.range N).map g) a b := by
  intro N
  induction N with
  | zero => intro cf g _; simp [hornerN]
  | succ N ih =>
    intro cf g hg
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, hornerN_cons,
      Finset.sum_range_succ']
    have ih' := ih (fun t => cf (t + 1)) (g ∘ Nat.succ) (fun t => hg (t + 1))
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    set Y := hornerN ((List.range N).map (g ∘ Nat.succ)) a b with hY
    have hc := ceil_div_spec ((Y + g 0) * a) b hb
    have hcR : (((Y + g 0) * a : ℕ) : ℝ) ≤ ((((Y + g 0) * a + b - 1) / b : ℕ) : ℝ) * b := by
      exact_mod_cast hc
    have e : ∑ t ∈ Finset.range N, cf (t + 1) * ((a : ℝ) / b) ^ (t + 1 + 1)
        = (∑ t ∈ Finset.range N, cf (t + 1) * ((a : ℝ) / b) ^ (t + 1)) * ((a : ℝ) / b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [e]
    have hx : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
    calc (GRID : ℝ) * ((∑ t ∈ Finset.range N, cf (t + 1) * ((a : ℝ) / b) ^ (t + 1)) * ((a : ℝ) / b)
            + cf 0 * ((a : ℝ) / b) ^ (0 + 1))
        = ((GRID : ℝ) * ∑ t ∈ Finset.range N, cf (t + 1) * ((a : ℝ) / b) ^ (t + 1)
            + (GRID : ℝ) * cf 0) * ((a : ℝ) / b) := by ring
      _ ≤ ((Y : ℝ) + g 0) * ((a : ℝ) / b) :=
          mul_le_mul_of_nonneg_right (add_le_add ih' (hg 0)) hx
      _ = (((Y + g 0) * a : ℕ) : ℝ) / b := by push_cast; ring
      _ ≤ _ := by rw [div_le_iff₀ hbR]; exact hcR

theorem GRID_pos : (0 : ℝ) < (GRID : ℝ) := by
  unfold GRID; positivity

/-- The grid evaluation bounds the tail polynomial from above. -/
theorem tailPoly_le_hornerQ (cf : ℕ → ℚ) (g : ℕ → ℕ)
    (hg : ∀ t, (GRID : ℚ) * cf (t + 3) ≤ g t) (n : ℕ) {e : ℚ} (he : 0 ≤ e) :
    tailPoly cf n (e : ℝ) ≤ ((hornerQ (coefList g n) e : ℚ) : ℝ) := by
  have hden : 0 < e.den := e.den_pos
  have hnum : ((e.num.toNat : ℕ) : ℤ) = e.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr he)
  have heR : (e : ℝ) = ((e.num.toNat : ℕ) : ℝ) / ((e.den : ℕ) : ℝ) := by
    have h1 : (e : ℝ) = (e.num : ℝ) / (e.den : ℝ) := Rat.cast_def e
    rw [h1, ← hnum]
    push_cast
    rfl
  have hsum : tailPoly cf n (e : ℝ)
      = ∑ t ∈ Finset.range (n - 4), (cf (t + 3) : ℝ) * (e : ℝ) ^ (t + 1) := by
    unfold tailPoly
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have h4 : n - 2 + 1 - 3 = n - 4 := by omega
    rw [h4]
    apply Finset.sum_congr rfl
    intro t _
    have h5 : 3 + t - 2 = t + 1 := by omega
    rw [h5, add_comm 3 t]
  have hgR : ∀ t, (GRID : ℝ) * ((cf (t + 3) : ℚ) : ℝ) ≤ g t := by
    intro t
    have := hg t
    have h2 : (((GRID : ℚ) * cf (t + 3) : ℚ) : ℝ) ≤ ((g t : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h2
    exact h2
  have key := hornerN_spec e.num.toNat e.den hden (n - 4) (fun t => ((cf (t + 3) : ℚ) : ℝ)) g hgR
  rw [← heR] at key
  rw [hsum]
  unfold hornerQ coefList
  push_cast
  rw [le_div_iff₀ GRID_pos, mul_comm]
  exact key

/-! ### The coefficient lists -/

theorem coefLoop_eq (n : ℕ) : ∀ (f m : ℕ),
    coefLoop n f (m + 2) (rr n 0 (m + 2)) (rr n 0 (m + 2 + 1)) (rr n 1 (m + 1)) (rr n 1 (m + 2))
        (rr n 2 m) (rr n 2 (m + 1)) (m + 2).factorial
      = (List.range f).map (fun t => coefAt n (m + 2 + t)) := by
  intro f
  induction f with
  | zero => intro m; rfl
  | succ f ih =>
    intro m
    rw [coefLoop, List.range_succ_eq_map, List.map_cons, List.map_map]
    have ha : 2 * (((m + 2 : ℕ) : ℤ) + 2) * rr n 0 (m + 2 + 1)
        + ((n : ℤ) - (((m + 2 : ℕ) : ℤ) + 2)) * (((m + 2 : ℕ) : ℤ) + 1) * rr n 0 (m + 2)
        = rr n 0 (m + 2 + 2) := by
      rw [rr_succ_succ n 0 (m + 2)]; push_cast; ring
    have hb : (2 * (((m + 2 : ℕ) : ℤ) + 1) + 1) * rr n 1 (m + 2)
        + ((n : ℤ) - 1 - (((m + 2 : ℕ) : ℤ) + 1)) * ((m + 2 : ℕ) : ℤ) * rr n 1 (m + 1)
        = rr n 1 (m + 1 + 2) := by
      rw [rr_succ_succ n 1 (m + 1)]; push_cast; ring
    have hc : (2 * ((m + 2 : ℕ) : ℤ) + 2) * rr n 2 (m + 1)
        + ((n : ℤ) - 2 - ((m + 2 : ℕ) : ℤ)) * (((m + 2 : ℕ) : ℤ) - 1) * rr n 2 m
        = rr n 2 (m + 2) := by
      rw [rr_succ_succ n 2 m]; push_cast; ring
    have hf : (m + 2).factorial * (m + 2 + 1) = (m + 1 + 2).factorial := by
      rw [show m + 1 + 2 = (m + 2) + 1 from rfl, Nat.factorial_succ (m + 2)]; ring
    rw [ha, hb, hc, hf]
    congr 1
    refine (ih (m + 1)).trans ?_
    apply List.map_congr_left
    intro t _
    show coefAt n (m + 1 + 2 + t) = coefAt n (m + 2 + (t + 1))
    congr 1
    omega

theorem coefTriples_eq (n : ℕ) :
    coefTriples n = (List.range (n - 4)).map (fun t => coefAt n (3 + t)) :=
  coefLoop_eq n (n - 4) 1

theorem coefTriples_P (n : ℕ) :
    (coefTriples n).map (fun x => x.1) = coefList (coefP n) n := by
  rw [coefTriples_eq, List.map_map]; rfl

theorem coefTriples_Q (n : ℕ) :
    (coefTriples n).map (fun x => x.2.1) = coefList (coefQ n) n := by
  rw [coefTriples_eq, List.map_map]; rfl

theorem coefTriples_S (n : ℕ) :
    (coefTriples n).map (fun x => x.2.2) = coefList (coefS n) n := by
  rw [coefTriples_eq, List.map_map]; rfl

/-- The rounding of one coefficient: if the bracket of `tailCoef` is `num / (2(n-2)(n-3) l!)`,
the value on the grid is at most `⌈GRID · n · num⁺ / den⌉`. -/
theorem coef_bound {n l : ℕ} (hn : 4 ≤ n) (X : ℚ) (num : ℤ)
    (hX : X = (num : ℚ) / (2 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * (l.factorial : ℚ))) :
    (GRID : ℚ) * ((n : ℚ) / ((n : ℚ) - 1) / (((l + 2).choose 2 : ℕ) : ℚ) * max X 0)
      ≤ ((ceilDiv (GRID * n * num.toNat) (coefDen n l l.factorial) : ℕ) : ℚ) := by
  have h4 : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have h3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have hfac : (0 : ℚ) < (l.factorial : ℚ) := by positivity
  have hD2 : (0 : ℚ) < 2 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * (l.factorial : ℚ) := by positivity
  have hmax : max X 0
      = ((num.toNat : ℕ) : ℚ) / (2 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * (l.factorial : ℚ)) := by
    rw [hX]
    rcases le_total 0 num with h | h
    · have e : ((num.toNat : ℕ) : ℤ) = num := Int.toNat_of_nonneg h
      have e' : ((num.toNat : ℕ) : ℚ) = (num : ℚ) := by exact_mod_cast e
      rw [e', max_eq_left (div_nonneg (by exact_mod_cast h) hD2.le)]
    · have e : num.toNat = 0 := Int.toNat_of_nonpos h
      rw [e, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hD2.le)]
      simp
  have hden : ((coefDen n l l.factorial : ℕ) : ℚ)
      = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * (l.factorial : ℚ)
        * (((l : ℚ) + 2) * ((l : ℚ) + 1)) := by
    unfold coefDen
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n)]
    ring
  have hch : (((l + 2).choose 2 : ℕ) : ℚ) = ((l : ℚ) + 2) * ((l : ℚ) + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have hdenpos : (0 : ℚ) < ((coefDen n l l.factorial : ℕ) : ℚ) := by
    rw [hden]; positivity
  have e : (GRID : ℚ) * ((n : ℚ) / ((n : ℚ) - 1) / (((l + 2).choose 2 : ℕ) : ℚ) * max X 0)
      = ((GRID * n * num.toNat : ℕ) : ℚ) / ((coefDen n l l.factorial : ℕ) : ℚ) := by
    rw [hmax, hch, hden]
    push_cast
    field_simp
  rw [e, div_le_iff₀ hdenpos]
  have hd0 : 0 < coefDen n l l.factorial := by exact_mod_cast hdenpos
  unfold ceilDiv
  exact_mod_cast ceil_div_spec _ _ hd0

private theorem alpha_eq (n m : ℕ) : alpha n (m + 2) = (rr n 0 (m + 2) : ℚ) / ((m + 2).factorial : ℚ) := rfl

private theorem beta_eq (n m : ℕ) : beta n (m + 2)
    = (n : ℚ) / ((n : ℚ) - 2) * ((rr n 1 (m + 1) : ℚ) / ((m + 1).factorial : ℚ)) := by
  unfold beta
  simp

private theorem gamma_eq (n m : ℕ) : gamma n (m + 2)
    = (n : ℚ) ^ 2 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) * ((rr n 2 m : ℚ) / (m.factorial : ℚ)) := by
  unfold gamma
  simp

theorem bracketP_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ) : alpha n (m + 2) / 2 - beta n (m + 2) + gamma n (m + 2)
    = ((coefA n (rr n 0 (m + 2)) - 2 * coefB n (m + 2) (rr n 1 (m + 1))
        + 2 * coefC n (m + 2) (rr n 2 m) : ℤ) : ℚ)
      / (2 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((m + 2).factorial : ℚ)) := by
  have h4 : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℚ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by linarith
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  rw [alpha_eq, beta_eq, gamma_eq]
  unfold coefA coefB coefC
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem bracketQ_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ) : 2 * beta n (m + 2) - 3 * gamma n (m + 2)
    = ((4 * coefB n (m + 2) (rr n 1 (m + 1)) - 6 * coefC n (m + 2) (rr n 2 m) : ℤ) : ℚ)
      / (2 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((m + 2).factorial : ℚ)) := by
  have h4 : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℚ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by linarith
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  rw [beta_eq, gamma_eq]
  unfold coefB coefC
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem bracketS_eq {n : ℕ} (hn : 4 ≤ n) (m : ℕ) : gamma n (m + 2) / 2
    = ((coefC n (m + 2) (rr n 2 m) : ℤ) : ℚ)
      / (2 * ((n : ℚ) - 2) * ((n : ℚ) - 3) * ((m + 2).factorial : ℚ)) := by
  have h4 : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℚ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by linarith
  have hf : (m.factorial : ℚ) ≠ 0 := by positivity
  rw [gamma_eq]
  unfold coefC
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem coefP_spec {n : ℕ} (hn : 4 ≤ n) (t : ℕ) :
    (GRID : ℚ) * tailCoefP n (t + 3) ≤ coefP n t := by
  have h := coef_bound (l := t + 1 + 2) hn _ _ (bracketP_eq hn (t + 1))
  have e : 3 + t = t + 1 + 2 := by omega
  unfold coefP coefAt coefOut tailCoefP
  rw [e]
  exact h

theorem coefQ_spec {n : ℕ} (hn : 4 ≤ n) (t : ℕ) :
    (GRID : ℚ) * tailCoefQ n (t + 3) ≤ coefQ n t := by
  have h := coef_bound (l := t + 1 + 2) hn _ _ (bracketQ_eq hn (t + 1))
  have e : 3 + t = t + 1 + 2 := by omega
  unfold coefQ coefAt coefOut tailCoefQ
  rw [e]
  exact h

theorem coefS_spec {n : ℕ} (hn : 4 ≤ n) (t : ℕ) :
    (GRID : ℚ) * tailCoefS n (t + 3) ≤ coefS n t := by
  have h := coef_bound (l := t + 1 + 2) hn _ _ (bracketS_eq hn (t + 1))
  have e : 3 + t = t + 1 + 2 := by omega
  unfold coefS coefAt coefOut tailCoefS
  rw [e]
  exact h

/-- The grid tail bound dominates `R(u,q,e)`. -/
theorem Rtail_le_tailUB {n : ℕ} (hn : 4 ≤ n) {e q u' : ℚ} {u : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q)
    (hu : u ≤ (u' : ℝ)) (hu' : 0 ≤ u') :
    Rtail n u (q : ℝ) (e : ℝ)
      ≤ ((tailUB (coefList (coefP n) n) (coefList (coefQ n) n) (coefList (coefS n) n) e q u' : ℚ)
          : ℝ) := by
  have h := Rtail_le (by omega : 1 ≤ n) (u := u) (u' := (u' : ℝ)) (q := (q : ℝ)) (e := (e : ℝ))
    (by exact_mod_cast he) (by exact_mod_cast hq) hu (by exact_mod_cast hu')
    (tailPoly_le_hornerQ (tailCoefP n) (coefP n) (coefP_spec hn) n he)
    (tailPoly_le_hornerQ (tailCoefQ n) (coefQ n) (coefQ_spec hn) n he)
    (tailPoly_le_hornerQ (tailCoefS n) (coefS n) (coefS_spec hn) n he)
  unfold tailUB
  push_cast
  exact h

end Finite
end Minc24
