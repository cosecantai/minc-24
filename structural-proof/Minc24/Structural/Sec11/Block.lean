/-
Section 11: the block capacity bound (Lemmas 11.1 and 11.4 of the paper).

* `block    : BlockStatement`    — Lemma 11.4 with the degrees bounded by the supports;
* `oneLine  : OneLineStatement`  — Lemma 11.1 (one row, the forced distribution);
* `blockVdw : BlockVdwStatement` — Lemma 11.4 with the factor `m!/m^m`.

The proof is in three steps: two weighted AM–GM inequalities eliminate the block
(`Block/AMGM.lean`, `block_amgm`), the remaining lines are eliminated one at a time by the
Gurvits step for nonnegative matrices (`Block/Gurvits.lean`, `gurvits_step_supp`, `elim_list`).
The capacity development of `Minc24.Cap` attaches the variables to the columns, so everything is
proved for a block of columns (`block_col`) and applied to the transpose.
-/
import Mathlib
import Minc24.Structural.Sec11.Defs
import Minc24.Structural.Sec11.Block.Gurvits
import Minc24.Structural.Sec11.Block.AMGM
import Minc24.Budget.LogBound

set_option linter.unusedSectionVars false

open Finset Function

namespace Minc24
namespace Structural
namespace Sec11

open Minc24.Cap

/-! ### The block bound for columns -/

section Col

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

theorem sum_comp_le_sum (ρ : B → I) (hρ : Injective ρ) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ a, g (ρ a) ≤ ∑ i, g i := by
  rw [← Finset.sum_image (f := g) fun a _ b _ h => hρ h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

/-- The block capacity bound for a block of columns `κ`. -/
theorem block_col (A : I → I → ℝ) (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) (κ : B → I) (hκ : Injective κ) (ν : (B → I) → ℝ)
    (hν0 : ∀ φ, 0 ≤ ν φ) (hνinj : ∀ φ, ν φ ≠ 0 → Injective φ) (hνsum : ∑ φ, ν φ = 1)
    (hmarg : ∀ a i, ∑ φ with φ a = i, ν φ = A i (κ a)) (l : List I) (hl : l.Nodup)
    (hmem : ∀ j, j ∈ l ↔ j ∉ univ.image κ) :
    (l.zipIdx.map fun p => gur (min (l.length - p.2) #{i | A i p.1 ≠ 0})).prod
        * (∏ i, (1 - ∑ a, A i (κ a)) ^ (1 - ∑ a, A i (κ a)))
        * (∏ φ, ((∏ a, A (φ a) (κ a)) / ν φ) ^ ν φ)
      ≤ qq A univ := by
  have hne : ∀ j, ∃ i, A i j ≠ 0 := by
    intro j
    by_contra h
    push Not at h
    have := hcol j
    simp [h] at this
  have hR : ∀ i, 0 ≤ 1 - ∑ a, A i (κ a) := by
    intro i
    have := sum_comp_le_sum κ hκ (fun j => A i j) (hA i)
    rw [hrow i] at this
    linarith
  have hΓ : 0 ≤ (∏ i, (1 - ∑ a, A i (κ a)) ^ (1 - ∑ a, A i (κ a)))
      * (∏ φ, ((∏ a, A (φ a) (κ a)) / ν φ) ^ ν φ) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hR i) _)
      (Finset.prod_nonneg fun φ _ => Real.rpow_nonneg
        (div_nonneg (Finset.prod_nonneg fun a _ => hA _ _) (hν0 φ)) _)
  have h1 := elim_list A hA hne l 0 (univ.image κ) _ hΓ hl hmem
    (fun x hx => block_amgm A hA hrow hcol κ hκ ν hν0 hνinj hνsum hmarg x hx)
  simp only [Nat.add_zero] at h1
  rw [mul_assoc]
  exact h1

end Col

/-! ### Lemma 11.4 -/

/-- **Lemma 11.4** (block capacity bound). -/
theorem block : BlockStatement := by
  intro n r A ρ ν l hA hrow hcol _ hρ hν0 hνinj hνsum hmarg hl hmem
  have e : qq (fun i j => A j i) univ = A.permanent := by
    rw [← Matrix.permanent_transpose]
    exact qq_univ_eq_permanent A.transpose
  have h := block_col (fun i j => A j i) (fun i j => hA j i) hcol hrow ρ hρ ν hν0 hνinj hνsum
    (fun a i => hmarg a i) l hl (fun j => by
      rw [hmem j]
      simp)
  rw [e] at h
  exact h

/-! ### Lemma 11.1 -/

/-- **Lemma 11.1** (one-line bound). -/
theorem oneLine : OneLineStatement := by
  intro n A i₀ l hA hrow hcol hn hl hmem
  have hsum : ∑ φ : Fin 1 → Fin n, A i₀ (φ 0) = 1 := by
    rw [← hrow i₀]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun φ => rfl
  have hmarg : ∀ (a : Fin 1) (j : Fin n),
      ∑ φ : Fin 1 → Fin n with φ a = j, A i₀ (φ 0) = A i₀ j := by
    intro a j
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    rw [Finset.sum_filter, Finset.sum_eq_single (fun _ => j)]
    · simp
    · intro φ _ hne
      rw [ite_eq_right]
      intro h
      apply hne
      funext b
      rw [Subsingleton.elim b 0, h]
    · intro h
      exact absurd (mem_univ _) h
  have hb := block n 1 A (fun _ => i₀) (fun φ => A i₀ (φ 0)) l hA hrow hcol (by omega)
    (injective_of_subsingleton _) (fun φ => hA _ _) (fun φ _ => injective_of_subsingleton _)
    hsum hmarg hl (fun i => by
      rw [hmem i]
      simp)
  have e1 : ∏ φ : Fin 1 → Fin n, ((∏ _a : Fin 1, A i₀ (φ _a)) / A i₀ (φ 0)) ^ A i₀ (φ 0)
      = 1 := by
    refine Finset.prod_eq_one fun φ _ => ?_
    rw [Fin.prod_univ_one]
    by_cases h : A i₀ (φ 0) = 0
    · simp [h]
    · rw [div_self h, Real.one_rpow]
  rw [e1, mul_one] at hb
  simpa using hb

/-! ### Lemma 11.4 with the factor `m!/m^m` -/

theorem gur_pos (m : ℕ) : 0 < gur m := by
  rcases m with _ | k
  · simp [gur]
  · rw [gur_succ]
    rcases k with _ | k
    · simp
    · positivity

theorem gur_succ_le {j : ℕ} (hj : 1 ≤ j) : gur (j + 1) ≤ gur j := by
  rcases Nat.lt_or_ge j 2 with h | h
  · have : j = 1 := by omega
    subst this
    rw [gur_of_le_one (le_refl 1)]
    exact gur_le_one _
  · exact (Real.log_le_log_iff (gur_pos _) (gur_pos _)).mp (log_gur_step h).1

/-- `gur` is antitone on the positive integers. -/
theorem gur_anti {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : gur b ≤ gur a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb IH => exact (gur_succ_le (ha.trans hb)).trans IH

/-- The product of the Gurvits factors along a list is at least `vdw`. -/
theorem vdw_le_prod {α : Type*} (s : α → ℕ) :
    ∀ (l : List α) (k : ℕ), (∀ a ∈ l, 1 ≤ s a) →
      vdw l.length
        ≤ ((l.zipIdx k).map fun p => gur (min (l.length + k - p.2) (s p.1))).prod := by
  intro l
  induction l with
  | nil =>
    intro k _
    simp [vdw_zero]
  | cons a l IH =>
    intro k hs
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons, List.length_cons, Cap.vdw_succ]
    have e1 : l.length + 1 + k - k = l.length + 1 := by omega
    have e2 : l.length + 1 + k = l.length + (k + 1) := by omega
    simp only [e1]
    rw [e2]
    have hsa : 1 ≤ s a := hs a List.mem_cons_self
    refine mul_le_mul (gur_anti (by omega) (Nat.min_le_left _ _))
      (IH (k + 1) fun a' ha' => hs a' (List.mem_cons_of_mem _ ha')) (vdw_pos _).le (gur_nonneg _)

/-- **Lemma 11.4** in the form of the paper. -/
theorem blockVdw : BlockVdwStatement := by
  intro n r A ρ ν hA hrow hcol hr hρ hν0 hνinj hνsum hmarg
  set l : List (Fin n) := ((univ.image ρ)ᶜ).toList with hl
  have hlen : l.length = n - r := by
    rw [hl, Finset.length_toList, Finset.card_compl, Finset.card_image_of_injective _ hρ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hb := block n r A ρ ν l hA hrow hcol hr hρ hν0 hνinj hνsum hmarg
    (Finset.nodup_toList _) (fun i => by
      rw [hl, Finset.mem_toList]
      simp)
  have hsupp : ∀ i ∈ l, 1 ≤ supp A i := by
    intro i _
    unfold supp
    apply Finset.card_pos.mpr
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have := hrow i
    rw [Finset.sum_eq_zero fun j _ => not_not.mp (h (mem_univ j))] at this
    exact zero_ne_one this
  have hv := vdw_le_prod (supp A) l 0 hsupp
  simp only [Nat.add_zero] at hv
  rw [hlen] at hv
  have hX : 0 ≤ ∏ j, (1 - ∑ a, A (ρ a) j) ^ (1 - ∑ a, A (ρ a) j) := by
    refine Finset.prod_nonneg fun j _ => Real.rpow_nonneg ?_ _
    have := sum_comp_le_sum ρ hρ (fun i => A i j) (fun i => hA i j)
    rw [hcol j] at this
    linarith
  have hY : 0 ≤ ∏ φ, ((∏ a, A (ρ a) (φ a)) / ν φ) ^ ν φ :=
    Finset.prod_nonneg fun φ _ => Real.rpow_nonneg
      (div_nonneg (Finset.prod_nonneg fun a _ => hA _ _) (hν0 φ)) _
  rw [hlen] at hb
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hX) hY).trans hb

end Sec11
end Structural
end Minc24

#print axioms Minc24.Structural.Sec11.block
#print axioms Minc24.Structural.Sec11.oneLine
#print axioms Minc24.Structural.Sec11.blockVdw
