/-
The Johnson scheme (Lemma 8.2): functions on the subsets of `Fin n`, graded by cardinality.
`zeta ψ S = ∑_{Z ⊆ S} ψ Z` is the lift of `ψ`, `Dn` is the operator `D_-`, and `Harm t ψ` says that
`ψ` is supported on the `t`-subsets and `D_- ψ = 0`.
-/
import Minc24.Structural.Split.Generic

open Finset Matrix

namespace Minc24
namespace Structural
namespace Split

variable {n : ℕ}

/-- The lift `ψ ↦ (S ↦ ∑_{Z ⊆ S} ψ Z)`. -/
def zeta (ψ : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ := ∑ Z ∈ S.powerset, ψ Z

/-- The operator `D_-`: `(D_- ψ)(S) = ∑_{x ∉ S} ψ (S ∪ {x})`. -/
def Dn (ψ : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ := ∑ x ∈ Sᶜ, ψ (insert x S)

/-- `ψ ∈ K_t`: supported on the `t`-subsets and killed by `D_-`. -/
structure Harm (t : ℕ) (ψ : Finset (Fin n) → ℝ) : Prop where
  supp : ∀ Z, Z.card ≠ t → ψ Z = 0
  down : ∀ S, Dn ψ S = 0

theorem Harm.smul {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (c : ℝ) :
    Harm t (fun Z => c * ψ Z) where
  supp Z hZ := by rw [h.supp Z hZ, mul_zero]
  down S := by
    have := h.down S
    simp only [Dn] at this ⊢
    rw [← Finset.mul_sum, this, mul_zero]

theorem zeta_smul (c : ℝ) (ψ : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    zeta (fun Z => c * ψ Z) S = c * zeta ψ S := by
  simp only [zeta, Finset.mul_sum]

theorem zeta_eq_zero {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : ∀ Z, Z.card ≠ t → ψ Z = 0)
    {S : Finset (Fin n)} (hS : S.card < t) : zeta ψ S = 0 := by
  refine Finset.sum_eq_zero fun Z hZ => h Z ?_
  have := Finset.card_le_card (Finset.mem_powerset.mp hZ)
  omega

theorem zeta_self {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : ∀ Z, Z.card ≠ t → ψ Z = 0)
    {S : Finset (Fin n)} (hS : S.card = t) : zeta ψ S = ψ S := by
  unfold zeta
  rw [Finset.sum_eq_single S]
  · intro Z hZ hne
    refine h Z ?_
    have hss : Z ⊂ S := (Finset.mem_powerset.mp hZ).ssubset_of_ne hne
    have := Finset.card_lt_card hss
    omega
  · intro hS'; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl S)) hS'

/-- `D_-` as a sum over the sets that cover `S`. -/
theorem Dn_eq_sum_cover (ψ : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    Dn ψ S = ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => S ⊆ S' ∧ S'.card = S.card + 1),
      ψ S' := by
  have himg : univ.filter (fun S' : Finset (Fin n) => S ⊆ S' ∧ S'.card = S.card + 1)
      = Sᶜ.image (fun x => insert x S) := by
    ext S'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_compl]
    constructor
    · rintro ⟨hss, hc⟩
      have h1 : (S' \ S).card = 1 := by
        rw [Finset.card_sdiff_of_subset hss]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxm : x ∈ S' \ S := by rw [hx]; exact Finset.mem_singleton_self x
      refine ⟨x, (Finset.mem_sdiff.mp hxm).2, ?_⟩
      rw [Finset.insert_eq, ← hx, Finset.sdiff_union_of_subset hss]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Finset.subset_insert x S, Finset.card_insert_of_notMem hx⟩
  rw [himg, Finset.sum_image]
  · rfl
  · intro x hx y hy hxy
    have hx' : x ∉ S := Finset.mem_compl.mp hx
    have hxy' : insert x S = insert y S := hxy
    have : x ∈ insert y S := by rw [← hxy']; exact Finset.mem_insert_self x S
    rcases Finset.mem_insert.mp this with h | h
    · exact h
    · exact absurd h hx'

/-- Double counting: pairs `(Z, x)` with `Z ⊆ S`, `x ∈ S \ Z` against pairs `(Z, x)` with
`Z ⊆ S`, `x ∈ Z`. -/
theorem sum_powerset_sdiff_insert (f : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    ∑ Z ∈ S.powerset, ∑ x ∈ S \ Z, f (insert x Z) = ∑ Z ∈ S.powerset, (Z.card : ℝ) * f Z := by
  have h2 : ∀ Z : Finset (Fin n), (Z.card : ℝ) * f Z = ∑ _x ∈ Z, f Z := by
    intro Z; rw [Finset.sum_const, nsmul_eq_mul]
  simp only [h2]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨Z, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at h ⊢
    exact ⟨Finset.insert_subset h.2.1 h.1, Finset.mem_insert_self x Z⟩
  · rintro ⟨Z, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at h ⊢
    exact ⟨(Finset.erase_subset x Z).trans h.1, h.1 h.2, Finset.notMem_erase x Z⟩
  · rintro ⟨Z, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨Z, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨Z, x⟩ _
    rfl

/-- Lemma 8.2(b): `D_- ψ_{a+1} = (n - a - t) ψ_a`. -/
theorem Dn_zeta {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (S : Finset (Fin n)) :
    Dn (zeta ψ) S = ((n : ℝ) - S.card - t) * zeta ψ S := by
  have h1 : Dn (zeta ψ) S
      = ∑ x ∈ Sᶜ, (zeta ψ S + ∑ Z ∈ S.powerset, ψ (insert x Z)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact Finset.sum_powerset_insert (Finset.mem_compl.mp hx) _
  have h2 : ∀ Z ∈ S.powerset, ∑ x ∈ Sᶜ, ψ (insert x Z) = -∑ x ∈ S \ Z, ψ (insert x Z) := by
    intro Z hZ
    have hZS : Z ⊆ S := Finset.mem_powerset.mp hZ
    have hd := h.down Z
    unfold Dn at hd
    have hsplit : Zᶜ = Sᶜ ∪ (S \ Z) := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hx
        by_cases hxS : x ∈ S
        · exact Or.inr ⟨hxS, hx⟩
        · exact Or.inl hxS
      · rintro (hx | hx)
        · exact fun hxZ => hx (hZS hxZ)
        · exact hx.2
    have hdisj : Disjoint Sᶜ (S \ Z) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_compl.mp hx) (Finset.mem_sdiff.mp hx').1
    rw [hsplit, Finset.sum_union hdisj] at hd
    linarith
  have hcard : ((Sᶜ.card : ℕ) : ℝ) = (n : ℝ) - S.card := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have h3 : ∑ Z ∈ S.powerset, (Z.card : ℝ) * ψ Z = (t : ℝ) * zeta ψ S := by
    unfold zeta
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    by_cases hZ : Z.card = t
    · rw [hZ]
    · rw [h.supp Z hZ, mul_zero, mul_zero]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_comm,
    Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sum_powerset_sdiff_insert, h3]
  ring

/-- For `ψ ∈ K_t`, the sum of `ψ` over the supersets of `Y` is `ψ Y` (zero if `|Y| ≠ t`). -/
theorem Harm.sum_superset {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (Y : Finset (Fin n)) :
    ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Y ⊆ Z), ψ Z = ψ Y := by
  have key : ∀ d : ℕ, ∀ Y : Finset (Fin n), t - Y.card = d →
      ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Y ⊆ Z), ψ Z = ψ Y := by
    intro d
    induction d with
    | zero =>
      intro Y hY
      rw [Finset.sum_eq_single Y]
      · intro Z hZ hne
        have hYZ : Y ⊆ Z := (Finset.mem_filter.mp hZ).2
        have := Finset.card_lt_card (hYZ.ssubset_of_ne (Ne.symm hne))
        exact h.supp Z (by omega)
      · intro hY'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl Y⟩) hY'
    | succ d ih =>
      intro Y hY
      have hYt : Y.card < t := by omega
      have hcomm : ∑ x ∈ Yᶜ, ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => insert x Y ⊆ Z), ψ Z
          = ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Y ⊆ Z), ∑ _x ∈ Z \ Y, ψ Z := by
        refine Finset.sum_comm' ?_
        intro x Z
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.insert_subset_iff]
        tauto
      have h1 : ∀ x ∈ Yᶜ, ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => insert x Y ⊆ Z), ψ Z
          = ψ (insert x Y) := by
        intro x hx
        refine ih (insert x Y) ?_
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)]
        omega
      have h2 : ∀ Z ∈ univ.filter (fun Z : Finset (Fin n) => Y ⊆ Z),
          ∑ _x ∈ Z \ Y, ψ Z = ((t : ℝ) - Y.card) * ψ Z := by
        intro Z hZ
        have hYZ : Y ⊆ Z := (Finset.mem_filter.mp hZ).2
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases hZt : Z.card = t
        · rw [Finset.card_sdiff_of_subset hYZ, Nat.cast_sub (Finset.card_le_card hYZ), hZt]
        · rw [h.supp Z hZt, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum] at hcomm
      have hd := h.down Y
      unfold Dn at hd
      rw [hd] at hcomm
      have hne : ((t : ℝ) - Y.card) ≠ 0 := by
        have : (Y.card : ℝ) < t := by exact_mod_cast hYt
        linarith
      rw [h.supp Y (by omega)]
      rcases mul_eq_zero.mp hcomm.symm with h0 | h0
      · exact absurd h0 hne
      · exact h0
  exact key _ Y rfl

/-- Lemma 8.2(d), inclusion–exclusion: the sum of `ψ ∈ K_t` over the sets disjoint from `A`. -/
theorem Harm.sum_disjoint {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (A : Finset (Fin n)) :
    ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Disjoint Z A), ψ Z = (-1) ^ t * zeta ψ A := by
  have h1 : ∑ Y ∈ A.powerset, (-1 : ℝ) ^ Y.card
        * ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Y ⊆ Z), ψ Z
      = (-1) ^ t * zeta ψ A := by
    unfold zeta
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [h.sum_superset Y]
    by_cases hY : Y.card = t
    · rw [hY]
    · rw [h.supp Y hY, mul_zero, mul_zero]
  rw [← h1]
  have h2 : ∑ Y ∈ A.powerset, (-1 : ℝ) ^ Y.card
        * ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Y ⊆ Z), ψ Z
      = ∑ Z : Finset (Fin n), ∑ Y ∈ (A ∩ Z).powerset, (-1 : ℝ) ^ Y.card * ψ Z := by
    simp only [Finset.mul_sum]
    refine Finset.sum_comm' ?_
    intro Y Z
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_inter_iff]
    tauto
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [← Finset.sum_mul]
  have h3 : ∑ Y ∈ (A ∩ Z).powerset, (-1 : ℝ) ^ Y.card = if A ∩ Z = ∅ then 1 else 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (x := A ∩ Z)
    have h4 : ((∑ m ∈ (A ∩ Z).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ)
        = ((if A ∩ Z = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [this]
    push_cast at h4
    exact h4
  rw [h3]
  have h5 : Disjoint Z A ↔ A ∩ Z = ∅ := by
    rw [disjoint_comm, Finset.disjoint_iff_inter_eq_empty]
  by_cases hd : Disjoint Z A
  · rw [ifp hd, ifp (h5.mp hd), one_mul]
  · rw [ifn hd, ifn (fun h' => hd (h5.mpr h')), zero_mul]

/-- The number of `ℓ`-sets between `Z` and `S`. -/
theorem card_filter_between (Z S : Finset (Fin n)) (hZS : Z ⊆ S) (ℓ : ℕ) (hℓ : Z.card ≤ ℓ) :
    (univ.filter (fun F : Finset (Fin n) => Z ⊆ F ∧ F ⊆ S ∧ F.card = ℓ)).card
      = (S.card - Z.card).choose (ℓ - Z.card) := by
  rw [← Finset.card_sdiff_of_subset hZS, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun F _ => F \ Z) (fun G _ => G ∪ Z) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hF.2.1 (Finset.Subset.refl Z), ?_⟩
    rw [Finset.card_sdiff_of_subset hF.1, hF.2.2]
  · intro G hG
    rw [Finset.mem_powersetCard] at hG
    have hdisj : Disjoint G Z :=
      Finset.disjoint_of_subset_left hG.1 Finset.sdiff_disjoint
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.subset_union_right, Finset.union_subset (hG.1.trans Finset.sdiff_subset) hZS, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hG.2]
    omega
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    exact Finset.sdiff_union_of_subset hF.1
  · intro G hG
    rw [Finset.mem_powersetCard] at hG
    have hdisj : Disjoint G Z :=
      Finset.disjoint_of_subset_left hG.1 Finset.sdiff_disjoint
    exact Finset.union_sdiff_cancel_right hdisj

/-- Lemma 8.2(b), upward: the sum of `ψ_ℓ` over the `ℓ`-subsets of `S`. -/
theorem sum_powersetCard_zeta {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : ∀ Z, Z.card ≠ t → ψ Z = 0)
    (S : Finset (Fin n)) (ℓ : ℕ) (hℓ : t ≤ ℓ) :
    ∑ F ∈ S.powersetCard ℓ, zeta ψ F = ((S.card - t).choose (ℓ - t) : ℝ) * zeta ψ S := by
  unfold zeta
  have hcomm : ∑ F ∈ S.powersetCard ℓ, ∑ Z ∈ F.powerset, ψ Z
      = ∑ Z ∈ S.powerset,
          ∑ _F ∈ univ.filter (fun F : Finset (Fin n) => Z ⊆ F ∧ F ⊆ S ∧ F.card = ℓ), ψ Z := by
    refine Finset.sum_comm' ?_
    intro F Z
    simp only [Finset.mem_powersetCard, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1, h2⟩, h3.trans h1⟩
    · rintro ⟨⟨h3, h1, h2⟩, _⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [hcomm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hZt : Z.card = t
  · rw [card_filter_between Z S (Finset.mem_powerset.mp hZ) ℓ (by omega), hZt]
  · rw [h Z hZt, mul_zero, mul_zero]

/-- Lemma 8.2(b), downward: the sum of `ψ_a` over the `a`-sets containing `F`. -/
theorem Harm.sum_superset_card_zeta {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ) (a : ℕ)
    (hat : a + t ≤ n) (F : Finset (Fin n)) (hF : F.card ≤ a) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => F ⊆ S ∧ S.card = a), zeta ψ S
      = ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F := by
  have key : ∀ m : ℕ, ∀ F : Finset (Fin n), a - F.card = m → F.card ≤ a →
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => F ⊆ S ∧ S.card = a), zeta ψ S
        = ((n - F.card - t).choose (a - F.card) : ℝ) * zeta ψ F := by
    intro m
    induction m with
    | zero =>
      intro F hm hF
      have hFa : F.card = a := by omega
      rw [Finset.sum_eq_single F]
      · rw [hFa, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
      · intro S hS hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact absurd (Finset.eq_of_subset_of_card_le hS.1 (by omega)).symm hne
      · intro hF'
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl F, hFa⟩) hF'
    | succ m ih =>
      intro F hm hF
      have hcomm : ∑ x ∈ Fᶜ, ∑ S ∈ univ.filter (fun S : Finset (Fin n) =>
            insert x F ⊆ S ∧ S.card = a), zeta ψ S
          = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => F ⊆ S ∧ S.card = a),
              ∑ _x ∈ S \ F, zeta ψ S := by
        refine Finset.sum_comm' ?_
        intro x S
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.insert_subset_iff]
        tauto
      have h1 : ∀ x ∈ Fᶜ, ∑ S ∈ univ.filter (fun S : Finset (Fin n) =>
            insert x F ⊆ S ∧ S.card = a), zeta ψ S
          = ((n - F.card - t - 1).choose m : ℝ) * zeta ψ (insert x F) := by
        intro x hx
        have hc : (insert x F).card = F.card + 1 :=
          Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)
        rw [ih (insert x F) (by rw [hc]; omega) (by rw [hc]; omega), hc]
        have e1 : n - (F.card + 1) - t = n - F.card - t - 1 := by omega
        have e2 : a - (F.card + 1) = m := by omega
        rw [e1, e2]
      have h2 : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => F ⊆ S ∧ S.card = a),
          ∑ _x ∈ S \ F, zeta ψ S = ((m : ℝ) + 1) * zeta ψ S := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hS.1, hS.2]
        have : a - F.card = m + 1 := hm
        rw [this]; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum,
        ← Finset.mul_sum] at hcomm
      have hD := Dn_zeta h F
      unfold Dn at hD
      rw [hD] at hcomm
      have hN : n - F.card - t = (n - F.card - t - 1) + 1 := by omega
      have hnat := Nat.add_one_mul_choose_eq (n - F.card - t - 1) m
      have hnat' : (((n - F.card - t - 1) + 1 : ℕ) : ℝ) * ((n - F.card - t - 1).choose m : ℝ)
          = (((n - F.card - t - 1) + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
        exact_mod_cast hnat
      have hcast : ((n : ℝ) - F.card - t) = (((n - F.card - t - 1) + 1 : ℕ) : ℝ) := by
        rw [← hN, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      rw [hcast] at hcomm
      have hm' : a - F.card = m + 1 := hm
      rw [hm', hN]
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hfin : ((m : ℝ) + 1) * ∑ S ∈ univ.filter (fun S : Finset (Fin n) =>
            F ⊆ S ∧ S.card = a), zeta ψ S
          = ((m : ℝ) + 1) * ((((n - F.card - t - 1) + 1).choose (m + 1) : ℝ) * zeta ψ F) := by
        rw [← hcomm]
        calc ((n - F.card - t - 1).choose m : ℝ)
              * ((((n - F.card - t - 1) + 1 : ℕ) : ℝ) * zeta ψ F)
            = ((((n - F.card - t - 1) + 1 : ℕ) : ℝ) * ((n - F.card - t - 1).choose m : ℝ))
              * zeta ψ F := by ring
          _ = _ := by rw [hnat']; ring
      exact mul_left_cancel₀ hpos.ne' hfin
  exact key _ F rfl hF

/-- Lemma 8.2(d): the disjointness matrix on the lifts. -/
theorem Harm.sum_disjoint_card_zeta {t : ℕ} {ψ : Finset (Fin n) → ℝ} (h : Harm t ψ)
    (S : Finset (Fin n)) (j : ℕ) (htj : t ≤ j) :
    ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => S'.card = j ∧ Disjoint S' S), zeta ψ S'
      = (-1) ^ t * ((n - S.card - t).choose (j - t) : ℝ) * zeta ψ S := by
  unfold zeta
  have hcomm : ∑ S' ∈ univ.filter (fun S' : Finset (Fin n) => S'.card = j ∧ Disjoint S' S),
        ∑ Z ∈ S'.powerset, ψ Z
      = ∑ Z ∈ univ.filter (fun Z : Finset (Fin n) => Disjoint Z S),
          ∑ _S' ∈ univ.filter (fun F : Finset (Fin n) => Z ⊆ F ∧ F ⊆ Sᶜ ∧ F.card = j), ψ Z := by
    refine Finset.sum_comm' ?_
    intro S' Z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_compl_iff_disjoint_right]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h2, h1⟩, Finset.disjoint_of_subset_left h3 h2⟩
    · rintro ⟨⟨h3, h2, h1⟩, _⟩; exact ⟨⟨h1, h2⟩, h3⟩
  have hin : ∀ Z ∈ univ.filter (fun Z : Finset (Fin n) => Disjoint Z S),
      ∑ _S' ∈ univ.filter (fun F : Finset (Fin n) => Z ⊆ F ∧ F ⊆ Sᶜ ∧ F.card = j), ψ Z
        = ((n - S.card - t).choose (j - t) : ℝ) * ψ Z := by
    intro Z hZ
    have hZS : Z ⊆ Sᶜ :=
      Finset.subset_compl_iff_disjoint_right.mpr (Finset.mem_filter.mp hZ).2
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hZt : Z.card = t
    · rw [card_filter_between Z Sᶜ hZS j (by omega), hZt, Finset.card_compl, Fintype.card_fin]
    · rw [h.supp Z hZt, mul_zero, mul_zero]
  rw [hcomm, Finset.sum_congr rfl hin, ← Finset.mul_sum, h.sum_disjoint S]
  unfold zeta
  ring

/-- Lemma 8.2(c): lifts of harmonic functions of different degrees are orthogonal. -/
theorem Harm.orthogonal {t t' : ℕ} {ψ ψ' : Finset (Fin n) → ℝ} (h : Harm t ψ) (h' : Harm t' ψ')
    (htt : t < t') (a : ℕ) (hta : t ≤ a) (hat : a + t' ≤ n) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = a), zeta ψ S * zeta ψ' S = 0 := by
  have h1 : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = a), zeta ψ S * zeta ψ' S
      = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = a),
          ∑ Z ∈ S.powerset, ψ Z * zeta ψ' S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [zeta, Finset.sum_mul]
  have hcomm : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = a),
        ∑ Z ∈ S.powerset, ψ Z * zeta ψ' S
      = ∑ Z : Finset (Fin n),
          ∑ S ∈ univ.filter (fun S : Finset (Fin n) => Z ⊆ S ∧ S.card = a), ψ Z * zeta ψ' S := by
    refine Finset.sum_comm' ?_
    intro S Z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    tauto
  rw [h1, hcomm]
  refine Finset.sum_eq_zero fun Z _ => ?_
  rw [← Finset.mul_sum]
  by_cases hZt : Z.card = t
  · rw [h'.sum_superset_card_zeta a hat Z (by omega), zeta_eq_zero h'.supp (by omega), mul_zero,
      mul_zero]
  · rw [h.supp Z hZt, zero_mul]

/-- Lemma 8.2(c): every function on the `i`-subsets is a sum of lifts of harmonic functions of
degrees `0, …, i`. -/
theorem exists_decomp (i : ℕ) : ∀ φ : Finset (Fin n) → ℝ, (∀ S, S.card ≠ i → φ S = 0) →
    ∃ κ : ℕ → Finset (Fin n) → ℝ, (∀ t, t ≤ i → Harm t (κ t)) ∧
      ∀ S, S.card = i → φ S = ∑ t ∈ range (i + 1), zeta (κ t) S := by
  induction i with
  | zero =>
    intro φ hφ
    refine ⟨fun _ => φ, ?_, ?_⟩
    · intro t ht
      have : t = 0 := by omega
      subst this
      refine ⟨hφ, fun S => ?_⟩
      unfold Dn
      refine Finset.sum_eq_zero fun x hx => hφ _ ?_
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)]; omega
    · intro S hS
      simp [zeta_self hφ hS]
  | succ i ih =>
    intro φ hφ
    set A : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
      fun S S' => if S.card = i ∧ S'.card = i + 1 ∧ S ⊆ S' then 1 else 0 with hA
    obtain ⟨w, hw⟩ := exists_mulVec_transpose A φ
    set φ' : Finset (Fin n) → ℝ := fun S => if S.card = i then w S else 0 with hφ'
    obtain ⟨κ', hκ', hdec'⟩ := ih φ' (fun S hS => by simp [hφ', hS])
    have hATw : ∀ S' : Finset (Fin n), (Aᵀ *ᵥ w) S'
        = if S'.card = i + 1 then ∑ S ∈ S'.powersetCard i, w S else 0 := by
      intro S'
      have e : (Aᵀ *ᵥ w) S' = ∑ S, A S S' * w S := rfl
      rw [e]
      simp only [hA]
      by_cases hS' : S'.card = i + 1
      · rw [ifp hS']
        have : ∀ S : Finset (Fin n), (if S.card = i ∧ S'.card = i + 1 ∧ S ⊆ S' then (1 : ℝ) else 0)
            * w S = if S ∈ S'.powersetCard i then w S else 0 := by
          intro S
          by_cases hS : S ∈ S'.powersetCard i
          · have hS2 := Finset.mem_powersetCard.mp hS
            rw [ifp hS, ifp ⟨hS2.2, hS', hS2.1⟩, one_mul]
          · rw [ifn hS, ifn, zero_mul]
            rintro ⟨h1, _, h3⟩
            exact hS (Finset.mem_powersetCard.mpr ⟨h3, h1⟩)
        rw [Finset.sum_congr rfl fun S _ => this S, Finset.sum_ite_mem, Finset.univ_inter]
      · rw [ifn hS']
        refine Finset.sum_eq_zero fun S _ => ?_
        rw [ifn, zero_mul]
        rintro ⟨_, h2, _⟩
        exact hS' h2
    have hAv : ∀ (ψ : Finset (Fin n) → ℝ) (S : Finset (Fin n)), S.card = i →
        (A *ᵥ ψ) S = Dn ψ S := by
      intro ψ S hS
      have e : (A *ᵥ ψ) S = ∑ S', A S S' * ψ S' := rfl
      rw [e, Dn_eq_sum_cover, Finset.sum_filter]
      simp only [hA]
      refine Finset.sum_congr rfl fun S' _ => ?_
      by_cases hc : S ⊆ S' ∧ S'.card = S.card + 1
      · rw [ifp hc, ifp ⟨hS, by rw [hc.2, hS], hc.1⟩, one_mul]
      · rw [ifn hc, ifn, zero_mul]
        rintro ⟨_, h2, h3⟩
        exact hc ⟨h3, by rw [h2, hS]⟩
    set top : Finset (Fin n) → ℝ := fun S => φ S - (Aᵀ *ᵥ w) S with htop
    have htop_supp : ∀ Z : Finset (Fin n), Z.card ≠ i + 1 → top Z = 0 := by
      intro Z hZ
      simp only [htop, hφ Z hZ, hATw, ifn hZ, sub_zero]
    have htopH : Harm (i + 1) top := by
      refine ⟨htop_supp, fun S => ?_⟩
      by_cases hS : S.card = i
      · rw [← hAv top S hS]
        have : top = φ - Aᵀ *ᵥ w := rfl
        rw [this, Matrix.mulVec_sub, hw, sub_self]
        rfl
      · unfold Dn
        refine Finset.sum_eq_zero fun x hx => htop_supp _ ?_
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)]; omega
    refine ⟨fun t => if t = i + 1 then top else fun Z => ((i + 1 - t : ℕ) : ℝ) * κ' t Z, ?_, ?_⟩
    · intro t ht
      by_cases hti : t = i + 1
      · simp only [ifp hti]; rw [hti]; exact htopH
      · simp only [ifn hti]
        exact (hκ' t (by omega)).smul _
    · intro S' hS'
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      rw [zeta_self htop_supp hS']
      have h1 : ∑ t ∈ range (i + 1),
            zeta (if t = i + 1 then top else fun Z => ((i + 1 - t : ℕ) : ℝ) * κ' t Z) S'
          = (Aᵀ *ᵥ w) S' := by
        rw [hATw, ifp hS']
        have h2 : ∀ t ∈ range (i + 1),
            zeta (if t = i + 1 then top else fun Z => ((i + 1 - t : ℕ) : ℝ) * κ' t Z) S'
              = ∑ F ∈ S'.powersetCard i, zeta (κ' t) F := by
          intro t ht
          have hti : t ≤ i := by have := Finset.mem_range.mp ht; omega
          rw [ifn (by omega : ¬ t = i + 1), zeta_smul,
            sum_powersetCard_zeta (hκ' t hti).supp S' i hti, hS']
          have : (i + 1 - t).choose (i - t) = i + 1 - t := by
            have e : i + 1 - t = (i - t) + 1 := by omega
            rw [e, Nat.choose_succ_self_right]
          rw [this]
        rw [Finset.sum_congr rfl h2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun F hF => ?_
        have hFc := (Finset.mem_powersetCard.mp hF).2
        rw [← hdec' F hFc]
        simp only [hφ', ifp hFc]
      rw [h1]
      simp only [htop]
      ring

end Split
end Structural
end Minc24
