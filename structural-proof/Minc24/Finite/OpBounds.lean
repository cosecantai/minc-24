/-
Soundness of the three bounds for `‖Δ‖` used by the band checker: the integer recursion,
the weighted bound and (for `n = 10`) the line types.
-/
import Minc24.Finite.Sides

open Finset

namespace Minc24
namespace Finite

/-! ### The recursion -/

theorem sqrtG_eq (m g : ℕ) : sqrtG m g = Nat.sqrt m := by
  unfold sqrtG
  split_ifs with h1 h2 h3 h4
  · exact Nat.eq_sqrt.mpr ⟨h1, h2⟩
  · rfl
  · apply Nat.eq_sqrt.mpr
    refine ⟨h3, ?_⟩
    have hg : 1 ≤ g := by
      by_contra h
      have : g = 0 := by omega
      subst this
      simp at h1
    have e : g - 1 + 1 = g := by omega
    rw [e]
    omega
  · apply Nat.eq_sqrt.mpr
    refine ⟨h4, ?_⟩
    have hg : 2 ≤ g := by
      by_contra h
      have : g - 1 = 0 := by omega
      rw [this] at h3
      simp at h3
    have e : g - 2 + 1 = g - 1 := by omega
    rw [e]
    omega
  · rfl

theorem passesL_spec (c : ℕ → ℕ) (hi z : ℕ) : ∀ t j g,
    passesL hi z ((List.range' (j + 1) t).map c) j (recS z j) g = true →
    ∃ j', j < j' ∧ j' ≤ j + t ∧ j' + 2 * min hi (c j') < recS z j' := by
  intro t
  induction t with
  | zero => intro j g h; simp [passesL] at h
  | succ t ih =>
    intro j g h
    rw [List.range'_succ, List.map_cons] at h
    simp only [passesL, sqrtG_eq] at h
    split_ifs at h with hc
    · exact ⟨j + 1, by omega, by omega, hc⟩
    · obtain ⟨j', h1, h2, h3⟩ := ih (j + 1) _ h
      exact ⟨j', by omega, by omega, h3⟩

theorem passes_spec {c : ℕ → ℕ} {cl : List ℕ} {K hi z : ℕ} (hcl : cl = (List.range' 1 K).map c)
    (h : passes cl hi z = true) :
    ∃ j, 1 ≤ j ∧ j ≤ K ∧ j + 2 * min hi (c j) < recS z j := by
  unfold passes at h
  rw [hcl] at h
  obtain ⟨j, h1, h2, h3⟩ := passesL_spec c hi z K 0 _ h
  exact ⟨j, h1, by omega, h3⟩

theorem zeta_nonneg (z : ℕ) : 0 ≤ zeta z := by
  unfold zeta; positivity

theorem le_zeta_sq (z : ℕ) : (z : ℝ) ≤ ((zeta z : ℚ) : ℝ) ^ 2 := by
  have h := Nat.lt_succ_sqrt' (10 ^ 10 * z)
  have h' : ((10 ^ 10 * z : ℕ) : ℝ) ≤ ((1 + Nat.sqrt (10 ^ 10 * z) : ℕ) : ℝ) ^ 2 := by
    rw [Nat.succ_eq_add_one, add_comm] at h
    exact_mod_cast h.le
  unfold zeta
  push_cast at h' ⊢
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : ((10 : ℝ) ^ 5) ^ 2 = 10 ^ 10 := by norm_num
  rw [e]
  linarith

theorem heavy_sound (hrec : RecursionStatement) {n K : ℕ} {c : ℕ → ℕ}
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) {H hi : ℕ}
    (hrow : Side n K c (rowCost U) H) (hcol : Side n K c (colCost U) H) (hKn : K < n)
    (hH : H ≤ hi) {cl : List ℕ} (hcl : cl = (List.range' 1 K).map c) {z : ℕ}
    (hz : passes cl hi z = true) :
    OpBound (Dmat n U) ((zeta z : ℚ) : ℝ) := by
  obtain ⟨j, h1, h2, h3⟩ := passes_spec hcl hz
  have hr := hrow.top_le_min hH h1 h2
  have hc := hcol.top_le_min hH h1 h2
  have := hrec n U z j hU (by omega) (by omega)
  exact this.opBound (by exact_mod_cast zeta_nonneg z) (le_zeta_sq z)

/-! ### The weighted bound -/

theorem opBound_min {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℝ} {a b : ℝ}
    (ha : OpBound M a) (hb : OpBound M b) : OpBound M (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem le_foldl_max : ∀ (L : List ℚ) (a x : ℚ), (x ≤ a ∨ x ∈ L) → x ≤ L.foldl max a
  | [], a, x, h => by
    rcases h with h | h
    · exact h
    · simp at h
  | y :: L, a, x, h => by
    rw [List.foldl_cons]
    apply le_foldl_max L (max a y) x
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl (h ▸ le_max_right _ _)
      · exact Or.inr h

theorem wTerm_le (n : ℕ) (V : ℕ → ℕ) (g : ℕ) {v l : ℕ} (hv : v ≤ V 1) (hl : 3 * l ≤ v) :
    wTerm n V g v l ≤ wMax n V g := by
  unfold wMax
  apply le_foldl_max
  right
  rw [List.mem_flatMap]
  exact ⟨v, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨l, List.mem_range.mpr (by omega), rfl⟩⟩

theorem weighted_g (hw : WeightedStatement) {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) (V : ℕ → ℕ)
    (hrow : ∀ j, j ≤ n → topSum (rowCost U) j ≤ V j)
    (hcol : ∀ j, j ≤ n → topSum (colCost U) j ≤ V j)
    (hmono : monoOK n V = true) (g : ℕ) (hg : 0 < g) :
    OpBound (Dmat n U) ((wMax n V g : ℚ) : ℝ) := by
  have hV'mono : Monotone (fun j => V (min j n)) := by
    apply monotone_nat_of_le_succ
    intro j
    show V (min j n) ≤ V (min (j + 1) n)
    by_cases hj : j < n
    · rw [min_eq_left hj.le, min_eq_left (by omega)]
      have := (List.all_eq_true.mp hmono) j (List.mem_range.mpr hj)
      simpa using this
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  apply hw n U (fun j => V (min j n)) ((g : ℝ) / 4) _ hU hV'mono
  · intro j _ h2
    show _ ≤ V (min j n)
    rw [min_eq_left h2]; exact hrow j h2
  · intro j _ h2
    show _ ≤ V (min j n)
    rw [min_eq_left h2]; exact hcol j h2
  · positivity
  · intro v l hv hl
    have hV1 : V (min 1 n) = V 1 := by rw [min_eq_left hn]
    have hVm : V (min (min n (2 * v + 1 - 3 * l)) n) = V (min n (2 * v + 1 - 3 * l)) := by
      rw [min_eq_left (min_le_left _ _)]
    show ((2 * v + 1 - 2 * l : ℕ) : ℝ) * ((g : ℝ) / 4)
        + (V (min (min n (2 * v + 1 - 3 * l)) n) : ℝ) + (l : ℝ) * (V (min 1 n) : ℝ)
      ≤ ((wMax n V g : ℚ) : ℝ) * ((g : ℝ) / 4 + v)
    have hv' : v ≤ V 1 := by
      have : v ≤ V (min 1 n) := hv
      rwa [hV1] at this
    rw [hV1, hVm]
    have h := wTerm_le n V g hv' hl
    unfold wTerm at h
    have hD : (0 : ℚ) < ((g + 4 * v : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < g + 4 * v)
    rw [div_le_iff₀ hD] at h
    generalize 2 * v + 1 - 2 * l = A at h ⊢
    generalize V (min n (2 * v + 1 - 3 * l)) = B at h ⊢
    have hR : (((A * g + 4 * (B + l * V 1) : ℕ) : ℚ) : ℝ)
        ≤ ((wMax n V g * ((g + 4 * v : ℕ) : ℚ) : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at hR ⊢
    linarith

theorem weighted_sound (hw : WeightedStatement) {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) (V : ℕ → ℕ)
    (hrow : ∀ j, j ≤ n → topSum (rowCost U) j ≤ V j)
    (hcol : ∀ j, j ≤ n → topSum (colCost U) j ≤ V j)
    (hmono : monoOK n V = true) :
    OpBound (Dmat n U) ((weightedW n V : ℚ) : ℝ) := by
  unfold weightedW
  simp only [Rat.cast_min]
  have h := fun g hg => weighted_g hw hn U hU V hrow hcol hmono g hg
  exact opBound_min (h 4 (by norm_num)) (opBound_min (h 5 (by norm_num))
    (opBound_min (h 6 (by norm_num)) (opBound_min (h 7 (by norm_num)) (h 8 (by norm_num)))))

/-! ### The line types -/

theorem wstar_bound : (3 + Real.sqrt 17) / 2 ≤ ((WSTAR : ℚ) : ℝ) := by
  have h : Real.sqrt 17 ≤ 41234 / 10000 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  unfold WSTAR
  push_cast
  linarith

/-! ### The bound used by the checker -/

/-- The intermediate value `W1` in the definition of `WD`. -/
def W1 (n K : ℕ) (c : ℕ → ℕ) (cl : List ℕ) (lo hi : ℕ) : ℚ :=
  if (decide (n ≤ 41) && monoOK n (Vrec n lo hi K c (refinedB n K c lo))) = true then
    min (zeta (heavyZ cl hi)) (weightedW n (Vrec n lo hi K c (refinedB n K c lo)))
  else zeta (heavyZ cl hi)

theorem WD_eq (n K : ℕ) (c : ℕ → ℕ) (cl : List ℕ) (lo hi : ℕ) :
    WD n K c cl lo hi = if refinedB n K c lo = true then min (W1 n K c cl lo hi) WSTAR
      else W1 n K c cl lo hi := rfl

theorem WD_sound (hrec : RecursionStatement) (hw : WeightedStatement) (ht : TypesStatement)
    {n K : ℕ} {c : ℕ → ℕ} (hn : 1 ≤ n) (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1))
    {H lo hi : ℕ} (hrow : Side n K c (rowCost U) H) (hcol : Side n K c (colCost U) H)
    (hKn : K < n) (hlo : lo ≤ H) (hhi : H ≤ hi) {cl : List ℕ}
    (hcl : cl = (List.range' 1 K).map c) (hz : passes cl hi (heavyZ cl hi) = true) :
    OpBound (Dmat n U) ((WD n K c cl lo hi : ℚ) : ℝ) := by
  have h0 := heavy_sound hrec U hU hrow hcol hKn hhi hcl hz
  have h1 : OpBound (Dmat n U) ((W1 n K c cl lo hi : ℚ) : ℝ) := by
    unfold W1
    split_ifs with hcond
    · rw [Bool.and_eq_true] at hcond
      rw [Rat.cast_min]
      refine opBound_min h0 (weighted_sound hw hn U hU _ ?_ ?_ hcond.2)
      · exact hrow.top_le_V hKn hlo hhi _
          (fun hr j => refined_top _ (hrow.refined hlo hr).1 (hrow.refined hlo hr).2 j)
      · exact hcol.top_le_V hKn hlo hhi _
          (fun hr j => refined_top _ (hcol.refined hlo hr).1 (hcol.refined hlo hr).2 j)
    · exact h0
  rw [WD_eq]
  split_ifs with hr
  · rw [Rat.cast_min]
    refine opBound_min h1 ?_
    have := ht n U hU (hrow.refined hlo hr).1 (hcol.refined hlo hr).1 (hrow.refined hlo hr).2
      (hcol.refined hlo hr).2
    exact this.mono wstar_bound
  · exact h1

end Finite
end Minc24
