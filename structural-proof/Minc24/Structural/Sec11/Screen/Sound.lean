/-
Section 11, screening of the profiles: soundness of the checker.

From a matrix `U` with `per U ≤ D_n` we obtain (by the heavy-line lemma) the types of its rows,
the sorted list `L` of the type indices, and we show that `L` is one of the lists enumerated by
the checker, that the excess and the blocks are read off from `L`, and that the integer
inequality tested by `beats` contradicts the one-line bound.
-/
import Mathlib
import Minc24.Structural.Sec11.Screen.Checker

open Finset

namespace Minc24
namespace Structural
namespace Sec11
namespace Screen

/-! ### Completeness of the enumeration -/

theorem mem_gen (hi : ℕ) : ∀ (len lo : ℕ) (L : List ℕ), L.length = len →
    (∀ a ∈ L, lo ≤ a ∧ a < hi) → L.Pairwise (· ≤ ·) → L ∈ gen hi len lo := by
  intro len
  induction len with
  | zero =>
    intro lo L hL _ _
    rw [List.length_eq_zero_iff] at hL
    simp [gen, hL]
  | succ len ih =>
    intro lo L hL hmem hs
    match L, hL, hmem, hs with
    | a :: L', hL, hmem, hs =>
      rw [List.pairwise_cons] at hs
      simp only [gen, List.mem_flatMap, List.mem_map, List.mem_range']
      have ha := hmem a (by simp)
      refine ⟨a, ⟨a - lo, by omega, by omega⟩, L', ?_, rfl⟩
      refine ih a L' (by simpa using hL) (fun b hb => ⟨hs.1 b hb, (hmem b (by simp [hb])).2⟩) hs.2

/-! ### The row types -/

theorem tyOf_lt {t h : ℕ} (hv : t + 3 * h ≤ 4) : tyOf t h < 7 := by
  have : h ≤ 1 := by omega
  have : t ≤ 4 := by omega
  interval_cases h <;> interval_cases t <;> simp [tyOf] at hv ⊢

theorem tOf_tyOf {t h : ℕ} (hv : t + 3 * h ≤ 4) : tOf (tyOf t h) = t := by
  have : h ≤ 1 := by omega
  have : t ≤ 4 := by omega
  interval_cases h <;> interval_cases t <;> simp [tyOf, tOf] at hv ⊢

theorem hOf_tyOf {t h : ℕ} (hv : t + 3 * h ≤ 4) : hOf (tyOf t h) = h := by
  have : h ≤ 1 := by omega
  have : t ≤ 4 := by omega
  interval_cases h <;> interval_cases t <;> simp [tyOf, hOf] at hv ⊢

theorem two_le_tyOf {t h : ℕ} (hv : t + 3 * h ≤ 3) : 2 ≤ tyOf t h := by
  have : h ≤ 1 := by omega
  have : t ≤ 3 := by omega
  interval_cases h <;> interval_cases t <;> simp [tyOf] at hv ⊢

/-! ### The structure of a row with entries at most `3` -/

section Row
variable {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n)

theorem entry_le_three (hc : rowCost U i ≤ 4) (j : Fin n) : U i j ≤ 3 := by
  by_contra hcon
  have h4 : 4 ≤ U i j := by omega
  have h1 : (U i j).choose 2 ≤ rowCost U i :=
    Finset.single_le_sum (f := fun j => (U i j).choose 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h2 : Nat.choose 4 2 ≤ (U i j).choose 2 := Nat.choose_le_choose 2 h4
  have h3 : Nat.choose 4 2 = 6 := by decide
  omega

variable (hle : ∀ j, U i j ≤ 3)
include hle

theorem rowCost_eq : rowCost U i = #{j | U i j = 2} + 3 * #{j | U i j = 3} := by
  have h : ∀ j, (U i j).choose 2
      = (if U i j = 2 then 1 else 0) + 3 * (if U i j = 3 then 1 else 0) := by
    intro j
    have := hle j
    interval_cases U i j <;> simp [Nat.choose]
  simp only [rowCost, h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem rowSum_eq :
    ∑ j, U i j = #{j | U i j = 1} + 2 * #{j | U i j = 2} + 3 * #{j | U i j = 3} := by
  have h : ∀ j, U i j = (if U i j = 1 then 1 else 0) + 2 * (if U i j = 2 then 1 else 0)
      + 3 * (if U i j = 3 then 1 else 0) := by
    intro j
    have := hle j
    interval_cases U i j <;> simp
  conv_lhs => rw [Finset.sum_congr rfl fun j _ => h j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem rowExcess_eq : ∑ j, (U i j - 1) = #{j | U i j = 2} + 2 * #{j | U i j = 3} := by
  have h : ∀ j, U i j - 1 = (if U i j = 2 then 1 else 0) + 2 * (if U i j = 3 then 1 else 0) := by
    intro j
    have := hle j
    interval_cases U i j <;> simp
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem rowCard_eq :
    n = #{j | U i j = 0} + #{j | U i j = 1} + #{j | U i j = 2} + #{j | U i j = 3} := by
  have h : ∀ j : Fin n, 1 = (if U i j = 0 then 1 else 0) + (if U i j = 1 then 1 else 0)
      + (if U i j = 2 then 1 else 0) + (if U i j = 3 then 1 else 0) := by
    intro j
    have := hle j
    interval_cases U i j <;> simp
  have h2 : ∑ _j : Fin n, 1 = n := by simp
  conv_lhs => rw [← h2, Finset.sum_congr rfl fun j _ => h j]
  simp only [Finset.sum_add_distrib, Finset.sum_boole]
  simp

theorem rowSupp_eq (hsum : ∑ j, U i j = n - 1) (hn : 1 ≤ n) :
    #{j | U i j ≠ 0} = n - 1 - (#{j | U i j = 2} + 2 * #{j | U i j = 3}) ∧
    #{j | U i j = 1} = n - 1 - 2 * #{j | U i j = 2} - 3 * #{j | U i j = 3} := by
  have h1 := rowSum_eq U i hle
  have h2 := rowCard_eq U i hle
  have h3 : #{j | U i j ≠ 0} + #{j | U i j = 0} = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => U i j ≠ 0)
    simpa using this
  omega

end Row

/-! ### The product of the factors `G` -/

/-- The product `∏_p G(min (d - p) s_p)` as a real number. -/
noncomputable def gprodR : ℕ → List ℕ → ℝ
  | _, [] => 1
  | d, s :: ss => gur (min d s) * gprodR (d - 1) ss

theorem zipIdx_prod {α : Type*} (s : α → ℕ) (c : ℕ) : ∀ (l : List α) (k : ℕ),
    ((l.zipIdx k).map fun p => gur (min (c - p.2) (s p.1))).prod = gprodR (c - k) (l.map s) := by
  intro l
  induction l with
  | nil => intro k; simp [gprodR]
  | cons a l ih =>
    intro k
    simp only [List.zipIdx_cons, List.map_cons, List.prod_cons, gprodR]
    rw [ih (k + 1), Nat.sub_add_eq]

theorem gur_eq_div (m : ℕ) : gur m = ((m - 1 : ℕ) : ℝ) ^ (m - 1) / (m : ℝ) ^ (m - 1) := by
  cases m with
  | zero => simp [gur]
  | succ m =>
    rw [gur, Nat.add_sub_cancel, div_pow]
    push_cast
    ring

theorem pow_pred_pos (m : ℕ) : 0 < m ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m => positivity

theorem gprod_den_pos : ∀ (ss : List ℕ) (d : ℕ), 0 < (gprod d ss).2 := by
  intro ss
  induction ss with
  | nil => intro d; simp [gprod]
  | cons s ss ih =>
    intro d
    simp only [gprod]
    exact Nat.mul_pos (pow_pred_pos _) (ih _)

theorem gprodR_eq : ∀ (ss : List ℕ) (d : ℕ),
    gprodR d ss = ((gprod d ss).1 : ℝ) / ((gprod d ss).2 : ℝ) := by
  intro ss
  induction ss with
  | nil => intro d; simp [gprod, gprodR]
  | cons s ss ih =>
    intro d
    simp only [gprod, gprodR]
    rw [ih, gur_eq_div]
    push_cast
    rw [div_mul_div_comm]

/-! ### The factor of the first row -/

/-- `((k - u)/k)^(k - u)`: the `k`-th power of the factor of an entry `u`. -/
noncomputable def Fent (k u : ℕ) : ℝ := (((k - u : ℕ) : ℝ) / k) ^ (k - u)

theorem rpow_entry {k u : ℕ} (hk : 0 < k) (hu : u ≤ k) :
    ((1 - (u : ℝ) / k) ^ (1 - (u : ℝ) / k)) ^ k = Fent k u := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 - (u : ℝ) / k = ((k - u : ℕ) : ℝ) / k := by
    rw [Nat.cast_sub hu]
    field_simp
  have h0 : (0 : ℝ) ≤ ((k - u : ℕ) : ℝ) / k := by positivity
  rw [h1, ← Real.rpow_mul_natCast h0, div_mul_cancel₀ _ hk'.ne', Real.rpow_natCast, Fent]

theorem Fent_zero {k : ℕ} (hk : 0 < k) : Fent k 0 = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [Fent, hk']

theorem prod_ite_one_eq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (c : ℝ) :
    ∏ j, (if p j then c else 1) = c ^ #{j | p j} := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem prod_Fent {n : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) (hle : ∀ j, U i j ≤ 3)
    {k : ℕ} (hk : 0 < k) :
    ∏ j, Fent k (U i j)
      = Fent k 1 ^ #{j | U i j = 1} * Fent k 2 ^ #{j | U i j = 2} * Fent k 3 ^ #{j | U i j = 3} := by
  have h : ∀ j, Fent k (U i j) = (if U i j = 1 then Fent k 1 else 1)
      * (if U i j = 2 then Fent k 2 else 1) * (if U i j = 3 then Fent k 3 else 1) := by
    intro j
    have := hle j
    interval_cases U i j <;> simp [Fent_zero hk]
  simp only [h, Finset.prod_mul_distrib, prod_ite_one_eq]

theorem Fent_pow (k u e : ℕ) :
    Fent k u ^ e = ((k - u : ℕ) : ℝ) ^ ((k - u) * e) / (k : ℝ) ^ ((k - u) * e) := by
  rw [Fent, ← pow_mul, div_pow]

theorem cross {K a1 a2 a3 N M D : ℝ} (hK : 0 < K) (hM : 0 < M) (e0 e1 e2 e3 k : ℕ)
    (h : K ^ e0 * (N / M) ^ k * (a1 ^ e1 / K ^ e1 * (a2 ^ e2 / K ^ e2) * (a3 ^ e3 / K ^ e3))
      ≤ D ^ k) :
    K ^ e0 * a1 ^ e1 * a2 ^ e2 * a3 ^ e3 * N ^ k ≤ D ^ k * K ^ (e1 + e2 + e3) * M ^ k := by
  have h1 : K ^ e0 * (N / M) ^ k * (a1 ^ e1 / K ^ e1 * (a2 ^ e2 / K ^ e2) * (a3 ^ e3 / K ^ e3))
      = (K ^ e0 * a1 ^ e1 * a2 ^ e2 * a3 ^ e3 * N ^ k) / (K ^ (e1 + e2 + e3) * M ^ k) := by
    rw [div_pow, pow_add, pow_add]
    field_simp
  rw [h1, div_le_iff₀ (by positivity)] at h
  linarith

/-! ### The one-line bound in integers -/

/-- If the integer inequality tested by the checker holds for the first row `i₀`, the one-line
bound gives `per U > D`. -/
theorem per_gt_of_beats (h1 : OneLineStatement) {n : ℕ} (hn : 4 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℕ) (hU : LineSum U (n - 1)) (hle : ∀ i j, U i j ≤ 3)
    (σ : List (Fin n)) (hσ : σ.Nodup) (hσall : ∀ i, i ∈ σ) (hσlen : σ.length = n)
    (i₀ : Fin n) (e : Fin n → ℕ) (hsupp : ∀ i, #{j | U i j ≠ 0} = n - 1 - e i)
    (D : ℕ)
    (hbeat : D ^ (n - 1) * (n - 1) ^ ((n - 1 - 1) * (n - 1 - 2 * #{j | U i₀ j = 2}
          - 3 * #{j | U i₀ j = 3}) + (n - 1 - 2) * #{j | U i₀ j = 2}
          + (n - 1 - 3) * #{j | U i₀ j = 3})
        * (gprod (n - 1) ((σ.erase i₀).map fun i => n - 1 - e i)).2 ^ (n - 1)
      < (n - 1) ^ (n * (n - 1)) * (n - 1 - 1) ^ ((n - 1 - 1) * (n - 1 - 2 * #{j | U i₀ j = 2}
          - 3 * #{j | U i₀ j = 3})) * (n - 1 - 2) ^ ((n - 1 - 2) * #{j | U i₀ j = 2})
        * (n - 1 - 3) ^ ((n - 1 - 3) * #{j | U i₀ j = 3})
        * (gprod (n - 1) ((σ.erase i₀).map fun i => n - 1 - e i)).1 ^ (n - 1)) :
    D < U.permanent := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨k, hk⟩ : ∃ k, k = n - 1 := ⟨_, rfl⟩
  rw [← hk] at hbeat hU hsupp
  have hk3 : 3 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set A : Matrix (Fin n) (Fin n) ℝ := fun i j => (U i j : ℝ) / k with hA
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => div_nonneg (Nat.cast_nonneg _) hk0.le
  have hrow : ∀ i, ∑ j, A i j = 1 := fun i => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.1 i, div_self hk0.ne']
  have hcol : ∀ j, ∑ i, A i j = 1 := fun j => by
    simp only [hA]
    rw [← Finset.sum_div, ← Nat.cast_sum, hU.2 j, div_self hk0.ne']
  have hperA : A.permanent = (U.permanent : ℝ) / (k : ℝ) ^ n := by
    simp only [Matrix.permanent, hA]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set l := σ.erase i₀ with hl
  have hlnd : l.Nodup := hσ.erase i₀
  have hlmem : ∀ i, i ∈ l ↔ i ≠ i₀ := fun i => by
    rw [hl, hσ.mem_erase_iff]
    simp [hσall i]
  have hllen : l.length = k := by
    rw [hl, List.length_erase_of_mem (hσall i₀), hσlen, hk]
  have hmain := h1 n A i₀ l hA0 hrow hcol (by omega) hlnd hlmem
  -- the product of the factors `G`
  have hsuppA : ∀ i, supp A i = k - e i := fun i => by
    rw [← hsupp i, supp]
    congr 1
    ext j
    simp [hA, hk0.ne']
  have hG : (l.zipIdx.map fun p => gur (min (l.length - p.2) (supp A p.1))).prod
      = ((gprod k (l.map fun i => k - e i)).1 : ℝ) / ((gprod k (l.map fun i => k - e i)).2 : ℝ) := by
    rw [zipIdx_prod (supp A) l.length l 0, Nat.sub_zero, hllen, ← gprodR_eq]
    congr 1
    exact List.map_congr_left fun i _ => hsuppA i
  set g := gprod k (l.map fun i => k - e i) with hg
  have hg2 : (0 : ℝ) < (g.2 : ℝ) := by exact_mod_cast gprod_den_pos _ _
  -- the factor of the first row
  set R := ∏ j, (1 - A i₀ j) ^ (1 - A i₀ j) with hR
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by
    have : A i₀ j ≤ 1 := by
      rw [← hrow i₀]
      exact Finset.single_le_sum (fun j _ => hA0 i₀ j) (Finset.mem_univ j)
    linarith) _
  have hones := (rowSupp_eq U i₀ (hle i₀) (by rw [hU.1 i₀, hk]) (by omega)).2
  rw [← hk] at hones
  have hRk : R ^ k = Fent k 1 ^ (k - 2 * #{j | U i₀ j = 2} - 3 * #{j | U i₀ j = 3})
      * Fent k 2 ^ #{j | U i₀ j = 2} * Fent k 3 ^ #{j | U i₀ j = 3} := by
    rw [hR, ← Finset.prod_pow, ← hones, ← prod_Fent U i₀ (hle i₀) (by omega)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact rpow_entry (by omega) (le_trans (hle i₀ j) hk3)
  set t := #{j | U i₀ j = 2} with ht
  set h := #{j | U i₀ j = 3} with hh
  rw [hG, hperA] at hmain
  have hD : (U.permanent : ℝ) ≤ D := by exact_mod_cast hcon
  have h5 : (k : ℝ) ^ n * ((g.1 : ℝ) / g.2 * R) ≤ D := by
    have : (g.1 : ℝ) / g.2 * R ≤ (D : ℝ) / (k : ℝ) ^ n :=
      hmain.trans (div_le_div_of_nonneg_right hD (pow_pos hk0 n).le)
    rw [le_div_iff₀ (pow_pos hk0 n)] at this
    linarith
  have h6 : ((k : ℝ) ^ n * ((g.1 : ℝ) / g.2 * R)) ^ k ≤ (D : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h5 k
  rw [mul_pow, mul_pow, ← pow_mul, hRk, Fent_pow, Fent_pow, Fent_pow, ← mul_assoc] at h6
  have h7 := cross hk0 hg2 _ _ _ _ _ h6
  have h8 : k ^ (n * k) * (k - 1) ^ ((k - 1) * (k - 2 * t - 3 * h)) * (k - 2) ^ ((k - 2) * t)
      * (k - 3) ^ ((k - 3) * h) * g.1 ^ k
      ≤ D ^ k * k ^ ((k - 1) * (k - 2 * t - 3 * h) + (k - 2) * t + (k - 3) * h) * g.2 ^ k := by
    exact_mod_cast h7
  exact absurd hbeat (not_lt.mpr h8)

/-! ### Blocks -/

theorem exists_inj_of_count {ι β : Type*} [DecidableEq ι] [DecidableEq β] (g : ι → β) :
    ∀ (b : List β) (S : Finset ι), (∀ τ ∈ b, b.count τ ≤ #{i ∈ S | g i = τ}) →
      ∃ ρ : Fin b.length → ι, Function.Injective ρ ∧ (∀ a, ρ a ∈ S) ∧ ∀ a, g (ρ a) = b.get a := by
  intro b
  induction b with
  | nil =>
    intro S _
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | cons τ b ih =>
    intro S hS
    have h1 : 0 < #{i ∈ S | g i = τ} := by
      have := hS τ (by simp)
      simp only [List.count_cons_self] at this
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    rw [Finset.mem_filter] at hi
    have hS' : ∀ τ' ∈ b, b.count τ' ≤ #{j ∈ S.erase i | g j = τ'} := by
      intro τ' hτ'
      have h2 := hS τ' (List.mem_cons_of_mem _ hτ')
      by_cases heq : τ' = τ
      · subst heq
        have h3 : #{j ∈ S.erase i | g j = τ'} = #{j ∈ S | g j = τ'} - 1 := by
          rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hi.1, hi.2])]
        rw [List.count_cons_self] at h2
        omega
      · have h3 : #{j ∈ S.erase i | g j = τ'} = #{j ∈ S | g j = τ'} := by
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
          simp only [Finset.mem_filter, not_and]
          intro _ h4
          exact heq (h4.symm.trans hi.2)
        rw [List.count_cons_of_ne (Ne.symm heq)] at h2
        omega
    obtain ⟨ρ, hinj, hmem, hg⟩ := ih (S.erase i) hS'
    refine ⟨Fin.cons i ρ, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨?_, hinj⟩
      rintro ⟨a, ha⟩
      have := hmem a
      rw [ha] at this
      exact Finset.notMem_erase _ _ this
    · intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · simpa using hi.1
      · simpa using Finset.mem_of_mem_erase (hmem a)
    · intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · simpa using hi.2
      · simpa using hg a

/-! ### Soundness of the checker -/

theorem card_filter_eq_countP {n : ℕ} (q : Fin n → Bool) :
    #{i | q i = true} = (List.finRange n).countP q := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp

/-- The screening at order `n` follows from the evaluation of the checker. -/
theorem screen_of_check (h1 : OneLineStatement) (h2 : HeavyLineStatement) (n lo : ℕ)
    (bs : List (List (ℕ × ℕ))) (hn4 : 4 ≤ n) (hn11 : n ≤ 11)
    (hlo : ∀ t h, 2 * (t + 3 * h) < n - 1 → lo ≤ tyOf t h)
    (hcheck : checkAll n lo (numDerangements n) bs = true) : ScreenStatement n bs := by
  intro U hU hper
  -- the rows are light
  have hcost : ∀ i, 2 * rowCost U i < n - 1 := by
    intro i
    by_contra hcon
    exact absurd (h2 n U i (by omega) hU (by omega)) (not_lt.mpr hper)
  have hle : ∀ i j, U i j ≤ 3 := fun i j => entry_le_three U i (by have := hcost i; omega) j
  set t : Fin n → ℕ := fun i => #{j | U i j = 2} with ht
  set h : Fin n → ℕ := fun i => #{j | U i j = 3} with hh
  have hth : ∀ i, t i + 3 * h i = rowCost U i := fun i => (rowCost_eq U i (hle i)).symm
  have hv : ∀ i, t i + 3 * h i ≤ 4 := fun i => by have := hcost i; have := hth i; omega
  set ty : Fin n → ℕ := fun i => tyOf (t i) (h i) with hty
  have htOf : ∀ i, tOf (ty i) = t i := fun i => tOf_tyOf (hv i)
  have hhOf : ∀ i, hOf (ty i) = h i := fun i => hOf_tyOf (hv i)
  -- the sorted list of rows
  set σ := (List.finRange n).mergeSort (fun i j => decide (ty i ≤ ty j)) with hσ
  have hσperm : σ.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hσnd : σ.Nodup := hσperm.nodup_iff.mpr (List.nodup_finRange n)
  have hσall : ∀ i, i ∈ σ := fun i => hσperm.mem_iff.mpr (List.mem_finRange i)
  have hσlen : σ.length = n := by rw [hσperm.length_eq, List.length_finRange]
  have hσsort : σ.Pairwise (fun i j => ty i ≤ ty j) := by
    have := List.pairwise_mergeSort (le := fun i j : Fin n => decide (ty i ≤ ty j))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) (List.finRange n)
    simpa using this
  set L := σ.map ty with hL
  have hLsort : L.Pairwise (· ≤ ·) := by
    rw [hL, List.pairwise_map]
    exact hσsort
  have hLgen : L ∈ gen 7 n lo := by
    refine mem_gen 7 n lo L (by rw [hL, List.length_map, hσlen]) ?_ hLsort
    intro a ha
    rw [hL, List.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact ⟨hlo _ _ (by have := hcost i; have := hth i; omega), tyOf_lt (hv i)⟩
  have hgood : good n (numDerangements n) bs L = true := by
    rw [checkAll, List.all_eq_true] at hcheck
    exact hcheck L hLgen
  simp only [good, Bool.or_eq_true, decide_eq_true_eq] at hgood
  rcases hgood with (hexcl | hex) | hblk
  rotate_left
  · -- small excess
    left
    have h3 : excess U = excessOf L := by
      rw [excessOf, hL, List.map_map, (hσperm.map _).sum_eq, ← Fin.sum_univ_def, excess]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rowExcess_eq U i (hle i), Function.comp_apply, exOf, htOf, hhOf]
    omega
  · -- a block
    right
    rw [List.any_eq_true] at hblk
    obtain ⟨b, hb, hcb⟩ := hblk
    refine ⟨b, hb, ?_⟩
    rw [containsBlock, List.all_eq_true] at hcb
    have hcount : ∀ τ ∈ b, b.count τ ≤ #{i ∈ (Finset.univ : Finset (Fin n)) | (t i, h i) = τ} := by
      intro τ hτ
      have h3 := hcb τ hτ
      rw [decide_eq_true_eq, hL, List.countP_map, hσperm.countP_eq, ← card_filter_eq_countP] at h3
      refine h3.trans (le_of_eq ?_)
      congr 1
      ext i
      simp [htOf, hhOf]
    obtain ⟨ρ, hinj, -, hρ⟩ := exists_inj_of_count (fun i : Fin n => (t i, h i)) b Finset.univ hcount
    refine ⟨ρ, hinj, fun a => ⟨?_, ?_, hle (ρ a)⟩⟩
    · exact congrArg Prod.fst (hρ a)
    · exact congrArg Prod.snd (hρ a)
  · -- excluded by the one-line bound
    exfalso
    rw [excluded, List.any_eq_true] at hexcl
    obtain ⟨a, -, ha⟩ := hexcl
    rw [Bool.and_eq_true] at ha
    obtain ⟨haL, hbeat⟩ := ha
    have haL' : a ∈ L := by simpa using haL
    rw [hL, List.mem_map] at haL'
    obtain ⟨i₀, -, rfl⟩ := haL'
    have hsupp : ∀ i, #{j | U i j ≠ 0} = n - 1 - exOf (ty i) := fun i => by
      rw [(rowSupp_eq U i (hle i) (hU.1 i) (by omega)).1, exOf, htOf, hhOf]
    have herase : (σ.erase i₀).map ty = L.erase (ty i₀) := by
      have hp1 : (σ.map ty).Perm (ty i₀ :: (σ.erase i₀).map ty) :=
        (List.perm_cons_erase (hσall i₀)).map ty
      have hp2 : L.Perm (ty i₀ :: L.erase (ty i₀)) :=
        List.perm_cons_erase (List.mem_map_of_mem (hσall i₀))
      have hp3 : ((σ.erase i₀).map ty).Perm (L.erase (ty i₀)) := (hp1.symm.trans hp2).cons_inv
      refine hp3.eq_of_pairwise' (r := (· ≤ ·)) ?_ (hLsort.sublist List.erase_sublist)
      rw [List.pairwise_map]
      exact hσsort.sublist List.erase_sublist
    have hmap : ((σ.erase i₀).map fun i => n - 1 - exOf (ty i))
        = (L.erase (ty i₀)).map fun b => n - 1 - exOf b := by
      rw [← herase, List.map_map]
      rfl
    simp only [beats, decide_eq_true_eq, htOf, hhOf, ← hmap] at hbeat
    exact absurd (per_gt_of_beats h1 hn4 U hU hle σ hσnd hσall hσlen i₀ (fun i => exOf (ty i))
      hsupp (numDerangements n) hbeat) (not_lt.mpr hper)

end Screen
end Sec11
end Structural
end Minc24
