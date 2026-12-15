/-
Section 11, blocks: soundness of the test `reducesInv` (and hence of `reduces`).
-/
import Minc24.Structural.Sec11.Sigs.Reduce

namespace Minc24
namespace Structural
namespace Sec11
namespace Sig

open Finset

/-! ## Digits -/

theorem digits_inj (H : ℕ) (hH : 0 < H) :
    ∀ (r : ℕ) (y y' : ℕ → ℕ), (∀ a < r, y a < H) → (∀ a < r, y' a < H) →
      ∑ a ∈ range r, y a * H ^ a = ∑ a ∈ range r, y' a * H ^ a → ∀ a < r, y a = y' a := by
  intro r
  induction r with
  | zero => intro y y' _ _ _ a ha; omega
  | succ r ih =>
    intro y y' hy hy' hs a ha
    have e : ∀ f : ℕ → ℕ, ∑ a ∈ range r, f (a + 1) * H ^ (a + 1)
        = H * ∑ a ∈ range r, f (a + 1) * H ^ a := by
      intro f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_range_succ', Finset.sum_range_succ', e, e, pow_zero, mul_one, mul_one] at hs
    have h0 : y 0 = y' 0 := by
      have := congrArg (· % H) hs
      simp only [Nat.mul_add_mod] at this
      rwa [Nat.mod_eq_of_lt (hy 0 (by omega)), Nat.mod_eq_of_lt (hy' 0 (by omega))] at this
    have hA : ∑ a ∈ range r, y (a + 1) * H ^ a = ∑ a ∈ range r, y' (a + 1) * H ^ a := by
      rw [h0] at hs
      exact Nat.eq_of_mul_eq_mul_left hH (Nat.add_right_cancel hs)
    cases a with
    | zero => exact h0
    | succ a =>
      exact ih (fun a => y (a + 1)) (fun a => y' (a + 1)) (fun a ha => hy _ (by omega))
        (fun a ha => hy' _ (by omega)) hA a (by omega)

theorem digits_lt (H : ℕ) :
    ∀ (r : ℕ) (y : ℕ → ℕ), (∀ a < r, y a < H) → ∑ a ∈ range r, y a * H ^ a < H ^ r := by
  intro r
  induction r with
  | zero => intro y _; simp
  | succ r ih =>
    intro y hy
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih y fun a ha => hy a (by omega)
    have h2 : y r * H ^ r + H ^ r ≤ H ^ r * H := by
      have : (y r + 1) * H ^ r ≤ H * H ^ r := Nat.mul_le_mul_right _ (hy r (by omega))
      rw [mul_comm (H ^ r) H]
      linarith [this]
    omega

theorem sum_fin_weights {r : ℕ} (H : ℕ) (y : Fin r → ℕ) :
    ∑ a : Fin r, H ^ (a : ℕ) * y a
      = ∑ a ∈ range r, (if h : a < r then y ⟨a, h⟩ else 0) * H ^ a := by
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  simp only [ha, dite_true]
  ring

theorem digits_inj_fin {r : ℕ} (H : ℕ) (hH : 0 < H) (y y' : Fin r → ℕ) (hy : ∀ a, y a < H)
    (hy' : ∀ a, y' a < H)
    (hs : ∑ a : Fin r, H ^ (a : ℕ) * y a = ∑ a : Fin r, H ^ (a : ℕ) * y' a) (a : Fin r) :
    y a = y' a := by
  rw [sum_fin_weights, sum_fin_weights] at hs
  have := digits_inj H hH r _ _ (fun a ha => by simp only [ha, dite_true]; exact hy _)
    (fun a ha => by simp only [ha, dite_true]; exact hy' _) hs a a.2
  simpa using this

theorem digits_lt_fin {r : ℕ} (H : ℕ) (y : Fin r → ℕ) (hy : ∀ a, y a < H) :
    ∑ a : Fin r, H ^ (a : ℕ) * y a < H ^ r := by
  rw [sum_fin_weights]
  exact digits_lt H r _ fun a ha => by simp only [ha, dite_true]; exact hy _

/-! ## The histogram is injective -/

/-- `∑ H ^ c` over the elements `c` of the list. -/
def psum (H : ℕ) (L : List ℕ) : ℕ := (L.map fun c => H ^ c).sum

theorem psum_cons (H x : ℕ) (L : List ℕ) : psum H (x :: L) = H ^ x + psum H L := rfl

theorem psum_eq_sum_count (H C : ℕ) (L : List ℕ) (hL : ∀ c ∈ L, c < C) :
    psum H L = ∑ c ∈ range C, L.count c * H ^ c := by
  induction L with
  | nil => simp [psum]
  | cons x L ih =>
    have hx : x < C := hL x List.mem_cons_self
    have ih' := ih fun c hc => hL c (List.mem_cons_of_mem _ hc)
    unfold psum at ih' ⊢
    rw [List.map_cons, List.sum_cons, ih']
    simp only [List.count_cons, add_mul, Finset.sum_add_distrib, beq_iff_eq]
    rw [add_comm]
    congr 1
    simp [hx]

theorem psum_inj (H : ℕ) (L1 L2 : List ℕ) (h1 : ∀ c, L1.count c < H) (h2 : ∀ c, L2.count c < H)
    (hs : psum H L1 = psum H L2) : L1.Perm L2 := by
  have hH : 0 < H := by have := h1 0; omega
  set C := L1.sum + L2.sum + 1 with hC
  have hL1 : ∀ c ∈ L1, c < C := fun c hc => by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) c hc
    omega
  have hL2 : ∀ c ∈ L2, c < C := fun c hc => by
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) c hc
    omega
  rw [psum_eq_sum_count H C L1 hL1, psum_eq_sum_count H C L2 hL2] at hs
  rw [List.perm_iff_count]
  intro c
  by_cases hc : c < C
  · exact digits_inj H hH C _ _ (fun a _ => h1 a) (fun a _ => h2 a) hs c hc
  · rw [List.count_eq_zero.2 fun h => hc (hL1 c h), List.count_eq_zero.2 fun h => hc (hL2 c h)]

theorem psum_ofFn (H n : ℕ) (c : ℕ → ℕ) :
    psum H (List.ofFn fun j : Fin n => c j) = ∑ j ∈ range n, H ^ c j := by
  unfold psum
  rw [List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  rfl

/-! ## The packed rows -/

theorem enc_spec (W : ℕ) (hW : 4 ≤ W) :
    ∀ (row : List ℕ) (n : ℕ), W ^ n ≤ enc W row → enc W row < 2 * W ^ n →
      (∀ j < n, row.getD j 0 ≤ 3) ∧ enc W row = W ^ n + ∑ j ∈ range n, row.getD j 0 * W ^ j := by
  intro row
  induction row with
  | nil =>
    intro n h1 _
    rw [enc_nil] at h1 ⊢
    have hn : n = 0 := by
      by_contra hn
      have : W ≤ W ^ n := Nat.le_self_pow hn W
      omega
    subst hn
    simp
  | cons x xs ih =>
    intro n h1 h2
    rw [enc_cons] at h1 h2 ⊢
    by_cases hx : x ≤ 3
    · simp only [hx, ite_true] at h1 h2 ⊢
      cases n with
      | zero =>
        simp only [pow_zero] at h1 h2
        refine ⟨fun j hj => by omega, ?_⟩
        simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
        omega
      | succ n =>
        rw [pow_succ] at h1 h2
        have hp : 0 < W ^ n := Nat.pow_pos (by omega)
        have h3 : W ^ n ≤ enc W xs := by
          by_contra hlt
          have : (enc W xs + 1) * W ≤ W ^ n * W := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have h4 : enc W xs < 2 * W ^ n := by
          by_contra hge
          have : 2 * W ^ n * W ≤ enc W xs * W := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        obtain ⟨hd, he⟩ := ih n h3 h4
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa using hx
          | succ j => simpa using hd j (by omega)
        · rw [Finset.sum_range_succ', he]
          simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
          rw [mul_add, Finset.mul_sum]
          have : ∀ j ∈ range n, W * (xs.getD j 0 * W ^ j) = xs.getD j 0 * (W ^ j * W) :=
            fun j _ => by ring
          rw [Finset.sum_congr rfl this]
          ring
    · simp only [hx, ite_false] at h1
      have hp : 0 < W ^ n := Nat.pow_pos (by omega)
      omega

theorem hist_spec (H W : ℕ) (hW : 0 < W) :
    ∀ (n : ℕ) (c : ℕ → ℕ) (T acc : ℕ), (∀ j < n, c j < W) →
      hist H W n (∑ j ∈ range n, c j * W ^ j + W ^ n * T) acc = acc + ∑ j ∈ range n, H ^ c j := by
  intro n
  induction n with
  | zero => intro c T acc _; simp [hist_zero]
  | succ n ih =>
    intro c T acc hc
    have e : ∑ j ∈ range (n + 1), c j * W ^ j + W ^ (n + 1) * T
        = c 0 + W * (∑ j ∈ range n, c (j + 1) * W ^ j + W ^ n * T) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      have : ∀ j ∈ range n, c (j + 1) * W ^ (j + 1) = W * (c (j + 1) * W ^ j) :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl this]
      ring
    rw [hist_succ, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0 (by omega)),
      Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (hc 0 (by omega)), Nat.zero_add,
      ih (fun j => c (j + 1)) T _ (fun j hj => hc _ (by omega)), Finset.sum_range_succ' (fun j => H ^ c j)]
    ring

theorem bkey_spec (n H W Wn W2n : ℕ) :
    ∀ (rows : List (List ℕ)) (ψ : List ℕ) (K P : ℕ), (bkey n H W Wn W2n rows ψ K P).1 ≠ 0 →
      rows.length = ψ.length ∧ (∀ row ∈ rows, Wn ≤ enc W row ∧ enc W row < W2n) ∧
      bkey n H W Wn W2n rows ψ K P =
        (hist H W n (K + ((rows.zip ψ).map fun q => 4 ^ q.2 * enc W q.1).sum) 0 + 1,
          P + psum H ψ) := by
  intro rows
  induction rows with
  | nil =>
    intro ψ K P h
    cases ψ with
    | nil => exact ⟨rfl, by simp, by simp [bkey_nil_nil, psum]⟩
    | cons x ψ => rw [bkey_nil_cons] at h; exact absurd rfl h
  | cons row rows ih =>
    intro ψ K P h
    cases ψ with
    | nil => rw [bkey_cons_nil] at h; exact absurd rfl h
    | cons x ψ =>
      rw [bkey_cons_cons] at h ⊢
      by_cases hv : Wn ≤ enc W row ∧ enc W row < W2n
      · simp only [hv, and_self, ite_true] at h ⊢
        obtain ⟨h1, h2, h3⟩ := ih ψ _ _ h
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hv
          · exact h2 r hr
        · rw [h3, List.zip_cons_cons, List.map_cons, List.sum_cons, psum_cons, Nat.add_assoc,
            Nat.add_assoc]
      · simp only [hv, ite_false] at h
        exact absurd rfl h

/-! ## Sums over zipped lists -/

theorem sum_zip_map {α β : Type} (f : α → β → ℕ) (d1 : α) (d2 : β) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      ((l1.zip l2).map fun q => f q.1 q.2).sum
        = ∑ a ∈ range l1.length, f (l1.getD a d1) (l2.getD a d2) := by
  intro l1
  induction l1 with
  | nil => intro l2 _; simp
  | cons x l1 ih =>
    intro l2 h
    cases l2 with
    | nil => simp at h
    | cons y l2 =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih l2 (by simpa using h),
        List.length_cons, Finset.sum_range_succ']
      simp [add_comm]

theorem lane_decomp (r n W : ℕ) (w : ℕ → ℕ) (x : ℕ → ℕ → ℕ) :
    ∑ a ∈ range r, w a * (W ^ n + ∑ j ∈ range n, x a j * W ^ j)
      = ∑ j ∈ range n, (∑ a ∈ range r, w a * x a j) * W ^ j + W ^ n * ∑ a ∈ range r, w a := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  · exact Finset.sum_congr rfl fun a _ => by ring

end Sig

open Sig Finset in
/-- Soundness of `reducesInv`. -/
theorem reducesInv_sound (n : ℕ) (B B' : List (List ℕ)) (ψ : List ℕ)
    (h : reducesInv n B B' ψ = true) {r : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n)
    (hρ : Function.Injective ρ) (hB : IsBlock U ρ B) :
    ∃ (σ : Equiv.Perm (Fin n)) (ρ' : Fin r → Fin n), Function.Injective ρ' ∧
      IsBlock (U.submatrix id σ) ρ' B' := by
  obtain ⟨hBlen, hBU⟩ := hB
  subst hBlen
  have hrn : B.length ≤ n := by simpa using Fintype.card_le_of_injective ρ hρ
  unfold reducesInv at h
  rw [keyEq_iff] at h
  obtain ⟨hk1, hkeq⟩ := h
  have hk2 := hk1
  rw [hkeq] at hk2
  obtain ⟨hlen1, hval1, hkey1⟩ := bkey_spec _ _ _ _ _ B ψ 0 0 hk1
  obtain ⟨-, hval2, hkey2⟩ := bkey_spec _ _ _ _ _ B' (idx B' 0) 0 0 hk2
  rw [hkey1, hkey2, Prod.mk.injEq] at hkeq
  obtain ⟨hhist, hP⟩ := hkeq
  have hidx : idx B' 0 = List.range B'.length := by rw [idx_eq, List.range_eq_range']
  rw [hidx] at hP hhist
  simp only [Nat.zero_add, Nat.pow_eq, Nat.mul_eq] at hhist hP hval1 hval2
  clear hk1 hk2 hkey1 hkey2
  -- notation
  generalize hHdef : Nat.succ (Nat.succ n) = H at *
  have hHn : n + 2 = H := hHdef
  generalize hW : 4 ^ n = W at *
  -- `ψ` is a permutation of `0, …, B'.length - 1`
  have hψ : ψ.Perm (List.range B'.length) := by
    refine psum_inj H _ _ (fun c => ?_) (fun c => ?_) hP
    · have := List.count_le_length (a := c) (l := ψ); omega
    · have := List.nodup_iff_count_le_one.1 (List.nodup_range (n := B'.length)) c; omega
  have hlen2 : B'.length = B.length := by
    have := hψ.length_eq
    rw [List.length_range] at this
    omega
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin B.length),
      ∀ a : Fin B.length, ψ.getD a 0 = (τ a : ℕ) := by
    apply exists_perm_of_ofFn_perm (fun a : Fin B.length => ψ.getD a 0)
      (fun a : Fin B.length => (a : ℕ))
    have e1 : List.ofFn (fun a : Fin B.length => ψ.getD a 0) = ψ := by
      apply List.ext_getElem
      · simp [hlen1]
      · intro i h1 h2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    have e2 : List.ofFn (fun a : Fin B.length => (a : ℕ)) = List.range B'.length := by
      rw [hlen2]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [e1, e2]
    exact hψ
  -- the trivial case
  rcases Nat.eq_zero_or_pos B.length with h0 | hpos
  · exact ⟨1, ρ, hρ, hlen2, fun a => absurd a.2 (by omega)⟩
  have hn : 1 ≤ n := by omega
  have hW4 : 4 ≤ W := by
    rw [← hW]
    calc 4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hrW : 4 ^ B.length ≤ W := by
    rw [← hW]; exact Nat.pow_le_pow_right (by norm_num) hrn
  -- the rows are valid
  have hB1 : ∀ a < B.length, (∀ j < n, (B.getD a []).getD j 0 ≤ 3) ∧
      enc W (B.getD a []) = W ^ n + ∑ j ∈ range n, (B.getD a []).getD j 0 * W ^ j := by
    intro a ha
    have hm : B.getD a [] ∈ B := by
      rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha
    obtain ⟨v1, v2⟩ := hval1 _ hm
    exact enc_spec W hW4 _ n v1 v2
  have hB2 : ∀ a < B.length, (∀ j < n, (B'.getD a []).getD j 0 ≤ 3) ∧
      enc W (B'.getD a []) = W ^ n + ∑ j ∈ range n, (B'.getD a []).getD j 0 * W ^ j := by
    intro a ha
    have ha' : a < B'.length := by omega
    have hm : B'.getD a [] ∈ B' := by
      rw [List.getD_eq_getElem _ _ ha']; exact List.getElem_mem ha'
    obtain ⟨v1, v2⟩ := hval2 _ hm
    exact enc_spec W hW4 _ n v1 v2
  -- the two sums as sums over the columns
  have hK1 : ((B.zip ψ).map fun q => 4 ^ q.2 * enc W q.1).sum
      = ∑ j ∈ range n, (∑ a ∈ range B.length, 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0) * W ^ j
        + W ^ n * ∑ a ∈ range B.length, 4 ^ ψ.getD a 0 := by
    rw [sum_zip_map (fun row e => 4 ^ e * enc W row) [] 0 B ψ hlen1, ← lane_decomp]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(hB1 a (Finset.mem_range.1 ha)).2]
  have hK2 : ((B'.zip (List.range B'.length)).map fun q => 4 ^ q.2 * enc W q.1).sum
      = ∑ j ∈ range n, (∑ a ∈ range B.length, 4 ^ a * (B'.getD a []).getD j 0) * W ^ j
        + W ^ n * ∑ a ∈ range B.length, 4 ^ a := by
    rw [sum_zip_map (fun row e => 4 ^ e * enc W row) [] 0 B' _ (by simp), ← lane_decomp, hlen2]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a < B.length := Finset.mem_range.1 ha
    rw [(hB2 a ha').2]
    have : (List.range B.length).getD a 0 = a := by
      rw [List.getD_eq_getElem _ _ (by simpa using ha')]; simp
    rw [this]
  -- the codes of the columns as sums over `Fin`
  have hc1 : ∀ j, ∑ a ∈ range B.length, 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0
      = ∑ a : Fin B.length, 4 ^ (a : ℕ) * (B.getD (τ.symm a) []).getD j 0 := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range (fun a => 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0) B.length,
      ← Equiv.sum_comp τ (fun a => 4 ^ (a : ℕ) * (B.getD (τ.symm a) []).getD j 0)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hτ a, Equiv.symm_apply_apply]
  have hc2 : ∀ j, ∑ a ∈ range B.length, 4 ^ a * (B'.getD a []).getD j 0
      = ∑ a : Fin B.length, 4 ^ (a : ℕ) * (B'.getD a []).getD j 0 := by
    intro j
    rw [← Fin.sum_univ_eq_sum_range (fun a => 4 ^ a * (B'.getD a []).getD j 0) B.length]
  have hlt1 : ∀ j < n, ∑ a ∈ range B.length, 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0 < W := by
    intro j hj
    rw [hc1 j]
    refine lt_of_lt_of_le (digits_lt_fin 4 _ fun a => ?_) hrW
    have := (hB1 (τ.symm a) (τ.symm a).2).1 j hj
    omega
  have hlt2 : ∀ j < n, ∑ a ∈ range B.length, 4 ^ a * (B'.getD a []).getD j 0 < W := by
    intro j hj
    rw [hc2 j]
    refine lt_of_lt_of_le (digits_lt_fin 4 _ fun a => ?_) hrW
    have := (hB2 a a.2).1 j hj
    omega
  -- the histograms
  rw [hK1, hK2, hist_spec H W (by omega) n _ _ 0 hlt1, hist_spec H W (by omega) n _ _ 0 hlt2]
    at hhist
  have hperm : (List.ofFn fun j : Fin n =>
        ∑ a ∈ range B.length, 4 ^ a * (B'.getD a []).getD j 0).Perm
      (List.ofFn fun j : Fin n =>
        ∑ a ∈ range B.length, 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0) := by
    refine psum_inj H _ _ (fun c => ?_) (fun c => ?_) ?_
    · have := List.count_le_length (a := c)
        (l := List.ofFn fun j : Fin n => ∑ a ∈ range B.length, 4 ^ a * (B'.getD a []).getD j 0)
      rw [List.length_ofFn] at this
      omega
    · have := List.count_le_length (a := c)
        (l := List.ofFn fun j : Fin n =>
          ∑ a ∈ range B.length, 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0)
      rw [List.length_ofFn] at this
      omega
    · rw [psum_ofFn H n fun j => ∑ a ∈ range B.length, 4 ^ a * (B'.getD a []).getD j 0,
        psum_ofFn H n fun j => ∑ a ∈ range B.length, 4 ^ ψ.getD a 0 * (B.getD a []).getD j 0]
      omega
  obtain ⟨σ, hσ⟩ := exists_perm_of_ofFn_perm _ _ hperm
  refine ⟨σ, ρ ∘ τ.symm, hρ.comp τ.symm.injective, hlen2, fun a j => ?_⟩
  have hs := hσ j
  rw [hc1, hc2] at hs
  have key := digits_inj_fin 4 (by norm_num) (fun a : Fin B.length => (B'.getD a []).getD j 0)
    (fun a : Fin B.length => (B.getD (τ.symm a) []).getD (σ j) 0)
    (fun a => by have := (hB2 a a.2).1 j j.2; omega)
    (fun a => by have := (hB1 (τ.symm a) (τ.symm a).2).1 (σ j) (σ j).2; omega) hs a
  rw [Matrix.submatrix_apply, id, Function.comp_apply, ← hBU (τ.symm a) (σ j)]
  exact key

/-- Soundness of `reduces`. -/
theorem reduces_sound (n : ℕ) (B B' : List (List ℕ)) (π : List ℕ) (h : reduces n B B' π = true)
    {r : ℕ} (U : Matrix (Fin n) (Fin n) ℕ) (ρ : Fin r → Fin n) (hρ : Function.Injective ρ)
    (hB : IsBlock U ρ B) :
    ∃ (σ : Equiv.Perm (Fin n)) (ρ' : Fin r → Fin n), Function.Injective ρ' ∧
      IsBlock (U.submatrix id σ) ρ' B' :=
  reducesInv_sound n B B' _ h U ρ hρ hB

end Sec11
end Structural
end Minc24
