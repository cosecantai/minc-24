/-
Section 11, "Blocks": the list functions of the checkers in terms of sums over `Fin`.
-/
import Minc24.Structural.Sec11.Check.Defs

namespace Minc24
namespace Structural
namespace Sec11

open Finset

/-- The matrix of a list of rows. -/
def toFn (L : List (List ℕ)) (s n : ℕ) : Fin s → Fin n → ℕ :=
  fun a j => (L.getD a []).getD j 0

theorem toFn_apply (L : List (List ℕ)) (s n : ℕ) (a : Fin s) (j : Fin n) :
    toFn L s n a j = (L.getD a []).getD j 0 := rfl

/-! ### Sums -/

theorem list_sum_eq_fin {α M : Type*} [AddCommMonoid M] (d : α) (f : α → M) :
    ∀ (l : List α) (n : ℕ), l.length = n → (l.map f).sum = ∑ j : Fin n, f (l.getD j d) := by
  intro l
  induction l with
  | nil => intro n h; subst h; simp
  | cons x xs ih =>
    intro n h
    subst h
    rw [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons, ih xs.length rfl]
    simp

theorem vsum_eq (l : List ℕ) : vsum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [vsum, ih]

theorem sumMap_eq (f : ℕ → ℕ) (l : List ℕ) : sumMap f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumMap, ih]

theorem vsum_eq_fin (l : List ℕ) (n : ℕ) (h : l.length = n) :
    vsum l = ∑ j : Fin n, l.getD j 0 := by
  rw [vsum_eq, ← list_sum_eq_fin 0 (fun x => x) l n h, List.map_id']

theorem sumMap_eq_fin (f : ℕ → ℕ) (l : List ℕ) (n : ℕ) (h : l.length = n) :
    sumMap f l = ∑ j : Fin n, f (l.getD j 0) := by
  rw [sumMap_eq, list_sum_eq_fin 0 f l n h]

theorem getD_le_vsum (l : List ℕ) (j : ℕ) : l.getD j 0 ≤ vsum l := by
  induction l generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp [vsum]
    | succ j => simp only [List.getD_cons_succ, vsum]; exact (ih j).trans (Nat.le_add_left _ _)

/-! ### Shapes -/

theorem shapeOK_iff (n : ℕ) (B : List (List ℕ)) :
    shapeOK n B = true ↔ ∀ row ∈ B, row.length = n := by
  induction B with
  | nil => simp [shapeOK]
  | cons row rows ih => simp [shapeOK, ih]

theorem allPos_iff (l : List ℕ) : allPos l = true ↔ ∀ x ∈ l, 0 < x := by
  induction l with
  | nil => simp [allPos]
  | cons x xs ih => simp [allPos, ih]

theorem allPos2_iff (B : List (List ℕ)) :
    allPos2 B = true ↔ ∀ row ∈ B, ∀ x ∈ row, 0 < x := by
  induction B with
  | nil => simp [allPos2]
  | cons row rows ih => simp [allPos2, ih, allPos_iff]

theorem getD_mem_of_lt {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem row_length {n : ℕ} {B : List (List ℕ)} (hB : ∀ row ∈ B, row.length = n) (a : ℕ)
    (ha : a < B.length) : (B.getD a []).length = n :=
  hB _ (getD_mem_of_lt B [] a ha)

/-! ### Entrywise operations -/

theorem vmul_length (x y : List ℕ) : (vmul x y).length = min x.length y.length := by
  induction x generalizing y with
  | nil => simp [vmul]
  | cons a x ih =>
    cases y with
    | nil => simp [vmul]
    | cons b y => simp [vmul, ih]

theorem vmul_getD (x y : List ℕ) (j : ℕ) :
    (vmul x y).getD j 0 = x.getD j 0 * y.getD j 0 := by
  induction x generalizing y j with
  | nil => simp [vmul]
  | cons a x ih =>
    cases y with
    | nil => simp [vmul]
    | cons b y =>
      cases j with
      | zero => simp [vmul]
      | succ j => simp only [vmul, List.getD_cons_succ]; exact ih y j

theorem vadd_length (x y : List ℕ) : (vadd x y).length = min x.length y.length := by
  induction x generalizing y with
  | nil => simp [vadd]
  | cons a x ih =>
    cases y with
    | nil => simp [vadd]
    | cons b y => simp [vadd, ih]

theorem vadd_getD (x y : List ℕ) (h : x.length = y.length) (j : ℕ) :
    (vadd x y).getD j 0 = x.getD j 0 + y.getD j 0 := by
  induction x generalizing y j with
  | nil =>
    cases y with
    | nil => simp [vadd]
    | cons b y => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      cases j with
      | zero => simp [vadd]
      | succ j => simp only [vadd, List.getD_cons_succ]; exact ih y (by simpa using h) j

theorem vsub_length (x y : List ℕ) : (vsub x y).length = min x.length y.length := by
  induction x generalizing y with
  | nil => simp [vsub]
  | cons a x ih =>
    cases y with
    | nil => simp [vsub]
    | cons b y => simp [vsub, ih]

theorem vsub_getD (x y : List ℕ) (h : x.length = y.length) (j : ℕ) :
    (vsub x y).getD j 0 = x.getD j 0 - y.getD j 0 := by
  induction x generalizing y j with
  | nil =>
    cases y with
    | nil => simp [vsub]
    | cons b y => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      cases j with
      | zero => simp [vsub]
      | succ j => simp only [vsub, List.getD_cons_succ]; exact ih y (by simpa using h) j

theorem mulSub_length (S : ℕ) (y g : List ℕ) :
    (mulSub S y g).length = min y.length g.length := by
  induction y generalizing g with
  | nil => simp [mulSub]
  | cons a y ih =>
    cases g with
    | nil => simp [mulSub]
    | cons b g => simp [mulSub, ih]

theorem mulSub_getD (S : ℕ) (y g : List ℕ) (h : y.length = g.length) (j : ℕ) :
    (mulSub S y g).getD j 0 = (S - y.getD j 0) * g.getD j 0 := by
  induction y generalizing g j with
  | nil =>
    cases g with
    | nil => simp [mulSub]
    | cons b g => simp at h
  | cons a y ih =>
    cases g with
    | nil => simp at h
    | cons b g =>
      cases j with
      | zero => simp [mulSub]
      | succ j => simp only [mulSub, List.getD_cons_succ]; exact ih g (by simpa using h) j

theorem vmul2_length (X Y : List (List ℕ)) : (vmul2 X Y).length = min X.length Y.length := by
  induction X generalizing Y with
  | nil => simp [vmul2]
  | cons a X ih =>
    cases Y with
    | nil => simp [vmul2]
    | cons b Y => simp [vmul2, ih]

theorem vmul2_getD (X Y : List (List ℕ)) (a j : ℕ) :
    ((vmul2 X Y).getD a []).getD j 0 = (X.getD a []).getD j 0 * (Y.getD a []).getD j 0 := by
  induction X generalizing Y a with
  | nil => simp [vmul2]
  | cons x X ih =>
    cases Y with
    | nil => simp [vmul2]
    | cons y Y =>
      cases a with
      | zero => simp only [vmul2, List.getD_cons_zero]; exact vmul_getD x y j
      | succ a => simp only [vmul2, List.getD_cons_succ]; exact ih Y a

theorem vmul2_shape (n : ℕ) (X Y : List (List ℕ)) (hX : ∀ row ∈ X, row.length = n)
    (hY : ∀ row ∈ Y, row.length = n) : ∀ row ∈ vmul2 X Y, row.length = n := by
  induction X generalizing Y with
  | nil => simp [vmul2]
  | cons x X ih =>
    cases Y with
    | nil => simp [vmul2]
    | cons y Y =>
      intro row hrow
      simp only [vmul2, List.mem_cons] at hrow
      rcases hrow with h | h
      · rw [h, vmul_length, hX x (by simp), hY y (by simp), min_self]
      · exact ih Y (fun r hr => hX r (by simp [hr])) (fun r hr => hY r (by simp [hr])) row h

/-! ### Column sums and double sums -/

theorem colSums_length (n : ℕ) (B : List (List ℕ)) (hB : ∀ row ∈ B, row.length = n) :
    (colSums n B).length = n := by
  induction B with
  | nil => simp [colSums]
  | cons row rows ih =>
    rw [colSums, vadd_length, hB row (by simp), ih fun r hr => hB r (by simp [hr]), min_self]

theorem colSums_getD (n : ℕ) (B : List (List ℕ)) (hB : ∀ row ∈ B, row.length = n) :
    ∀ (r : ℕ), B.length = r → ∀ j : Fin n, (colSums n B).getD j 0 = ∑ a : Fin r, toFn B r n a j := by
  induction B with
  | nil => intro r h j; subst h; simp [colSums]
  | cons row rows ih =>
    intro r h j
    subst h
    have hl := colSums_length n rows fun r hr => hB r (by simp [hr])
    rw [colSums, vadd_getD _ _ (by rw [hl, hB row (by simp)]),
      ih (fun r hr => hB r (by simp [hr])) rows.length rfl j, List.length_cons,
      Fin.sum_univ_succ]
    simp [toFn]

theorem sumMap2_eq_fin (f : ℕ → ℕ) (n : ℕ) (B : List (List ℕ))
    (hB : ∀ row ∈ B, row.length = n) :
    ∀ (r : ℕ), B.length = r → sumMap2 f B = ∑ a : Fin r, ∑ j : Fin n, f (toFn B r n a j) := by
  induction B with
  | nil => intro r h; subst h; simp [sumMap2]
  | cons row rows ih =>
    intro r h
    subst h
    rw [sumMap2, ih (fun r hr => hB r (by simp [hr])) rows.length rfl, List.length_cons,
      Fin.sum_univ_succ, sumMap_eq_fin f row n (hB row (by simp))]
    simp [toFn]

theorem sumZip_eq_fin (f : ℕ → ℕ) (x y : List ℕ) :
    ∀ (n : ℕ), x.length = n → y.length = n →
      sumZip f x y = ∑ j : Fin n, x.getD j 0 * f (y.getD j 0) := by
  induction x generalizing y with
  | nil => intro n h _; subst h; simp [sumZip]
  | cons a x ih =>
    intro n h h'
    subst h
    cases y with
    | nil => simp at h'
    | cons b y =>
      rw [sumZip, ih y x.length rfl (by simpa using h'), List.length_cons, Fin.sum_univ_succ]
      simp

theorem sumZip2_eq_fin (f : ℕ → ℕ) (n : ℕ) (X Y : List (List ℕ))
    (hX : ∀ row ∈ X, row.length = n) (hY : ∀ row ∈ Y, row.length = n) :
    ∀ (r : ℕ), X.length = r → Y.length = r →
      sumZip2 f X Y = ∑ a : Fin r, ∑ j : Fin n, toFn X r n a j * f (toFn Y r n a j) := by
  induction X generalizing Y with
  | nil => intro r h _; subst h; simp [sumZip2]
  | cons x X ih =>
    intro r h h'
    subst h
    cases Y with
    | nil => simp at h'
    | cons y Y =>
      rw [sumZip2, ih Y (fun r hr => hX r (by simp [hr])) (fun r hr => hY r (by simp [hr]))
        X.length rfl (by simpa using h'), List.length_cons, Fin.sum_univ_succ,
        sumZip_eq_fin f x y n (hX x (by simp)) (hY y (by simp))]
      simp [toFn]

/-! ### Comparisons -/

theorem leScaled_getD (p q : ℕ) (x y : List ℕ) (h : leScaled p q x y = true) (j : ℕ) :
    p * x.getD j 0 ≤ q * y.getD j 0 := by
  induction x generalizing y j with
  | nil =>
    cases y with
    | nil => simp
    | cons b y => simp [leScaled] at h
  | cons a x ih =>
    cases y with
    | nil => simp [leScaled] at h
    | cons b y =>
      simp only [leScaled, Bool.and_eq_true, Nat.ble_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using ih y h.2 j

theorem leScaled2_getD (p q : ℕ) (X Y : List (List ℕ)) (h : leScaled2 p q X Y = true)
    (a j : ℕ) : p * (X.getD a []).getD j 0 ≤ q * (Y.getD a []).getD j 0 := by
  induction X generalizing Y a with
  | nil =>
    cases Y with
    | nil => simp
    | cons b Y => simp [leScaled2] at h
  | cons x X ih =>
    cases Y with
    | nil => simp [leScaled2] at h
    | cons y Y =>
      simp only [leScaled2, Bool.and_eq_true] at h
      cases a with
      | zero => simpa using leScaled_getD p q x y h.1 j
      | succ a => simpa using ih Y h.2 a

theorem resOK_getD (k Z : ℕ) (cs ns : List ℕ) (h : resOK k Z cs ns = true) (j : ℕ) :
    9999 * k * Z ≤ 10000 * Z * (k - cs.getD j 0) + 9999 * k * ns.getD j 0 := by
  induction cs generalizing ns j with
  | nil =>
    cases ns with
    | nil => simp; nlinarith [Nat.zero_le (k * Z)]
    | cons b ns => simp [resOK] at h
  | cons a cs ih =>
    cases ns with
    | nil => simp [resOK] at h
    | cons b ns =>
      simp only [resOK, Bool.and_eq_true, Nat.ble_eq] at h
      cases j with
      | zero => simpa using h.1
      | succ j => simpa using ih ns h.2 j

end Sec11
end Structural
end Minc24
