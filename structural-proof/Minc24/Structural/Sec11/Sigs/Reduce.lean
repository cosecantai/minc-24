/-
Section 11, blocks: the test that a signature is a rearrangement (rows permuted, columns permuted)
of another one, and its soundness.

The test is arithmetical.  A row with entries at most `3` is packed into one number in base
`W = 4 ^ n`; the weighted sum of the packed rows, with weights `4 ^ ψ[a]`, is a number whose
digits in base `W` are the codes of the columns; the multiset of the codes is compared through
the histogram `∑_j H ^ code_j`, `H = n + 2`.  In the kernel this costs a few operations on large
numbers for every row and every column.
-/
import Minc24.Structural.Sec11.Sigs.Complete

namespace Minc24
namespace Structural
namespace Sec11
namespace Sig

open Finset

/-! ## The functions -/

def encImpl (W : ℕ) : List ℕ → ℕ
  | [] => 1
  | x :: xs => bif Nat.ble x 3 then Nat.add x (Nat.mul W (encImpl W xs)) else 0

/-- A row with entries at most `3` as a number in base `W`, with a leading digit `1`; the value
is `0` followed by the digits before an entry larger than `3`. -/
@[implemented_by encImpl]
def enc (W : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1
    (fun x _ ih => Bool.rec (motive := fun _ => ℕ) 0 (Nat.add x (Nat.mul W ih)) (Nat.ble x 3)) l

theorem enc_nil (W : ℕ) : enc W [] = 1 := rfl

theorem enc_cons (W x : ℕ) (xs : List ℕ) :
    enc W (x :: xs) = if x ≤ 3 then x + W * enc W xs else 0 := by
  show Bool.rec (motive := fun _ => ℕ) 0 (Nat.add x (Nat.mul W (enc W xs))) (Nat.ble x 3) = _
  by_cases h : x ≤ 3
  · rw [Nat.ble_eq_true_of_le h, ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · have hb : Nat.ble x 3 = false := by
      cases hb : Nat.ble x 3 with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hb, ite_eq_right_of_eq_false _ _ (eq_false h)]

def histImpl (H W : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, K, acc => histImpl H W k (Nat.div K W) (Nat.add acc (Nat.pow H (Nat.mod K W)))

/-- `acc + ∑ H ^ d` over the `k` lowest digits `d` of `K` in base `W`. -/
@[implemented_by histImpl]
def hist (H W : ℕ) (k K acc : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih K acc => ih (Nat.div K W) (Nat.add acc (Nat.pow H (Nat.mod K W)))) k K acc

theorem hist_zero (H W K acc : ℕ) : hist H W 0 K acc = acc := rfl

theorem hist_succ (H W k K acc : ℕ) :
    hist H W (k + 1) K acc = hist H W k (K / W) (acc + H ^ (K % W)) := rfl

def bkeyImpl (n H W Wn W2n : ℕ) : List (List ℕ) → List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], [], K, P => (Nat.succ (hist H W n K 0), P)
  | row :: rows, x :: ψ, K, P =>
    bif Nat.ble Wn (enc W row) && Nat.ble (Nat.succ (enc W row)) W2n then
      bkeyImpl n H W Wn W2n rows ψ (Nat.add K (Nat.mul (Nat.pow 4 x) (enc W row)))
        (Nat.add P (Nat.pow H x))
    else (0, 0)
  | _, _, _, _ => (0, 0)

/-- The key of the rows `rows` with the positions `ψ`: the histogram of the column codes
`∑_a 4 ^ ψ[a] * (entry of row a)` (plus one), and the number `∑_a H ^ ψ[a]`; `(0, 0)` if the
lists do not have the same length or a row is not valid. -/
@[implemented_by bkeyImpl]
def bkey (n H W Wn W2n : ℕ) (rows : List (List ℕ)) (ψ : List ℕ) (K P : ℕ) : ℕ × ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun ψ K P => List.rec (motive := fun _ => ℕ × ℕ) (Nat.succ (hist H W n K 0), P)
      (fun _ _ _ => (0, 0)) ψ)
    (fun row _ ih ψ K P => List.rec (motive := fun _ => ℕ × ℕ) (0, 0)
      (fun x ψ' _ => Bool.rec (motive := fun _ => ℕ × ℕ) (0, 0)
        (Bool.rec (motive := fun _ => ℕ × ℕ) (0, 0)
          (ih ψ' (Nat.add K (Nat.mul (Nat.pow 4 x) (enc W row))) (Nat.add P (Nat.pow H x)))
          (Nat.ble (Nat.succ (enc W row)) W2n))
        (Nat.ble Wn (enc W row))) ψ) rows ψ K P

theorem bkey_nil_nil (n H W Wn W2n K P : ℕ) :
    bkey n H W Wn W2n [] [] K P = (hist H W n K 0 + 1, P) := rfl

theorem bkey_nil_cons (n H W Wn W2n x : ℕ) (ψ : List ℕ) (K P : ℕ) :
    bkey n H W Wn W2n [] (x :: ψ) K P = (0, 0) := rfl

theorem bkey_cons_nil (n H W Wn W2n : ℕ) (row : List ℕ) (rows : List (List ℕ)) (K P : ℕ) :
    bkey n H W Wn W2n (row :: rows) [] K P = (0, 0) := rfl

theorem bkey_cons_cons (n H W Wn W2n : ℕ) (row : List ℕ) (rows : List (List ℕ)) (x : ℕ)
    (ψ : List ℕ) (K P : ℕ) :
    bkey n H W Wn W2n (row :: rows) (x :: ψ) K P =
      if Wn ≤ enc W row ∧ enc W row < W2n then
        bkey n H W Wn W2n rows ψ (K + 4 ^ x * enc W row) (P + H ^ x)
      else (0, 0) := by
  show Bool.rec (motive := fun _ => ℕ × ℕ) (0, 0)
        (Bool.rec (motive := fun _ => ℕ × ℕ) (0, 0)
          (bkey n H W Wn W2n rows ψ (Nat.add K (Nat.mul (Nat.pow 4 x) (enc W row)))
            (Nat.add P (Nat.pow H x)))
          (Nat.ble (Nat.succ (enc W row)) W2n))
        (Nat.ble Wn (enc W row)) = _
  by_cases h1 : Wn ≤ enc W row
  · by_cases h2 : enc W row < W2n
    · rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2,
        ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]; rfl
    · have hb : Nat.ble (Nat.succ (enc W row)) W2n = false := by
        cases hb : Nat.ble (Nat.succ (enc W row)) W2n with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hb) h2
      rw [Nat.ble_eq_true_of_le h1, hb, ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 h.2)]
  · have hb : Nat.ble Wn (enc W row) = false := by
      cases hb : Nat.ble Wn (enc W row) with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h1
    rw [hb, ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 h.1)]

def idxImpl {α : Type} : List α → ℕ → List ℕ
  | [], _ => []
  | _ :: l, k => k :: idxImpl l (k + 1)

/-- `[k, k + 1, …]`, of the length of `l`. -/
@[implemented_by idxImpl]
def idx {α : Type} (l : List α) (k : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ _ ih k => k :: ih (Nat.succ k)) l k

theorem idx_eq {α : Type} (l : List α) (k : ℕ) : idx l k = List.range' k l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    show k :: idx l (k + 1) = _
    rw [ih, List.length_cons, List.range'_succ]

def keyEqImpl (k1 k2 : ℕ × ℕ) : Bool :=
  Nat.ble 1 k1.1 && (Nat.beq k1.1 k2.1 && Nat.beq k1.2 k2.2)

/-- Two keys are valid and equal. -/
@[implemented_by keyEqImpl]
def keyEq (k1 k2 : ℕ × ℕ) : Bool :=
  sel (Nat.ble 1 k1.1) (sel (Nat.beq k1.1 k2.1) (Nat.beq k1.2 k2.2) false) false

theorem ble_false {a b : ℕ} (h : ¬a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) h

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

theorem keyEq_iff (k1 k2 : ℕ × ℕ) : keyEq k1 k2 = true ↔ k1.1 ≠ 0 ∧ k1 = k2 := by
  unfold keyEq
  rw [sel_eq, sel_eq]
  obtain ⟨a, b⟩ := k1
  obtain ⟨c, d⟩ := k2
  by_cases h1 : 1 ≤ a
  · rw [Nat.ble_eq_true_of_le h1, Bool.cond_true]
    by_cases h2 : a = c
    · rw [beq_true h2, Bool.cond_true]
      by_cases h3 : b = d
      · rw [beq_true h3]
        simp only [ne_eq, h2, h3, and_true, true_iff]
        omega
      · rw [beq_false h3]
        simp [h3]
    · rw [beq_false h2, Bool.cond_false]
      simp [h2]
  · rw [ble_false h1, Bool.cond_false]
    simp only [Bool.false_eq_true, ne_eq, false_iff, not_and]
    intro h; omega

end Sig

/-- `B'` is obtained from `B` by moving row `a` of `B` to the position `ψ[a]` and then permuting
the columns (`ψ` is a list of length `B.length`, a permutation of `0, …, B.length - 1`). -/
def reducesInv (n : ℕ) (B B' : List (List ℕ)) (ψ : List ℕ) : Bool :=
  Sig.keyEq
    (Sig.bkey n (Nat.succ (Nat.succ n)) (Nat.pow 4 n) (Nat.pow (Nat.pow 4 n) n)
      (Nat.mul 2 (Nat.pow (Nat.pow 4 n) n)) B ψ 0 0)
    (Sig.bkey n (Nat.succ (Nat.succ n)) (Nat.pow 4 n) (Nat.pow (Nat.pow 4 n) n)
      (Nat.mul 2 (Nat.pow (Nat.pow 4 n) n)) B' (Sig.idx B' 0) 0 0)

namespace Sig

def findImpl (x : ℕ) : List ℕ → ℕ → ℕ
  | [], k => k
  | y :: l, k => bif Nat.beq x y then k else findImpl x l (k + 1)

/-- `k` plus the first position of `x` in `l`. -/
@[implemented_by findImpl]
def find (x : ℕ) (l : List ℕ) (k : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun k => k)
    (fun y _ ih k => Bool.rec (motive := fun _ => ℕ) (ih (Nat.succ k)) k (Nat.beq x y)) l k

def invGoImpl (π : List ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _ :: l, k => find k π 0 :: invGoImpl π l (k + 1)

@[implemented_by invGoImpl]
def invGo (π : List ℕ) (l : List ℕ) (k : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ _ ih k => find k π 0 :: ih (Nat.succ k)) l k

/-- The inverse of a permutation of `0, …, r - 1` given as a list. -/
def invPerm (π : List ℕ) : List ℕ := invGo π π 0

end Sig

/-- `B'` is obtained from `B` by listing the rows in the order `π` (row `a` of `B'` is row `π[a]`
of `B`) and then permuting the columns. -/
def reduces (n : ℕ) (B B' : List (List ℕ)) (π : List ℕ) : Bool :=
  reducesInv n B B' (Sig.invPerm π)

end Sec11
end Structural
end Minc24
