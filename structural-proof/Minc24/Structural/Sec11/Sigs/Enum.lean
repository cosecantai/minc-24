/-
Section 11, blocks: the enumeration of the signatures of a block type ("class splitting").

A signature of the block type `b` at order `n` is a list of `b.length` rows of length `n`; row `a`
has `1 + t + 2 h` zeros, `t` twos, `h` threes and the other entries equal to `1`, where
`(t, h) = b[a]`.  The enumeration processes the rows one at a time and keeps the partition of the
`n` column positions into consecutive groups of columns that are equal so far.

The functions that are evaluated in the kernel (`decide +kernel`) are written with recursors, a
form that the kernel reduces about three times faster than the output of the equation compiler;
each of them has an `implemented_by` twin for `#eval`, and equation lemmas proved by `rfl`.
-/
import Mathlib
import Minc24.Structural.Sec11.Defs

namespace Minc24
namespace Structural
namespace Sec11
namespace Sig

/-! ## Kernel-friendly primitives -/

/-- `bif c then a else b`. -/
def selImpl {α : Type} (c : Bool) (a b : α) : α := bif c then a else b

/-- `bif c then a else b`, as an application of the recursor. -/
@[implemented_by selImpl]
def sel {α : Type} (c : Bool) (a b : α) : α := Bool.rec (motive := fun _ => α) b a c

theorem sel_eq {α : Type} (c : Bool) (a b : α) : sel c a b = bif c then a else b := by
  cases c <;> rfl

@[simp] theorem sel_true {α : Type} (a b : α) : sel true a b = a := rfl
@[simp] theorem sel_false {α : Type} (a b : α) : sel false a b = b := rfl

def repImpl : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, x, acc => x :: repImpl k x acc

/-- `rep k x acc = replicate k x ++ acc`. -/
@[implemented_by repImpl]
def rep (k x : ℕ) (acc : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) acc (fun _ ih => x :: ih) k

theorem rep_zero (x : ℕ) (acc : List ℕ) : rep 0 x acc = acc := rfl
theorem rep_succ (k x : ℕ) (acc : List ℕ) : rep (k + 1) x acc = x :: rep k x acc := rfl

theorem rep_eq (k x : ℕ) (acc : List ℕ) : rep k x acc = List.replicate k x ++ acc := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, ih, List.replicate_succ, List.cons_append]

def consNZImpl : ℕ → List ℕ → List ℕ
  | 0, s => s
  | k + 1, s => (k + 1) :: s

/-- `k :: s`, or `s` if `k = 0`. -/
@[implemented_by consNZImpl]
def consNZ (k : ℕ) (s : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) s (fun _ _ => k :: s) k

theorem consNZ_eq (k : ℕ) (s : List ℕ) : consNZ k s = if k = 0 then s else k :: s := by
  cases k <;> rfl

def loopImpl {α : Type} (f : ℕ → α → α) : ℕ → α → α
  | 0, acc => f 0 acc
  | k + 1, acc => loopImpl f k (f (k + 1) acc)

/-- `loop f k acc = f 0 (f 1 (⋯ (f k acc)))`. -/
@[implemented_by loopImpl]
def loop {α : Type} (f : ℕ → α → α) (k : ℕ) (acc : α) : α :=
  Nat.rec (motive := fun _ => α → α) (fun acc => f 0 acc)
    (fun k ih acc => ih (f (Nat.succ k) acc)) k acc

theorem loop_zero {α : Type} (f : ℕ → α → α) (acc : α) : loop f 0 acc = f 0 acc := rfl
theorem loop_succ {α : Type} (f : ℕ → α → α) (k : ℕ) (acc : α) :
    loop f (k + 1) acc = loop f k (f (k + 1) acc) := rfl

def onesImpl : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | m :: ms, acc => onesImpl ms (rep m 1 acc)

/-- `ones ms acc = replicate ms.sum 1 ++ acc`. -/
@[implemented_by onesImpl]
def ones (ms acc : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun m _ ih acc => ih (rep m 1 acc)) ms acc

theorem ones_nil (acc : List ℕ) : ones [] acc = acc := rfl
theorem ones_cons (m : ℕ) (ms acc : List ℕ) : ones (m :: ms) acc = ones ms (rep m 1 acc) := rfl

theorem ones_eq (ms acc : List ℕ) : ones ms acc = List.replicate ms.sum 1 ++ acc := by
  induction ms generalizing acc with
  | nil => rfl
  | cons m ms ih =>
    rw [ones_cons, ih, rep_eq, List.sum_cons, Nat.add_comm, List.replicate_add, List.append_assoc]

def snocImpl {α : Type} (l : List α) (x : α) : List α := l ++ [x]

/-- `l ++ [x]`. -/
@[implemented_by snocImpl]
def snoc {α : Type} (l : List α) (x : α) : List α :=
  List.rec (motive := fun _ => List α) [x] (fun a _ ih => a :: ih) l

theorem snoc_eq {α : Type} (l : List α) (x : α) : snoc l x = l ++ [x] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- `min a b`. -/
def nmin (a b : ℕ) : ℕ := sel (Nat.ble a b) a b

theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  rw [sel_eq]
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, min_eq_left h]; rfl
  · have : Nat.ble a b = false := by
      cases hb : Nat.ble a b with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [this, min_eq_right (by omega)]; rfl

/-- The entries of a new row in a group of `m` equal columns: `zz` zeros, then ones, then `tt`
twos, then `hh` threes; followed by `acc`. -/
def piece (m zz tt hh : ℕ) (acc : List ℕ) : List ℕ :=
  rep zz 0 (rep (Nat.sub (Nat.sub (Nat.sub m zz) tt) hh) 1 (rep tt 2 (rep hh 3 acc)))

theorem piece_eq (m zz tt hh : ℕ) (acc : List ℕ) :
    piece m zz tt hh acc = (List.replicate zz 0 ++ (List.replicate (m - zz - tt - hh) 1 ++
      (List.replicate tt 2 ++ List.replicate hh 3))) ++ acc := by
  simp only [piece, rep_eq, Nat.sub_eq, List.append_assoc]

/-- The sizes of the groups into which a group of `m` columns is split (empty groups are
omitted); followed by `acc`. -/
def sizes4 (m zz tt hh : ℕ) (acc : List ℕ) : List ℕ :=
  consNZ zz (consNZ (Nat.sub (Nat.sub (Nat.sub m zz) tt) hh) (consNZ tt (consNZ hh acc)))

/-! ## Splitting the groups by a new row -/

section
variable {α : Type}

/-- The type of the enumeration of the new rows for the groups that are still to be processed:
the arguments are the numbers `z`, `t`, `h` of zeros, twos and threes that remain to be placed, an
upper bound `cap` for the number of positions, the sizes of the new groups and the new row for the
groups processed already, and the list to which the results are prepended. -/
abbrev Cont (α : Type) := ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List α → List α

def stepHImpl (k : Cont α) (m z t h cap : ℕ) (accS accR : List ℕ) (zz tt hh : ℕ)
    (out : List α) : List α :=
  bif Nat.ble (Nat.add (Nat.add (Nat.sub z zz) (Nat.sub t tt)) (Nat.sub h hh)) cap then
    k (Nat.sub z zz) (Nat.sub t tt) (Nat.sub h hh) cap (sizes4 m zz tt hh accS)
      (piece m zz tt hh accR) out
  else out

/-- The group of size `m` receives `zz` zeros, `tt` twos and `hh` threes; the branch is cut if
what remains does not fit into the `cap` remaining positions. -/
@[implemented_by stepHImpl]
def stepH (k : Cont α) (m z t h cap : ℕ) (accS accR : List ℕ) (zz tt hh : ℕ)
    (out : List α) : List α :=
  sel (Nat.ble (Nat.add (Nat.add (Nat.sub z zz) (Nat.sub t tt)) (Nat.sub h hh)) cap)
    (k (Nat.sub z zz) (Nat.sub t tt) (Nat.sub h hh) cap (sizes4 m zz tt hh accS)
      (piece m zz tt hh accR) out)
    out

/-- All numbers `hh` of threes for the group. -/
def stepT (k : Cont α) (m z t h cap : ℕ) (accS accR : List ℕ) (zz tt : ℕ)
    (out : List α) : List α :=
  loop (stepH k m z t h cap accS accR zz tt) (nmin (Nat.sub (Nat.sub m zz) tt) h) out

/-- All numbers `tt` of twos for the group. -/
def stepZ (k : Cont α) (m z t h cap : ℕ) (accS accR : List ℕ) (zz : ℕ)
    (out : List α) : List α :=
  loop (stepT k m z t h cap accS accR zz) (nmin (Nat.sub m zz) t) out

def splitRowImpl (mk : List ℕ → List ℕ → α) : List ℕ → Cont α
  | [], _, _, _, _, accS, accR, out => mk accS accR :: out
  | m :: ms, z, t, h, cap, accS, accR, out =>
    bif Nat.beq (Nat.add (Nat.add z t) h) 0 then
      mk (List.reverseAux (m :: ms) accS) (ones (m :: ms) accR) :: out
    else
      loop (stepZ (splitRowImpl mk ms) m z t h (Nat.sub cap m) accS accR) (nmin m z) out

/-- `splitRow mk l z t h cap accS accR out`: all ways of extending the groups by a new row.  `l`
is the list of the sizes of the groups that are still to be processed, *last group first*; `z`,
`t`, `h` are the numbers of zeros, twos, threes that remain to be placed in them; `accS` and
`accR` are the sizes of the new groups and the new row for the groups processed already.  For
every solution, with new group sizes `S` and new row `R`, the value `mk S R` is prepended to
`out`. -/
@[implemented_by splitRowImpl]
def splitRow (mk : List ℕ → List ℕ → α) (l : List ℕ) : Cont α :=
  List.rec (motive := fun _ => Cont α)
    (fun _ _ _ _ accS accR out => mk accS accR :: out)
    (fun m ms ih z t h cap accS accR out =>
      sel (Nat.beq (Nat.add (Nat.add z t) h) 0)
        (mk (List.reverseAux (m :: ms) accS) (ones (m :: ms) accR) :: out)
        (loop (stepZ ih m z t h (Nat.sub cap m) accS accR) (nmin m z) out)) l

theorem splitRow_nil (mk : List ℕ → List ℕ → α) (z t h cap : ℕ) (accS accR : List ℕ)
    (out : List α) : splitRow mk [] z t h cap accS accR out = mk accS accR :: out := rfl

theorem splitRow_cons (mk : List ℕ → List ℕ → α) (m : ℕ) (ms : List ℕ) (z t h cap : ℕ)
    (accS accR : List ℕ) (out : List α) :
    splitRow mk (m :: ms) z t h cap accS accR out =
      sel (Nat.beq (Nat.add (Nat.add z t) h) 0)
        (mk (List.reverseAux (m :: ms) accS) (ones (m :: ms) accR) :: out)
        (loop (stepZ (splitRow mk ms) m z t h (Nat.sub cap m) accS accR) (nmin m z) out) := rfl

end

/-! ## The enumeration -/

/-- A state of the enumeration: the sizes of the groups of equal columns (from left to right),
and the rows chosen so far. -/
abbrev St := List ℕ × List (List ℕ)

/-- All extensions of the state `s` by a row with `p.1` twos and `p.2` threes, prepended to
`out`. -/
def extSt (n : ℕ) (p : ℕ × ℕ) (s : St) (out : List St) : List St :=
  splitRow (fun S R => (S, snoc s.2 R)) s.1.reverse (1 + p.1 + 2 * p.2) p.1 p.2 n [] [] out

/-- The same as `extSt`, but only the rows are kept. -/
def extSig (n : ℕ) (p : ℕ × ℕ) (s : St) (out : List (List (List ℕ))) : List (List (List ℕ)) :=
  splitRow (fun _ R => snoc s.2 R) s.1.reverse (1 + p.1 + 2 * p.2) p.1 p.2 n [] [] out

/-- The states for the row types `b`, *last row first*. -/
def states (n : ℕ) : List (ℕ × ℕ) → List St
  | [] => [([n], [])]
  | p :: b => (states n b).foldr (extSt n p) []

/-- The signatures for the row types `b`, *last row first*. -/
def sigsR (n : ℕ) : List (ℕ × ℕ) → List (List (List ℕ))
  | [] => [[]]
  | p :: b => (states n b).foldr (extSig n p) []

end Sig

/-- All signatures of the block type `b` at order `n`: lists of `b.length` rows of length `n`. -/
def sigs (n : ℕ) (b : List (ℕ × ℕ)) : List (List (List ℕ)) := Sig.sigsR n b.reverse

/-- The states of the enumeration after the rows `b`: the sizes of the groups of equal columns,
and the rows. -/
def sigStates (n : ℕ) (b : List (ℕ × ℕ)) : List (List ℕ × List (List ℕ)) :=
  Sig.states n b.reverse

/-- The signatures that extend the state `s` by a row of type `p`. -/
def sigExt (n : ℕ) (p : ℕ × ℕ) (s : List ℕ × List (List ℕ)) : List (List (List ℕ)) :=
  Sig.extSig n p s []

/-- The column codes of a signature in base `4`, the first row being the most significant
digit. -/
def sigCodes (B : List (List ℕ)) : List ℕ :=
  B.foldl (fun acc row => List.zipWith (fun c x => 4 * c + x) acc row)
    (List.replicate (B.headD []).length 0)

end Sec11
end Structural
end Minc24
