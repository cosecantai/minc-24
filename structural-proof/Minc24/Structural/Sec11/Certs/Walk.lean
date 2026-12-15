/-
Section 11, blocks: how the certificate data is read and checked signature by signature.

The certificates are stored as natural numbers (lists of digits in a fixed base).  The functions
below decode them and run the verified checkers of `Check.lean` along the list of signatures of
`Sigs.lean`.
-/
import Mathlib
import Minc24.Structural.Sec11.Check
import Minc24.Structural.Sec11.Sigs

namespace Minc24.Structural.Sec11.Certs

/-! ## Decoding -/

/-- The `k` lowest digits of `x` in base `W`, lowest first. -/
def digitsN (W : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => (x % W) :: digitsN W k (x / W)

/-- The digits of `x` in base `W`, lowest first, at most `k` of them. -/
def digitsNZ (W : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => bif Nat.beq x 0 then [] else (x % W) :: digitsNZ W k (x / W)

/-! ## Evaluation order

The kernel evaluates lazily.  The following functions evaluate a list completely before it is
passed on, so that the checkers receive explicit lists of numerals. -/

/-- `k x`, with `x` evaluated first. -/
def forceNat {β : Type} (x : ℕ) (k : ℕ → β) : β :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

theorem forceNat_eq {β : Type} (x : ℕ) (k : ℕ → β) : forceNat x k = k x := by
  cases x <;> rfl

/-- `k l`, with `l` evaluated first. -/
def forceList {β : Type} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | x :: xs, k => forceNat x fun x' => forceList xs fun xs' => k (x' :: xs')

theorem forceList_eq {β : Type} : ∀ (l : List ℕ) (k : List ℕ → β), forceList l k = k l
  | [], _ => rfl
  | x :: xs, k => by rw [forceList, forceNat_eq, forceList_eq xs]

/-- `k L`, with `L` evaluated first. -/
def forceLL {β : Type} : List (List ℕ) → (List (List ℕ) → β) → β
  | [], k => k []
  | x :: xs, k => forceList x fun x' => forceLL xs fun xs' => k (x' :: xs')

theorem forceLL_eq {β : Type} : ∀ (L : List (List ℕ)) (k : List (List ℕ) → β), forceLL L k = k L
  | [], _ => rfl
  | x :: xs, k => by rw [forceLL, forceList_eq, forceLL_eq xs]

/-! ## Walking along a list of signatures -/

/-- Every element of the first list passes the test with the corresponding entry of the second
list. -/
def walkAll {α β : Type} (chk : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => chk a b && walkAll chk as bs

theorem walkAll_mem {α β : Type} (chk : α → β → Bool) :
    ∀ (L : List α) (D : List β), walkAll chk L D = true → ∀ x ∈ L, ∃ d, chk x d = true
  | [], _, _, x, hx => by simp at hx
  | _ :: _, [], h, _, _ => by simp [walkAll] at h
  | a :: as, b :: bs, h, x, hx => by
    simp only [walkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, h.1⟩
    · exact walkAll_mem chk as bs h.2 x hx

/-- A property that holds on consecutive pieces of a list holds on the list. -/
theorem forall_mem_of_chunks {α : Type} (P : α → Prop) (K : ℕ) :
    ∀ (m : ℕ) (L : List α), (∀ i < m, ∀ x ∈ (L.drop (i * K)).take K, P x) →
      (∀ x ∈ L.drop (m * K), P x) → ∀ x ∈ L, P x
  | 0, L, _, h => by simpa using h
  | m + 1, L, h1, h2 => by
    refine forall_mem_of_chunks P K m L (fun i hi => h1 i (by omega)) ?_
    intro x hx
    rw [← List.take_append_drop K (L.drop (m * K))] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 m (by omega) x hx
    · rw [List.drop_drop] at hx
      have e : m * K + K = (m + 1) * K := by ring
      rw [e] at hx
      exact h2 x hx

/-! ## Exact couplings (orders 9 and 10) -/

/-- The exact-coupling test with the counts packed in base `2^20`. -/
def exactChk (n N : ℕ) (B : List (List ℕ)) (code : ℕ) : Bool :=
  forceLL B fun B' => forceList (digitsNZ 1048576 2000 code) fun c => checkExact n N B' c

theorem exact_block (hBlock : BlockVdwStatement) (n N : ℕ) (b : List (ℕ × ℕ))
    (h : ∀ B ∈ sigs n b, ∃ c, exactChk n N B c = true) : BlockCertStatement n b :=
  blockCert_of_sigs n b fun B hB U ρ hU hρ hBl => by
    obtain ⟨c, hc⟩ := h B hB
    rw [exactChk, forceLL_eq, forceList_eq] at hc
    exact checkExact_sound hBlock n N B _ hc U ρ hU hρ hBl

/-! ## Tilts (order 11) -/

/-- The tilt test with each row of tilts packed in base `2^24`. -/
def tiltChk (B : List (List ℕ)) (codes : List ℕ) : Bool :=
  forceLL B fun B' => forceLL (codes.map (digitsN 16777216 11)) fun z => checkTilt 11 B' z

theorem tilt_block (hBlock : BlockVdwStatement) (hMix : MixStatement) (b : List (ℕ × ℕ))
    (h : ∀ B ∈ sigs 11 b, ∃ c, tiltChk B c = true) : BlockCertStatement 11 b :=
  blockCert_of_sigs 11 b fun B hB U ρ hU hρ hBl => by
    obtain ⟨c, hc⟩ := h B hB
    rw [tiltChk, forceLL_eq, forceLL_eq] at hc
    exact checkTilt_sound hBlock hMix 11 B _ hc U ρ hU hρ hBl

/-! ## Four rows: representatives under permutations of the rows -/

/-- The signature number `idx` of a table of signatures with four rows of length 11, packed with
two bits for each entry. -/
def canonSig (tbl idx : ℕ) : List (List ℕ) :=
  let x := (tbl / Nat.pow 2 (88 * idx)) % 309485009821345068724781056
  [digitsN 4 11 (x % 4194304), digitsN 4 11 ((x / 4194304) % 4194304),
    digitsN 4 11 ((x / 17592186044416) % 4194304), digitsN 4 11 (x / 73786976294838206464)]

/-- The hint `h` reduces the signature `B` to one of the first `M` signatures of the table. -/
def hintOK (tbl M : ℕ) (B : List (List ℕ)) (h : ℕ) : Bool :=
  Nat.blt (h / 256) M &&
    forceLL B fun B' => forceLL (canonSig tbl (h / 256)) fun C =>
      forceList (digitsN 4 4 (h % 256)) fun ψ => reducesInv 11 B' C ψ

/-- The hints are packed in base `2^20`. -/
def hintWalk (tbl M : ℕ) : List (List (List ℕ)) → ℕ → Bool
  | [], _ => true
  | B :: Bs, H => hintOK tbl M B (H % 1048576) && hintWalk tbl M Bs (H / 1048576)

theorem hintWalk_mem (tbl M : ℕ) :
    ∀ (L : List (List (List ℕ))) (H : ℕ), hintWalk tbl M L H = true →
      ∀ B ∈ L, ∃ h, hintOK tbl M B h = true
  | [], _, _, B, hB => by simp at hB
  | A :: As, H, h, B, hB => by
    simp only [hintWalk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨_, h.1⟩
    · exact hintWalk_mem tbl M As _ h.2 B hB

/-- The tilt test for the signatures `s, s + 1, …` of the table. -/
def tiltWalk (tbl : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | idx, z :: zs => tiltChk (canonSig tbl idx) z && tiltWalk tbl (idx + 1) zs

theorem tiltWalk_spec (tbl : ℕ) :
    ∀ (D : List (List ℕ)) (s : ℕ), tiltWalk tbl s D = true →
      ∀ idx, s ≤ idx → idx < s + D.length → ∃ z, tiltChk (canonSig tbl idx) z = true
  | [], s, _, idx, h1, h2 => by simp at h2; omega
  | z :: zs, s, h, idx, h1, h2 => by
    simp only [tiltWalk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨z, h.1⟩
    · refine tiltWalk_spec tbl zs (s + 1) h.2 idx hlt ?_
      simp only [List.length_cons] at h2
      omega

theorem canon_block (hBlock : BlockVdwStatement) (hMix : MixStatement) (tbl M : ℕ)
    (b : List (ℕ × ℕ)) (hT : ∀ idx < M, ∃ z, tiltChk (canonSig tbl idx) z = true)
    (hH : ∀ B ∈ sigs 11 b, ∃ h, hintOK tbl M B h = true) : BlockCertStatement 11 b :=
  blockCert_of_sigs 11 b fun B hB U ρ hU hρ hBl => by
    obtain ⟨h, hh⟩ := hH B hB
    simp only [hintOK, Bool.and_eq_true, forceLL_eq, forceList_eq] at hh
    have hlt : h / 256 < M := Nat.blt_eq.mp hh.1
    obtain ⟨z, hz⟩ := hT _ hlt
    rw [tiltChk, forceLL_eq, forceLL_eq] at hz
    exact cert_of_reducesInv 11 B _ _ hh.2
      (fun U' ρ' hU' hρ' hB' => checkTilt_sound hBlock hMix 11 _ _ hz U' ρ' hU' hρ' hB')
      U ρ hU hρ hBl

end Minc24.Structural.Sec11.Certs
