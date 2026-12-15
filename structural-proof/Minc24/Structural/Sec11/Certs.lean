/-
Section 11, blocks: every signature of every block is excluded by its certificate.
This file is generated together with the files in `Certs/`.
-/
import Minc24.Structural.Sec11.Certs.X9VU_0
import Minc24.Structural.Sec11.Certs.X9UUU_0
import Minc24.Structural.Sec11.Certs.X9UUU_1
import Minc24.Structural.Sec11.Certs.X10VV_0
import Minc24.Structural.Sec11.Certs.X10UUU_0
import Minc24.Structural.Sec11.Certs.X10UUU_1
import Minc24.Structural.Sec11.Certs.X10UUU_2
import Minc24.Structural.Sec11.Certs.T22_0
import Minc24.Structural.Sec11.Certs.T31_0
import Minc24.Structural.Sec11.Certs.T51_0
import Minc24.Structural.Sec11.Certs.T211_0
import Minc24.Structural.Sec11.Certs.T211_1
import Minc24.Structural.Sec11.Certs.T1111_0
import Minc24.Structural.Sec11.Certs.T1111_1
import Minc24.Structural.Sec11.Certs.T1111_2
import Minc24.Structural.Sec11.Certs.T1111_3
import Minc24.Structural.Sec11.Certs.T1111_4
import Minc24.Structural.Sec11.Certs.H1111_0
import Minc24.Structural.Sec11.Certs.H1111_1
import Minc24.Structural.Sec11.Certs.H1111_2
import Minc24.Structural.Sec11.Certs.H1111_3
import Minc24.Structural.Sec11.Certs.H1111_4

namespace Minc24.Structural.Sec11

open Certs

/-- Order 9, block `VU`: 17 signatures. -/
theorem cert9VU (hBlock : BlockVdwStatement) : BlockCertStatement 9 [(2, 0), (1, 0)] :=
  exact_block hBlock 9 16384 _ (forall_mem_of_chunks _ 60 0 _ (fun i hi => absurd hi (Nat.not_lt_zero i))
    (walkAll_mem _ _ _ c9VU_0))

/-- Order 9, block `UUU`: 463 signatures. -/
theorem cert9UUU (hBlock : BlockVdwStatement) : BlockCertStatement 9 [(1, 0), (1, 0), (1, 0)] :=
  exact_block hBlock 9 16384 _ (forall_mem_of_chunks _ 60 7 _
    (fun i hi => by
      interval_cases i
      · exact walkAll_mem _ _ _ c9UUU_0
      · exact walkAll_mem _ _ _ c9UUU_1
      · exact walkAll_mem _ _ _ c9UUU_2
      · exact walkAll_mem _ _ _ c9UUU_3
      · exact walkAll_mem _ _ _ c9UUU_4
      · exact walkAll_mem _ _ _ c9UUU_5
      · exact walkAll_mem _ _ _ c9UUU_6)
    (walkAll_mem _ _ _ c9UUU_7))

/-- Order 10, block `VV`: 40 signatures. -/
theorem cert10VV (hBlock : BlockVdwStatement) : BlockCertStatement 10 [(2, 0), (2, 0)] :=
  exact_block hBlock 10 589824 _ (forall_mem_of_chunks _ 40 0 _ (fun i hi => absurd hi (Nat.not_lt_zero i))
    (walkAll_mem _ _ _ c10VV_0))

/-- Order 10, block `UUU`: 463 signatures. -/
theorem cert10UUU (hBlock : BlockVdwStatement) : BlockCertStatement 10 [(1, 0), (1, 0), (1, 0)] :=
  exact_block hBlock 10 589824 _ (forall_mem_of_chunks _ 40 11 _
    (fun i hi => by
      interval_cases i
      · exact walkAll_mem _ _ _ c10UUU_0
      · exact walkAll_mem _ _ _ c10UUU_1
      · exact walkAll_mem _ _ _ c10UUU_2
      · exact walkAll_mem _ _ _ c10UUU_3
      · exact walkAll_mem _ _ _ c10UUU_4
      · exact walkAll_mem _ _ _ c10UUU_5
      · exact walkAll_mem _ _ _ c10UUU_6
      · exact walkAll_mem _ _ _ c10UUU_7
      · exact walkAll_mem _ _ _ c10UUU_8
      · exact walkAll_mem _ _ _ c10UUU_9
      · exact walkAll_mem _ _ _ c10UUU_10)
    (walkAll_mem _ _ _ c10UUU_11))

/-- Order 11, block `22`: 40 signatures. -/
theorem cert11b22 (hBlock : BlockVdwStatement) (hMix : MixStatement) :
    BlockCertStatement 11 [(2, 0), (2, 0)] :=
  tilt_block hBlock hMix _ (forall_mem_of_chunks _ 150 0 _ (fun i hi => absurd hi (Nat.not_lt_zero i))
    (walkAll_mem _ _ _ c11b22_0))

/-- Order 11, block `31`: 18 signatures. -/
theorem cert11b31 (hBlock : BlockVdwStatement) (hMix : MixStatement) :
    BlockCertStatement 11 [(3, 0), (1, 0)] :=
  tilt_block hBlock hMix _ (forall_mem_of_chunks _ 150 0 _ (fun i hi => absurd hi (Nat.not_lt_zero i))
    (walkAll_mem _ _ _ c11b31_0))

/-- Order 11, block `51`: 13 signatures. -/
theorem cert11b51 (hBlock : BlockVdwStatement) (hMix : MixStatement) :
    BlockCertStatement 11 [(0, 1), (1, 0)] :=
  tilt_block hBlock hMix _ (forall_mem_of_chunks _ 150 0 _ (fun i hi => absurd hi (Nat.not_lt_zero i))
    (walkAll_mem _ _ _ c11b51_0))

/-- Order 11, block `211`: 1042 signatures. -/
theorem cert11b211 (hBlock : BlockVdwStatement) (hMix : MixStatement) :
    BlockCertStatement 11 [(2, 0), (1, 0), (1, 0)] :=
  tilt_block hBlock hMix _ (forall_mem_of_chunks _ 150 6 _
    (fun i hi => by
      interval_cases i
      · exact walkAll_mem _ _ _ c11b211_0
      · exact walkAll_mem _ _ _ c11b211_1
      · exact walkAll_mem _ _ _ c11b211_2
      · exact walkAll_mem _ _ _ c11b211_3
      · exact walkAll_mem _ _ _ c11b211_4
      · exact walkAll_mem _ _ _ c11b211_5)
    (walkAll_mem _ _ _ c11b211_6))

theorem tilts1111 : ∀ idx < 2025, ∃ z, tiltChk (canonSig tbl1111 idx) z = true := by
  intro idx h
  rcases Nat.lt_or_ge idx 80 with h0 | h0
  · exact tiltWalk_spec _ _ _ c1111_0 idx (by omega) (by rw [d1111_0_len]; omega)
  rcases Nat.lt_or_ge idx 160 with h1 | h1
  · exact tiltWalk_spec _ _ _ c1111_1 idx (by omega) (by rw [d1111_1_len]; omega)
  rcases Nat.lt_or_ge idx 240 with h2 | h2
  · exact tiltWalk_spec _ _ _ c1111_2 idx (by omega) (by rw [d1111_2_len]; omega)
  rcases Nat.lt_or_ge idx 320 with h3 | h3
  · exact tiltWalk_spec _ _ _ c1111_3 idx (by omega) (by rw [d1111_3_len]; omega)
  rcases Nat.lt_or_ge idx 400 with h4 | h4
  · exact tiltWalk_spec _ _ _ c1111_4 idx (by omega) (by rw [d1111_4_len]; omega)
  rcases Nat.lt_or_ge idx 480 with h5 | h5
  · exact tiltWalk_spec _ _ _ c1111_5 idx (by omega) (by rw [d1111_5_len]; omega)
  rcases Nat.lt_or_ge idx 560 with h6 | h6
  · exact tiltWalk_spec _ _ _ c1111_6 idx (by omega) (by rw [d1111_6_len]; omega)
  rcases Nat.lt_or_ge idx 640 with h7 | h7
  · exact tiltWalk_spec _ _ _ c1111_7 idx (by omega) (by rw [d1111_7_len]; omega)
  rcases Nat.lt_or_ge idx 720 with h8 | h8
  · exact tiltWalk_spec _ _ _ c1111_8 idx (by omega) (by rw [d1111_8_len]; omega)
  rcases Nat.lt_or_ge idx 800 with h9 | h9
  · exact tiltWalk_spec _ _ _ c1111_9 idx (by omega) (by rw [d1111_9_len]; omega)
  rcases Nat.lt_or_ge idx 880 with h10 | h10
  · exact tiltWalk_spec _ _ _ c1111_10 idx (by omega) (by rw [d1111_10_len]; omega)
  rcases Nat.lt_or_ge idx 960 with h11 | h11
  · exact tiltWalk_spec _ _ _ c1111_11 idx (by omega) (by rw [d1111_11_len]; omega)
  rcases Nat.lt_or_ge idx 1040 with h12 | h12
  · exact tiltWalk_spec _ _ _ c1111_12 idx (by omega) (by rw [d1111_12_len]; omega)
  rcases Nat.lt_or_ge idx 1120 with h13 | h13
  · exact tiltWalk_spec _ _ _ c1111_13 idx (by omega) (by rw [d1111_13_len]; omega)
  rcases Nat.lt_or_ge idx 1200 with h14 | h14
  · exact tiltWalk_spec _ _ _ c1111_14 idx (by omega) (by rw [d1111_14_len]; omega)
  rcases Nat.lt_or_ge idx 1280 with h15 | h15
  · exact tiltWalk_spec _ _ _ c1111_15 idx (by omega) (by rw [d1111_15_len]; omega)
  rcases Nat.lt_or_ge idx 1360 with h16 | h16
  · exact tiltWalk_spec _ _ _ c1111_16 idx (by omega) (by rw [d1111_16_len]; omega)
  rcases Nat.lt_or_ge idx 1440 with h17 | h17
  · exact tiltWalk_spec _ _ _ c1111_17 idx (by omega) (by rw [d1111_17_len]; omega)
  rcases Nat.lt_or_ge idx 1520 with h18 | h18
  · exact tiltWalk_spec _ _ _ c1111_18 idx (by omega) (by rw [d1111_18_len]; omega)
  rcases Nat.lt_or_ge idx 1600 with h19 | h19
  · exact tiltWalk_spec _ _ _ c1111_19 idx (by omega) (by rw [d1111_19_len]; omega)
  rcases Nat.lt_or_ge idx 1680 with h20 | h20
  · exact tiltWalk_spec _ _ _ c1111_20 idx (by omega) (by rw [d1111_20_len]; omega)
  rcases Nat.lt_or_ge idx 1760 with h21 | h21
  · exact tiltWalk_spec _ _ _ c1111_21 idx (by omega) (by rw [d1111_21_len]; omega)
  rcases Nat.lt_or_ge idx 1840 with h22 | h22
  · exact tiltWalk_spec _ _ _ c1111_22 idx (by omega) (by rw [d1111_22_len]; omega)
  rcases Nat.lt_or_ge idx 1920 with h23 | h23
  · exact tiltWalk_spec _ _ _ c1111_23 idx (by omega) (by rw [d1111_23_len]; omega)
  rcases Nat.lt_or_ge idx 2000 with h24 | h24
  · exact tiltWalk_spec _ _ _ c1111_24 idx (by omega) (by rw [d1111_24_len]; omega)
  exact tiltWalk_spec _ _ _ c1111_25 idx (by omega) (by rw [d1111_25_len]; omega)

/-- Order 11, block `1111`: 38093 signatures, 2025 representatives. -/
theorem cert11b1111 (hBlock : BlockVdwStatement) (hMix : MixStatement) :
    BlockCertStatement 11 [(1, 0), (1, 0), (1, 0), (1, 0)] :=
  canon_block hBlock hMix tbl1111 2025 _ tilts1111
    (forall_sigs_concat 11 [(1, 0), (1, 0), (1, 0)] (1, 0) (fun B => ∃ h, hintOK tbl1111 2025 B h = true)
      (forall_mem_of_chunks (fun s => ∀ B ∈ sigExt 11 (1, 0) s, ∃ h, hintOK tbl1111 2025 B h = true) 8 57 _
        (fun i hi => by
          interval_cases i
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_0 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_1 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_2 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_3 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_4 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_5 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_6 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_7 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_8 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_9 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_10 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_11 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_12 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_13 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_14 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_15 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_16 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_17 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_18 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_19 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_20 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_21 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_22 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_23 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_24 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_25 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_26 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_27 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_28 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_29 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_30 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_31 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_32 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_33 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_34 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_35 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_36 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_37 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_38 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_39 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_40 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_41 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_42 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_43 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_44 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_45 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_46 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_47 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_48 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_49 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_50 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_51 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_52 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_53 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_54 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_55 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩)
          · exact fun s hs B hB => hintWalk_mem _ _ _ _ r1111_56 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩))
        (fun s hs B hB => hintWalk_mem _ _ _ _ r1111_57 B (List.mem_flatMap.mpr ⟨s, hs, hB⟩))))

end Minc24.Structural.Sec11
