module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0011A
public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0011B
public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0011C
public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0011D
public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0011E
public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0111A
public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWords0111B

/-!
# Single-cell and white-prefix period-4 absorption for `0011` and `0111`

The analogue of `Rule30EtherSingleCell` (which treats `0001`) for the other two period-4 driver
words. For every position `p` and phase `φ`, one black cell enters the ether-and-wall family
(`singleCell_absorption_0011`, `singleCell_absorption_0111`). Every right half white on columns
`1..27` (`0011`) or `1..29` (`0111`) enters (`absorption_high_0011`, `absorption_high_0111`).
These are partial results; they prove neither `Absorption w0011 A0011` nor
`Absorption w0111 A0111`, and do not exclude period 4.

Method, as in `Rule30EtherSingleCell`: the all-white right half enters at time `≤ 12` (`0011`)
or `≤ 16` (`0111`) with the wall window inside columns `1..15` resp. `1..13`, so any right half
white on the backward light cone of that window agrees with the all-white orbit there
(`white_transfer`). The single cells inside the cone are checked by kernel evaluation of the row
recurrence (`famW_sound`, in `Rule30Certificates.EtherSingleCellWordsCheck`; the 224 cases are in
`Rule30Certificates.EtherSingleCellWords0011A`–`E` and `…0111A`–`B`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Word `0011` -/

/-- White-prefix absorption for `0011` at phase `φ < 4`: every right half white on columns
`1, …, 27` enters the family; the witness is the all-white entry, transferred by the light cone. -/
theorem absorption_high_0011_mod (x : Nat → Bool) (φ : Nat)
    (hx0 : ∀ i, 1 ≤ i → i ≤ 27 → x i = false) (hφ : φ < 4) :
    ∃ a ∈ A0011, ∃ t1,
      InFamily (drv (fun t => wordAt w0011 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  have hc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨(0, 0), by decide, 12,
      white_transfer (k := 2) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩
  · exact ⟨(0, 0), by decide, 11,
      white_transfer (k := 2) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩
  · exact ⟨(0, 0), by decide, 10,
      white_transfer (k := 2) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩
  · exact ⟨(1, 3), by decide, 9,
      white_transfer (k := 1) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩

/-- **White-prefix absorption for `0011`.** Every right half white on columns `1, …, 27` (of
arbitrary support, finite or not), driven by `0011^∞` at any phase `φ`, enters the ether-and-wall
family for an alignment in `A0011`. -/
theorem absorption_high_0011 (x : Nat → Bool) (φ : Nat)
    (hx0 : ∀ i, 1 ≤ i → i ≤ 27 → x i = false) :
    ∃ a ∈ A0011, ∃ t1,
      InFamily (drv (fun t => wordAt w0011 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  obtain ⟨a, ha, t1, hIF⟩ := absorption_high_0011_mod x (φ % 4) hx0 (Nat.mod_lt _ (by decide))
  exact ⟨a, ha, t1, phase_reduce (wordAt_mod w0011 φ) hIF⟩

/-- The finite check for `0011`: `1 ≤ p ≤ 27`, `φ < 4`. -/
theorem small_case_0011 {p φ : Nat} (hp1 : 1 ≤ p) (hpP : p ≤ 27) (hφ : φ < 4) :
    ∃ a ∈ A0011, ∃ t1,
      InFamily (drv (fun n => wordAt w0011 (n + φ)) (delta p)) a.1 (a.2 + φ) t1 := by
  have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 := by omega
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 8, c0011_1_0⟩
    · exact ⟨(1, 3), by decide, 8, c0011_1_1⟩
    · exact ⟨(0, 0), by decide, 9, c0011_1_2⟩
    · exact ⟨(0, 0), by decide, 9, c0011_1_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 8, c0011_2_0⟩
    · exact ⟨(1, 3), by decide, 336, c0011_2_1⟩
    · exact ⟨(0, 0), by decide, 8, c0011_2_2⟩
    · exact ⟨(0, 0), by decide, 8, c0011_2_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 203, c0011_3_0⟩
    · exact ⟨(1, 3), by decide, 198, c0011_3_1⟩
    · exact ⟨(4, 0), by decide, 10, c0011_3_2⟩
    · exact ⟨(1, 3), by decide, 6, c0011_3_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 13, c0011_4_0⟩
    · exact ⟨(0, 0), by decide, 27, c0011_4_1⟩
    · exact ⟨(1, 3), by decide, 33, c0011_4_2⟩
    · exact ⟨(1, 3), by decide, 334, c0011_4_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(4, 0), by decide, 8, c0011_5_0⟩
    · exact ⟨(1, 3), by decide, 24, c0011_5_1⟩
    · exact ⟨(1, 3), by decide, 272, c0011_5_2⟩
    · exact ⟨(0, 0), by decide, 19, c0011_5_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 366, c0011_6_0⟩
    · exact ⟨(1, 3), by decide, 44, c0011_6_1⟩
    · exact ⟨(1, 3), by decide, 225, c0011_6_2⟩
    · exact ⟨(0, 0), by decide, 101, c0011_6_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 36, c0011_7_0⟩
    · exact ⟨(1, 3), by decide, 30, c0011_7_1⟩
    · exact ⟨(0, 0), by decide, 22, c0011_7_2⟩
    · exact ⟨(0, 0), by decide, 21, c0011_7_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 296, c0011_8_0⟩
    · exact ⟨(0, 0), by decide, 77, c0011_8_1⟩
    · exact ⟨(0, 0), by decide, 78, c0011_8_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_8_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 33, c0011_9_0⟩
    · exact ⟨(1, 3), by decide, 313, c0011_9_1⟩
    · exact ⟨(1, 3), by decide, 26, c0011_9_2⟩
    · exact ⟨(1, 3), by decide, 96, c0011_9_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 22, c0011_10_0⟩
    · exact ⟨(0, 0), by decide, 291, c0011_10_1⟩
    · exact ⟨(1, 3), by decide, 61, c0011_10_2⟩
    · exact ⟨(0, 0), by decide, 337, c0011_10_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 180, c0011_11_0⟩
    · exact ⟨(1, 3), by decide, 142, c0011_11_1⟩
    · exact ⟨(0, 0), by decide, 32, c0011_11_2⟩
    · exact ⟨(0, 0), by decide, 180, c0011_11_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 107, c0011_12_0⟩
    · exact ⟨(0, 0), by decide, 21, c0011_12_1⟩
    · exact ⟨(0, 0), by decide, 230, c0011_12_2⟩
    · exact ⟨(1, 3), by decide, 18, c0011_12_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 226, c0011_13_0⟩
    · exact ⟨(0, 0), by decide, 53, c0011_13_1⟩
    · exact ⟨(0, 0), by decide, 48, c0011_13_2⟩
    · exact ⟨(0, 0), by decide, 95, c0011_13_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 25, c0011_14_0⟩
    · exact ⟨(1, 3), by decide, 164, c0011_14_1⟩
    · exact ⟨(0, 0), by decide, 7, c0011_14_2⟩
    · exact ⟨(1, 3), by decide, 29, c0011_14_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 121, c0011_15_0⟩
    · exact ⟨(0, 0), by decide, 292, c0011_15_1⟩
    · exact ⟨(1, 3), by decide, 305, c0011_15_2⟩
    · exact ⟨(1, 3), by decide, 282, c0011_15_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 9, c0011_16_0⟩
    · exact ⟨(1, 3), by decide, 28, c0011_16_1⟩
    · exact ⟨(1, 3), by decide, 197, c0011_16_2⟩
    · exact ⟨(1, 3), by decide, 7, c0011_16_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 323, c0011_17_0⟩
    · exact ⟨(1, 3), by decide, 134, c0011_17_1⟩
    · exact ⟨(1, 3), by decide, 95, c0011_17_2⟩
    · exact ⟨(1, 3), by decide, 50, c0011_17_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 130, c0011_18_0⟩
    · exact ⟨(1, 3), by decide, 283, c0011_18_1⟩
    · exact ⟨(0, 0), by decide, 9, c0011_18_2⟩
    · exact ⟨(1, 3), by decide, 307, c0011_18_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 133, c0011_19_0⟩
    · exact ⟨(1, 3), by decide, 405, c0011_19_1⟩
    · exact ⟨(0, 0), by decide, 296, c0011_19_2⟩
    · exact ⟨(1, 3), by decide, 16, c0011_19_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 11, c0011_20_0⟩
    · exact ⟨(1, 3), by decide, 405, c0011_20_1⟩
    · exact ⟨(0, 0), by decide, 74, c0011_20_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_20_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 112, c0011_21_0⟩
    · exact ⟨(1, 3), by decide, 174, c0011_21_1⟩
    · exact ⟨(0, 0), by decide, 26, c0011_21_2⟩
    · exact ⟨(0, 0), by decide, 73, c0011_21_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(1, 3), by decide, 63, c0011_22_0⟩
    · exact ⟨(0, 0), by decide, 19, c0011_22_1⟩
    · exact ⟨(0, 0), by decide, 10, c0011_22_2⟩
    · exact ⟨(1, 3), by decide, 17, c0011_22_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 19, c0011_23_0⟩
    · exact ⟨(0, 0), by decide, 11, c0011_23_1⟩
    · exact ⟨(0, 0), by decide, 11, c0011_23_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_23_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 12, c0011_24_0⟩
    · exact ⟨(0, 0), by decide, 19, c0011_24_1⟩
    · exact ⟨(0, 0), by decide, 16, c0011_24_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_24_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 13, c0011_25_0⟩
    · exact ⟨(0, 0), by decide, 17, c0011_25_1⟩
    · exact ⟨(0, 0), by decide, 10, c0011_25_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_25_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 18, c0011_26_0⟩
    · exact ⟨(0, 0), by decide, 11, c0011_26_1⟩
    · exact ⟨(0, 0), by decide, 10, c0011_26_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_26_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by decide, 12, c0011_27_0⟩
    · exact ⟨(0, 0), by decide, 11, c0011_27_1⟩
    · exact ⟨(0, 0), by decide, 10, c0011_27_2⟩
    · exact ⟨(1, 3), by decide, 9, c0011_27_3⟩

/-- Single-cell absorption for `0011` at phase `φ < 4`. -/
theorem singleCell_0011_mod (x : Nat → Bool) (p φ : Nat) (hx : x p = true)
    (hx' : ∀ q, q ≠ p → x q = false) (hφ : φ < 4) :
    ∃ a ∈ A0011, ∃ t1,
      InFamily (drv (fun t => wordAt w0011 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  rcases Nat.lt_or_ge 27 p with hbig | hsmall
  · exact absorption_high_0011_mod x φ (fun i hi1 hiP => hx' i (by omega)) hφ
  · rcases Nat.eq_zero_or_pos p with hp0 | hp
    · exact absorption_high_0011_mod x φ (fun i hi1 _ => hx' i (by omega)) hφ
    · have hxeq : x = delta p := delta_eq hx hx'
      rw [hxeq]
      exact small_case_0011 hp hsmall hφ

/-- **Single-cell absorption for `w = 0011`.** The right half with one black cell at `p` and all
other cells white, driven by `0011^∞` at phase `φ`, eventually enters the ether-and-wall family
for an alignment in `A0011`. This is the single-cell restriction of
`Rule30Ether.Absorption w0011 A0011`, not the full conjecture. -/
theorem singleCell_absorption_0011 (x : Nat → Bool) (p φ : Nat) (hx : x p = true)
    (hx' : ∀ q, q ≠ p → x q = false) :
    ∃ a ∈ A0011, ∃ t1,
      InFamily (drv (fun t => wordAt w0011 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  obtain ⟨a, ha, t1, hIF⟩ := singleCell_0011_mod x p (φ % 4) hx hx' (Nat.mod_lt _ (by decide))
  exact ⟨a, ha, t1, phase_reduce (wordAt_mod w0011 φ) hIF⟩

/-- **At most one black cell, or white on `1..27`, for `0011`.** -/
theorem atMostOneBlack_or_high_absorption_0011 (x : Nat → Bool) (φ : Nat)
    (h : (∀ p q : Nat, x p = true → x q = true → p = q) ∨ (∀ i, 1 ≤ i → i ≤ 27 → x i = false)) :
    ∃ a ∈ A0011, ∃ t1,
      InFamily (drv (fun t => wordAt w0011 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  rcases h with huniq | hhigh
  · by_cases hex : ∃ p, x p = true
    · obtain ⟨p, hp⟩ := hex
      exact singleCell_absorption_0011 x p φ hp (fun q hne => by
        cases hq : x q
        · rfl
        · exact False.elim (hne (huniq q p hq hp)))
    · exact absorption_high_0011 x φ (fun i _ _ => by
        cases hi : x i
        · rfl
        · exact False.elim (hex ⟨i, hi⟩))
  · exact absorption_high_0011 x φ hhigh

/-! ## Word `0111` -/

/-- White-prefix absorption for `0111` at phase `φ < 4`: every right half white on columns
`1, …, 29` enters the family; the witness is the all-white entry, transferred by the light cone. -/
theorem absorption_high_0111_mod (x : Nat → Bool) (φ : Nat)
    (hx0 : ∀ i, 1 ≤ i → i ≤ 29 → x i = false) (hφ : φ < 4) :
    ∃ a ∈ A0111, ∃ t1,
      InFamily (drv (fun t => wordAt w0111 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  have hc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨(2, 2), by decide, 9,
      white_transfer (k := 0) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩
  · exact ⟨(2, 2), by decide, 8,
      white_transfer (k := 0) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩
  · exact ⟨(2, 2), by decide, 8,
      white_transfer (k := 0) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩
  · exact ⟨(2, 2), by decide, 16,
      white_transfer (k := 0) (by decide +kernel) (fun i h1 h2 => hx0 i h1 (by omega))⟩

/-- **White-prefix absorption for `0111`.** Every right half white on columns `1, …, 29` (of
arbitrary support, finite or not), driven by `0111^∞` at any phase `φ`, enters the ether-and-wall
family for an alignment in `A0111`. -/
theorem absorption_high_0111 (x : Nat → Bool) (φ : Nat)
    (hx0 : ∀ i, 1 ≤ i → i ≤ 29 → x i = false) :
    ∃ a ∈ A0111, ∃ t1,
      InFamily (drv (fun t => wordAt w0111 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  obtain ⟨a, ha, t1, hIF⟩ := absorption_high_0111_mod x (φ % 4) hx0 (Nat.mod_lt _ (by decide))
  exact ⟨a, ha, t1, phase_reduce (wordAt_mod w0111 φ) hIF⟩

/-- The finite check for `0111`: `1 ≤ p ≤ 29`, `φ < 4`. -/
theorem small_case_0111 {p φ : Nat} (hp1 : 1 ≤ p) (hpP : p ≤ 29) (hφ : φ < 4) :
    ∃ a ∈ A0111, ∃ t1,
      InFamily (drv (fun n => wordAt w0111 (n + φ)) (delta p)) a.1 (a.2 + φ) t1 := by
  have hp : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 := by omega
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 15, c0111_1_0⟩
    · exact ⟨(2, 2), by decide, 7, c0111_1_1⟩
    · exact ⟨(2, 2), by decide, 7, c0111_1_2⟩
    · exact ⟨(2, 2), by decide, 7, c0111_1_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 6, c0111_2_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_2_1⟩
    · exact ⟨(2, 2), by decide, 6, c0111_2_2⟩
    · exact ⟨(2, 2), by decide, 6, c0111_2_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 43, c0111_3_0⟩
    · exact ⟨(2, 2), by decide, 95, c0111_3_1⟩
    · exact ⟨(2, 2), by decide, 13, c0111_3_2⟩
    · exact ⟨(2, 2), by decide, 296, c0111_3_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 30, c0111_4_0⟩
    · exact ⟨(2, 2), by decide, 131, c0111_4_1⟩
    · exact ⟨(2, 2), by decide, 4, c0111_4_2⟩
    · exact ⟨(2, 2), by decide, 28, c0111_4_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 11, c0111_5_0⟩
    · exact ⟨(2, 2), by decide, 21, c0111_5_1⟩
    · exact ⟨(2, 2), by decide, 54, c0111_5_2⟩
    · exact ⟨(2, 2), by decide, 93, c0111_5_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 31, c0111_6_0⟩
    · exact ⟨(2, 2), by decide, 53, c0111_6_1⟩
    · exact ⟨(2, 2), by decide, 81, c0111_6_2⟩
    · exact ⟨(2, 2), by decide, 112, c0111_6_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_7_0⟩
    · exact ⟨(2, 2), by decide, 16, c0111_7_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_7_2⟩
    · exact ⟨(2, 2), by decide, 152, c0111_7_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 19, c0111_8_0⟩
    · exact ⟨(2, 2), by decide, 26, c0111_8_1⟩
    · exact ⟨(2, 2), by decide, 33, c0111_8_2⟩
    · exact ⟨(2, 2), by decide, 20, c0111_8_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 36, c0111_9_0⟩
    · exact ⟨(2, 2), by decide, 59, c0111_9_1⟩
    · exact ⟨(2, 2), by decide, 48, c0111_9_2⟩
    · exact ⟨(2, 2), by decide, 21, c0111_9_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 62, c0111_10_0⟩
    · exact ⟨(2, 2), by decide, 9, c0111_10_1⟩
    · exact ⟨(2, 2), by decide, 5, c0111_10_2⟩
    · exact ⟨(2, 2), by decide, 36, c0111_10_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 18, c0111_11_0⟩
    · exact ⟨(2, 2), by decide, 15, c0111_11_1⟩
    · exact ⟨(2, 2), by decide, 54, c0111_11_2⟩
    · exact ⟨(2, 2), by decide, 70, c0111_11_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 51, c0111_12_0⟩
    · exact ⟨(2, 2), by decide, 153, c0111_12_1⟩
    · exact ⟨(2, 2), by decide, 98, c0111_12_2⟩
    · exact ⟨(2, 2), by decide, 17, c0111_12_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 60, c0111_13_0⟩
    · exact ⟨(2, 2), by decide, 182, c0111_13_1⟩
    · exact ⟨(2, 2), by decide, 94, c0111_13_2⟩
    · exact ⟨(2, 2), by decide, 69, c0111_13_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 79, c0111_14_0⟩
    · exact ⟨(2, 2), by decide, 7, c0111_14_1⟩
    · exact ⟨(2, 2), by decide, 7, c0111_14_2⟩
    · exact ⟨(2, 2), by decide, 102, c0111_14_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 7, c0111_15_0⟩
    · exact ⟨(2, 2), by decide, 69, c0111_15_1⟩
    · exact ⟨(2, 2), by decide, 90, c0111_15_2⟩
    · exact ⟨(2, 2), by decide, 25, c0111_15_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 215, c0111_16_0⟩
    · exact ⟨(2, 2), by decide, 154, c0111_16_1⟩
    · exact ⟨(2, 2), by decide, 73, c0111_16_2⟩
    · exact ⟨(2, 2), by decide, 97, c0111_16_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 146, c0111_17_0⟩
    · exact ⟨(2, 2), by decide, 139, c0111_17_1⟩
    · exact ⟨(2, 2), by decide, 15, c0111_17_2⟩
    · exact ⟨(2, 2), by decide, 83, c0111_17_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 16, c0111_18_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_18_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_18_2⟩
    · exact ⟨(2, 2), by decide, 83, c0111_18_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_19_0⟩
    · exact ⟨(2, 2), by decide, 81, c0111_19_1⟩
    · exact ⟨(2, 2), by decide, 9, c0111_19_2⟩
    · exact ⟨(2, 2), by decide, 27, c0111_19_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 86, c0111_20_0⟩
    · exact ⟨(2, 2), by decide, 17, c0111_20_1⟩
    · exact ⟨(2, 2), by decide, 14, c0111_20_2⟩
    · exact ⟨(2, 2), by decide, 17, c0111_20_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 17, c0111_21_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_21_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_21_2⟩
    · exact ⟨(2, 2), by decide, 35, c0111_21_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_22_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_22_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_22_2⟩
    · exact ⟨(2, 2), by decide, 16, c0111_22_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_23_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_23_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_23_2⟩
    · exact ⟨(2, 2), by decide, 16, c0111_23_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_24_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_24_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_24_2⟩
    · exact ⟨(2, 2), by decide, 16, c0111_24_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_25_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_25_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_25_2⟩
    · exact ⟨(2, 2), by decide, 15, c0111_25_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_26_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_26_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_26_2⟩
    · exact ⟨(2, 2), by decide, 15, c0111_26_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_27_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_27_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_27_2⟩
    · exact ⟨(2, 2), by decide, 16, c0111_27_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_28_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_28_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_28_2⟩
    · exact ⟨(2, 2), by decide, 16, c0111_28_3⟩
  · have hφc : φ = 0 ∨ φ = 1 ∨ φ = 2 ∨ φ = 3 := by omega
    rcases hφc with rfl | rfl | rfl | rfl
    · exact ⟨(2, 2), by decide, 9, c0111_29_0⟩
    · exact ⟨(2, 2), by decide, 8, c0111_29_1⟩
    · exact ⟨(2, 2), by decide, 8, c0111_29_2⟩
    · exact ⟨(2, 2), by decide, 16, c0111_29_3⟩

/-- Single-cell absorption for `0111` at phase `φ < 4`. -/
theorem singleCell_0111_mod (x : Nat → Bool) (p φ : Nat) (hx : x p = true)
    (hx' : ∀ q, q ≠ p → x q = false) (hφ : φ < 4) :
    ∃ a ∈ A0111, ∃ t1,
      InFamily (drv (fun t => wordAt w0111 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  rcases Nat.lt_or_ge 29 p with hbig | hsmall
  · exact absorption_high_0111_mod x φ (fun i hi1 hiP => hx' i (by omega)) hφ
  · rcases Nat.eq_zero_or_pos p with hp0 | hp
    · exact absorption_high_0111_mod x φ (fun i hi1 _ => hx' i (by omega)) hφ
    · have hxeq : x = delta p := delta_eq hx hx'
      rw [hxeq]
      exact small_case_0111 hp hsmall hφ

/-- **Single-cell absorption for `w = 0111`.** The right half with one black cell at `p` and all
other cells white, driven by `0111^∞` at phase `φ`, eventually enters the ether-and-wall family
for an alignment in `A0111`. This is the single-cell restriction of
`Rule30Ether.Absorption w0111 A0111`, not the full conjecture. -/
theorem singleCell_absorption_0111 (x : Nat → Bool) (p φ : Nat) (hx : x p = true)
    (hx' : ∀ q, q ≠ p → x q = false) :
    ∃ a ∈ A0111, ∃ t1,
      InFamily (drv (fun t => wordAt w0111 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  obtain ⟨a, ha, t1, hIF⟩ := singleCell_0111_mod x p (φ % 4) hx hx' (Nat.mod_lt _ (by decide))
  exact ⟨a, ha, t1, phase_reduce (wordAt_mod w0111 φ) hIF⟩

/-- **At most one black cell, or white on `1..29`, for `0111`.** -/
theorem atMostOneBlack_or_high_absorption_0111 (x : Nat → Bool) (φ : Nat)
    (h : (∀ p q : Nat, x p = true → x q = true → p = q) ∨ (∀ i, 1 ≤ i → i ≤ 29 → x i = false)) :
    ∃ a ∈ A0111, ∃ t1,
      InFamily (drv (fun t => wordAt w0111 (t + φ)) x) a.1 (a.2 + φ) t1 := by
  rcases h with huniq | hhigh
  · by_cases hex : ∃ p, x p = true
    · obtain ⟨p, hp⟩ := hex
      exact singleCell_absorption_0111 x p φ hp (fun q hne => by
        cases hq : x q
        · rfl
        · exact False.elim (hne (huniq q p hq hp)))
    · exact absorption_high_0111 x φ (fun i _ _ => by
        cases hi : x i
        · rfl
        · exact False.elim (hex ⟨i, hi⟩))
  · exact absorption_high_0111 x φ hhigh

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
