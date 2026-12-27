module

public import Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam

/-!
# Certificate data and seam induction for the `101` relaxation (`b = 5`)

Finite base table (`base101`, rows `0..60`), five-zone seam table (`zone101`, 18 stages),
packed bitwise kernel checks, and all-`k` inductive proof `row101_spec` for the `b = 5` (`101`)
witness of `Rule30AllEightBitsNecessity`, satisfying
`2 * sumNat (36 * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row101 t)) = 2931 * 3 ^ k - 2496 * 2 ^ k + 333`
for every `k : Nat`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.AllEightBits101

open Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary renaming total → sumNat

open Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam

def base101 : Nat → Nat
  | 0 => 1
  | 1 => 7
  | 2 => 19
  | 3 => 123
  | 4 => 283
  | 5 => 1883
  | 6 => 5083
  | 7 => 30939
  | 8 => 72411
  | 9 => 480987
  | 10 => 1242843
  | 11 => 8271579
  | 12 => 17217243
  | 13 => 118863579
  | 14 => 325957339
  | 15 => 2070787803
  | 16 => 4755142363
  | 17 => 31598687963
  | 18 => 85285779163
  | 19 => 519077476059
  | 20 => 1214862178011
  | 21 => 8069629982427
  | 22 => 20498038203539
  | 23 => 140737488355323
  | 24 => 281474976710675
  | 25 => 1970324836974715
  | 26 => 5348024557502747
  | 27 => 34621422135412571
  | 28 => 79657418409120731
  | 29 => 530017381146196187
  | 30 => 1430737306620336859
  | 31 => 8708554304451466971
  | 32 => 20381884538596554459
  | 33 => 135385804623136569051
  | 34 => 349829204480019052251
  | 35 => 2328242506385470109403
  | 36 => 4846223072447030998747
  | 37 => 33457123130772290385627
  | 38 => 91748834403697157846747
  | 39 => 582874948622167103616731
  | 40 => 1338453585881364024899291
  | 41 => 8894239958473230158509787
  | 42 => 24005812703656790627038939
  | 43 => 146107320484741192040167131
  | 44 => 341953303262323900165240539
  | 45 => 2271398911367389985618376411
  | 46 => 5869162150540395017904436955
  | 47 => 39061429453879670131311621851
  | 48 => 81306133294493368769267480283
  | 49 => 561317383527399570361402898139
  | 50 => 1539290014562849987531711035099
  | 51 => 9779018916046341097260281870043
  | 52 => 22455524918328635112227313923803
  | 53 => 149220584941151575261897634461403
  | 54 => 402750704986797455561238275536603
  | 55 => 2451274074955616168379910655424219
  | 56 => 5737024430747186777059365363758811
  | 57 => 38107750158175252773679178416240347
  | 58 => 96799248576970715074747110137603219
  | 59 => 664613997892457936451903530140172283
  | 60 => 1329227995784915872903807060280344595
  | _ => 0

def zone101 : Nat → ZoneSpec
  | 0 => ⟨12, 73, 24, 1755, 6746237832670868059867, 14380431, true, true, false, true, true, false⟩
  | 1 => ⟨12, 73, 24, 1755, 6746237832670874154715, 7190193, true, true, false, true, true, false⟩
  | 2 => ⟨12, 73, 24, 1755, 6746237832670930384603, 11983703, true, true, false, true, true, false⟩
  | 3 => ⟨12, 73, 24, 1755, 6746237832670867732187, 14380521, true, true, false, true, true, false⟩
  | 4 => ⟨12, 73, 24, 1755, 6746237832670875596507, 7190079, true, true, false, true, true, false⟩
  | 5 => ⟨12, 73, 24, 1755, 6746237832670921733851, 11983553, true, true, false, true, true, false⟩
  | 6 => ⟨12, 73, 24, 1755, 6746237832670921733851, 14380359, true, true, false, true, true, false⟩
  | 7 => ⟨12, 73, 24, 1755, 6746237832670921733851, 7190233, true, true, false, true, true, false⟩
  | 8 => ⟨12, 73, 24, 1755, 6746237832670921733851, 11983727, true, true, false, true, true, false⟩
  | 9 => ⟨12, 73, 24, 1755, 6746237832670921733851, 14380465, true, true, false, true, true, false⟩
  | 10 => ⟨12, 73, 24, 1755, 6746237832670921733851, 7190231, true, true, false, true, true, false⟩
  | 11 => ⟨12, 73, 24, 1755, 6746237832670921733851, 11983737, true, true, false, true, true, false⟩
  | 12 => ⟨12, 73, 24, 1755, 6746237832670921733851, 14380431, true, true, false, true, true, false⟩
  | 13 => ⟨12, 73, 24, 1755, 6746237832670921733851, 7190193, true, true, false, true, true, false⟩
  | 14 => ⟨12, 73, 24, 1755, 6746237832670921733851, 11983703, true, true, false, true, true, false⟩
  | 15 => ⟨12, 73, 24, 1171, 1349247566534184346770, 4793513, false, true, false, false, true, false⟩
  | 16 => ⟨12, 73, 24, 4091, 9444732965739290427391, 16777215, true, true, true, true, true, true⟩
  | 17 => ⟨12, 73, 24, 19, 0, 1, false, false, false, false, false, false⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, false, false, false, false, false, false⟩

def cert101 : FiveZoneCert where
  b := 5
  C := 36
  shift := 2
  msOff := 27
  L := 12
  M := 73
  R := 24
  w0 := 135
  ms0 := 24
  msMod := 0
  base := base101
  zone := zone101
  wBase16 := 2636
  wSlope16 := 1536
  wTail4Base := 310
  wTail4Slope := 192
  wTailRBase := 159
  wTailRSlope := 96
  sumShift := 4
  sumT0 := 384
  sumT1 := 2067
  A := 2931
  B := 2496
  D := 333

private theorem base101_valid_ok :
    allBelow 60 (fun t => checkStepBits 5 (2 * t + 1) (base101 t) (base101 (t + 1))) = true := by
  decide +kernel

private theorem zone101_dims_ok :
    allBelow 18 (fun i => (zone101 i).L == 12 && (zone101 i).M == 73 && (zone101 i).R == 24) = true := by
  decide +kernel

private theorem base101_tail_ok :
    allBelow 6 (fun r => base101 (55 + r) == packTwoZone (zone101 (12 + r)) (2 * (55 + r) + 1)) = true := by
  decide +kernel

private theorem zone101_steps_ok :
    allBelow 17 (fun i => checkStepBits 5 (135 + 2 * i) (packZone (zone101 i) (135 + 2 * i) 24)
      (packZone (zone101 (i + 1)) (135 + 2 * i + 2) 24)) = true := by
  decide +kernel

private theorem zone101_healed_ok :
    allBelow 6 (fun r => isHealedZone (zone101 (12 + r)) 0) = true := by
  decide +kernel

private theorem zone101_concat_seam_ok :
    checkConcatBits (zone101 14) (zone101 12) (zone101 0) 115 5 111 93 = true := by
  decide +kernel

private theorem zone101_t0_concat_ok :
    packTwoZone (zone101 17) 121 = glueBits 120 (base101 2 &&& ((1 <<< 5) - 1)) (base101 0) := by
  decide +kernel

private theorem base101_sums_ok :
    sumNat 2 (fun t => popcountBits (2 * t + 1) (base101 t)) = 4 ∧
    sumNat 24 (fun t => popcountBits (2 * t + 1) (base101 t)) = 384 ∧
    sumNat 60 (fun t => popcountBits (2 * t + 1) (base101 t)) = 2067 := by
  decide +kernel

private theorem zone101_weights_base :
    sumNat 16 (fun idx => zoneWeightFast (zone101 (idx + 1)) (233 + 2 * idx) 93) = 2636 ∧
    sumNat 16 (fun idx => 24 * zoneBulkLWt (zone101 (idx + 1)) + 24 * zoneBulkRWt (zone101 (idx + 1))) = 1536 ∧
    sumNat 4 (fun idx => twoZoneWeightFast (zone101 (13 + idx)) (113 + 2 * idx)) = 310 ∧
    sumNat 4 (fun idx => 24 * zoneBulkLWt (zone101 (13 + idx))) = 192 ∧
    sumNat 2 (fun idx => twoZoneWeightFast (zone101 (15 + idx)) (117 + 2 * idx)) = 159 ∧
    sumNat 2 (fun idx => 24 * zoneBulkLWt (zone101 (15 + idx))) = 96 := by
  decide +kernel

/-! ### Recursive witness and specification for bit 5 -/

def T101 (k : Nat) : Nat := fiveZoneT 36 k

def row101 (t : Nat) : Nat → Bool :=
  fiveZoneRow 36 2 27 base101 zone101 (by decide) (by decide) t

private theorem cert101_arith : FiveZoneArith cert101 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

theorem row101_spec :
    row101 0 0 = true ∧
    (∀ t, ValidStep 5 (2 * t + 1) (row101 t) (row101 (t + 1))) ∧
    (∀ k : Nat, 2 * sumNat (36 * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row101 t)) = 2931 * 3 ^ k - 2496 * 2 ^ k + 333) := by
  have h := fiveZone_spec cert101 (Or.inl rfl) (by decide) cert101_arith (by decide)
    base101_valid_ok zone101_dims_ok ⟨rfl, rfl, rfl⟩ base101_tail_ok zone101_steps_ok
    zone101_healed_ok zone101_concat_seam_ok zone101_t0_concat_ok base101_sums_ok zone101_weights_base
  refine ⟨h.1, h.2.1, fun k => ?_⟩
  have hk : 2 * sumNat (36 * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row101 t)) =
            2931 * 3 ^ k + 333 - 2496 * 2 ^ k := h.2.2 k
  have hle : 2496 * 2 ^ k ≤ 2931 * 3 ^ k :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
  rw [hk, ← Nat.sub_add_comm hle]

end Ruliology.CellularAutomata.Rule30Certificates.AllEightBits101
