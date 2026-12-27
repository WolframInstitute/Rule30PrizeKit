module

public import Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam

/-!
# Certificate data and seam induction for the `111` relaxation (`b = 7`)

Finite base table (`base111`, rows `0..36`), five-zone seam table (`zone111`, 18 stages),
packed bitwise kernel checks, and all-`k` inductive proof `row111_spec` for the `b = 7` (`111`)
witness of `Rule30AllEightBitsNecessity`, satisfying
`sumNat (24 * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row111 t)) = 848 * 3 ^ k + 211 - 960 * 2 ^ k`
for every `k : Nat`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.AllEightBits111

open Ruliology.CellularAutomata.Rule30FlipReachEntropy.CubeBoundary renaming total → sumNat

open Ruliology.CellularAutomata.Rule30Certificates.AllEightBitsSeam

def base111 : Nat → Nat
  | 0 => 1
  | 1 => 7
  | 2 => 19
  | 3 => 123
  | 4 => 275
  | 5 => 1915
  | 6 => 4723
  | 7 => 32635
  | 8 => 70227
  | 9 => 491451
  | 10 => 1198387
  | 11 => 8388539
  | 12 => 16777491
  | 13 => 117442427
  | 14 => 318771827
  | 15 => 2063630203
  | 16 => 4613804627
  | 17 => 32128860091
  | 18 => 79239989555
  | 19 => 547532832699
  | 20 => 1178205159219
  | 21 => 8245255077819
  | 22 => 20105656270643
  | 23 => 140736003571643
  | 24 => 321682084761875
  | 25 => 2251757929363323
  | 26 => 5146979592643155
  | 27 => 36028754069286843
  | 28 => 82351398604392723
  | 29 => 576459515352842107
  | 30 => 1317624576693539443
  | 31 => 9223372036854775675
  | 32 => 21081993227096629843
  | 33 => 147573952589676408763
  | 34 => 337311891633546086707
  | 35 => 2361183241434822606779
  | 36 => 4722366482869645213971
  | _ => 0

def zone111 : Nat → ZoneSpec
  | 0 => ⟨14, 52, 12, 16315, 4503599626285055, 4095, true, true, true, true, true, true⟩
  | 1 => ⟨14, 52, 12, 16179, 1286742745960447, 585, true, true, true, false, true, false⟩
  | 2 => ⟨14, 52, 12, 16315, 4503599593287679, 4095, true, true, true, true, true, true⟩
  | 3 => ⟨14, 52, 12, 16179, 2573485501501439, 585, true, true, true, false, false, true⟩
  | 4 => ⟨14, 52, 12, 16315, 4503599626645503, 4095, true, true, true, true, true, true⟩
  | 5 => ⟨14, 52, 12, 4371, 643371373579410, 585, true, false, false, true, false, false⟩
  | 6 => ⟨14, 52, 12, 14203, 4503599606919167, 4095, true, true, true, true, true, true⟩
  | 7 => ⟨14, 52, 12, 8787, 1286742754871588, 585, false, true, false, false, true, false⟩
  | 8 => ⟨14, 52, 12, 12219, 4503599606398975, 4095, true, true, true, true, true, true⟩
  | 9 => ⟨14, 52, 12, 2323, 2573485434245705, 585, false, false, true, false, false, true⟩
  | 10 => ⟨14, 52, 12, 16251, 4503599023390719, 4095, true, true, true, true, true, true⟩
  | 11 => ⟨14, 52, 12, 4723, 643371375338642, 585, true, false, false, true, false, false⟩
  | 12 => ⟨14, 52, 12, 16251, 4503599627370495, 4095, true, true, true, true, true, true⟩
  | 13 => ⟨14, 52, 12, 8787, 1286742750677284, 585, false, true, false, false, true, false⟩
  | 14 => ⟨14, 52, 12, 12219, 4503599627370495, 4095, true, true, true, true, true, true⟩
  | 15 => ⟨14, 52, 12, 2355, 2573485501354569, 585, false, false, true, false, false, true⟩
  | 16 => ⟨14, 52, 12, 16315, 4503599627370495, 4095, true, true, true, true, true, true⟩
  | 17 => ⟨14, 52, 12, 275, 0, 1, false, false, false, false, false, false⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, false, false, false, false, false, false⟩

def cert111 : FiveZoneCert where
  b := 7
  C := 24
  shift := 4
  msOff := 13
  L := 14
  M := 52
  R := 12
  w0 := 99
  ms0 := 26
  msMod := 2
  base := base111
  zone := zone111
  wBase16 := 1692
  wSlope16 := 1088
  wTail4Base := 181
  wTail4Slope := 128
  wTailRBase := 0
  wTailRSlope := 0
  sumShift := 13
  sumT0 := 99
  sumT1 := 835
  A := 1696
  B := 1920
  D := 422

private theorem base111_valid_ok :
    allBelow 36 (fun t => checkStepBits 7 (2 * t + 1) (base111 t) (base111 (t + 1))) = true := by
  decide +kernel

private theorem zone111_dims_ok :
    allBelow 18 (fun i => (zone111 i).L == 14 && (zone111 i).M == 52 && (zone111 i).R == 12) = true := by
  decide +kernel

private theorem base111_tail_ok :
    allBelow 6 (fun r => base111 (31 + r) == packTwoZone (zone111 (12 + r)) (2 * (31 + r) + 1)) = true := by
  decide +kernel

private theorem zone111_steps_ok :
    allBelow 17 (fun i => checkStepBits 7 (99 + 2 * i) (packZone (zone111 i) (99 + 2 * i) 26)
      (packZone (zone111 (i + 1)) (99 + 2 * i + 2) 26)) = true := by
  decide +kernel

private theorem zone111_healed_ok :
    allBelow 6 (fun r => isHealedZone (zone111 (12 + r)) 2) = true := by
  decide +kernel

private theorem zone111_concat_seam_ok :
    checkConcatBits (zone111 16) (zone111 12) (zone111 0) 71 1 63 59 = true := by
  decide +kernel

private theorem zone111_t0_concat_ok :
    packTwoZone (zone111 17) 73 = glueBits 72 (base111 4 &&& ((1 <<< 9) - 1)) (base111 0) := by
  decide +kernel

private theorem base111_sums_ok :
    sumNat 4 (fun t => popcountBits (2 * t + 1) (base111 t)) = 13 ∧
    sumNat 12 (fun t => popcountBits (2 * t + 1) (base111 t)) = 99 ∧
    sumNat 36 (fun t => popcountBits (2 * t + 1) (base111 t)) = 835 := by
  decide +kernel

private theorem zone111_weights_base :
    sumNat 16 (fun idx => zoneWeightFast (zone111 (idx + 1)) (137 + 2 * idx) 59) = 1692 ∧
    sumNat 16 (fun idx => 16 * zoneBulkLWt (zone111 (idx + 1)) + 16 * zoneBulkRWt (zone111 (idx + 1))) = 1088 ∧
    sumNat 4 (fun idx => twoZoneWeightFast (zone111 (13 + idx)) (65 + 2 * idx)) = 181 ∧
    sumNat 4 (fun idx => 16 * zoneBulkLWt (zone111 (13 + idx))) = 128 ∧
    sumNat 0 (fun idx => twoZoneWeightFast (zone111 (17 + idx)) (73 + 2 * idx)) = 0 ∧
    sumNat 0 (fun idx => 16 * zoneBulkLWt (zone111 (17 + idx))) = 0 := by
  decide +kernel

/-! ### Recursive witness and specification for bit 7 -/

def T111 (k : Nat) : Nat := fiveZoneT 24 k

def row111 (t : Nat) : Nat → Bool :=
  fiveZoneRow 24 4 13 base111 zone111 (by decide) (by decide) t

private theorem cert111_arith : FiveZoneArith cert111 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide⟩

theorem row111_spec :
    row111 0 0 = true ∧
    (∀ t, ValidStep 7 (2 * t + 1) (row111 t) (row111 (t + 1))) ∧
    (∀ k : Nat, sumNat (24 * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row111 t)) = 848 * 3 ^ k + 211 - 960 * 2 ^ k) := by
  have h := fiveZone_spec cert111 (Or.inr rfl) (by decide) cert111_arith (by decide)
    base111_valid_ok zone111_dims_ok ⟨rfl, rfl, rfl⟩ base111_tail_ok zone111_steps_ok
    zone111_healed_ok zone111_concat_seam_ok zone111_t0_concat_ok base111_sums_ok zone111_weights_base
  refine ⟨h.1, h.2.1, fun k => ?_⟩
  have hk : 2 * sumNat (24 * 2 ^ k - 12) (fun t => rowWeight (2 * t + 1) (row111 t)) =
            1696 * 3 ^ k + 422 - 1920 * 2 ^ k := h.2.2 k
  omega

end Ruliology.CellularAutomata.Rule30Certificates.AllEightBits111
