module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30PeriodFourNearWallFlushing

/-!
# Perturbation certificates for `Rule30PeriodFour0111Preimages`

Bit-plane evaluations for driven right halves under `wordAt w0111`:

1. Ten `7168`-lane checks (`short_0` through `short_63` of `shortCheck`) testing all `1024`
   ten-bit outer suffixes after `(2, 2)` ether prefixes of lengths `0` through `69` (`7`
   consecutive lengths per check, `0 → 240 → 384 → 484` ticks, rungs `0` through `11`).
2. Eight `3584`-lane checks (`stripe_0` through `stripe_49` of `stripeTest`) testing all `512`
   nine-bit outer suffixes after prefixes of the period-seven preimage row `1001000` of lengths
   `0` through `55` (`7` consecutive lengths per check, `436` ticks, rungs `0` through `8`, with
   `stripe_49` also verifying that column `1` is `false` at ticks `4, 8, ..., 432`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111Perturbations

open Rule30Ether (wallStates)
open Rule30PeriodFourLockTower (widthAt)
open Rule30PeriodFourNearWallFlushing (onesMaskP4 letBoxP4 init7ResPlanesP4 stepIterPlanesNat)

set_option autoImplicit false

/-- Retain the first `n` columns of a packed bit-plane array with `M` lanes per column. -/
def cropPlanes0111 (M n x : Nat) : Nat :=
  Nat.land x (onesMaskP4 (Nat.mul M n))

/-- Advance `n` driven `w0111` ticks from `t` and crop to the first `W` columns. -/
noncomputable def advancePlanes0111 (M t n W x : Nat) : Nat :=
  cropPlanes0111 M W (stepIterPlanesNat M (onesMaskP4 M) 2 n t x)

/-- Lane mask of rows whose leading columns match `bs`. -/
noncomputable def matchesRow (M allM : Nat) : List Bool → Nat → Nat
  | [], _ => allM
  | b :: bs, x =>
    Nat.land (Bool.rec (Nat.xor x allM) x b)
      (matchesRow M allM bs (Nat.shiftRight x M))

/-- Lane mask of rows beginning with a phase-`2` wall word from `vs`. -/
noncomputable def walls (M allM x : Nat) : List (Nat × List Bool) → Nat
  | [] => 0
  | (f, v) :: vs =>
    Nat.lor (Bool.rec (nat_lit 0) (matchesRow M allM v x) (Nat.beq f (nat_lit 2)))
      (walls M allM x vs)

/-- Lane mask of rows in `InEtherWallAt 2 2 d 0` for some rung `d ≤ D`. -/
noncomputable def towerPlanes0111 (M allM : Nat) : Nat → Nat → Nat
  | 0, x => walls M allM x wallStates
  | d + 1, x =>
    Nat.lor (walls M allM x wallStates)
      (Nat.land (matchesRow M allM [false, true, false, false, true, true, false] x)
        (towerPlanes0111 M allM d (Nat.shiftRight x (Nat.mul M (nat_lit 7)))))

/-- Check `7` consecutive `(2, 2)` ether prefix lengths `base .. base + 6` across all `1024`
ten-bit outer suffixes to tick `484` on rungs `0 .. 11`. -/
noncomputable def shortCheck (base : Nat) : Bool :=
  let M := nat_lit 7168
  letBoxP4 (init7ResPlanesP4 2 2 base 10) fun x =>
  letBoxP4 (advancePlanes0111 M 0 240 334 x) fun y =>
  letBoxP4 (advancePlanes0111 M 240 144 190 y) fun z =>
  letBoxP4 (advancePlanes0111 M 384 100 90 z) fun u =>
  Nat.beq (towerPlanes0111 M (onesMaskP4 M) 11 u) (onesMaskP4 M)

/-- Check `k` successive white-clock ticks (requiring column `1` to be `false` every `4` ticks)
followed by wall membership on rungs `0 .. D`. -/
noncomputable def lastSteps (M D : Nat) : Nat → Nat → Nat → Bool
  | 0, _, x => Nat.beq (towerPlanes0111 M (onesMaskP4 M) D x) (onesMaskP4 M)
  | k + 1, t, x =>
    Bool.rec false
      (letBoxP4 (advancePlanes0111 M t 4 (Nat.add (widthAt 2 D) (Nat.mul 4 k)) x) fun z =>
        lastSteps M D k (Nat.add t 4) z)
      (Nat.beq (Nat.land x (onesMaskP4 M)) 0)

/-- Packed `3584`-lane initial array for `7` consecutive `1001000`-stripe lengths `L .. L + 6`
followed by all `512` nine-bit outer suffixes, formed as the bitwise XOR of three aligned ether
arrays `(2, 0)`, `(2, 2)`, and `(5, 3)`. -/
noncomputable def stripeStart (L : Nat) : Nat :=
  Nat.xor (Nat.xor (init7ResPlanesP4 2 0 L 9) (init7ResPlanesP4 2 2 L 9))
    (init7ResPlanesP4 5 3 L 9)

/-- Check `7` consecutive `1001000`-stripe lengths `B .. B + 6` across all `512` nine-bit outer
suffixes to tick `436` on rungs `0 .. 8` (and all `108` white-clock samples `4 .. 432` at
`B = 49`). -/
noncomputable def stripeTest (B : Nat) : Bool :=
  letBoxP4 (stripeStart B) fun x =>
  if B = 49 then
    letBoxP4 (advancePlanes0111 3584 0 4 501 x) fun y => lastSteps 3584 8 108 4 y
  else
    letBoxP4 (advancePlanes0111 3584 0 224 281 x) fun y =>
    letBoxP4 (advancePlanes0111 3584 224 128 153 y) fun z =>
    letBoxP4 (advancePlanes0111 3584 352 84 69 z) fun u => lastSteps 3584 8 0 436 u

set_option Elab.async false

theorem short_0 : shortCheck 0 = true := by decide +kernel

theorem short_7 : shortCheck 7 = true := by decide +kernel

theorem short_14 : shortCheck 14 = true := by decide +kernel

theorem short_21 : shortCheck 21 = true := by decide +kernel

theorem short_28 : shortCheck 28 = true := by decide +kernel

theorem short_35 : shortCheck 35 = true := by decide +kernel

theorem short_42 : shortCheck 42 = true := by decide +kernel

theorem short_49 : shortCheck 49 = true := by decide +kernel

theorem short_56 : shortCheck 56 = true := by decide +kernel

theorem short_63 : shortCheck 63 = true := by decide +kernel

theorem stripe_0 : stripeTest 0 = true := by decide +kernel

theorem stripe_7 : stripeTest 7 = true := by decide +kernel

theorem stripe_14 : stripeTest 14 = true := by decide +kernel

theorem stripe_21 : stripeTest 21 = true := by decide +kernel

theorem stripe_28 : stripeTest 28 = true := by decide +kernel

theorem stripe_35 : stripeTest 35 = true := by decide +kernel

theorem stripe_42 : stripeTest 42 = true := by decide +kernel

theorem stripe_49 : stripeTest 49 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111Perturbations
