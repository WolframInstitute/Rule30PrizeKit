module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30PeriodFourLockTower
public import Ruliology.CellularAutomata.Rule30DrivenPrefix

/-!
# Prefix checks for seven-cell preimage blocks under boundary `0111`

Packed prefix-retention checks through `196` ticks for finite and mixed
arrangements of the two seven-cell period-seven preimage blocks `0100110`
and `1001000` under the driven boundary `wordAt w0111`, allowing termination
in zeros at any block boundary. A wall match inside the retained prefix covers
every continuation beyond that prefix.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111TileCheck

open Rule30StripCertificates (seg)
open Rule30Ether (wordAt w0111 wallStates)
open Rule30PeriodFourLockTower (widthAt frameAt)
open Rule30DrivenPrefix (step)

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option Elab.async false

/-- The packed seven-cell blocks `0100110` (`false`, `50`) and `1001000` (`true`, `9`), with site `1` in bit `0`. -/
def tile (b : Bool) : Nat := if b then 9 else 50

/-- Phase offsets, wall rungs, and packed windows used for wall-entry tests. -/
def targets : List (Nat × Nat × Nat) :=
  [(0, 0, 676), (0, 0, 2212), (0, 0, 2724), (0, 0, 5284), (0, 0, 1188), (0, 1, 86578),
   (0, 1, 283186), (1, 0, 190), (1, 1, 24415), (1, 0, 1726), (2, 0, 6312), (3, 0, 6061), (3, 0, 1965)]

/-- Positive ticks inspected in the finite prefix checks. -/
def checkTimes : List Nat := [9, 16, 54, 55, 56, 83, 86, 87, 89, 96, 187, 195, 196]

/-- Test for a listed wall window inside the retained `n`-bit prefix. -/
def found (t n z : Nat) : Bool :=
  checkTimes.contains t && targets.any fun e =>
    t % 4 == e.1 && decide (widthAt 2 e.2.1 ≤ n) && z % 2 ^ (widthAt 2 e.2.1) == e.2.2

/-- Prefix length retained after one update, using a black last cell to mask its right neighbor. -/
def keep (n z : Nat) : Nat := if z.testBit (n - 1) then n else n - 1

/-- Evolve a retained prefix and optionally require white column `1` at positive multiples of `4` before entry. -/
def scan (clean : Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, t, n, z => found t n z
  | k + 1, t, n, z => found t n z || (decide (13 ≤ n) &&
      (!(clean && t != 0 && t % 4 == 0 && z.testBit 0) &&
        scan clean k (t + 1) (keep n z) (step (wordAt w0111 t) z)))

/-- Append a seven-cell block after `n` sites of a packed prefix. -/
def grow (n z : Nat) (b : Bool) : Nat := z ||| (tile b <<< n)

/-- Branch over both next blocks and zero termination until the retained prefix enters a wall. -/
def branch (clean : Bool) : Nat → Nat → Nat → Bool
  | 0, n, z =>
    let H := if clean then 89 else 96
    scan clean H 0 n z
  | k + 1, n, z =>
    let H := if clean then 89 else 96
    scan clean H 0 n z ||
      (scan clean H 0 240 z && branch clean k (n + 7) (grow n z false) &&
        branch clean k (n + 7) (grow n z true))

/-- One block followed by the opposite block. -/
def startOne (b : Bool) : Nat := grow 7 (tile b) (!b)

/-- Two equal blocks followed by the opposite block. -/
def startTwo (b : Bool) : Nat := grow 14 (grow 7 (tile b) b) (!b)

theorem target_valid : ∀ e ∈ targets,
    (wallStates.any (fun v => (e.1 + 2) % 4 == v.1 &&
      seg e.2.2.testBit (widthAt 2 e.2.1) == frameAt 2 e.2.1 (e.1 + 2) v.2)) = true := by
  decide +kernel

theorem mixedOneE : branch false 8 14 (startOne false) = true := by decide +kernel
theorem mixedOneS : branch false 8 14 (startOne true) = true := by decide +kernel
theorem mixedTwoE : branch true 7 21 (startTwo false) = true := by decide +kernel
theorem mixedTwoS : branch true 7 21 (startTwo true) = true := by decide +kernel

/-- Pack `k` equal seven-cell blocks. -/
def pureCode (b : Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => grow (7 * k) (pureCode b k) b

theorem empty_check : scan true 9 0 240 0 = true := by decide +kernel

theorem pure_check : ∀ k : Fin 4,
    scan (decide (k.val = 3)) (if k.val = 3 then 187 else 196) 0 240 (pureCode true (k.val + 1)) = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.PeriodFour0111TileCheck
