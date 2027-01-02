module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30Gaps9To12

open Rule30Diagonals
open Rule30LeftReset
open Rule30RankCert
open Rule30WhiteGapBridge
private def cert9 : TreeCert where
  g := 9; N := 16; leafShift := 4; treeDepth := 0
  deadTree := .leaf 0; deltaBits := 1; deltaTree := .leaf 0
  rankBits := 3; rankTree := (.leaf 0xdb222481958); inCycTree := (.leaf 0x8421); cycBitTree := (.leaf 0x8020)
  cycles := [(0, 1, true), (5, 2, true), (15, 1, true)]

private def cycStates9 : List Nat := allCycleStates cert9 cert9.cycles
private theorem cert9_main : allRange 0 16 (checkOddAt cert9) = true := by decide +kernel
private theorem cert9_cov  : allRange 0 16 (checkInCycAt cert9 cycStates9) = true := by decide +kernel
private theorem cert9_cyc  : checkCyclesList cert9 cert9.cycles = true := by decide +kernel

/-- Exclusion of eventually-white diagonal pairs at gap 9. -/
theorem no_gap_9_evWhite (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + 9))) : False :=
  no_gap_of_oddCert (c := cert9) (r := 4) (by decide) rfl rfl cert9_main cert9_cov cert9_cyc j hj hjg

private def cert10 : TreeCert where
  g := 10; N := 16; leafShift := 4; treeDepth := 0
  deadTree := (.leaf 0x72ce); deltaBits := 3; deltaTree := (.leaf 0x12d0306c05c8)
  rankBits := 2; rankTree := (.leaf 0x420100); inCycTree := (.leaf 0x8421); cycBitTree := (.leaf 0x8020)
  cycles := [(0, 1, true), (5, 2, true), (15, 1, true)]

private def cycStates10 : List Nat := allCycleStates cert10 cert10.cycles
private theorem cert10_main : allRange 0 16 (checkEvenAt cert10) = true := by decide +kernel
private theorem cert10_cov  : allRange 0 16 (checkInCycAt cert10 cycStates10) = true := by decide +kernel
private theorem cert10_cyc  : checkCyclesList cert10 cert10.cycles = true := by decide +kernel

/-- Exclusion of eventually-white diagonal pairs at gap 10. -/
theorem no_gap_10_evWhite (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + 10))) : False :=
  no_gap_of_evenCert (c := cert10) (by decide) rfl cert10_main cert10_cov cert10_cyc j hj hjg

private def cert11 : TreeCert where
  g := 11; N := 32; leafShift := 5; treeDepth := 0
  deadTree := .leaf 0; deltaBits := 1; deltaTree := .leaf 0
  rankBits := 3; rankTree := (.leaf 0x84986c1108112202048400); inCycTree := (.leaf 0xd1298697); cycBitTree := (.leaf 0x91010482)
  cycles := [(0, 1, true), (1, 11, false), (10, 2, true), (31, 1, true)]

private def cycStates11 : List Nat := allCycleStates cert11 cert11.cycles
private theorem cert11_main : allRange 0 32 (checkOddAt cert11) = true := by decide +kernel
private theorem cert11_cov  : allRange 0 32 (checkInCycAt cert11 cycStates11) = true := by decide +kernel
private theorem cert11_cyc  : checkCyclesList cert11 cert11.cycles = true := by decide +kernel

/-- Exclusion of eventually-white diagonal pairs at gap 11. -/
theorem no_gap_11_evWhite (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + 11))) : False :=
  no_gap_of_oddCert (c := cert11) (r := 5) (by decide) rfl rfl cert11_main cert11_cov cert11_cyc j hj hjg

private def cert12 : TreeCert where
  g := 12; N := 32; leafShift := 5; treeDepth := 0
  deadTree := (.leaf 0x720c42f0); deltaBits := 2; deltaTree := (.leaf 0x150400f010085500)
  rankBits := 3; rankTree := (.leaf 0x4221301b401684000b24); inCycTree := (.leaf 0x88602401); cycBitTree := (.leaf 0x80402400)
  cycles := [(13, 3, false), (0, 1, true), (10, 2, true), (31, 1, true)]

private def cycStates12 : List Nat := allCycleStates cert12 cert12.cycles
private theorem cert12_main : allRange 0 32 (checkEvenAt cert12) = true := by decide +kernel
private theorem cert12_cov  : allRange 0 32 (checkInCycAt cert12 cycStates12) = true := by decide +kernel
private theorem cert12_cyc  : checkCyclesList cert12 cert12.cycles = true := by decide +kernel

/-- Exclusion of eventually-white diagonal pairs at gap 12. -/
theorem no_gap_12_evWhite (j : Nat) (hj : EvWhite (D j)) (hjg : EvWhite (D (j + 12))) : False :=
  no_gap_of_evenCert (c := cert12) (by decide) rfl cert12_main cert12_cov cert12_cyc j hj hjg

/-- Combined exclusion for gaps 9, 10, 11, and 12. -/
theorem no_gaps_9_12_evWhite (g j : Nat)
    (hg : g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12)
    (hj : EvWhite (D j)) (hjg : EvWhite (D (j + g))) : False := by
  rcases hg with rfl | rfl | rfl | rfl
  · exact no_gap_9_evWhite j hj hjg
  · exact no_gap_10_evWhite j hj hjg
  · exact no_gap_11_evWhite j hj hjg
  · exact no_gap_12_evWhite j hj hjg

end Rule30Gaps9To12
end Ruliology.CellularAutomata
