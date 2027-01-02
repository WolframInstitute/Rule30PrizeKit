module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap13Cert

open Rule30Diagonals
open Rule30LeftReset
open Rule30RankCert
open Rule30BackwardWalk
open Rule30WhiteGapBridge
def cert13_rankTree : NatTree := (.leaf 0x455aaaabb10b3bb22011002cc0144c43399102210017033d888016277556650)
def cert13_inCycTree : NatTree := (.leaf 0x8010262004640801)
def cert13_cycBitTree : NatTree := (.leaf 0x8000020004240800)

def cert13 : TreeCert where
  g          := 13
  N          := 64
  leafShift  := 6
  treeDepth  := 0
  deadTree   := .leaf 0
  deltaBits  := 1
  deltaTree  := .leaf 0
  rankBits   := 4
  rankTree   := cert13_rankTree
  inCycTree  := cert13_inCycTree
  cycBitTree := cert13_cycBitTree
  cycles     := []

def bwdCycles13 : List BwdCycleSpec := [
  .white 0 1,
  .bwdKill 11 8 0x8a 370 4064,
  .white 21 2,
  .white 63 1
]

def bwdCycStates13 : List Nat := allBwdCycleStates cert13 bwdCycles13

theorem cert13_bwdCycles : checkBwdCyclesList cert13 bwdCycles13 = true := by decide +kernel

end Rule30BwdLight.Gap13Cert
end Ruliology.CellularAutomata
