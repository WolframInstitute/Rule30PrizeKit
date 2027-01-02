module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap15Cert

open Rule30Diagonals
open Rule30LeftReset
open Rule30RankCert
open Rule30BackwardWalk
open Rule30WhiteGapBridge
def cert15 : TreeCert where
  g          := 15
  N          := 128
  leafShift  := 7
  treeDepth  := 0
  deadTree   := .leaf 0
  deltaBits  := 1
  deltaTree  := .leaf 0
  rankBits   := 3
  rankTree   := (.leaf 0xff212488cdb924488fe4062b6db6d6c1048488b6d05221b581b6d6f64818e420223f88122448848879b0db212481b20)
  inCycTree  := (.leaf 0x84100108002910842002064241108421)
  cycBitTree := (.leaf 0x80100100000100800000044201008020)
  cycles     := [(0, 1, true), (5, 20, false), (42, 2, true), (127, 1, true)]

def cycStates15 : List Nat := allCycleStates cert15 cert15.cycles

theorem cert15_cycles : checkCyclesList cert15 cert15.cycles = true := by decide +kernel

end Rule30ZeroEntropyLight.Gap15Cert
end Ruliology.CellularAutomata
