module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap17Cert

open Rule30Diagonals
open Rule30LeftReset
open Rule30RankCert
open Rule30BackwardWalk
open Rule30WhiteGapBridge
def cert17 : TreeCert where
  g          := 17
  N          := 256
  leafShift  := 8
  treeDepth  := 0
  deadTree   := .leaf 0
  deltaBits  := 1
  deltaTree  := .leaf 0
  rankBits   := 4
  rankTree   := (.leaf 0x7889999aabbabaa88888888cc8888884499994999331099777799799955cc5555556666aa5555aaa4aa104222010a2a8888666622103333a201666666dd66666666aaaa7777b77733332201666644b4445544443301590135551022105555559999aaaa22107333333322804444444499991022777777778888eeae77997870)
  inCycTree  := (.leaf 0x8000000000040000000004280010200000000200002204400010010004000001)
  cycBitTree := (.leaf 0x8000000000000000000000200000000000000000002004400000010004000000)
  cycles     := [(0, 1, true), (26, 12, false), (85, 2, true), (255, 1, true)]

def cycStates17 : List Nat := allCycleStates cert17 cert17.cycles

theorem cert17_cycles : checkCyclesList cert17 cert17.cycles = true := by decide +kernel

end Rule30ZeroEntropyLight.Gap17Cert
end Ruliology.CellularAutomata
