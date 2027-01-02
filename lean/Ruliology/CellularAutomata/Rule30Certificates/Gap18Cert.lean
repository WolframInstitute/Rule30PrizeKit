module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap18Cert

open Rule30Diagonals
open Rule30LeftReset
open Rule30RankCert
open Rule30BackwardWalk
open Rule30WhiteGapBridge
def cert18 : TreeCert where
  g          := 18
  N          := 256
  leafShift  := 8
  treeDepth  := 0
  deadTree   := (.leaf 0x7ffffffffffffffffffff2ffffffffffffffffffffcffffffffffffffffffffe)
  deltaBits  := 5
  deltaTree  := (.leaf 0x108408421108421084218c63318c6840c618cc32102121084420e739d0810842084e10848439c84685ad21084108216b442485290002018d080a449085ad18c635294a4214a210846b5ad42108684ad18c2108421294a5794a518c6339ce7085ce18ce3630630858108400108216318c4a52918d8c18d8c10842739ce318c6318c65896b5ac2b5ac2112d6b084a5294a508421538217842118d237384230420)
  rankBits   := 2
  rankTree   := (.leaf 0x42000000000000000000000000000000000000000001000000000000000000000000000000000000000000)
  inCycTree  := (.leaf 0x8000000000000000000004000000000000000000002000000000000000000001)
  cycBitTree := (.leaf 0x8000000000000000000000000000000000000000002000000000000000000000)
  cycles     := [(0, 1, true), (85, 2, true), (255, 1, true)]

def cycStates18 : List Nat := allCycleStates cert18 cert18.cycles

theorem cert18_cycles : checkCyclesList cert18 cert18.cycles = true := by decide +kernel

end Rule30ZeroEntropyLight.Gap18Cert
end Ruliology.CellularAutomata
