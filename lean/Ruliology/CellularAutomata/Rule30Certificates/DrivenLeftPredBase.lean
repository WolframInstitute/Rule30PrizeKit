module

public import Ruliology.CellularAutomata.Rule30DrivenLeftDepthTwo
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase

/-! Shared O(1)-bitwise sideways predecessor DAG verifier primitives. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred
open Ruliology.CellularAutomata.Rule30DrivenLeftDepthTwo
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

def dagMask (nd : Nat) : Nat := nd &&& ((1 <<< 96) - 1)
def dagRem (nd : Nat) : Nat := (nd >>> 96) &&& 255
def dagCh (nd : Nat) : Nat := (nd >>> 128) &&& 0xffffffffffffffff

def validPredEdge (edgeM rMask : Nat) (b0 br : Bool) (nxt : Nat) : Bool :=
  ((nxt &&& 1 == 1) == b0) &&
  Nat.ble (nxt + 1) (1 <<< (edgeM - 1)) &&
  ((((nxt >>> 1) ^^^ (nxt ||| ((nxt <<< 1) + br.toNat))) &&& ((1 <<< (edgeM + 1)) - 1)) ==
    (rMask &&& ((1 <<< (edgeM + 1)) - 1)))

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred
