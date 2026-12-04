module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7Check0

/-! Aggregated predecessor DAG certificate for `k = 7`, `T = 131`, `bSub = 86`. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem checkDagNode7_of_lt {idx : Nat} (h : idx < numDagNodes7) : checkDagNode7 idx = true := by
  have hlim : numDagNodes7 = 8902 := rfl
  if h0 : idx < 1024 then exact allRange_at (by omega) dag7_chunk_0 h0
  else if h1 : idx < 2048 then exact allRange_at (by omega) dag7_chunk_1 h1
  else if h2 : idx < 3072 then exact allRange_at (by omega) dag7_chunk_2 h2
  else if h3 : idx < 4096 then exact allRange_at (by omega) dag7_chunk_3 h3
  else if h4 : idx < 5120 then exact allRange_at (by omega) dag7_chunk_4 h4
  else if h5 : idx < 6144 then exact allRange_at (by omega) dag7_chunk_5 h5
  else if h6 : idx < 7168 then exact allRange_at (by omega) dag7_chunk_6 h6
  else if h7 : idx < 8192 then exact allRange_at (by omega) dag7_chunk_7 h7
  else if h8 : idx < 8902 then exact allRange_at (by omega) dag7_chunk_8 h8
  else omega

theorem checkRootGroup7_of_lt {j : Nat} (h : j < 8) : checkRootGroup7 j = true :=
  allBelow_at root7_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7
