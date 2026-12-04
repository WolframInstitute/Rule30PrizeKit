module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6Check0

/-! Aggregated predecessor DAG certificate for `k = 6`, `T = 108`, `bSub = 82`. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem checkDagNode6_of_lt {idx : Nat} (h : idx < numDagNodes6) : checkDagNode6 idx = true := by
  have hlim : numDagNodes6 = 7723 := rfl
  if h0 : idx < 1024 then exact allRange_at (by omega) dag6_chunk_0 h0
  else if h1 : idx < 2048 then exact allRange_at (by omega) dag6_chunk_1 h1
  else if h2 : idx < 3072 then exact allRange_at (by omega) dag6_chunk_2 h2
  else if h3 : idx < 4096 then exact allRange_at (by omega) dag6_chunk_3 h3
  else if h4 : idx < 5120 then exact allRange_at (by omega) dag6_chunk_4 h4
  else if h5 : idx < 6144 then exact allRange_at (by omega) dag6_chunk_5 h5
  else if h6 : idx < 7168 then exact allRange_at (by omega) dag6_chunk_6 h6
  else if h7 : idx < 7723 then exact allRange_at (by omega) dag6_chunk_7 h7
  else omega

theorem checkRootGroup6_of_lt {j : Nat} (h : j < 32) : checkRootGroup6 j = true :=
  allBelow_at root6_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6
