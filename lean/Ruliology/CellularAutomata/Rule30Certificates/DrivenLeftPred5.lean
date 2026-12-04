module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Check0
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Check1
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Check2

/-! Aggregated predecessor DAG certificate for `k = 5`, `T = 81`, `bSub = 72`. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem checkDagNode5_of_lt {idx : Nat} (h : idx < numDagNodes5) : checkDagNode5 idx = true := by
  have hlim : numDagNodes5 = 32188 := rfl
  if h0 : idx < 1024 then exact allRange_at (by omega) dag5_chunk_0 h0
  else if h1 : idx < 2048 then exact allRange_at (by omega) dag5_chunk_1 h1
  else if h2 : idx < 3072 then exact allRange_at (by omega) dag5_chunk_2 h2
  else if h3 : idx < 4096 then exact allRange_at (by omega) dag5_chunk_3 h3
  else if h4 : idx < 5120 then exact allRange_at (by omega) dag5_chunk_4 h4
  else if h5 : idx < 6144 then exact allRange_at (by omega) dag5_chunk_5 h5
  else if h6 : idx < 7168 then exact allRange_at (by omega) dag5_chunk_6 h6
  else if h7 : idx < 8192 then exact allRange_at (by omega) dag5_chunk_7 h7
  else if h8 : idx < 9216 then exact allRange_at (by omega) dag5_chunk_8 h8
  else if h9 : idx < 10240 then exact allRange_at (by omega) dag5_chunk_9 h9
  else if h10 : idx < 11264 then exact allRange_at (by omega) dag5_chunk_10 h10
  else if h11 : idx < 12288 then exact allRange_at (by omega) dag5_chunk_11 h11
  else if h12 : idx < 13312 then exact allRange_at (by omega) dag5_chunk_12 h12
  else if h13 : idx < 14336 then exact allRange_at (by omega) dag5_chunk_13 h13
  else if h14 : idx < 15360 then exact allRange_at (by omega) dag5_chunk_14 h14
  else if h15 : idx < 16384 then exact allRange_at (by omega) dag5_chunk_15 h15
  else if h16 : idx < 17408 then exact allRange_at (by omega) dag5_chunk_16 h16
  else if h17 : idx < 18432 then exact allRange_at (by omega) dag5_chunk_17 h17
  else if h18 : idx < 19456 then exact allRange_at (by omega) dag5_chunk_18 h18
  else if h19 : idx < 20480 then exact allRange_at (by omega) dag5_chunk_19 h19
  else if h20 : idx < 21504 then exact allRange_at (by omega) dag5_chunk_20 h20
  else if h21 : idx < 22528 then exact allRange_at (by omega) dag5_chunk_21 h21
  else if h22 : idx < 23552 then exact allRange_at (by omega) dag5_chunk_22 h22
  else if h23 : idx < 24576 then exact allRange_at (by omega) dag5_chunk_23 h23
  else if h24 : idx < 25600 then exact allRange_at (by omega) dag5_chunk_24 h24
  else if h25 : idx < 26624 then exact allRange_at (by omega) dag5_chunk_25 h25
  else if h26 : idx < 27648 then exact allRange_at (by omega) dag5_chunk_26 h26
  else if h27 : idx < 28672 then exact allRange_at (by omega) dag5_chunk_27 h27
  else if h28 : idx < 29696 then exact allRange_at (by omega) dag5_chunk_28 h28
  else if h29 : idx < 30720 then exact allRange_at (by omega) dag5_chunk_29 h29
  else if h30 : idx < 31744 then exact allRange_at (by omega) dag5_chunk_30 h30
  else if h31 : idx < 32188 then exact allRange_at (by omega) dag5_chunk_31 h31
  else omega

theorem checkRootGroup5_of_lt {j : Nat} (h : j < 1421) : checkRootGroup5 j = true :=
  allBelow_at root5_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
