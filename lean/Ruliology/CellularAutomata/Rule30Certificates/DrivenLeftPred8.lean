module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8Check0
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8Check1

/-! Aggregated predecessor DAG certificate for `k = 8`, `T = 132`, `bSub = 91`. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem checkDagNode8_of_lt {idx : Nat} (h : idx < numDagNodes8) : checkDagNode8 idx = true := by
  have hlim : numDagNodes8 = 22573 := rfl
  if h0 : idx < 1024 then exact allRange_at (by omega) dag8_chunk_0 h0
  else if h1 : idx < 2048 then exact allRange_at (by omega) dag8_chunk_1 h1
  else if h2 : idx < 3072 then exact allRange_at (by omega) dag8_chunk_2 h2
  else if h3 : idx < 4096 then exact allRange_at (by omega) dag8_chunk_3 h3
  else if h4 : idx < 5120 then exact allRange_at (by omega) dag8_chunk_4 h4
  else if h5 : idx < 6144 then exact allRange_at (by omega) dag8_chunk_5 h5
  else if h6 : idx < 7168 then exact allRange_at (by omega) dag8_chunk_6 h6
  else if h7 : idx < 8192 then exact allRange_at (by omega) dag8_chunk_7 h7
  else if h8 : idx < 9216 then exact allRange_at (by omega) dag8_chunk_8 h8
  else if h9 : idx < 10240 then exact allRange_at (by omega) dag8_chunk_9 h9
  else if h10 : idx < 11264 then exact allRange_at (by omega) dag8_chunk_10 h10
  else if h11 : idx < 12288 then exact allRange_at (by omega) dag8_chunk_11 h11
  else if h12 : idx < 13312 then exact allRange_at (by omega) dag8_chunk_12 h12
  else if h13 : idx < 14336 then exact allRange_at (by omega) dag8_chunk_13 h13
  else if h14 : idx < 15360 then exact allRange_at (by omega) dag8_chunk_14 h14
  else if h15 : idx < 16384 then exact allRange_at (by omega) dag8_chunk_15 h15
  else if h16 : idx < 17408 then exact allRange_at (by omega) dag8_chunk_16 h16
  else if h17 : idx < 18432 then exact allRange_at (by omega) dag8_chunk_17 h17
  else if h18 : idx < 19456 then exact allRange_at (by omega) dag8_chunk_18 h18
  else if h19 : idx < 20480 then exact allRange_at (by omega) dag8_chunk_19 h19
  else if h20 : idx < 21504 then exact allRange_at (by omega) dag8_chunk_20 h20
  else if h21 : idx < 22528 then exact allRange_at (by omega) dag8_chunk_21 h21
  else if h22 : idx < 22573 then exact allRange_at (by omega) dag8_chunk_22 h22
  else omega

theorem checkRootGroup8_of_lt {j : Nat} (h : j < 8) : checkRootGroup8 j = true :=
  allBelow_at root8_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8
