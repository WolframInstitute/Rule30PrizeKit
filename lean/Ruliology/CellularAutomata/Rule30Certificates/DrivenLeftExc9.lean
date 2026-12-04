module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9Check0
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9Check1

/-! Aggregated surgical `k = 9` exceptional fiber certificate. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10

theorem checkExcPreStep_of_range {idx : Nat} (hlo : layerOff10 108 ≤ idx) (hhi : idx < layerOff10 133) :
    checkExcPreStep idx = true := by
  have hlo' : layerOff10 108 = 105434 := by decide +kernel
  have hhi' : layerOff10 133 = 145120 := by decide +kernel
  rw [hlo'] at hlo; rw [hhi'] at hhi
  if h0 : idx < 107482 then exact allRange_at (by omega) excPreStep_chunk_0 h0
  else if h1 : idx < 109530 then exact allRange_at (by omega) excPreStep_chunk_1 h1
  else if h2 : idx < 111578 then exact allRange_at (by omega) excPreStep_chunk_2 h2
  else if h3 : idx < 113626 then exact allRange_at (by omega) excPreStep_chunk_3 h3
  else if h4 : idx < 115674 then exact allRange_at (by omega) excPreStep_chunk_4 h4
  else if h5 : idx < 117722 then exact allRange_at (by omega) excPreStep_chunk_5 h5
  else if h6 : idx < 119770 then exact allRange_at (by omega) excPreStep_chunk_6 h6
  else if h7 : idx < 121818 then exact allRange_at (by omega) excPreStep_chunk_7 h7
  else if h8 : idx < 123866 then exact allRange_at (by omega) excPreStep_chunk_8 h8
  else if h9 : idx < 125914 then exact allRange_at (by omega) excPreStep_chunk_9 h9
  else if h10 : idx < 127962 then exact allRange_at (by omega) excPreStep_chunk_10 h10
  else if h11 : idx < 130010 then exact allRange_at (by omega) excPreStep_chunk_11 h11
  else if h12 : idx < 132058 then exact allRange_at (by omega) excPreStep_chunk_12 h12
  else if h13 : idx < 134106 then exact allRange_at (by omega) excPreStep_chunk_13 h13
  else if h14 : idx < 136154 then exact allRange_at (by omega) excPreStep_chunk_14 h14
  else if h15 : idx < 138202 then exact allRange_at (by omega) excPreStep_chunk_15 h15
  else if h16 : idx < 140250 then exact allRange_at (by omega) excPreStep_chunk_16 h16
  else if h17 : idx < 142298 then exact allRange_at (by omega) excPreStep_chunk_17 h17
  else if h18 : idx < 144346 then exact allRange_at (by omega) excPreStep_chunk_18 h18
  else if h19 : idx < 145120 then exact allRange_at (by omega) excPreStep_chunk_19 h19
  else omega

theorem checkExcPre133_of_lt {j : Nat} (h : j < 49) : checkExcPre133 j = true :=
  allBelow_at excPre133_ok h

theorem checkExcPre108List_of_lt {j : Nat} (h : j < 10364) : checkExcPre108List j = true :=
  allBelow_at excPre108List_ok h

theorem checkExcGroup_of_lt {idx : Nat} (h : idx < numExcGroups) : checkExcGroup idx = true :=
  allBelow_at excGroups_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
