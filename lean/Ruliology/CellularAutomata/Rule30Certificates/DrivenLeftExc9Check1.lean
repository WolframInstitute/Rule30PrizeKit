module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9Base

/-! Exceptional `k = 9` preimage & fiber kernel checks (part 2/2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem excPreStep_chunk_10 : allRange checkExcPreStep 125914 2048 = true := by decide +kernel
theorem excPreStep_chunk_11 : allRange checkExcPreStep 127962 2048 = true := by decide +kernel
theorem excPreStep_chunk_12 : allRange checkExcPreStep 130010 2048 = true := by decide +kernel
theorem excPreStep_chunk_13 : allRange checkExcPreStep 132058 2048 = true := by decide +kernel
theorem excPreStep_chunk_14 : allRange checkExcPreStep 134106 2048 = true := by decide +kernel
theorem excPreStep_chunk_15 : allRange checkExcPreStep 136154 2048 = true := by decide +kernel
theorem excPreStep_chunk_16 : allRange checkExcPreStep 138202 2048 = true := by decide +kernel
theorem excPreStep_chunk_17 : allRange checkExcPreStep 140250 2048 = true := by decide +kernel
theorem excPreStep_chunk_18 : allRange checkExcPreStep 142298 2048 = true := by decide +kernel
theorem excPreStep_chunk_19 : allRange checkExcPreStep 144346 774 = true := by decide +kernel
theorem excPre133_ok : allBelow checkExcPre133 49 = true := by decide +kernel
theorem excPre108List_ok : allBelow checkExcPre108List 10364 = true := by decide +kernel
theorem excSeed108_ok : checkExcSeed108 = true := by decide +kernel
theorem excGroups_ok : allBelow checkExcGroup 191 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
