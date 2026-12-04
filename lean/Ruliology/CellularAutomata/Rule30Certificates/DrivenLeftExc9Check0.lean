module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9Base

/-! Exceptional `k = 9` preimage & fiber kernel checks (part 1/2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem excPreStep_chunk_0 : allRange checkExcPreStep 105434 2048 = true := by decide +kernel
theorem excPreStep_chunk_1 : allRange checkExcPreStep 107482 2048 = true := by decide +kernel
theorem excPreStep_chunk_2 : allRange checkExcPreStep 109530 2048 = true := by decide +kernel
theorem excPreStep_chunk_3 : allRange checkExcPreStep 111578 2048 = true := by decide +kernel
theorem excPreStep_chunk_4 : allRange checkExcPreStep 113626 2048 = true := by decide +kernel
theorem excPreStep_chunk_5 : allRange checkExcPreStep 115674 2048 = true := by decide +kernel
theorem excPreStep_chunk_6 : allRange checkExcPreStep 117722 2048 = true := by decide +kernel
theorem excPreStep_chunk_7 : allRange checkExcPreStep 119770 2048 = true := by decide +kernel
theorem excPreStep_chunk_8 : allRange checkExcPreStep 121818 2048 = true := by decide +kernel
theorem excPreStep_chunk_9 : allRange checkExcPreStep 123866 2048 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
