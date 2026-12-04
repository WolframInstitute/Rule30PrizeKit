module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4Base

/-! Predecessor DAG kernel checks for `k = 4` (part 2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag4_chunk_12 : allRange checkDagNode4 12288 1024 = true := by decide +kernel
theorem dag4_chunk_13 : allRange checkDagNode4 13312 1024 = true := by decide +kernel
theorem dag4_chunk_14 : allRange checkDagNode4 14336 1024 = true := by decide +kernel
theorem dag4_chunk_15 : allRange checkDagNode4 15360 1024 = true := by decide +kernel
theorem dag4_chunk_16 : allRange checkDagNode4 16384 1024 = true := by decide +kernel
theorem dag4_chunk_17 : allRange checkDagNode4 17408 1024 = true := by decide +kernel
theorem dag4_chunk_18 : allRange checkDagNode4 18432 1024 = true := by decide +kernel
theorem dag4_chunk_19 : allRange checkDagNode4 19456 1024 = true := by decide +kernel
theorem dag4_chunk_20 : allRange checkDagNode4 20480 1024 = true := by decide +kernel
theorem dag4_chunk_21 : allRange checkDagNode4 21504 1024 = true := by decide +kernel
theorem dag4_chunk_22 : allRange checkDagNode4 22528 1024 = true := by decide +kernel
theorem dag4_chunk_23 : allRange checkDagNode4 23552 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
