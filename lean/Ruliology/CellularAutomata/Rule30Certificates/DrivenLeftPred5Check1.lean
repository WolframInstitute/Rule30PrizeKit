module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Base

/-! Predecessor DAG kernel checks for `k = 5` (part 2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag5_chunk_12 : allRange checkDagNode5 12288 1024 = true := by decide +kernel
theorem dag5_chunk_13 : allRange checkDagNode5 13312 1024 = true := by decide +kernel
theorem dag5_chunk_14 : allRange checkDagNode5 14336 1024 = true := by decide +kernel
theorem dag5_chunk_15 : allRange checkDagNode5 15360 1024 = true := by decide +kernel
theorem dag5_chunk_16 : allRange checkDagNode5 16384 1024 = true := by decide +kernel
theorem dag5_chunk_17 : allRange checkDagNode5 17408 1024 = true := by decide +kernel
theorem dag5_chunk_18 : allRange checkDagNode5 18432 1024 = true := by decide +kernel
theorem dag5_chunk_19 : allRange checkDagNode5 19456 1024 = true := by decide +kernel
theorem dag5_chunk_20 : allRange checkDagNode5 20480 1024 = true := by decide +kernel
theorem dag5_chunk_21 : allRange checkDagNode5 21504 1024 = true := by decide +kernel
theorem dag5_chunk_22 : allRange checkDagNode5 22528 1024 = true := by decide +kernel
theorem dag5_chunk_23 : allRange checkDagNode5 23552 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
