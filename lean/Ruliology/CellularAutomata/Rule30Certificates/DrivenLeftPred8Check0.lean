module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8Base

/-! Predecessor DAG kernel checks for `k = 8` (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag8_chunk_0 : allRange checkDagNode8 0 1024 = true := by decide +kernel
theorem dag8_chunk_1 : allRange checkDagNode8 1024 1024 = true := by decide +kernel
theorem dag8_chunk_2 : allRange checkDagNode8 2048 1024 = true := by decide +kernel
theorem dag8_chunk_3 : allRange checkDagNode8 3072 1024 = true := by decide +kernel
theorem dag8_chunk_4 : allRange checkDagNode8 4096 1024 = true := by decide +kernel
theorem dag8_chunk_5 : allRange checkDagNode8 5120 1024 = true := by decide +kernel
theorem dag8_chunk_6 : allRange checkDagNode8 6144 1024 = true := by decide +kernel
theorem dag8_chunk_7 : allRange checkDagNode8 7168 1024 = true := by decide +kernel
theorem dag8_chunk_8 : allRange checkDagNode8 8192 1024 = true := by decide +kernel
theorem dag8_chunk_9 : allRange checkDagNode8 9216 1024 = true := by decide +kernel
theorem dag8_chunk_10 : allRange checkDagNode8 10240 1024 = true := by decide +kernel
theorem dag8_chunk_11 : allRange checkDagNode8 11264 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8
