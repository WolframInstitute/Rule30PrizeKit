module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Base

/-! Predecessor DAG kernel checks for `k = 5` (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag5_chunk_0 : allRange checkDagNode5 0 1024 = true := by decide +kernel
theorem dag5_chunk_1 : allRange checkDagNode5 1024 1024 = true := by decide +kernel
theorem dag5_chunk_2 : allRange checkDagNode5 2048 1024 = true := by decide +kernel
theorem dag5_chunk_3 : allRange checkDagNode5 3072 1024 = true := by decide +kernel
theorem dag5_chunk_4 : allRange checkDagNode5 4096 1024 = true := by decide +kernel
theorem dag5_chunk_5 : allRange checkDagNode5 5120 1024 = true := by decide +kernel
theorem dag5_chunk_6 : allRange checkDagNode5 6144 1024 = true := by decide +kernel
theorem dag5_chunk_7 : allRange checkDagNode5 7168 1024 = true := by decide +kernel
theorem dag5_chunk_8 : allRange checkDagNode5 8192 1024 = true := by decide +kernel
theorem dag5_chunk_9 : allRange checkDagNode5 9216 1024 = true := by decide +kernel
theorem dag5_chunk_10 : allRange checkDagNode5 10240 1024 = true := by decide +kernel
theorem dag5_chunk_11 : allRange checkDagNode5 11264 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
