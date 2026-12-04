module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4Base

/-! Predecessor DAG kernel checks for `k = 4` (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag4_chunk_0 : allRange checkDagNode4 0 1024 = true := by decide +kernel
theorem dag4_chunk_1 : allRange checkDagNode4 1024 1024 = true := by decide +kernel
theorem dag4_chunk_2 : allRange checkDagNode4 2048 1024 = true := by decide +kernel
theorem dag4_chunk_3 : allRange checkDagNode4 3072 1024 = true := by decide +kernel
theorem dag4_chunk_4 : allRange checkDagNode4 4096 1024 = true := by decide +kernel
theorem dag4_chunk_5 : allRange checkDagNode4 5120 1024 = true := by decide +kernel
theorem dag4_chunk_6 : allRange checkDagNode4 6144 1024 = true := by decide +kernel
theorem dag4_chunk_7 : allRange checkDagNode4 7168 1024 = true := by decide +kernel
theorem dag4_chunk_8 : allRange checkDagNode4 8192 1024 = true := by decide +kernel
theorem dag4_chunk_9 : allRange checkDagNode4 9216 1024 = true := by decide +kernel
theorem dag4_chunk_10 : allRange checkDagNode4 10240 1024 = true := by decide +kernel
theorem dag4_chunk_11 : allRange checkDagNode4 11264 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
