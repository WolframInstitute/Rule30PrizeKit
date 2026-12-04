module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6Base

/-! Predecessor DAG kernel checks for `k = 6` (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag6_chunk_0 : allRange checkDagNode6 0 1024 = true := by decide +kernel
theorem dag6_chunk_1 : allRange checkDagNode6 1024 1024 = true := by decide +kernel
theorem dag6_chunk_2 : allRange checkDagNode6 2048 1024 = true := by decide +kernel
theorem dag6_chunk_3 : allRange checkDagNode6 3072 1024 = true := by decide +kernel
theorem dag6_chunk_4 : allRange checkDagNode6 4096 1024 = true := by decide +kernel
theorem dag6_chunk_5 : allRange checkDagNode6 5120 1024 = true := by decide +kernel
theorem dag6_chunk_6 : allRange checkDagNode6 6144 1024 = true := by decide +kernel
theorem dag6_chunk_7 : allRange checkDagNode6 7168 555 = true := by decide +kernel
theorem root6_ok : allBelow checkRootGroup6 32 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6
