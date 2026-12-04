module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7Base

/-! Predecessor DAG kernel checks for `k = 7` (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag7_chunk_0 : allRange checkDagNode7 0 1024 = true := by decide +kernel
theorem dag7_chunk_1 : allRange checkDagNode7 1024 1024 = true := by decide +kernel
theorem dag7_chunk_2 : allRange checkDagNode7 2048 1024 = true := by decide +kernel
theorem dag7_chunk_3 : allRange checkDagNode7 3072 1024 = true := by decide +kernel
theorem dag7_chunk_4 : allRange checkDagNode7 4096 1024 = true := by decide +kernel
theorem dag7_chunk_5 : allRange checkDagNode7 5120 1024 = true := by decide +kernel
theorem dag7_chunk_6 : allRange checkDagNode7 6144 1024 = true := by decide +kernel
theorem dag7_chunk_7 : allRange checkDagNode7 7168 1024 = true := by decide +kernel
theorem dag7_chunk_8 : allRange checkDagNode7 8192 710 = true := by decide +kernel
theorem root7_ok : allBelow checkRootGroup7 8 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7
