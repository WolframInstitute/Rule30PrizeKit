module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4Base

/-! Predecessor DAG kernel checks for `k = 4` (part 3). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag4_chunk_24 : allRange checkDagNode4 24576 1024 = true := by decide +kernel
theorem dag4_chunk_25 : allRange checkDagNode4 25600 1024 = true := by decide +kernel
theorem dag4_chunk_26 : allRange checkDagNode4 26624 1024 = true := by decide +kernel
theorem dag4_chunk_27 : allRange checkDagNode4 27648 1024 = true := by decide +kernel
theorem dag4_chunk_28 : allRange checkDagNode4 28672 1024 = true := by decide +kernel
theorem dag4_chunk_29 : allRange checkDagNode4 29696 1024 = true := by decide +kernel
theorem dag4_chunk_30 : allRange checkDagNode4 30720 1024 = true := by decide +kernel
theorem dag4_chunk_31 : allRange checkDagNode4 31744 1024 = true := by decide +kernel
theorem dag4_chunk_32 : allRange checkDagNode4 32768 1024 = true := by decide +kernel
theorem dag4_chunk_33 : allRange checkDagNode4 33792 1024 = true := by decide +kernel
theorem dag4_chunk_34 : allRange checkDagNode4 34816 1024 = true := by decide +kernel
theorem dag4_chunk_35 : allRange checkDagNode4 35840 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
