module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5Base

/-! Predecessor DAG kernel checks for `k = 5` (part 3). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag5_chunk_24 : allRange checkDagNode5 24576 1024 = true := by decide +kernel
theorem dag5_chunk_25 : allRange checkDagNode5 25600 1024 = true := by decide +kernel
theorem dag5_chunk_26 : allRange checkDagNode5 26624 1024 = true := by decide +kernel
theorem dag5_chunk_27 : allRange checkDagNode5 27648 1024 = true := by decide +kernel
theorem dag5_chunk_28 : allRange checkDagNode5 28672 1024 = true := by decide +kernel
theorem dag5_chunk_29 : allRange checkDagNode5 29696 1024 = true := by decide +kernel
theorem dag5_chunk_30 : allRange checkDagNode5 30720 1024 = true := by decide +kernel
theorem dag5_chunk_31 : allRange checkDagNode5 31744 444 = true := by decide +kernel
theorem root5_ok : allBelow checkRootGroup5 1421 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
