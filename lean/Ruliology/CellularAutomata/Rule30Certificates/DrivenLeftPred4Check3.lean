module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4Base

/-! Predecessor DAG kernel checks for `k = 4` (part 4). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag4_chunk_36 : allRange checkDagNode4 36864 1024 = true := by decide +kernel
theorem dag4_chunk_37 : allRange checkDagNode4 37888 1024 = true := by decide +kernel
theorem dag4_chunk_38 : allRange checkDagNode4 38912 1024 = true := by decide +kernel
theorem dag4_chunk_39 : allRange checkDagNode4 39936 1024 = true := by decide +kernel
theorem dag4_chunk_40 : allRange checkDagNode4 40960 1024 = true := by decide +kernel
theorem dag4_chunk_41 : allRange checkDagNode4 41984 1024 = true := by decide +kernel
theorem dag4_chunk_42 : allRange checkDagNode4 43008 1024 = true := by decide +kernel
theorem dag4_chunk_43 : allRange checkDagNode4 44032 1024 = true := by decide +kernel
theorem dag4_chunk_44 : allRange checkDagNode4 45056 498 = true := by decide +kernel
theorem root4_ok : allBelow checkRootGroup4 648 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
