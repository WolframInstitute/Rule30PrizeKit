module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8Base

/-! Predecessor DAG kernel checks for `k = 8` (part 2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem dag8_chunk_12 : allRange checkDagNode8 12288 1024 = true := by decide +kernel
theorem dag8_chunk_13 : allRange checkDagNode8 13312 1024 = true := by decide +kernel
theorem dag8_chunk_14 : allRange checkDagNode8 14336 1024 = true := by decide +kernel
theorem dag8_chunk_15 : allRange checkDagNode8 15360 1024 = true := by decide +kernel
theorem dag8_chunk_16 : allRange checkDagNode8 16384 1024 = true := by decide +kernel
theorem dag8_chunk_17 : allRange checkDagNode8 17408 1024 = true := by decide +kernel
theorem dag8_chunk_18 : allRange checkDagNode8 18432 1024 = true := by decide +kernel
theorem dag8_chunk_19 : allRange checkDagNode8 19456 1024 = true := by decide +kernel
theorem dag8_chunk_20 : allRange checkDagNode8 20480 1024 = true := by decide +kernel
theorem dag8_chunk_21 : allRange checkDagNode8 21504 1024 = true := by decide +kernel
theorem dag8_chunk_22 : allRange checkDagNode8 22528 45 = true := by decide +kernel
theorem root8_ok : allBelow checkRootGroup8 8 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8
