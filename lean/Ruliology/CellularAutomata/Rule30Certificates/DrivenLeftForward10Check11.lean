module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 12/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_77 : allRange checkFwd10Group 78848 1024 = true := by decide +kernel
theorem fwd10_chunk_78 : allRange checkFwd10Group 79872 1024 = true := by decide +kernel
theorem fwd10_chunk_79 : allRange checkFwd10Group 80896 1024 = true := by decide +kernel
theorem fwd10_chunk_80 : allRange checkFwd10Group 81920 1024 = true := by decide +kernel
theorem fwd10_chunk_81 : allRange checkFwd10Group 82944 1024 = true := by decide +kernel
theorem fwd10_chunk_82 : allRange checkFwd10Group 83968 1024 = true := by decide +kernel
theorem fwd10_chunk_83 : allRange checkFwd10Group 84992 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
