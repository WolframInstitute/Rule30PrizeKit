module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 15/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_98 : allRange checkFwd10Group 100352 1024 = true := by decide +kernel
theorem fwd10_chunk_99 : allRange checkFwd10Group 101376 1024 = true := by decide +kernel
theorem fwd10_chunk_100 : allRange checkFwd10Group 102400 1024 = true := by decide +kernel
theorem fwd10_chunk_101 : allRange checkFwd10Group 103424 1024 = true := by decide +kernel
theorem fwd10_chunk_102 : allRange checkFwd10Group 104448 1024 = true := by decide +kernel
theorem fwd10_chunk_103 : allRange checkFwd10Group 105472 1024 = true := by decide +kernel
theorem fwd10_chunk_104 : allRange checkFwd10Group 106496 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
