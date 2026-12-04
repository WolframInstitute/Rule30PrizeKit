module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 16/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_105 : allRange checkFwd10Group 107520 1024 = true := by decide +kernel
theorem fwd10_chunk_106 : allRange checkFwd10Group 108544 1024 = true := by decide +kernel
theorem fwd10_chunk_107 : allRange checkFwd10Group 109568 1024 = true := by decide +kernel
theorem fwd10_chunk_108 : allRange checkFwd10Group 110592 1024 = true := by decide +kernel
theorem fwd10_chunk_109 : allRange checkFwd10Group 111616 1024 = true := by decide +kernel
theorem fwd10_chunk_110 : allRange checkFwd10Group 112640 1024 = true := by decide +kernel
theorem fwd10_chunk_111 : allRange checkFwd10Group 113664 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
