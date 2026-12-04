module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 4/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_21 : allRange checkFwd10Group 21504 1024 = true := by decide +kernel
theorem fwd10_chunk_22 : allRange checkFwd10Group 22528 1024 = true := by decide +kernel
theorem fwd10_chunk_23 : allRange checkFwd10Group 23552 1024 = true := by decide +kernel
theorem fwd10_chunk_24 : allRange checkFwd10Group 24576 1024 = true := by decide +kernel
theorem fwd10_chunk_25 : allRange checkFwd10Group 25600 1024 = true := by decide +kernel
theorem fwd10_chunk_26 : allRange checkFwd10Group 26624 1024 = true := by decide +kernel
theorem fwd10_chunk_27 : allRange checkFwd10Group 27648 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
