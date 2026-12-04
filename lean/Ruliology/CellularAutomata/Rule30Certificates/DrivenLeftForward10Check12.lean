module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 13/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_84 : allRange checkFwd10Group 86016 1024 = true := by decide +kernel
theorem fwd10_chunk_85 : allRange checkFwd10Group 87040 1024 = true := by decide +kernel
theorem fwd10_chunk_86 : allRange checkFwd10Group 88064 1024 = true := by decide +kernel
theorem fwd10_chunk_87 : allRange checkFwd10Group 89088 1024 = true := by decide +kernel
theorem fwd10_chunk_88 : allRange checkFwd10Group 90112 1024 = true := by decide +kernel
theorem fwd10_chunk_89 : allRange checkFwd10Group 91136 1024 = true := by decide +kernel
theorem fwd10_chunk_90 : allRange checkFwd10Group 92160 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
