module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 17/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_112 : allRange checkFwd10Group 114688 1024 = true := by decide +kernel
theorem fwd10_chunk_113 : allRange checkFwd10Group 115712 1024 = true := by decide +kernel
theorem fwd10_chunk_114 : allRange checkFwd10Group 116736 1024 = true := by decide +kernel
theorem fwd10_chunk_115 : allRange checkFwd10Group 117760 1024 = true := by decide +kernel
theorem fwd10_chunk_116 : allRange checkFwd10Group 118784 1024 = true := by decide +kernel
theorem fwd10_chunk_117 : allRange checkFwd10Group 119808 1024 = true := by decide +kernel
theorem fwd10_chunk_118 : allRange checkFwd10Group 120832 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
