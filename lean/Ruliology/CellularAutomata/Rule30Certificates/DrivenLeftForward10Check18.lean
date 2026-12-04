module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 19/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_126 : allRange checkFwd10Group 129024 1024 = true := by decide +kernel
theorem fwd10_chunk_127 : allRange checkFwd10Group 130048 1024 = true := by decide +kernel
theorem fwd10_chunk_128 : allRange checkFwd10Group 131072 1024 = true := by decide +kernel
theorem fwd10_chunk_129 : allRange checkFwd10Group 132096 1024 = true := by decide +kernel
theorem fwd10_chunk_130 : allRange checkFwd10Group 133120 1024 = true := by decide +kernel
theorem fwd10_chunk_131 : allRange checkFwd10Group 134144 1024 = true := by decide +kernel
theorem fwd10_chunk_132 : allRange checkFwd10Group 135168 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
