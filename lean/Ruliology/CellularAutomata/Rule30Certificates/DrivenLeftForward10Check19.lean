module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 20/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_133 : allRange checkFwd10Group 136192 1024 = true := by decide +kernel
theorem fwd10_chunk_134 : allRange checkFwd10Group 137216 1024 = true := by decide +kernel
theorem fwd10_chunk_135 : allRange checkFwd10Group 138240 1024 = true := by decide +kernel
theorem fwd10_chunk_136 : allRange checkFwd10Group 139264 1024 = true := by decide +kernel
theorem fwd10_chunk_137 : allRange checkFwd10Group 140288 1024 = true := by decide +kernel
theorem fwd10_chunk_138 : allRange checkFwd10Group 141312 1024 = true := by decide +kernel
theorem fwd10_chunk_139 : allRange checkFwd10Group 142336 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
