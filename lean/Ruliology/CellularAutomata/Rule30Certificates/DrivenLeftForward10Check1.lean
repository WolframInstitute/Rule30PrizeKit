module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 2/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_7 : allRange checkFwd10Group 7168 1024 = true := by decide +kernel
theorem fwd10_chunk_8 : allRange checkFwd10Group 8192 1024 = true := by decide +kernel
theorem fwd10_chunk_9 : allRange checkFwd10Group 9216 1024 = true := by decide +kernel
theorem fwd10_chunk_10 : allRange checkFwd10Group 10240 1024 = true := by decide +kernel
theorem fwd10_chunk_11 : allRange checkFwd10Group 11264 1024 = true := by decide +kernel
theorem fwd10_chunk_12 : allRange checkFwd10Group 12288 1024 = true := by decide +kernel
theorem fwd10_chunk_13 : allRange checkFwd10Group 13312 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
