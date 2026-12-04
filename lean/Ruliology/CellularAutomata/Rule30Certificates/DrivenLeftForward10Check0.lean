module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 1/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_0 : allRange checkFwd10Group 0 1024 = true := by decide +kernel
theorem fwd10_chunk_1 : allRange checkFwd10Group 1024 1024 = true := by decide +kernel
theorem fwd10_chunk_2 : allRange checkFwd10Group 2048 1024 = true := by decide +kernel
theorem fwd10_chunk_3 : allRange checkFwd10Group 3072 1024 = true := by decide +kernel
theorem fwd10_chunk_4 : allRange checkFwd10Group 4096 1024 = true := by decide +kernel
theorem fwd10_chunk_5 : allRange checkFwd10Group 5120 1024 = true := by decide +kernel
theorem fwd10_chunk_6 : allRange checkFwd10Group 6144 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
