module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 5/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_28 : allRange checkFwd10Group 28672 1024 = true := by decide +kernel
theorem fwd10_chunk_29 : allRange checkFwd10Group 29696 1024 = true := by decide +kernel
theorem fwd10_chunk_30 : allRange checkFwd10Group 30720 1024 = true := by decide +kernel
theorem fwd10_chunk_31 : allRange checkFwd10Group 31744 1024 = true := by decide +kernel
theorem fwd10_chunk_32 : allRange checkFwd10Group 32768 1024 = true := by decide +kernel
theorem fwd10_chunk_33 : allRange checkFwd10Group 33792 1024 = true := by decide +kernel
theorem fwd10_chunk_34 : allRange checkFwd10Group 34816 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
