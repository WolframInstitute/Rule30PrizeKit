module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 10/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_63 : allRange checkFwd10Group 64512 1024 = true := by decide +kernel
theorem fwd10_chunk_64 : allRange checkFwd10Group 65536 1024 = true := by decide +kernel
theorem fwd10_chunk_65 : allRange checkFwd10Group 66560 1024 = true := by decide +kernel
theorem fwd10_chunk_66 : allRange checkFwd10Group 67584 1024 = true := by decide +kernel
theorem fwd10_chunk_67 : allRange checkFwd10Group 68608 1024 = true := by decide +kernel
theorem fwd10_chunk_68 : allRange checkFwd10Group 69632 1024 = true := by decide +kernel
theorem fwd10_chunk_69 : allRange checkFwd10Group 70656 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
