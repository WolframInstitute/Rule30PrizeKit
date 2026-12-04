module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 11/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_70 : allRange checkFwd10Group 71680 1024 = true := by decide +kernel
theorem fwd10_chunk_71 : allRange checkFwd10Group 72704 1024 = true := by decide +kernel
theorem fwd10_chunk_72 : allRange checkFwd10Group 73728 1024 = true := by decide +kernel
theorem fwd10_chunk_73 : allRange checkFwd10Group 74752 1024 = true := by decide +kernel
theorem fwd10_chunk_74 : allRange checkFwd10Group 75776 1024 = true := by decide +kernel
theorem fwd10_chunk_75 : allRange checkFwd10Group 76800 1024 = true := by decide +kernel
theorem fwd10_chunk_76 : allRange checkFwd10Group 77824 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
