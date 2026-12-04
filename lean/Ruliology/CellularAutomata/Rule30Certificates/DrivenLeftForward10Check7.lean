module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 8/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_49 : allRange checkFwd10Group 50176 1024 = true := by decide +kernel
theorem fwd10_chunk_50 : allRange checkFwd10Group 51200 1024 = true := by decide +kernel
theorem fwd10_chunk_51 : allRange checkFwd10Group 52224 1024 = true := by decide +kernel
theorem fwd10_chunk_52 : allRange checkFwd10Group 53248 1024 = true := by decide +kernel
theorem fwd10_chunk_53 : allRange checkFwd10Group 54272 1024 = true := by decide +kernel
theorem fwd10_chunk_54 : allRange checkFwd10Group 55296 1024 = true := by decide +kernel
theorem fwd10_chunk_55 : allRange checkFwd10Group 56320 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
