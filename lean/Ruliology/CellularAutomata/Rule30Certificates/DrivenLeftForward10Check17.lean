module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 18/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_119 : allRange checkFwd10Group 121856 1024 = true := by decide +kernel
theorem fwd10_chunk_120 : allRange checkFwd10Group 122880 1024 = true := by decide +kernel
theorem fwd10_chunk_121 : allRange checkFwd10Group 123904 1024 = true := by decide +kernel
theorem fwd10_chunk_122 : allRange checkFwd10Group 124928 1024 = true := by decide +kernel
theorem fwd10_chunk_123 : allRange checkFwd10Group 125952 1024 = true := by decide +kernel
theorem fwd10_chunk_124 : allRange checkFwd10Group 126976 1024 = true := by decide +kernel
theorem fwd10_chunk_125 : allRange checkFwd10Group 128000 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
