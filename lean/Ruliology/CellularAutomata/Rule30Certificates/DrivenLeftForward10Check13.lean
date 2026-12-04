module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 14/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_91 : allRange checkFwd10Group 93184 1024 = true := by decide +kernel
theorem fwd10_chunk_92 : allRange checkFwd10Group 94208 1024 = true := by decide +kernel
theorem fwd10_chunk_93 : allRange checkFwd10Group 95232 1024 = true := by decide +kernel
theorem fwd10_chunk_94 : allRange checkFwd10Group 96256 1024 = true := by decide +kernel
theorem fwd10_chunk_95 : allRange checkFwd10Group 97280 1024 = true := by decide +kernel
theorem fwd10_chunk_96 : allRange checkFwd10Group 98304 1024 = true := by decide +kernel
theorem fwd10_chunk_97 : allRange checkFwd10Group 99328 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
