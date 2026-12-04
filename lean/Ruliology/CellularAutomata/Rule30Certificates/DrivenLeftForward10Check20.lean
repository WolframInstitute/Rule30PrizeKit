module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 21/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_140 : allRange checkFwd10Group 143360 1024 = true := by decide +kernel
theorem fwd10_chunk_141 : allRange checkFwd10Group 144384 1003 = true := by decide +kernel
theorem base89_ok : allBelow checkBase89 2631 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
