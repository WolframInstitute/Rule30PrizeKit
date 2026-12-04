module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 3/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_14 : allRange checkFwd10Group 14336 1024 = true := by decide +kernel
theorem fwd10_chunk_15 : allRange checkFwd10Group 15360 1024 = true := by decide +kernel
theorem fwd10_chunk_16 : allRange checkFwd10Group 16384 1024 = true := by decide +kernel
theorem fwd10_chunk_17 : allRange checkFwd10Group 17408 1024 = true := by decide +kernel
theorem fwd10_chunk_18 : allRange checkFwd10Group 18432 1024 = true := by decide +kernel
theorem fwd10_chunk_19 : allRange checkFwd10Group 19456 1024 = true := by decide +kernel
theorem fwd10_chunk_20 : allRange checkFwd10Group 20480 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
