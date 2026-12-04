module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 9/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_56 : allRange checkFwd10Group 57344 1024 = true := by decide +kernel
theorem fwd10_chunk_57 : allRange checkFwd10Group 58368 1024 = true := by decide +kernel
theorem fwd10_chunk_58 : allRange checkFwd10Group 59392 1024 = true := by decide +kernel
theorem fwd10_chunk_59 : allRange checkFwd10Group 60416 1024 = true := by decide +kernel
theorem fwd10_chunk_60 : allRange checkFwd10Group 61440 1024 = true := by decide +kernel
theorem fwd10_chunk_61 : allRange checkFwd10Group 62464 1024 = true := by decide +kernel
theorem fwd10_chunk_62 : allRange checkFwd10Group 63488 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
