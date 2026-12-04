module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 6/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_35 : allRange checkFwd10Group 35840 1024 = true := by decide +kernel
theorem fwd10_chunk_36 : allRange checkFwd10Group 36864 1024 = true := by decide +kernel
theorem fwd10_chunk_37 : allRange checkFwd10Group 37888 1024 = true := by decide +kernel
theorem fwd10_chunk_38 : allRange checkFwd10Group 38912 1024 = true := by decide +kernel
theorem fwd10_chunk_39 : allRange checkFwd10Group 39936 1024 = true := by decide +kernel
theorem fwd10_chunk_40 : allRange checkFwd10Group 40960 1024 = true := by decide +kernel
theorem fwd10_chunk_41 : allRange checkFwd10Group 41984 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
