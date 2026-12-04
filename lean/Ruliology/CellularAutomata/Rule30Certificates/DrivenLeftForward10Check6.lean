module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base

/-! Forward `bCap = 110` (`t = 89..142`) kernel checks (part 7/21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd10_chunk_42 : allRange checkFwd10Group 43008 1024 = true := by decide +kernel
theorem fwd10_chunk_43 : allRange checkFwd10Group 44032 1024 = true := by decide +kernel
theorem fwd10_chunk_44 : allRange checkFwd10Group 45056 1024 = true := by decide +kernel
theorem fwd10_chunk_45 : allRange checkFwd10Group 46080 1024 = true := by decide +kernel
theorem fwd10_chunk_46 : allRange checkFwd10Group 47104 1024 = true := by decide +kernel
theorem fwd10_chunk_47 : allRange checkFwd10Group 48128 1024 = true := by decide +kernel
theorem fwd10_chunk_48 : allRange checkFwd10Group 49152 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
