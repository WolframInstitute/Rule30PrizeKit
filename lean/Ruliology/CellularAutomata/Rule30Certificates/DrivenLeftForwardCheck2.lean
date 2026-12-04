module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase

/-! Forward `bCap = 91` trace kernel checks (part 3). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd_chunk_18 : allRange checkFwdGroup 18432 1024 = true := by decide +kernel
theorem fwd_chunk_19 : allRange checkFwdGroup 19456 1024 = true := by decide +kernel
theorem fwd_chunk_20 : allRange checkFwdGroup 20480 1024 = true := by decide +kernel
theorem fwd_chunk_21 : allRange checkFwdGroup 21504 1024 = true := by decide +kernel
theorem fwd_chunk_22 : allRange checkFwdGroup 22528 1024 = true := by decide +kernel
theorem fwd_chunk_23 : allRange checkFwdGroup 23552 1024 = true := by decide +kernel
theorem fwd_chunk_24 : allRange checkFwdGroup 24576 1024 = true := by decide +kernel
theorem fwd_chunk_25 : allRange checkFwdGroup 25600 1024 = true := by decide +kernel
theorem fwd_chunk_26 : allRange checkFwdGroup 26624 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
