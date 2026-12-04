module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase

/-! Forward `bCap = 91` trace kernel checks (part 4). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd_chunk_27 : allRange checkFwdGroup 27648 1024 = true := by decide +kernel
theorem fwd_chunk_28 : allRange checkFwdGroup 28672 1024 = true := by decide +kernel
theorem fwd_chunk_29 : allRange checkFwdGroup 29696 1024 = true := by decide +kernel
theorem fwd_chunk_30 : allRange checkFwdGroup 30720 1024 = true := by decide +kernel
theorem fwd_chunk_31 : allRange checkFwdGroup 31744 1024 = true := by decide +kernel
theorem fwd_chunk_32 : allRange checkFwdGroup 32768 1024 = true := by decide +kernel
theorem fwd_chunk_33 : allRange checkFwdGroup 33792 1024 = true := by decide +kernel
theorem fwd_chunk_34 : allRange checkFwdGroup 34816 1024 = true := by decide +kernel
theorem fwd_chunk_35 : allRange checkFwdGroup 35840 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
