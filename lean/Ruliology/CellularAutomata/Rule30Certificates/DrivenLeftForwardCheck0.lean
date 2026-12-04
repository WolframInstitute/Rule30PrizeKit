module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase

/-! Forward `bCap = 91` trace kernel checks (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd_chunk_0 : allRange checkFwdGroup 0 1024 = true := by decide +kernel
theorem fwd_chunk_1 : allRange checkFwdGroup 1024 1024 = true := by decide +kernel
theorem fwd_chunk_2 : allRange checkFwdGroup 2048 1024 = true := by decide +kernel
theorem fwd_chunk_3 : allRange checkFwdGroup 3072 1024 = true := by decide +kernel
theorem fwd_chunk_4 : allRange checkFwdGroup 4096 1024 = true := by decide +kernel
theorem fwd_chunk_5 : allRange checkFwdGroup 5120 1024 = true := by decide +kernel
theorem fwd_chunk_6 : allRange checkFwdGroup 6144 1024 = true := by decide +kernel
theorem fwd_chunk_7 : allRange checkFwdGroup 7168 1024 = true := by decide +kernel
theorem fwd_chunk_8 : allRange checkFwdGroup 8192 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
