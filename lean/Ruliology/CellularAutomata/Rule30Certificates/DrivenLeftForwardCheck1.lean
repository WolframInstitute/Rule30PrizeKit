module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase

/-! Forward `bCap = 91` trace kernel checks (part 2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd_chunk_9 : allRange checkFwdGroup 9216 1024 = true := by decide +kernel
theorem fwd_chunk_10 : allRange checkFwdGroup 10240 1024 = true := by decide +kernel
theorem fwd_chunk_11 : allRange checkFwdGroup 11264 1024 = true := by decide +kernel
theorem fwd_chunk_12 : allRange checkFwdGroup 12288 1024 = true := by decide +kernel
theorem fwd_chunk_13 : allRange checkFwdGroup 13312 1024 = true := by decide +kernel
theorem fwd_chunk_14 : allRange checkFwdGroup 14336 1024 = true := by decide +kernel
theorem fwd_chunk_15 : allRange checkFwdGroup 15360 1024 = true := by decide +kernel
theorem fwd_chunk_16 : allRange checkFwdGroup 16384 1024 = true := by decide +kernel
theorem fwd_chunk_17 : allRange checkFwdGroup 17408 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
