module
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase

/-! Forward `bCap = 91` trace kernel checks (part 5). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

theorem fwd_chunk_36 : allRange checkFwdGroup 36864 1024 = true := by decide +kernel
theorem fwd_chunk_37 : allRange checkFwdGroup 37888 1024 = true := by decide +kernel
theorem fwd_chunk_38 : allRange checkFwdGroup 38912 1024 = true := by decide +kernel
theorem fwd_chunk_39 : allRange checkFwdGroup 39936 1024 = true := by decide +kernel
theorem fwd_chunk_40 : allRange checkFwdGroup 40960 1024 = true := by decide +kernel
theorem fwd_chunk_41 : allRange checkFwdGroup 41984 228 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
