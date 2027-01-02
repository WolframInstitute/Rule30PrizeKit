module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap25Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap25_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap25Cert
private theorem m_0 : allRange 0 512 (checkOddAt cert25) = true := by decide +kernel
private theorem m_1 : allRange 512 512 (checkOddAt cert25) = true := by decide +kernel
private theorem m_2 : allRange 1024 512 (checkOddAt cert25) = true := by decide +kernel
private theorem m_3 : allRange 1536 512 (checkOddAt cert25) = true := by decide +kernel
theorem main_Gap25_c000 : allRange 0 2048 (checkOddAt cert25) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 0 2048 (checkInCycAt cert25 cycStates25) = true := by decide +kernel
theorem cov_Gap25_c000 : allRange 0 2048 (checkInCycAt cert25 cycStates25) = true := k_0

end Rule30ZeroEntropyLight.Gap25_c000
end Ruliology.CellularAutomata
