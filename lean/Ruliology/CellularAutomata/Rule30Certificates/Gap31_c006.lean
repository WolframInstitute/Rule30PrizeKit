module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap31Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap31_c006

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap31Cert
private theorem m_0 : allRange 24576 1024 (checkOddAt cert31) = true := by decide +kernel
private theorem m_1 : allRange 25600 1024 (checkOddAt cert31) = true := by decide +kernel
private theorem m_2 : allRange 26624 1024 (checkOddAt cert31) = true := by decide +kernel
private theorem m_3 : allRange 27648 1024 (checkOddAt cert31) = true := by decide +kernel
theorem main_Gap31_c006 : allRange 24576 4096 (checkOddAt cert31) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 24576 4096 (checkInCycAt cert31 cycStates31) = true := by decide +kernel
theorem cov_Gap31_c006 : allRange 24576 4096 (checkInCycAt cert31 cycStates31) = true := k_0

end Rule30ZeroEntropyLight.Gap31_c006
end Ruliology.CellularAutomata
