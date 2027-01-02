module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap31Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap31_c001

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap31Cert
private theorem m_0 : allRange 4096 1024 (checkOddAt cert31) = true := by decide +kernel
private theorem m_1 : allRange 5120 1024 (checkOddAt cert31) = true := by decide +kernel
private theorem m_2 : allRange 6144 1024 (checkOddAt cert31) = true := by decide +kernel
private theorem m_3 : allRange 7168 1024 (checkOddAt cert31) = true := by decide +kernel
theorem main_Gap31_c001 : allRange 4096 4096 (checkOddAt cert31) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 4096 4096 (checkInCycAt cert31 cycStates31) = true := by decide +kernel
theorem cov_Gap31_c001 : allRange 4096 4096 (checkInCycAt cert31 cycStates31) = true := k_0

end Rule30ZeroEntropyLight.Gap31_c001
end Ruliology.CellularAutomata
