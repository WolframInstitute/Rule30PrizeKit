module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap21Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap21_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap21Cert
private theorem m_0 : allRange 0 512 (checkOddAt cert21) = true := by decide +kernel
private theorem m_1 : allRange 512 512 (checkOddAt cert21) = true := by decide +kernel
theorem main_Gap21_c000 : allRange 0 1024 (checkOddAt cert21) = true := allRange_append_eq rfl rfl (m_0) m_1
private theorem k_0 : allRange 0 1024 (checkInCycAt cert21 bwdCycStates21) = true := by decide +kernel
theorem cov_Gap21_c000 : allRange 0 1024 (checkInCycAt cert21 bwdCycStates21) = true := k_0

end Rule30BwdLight.Gap21_c000
end Ruliology.CellularAutomata
