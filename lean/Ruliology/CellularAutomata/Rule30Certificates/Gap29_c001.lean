module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap29Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap29_c001

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap29Cert
private theorem m_0 : allRange 4096 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_1 : allRange 4608 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_2 : allRange 5120 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_3 : allRange 5632 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_4 : allRange 6144 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_5 : allRange 6656 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_6 : allRange 7168 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_7 : allRange 7680 512 (checkOddAt cert29) = true := by decide +kernel
theorem main_Gap29_c001 : allRange 4096 4096 (checkOddAt cert29) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3) m_4) m_5) m_6) m_7
private theorem k_0 : allRange 4096 4096 (checkInCycAt cert29 bwdCycStates29) = true := by decide +kernel
theorem cov_Gap29_c001 : allRange 4096 4096 (checkInCycAt cert29 bwdCycStates29) = true := k_0

end Rule30BwdLight.Gap29_c001
end Ruliology.CellularAutomata
