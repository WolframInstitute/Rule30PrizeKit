module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap29Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap29_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap29Cert
private theorem m_0 : allRange 0 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_1 : allRange 512 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_2 : allRange 1024 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_3 : allRange 1536 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_4 : allRange 2048 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_5 : allRange 2560 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_6 : allRange 3072 512 (checkOddAt cert29) = true := by decide +kernel
private theorem m_7 : allRange 3584 512 (checkOddAt cert29) = true := by decide +kernel
theorem main_Gap29_c000 : allRange 0 4096 (checkOddAt cert29) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3) m_4) m_5) m_6) m_7
private theorem k_0 : allRange 0 4096 (checkInCycAt cert29 bwdCycStates29) = true := by decide +kernel
theorem cov_Gap29_c000 : allRange 0 4096 (checkInCycAt cert29 bwdCycStates29) = true := k_0

end Rule30BwdLight.Gap29_c000
end Ruliology.CellularAutomata
