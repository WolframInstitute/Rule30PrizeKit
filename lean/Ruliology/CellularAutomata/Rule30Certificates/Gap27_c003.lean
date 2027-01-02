module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap27Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap27_c003

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap27Cert
private theorem m_0 : allRange 6144 512 (checkOddAt cert27) = true := by decide +kernel
private theorem m_1 : allRange 6656 512 (checkOddAt cert27) = true := by decide +kernel
private theorem m_2 : allRange 7168 512 (checkOddAt cert27) = true := by decide +kernel
private theorem m_3 : allRange 7680 512 (checkOddAt cert27) = true := by decide +kernel
theorem main_Gap27_c003 : allRange 6144 2048 (checkOddAt cert27) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 6144 2048 (checkInCycAt cert27 cycStates27) = true := by decide +kernel
theorem cov_Gap27_c003 : allRange 6144 2048 (checkInCycAt cert27 cycStates27) = true := k_0

end Rule30ZeroEntropyLight.Gap27_c003
end Ruliology.CellularAutomata
