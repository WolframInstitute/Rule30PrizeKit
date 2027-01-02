module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap15Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap15_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap15Cert
private theorem m_0 : allRange 0 128 (checkOddAt cert15) = true := by decide +kernel
theorem main_Gap15_c000 : allRange 0 128 (checkOddAt cert15) = true := m_0
private theorem k_0 : allRange 0 128 (checkInCycAt cert15 cycStates15) = true := by decide +kernel
theorem cov_Gap15_c000 : allRange 0 128 (checkInCycAt cert15 cycStates15) = true := k_0

end Rule30ZeroEntropyLight.Gap15_c000
end Ruliology.CellularAutomata
