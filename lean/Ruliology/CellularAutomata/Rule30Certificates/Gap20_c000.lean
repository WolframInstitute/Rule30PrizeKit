module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap20Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap20_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap20Cert
private theorem m_0 : allRange 0 512 (checkEvenAt cert20) = true := by decide +kernel
theorem main_Gap20_c000 : allRange 0 512 (checkEvenAt cert20) = true := m_0
private theorem k_0 : allRange 0 512 (checkInCycAt cert20 cycStates20) = true := by decide +kernel
theorem cov_Gap20_c000 : allRange 0 512 (checkInCycAt cert20 cycStates20) = true := k_0

end Rule30ZeroEntropyLight.Gap20_c000
end Ruliology.CellularAutomata
