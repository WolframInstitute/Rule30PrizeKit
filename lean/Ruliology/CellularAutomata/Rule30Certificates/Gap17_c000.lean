module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap17Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap17_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap17Cert
private theorem m_0 : allRange 0 256 (checkOddAt cert17) = true := by decide +kernel
theorem main_Gap17_c000 : allRange 0 256 (checkOddAt cert17) = true := m_0
private theorem k_0 : allRange 0 256 (checkInCycAt cert17 cycStates17) = true := by decide +kernel
theorem cov_Gap17_c000 : allRange 0 256 (checkInCycAt cert17 cycStates17) = true := k_0

end Rule30ZeroEntropyLight.Gap17_c000
end Ruliology.CellularAutomata
