module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap18Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap18_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap18Cert
private theorem m_0 : allRange 0 256 (checkEvenAt cert18) = true := by decide +kernel
theorem main_Gap18_c000 : allRange 0 256 (checkEvenAt cert18) = true := m_0
private theorem k_0 : allRange 0 256 (checkInCycAt cert18 cycStates18) = true := by decide +kernel
theorem cov_Gap18_c000 : allRange 0 256 (checkInCycAt cert18 cycStates18) = true := k_0

end Rule30ZeroEntropyLight.Gap18_c000
end Ruliology.CellularAutomata
