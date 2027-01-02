module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap19Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap19_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap19Cert
private theorem m_0 : allRange 0 512 (checkOddAt cert19) = true := by decide +kernel
theorem main_Gap19_c000 : allRange 0 512 (checkOddAt cert19) = true := m_0
private theorem k_0 : allRange 0 512 (checkInCycAt cert19 cycStates19) = true := by decide +kernel
theorem cov_Gap19_c000 : allRange 0 512 (checkInCycAt cert19 cycStates19) = true := k_0

end Rule30ZeroEntropyLight.Gap19_c000
end Ruliology.CellularAutomata
