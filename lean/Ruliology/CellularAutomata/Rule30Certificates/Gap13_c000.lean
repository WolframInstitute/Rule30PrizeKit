module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap13Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap13_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap13Cert
private theorem m_0 : allRange 0 64 (checkOddAt cert13) = true := by decide +kernel
theorem main_Gap13_c000 : allRange 0 64 (checkOddAt cert13) = true := m_0
private theorem k_0 : allRange 0 64 (checkInCycAt cert13 bwdCycStates13) = true := by decide +kernel
theorem cov_Gap13_c000 : allRange 0 64 (checkInCycAt cert13 bwdCycStates13) = true := k_0

end Rule30BwdLight.Gap13_c000
end Ruliology.CellularAutomata
