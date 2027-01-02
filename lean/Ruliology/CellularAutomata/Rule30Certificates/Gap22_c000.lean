module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap22Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap22_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap22Cert
private theorem m_0 : allRange 0 512 (checkEvenAt cert22) = true := by decide +kernel
private theorem m_1 : allRange 512 512 (checkEvenAt cert22) = true := by decide +kernel
theorem main_Gap22_c000 : allRange 0 1024 (checkEvenAt cert22) = true := allRange_append_eq rfl rfl (m_0) m_1
private theorem k_0 : allRange 0 1024 (checkInCycAt cert22 cycStates22) = true := by decide +kernel
theorem cov_Gap22_c000 : allRange 0 1024 (checkInCycAt cert22 cycStates22) = true := k_0

end Rule30ZeroEntropyLight.Gap22_c000
end Ruliology.CellularAutomata
