module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap24Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap24_c000

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap24Cert
private theorem m_0 : allRange 0 512 (checkEvenAt cert24) = true := by decide +kernel
private theorem m_1 : allRange 512 512 (checkEvenAt cert24) = true := by decide +kernel
private theorem m_2 : allRange 1024 512 (checkEvenAt cert24) = true := by decide +kernel
private theorem m_3 : allRange 1536 512 (checkEvenAt cert24) = true := by decide +kernel
theorem main_Gap24_c000 : allRange 0 2048 (checkEvenAt cert24) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 0 2048 (checkInCycAt cert24 cycStates24) = true := by decide +kernel
theorem cov_Gap24_c000 : allRange 0 2048 (checkInCycAt cert24 cycStates24) = true := k_0

end Rule30ZeroEntropyLight.Gap24_c000
end Ruliology.CellularAutomata
