module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap28Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30Gap7Light.Gap28_c001

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30Gap7Light.Gap28Cert
private theorem m_0 : allRange 2048 512 (checkEvenAt cert28) = true := by decide +kernel
private theorem m_1 : allRange 2560 512 (checkEvenAt cert28) = true := by decide +kernel
private theorem m_2 : allRange 3072 512 (checkEvenAt cert28) = true := by decide +kernel
private theorem m_3 : allRange 3584 512 (checkEvenAt cert28) = true := by decide +kernel
theorem main_Gap28_c001 : allRange 2048 2048 (checkEvenAt cert28) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 2048 2048 (checkInCycAt cert28 cycStates28) = true := by decide +kernel
theorem cov_Gap28_c001 : allRange 2048 2048 (checkInCycAt cert28 cycStates28) = true := k_0

end Rule30Gap7Light.Gap28_c001
end Ruliology.CellularAutomata
