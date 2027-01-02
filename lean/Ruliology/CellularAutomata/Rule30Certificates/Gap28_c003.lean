module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap28Cert

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30Gap7Light.Gap28_c003

open Rule30RankCert
open Rule30WhiteGapBridge
open Rule30Gap7Light.Gap28Cert
private theorem m_0 : allRange 6144 512 (checkEvenAt cert28) = true := by decide +kernel
private theorem m_1 : allRange 6656 512 (checkEvenAt cert28) = true := by decide +kernel
private theorem m_2 : allRange 7168 512 (checkEvenAt cert28) = true := by decide +kernel
private theorem m_3 : allRange 7680 512 (checkEvenAt cert28) = true := by decide +kernel
theorem main_Gap28_c003 : allRange 6144 2048 (checkEvenAt cert28) = true := allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (m_0) m_1) m_2) m_3
private theorem k_0 : allRange 6144 2048 (checkInCycAt cert28 cycStates28) = true := by decide +kernel
theorem cov_Gap28_c003 : allRange 6144 2048 (checkInCycAt cert28 cycStates28) = true := k_0

end Rule30Gap7Light.Gap28_c003
end Ruliology.CellularAutomata
