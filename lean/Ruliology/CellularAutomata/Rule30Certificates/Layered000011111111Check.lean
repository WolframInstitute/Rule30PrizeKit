module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered000011111111Data

/-!
# Kernel check for the width-20 `111111110000` (`0^4 1^8`) hybrid base+ladder certificate

Verifies the 18 width-12 bit-parallel base-layer groups via `checkBaseLevels` and the 191
lifted width-13..20 leaves via `checkSubSkip`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c12_baseLevels_ok :
    checkBaseLevels c12_word c12_bmAt c12_nbmAt c12e_bmAt c12e_nbmAt
      c12_full c12e_full c12_ptable c12_root c12_baseLevels = true := by decide +kernel

theorem c12_checkSubSkip_ok :
    checkSubSkip c12_word c12_bmAt c12_nbmAt c12_ptable c12_root c12_skipMask 0 0 c12_root = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
