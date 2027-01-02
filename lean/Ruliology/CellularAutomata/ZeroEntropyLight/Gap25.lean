module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap25_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap25_c001

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap25

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap25Cert
open Rule30ZeroEntropyLight.Gap25_c000
open Rule30ZeroEntropyLight.Gap25_c001
theorem cert25_main : allRange 0 cert25.N (checkOddAt cert25) = true :=
  allRange_append_eq rfl rfl (main_Gap25_c000) main_Gap25_c001

theorem cert25_cov : allRange 0 cert25.N (checkInCycAt cert25 cycStates25) = true :=
  allRange_append_eq rfl rfl (cov_Gap25_c000) cov_Gap25_c001

theorem no_gap_25_evWhite (j : Nat) (hj : EvWhite (D j)) (hj25 : EvWhite (D (j + 25))) : False :=
  no_gap_of_oddCert (r := 12) (by decide) rfl rfl cert25_main cert25_cov cert25_cycles j hj hj25

end Rule30ZeroEntropyLight.Gap25
end Ruliology.CellularAutomata
