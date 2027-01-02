module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap15_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap15

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap15Cert
open Rule30ZeroEntropyLight.Gap15_c000
theorem cert15_main : allRange 0 cert15.N (checkOddAt cert15) = true :=
  main_Gap15_c000

theorem cert15_cov : allRange 0 cert15.N (checkInCycAt cert15 cycStates15) = true :=
  cov_Gap15_c000

theorem no_gap_15_evWhite (j : Nat) (hj : EvWhite (D j)) (hj15 : EvWhite (D (j + 15))) : False :=
  no_gap_of_oddCert (r := 7) (by decide) rfl rfl cert15_main cert15_cov cert15_cycles j hj hj15

end Rule30ZeroEntropyLight.Gap15
end Ruliology.CellularAutomata
