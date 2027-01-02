module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap22_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap22

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap22Cert
open Rule30ZeroEntropyLight.Gap22_c000
theorem cert22_main : allRange 0 cert22.N (checkEvenAt cert22) = true :=
  main_Gap22_c000

theorem cert22_cov : allRange 0 cert22.N (checkInCycAt cert22 cycStates22) = true :=
  cov_Gap22_c000

theorem no_gap_22_evWhite (j : Nat) (hj : EvWhite (D j)) (hj22 : EvWhite (D (j + 22))) : False :=
  no_gap_of_evenCert (by decide) rfl cert22_main cert22_cov cert22_cycles j hj hj22

end Rule30ZeroEntropyLight.Gap22
end Ruliology.CellularAutomata
