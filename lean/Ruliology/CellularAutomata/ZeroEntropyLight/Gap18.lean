module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap18_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap18

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap18Cert
open Rule30ZeroEntropyLight.Gap18_c000
theorem cert18_main : allRange 0 cert18.N (checkEvenAt cert18) = true :=
  main_Gap18_c000

theorem cert18_cov : allRange 0 cert18.N (checkInCycAt cert18 cycStates18) = true :=
  cov_Gap18_c000

theorem no_gap_18_evWhite (j : Nat) (hj : EvWhite (D j)) (hj18 : EvWhite (D (j + 18))) : False :=
  no_gap_of_evenCert (by decide) rfl cert18_main cert18_cov cert18_cycles j hj hj18

end Rule30ZeroEntropyLight.Gap18
end Ruliology.CellularAutomata
