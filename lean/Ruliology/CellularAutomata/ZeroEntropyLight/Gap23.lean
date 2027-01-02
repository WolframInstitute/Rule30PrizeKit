module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap23_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap23

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap23Cert
open Rule30ZeroEntropyLight.Gap23_c000
theorem cert23_main : allRange 0 cert23.N (checkOddAt cert23) = true :=
  main_Gap23_c000

theorem cert23_cov : allRange 0 cert23.N (checkInCycAt cert23 cycStates23) = true :=
  cov_Gap23_c000

theorem no_gap_23_evWhite (j : Nat) (hj : EvWhite (D j)) (hj23 : EvWhite (D (j + 23))) : False :=
  no_gap_of_oddCert (r := 11) (by decide) rfl rfl cert23_main cert23_cov cert23_cycles j hj hj23

end Rule30ZeroEntropyLight.Gap23
end Ruliology.CellularAutomata
