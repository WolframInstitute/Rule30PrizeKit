module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap17_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap17

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap17Cert
open Rule30ZeroEntropyLight.Gap17_c000
theorem cert17_main : allRange 0 cert17.N (checkOddAt cert17) = true :=
  main_Gap17_c000

theorem cert17_cov : allRange 0 cert17.N (checkInCycAt cert17 cycStates17) = true :=
  cov_Gap17_c000

theorem no_gap_17_evWhite (j : Nat) (hj : EvWhite (D j)) (hj17 : EvWhite (D (j + 17))) : False :=
  no_gap_of_oddCert (r := 8) (by decide) rfl rfl cert17_main cert17_cov cert17_cycles j hj hj17

end Rule30ZeroEntropyLight.Gap17
end Ruliology.CellularAutomata
