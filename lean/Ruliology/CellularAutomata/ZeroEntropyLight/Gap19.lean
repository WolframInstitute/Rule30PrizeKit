module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap19_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap19

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap19Cert
open Rule30ZeroEntropyLight.Gap19_c000
theorem cert19_main : allRange 0 cert19.N (checkOddAt cert19) = true :=
  main_Gap19_c000

theorem cert19_cov : allRange 0 cert19.N (checkInCycAt cert19 cycStates19) = true :=
  cov_Gap19_c000

theorem no_gap_19_evWhite (j : Nat) (hj : EvWhite (D j)) (hj19 : EvWhite (D (j + 19))) : False :=
  no_gap_of_oddCert (r := 9) (by decide) rfl rfl cert19_main cert19_cov cert19_cycles j hj hj19

end Rule30ZeroEntropyLight.Gap19
end Ruliology.CellularAutomata
