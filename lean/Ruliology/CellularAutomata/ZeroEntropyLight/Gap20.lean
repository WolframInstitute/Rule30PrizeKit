module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap20_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap20

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap20Cert
open Rule30ZeroEntropyLight.Gap20_c000
theorem cert20_main : allRange 0 cert20.N (checkEvenAt cert20) = true :=
  main_Gap20_c000

theorem cert20_cov : allRange 0 cert20.N (checkInCycAt cert20 cycStates20) = true :=
  cov_Gap20_c000

theorem no_gap_20_evWhite (j : Nat) (hj : EvWhite (D j)) (hj20 : EvWhite (D (j + 20))) : False :=
  no_gap_of_evenCert (by decide) rfl cert20_main cert20_cov cert20_cycles j hj hj20

end Rule30ZeroEntropyLight.Gap20
end Ruliology.CellularAutomata
