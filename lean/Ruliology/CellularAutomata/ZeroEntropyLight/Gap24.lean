module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap24_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap24

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap24Cert
open Rule30ZeroEntropyLight.Gap24_c000
theorem cert24_main : allRange 0 cert24.N (checkEvenAt cert24) = true :=
  main_Gap24_c000

theorem cert24_cov : allRange 0 cert24.N (checkInCycAt cert24 cycStates24) = true :=
  cov_Gap24_c000

theorem no_gap_24_evWhite (j : Nat) (hj : EvWhite (D j)) (hj24 : EvWhite (D (j + 24))) : False :=
  no_gap_of_evenCert (by decide) rfl cert24_main cert24_cov cert24_cycles j hj hj24

end Rule30ZeroEntropyLight.Gap24
end Ruliology.CellularAutomata
