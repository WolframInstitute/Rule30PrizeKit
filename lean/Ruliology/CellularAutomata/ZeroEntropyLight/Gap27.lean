module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap27_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap27_c001
public import Ruliology.CellularAutomata.Rule30Certificates.Gap27_c002
public import Ruliology.CellularAutomata.Rule30Certificates.Gap27_c003

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap27

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap27Cert
open Rule30ZeroEntropyLight.Gap27_c000
open Rule30ZeroEntropyLight.Gap27_c001
open Rule30ZeroEntropyLight.Gap27_c002
open Rule30ZeroEntropyLight.Gap27_c003
theorem cert27_main : allRange 0 cert27.N (checkOddAt cert27) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (main_Gap27_c000) main_Gap27_c001) main_Gap27_c002) main_Gap27_c003

theorem cert27_cov : allRange 0 cert27.N (checkInCycAt cert27 cycStates27) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (cov_Gap27_c000) cov_Gap27_c001) cov_Gap27_c002) cov_Gap27_c003

theorem no_gap_27_evWhite (j : Nat) (hj : EvWhite (D j)) (hj27 : EvWhite (D (j + 27))) : False :=
  no_gap_of_oddCert (r := 13) (by decide) rfl rfl cert27_main cert27_cov cert27_cycles j hj hj27

end Rule30ZeroEntropyLight.Gap27
end Ruliology.CellularAutomata
