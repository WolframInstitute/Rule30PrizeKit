module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c001
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c002
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c003
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c004
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c005
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c006
public import Ruliology.CellularAutomata.Rule30Certificates.Gap31_c007

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap31

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap31Cert
open Rule30ZeroEntropyLight.Gap31_c000
open Rule30ZeroEntropyLight.Gap31_c001
open Rule30ZeroEntropyLight.Gap31_c002
open Rule30ZeroEntropyLight.Gap31_c003
open Rule30ZeroEntropyLight.Gap31_c004
open Rule30ZeroEntropyLight.Gap31_c005
open Rule30ZeroEntropyLight.Gap31_c006
open Rule30ZeroEntropyLight.Gap31_c007
theorem cert31_main : allRange 0 cert31.N (checkOddAt cert31) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (main_Gap31_c000) main_Gap31_c001) main_Gap31_c002) main_Gap31_c003) main_Gap31_c004) main_Gap31_c005) main_Gap31_c006) main_Gap31_c007

theorem cert31_cov : allRange 0 cert31.N (checkInCycAt cert31 cycStates31) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (cov_Gap31_c000) cov_Gap31_c001) cov_Gap31_c002) cov_Gap31_c003) cov_Gap31_c004) cov_Gap31_c005) cov_Gap31_c006) cov_Gap31_c007

theorem no_gap_31_evWhite (j : Nat) (hj : EvWhite (D j)) (hj31 : EvWhite (D (j + 31))) : False :=
  no_gap_of_oddCert (r := 15) (by decide) rfl rfl cert31_main cert31_cov cert31_cycles j hj hj31

end Rule30ZeroEntropyLight.Gap31
end Ruliology.CellularAutomata
