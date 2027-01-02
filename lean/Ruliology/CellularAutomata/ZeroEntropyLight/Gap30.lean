module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c001
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c002
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c003
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c004
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c005
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c006
public import Ruliology.CellularAutomata.Rule30Certificates.Gap30_c007

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyLight.Gap30

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30ZeroEntropyLight.Gap30Cert
open Rule30ZeroEntropyLight.Gap30_c000
open Rule30ZeroEntropyLight.Gap30_c001
open Rule30ZeroEntropyLight.Gap30_c002
open Rule30ZeroEntropyLight.Gap30_c003
open Rule30ZeroEntropyLight.Gap30_c004
open Rule30ZeroEntropyLight.Gap30_c005
open Rule30ZeroEntropyLight.Gap30_c006
open Rule30ZeroEntropyLight.Gap30_c007
theorem cert30_main : allRange 0 cert30.N (checkEvenAt cert30) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (main_Gap30_c000) main_Gap30_c001) main_Gap30_c002) main_Gap30_c003) main_Gap30_c004) main_Gap30_c005) main_Gap30_c006) main_Gap30_c007

theorem cert30_cov : allRange 0 cert30.N (checkInCycAt cert30 cycStates30) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (cov_Gap30_c000) cov_Gap30_c001) cov_Gap30_c002) cov_Gap30_c003) cov_Gap30_c004) cov_Gap30_c005) cov_Gap30_c006) cov_Gap30_c007

theorem no_gap_30_evWhite (j : Nat) (hj : EvWhite (D j)) (hj30 : EvWhite (D (j + 30))) : False :=
  no_gap_of_evenCert (by decide) rfl cert30_main cert30_cov cert30_cycles j hj hj30

end Rule30ZeroEntropyLight.Gap30
end Ruliology.CellularAutomata
