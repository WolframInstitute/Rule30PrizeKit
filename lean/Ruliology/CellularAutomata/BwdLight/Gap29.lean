module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap29_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap29_c001
public import Ruliology.CellularAutomata.Rule30Certificates.Gap29_c002
public import Ruliology.CellularAutomata.Rule30Certificates.Gap29_c003

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap29

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap29Cert
open Rule30BwdLight.Gap29_c000
open Rule30BwdLight.Gap29_c001
open Rule30BwdLight.Gap29_c002
open Rule30BwdLight.Gap29_c003
theorem gap29_surviving_words (j : Nat)
    (hj : EvWhite (D j)) (hj29 : EvWhite (D (j + 29))) :
    ∃ pw, pw ∈ survivingWords bwdCycles29 ∧ TailIsShiftOfNat j pw.1 pw.2 :=
  lane_graph_forces_surviving_word (c := cert29) (r := 14) (cycles := bwdCycles29)
    (by decide) rfl rfl
    (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (main_Gap29_c000) main_Gap29_c001) main_Gap29_c002) main_Gap29_c003)
    (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (cov_Gap29_c000) cov_Gap29_c001) cov_Gap29_c002) cov_Gap29_c003)
    cert29_bwdCycles
    j hj hj29

theorem no_gap_29_evWhite (j : Nat)
    (hj : EvWhite (D j)) (hj29 : EvWhite (D (j + 29))) : False :=
  no_gap_of_oddBwdCert (c := cert29) (r := 14) (cycles := bwdCycles29)
    (by decide) rfl rfl
    (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (main_Gap29_c000) main_Gap29_c001) main_Gap29_c002) main_Gap29_c003)
    (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (cov_Gap29_c000) cov_Gap29_c001) cov_Gap29_c002) cov_Gap29_c003)
    cert29_bwdCycles
    (by decide +kernel)
    j hj hj29

end Rule30BwdLight.Gap29
end Ruliology.CellularAutomata
