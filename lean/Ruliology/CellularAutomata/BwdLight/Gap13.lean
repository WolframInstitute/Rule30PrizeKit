module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap13_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap13

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap13Cert
open Rule30BwdLight.Gap13_c000
theorem gap13_surviving_words (j : Nat)
    (hj : EvWhite (D j)) (hj13 : EvWhite (D (j + 13))) :
    ∃ pw, pw ∈ survivingWords bwdCycles13 ∧ TailIsShiftOfNat j pw.1 pw.2 :=
  lane_graph_forces_surviving_word (c := cert13) (r := 6) (cycles := bwdCycles13)
    (by decide) rfl rfl
    (main_Gap13_c000)
    (cov_Gap13_c000)
    cert13_bwdCycles
    j hj hj13

theorem no_gap_13_evWhite (j : Nat)
    (hj : EvWhite (D j)) (hj13 : EvWhite (D (j + 13))) : False :=
  no_gap_of_oddBwdCert (c := cert13) (r := 6) (cycles := bwdCycles13)
    (by decide) rfl rfl
    (main_Gap13_c000)
    (cov_Gap13_c000)
    cert13_bwdCycles
    (by decide +kernel)
    j hj hj13

end Rule30BwdLight.Gap13
end Ruliology.CellularAutomata
