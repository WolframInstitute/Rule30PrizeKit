module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap21_c000

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdLight.Gap21

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap21Cert
open Rule30BwdLight.Gap21_c000
theorem gap21_surviving_words (j : Nat)
    (hj : EvWhite (D j)) (hj21 : EvWhite (D (j + 21))) :
    ∃ pw, pw ∈ survivingWords bwdCycles21 ∧ TailIsShiftOfNat j pw.1 pw.2 :=
  lane_graph_forces_surviving_word (c := cert21) (r := 10) (cycles := bwdCycles21)
    (by decide) rfl rfl
    (main_Gap21_c000)
    (cov_Gap21_c000)
    cert21_bwdCycles
    j hj hj21

theorem gap_21_only_at_7 (j : Nat)
    (hj : EvWhite (D j)) (hj21 : EvWhite (D (j + 21))) : j = 7 :=
  gap_eq_of_oddBwdCert (c := cert21) (r := 10) (target := 7) (cycles := bwdCycles21)
    (by decide) rfl rfl
    (main_Gap21_c000)
    (cov_Gap21_c000)
    cert21_bwdCycles
    (by decide +kernel)
    j hj hj21

end Rule30BwdLight.Gap21
end Ruliology.CellularAutomata
