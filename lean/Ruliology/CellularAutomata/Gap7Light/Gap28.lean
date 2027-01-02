module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap28_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap28_c001
public import Ruliology.CellularAutomata.Rule30Certificates.Gap28_c002
public import Ruliology.CellularAutomata.Rule30Certificates.Gap28_c003

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30Gap7Light.Gap28

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30Gap7Light.Gap28Cert
open Rule30Gap7Light.Gap28_c000
open Rule30Gap7Light.Gap28_c001
open Rule30Gap7Light.Gap28_c002
open Rule30Gap7Light.Gap28_c003
theorem cert28_main : allRange 0 cert28.N (checkEvenAt cert28) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (main_Gap28_c000) main_Gap28_c001) main_Gap28_c002) main_Gap28_c003

theorem cert28_cov : allRange 0 cert28.N (checkInCycAt cert28 cycStates28) = true :=
  allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (allRange_append_eq rfl rfl (cov_Gap28_c000) cov_Gap28_c001) cov_Gap28_c002) cov_Gap28_c003

theorem no_white_gap_28 (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 28))) := by
  rintro ⟨hj, hj28⟩
  exact no_gap_of_evenCert_gap7 (by decide) rfl cert28_main cert28_cov cert28_cycles j hj hj28

end Rule30Gap7Light.Gap28
end Ruliology.CellularAutomata
