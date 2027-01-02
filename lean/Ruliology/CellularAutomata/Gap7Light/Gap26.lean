module

public import Ruliology.CellularAutomata.Rule30Certificates.Gap26_c000
public import Ruliology.CellularAutomata.Rule30Certificates.Gap26_c001

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30Gap7Light.Gap26

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30RankCert
open Rule30BackwardWalk
open Rule30LeftSettlingGap7
open Rule30WhiteGapBridge
open Rule30Gap7Light.Gap26Cert
open Rule30Gap7Light.Gap26_c000
open Rule30Gap7Light.Gap26_c001
theorem cert26_main : allRange 0 cert26.N (checkEvenAt cert26) = true :=
  allRange_append_eq rfl rfl (main_Gap26_c000) main_Gap26_c001

theorem cert26_cov : allRange 0 cert26.N (checkInCycAt cert26 cycStates26) = true :=
  allRange_append_eq rfl rfl (cov_Gap26_c000) cov_Gap26_c001

theorem gap_26_imp_eq_two (j : Nat) (hj : EvWhite (D j)) (hj26 : EvWhite (D (j + 26))) : j = 2 :=
  gap_eq_two_of_evenCert_gap5 (by decide) rfl cert26_main cert26_cov cert26_cycles j hj hj26

theorem gap_26_iff_eq_two (j : Nat) : (EvWhite (D j) ∧ EvWhite (D (j + 26))) ↔ j = 2 := by
  constructor
  · rintro ⟨hj, hj26⟩; exact gap_26_imp_eq_two j hj hj26
  · rintro rfl; exact ⟨Rule30WhiteSpacing.evWhite_D_two, evWhite_D_twenty_eight⟩

end Rule30Gap7Light.Gap26
end Ruliology.CellularAutomata
