module

public import Ruliology.CellularAutomata.Rule30WhiteSpacing
public import Ruliology.CellularAutomata.Rule30WhiteGapBridge
public import Ruliology.CellularAutomata.BwdLight.Gap13
public import Ruliology.CellularAutomata.BwdLight.Gap21
public import Ruliology.CellularAutomata.BwdLight.Gap29

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30BwdGaps13To29

open Rule30Diagonals
open Rule30LeftReset
open Rule30WhiteSpacing
open Rule30WhiteGapBridge
open Rule30BwdLight.Gap13
open Rule30BwdLight.Gap21
open Rule30BwdLight.Gap29
/-- Gap 13 exclusion via backward walk. -/
theorem no_gap_13_evWhite (j : Nat) (hj : EvWhite (D j)) (hj13 : EvWhite (D (j + 13))) : False :=
  Rule30BwdLight.Gap13.no_gap_13_evWhite j hj hj13

/-- Exact characterization of gap-21 white pairs: realised uniquely at j = 7. -/
theorem gap_21_iff_eq_seven (j : Nat) :
    (EvWhite (D j) ∧ EvWhite (D (j + 21))) ↔ j = 7 := by
  constructor
  · rintro ⟨hj, hj21⟩
    exact Rule30BwdLight.Gap21.gap_21_only_at_7 j hj hj21
  · rintro rfl
    exact ⟨evWhite_D_seven, evWhite_D_twenty_eight⟩

/-- Gap 29 exclusion via backward walk. -/
theorem no_gap_29_evWhite (j : Nat) (hj : EvWhite (D j)) (hj29 : EvWhite (D (j + 29))) : False :=
  Rule30BwdLight.Gap29.no_gap_29_evWhite j hj hj29

end Rule30BwdGaps13To29
end Ruliology.CellularAutomata
