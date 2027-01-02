module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge
public import Ruliology.CellularAutomata.Gap7Light.Gap26
public import Ruliology.CellularAutomata.Gap7Light.Gap28

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30Gap7Light26To28

open Rule30Diagonals
open Rule30LeftReset
/-- Exact characterization of gap-26 white pairs: realised uniquely at j = 2. -/
theorem gap_26_iff_eq_two (j : Nat) :
    (EvWhite (D j) ∧ EvWhite (D (j + 26))) ↔ j = 2 :=
  Rule30Gap7Light.Gap26.gap_26_iff_eq_two j

/-- Exclusion of gap-28 white pairs via reduction to no_white_gap_seven. -/
theorem no_white_gap_28 (j : Nat) : ¬ (EvWhite (D j) ∧ EvWhite (D (j + 28))) :=
  Rule30Gap7Light.Gap28.no_white_gap_28 j

end Rule30Gap7Light26To28
end Ruliology.CellularAutomata
