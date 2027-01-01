module

public import Ruliology.CellularAutomata.Rule30Certificates.FoldTripleHigh

/-! The other five starts of the search for the distances 4, 5, 6, with the table of `FoldTripleHigh`. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.FoldTripleHigh
open Rule30FoldSearch

set_option maxRecDepth 100000

theorem check456_11 : part ⟨false, [4, 5, 6], 6, 1⟩ 40 tab456 1 true true 1 true true = true := by decide +kernel
theorem check456_12 : part ⟨false, [4, 5, 6], 6, 1⟩ 40 tab456 1 true true 2 false true = true := by decide +kernel
theorem check456_20 : part ⟨false, [4, 5, 6], 6, 1⟩ 40 tab456 2 false true 0 true false = true := by decide +kernel
theorem check456_21 : part ⟨false, [4, 5, 6], 6, 1⟩ 40 tab456 2 false true 1 true true = true := by decide +kernel
theorem check456_22 : part ⟨false, [4, 5, 6], 6, 1⟩ 40 tab456 2 false true 2 false true = true := by decide +kernel
theorem check456 : check ⟨false, [4, 5, 6], 6, 1⟩ 40 tab456 = true :=
  check_of check456_list check456_00 check456_01 check456_02 check456_10 check456_11 check456_12 check456_20 check456_21 check456_22

end Ruliology.CellularAutomata.Rule30Certificates.FoldTripleHigh
