module

public import Ruliology.CellularAutomata.Rule30WhiteInflow

/-!
# Searches of `Rule30WhiteInflow` for the period 13, first part

The words whose letters 1 to 3 are the binary digits of 0 and 1, the lowest first. `WhiteInflowThirteen` has the others and the
conclusion.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteInflow
set_option maxRecDepth 20000

theorem dead_13_0 : dead 13 3 0 59 0 0 0 = true := by decide +kernel
theorem dead_13_1 : dead 13 3 1 59 0 0 0 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30WhiteInflow
