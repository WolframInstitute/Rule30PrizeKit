module

public import Ruliology.CellularAutomata.Rule30WhiteInflow

/-!
# Searches of `Rule30WhiteInflow` for the period 12

No white diagonal of length 59 ends at a white cell of a column of such a period that has a black letter.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteInflow
set_option maxRecDepth 20000

theorem dead_12_0 : dead 12 2 0 59 0 0 0 = true := by decide +kernel
theorem dead_12_1 : dead 12 2 1 59 0 0 0 = true := by decide +kernel
theorem dead_12_2 : dead 12 2 2 59 0 0 0 = true := by decide +kernel
theorem dead_12_3 : dead 12 2 3 59 0 0 0 = true := by decide +kernel
theorem none_12 (R : Nat → Nat → Bool) : ¬ Hist R 59 12 :=
  none (by decide) 2 (fun v hv => match v, hv with
    | 0, _ => dead_12_0
    | 1, _ => dead_12_1
    | 2, _ => dead_12_2
    | 3, _ => dead_12_3
    | v + 4, h => absurd h (by simp)) R

end Ruliology.CellularAutomata.Rule30WhiteInflow
