module

public import Ruliology.CellularAutomata.Rule30Certificates.WhiteInflowThirteenA

/-!
# Searches of `Rule30WhiteInflow` for the period 13

No white diagonal of length 59 ends at a white cell of a column of such a period that has a black letter.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteInflow
set_option maxRecDepth 20000

theorem dead_13_2 : dead 13 3 2 59 0 0 0 = true := by decide +kernel
theorem dead_13_3 : dead 13 3 3 59 0 0 0 = true := by decide +kernel
theorem dead_13_4 : dead 13 3 4 59 0 0 0 = true := by decide +kernel
theorem dead_13_5 : dead 13 3 5 59 0 0 0 = true := by decide +kernel
theorem dead_13_6 : dead 13 3 6 59 0 0 0 = true := by decide +kernel
theorem dead_13_7 : dead 13 3 7 59 0 0 0 = true := by decide +kernel
theorem none_13 (R : Nat → Nat → Bool) : ¬ Hist R 59 13 :=
  none (by decide) 3 (fun v hv => match v, hv with
    | 0, _ => dead_13_0
    | 1, _ => dead_13_1
    | 2, _ => dead_13_2
    | 3, _ => dead_13_3
    | 4, _ => dead_13_4
    | 5, _ => dead_13_5
    | 6, _ => dead_13_6
    | 7, _ => dead_13_7
    | v + 8, h => absurd h (by simp)) R

end Ruliology.CellularAutomata.Rule30WhiteInflow
