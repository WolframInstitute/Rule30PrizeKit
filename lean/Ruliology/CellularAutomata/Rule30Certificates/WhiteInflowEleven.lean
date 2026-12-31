module

public import Ruliology.CellularAutomata.Rule30WhiteInflow

/-!
# Searches of `Rule30WhiteInflow` for the periods 7 to 11

No white diagonal of length 59 ends at a white cell of a column of such a period that has a black letter.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteInflow
set_option maxRecDepth 20000

theorem none_7 (R : Nat → Nat → Bool) : ¬ Hist R 59 7 :=
  none (by decide) 0 (by decide +kernel) R

theorem none_8 (R : Nat → Nat → Bool) : ¬ Hist R 59 8 :=
  none (by decide) 0 (by decide +kernel) R

theorem none_9 (R : Nat → Nat → Bool) : ¬ Hist R 59 9 :=
  none (by decide) 0 (by decide +kernel) R

theorem none_10 (R : Nat → Nat → Bool) : ¬ Hist R 59 10 :=
  none (by decide) 0 (by decide +kernel) R

theorem dead_11_0 : dead 11 1 0 59 0 0 0 = true := by decide +kernel
theorem dead_11_1 : dead 11 1 1 59 0 0 0 = true := by decide +kernel
theorem none_11 (R : Nat → Nat → Bool) : ¬ Hist R 59 11 :=
  none (by decide) 1 (fun v hv => match v, hv with
    | 0, _ => dead_11_0
    | 1, _ => dead_11_1
    | v + 2, h => absurd h (by simp)) R

end Ruliology.CellularAutomata.Rule30WhiteInflow
