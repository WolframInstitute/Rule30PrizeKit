module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part E

Kernel checks `check2048` to `check2432`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialE

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check2048 (i : Fin 128) : tableCheck (2048+i.val)=true := by
  revert i
  decide +kernel

theorem check2176 (i : Fin 128) : tableCheck (2176+i.val)=true := by
  revert i
  decide +kernel

theorem check2304 (i : Fin 128) : tableCheck (2304+i.val)=true := by
  revert i
  decide +kernel

theorem check2432 (i : Fin 128) : tableCheck (2432+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialE
