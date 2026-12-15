module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part B

Kernel checks `check0512` to `check0896`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialB

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check0512 (i : Fin 128) : tableCheck (512+i.val)=true := by
  revert i
  decide +kernel

theorem check0640 (i : Fin 128) : tableCheck (640+i.val)=true := by
  revert i
  decide +kernel

theorem check0768 (i : Fin 128) : tableCheck (768+i.val)=true := by
  revert i
  decide +kernel

theorem check0896 (i : Fin 128) : tableCheck (896+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialB
