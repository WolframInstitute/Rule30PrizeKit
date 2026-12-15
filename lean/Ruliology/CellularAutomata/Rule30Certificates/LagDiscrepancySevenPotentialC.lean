module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part C

Kernel checks `check1024` to `check1408`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialC

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check1024 (i : Fin 128) : tableCheck (1024+i.val)=true := by
  revert i
  decide +kernel

theorem check1152 (i : Fin 128) : tableCheck (1152+i.val)=true := by
  revert i
  decide +kernel

theorem check1280 (i : Fin 128) : tableCheck (1280+i.val)=true := by
  revert i
  decide +kernel

theorem check1408 (i : Fin 128) : tableCheck (1408+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialC
