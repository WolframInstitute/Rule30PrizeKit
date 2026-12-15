module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part G

Kernel checks `check3072` to `check3456`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialG

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check3072 (i : Fin 128) : tableCheck (3072+i.val)=true := by
  revert i
  decide +kernel

theorem check3200 (i : Fin 128) : tableCheck (3200+i.val)=true := by
  revert i
  decide +kernel

theorem check3328 (i : Fin 128) : tableCheck (3328+i.val)=true := by
  revert i
  decide +kernel

theorem check3456 (i : Fin 128) : tableCheck (3456+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialG
