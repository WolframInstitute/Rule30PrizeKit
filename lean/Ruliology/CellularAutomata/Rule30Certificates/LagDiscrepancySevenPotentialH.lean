module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part H

Kernel checks `check3584` to `check3968`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialH

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check3584 (i : Fin 128) : tableCheck (3584+i.val)=true := by
  revert i
  decide +kernel

theorem check3712 (i : Fin 128) : tableCheck (3712+i.val)=true := by
  revert i
  decide +kernel

theorem check3840 (i : Fin 128) : tableCheck (3840+i.val)=true := by
  revert i
  decide +kernel

theorem check3968 (i : Fin 128) : tableCheck (3968+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialH
