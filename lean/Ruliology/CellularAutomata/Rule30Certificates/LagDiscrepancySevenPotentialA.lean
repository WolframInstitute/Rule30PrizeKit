module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part A

Kernel checks `check0000` to `check0384`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialA

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check0000 (i : Fin 128) : tableCheck (0+i.val)=true := by
  revert i
  decide +kernel

theorem check0128 (i : Fin 128) : tableCheck (128+i.val)=true := by
  revert i
  decide +kernel

theorem check0256 (i : Fin 128) : tableCheck (256+i.val)=true := by
  revert i
  decide +kernel

theorem check0384 (i : Fin 128) : tableCheck (384+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialA
