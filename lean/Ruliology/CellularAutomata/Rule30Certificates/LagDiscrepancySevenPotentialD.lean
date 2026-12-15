module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part D

Kernel checks `check1536` to `check1920`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialD

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check1536 (i : Fin 128) : tableCheck (1536+i.val)=true := by
  revert i
  decide +kernel

theorem check1664 (i : Fin 128) : tableCheck (1664+i.val)=true := by
  revert i
  decide +kernel

theorem check1792 (i : Fin 128) : tableCheck (1792+i.val)=true := by
  revert i
  decide +kernel

theorem check1920 (i : Fin 128) : tableCheck (1920+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialD
