module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Seven-site potential table, part F

Kernel checks `check2560` to `check2944`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialF

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Potential

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem check2560 (i : Fin 128) : tableCheck (2560+i.val)=true := by
  revert i
  decide +kernel

theorem check2688 (i : Fin 128) : tableCheck (2688+i.val)=true := by
  revert i
  decide +kernel

theorem check2816 (i : Fin 128) : tableCheck (2816+i.val)=true := by
  revert i
  decide +kernel

theorem check2944 (i : Fin 128) : tableCheck (2944+i.val)=true := by
  revert i
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenPotentialF
