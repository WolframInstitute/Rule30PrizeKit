module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Island rank table, part D

Kernel checks `test48` to `test60`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsD

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Islands

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem test48 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (48+i.val) y.val → row 3 (48+i.val) y.val b) ∧
    (valid 4 (48+i.val) y.val → row 4 (48+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test52 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (52+i.val) y.val → row 3 (52+i.val) y.val b) ∧
    (valid 4 (52+i.val) y.val → row 4 (52+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test56 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (56+i.val) y.val → row 3 (56+i.val) y.val b) ∧
    (valid 4 (56+i.val) y.val → row 4 (56+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test60 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (60+i.val) y.val → row 3 (60+i.val) y.val b) ∧
    (valid 4 (60+i.val) y.val → row 4 (60+i.val) y.val b) := by
  revert i y b
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsD
