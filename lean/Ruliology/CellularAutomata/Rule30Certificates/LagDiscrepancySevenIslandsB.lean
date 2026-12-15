module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Island rank table, part B

Kernel checks `test16` to `test28`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsB

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Islands

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem test16 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (16+i.val) y.val → row 3 (16+i.val) y.val b) ∧
    (valid 4 (16+i.val) y.val → row 4 (16+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test20 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (20+i.val) y.val → row 3 (20+i.val) y.val b) ∧
    (valid 4 (20+i.val) y.val → row 4 (20+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test24 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (24+i.val) y.val → row 3 (24+i.val) y.val b) ∧
    (valid 4 (24+i.val) y.val → row 4 (24+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test28 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (28+i.val) y.val → row 3 (28+i.val) y.val b) ∧
    (valid 4 (28+i.val) y.val → row 4 (28+i.val) y.val b) := by
  revert i y b
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsB
