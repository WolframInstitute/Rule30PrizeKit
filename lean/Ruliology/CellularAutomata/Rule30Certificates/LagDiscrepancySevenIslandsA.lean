module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Island rank table, part A

Kernel checks `test0` to `test12`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsA

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Islands

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem test0 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (0+i.val) y.val → row 3 (0+i.val) y.val b) ∧
    (valid 4 (0+i.val) y.val → row 4 (0+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test4 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (4+i.val) y.val → row 3 (4+i.val) y.val b) ∧
    (valid 4 (4+i.val) y.val → row 4 (4+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test8 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (8+i.val) y.val → row 3 (8+i.val) y.val b) ∧
    (valid 4 (8+i.val) y.val → row 4 (8+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test12 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (12+i.val) y.val → row 3 (12+i.val) y.val b) ∧
    (valid 4 (12+i.val) y.val → row 4 (12+i.val) y.val b) := by
  revert i y b
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsA
