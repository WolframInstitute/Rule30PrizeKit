module

public import Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables

/-!
# Island rank table, part C

Kernel checks `test32` to `test44`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsC

open Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenTables.Islands

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem test32 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (32+i.val) y.val → row 3 (32+i.val) y.val b) ∧
    (valid 4 (32+i.val) y.val → row 4 (32+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test36 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (36+i.val) y.val → row 3 (36+i.val) y.val b) ∧
    (valid 4 (36+i.val) y.val → row 4 (36+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test40 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (40+i.val) y.val → row 3 (40+i.val) y.val b) ∧
    (valid 4 (40+i.val) y.val → row 4 (40+i.val) y.val b) := by
  revert i y b
  decide +kernel

theorem test44 (i : Fin 4) (y : Fin 64) (b : Bool) :
    (valid 3 (44+i.val) y.val → row 3 (44+i.val) y.val b) ∧
    (valid 4 (44+i.val) y.val → row 4 (44+i.val) y.val b) := by
  revert i y b
  decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LagDiscrepancySevenIslandsC
