module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck2
open Rule30FallingTrees TileStacks

theorem ok0100110001000 : check form 157 tree
    [false, true, false, false, true, true, false, false, false, true, false, false, false] = true := by decide +kernel

theorem ok0100110001001 : check form 157 tree
    [false, true, false, false, true, true, false, false, false, true, false, false, true] = true := by decide +kernel

theorem ok01001100010100 : check form 157 tree
    [false, true, false, false, true, true, false, false, false, true, false, true, false,
    false] = true := by decide +kernel

theorem ok01001100010101 : check form 157 tree
    [false, true, false, false, true, true, false, false, false, true, false, true, false, true] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck2
