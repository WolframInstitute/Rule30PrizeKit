module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck3
open Rule30FallingTrees TileStacks

theorem ok0100110001011 : check form 157 tree
    [false, true, false, false, true, true, false, false, false, true, false, true, true] = true := by decide +kernel

theorem ok01001100011 : check form 157 tree
    [false, true, false, false, true, true, false, false, false, true, true] = true := by decide +kernel

theorem ok01001100100000 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, false, false,
    false] = true := by decide +kernel

theorem ok01001100100001 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, false, false,
    true] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck3
