module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck15
open Rule30FallingTrees TileStacks

theorem ok0100110010110 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, true, true, false] = true := by decide +kernel

theorem ok0100110010111 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, true, true, true] = true := by decide +kernel

theorem ok0100110011 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, true] = true := by decide +kernel

theorem ok01001101 : check form 157 tree
    [false, true, false, false, true, true, false, true] = true := by decide +kernel

theorem ok0100111 : check form 157 tree
    [false, true, false, false, true, true, true] = true := by decide +kernel

theorem ok010100 : check form 157 tree
    [false, true, false, true, false, false] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck15
