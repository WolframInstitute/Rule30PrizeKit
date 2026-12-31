module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck16
open Rule30FallingTrees TileStacks

theorem ok010101 : check form 157 tree
    [false, true, false, true, false, true] = true := by decide +kernel

theorem ok010110 : check form 157 tree
    [false, true, false, true, true, false] = true := by decide +kernel

theorem ok010111 : check form 157 tree
    [false, true, false, true, true, true] = true := by decide +kernel

theorem ok011000 : check form 157 tree
    [false, true, true, false, false, false] = true := by decide +kernel

theorem ok011001 : check form 157 tree
    [false, true, true, false, false, true] = true := by decide +kernel

theorem ok011010 : check form 157 tree
    [false, true, true, false, true, false] = true := by decide +kernel

theorem ok011011 : check form 157 tree
    [false, true, true, false, true, true] = true := by decide +kernel

theorem ok011100 : check form 157 tree
    [false, true, true, true, false, false] = true := by decide +kernel

theorem ok011101 : check form 157 tree
    [false, true, true, true, false, true] = true := by decide +kernel

theorem ok011110 : check form 157 tree
    [false, true, true, true, true, false] = true := by decide +kernel

theorem ok011111 : check form 157 tree
    [false, true, true, true, true, true] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck16
