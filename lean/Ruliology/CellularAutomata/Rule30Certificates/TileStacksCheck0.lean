module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck0
open Rule30FallingTrees TileStacks

theorem ok000000 : check form 157 tree
    [false, false, false, false, false, false] = true := by decide +kernel

theorem ok000001 : check form 157 tree
    [false, false, false, false, false, true] = true := by decide +kernel

theorem ok000010 : check form 157 tree
    [false, false, false, false, true, false] = true := by decide +kernel

theorem ok000011 : check form 157 tree
    [false, false, false, false, true, true] = true := by decide +kernel

theorem ok000100 : check form 157 tree
    [false, false, false, true, false, false] = true := by decide +kernel

theorem ok000101 : check form 157 tree
    [false, false, false, true, false, true] = true := by decide +kernel

theorem ok000110 : check form 157 tree
    [false, false, false, true, true, false] = true := by decide +kernel

theorem ok000111 : check form 157 tree
    [false, false, false, true, true, true] = true := by decide +kernel

theorem ok001000 : check form 157 tree
    [false, false, true, false, false, false] = true := by decide +kernel

theorem ok001001 : check form 157 tree
    [false, false, true, false, false, true] = true := by decide +kernel

theorem ok001010 : check form 157 tree
    [false, false, true, false, true, false] = true := by decide +kernel

theorem ok001011 : check form 157 tree
    [false, false, true, false, true, true] = true := by decide +kernel

theorem ok001100 : check form 157 tree
    [false, false, true, true, false, false] = true := by decide +kernel

theorem ok001101 : check form 157 tree
    [false, false, true, true, false, true] = true := by decide +kernel

theorem ok001110 : check form 157 tree
    [false, false, true, true, true, false] = true := by decide +kernel

theorem ok001111 : check form 157 tree
    [false, false, true, true, true, true] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck0
