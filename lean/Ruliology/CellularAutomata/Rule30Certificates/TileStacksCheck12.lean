module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck12
open Rule30FallingTrees TileStacks

theorem ok010011001001100100110010111 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, true, false, true, true, true] = true := by decide +kernel

theorem ok010011001001100100110011 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, true, true] = true := by decide +kernel

theorem ok0100110010011001001101 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, true] = true := by decide +kernel

theorem ok010011001001100100111 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, true] = true := by decide +kernel

theorem ok0100110010011001010 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, true, false] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck12
