module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacks

/-!
Check of some strips of `TileStacks`, replayed by the kernel.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck10
open Rule30FallingTrees TileStacks

theorem ok010011001001100100110001011 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, false, true, false, true, true] = true := by decide +kernel

theorem ok0100110010011001001100011 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, false, true, true] = true := by decide +kernel

theorem ok0100110010011001001100100000 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, true, false, false, false, false,
    false] = true := by decide +kernel

theorem ok01001100100110010011001000010 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, true, false, false, false, false, true,
    false] = true := by decide +kernel

theorem ok01001100100110010011001000011 : check form 157 tree
    [false, true, false, false, true, true, false, false, true, false, false, true, true, false,
    false, true, false, false, true, true, false, false, true, false, false, false, false, true,
    true] = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck10
