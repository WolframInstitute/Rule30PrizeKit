module

public import Ruliology.CellularAutomata.Rule30FallingTrees
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart0
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart1
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart2
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart3
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart4
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart5
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart6
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart7
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart8
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksPart9

/-!
Strip tree for `Rule30PeriodFour0111TileStacks`. Its values are at most `157`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.TileStacks
open Rule30FallingTrees

def form : Form := ⟨10, 22, 8, 111⟩

noncomputable def tree : Nat :=
  (((((((((part9 <<< 360000 ||| part8) <<< 360000 ||| part7) <<< 360000 ||| part6) <<< 360000
  ||| part5) <<< 360000 ||| part4) <<< 360000 ||| part3) <<< 360000 ||| part2) <<< 360000 |||
  part1) <<< 360000 ||| part0)

end Ruliology.CellularAutomata.Rule30Certificates.TileStacks
