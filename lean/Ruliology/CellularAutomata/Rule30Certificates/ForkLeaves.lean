module

public import Ruliology.CellularAutomata.Rule30Certificates.ForkTree

/-!
Every leaf of `ForkTree` with a free rank is in the group of that rank.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.ForkLeaves
open Rule30StripTrees Rule30TwinPaths ForkTree

theorem white_leaves : leaves form (inGroup free groups 0) (bounds.length + 1) white 0 0 = true := by decide +kernel

theorem black_leaves : leaves form (inGroup free groups 1) (bounds.length + 1) black 0 0 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.ForkLeaves
