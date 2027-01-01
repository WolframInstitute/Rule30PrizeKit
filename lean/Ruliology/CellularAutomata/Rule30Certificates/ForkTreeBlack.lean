module

public import Ruliology.CellularAutomata.Rule30Certificates.ForkTree

/-!
The check of the strip tree of `ForkTree` at black ticks.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.ForkTreeBlack
open Rule30StripTrees Rule30TwinPaths ForkTree

theorem black_false_false : quarter form bounds 0 free true black white false false = true := by decide +kernel

theorem black_false_true : quarter form bounds 0 free true black white false true = true := by decide +kernel

theorem black_true_false : quarter form bounds 0 free true black white true false = true := by decide +kernel

theorem black_true_true : quarter form bounds 0 free true black white true true = true := by decide +kernel

theorem black_ok : tick form bounds 717 0 free true black white = true :=
  tick_of_quarters (by decide +kernel) fun near b => by
    cases near <;> cases b
    · exact black_false_false
    · exact black_false_true
    · exact black_true_false
    · exact black_true_true

end Ruliology.CellularAutomata.Rule30Certificates.ForkTreeBlack
