module

public import Ruliology.CellularAutomata.Rule30WhiteGapBridge
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap15
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap17
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap18
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap19
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap20
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap22
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap23
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap24
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap25
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap27
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap30
public import Ruliology.CellularAutomata.ZeroEntropyLight.Gap31

/-!
Author: Jamie McGhee
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30ZeroEntropyGaps15To31

open Rule30Diagonals
open Rule30LeftReset
def zeroEntropyGaps15To31 : List Nat := [15, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 31]

/-- Combined exclusion of zero-entropy gaps g in [15, 17, 18, 19, 20, 22, 23, 24, 25, 27, 30, 31]. -/
theorem no_zero_entropy_gaps_15_31_evWhite
    (j g : Nat) (hg : g ∈ zeroEntropyGaps15To31)
    (hj : EvWhite (D j)) (hjg : EvWhite (D (j + g))) : False := by
  simp only [zeroEntropyGaps15To31, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rule30ZeroEntropyLight.Gap15.no_gap_15_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap17.no_gap_17_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap18.no_gap_18_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap19.no_gap_19_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap20.no_gap_20_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap22.no_gap_22_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap23.no_gap_23_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap24.no_gap_24_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap25.no_gap_25_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap27.no_gap_27_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap30.no_gap_30_evWhite j hj hjg
  · exact Rule30ZeroEntropyLight.Gap31.no_gap_31_evWhite j hj hjg

end Rule30ZeroEntropyGaps15To31
end Ruliology.CellularAutomata
