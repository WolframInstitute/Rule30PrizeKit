module

public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

/-! Kernel check page (second-half singletons 0..511). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS0

open Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

theorem page_ok : allRangeAux 9 0 checkSecondHalf = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS0
