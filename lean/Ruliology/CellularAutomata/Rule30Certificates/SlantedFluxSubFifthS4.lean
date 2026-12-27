module

public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

/-! Kernel check page (second-half pairs 1536..1583). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS4

open Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

theorem page_ok : allRangeAux 6 1536 checkSecondHalf = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS4
