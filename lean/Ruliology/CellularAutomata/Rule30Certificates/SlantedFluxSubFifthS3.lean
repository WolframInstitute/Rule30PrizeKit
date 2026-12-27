module

public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

/-! Kernel check page (second-half pairs 1280..1535). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS3

open Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

theorem page_ok : allRangeAux 8 1280 checkSecondHalf = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS3
