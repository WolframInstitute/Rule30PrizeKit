module

public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

/-! Kernel check page (first-half states 512..1023). -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthF1

open Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData

theorem page_ok : allRangeAux 9 512 checkFirstHalfState = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthF1
