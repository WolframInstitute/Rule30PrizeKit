module

public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

/-! # Rule 30 7-cell hybrid strip certificate verification page 1 -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P1
open Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

theorem page_ok : allRangeAux 10 1024 checkR65State = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P1
