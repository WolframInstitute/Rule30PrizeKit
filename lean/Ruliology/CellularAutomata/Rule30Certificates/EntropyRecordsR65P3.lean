module

public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

/-! # Rule 30 7-cell hybrid strip certificate verification page 3 -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P3
open Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

theorem page_ok : allRangeAux 10 3072 checkR65State = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P3
