module

public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

/-! # Rule 30 7-cell hybrid strip certificate verification page 1 -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P1
open Ruliology.CellularAutomata.Rule30TwoColumnEntropy (allPow2)
open Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

theorem page_ok : allPow2 checkR65State 10 1024 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P1
