module

public import Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

/-! # Rule 30 7-cell hybrid strip certificate verification page 2 -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P2
open Ruliology.CellularAutomata.Rule30TwoColumnEntropy (allPow2)
open Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65

theorem page_ok : allPow2 checkR65State 10 2048 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.EntropyRecordsR65P2
