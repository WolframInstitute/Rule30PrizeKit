module

public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactors

/-! # Width-5 cubic Rule 30 Stage-1 verification page 7 -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP7
set_option Elab.async false

open Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactors

/-- All Stage-1 masks on page 7 pass the SIMD filter and inline survivor checks. -/
theorem page_ok : allStage1Cert stage1Page7Data = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP7
