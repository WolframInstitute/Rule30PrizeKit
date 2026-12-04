module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellC
public import Ruliology.CellularAutomata.Rule30PeriodTwoPackedCube

/-!
# Prefix-family trap entries, part C

For each pair `(p, t)` of `tableC`: every right half whose cells `1..min 1147 (16 + t)` are white
except cell `p`, whatever its later cells, has its window in `Rule30GateTrap.trap` at tick `t`
(packed ternary light cone, `Rule30PeriodTwoPackedCube.cubeOK`).
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodTwoSingleCellCheck

open Rule30PeriodTwoPackedCube

theorem tableC_cube : tableC.all (fun e => cubeOK 16 [Rule30GateTrap.trapCodes] 0
    (min 1147 (16 + e.2)) (2 ^ (e.1 - 1)) e.2) = true := by decide +kernel

end Rule30PeriodTwoSingleCellCheck
end Ruliology.CellularAutomata
