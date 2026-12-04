module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellH
public import Ruliology.CellularAutomata.Rule30PeriodTwoPackedCube

/-!
# Prefix-family trap entries, part H

For each pair `(p, t)` of `tableH`: every right half whose cells `1..min 1147 (16 + t)` are white
except cell `p`, whatever its later cells, has its window in `Rule30GateTrap.trap` at tick `t`
(packed ternary light cone, `Rule30PeriodTwoPackedCube.cubeOK`).
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodTwoSingleCellCheck

open Rule30PeriodTwoPackedCube

theorem tableH_cube : tableH.all (fun e => cubeOK 16 [Rule30GateTrap.trapCodes] 0
    (min 1147 (16 + e.2)) (2 ^ (e.1 - 1)) e.2) = true := by decide +kernel

end Rule30PeriodTwoSingleCellCheck
end Ruliology.CellularAutomata
