module

public import Ruliology.CellularAutomata.Rule30BackwardWalk
public import Ruliology.CellularAutomata.Rule30BoundaryFront
public import Ruliology.CellularAutomata.Rule30BwdGaps13To29
public import Ruliology.CellularAutomata.Rule30Gap7Light26To28
public import Ruliology.CellularAutomata.Rule30Gaps9To12
public import Ruliology.CellularAutomata.Rule30LeftSettlingGap7
public import Ruliology.CellularAutomata.Rule30MemoryPointFront
public import Ruliology.CellularAutomata.Rule30PeriodDivisibility
public import Ruliology.CellularAutomata.Rule30RankCert
public import Ruliology.CellularAutomata.Rule30TailWalk
public import Ruliology.CellularAutomata.Rule30WhiteGapBridge
public import Ruliology.CellularAutomata.Rule30ZeroEntropyGaps15To31

/-!
Author: Jamie McGhee

# Rule 30 White-Gap Exclusions (Light PR Umbrella)

Imports all core infrastructure, the memory-point front lemma, the boundary-front theorem `Ferr_eq_Fset`,
the self-contained gap-6/gap-7 settling module, and every light white-gap
exclusion (gaps 9–13, 15, 17–20, 21, 22–28, 29, 30–31; note gap 16 = 2·8 is
covered by the period-16 gap-8 result, which is not part of this submission) proved with `decide +kernel`
and standard axioms only.
-/

@[expose] public section

set_option autoImplicit false
