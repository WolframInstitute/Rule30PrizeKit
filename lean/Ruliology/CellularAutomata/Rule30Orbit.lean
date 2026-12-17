module

public import Ruliology.CellularAutomata.Rule30Orbit.Corners
public import Ruliology.CellularAutomata.Rule30Orbit.Drift
public import Ruliology.CellularAutomata.Rule30Orbit.Forcing
public import Ruliology.CellularAutomata.Rule30Orbit.Forks
public import Ruliology.CellularAutomata.Rule30Orbit.FreeRows
public import Ruliology.CellularAutomata.Rule30Orbit.Gate
public import Ruliology.CellularAutomata.Rule30Orbit.Grid
public import Ruliology.CellularAutomata.Rule30Orbit.LagBlocks
public import Ruliology.CellularAutomata.Rule30Orbit.Lags
public import Ruliology.CellularAutomata.Rule30Orbit.Masks
public import Ruliology.CellularAutomata.Rule30Orbit.MirrorRanks
public import Ruliology.CellularAutomata.Rule30Orbit.Observations
public import Ruliology.CellularAutomata.Rule30Orbit.Perturbation
public import Ruliology.CellularAutomata.Rule30Orbit.Pulse
public import Ruliology.CellularAutomata.Rule30Orbit.Repetition
public import Ruliology.CellularAutomata.Rule30Orbit.Retreat
public import Ruliology.CellularAutomata.Rule30Orbit.Returns
public import Ruliology.CellularAutomata.Rule30Orbit.Seams
public import Ruliology.CellularAutomata.Rule30Orbit.Slide
public import Ruliology.CellularAutomata.Rule30Orbit.Slopes

/-!
# Comparisons along the single-cell Rule 30 orbit

The main all-period test is `ForkWindow.quick`. A common radius-k box with
three suitably spaced first western disagreements forces `k + 3 ≤ T + h`
for any period h > 0 starting at T. The proof combines deterministic center
prediction with the time needed for the eastern neighbor to change.
`ForkSupply.supply` gives repeated disagreements under periodicity, with
no upper bound on the second splitting time. The hypothesis needed for
`ForkWindow.solution` is open.

See the companion guide in `lean/Rule30Orbit.md` for the independent
mirror, coding, complexity and growth results and for replay instructions.
-/

@[expose] public section
