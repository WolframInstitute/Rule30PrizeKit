module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySixBase

/-! Six-cell kernel potential checks (part 10). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix

theorem checked_chunk_18 : allRange stateChecked 2304 128 = true := by decide +kernel
theorem checked_chunk_19 : allRange stateChecked 2432 124 = true := by decide +kernel
theorem steps_chunk_9 : allRange stateStepBoth 2304 252 = true := by decide +kernel
theorem term_chunk_9 : allRange termPotOk 2304 252 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix
