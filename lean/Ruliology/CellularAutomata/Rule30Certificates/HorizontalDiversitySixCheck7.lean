module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySixBase

/-! Six-cell kernel potential checks (part 8). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix

theorem checked_chunk_14 : allRange stateChecked 1792 128 = true := by decide +kernel
theorem checked_chunk_15 : allRange stateChecked 1920 128 = true := by decide +kernel
theorem steps_chunk_7 : allRange stateStepBoth 1792 256 = true := by decide +kernel
theorem term_chunk_7 : allRange termPotOk 1792 256 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix
