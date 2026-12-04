module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySixBase

/-! Six-cell kernel potential checks (part 3). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix

theorem checked_chunk_4 : allRange stateChecked 512 128 = true := by decide +kernel
theorem checked_chunk_5 : allRange stateChecked 640 128 = true := by decide +kernel
theorem steps_chunk_2 : allRange stateStepBoth 512 256 = true := by decide +kernel
theorem term_chunk_2 : allRange termPotOk 512 256 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySix
