module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenBase

/-! Seven-cell kernel potential and transition checks (part 6 of 10). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven

theorem checked_chunk_10 : allRange stateChecked 1280 128 = true := by decide +kernel
theorem checked_chunk_11 : allRange stateChecked 1408 128 = true := by decide +kernel
theorem steps_chunk_5 : allRange stateStepBoth 1280 256 = true := by decide +kernel
theorem term_chunk_5 : allRange termPotOk 1280 256 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven
