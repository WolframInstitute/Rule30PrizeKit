module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenBase

/-! Seven-cell kernel potential and transition checks (part 10 of 10). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven

theorem checked_chunk_18 : allRange stateChecked 2304 128 = true := by decide +kernel
theorem checked_chunk_19 : allRange stateChecked 2432 122 = true := by decide +kernel
theorem steps_chunk_9 : allRange stateStepBoth 2304 250 = true := by decide +kernel
theorem term_chunk_9 : allRange termPotOk 2304 250 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven
