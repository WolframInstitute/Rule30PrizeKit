module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 13 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_24 : allRange stateChecked 1536 64 = true := by decide +kernel
theorem checked_chunk_25 : allRange stateChecked 1600 64 = true := by decide +kernel
theorem steps_chunk_12 : allRange stateStepBoth 1536 128 = true := by decide +kernel
theorem term_chunk_12 : allRange termPotOk 1536 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
