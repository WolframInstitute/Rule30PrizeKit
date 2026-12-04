module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 10 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_18 : allRange stateChecked 1152 64 = true := by decide +kernel
theorem checked_chunk_19 : allRange stateChecked 1216 64 = true := by decide +kernel
theorem steps_chunk_9 : allRange stateStepBoth 1152 128 = true := by decide +kernel
theorem term_chunk_9 : allRange termPotOk 1152 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
