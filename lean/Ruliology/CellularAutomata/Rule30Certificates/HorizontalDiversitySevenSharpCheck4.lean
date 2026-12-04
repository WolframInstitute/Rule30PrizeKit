module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 5 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_8 : allRange stateChecked 512 64 = true := by decide +kernel
theorem checked_chunk_9 : allRange stateChecked 576 64 = true := by decide +kernel
theorem steps_chunk_4 : allRange stateStepBoth 512 128 = true := by decide +kernel
theorem term_chunk_4 : allRange termPotOk 512 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
