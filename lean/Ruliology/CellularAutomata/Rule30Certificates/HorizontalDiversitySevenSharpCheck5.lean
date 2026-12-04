module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 6 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_10 : allRange stateChecked 640 64 = true := by decide +kernel
theorem checked_chunk_11 : allRange stateChecked 704 64 = true := by decide +kernel
theorem steps_chunk_5 : allRange stateStepBoth 640 128 = true := by decide +kernel
theorem term_chunk_5 : allRange termPotOk 640 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
