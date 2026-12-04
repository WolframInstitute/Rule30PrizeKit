module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 9 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_16 : allRange stateChecked 1024 64 = true := by decide +kernel
theorem checked_chunk_17 : allRange stateChecked 1088 64 = true := by decide +kernel
theorem steps_chunk_8 : allRange stateStepBoth 1024 128 = true := by decide +kernel
theorem term_chunk_8 : allRange termPotOk 1024 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
