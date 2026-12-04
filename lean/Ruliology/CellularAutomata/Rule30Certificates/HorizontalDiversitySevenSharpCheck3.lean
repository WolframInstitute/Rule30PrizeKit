module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 4 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_6 : allRange stateChecked 384 64 = true := by decide +kernel
theorem checked_chunk_7 : allRange stateChecked 448 64 = true := by decide +kernel
theorem steps_chunk_3 : allRange stateStepBoth 384 128 = true := by decide +kernel
theorem term_chunk_3 : allRange termPotOk 384 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
