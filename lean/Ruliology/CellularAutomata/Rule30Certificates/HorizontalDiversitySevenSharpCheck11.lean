module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 12 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_22 : allRange stateChecked 1408 64 = true := by decide +kernel
theorem checked_chunk_23 : allRange stateChecked 1472 64 = true := by decide +kernel
theorem steps_chunk_11 : allRange stateStepBoth 1408 128 = true := by decide +kernel
theorem term_chunk_11 : allRange termPotOk 1408 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
