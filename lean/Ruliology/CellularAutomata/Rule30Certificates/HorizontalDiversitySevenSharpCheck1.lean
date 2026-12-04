module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 2 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_2 : allRange stateChecked 128 64 = true := by decide +kernel
theorem checked_chunk_3 : allRange stateChecked 192 64 = true := by decide +kernel
theorem steps_chunk_1 : allRange stateStepBoth 128 128 = true := by decide +kernel
theorem term_chunk_1 : allRange termPotOk 128 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
