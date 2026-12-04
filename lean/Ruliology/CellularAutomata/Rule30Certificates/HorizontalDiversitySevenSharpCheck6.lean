module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 7 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_12 : allRange stateChecked 768 64 = true := by decide +kernel
theorem checked_chunk_13 : allRange stateChecked 832 64 = true := by decide +kernel
theorem steps_chunk_6 : allRange stateStepBoth 768 128 = true := by decide +kernel
theorem term_chunk_6 : allRange termPotOk 768 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
