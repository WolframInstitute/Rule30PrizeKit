module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 8 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_14 : allRange stateChecked 896 64 = true := by decide +kernel
theorem checked_chunk_15 : allRange stateChecked 960 64 = true := by decide +kernel
theorem steps_chunk_7 : allRange stateStepBoth 896 128 = true := by decide +kernel
theorem term_chunk_7 : allRange termPotOk 896 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
