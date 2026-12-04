module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 15 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_28 : allRange stateChecked 1792 64 = true := by decide +kernel
theorem checked_chunk_29 : allRange stateChecked 1856 64 = true := by decide +kernel
theorem steps_chunk_14 : allRange stateStepBoth 1792 128 = true := by decide +kernel
theorem term_chunk_14 : allRange termPotOk 1792 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
