module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 19 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_36 : allRange stateChecked 2304 64 = true := by decide +kernel
theorem checked_chunk_37 : allRange stateChecked 2368 64 = true := by decide +kernel
theorem steps_chunk_18 : allRange stateStepBoth 2304 128 = true := by decide +kernel
theorem term_chunk_18 : allRange termPotOk 2304 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
