module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 11 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_20 : allRange stateChecked 1280 64 = true := by decide +kernel
theorem checked_chunk_21 : allRange stateChecked 1344 64 = true := by decide +kernel
theorem steps_chunk_10 : allRange stateStepBoth 1280 128 = true := by decide +kernel
theorem term_chunk_10 : allRange termPotOk 1280 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
