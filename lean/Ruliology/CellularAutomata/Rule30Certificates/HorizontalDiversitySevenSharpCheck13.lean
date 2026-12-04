module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 14 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_26 : allRange stateChecked 1664 64 = true := by decide +kernel
theorem checked_chunk_27 : allRange stateChecked 1728 64 = true := by decide +kernel
theorem steps_chunk_13 : allRange stateStepBoth 1664 128 = true := by decide +kernel
theorem term_chunk_13 : allRange termPotOk 1664 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
