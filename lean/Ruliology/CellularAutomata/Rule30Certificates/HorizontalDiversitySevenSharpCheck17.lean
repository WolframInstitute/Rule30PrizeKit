module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 18 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_34 : allRange stateChecked 2176 64 = true := by decide +kernel
theorem checked_chunk_35 : allRange stateChecked 2240 64 = true := by decide +kernel
theorem steps_chunk_17 : allRange stateStepBoth 2176 128 = true := by decide +kernel
theorem term_chunk_17 : allRange termPotOk 2176 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
