module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 20 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_38 : allRange stateChecked 2432 64 = true := by decide +kernel
theorem checked_chunk_39 : allRange stateChecked 2496 64 = true := by decide +kernel
theorem steps_chunk_19 : allRange stateStepBoth 2432 128 = true := by decide +kernel
theorem term_chunk_19 : allRange termPotOk 2432 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
