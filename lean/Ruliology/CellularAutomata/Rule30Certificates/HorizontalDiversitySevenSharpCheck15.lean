module
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase

/-! Seven-cell kernel potential and transition checks (part 16 of 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp

theorem checked_chunk_30 : allRange stateChecked 1920 64 = true := by decide +kernel
theorem checked_chunk_31 : allRange stateChecked 1984 64 = true := by decide +kernel
theorem steps_chunk_15 : allRange stateStepBoth 1920 128 = true := by decide +kernel
theorem term_chunk_15 : allRange termPotOk 1920 128 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
