module

public import Ruliology.CellularAutomata.Rule30PeriodFourNearWallFlushing

/-!
# Ten-bit outer-suffix healing certificates for `Rule30PeriodFourTwoBoundarySandwich`

Kernel-checked `475`-tick (`0 → 265 → 370 → 475`) `7168`-lane bit-plane evaluations of
`Rule30PeriodFourNearWallFlushing.checkAlign10BitAllP4` across all six canonical Period-4
alignments `(6, 0)` and `(5, 0)` (`0001`), `(0, 0)`, `(1, 3)` and `(4, 0)` (`0011`), and
`(2, 2)` (`0111`). Each check covers all `7` modulo-7 length residues `67 .. 73` paired with all
`1024` `10`-bit outer suffixes (`43,008` base lanes in total).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFourTwoBoundarySandwich.Certs

set_option Elab.async false

open Rule30PeriodFourNearWallFlushing (checkAlign10BitAllP4)

/-- All `7168` causal lanes (`67 .. 73` × `1024` masks) pass on alignment `(6, 0)` at tick `475`. -/
theorem ten_bit_pass_6_0 : checkAlign10BitAllP4 6 0 = true := by
  decide +kernel

/-- All `7168` causal lanes (`67 .. 73` × `1024` masks) pass on alignment `(5, 0)` at tick `475`. -/
theorem ten_bit_pass_5_0 : checkAlign10BitAllP4 5 0 = true := by
  decide +kernel

/-- All `7168` causal lanes (`67 .. 73` × `1024` masks) pass on alignment `(0, 0)` at tick `475`. -/
theorem ten_bit_pass_0_0 : checkAlign10BitAllP4 0 0 = true := by
  decide +kernel

/-- All `7168` causal lanes (`67 .. 73` × `1024` masks) pass on alignment `(1, 3)` at tick `475`. -/
theorem ten_bit_pass_1_3 : checkAlign10BitAllP4 1 3 = true := by
  decide +kernel

/-- All `7168` causal lanes (`67 .. 73` × `1024` masks) pass on alignment `(4, 0)` at tick `475`. -/
theorem ten_bit_pass_4_0 : checkAlign10BitAllP4 4 0 = true := by
  decide +kernel

/-- All `7168` causal lanes (`67 .. 73` × `1024` masks) pass on alignment `(2, 2)` at tick `475`. -/
theorem ten_bit_pass_2_2 : checkAlign10BitAllP4 2 2 = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30PeriodFourTwoBoundarySandwich.Certs
