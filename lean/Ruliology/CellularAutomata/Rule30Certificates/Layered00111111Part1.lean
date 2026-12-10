module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data

/-!
# Layered strip certificate check part 1 for `00111111`

Kernel-checks 15 balanced subtrees (3223 leaves) of `c8_root`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c8_sub_3_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 7 50 c8_sub_3 = true := by decide +kernel
theorem c8_sub_12_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 14 15730 c8_sub_12 = true := by decide +kernel
theorem c8_sub_16_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 14 14194 c8_sub_16 = true := by decide +kernel
theorem c8_sub_25_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 4 10 c8_sub_25 = true := by decide +kernel
theorem c8_sub_43_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 318 c8_sub_43 = true := by decide +kernel
theorem c8_sub_45_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 15 2878 c8_sub_45 = true := by decide +kernel
theorem c8_sub_56_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 705 c8_sub_56 = true := by decide +kernel
theorem c8_sub_57_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 2753 c8_sub_57 = true := by decide +kernel
theorem c8_sub_63_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 8 25 c8_sub_63 = true := by decide +kernel
theorem c8_sub_64_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 153 c8_sub_64 = true := by decide +kernel
theorem c8_sub_67_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 6 57 c8_sub_67 = true := by decide +kernel
theorem c8_sub_73_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 13 399 c8_sub_73 = true := by decide +kernel
theorem c8_sub_75_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 2447 c8_sub_75 = true := by decide +kernel
theorem c8_sub_82_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 463 c8_sub_82 = true := by decide +kernel
theorem c8_sub_83_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 975 c8_sub_83 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
