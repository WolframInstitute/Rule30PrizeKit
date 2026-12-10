module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data

/-!
# Layered strip certificate check part 0 for `00111111`

Kernel-checks 15 balanced subtrees (3223 leaves) of `c8_root`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c8_sub_24_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 2034 c8_sub_24 = true := by decide +kernel
theorem c8_sub_26_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 4 6 c8_sub_26 = true := by decide +kernel
theorem c8_sub_30_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 670 c8_sub_30 = true := by decide +kernel
theorem c8_sub_36_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1630 c8_sub_36 = true := by decide +kernel
theorem c8_sub_39_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 478 c8_sub_39 = true := by decide +kernel
theorem c8_sub_40_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1502 c8_sub_40 = true := by decide +kernel
theorem c8_sub_48_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 13 6974 c8_sub_48 = true := by decide +kernel
theorem c8_sub_49_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1854 c8_sub_49 = true := by decide +kernel
theorem c8_sub_52_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 7 1 c8_sub_52 = true := by decide +kernel
theorem c8_sub_55_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1217 c8_sub_55 = true := by decide +kernel
theorem c8_sub_62_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 5 9 c8_sub_62 = true := by decide +kernel
theorem c8_sub_66_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 7 89 c8_sub_66 = true := by decide +kernel
theorem c8_sub_70_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 4 7 c8_sub_70 = true := by decide +kernel
theorem c8_sub_78_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 8 79 c8_sub_78 = true := by decide +kernel
theorem c8_sub_86_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 63 c8_sub_86 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
