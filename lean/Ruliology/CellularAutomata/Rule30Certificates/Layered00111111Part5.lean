module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data

/-!
# Layered strip certificate check part 5 for `00111111`

Kernel-checks 17 balanced subtrees (3223 leaves) of `c8_root`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c8_sub_4_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 114 c8_sub_4 = true := by decide +kernel
theorem c8_sub_6_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 1394 c8_sub_6 = true := by decide +kernel
theorem c8_sub_9_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 17 40306 c8_sub_9 = true := by decide +kernel
theorem c8_sub_17_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 3954 c8_sub_17 = true := by decide +kernel
theorem c8_sub_18_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 242 c8_sub_18 = true := by decide +kernel
theorem c8_sub_32_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 94 c8_sub_32 = true := by decide +kernel
theorem c8_sub_33_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1118 c8_sub_33 = true := by decide +kernel
theorem c8_sub_38_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 222 c8_sub_38 = true := by decide +kernel
theorem c8_sub_53_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 8 65 c8_sub_53 = true := by decide +kernel
theorem c8_sub_60_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 6 33 c8_sub_60 = true := by decide +kernel
theorem c8_sub_61_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 5 17 c8_sub_61 = true := by decide +kernel
theorem c8_sub_68_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 3 5 c8_sub_68 = true := by decide +kernel
theorem c8_sub_71_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 8 15 c8_sub_71 = true := by decide +kernel
theorem c8_sub_80_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1231 c8_sub_80 = true := by decide +kernel
theorem c8_sub_81_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 719 c8_sub_81 = true := by decide +kernel
theorem c8_sub_84_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 6 47 c8_sub_84 = true := by decide +kernel
theorem c8_sub_93_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 7 127 c8_sub_93 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
