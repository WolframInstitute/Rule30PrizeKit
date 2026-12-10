module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data

/-!
# Layered strip certificate check part 3 for `00111111`

Kernel-checks 15 balanced subtrees (3223 leaves) of `c8_root`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c8_sub_0_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 2 0 c8_sub_0 = true := by decide +kernel
theorem c8_sub_1_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 5 2 c8_sub_1 = true := by decide +kernel
theorem c8_sub_5_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 370 c8_sub_5 = true := by decide +kernel
theorem c8_sub_14_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 13 1906 c8_sub_14 = true := by decide +kernel
theorem c8_sub_22_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 498 c8_sub_22 = true := by decide +kernel
theorem c8_sub_31_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 414 c8_sub_31 = true := by decide +kernel
theorem c8_sub_41_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 990 c8_sub_41 = true := by decide +kernel
theorem c8_sub_47_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 14 11070 c8_sub_47 = true := by decide +kernel
theorem c8_sub_58_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1729 c8_sub_58 = true := by decide +kernel
theorem c8_sub_65_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 409 c8_sub_65 = true := by decide +kernel
theorem c8_sub_74_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 13 4495 c8_sub_74 = true := by decide +kernel
theorem c8_sub_76_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1423 c8_sub_76 = true := by decide +kernel
theorem c8_sub_87_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 575 c8_sub_87 = true := by decide +kernel
theorem c8_sub_89_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1599 c8_sub_89 = true := by decide +kernel
theorem c8_sub_91_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 191 c8_sub_91 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
