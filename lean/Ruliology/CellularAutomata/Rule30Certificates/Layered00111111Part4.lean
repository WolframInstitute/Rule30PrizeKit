module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data

/-!
# Layered strip certificate check part 4 for `00111111`

Kernel-checks 16 balanced subtrees (3223 leaves) of `c8_root`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c8_sub_8_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 16 7538 c8_sub_8 = true := by decide +kernel
theorem c8_sub_11_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 15 23922 c8_sub_11 = true := by decide +kernel
theorem c8_sub_13_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 882 c8_sub_13 = true := by decide +kernel
theorem c8_sub_15_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 14 6002 c8_sub_15 = true := by decide +kernel
theorem c8_sub_19_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 754 c8_sub_19 = true := by decide +kernel
theorem c8_sub_27_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 5 14 c8_sub_27 = true := by decide +kernel
theorem c8_sub_29_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 158 c8_sub_29 = true := by decide +kernel
theorem c8_sub_34_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 606 c8_sub_34 = true := by decide +kernel
theorem c8_sub_42_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 62 c8_sub_42 = true := by decide +kernel
theorem c8_sub_44_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 830 c8_sub_44 = true := by decide +kernel
theorem c8_sub_50_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 8 190 c8_sub_50 = true := by decide +kernel
theorem c8_sub_54_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 193 c8_sub_54 = true := by decide +kernel
theorem c8_sub_59_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 449 c8_sub_59 = true := by decide +kernel
theorem c8_sub_72_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 143 c8_sub_72 = true := by decide +kernel
theorem c8_sub_79_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 207 c8_sub_79 = true := by decide +kernel
theorem c8_sub_88_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 2623 c8_sub_88 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
