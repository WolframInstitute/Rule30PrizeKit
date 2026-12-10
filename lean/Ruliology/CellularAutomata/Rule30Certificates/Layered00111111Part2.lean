module

public import Ruliology.CellularAutomata.Rule30Certificates.Layered00111111Data

/-!
# Layered strip certificate check part 2 for `00111111`

Kernel-checks 16 balanced subtrees (3223 leaves) of `c8_root`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LayeredStripExclusions

open Ruliology.CellularAutomata.Rule30LayeredStripCertificates

theorem c8_sub_2_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 6 18 c8_sub_2 = true := by decide +kernel
theorem c8_sub_7_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 13 3442 c8_sub_7 = true := by decide +kernel
theorem c8_sub_10_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 17 105842 c8_sub_10 = true := by decide +kernel
theorem c8_sub_20_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 1778 c8_sub_20 = true := by decide +kernel
theorem c8_sub_21_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 3826 c8_sub_21 = true := by decide +kernel
theorem c8_sub_23_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 11 1010 c8_sub_23 = true := by decide +kernel
theorem c8_sub_28_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 8 30 c8_sub_28 = true := by decide +kernel
theorem c8_sub_35_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 12 2654 c8_sub_35 = true := by decide +kernel
theorem c8_sub_37_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 350 c8_sub_37 = true := by decide +kernel
theorem c8_sub_46_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 15 19262 c8_sub_46 = true := by decide +kernel
theorem c8_sub_51_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 7 126 c8_sub_51 = true := by decide +kernel
theorem c8_sub_69_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 3 3 c8_sub_69 = true := by decide +kernel
theorem c8_sub_77_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 10 911 c8_sub_77 = true := by decide +kernel
theorem c8_sub_85_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 6 31 c8_sub_85 = true := by decide +kernel
theorem c8_sub_90_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 319 c8_sub_90 = true := by decide +kernel
theorem c8_sub_92_ok : checkSub c8_word c8_bmAt c8_nbmAt c8_ptable c8_root 9 447 c8_sub_92 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30LayeredStripExclusions
