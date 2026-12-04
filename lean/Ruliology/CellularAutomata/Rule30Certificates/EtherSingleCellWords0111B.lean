module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0111`, part B

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0111^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0111_2_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 2)) 2 (2 + 0) 6 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_2_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 2)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_2_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 2)) 2 (2 + 2) 6 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_2_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 2)) 2 (2 + 3) 6 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_4_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 4)) 2 (2 + 0) 30 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_4_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 4)) 2 (2 + 1) 131 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_4_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 4)) 2 (2 + 2) 4 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_4_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 4)) 2 (2 + 3) 28 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_8_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 8)) 2 (2 + 0) 19 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_8_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 8)) 2 (2 + 1) 26 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_8_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 8)) 2 (2 + 2) 33 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_8_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 8)) 2 (2 + 3) 20 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_11_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 11)) 2 (2 + 0) 18 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_11_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 11)) 2 (2 + 1) 15 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_11_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 11)) 2 (2 + 2) 54 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_11_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 11)) 2 (2 + 3) 70 :=
  famW_sound (k := 7) (by decide +kernel)

theorem c0111_12_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 12)) 2 (2 + 0) 51 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_12_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 12)) 2 (2 + 1) 153 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_12_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 12)) 2 (2 + 2) 98 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_12_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 12)) 2 (2 + 3) 17 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_13_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 13)) 2 (2 + 0) 60 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_13_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 13)) 2 (2 + 1) 182 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_13_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 13)) 2 (2 + 2) 94 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_13_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 13)) 2 (2 + 3) 69 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_15_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 15)) 2 (2 + 0) 7 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_15_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 15)) 2 (2 + 1) 69 :=
  famW_sound (k := 7) (by decide +kernel)

theorem c0111_15_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 15)) 2 (2 + 2) 90 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_15_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 15)) 2 (2 + 3) 25 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_16_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 16)) 2 (2 + 0) 215 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_16_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 16)) 2 (2 + 1) 154 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_16_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 16)) 2 (2 + 2) 73 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_16_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 16)) 2 (2 + 3) 97 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_18_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 18)) 2 (2 + 0) 16 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_18_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 18)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_18_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 18)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_18_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 18)) 2 (2 + 3) 83 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_20_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 20)) 2 (2 + 0) 86 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_20_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 20)) 2 (2 + 1) 17 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_20_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 20)) 2 (2 + 2) 14 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_20_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 20)) 2 (2 + 3) 17 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_21_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 21)) 2 (2 + 0) 17 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_21_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 21)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_21_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 21)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_21_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 21)) 2 (2 + 3) 35 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_22_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 22)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_22_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 22)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_22_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 22)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_22_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 22)) 2 (2 + 3) 16 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_25_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 25)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_25_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 25)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_25_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 25)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_25_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 25)) 2 (2 + 3) 15 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_26_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 26)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_26_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 26)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_26_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 26)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_26_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 26)) 2 (2 + 3) 15 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_28_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 28)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_28_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 28)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_28_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 28)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_28_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 28)) 2 (2 + 3) 16 :=
  famW_sound (k := 0) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
