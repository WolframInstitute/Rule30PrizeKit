module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0111`, part A

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0111^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0111_1_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 1)) 2 (2 + 0) 15 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_1_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 1)) 2 (2 + 1) 7 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_1_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 1)) 2 (2 + 2) 7 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_1_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 1)) 2 (2 + 3) 7 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_3_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 3)) 2 (2 + 0) 43 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_3_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 3)) 2 (2 + 1) 95 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_3_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 3)) 2 (2 + 2) 13 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_3_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 3)) 2 (2 + 3) 296 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_5_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 5)) 2 (2 + 0) 11 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_5_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 5)) 2 (2 + 1) 21 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_5_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 5)) 2 (2 + 2) 54 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_5_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 5)) 2 (2 + 3) 93 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_6_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 6)) 2 (2 + 0) 31 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_6_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 6)) 2 (2 + 1) 53 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_6_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 6)) 2 (2 + 2) 81 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_6_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 6)) 2 (2 + 3) 112 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_7_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 7)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_7_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 7)) 2 (2 + 1) 16 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_7_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 7)) 2 (2 + 2) 8 :=
  famW_sound (k := 7) (by decide +kernel)

theorem c0111_7_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 7)) 2 (2 + 3) 152 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_9_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 9)) 2 (2 + 0) 36 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_9_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 9)) 2 (2 + 1) 59 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_9_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 9)) 2 (2 + 2) 48 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_9_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 9)) 2 (2 + 3) 21 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_10_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 10)) 2 (2 + 0) 62 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_10_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 10)) 2 (2 + 1) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_10_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 10)) 2 (2 + 2) 5 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_10_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 10)) 2 (2 + 3) 36 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_14_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 14)) 2 (2 + 0) 79 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_14_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 14)) 2 (2 + 1) 7 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_14_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 14)) 2 (2 + 2) 7 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_14_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 14)) 2 (2 + 3) 102 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_17_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 17)) 2 (2 + 0) 146 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_17_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 17)) 2 (2 + 1) 139 :=
  famW_sound (k := 7) (by decide +kernel)

theorem c0111_17_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 17)) 2 (2 + 2) 15 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_17_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 17)) 2 (2 + 3) 83 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_19_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 19)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_19_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 19)) 2 (2 + 1) 81 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_19_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 19)) 2 (2 + 2) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_19_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 19)) 2 (2 + 3) 27 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_23_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 23)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_23_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 23)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_23_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 23)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_23_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 23)) 2 (2 + 3) 16 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_24_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 24)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_24_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 24)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_24_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 24)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_24_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 24)) 2 (2 + 3) 16 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_27_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 27)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_27_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 27)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_27_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 27)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_27_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 27)) 2 (2 + 3) 16 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_29_0 :
    InFamily (drv (fun n => wordAt w0111 (n + 0)) (delta 29)) 2 (2 + 0) 9 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_29_1 :
    InFamily (drv (fun n => wordAt w0111 (n + 1)) (delta 29)) 2 (2 + 1) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_29_2 :
    InFamily (drv (fun n => wordAt w0111 (n + 2)) (delta 29)) 2 (2 + 2) 8 :=
  famW_sound (k := 0) (by decide +kernel)

theorem c0111_29_3 :
    InFamily (drv (fun n => wordAt w0111 (n + 3)) (delta 29)) 2 (2 + 3) 16 :=
  famW_sound (k := 0) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
