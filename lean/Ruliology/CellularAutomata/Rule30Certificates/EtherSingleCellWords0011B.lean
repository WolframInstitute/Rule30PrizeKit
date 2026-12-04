module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0011`, part B

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0011^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0011_1_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 1)) 1 (3 + 0) 8 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_1_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 1)) 1 (3 + 1) 8 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_1_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 1)) 0 (0 + 2) 9 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_1_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 1)) 0 (0 + 3) 9 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_2_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 2)) 0 (0 + 0) 8 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_2_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 2)) 1 (3 + 1) 336 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_2_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 2)) 0 (0 + 2) 8 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_2_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 2)) 0 (0 + 3) 8 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_5_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 5)) 4 (0 + 0) 8 :=
  famW_sound (k := 5) (by decide +kernel)

theorem c0011_5_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 5)) 1 (3 + 1) 24 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_5_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 5)) 1 (3 + 2) 272 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_5_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 5)) 0 (0 + 3) 19 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_7_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 7)) 1 (3 + 0) 36 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_7_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 7)) 1 (3 + 1) 30 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_7_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 7)) 0 (0 + 2) 22 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_7_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 7)) 0 (0 + 3) 21 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_19_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 19)) 1 (3 + 0) 133 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_19_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 19)) 1 (3 + 1) 405 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_19_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 19)) 0 (0 + 2) 296 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_19_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 19)) 1 (3 + 3) 16 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_22_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 22)) 1 (3 + 0) 63 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_22_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 22)) 0 (0 + 1) 19 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_22_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 22)) 0 (0 + 2) 10 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_22_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 22)) 1 (3 + 3) 17 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_23_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 23)) 0 (0 + 0) 19 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_23_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 23)) 0 (0 + 1) 11 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_23_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 23)) 0 (0 + 2) 11 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_23_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 23)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_24_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 24)) 0 (0 + 0) 12 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_24_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 24)) 0 (0 + 1) 19 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_24_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 24)) 0 (0 + 2) 16 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_24_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 24)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_25_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 25)) 0 (0 + 0) 13 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_25_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 25)) 0 (0 + 1) 17 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_25_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 25)) 0 (0 + 2) 10 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_25_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 25)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_26_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 26)) 0 (0 + 0) 18 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_26_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 26)) 0 (0 + 1) 11 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_26_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 26)) 0 (0 + 2) 10 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_26_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 26)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_27_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 27)) 0 (0 + 0) 12 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_27_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 27)) 0 (0 + 1) 11 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_27_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 27)) 0 (0 + 2) 10 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_27_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 27)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
