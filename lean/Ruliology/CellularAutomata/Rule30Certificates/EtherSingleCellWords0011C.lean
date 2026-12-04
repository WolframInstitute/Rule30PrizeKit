module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0011`, part C

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0011^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0011_4_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 4)) 0 (0 + 0) 13 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_4_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 4)) 0 (0 + 1) 27 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_4_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 4)) 1 (3 + 2) 33 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_4_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 4)) 1 (3 + 3) 334 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_8_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 8)) 1 (3 + 0) 296 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_8_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 8)) 0 (0 + 1) 77 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_8_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 8)) 0 (0 + 2) 78 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_8_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 8)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_10_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 10)) 0 (0 + 0) 22 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_10_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 10)) 0 (0 + 1) 291 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_10_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 10)) 1 (3 + 2) 61 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_10_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 10)) 0 (0 + 3) 337 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_12_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 12)) 1 (3 + 0) 107 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_12_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 12)) 0 (0 + 1) 21 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_12_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 12)) 0 (0 + 2) 230 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_12_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 12)) 1 (3 + 3) 18 :=
  famW_sound (k := 1) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
