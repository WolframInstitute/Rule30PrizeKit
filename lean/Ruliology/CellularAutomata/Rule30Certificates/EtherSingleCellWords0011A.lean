module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0011`, part A

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0011^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0011_9_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 9)) 1 (3 + 0) 33 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_9_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 9)) 1 (3 + 1) 313 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_9_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 9)) 1 (3 + 2) 26 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_9_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 9)) 1 (3 + 3) 96 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_13_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 13)) 1 (3 + 0) 226 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_13_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 13)) 0 (0 + 1) 53 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_13_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 13)) 0 (0 + 2) 48 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_13_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 13)) 0 (0 + 3) 95 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_14_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 14)) 1 (3 + 0) 25 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_14_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 14)) 1 (3 + 1) 164 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_14_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 14)) 0 (0 + 2) 7 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_14_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 14)) 1 (3 + 3) 29 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_15_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 15)) 1 (3 + 0) 121 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_15_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 15)) 0 (0 + 1) 292 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_15_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 15)) 1 (3 + 2) 305 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_15_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 15)) 1 (3 + 3) 282 :=
  famW_sound (k := 1) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
