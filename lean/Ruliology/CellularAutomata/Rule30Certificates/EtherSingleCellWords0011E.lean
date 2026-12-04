module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0011`, part E

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0011^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0011_3_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 3)) 1 (3 + 0) 203 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_3_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 3)) 1 (3 + 1) 198 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_3_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 3)) 4 (0 + 2) 10 :=
  famW_sound (k := 5) (by decide +kernel)

theorem c0011_3_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 3)) 1 (3 + 3) 6 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_6_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 6)) 1 (3 + 0) 366 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_6_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 6)) 1 (3 + 1) 44 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_6_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 6)) 1 (3 + 2) 225 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_6_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 6)) 0 (0 + 3) 101 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_16_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 16)) 0 (0 + 0) 9 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_16_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 16)) 1 (3 + 1) 28 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_16_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 16)) 1 (3 + 2) 197 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_16_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 16)) 1 (3 + 3) 7 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_20_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 20)) 0 (0 + 0) 11 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_20_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 20)) 1 (3 + 1) 405 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_20_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 20)) 0 (0 + 2) 74 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_20_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 20)) 1 (3 + 3) 9 :=
  famW_sound (k := 1) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
