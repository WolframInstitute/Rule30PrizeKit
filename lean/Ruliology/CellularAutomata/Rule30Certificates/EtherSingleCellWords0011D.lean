module

public import Ruliology.CellularAutomata.Rule30Certificates.EtherSingleCellWordsCheck

/-!
# Single-cell cases for `Rule30EtherSingleCellWords`: word `0011`, part D

For the positions `p` listed here and every phase `φ < 4`, the right half with one black cell at
`p`, driven by `0011^∞` at phase `φ`, is in the ether-and-wall family at the stated time. Each case
is `famW_sound` applied to a kernel evaluation (`decide +kernel`) of the row recurrence.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherSingleCellWords

open Rule30Ether Rule30Jen Rule30StripCertificates Rule30EtherSingleCell

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c0011_11_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 11)) 1 (3 + 0) 180 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_11_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 11)) 1 (3 + 1) 142 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_11_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 11)) 0 (0 + 2) 32 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_11_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 11)) 0 (0 + 3) 180 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_17_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 17)) 1 (3 + 0) 323 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_17_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 17)) 1 (3 + 1) 134 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_17_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 17)) 1 (3 + 2) 95 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_17_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 17)) 1 (3 + 3) 50 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_18_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 18)) 0 (0 + 0) 130 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_18_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 18)) 1 (3 + 1) 283 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_18_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 18)) 0 (0 + 2) 9 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_18_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 18)) 1 (3 + 3) 307 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_21_0 :
    InFamily (drv (fun n => wordAt w0011 (n + 0)) (delta 21)) 0 (0 + 0) 112 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_21_1 :
    InFamily (drv (fun n => wordAt w0011 (n + 1)) (delta 21)) 1 (3 + 1) 174 :=
  famW_sound (k := 1) (by decide +kernel)

theorem c0011_21_2 :
    InFamily (drv (fun n => wordAt w0011 (n + 2)) (delta 21)) 0 (0 + 2) 26 :=
  famW_sound (k := 2) (by decide +kernel)

theorem c0011_21_3 :
    InFamily (drv (fun n => wordAt w0011 (n + 3)) (delta 21)) 0 (0 + 3) 73 :=
  famW_sound (k := 2) (by decide +kernel)

end Ruliology.CellularAutomata.Rule30EtherSingleCellWords
