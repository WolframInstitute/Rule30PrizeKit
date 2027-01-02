module

public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingChecks

/-! The checks for at most `2` and `4` cells, and the start for `10` cells. `strips2` and `strips4` hold all strips of `8` and `14` cells at the start
of a late block: they are reached from all strips in `2` and `4` blocks. `finish` fixes the readings. `start10` bounds how long the neighbor can
stay white after a block; its triples choose the strips. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
open Rule30FastImage Rule30StripCertificates

def strips2_1 : Nat := nat_value% (close 8 8 (roll 8 (fullSet 8) 10))
def strips2 : Nat := nat_value% (close 8 8 (roll 8 (after 8 1 strips2_1) 10))

set_option maxRecDepth 100000 in
theorem strips2_ok : fills 8 1 10 (fullSet 8) strips2_1 = true ∧ fills 8 1 10 strips2_1 strips2 = true ∧ strips2 ||| strips2_1 = strips2_1 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem finish2 : forced 8 7 1 (fimage 8 true strips2) = true := by decide +kernel

def strips4_1 : Nat := nat_value% (close 14 8 (roll 14 (fullSet 14) 18))
def strips4_2 : Nat := nat_value% (close 14 8 (roll 14 (after 14 3 strips4_1) 18))
def strips4_3 : Nat := nat_value% (close 14 8 (roll 14 (after 14 3 strips4_2) 18))
def strips4 : Nat := nat_value% (close 14 8 (roll 14 (after 14 3 strips4_3) 18))

set_option maxRecDepth 100000 in
theorem strips4_ok : fills 14 3 18 (fullSet 14) strips4_1 = true ∧ fills 14 3 18 strips4_1 strips4_2 = true ∧
    fills 14 3 18 strips4_2 strips4_3 = true ∧ fills 14 3 18 strips4_3 strips4 = true ∧
    strips4_2 ||| strips4_1 = strips4_1 ∧ strips4_3 ||| strips4_2 = strips4_2 ∧ strips4 ||| strips4_3 = strips4_3 := by decide +kernel

set_option maxRecDepth 100000 in
theorem finish4 : forced 14 7 3 (fimage 14 true strips4) = true := by decide +kernel

def start10 : List (Nat × Nat × Nat) := [(12, 28, 0), (12, 28, 0), (12, 28, 0), (12, 28, 0), (10, 28, 4), (12, 28, 0), (14, 46, 0), (12, 28, 0), (14, 28, 0), (14, 46, 0)]

set_option maxRecDepth 100000 in
theorem start10_ok : ∀ l, l < 10 → clear 34 l (start10.getD l (0, 0, 0)) = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
