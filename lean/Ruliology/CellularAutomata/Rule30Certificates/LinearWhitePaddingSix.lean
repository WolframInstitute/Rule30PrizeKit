module

public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingChecks

/-! The checks for endings of at most `6` cells with `26` white ticks. Here the steps are not enough: `settled6` is a set of strips of `18` cells that is
reached after a block (`settled6_reached`), is kept by more white ticks (`settled6_white`), and makes the neighbor black six ticks after every block
(`settled6_black`).  -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
open Rule30FastImage Rule30StripCertificates

private def wide8 : Nat := nat_value% (roll 19 (fullSet 19) 8)
set_option maxRecDepth 100000 in
private theorem wide8_eq : roll 19 (fullSet 19) 8 = wide8 := by decide +kernel

private def wide16 : Nat := nat_value% (roll 19 wide8 8)
set_option maxRecDepth 100000 in
private theorem wide16_eq : roll 19 (fullSet 19) 16 = wide16 := by
  rw [show 16 = 8+8 from rfl, roll_add, wide8_eq]; decide +kernel

private def wide25 : Nat := nat_value% (roll 19 wide16 9)
set_option maxRecDepth 100000 in
private theorem wide25_eq : roll 19 (fullSet 19) 25 = wide25 := by
  rw [show 25 = 16+9 from rfl, roll_add, wide16_eq]; decide +kernel

private def a1 : Nat := nat_value% (roll 19 (wide25 &&& bm 0 19) 1)
set_option maxRecDepth 100000 in
private theorem a1_eq : roll 19 (wide25 &&& bm 0 19) 1 = a1 := by decide +kernel

private def b8 : Nat := nat_value% (roll 19 (wide16 &&& bm 0 19) 8)
set_option maxRecDepth 100000 in
private theorem b8_eq : roll 19 (wide16 &&& bm 0 19) 8 = b8 := by decide +kernel

def start6 : List (Nat × Nat × Nat) := [(6, 24, 2), (1, 25, 1), (11, 26, 0), (5, 26, 0), (10, 22, 4), (8, 26, 0)]

set_option maxRecDepth 100000 in
theorem start6_ok : ∀ l, l < 6 → clear 25 l (start6.getD l (0, 0, 0)) = true := by decide +kernel

def step6_1 : List (Nat × Nat) := [(8, 0), (1, 0), (11, 0), (1, 0), (19, 0), (6, 0)]

set_option maxRecDepth 100000 in
private theorem step6_1_rest : ∀ l, l < 6 → l ≠ 4 → clean 26 1 16 l (step6_1.getD l (0, 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step6_1_long : clean 26 1 16 4 (step6_1.getD 4 (0, 0)) = true := by
  have e : entering 19 26 1 0 = a1 := by
    rw [entering, show 26-1 = 25 from rfl, wide25_eq]; exact a1_eq
  simp only [step6_1, List.getD_cons_succ, List.getD_cons_zero, clean, e]
  decide +kernel

theorem step6_1_ok : ∀ l, l < 6 → clean 26 1 16 l (step6_1.getD l (0, 0)) = true := fun l hl =>
  if h : l = 4 then h ▸ step6_1_long else step6_1_rest l hl h

def step6_10 : List (Nat × Nat) := [(6, 0), (1, 0), (6, 2), (1, 0), (19, 2), (6, 0)]

set_option maxRecDepth 100000 in
private theorem step6_10_rest : ∀ l, l < 6 → l ≠ 4 → clean 26 10 13 l (step6_10.getD l (0, 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step6_10_long : clean 26 10 13 4 (step6_10.getD 4 (0, 0)) = true := by
  have e : entering 19 26 10 2 = b8 := by
    rw [entering, show 26-10 = 16 from rfl, wide16_eq]; exact b8_eq
  simp only [step6_10, List.getD_cons_succ, List.getD_cons_zero, clean, e]
  decide +kernel

theorem step6_10_ok : ∀ l, l < 6 → clean 26 10 13 l (step6_10.getD l (0, 0)) = true := fun l hl =>
  if h : l = 4 then h ▸ step6_10_long else step6_10_rest l hl h

/-- The strips after a block of at most `6` ticks, from the strips before it. -/
def after6 (S : Nat) : Nat := after 18 5 S

def first6 : Nat := nat_value% (after6 (entering 18 26 13 0))
set_option maxRecDepth 100000 in
theorem first6_eq : after6 (entering 18 26 13 0) = first6 := by decide +kernel

def half6 : Nat := nat_value% (roll 18 first6 13)
set_option maxRecDepth 100000 in
private theorem half6_eq : roll 18 first6 13 = half6 := by decide +kernel

def rest6 : Nat := nat_value% (roll 18 half6 13)
set_option maxRecDepth 100000 in
theorem rest6_eq : roll 18 first6 26 = rest6 := by
  rw [show 26 = 13+13 from rfl, roll_add, half6_eq]; decide +kernel

def settled6 : Nat := nat_value% (rest6 ||| roll 18 rest6 1 ||| roll 18 rest6 2)

set_option maxRecDepth 100000 in
theorem settled6_reached : rest6 ||| settled6 = settled6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem settled6_white : fimage 18 false settled6 ||| settled6 = settled6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem settled6_black : black0 18 (roll 18 (after6 settled6) 6) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem finish6 : forced 10 7 5 (fimage 10 true (entering 10 26 20 0)) = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
