module

public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingChecks

/-! The checks for endings of at most `10` cells. `start10` bounds how long the neighbor can stay white after a block; its triples choose the strips.
The steps `step10_14` to `step10_26` start from `14` to `26` ticks with a black neighbor, and `finish10` fixes the readings. Runs of white ticks on
strips of `18` and `19` cells are computed in pieces. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
open Rule30FastImage Rule30StripCertificates

def start10 : List (Nat × Nat × Nat) := [(12, 28, 0), (12, 28, 0), (12, 28, 0), (12, 28, 0), (10, 28, 4), (12, 28, 0), (14, 46, 0), (12, 28, 0), (14, 28, 0), (14, 46, 0)]

set_option maxRecDepth 100000 in
theorem start10_ok : ∀ l, l < 10 → clear 34 l (start10.getD l (0, 0, 0)) = true := by decide +kernel

private def wide8 : Nat := nat_value% (roll 19 (fullSet 19) 8)
set_option maxRecDepth 100000 in
private theorem wide8_eq : roll 19 (fullSet 19) 8 = wide8 := by decide +kernel

private def wide16 : Nat := nat_value% (roll 19 wide8 8)
set_option maxRecDepth 100000 in
private theorem wide16_eq : roll 19 (fullSet 19) 16 = wide16 := by
  rw [show 16 = 8+8 from rfl, roll_add, wide8_eq]; decide +kernel

private def wide24 : Nat := nat_value% (roll 19 wide16 8)
set_option maxRecDepth 100000 in
private theorem wide24_eq : roll 19 (fullSet 19) 24 = wide24 := by
  rw [show 24 = 16+8 from rfl, roll_add, wide16_eq]; decide +kernel

private def wide29 : Nat := nat_value% (roll 19 wide24 5)
set_option maxRecDepth 100000 in
private theorem wide29_eq : roll 19 (fullSet 19) 29 = wide29 := by
  rw [show 29 = 24+5 from rfl, roll_add, wide24_eq]; decide +kernel

private def wide34 : Nat := nat_value% (roll 19 wide29 5)
set_option maxRecDepth 100000 in
private theorem wide34_eq : roll 19 (fullSet 19) 34 = wide34 := by
  rw [show 34 = 29+5 from rfl, roll_add, wide29_eq]; decide +kernel

private def mid12 : Nat := nat_value% (roll 18 (fullSet 18) 12)
set_option maxRecDepth 100000 in
private theorem mid12_eq : roll 18 (fullSet 18) 12 = mid12 := by decide +kernel

private def mid22 : Nat := nat_value% (roll 18 mid12 10)
set_option maxRecDepth 100000 in
private theorem mid22_eq : roll 18 (fullSet 18) 22 = mid22 := by
  rw [show 22 = 12+10 from rfl, roll_add, mid12_eq]; decide +kernel

private def mid25 : Nat := nat_value% (roll 18 mid22 3)
set_option maxRecDepth 100000 in
private theorem mid25_eq : roll 18 (fullSet 18) 25 = mid25 := by
  rw [show 25 = 22+3 from rfl, roll_add, mid22_eq]; decide +kernel

private def a8 : Nat := nat_value% (roll 19 (wide34 &&& bm 0 19) 8)
set_option maxRecDepth 100000 in
private theorem a8_eq : roll 19 (wide34 &&& bm 0 19) 8 = a8 := by decide +kernel

private def a14 : Nat := nat_value% (roll 19 a8 6)
set_option maxRecDepth 100000 in
private theorem a14_eq : roll 19 (wide34 &&& bm 0 19) 14 = a14 := by
  rw [show 14 = 8+6 from rfl, roll_add, a8_eq]; decide +kernel

private def b8 : Nat := nat_value% (roll 19 (wide29 &&& bm 0 19) 8)
set_option maxRecDepth 100000 in
private theorem b8_eq : roll 19 (wide29 &&& bm 0 19) 8 = b8 := by decide +kernel

private def b16 : Nat := nat_value% (roll 19 b8 8)
set_option maxRecDepth 100000 in
private theorem b16_eq : roll 19 (wide29 &&& bm 0 19) 16 = b16 := by
  rw [show 16 = 8+8 from rfl, roll_add, b8_eq]; decide +kernel

private def b19 : Nat := nat_value% (roll 19 b16 3)
set_option maxRecDepth 100000 in
private theorem b19_eq : roll 19 (wide29 &&& bm 0 19) 19 = b19 := by
  rw [show 19 = 16+3 from rfl, roll_add, b16_eq]; decide +kernel

private def c12 : Nat := nat_value% (roll 18 (mid25 &&& bm 0 18) 12)
set_option maxRecDepth 100000 in
private theorem c12_eq : roll 18 (mid25 &&& bm 0 18) 12 = c12 := by decide +kernel

private def c23 : Nat := nat_value% (roll 18 c12 11)
set_option maxRecDepth 100000 in
private theorem c23_eq : roll 18 (mid25 &&& bm 0 18) 23 = c23 := by
  rw [show 23 = 12+11 from rfl, roll_add, c12_eq]; decide +kernel

private def d12 : Nat := nat_value% (roll 18 (mid22 &&& bm 0 18) 12)
set_option maxRecDepth 100000 in
private theorem d12_eq : roll 18 (mid22 &&& bm 0 18) 12 = d12 := by decide +kernel

private def d24 : Nat := nat_value% (roll 18 d12 12)
set_option maxRecDepth 100000 in
private theorem d24_eq : roll 18 (mid22 &&& bm 0 18) 24 = d24 := by
  rw [show 24 = 12+12 from rfl, roll_add, d12_eq]; decide +kernel

private def d26 : Nat := nat_value% (roll 18 d24 2)
set_option maxRecDepth 100000 in
private theorem d26_eq : roll 18 (mid22 &&& bm 0 18) 26 = d26 := by
  rw [show 26 = 24+2 from rfl, roll_add, d24_eq]; decide +kernel

def step10_14 : List (Nat × Nat) := [(6, 0), (1, 0), (6, 2), (1, 0), (10, 0), (6, 0), (15, 1), (6, 0), (19, 0), (6, 0)]

set_option maxRecDepth 100000 in
private theorem step10_14_rest : ∀ l, l < 10 → l ≠ 8 → clean 48 14 29 l (step10_14.getD l (0, 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step10_14_long : clean 48 14 29 8 (step10_14.getD 8 (0, 0)) = true := by
  have e : entering 19 48 14 0 = a14 := by
    rw [entering, show 48-14 = 34 from rfl, wide34_eq]; exact a14_eq
  simp only [step10_14, List.getD_cons_succ, List.getD_cons_zero, clean, e]
  decide +kernel

theorem step10_14_ok : ∀ l, l < 10 → clean 48 14 29 l (step10_14.getD l (0, 0)) = true := fun l hl =>
  if h : l = 8 then h ▸ step10_14_long else step10_14_rest l hl h

def step10_19 : List (Nat × Nat) := [(6, 0), (1, 0), (6, 2), (1, 0), (8, 0), (6, 0), (14, 0), (6, 0), (19, 0), (8, 0)]

set_option maxRecDepth 100000 in
private theorem step10_19_rest : ∀ l, l < 10 → l ≠ 8 → clean 48 19 25 l (step10_19.getD l (0, 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step10_19_long : clean 48 19 25 8 (step10_19.getD 8 (0, 0)) = true := by
  have e : entering 19 48 19 0 = b19 := by
    rw [entering, show 48-19 = 29 from rfl, wide29_eq]; exact b19_eq
  simp only [step10_19, List.getD_cons_succ, List.getD_cons_zero, clean, e]
  decide +kernel

theorem step10_19_ok : ∀ l, l < 10 → clean 48 19 25 l (step10_19.getD l (0, 0)) = true := fun l hl =>
  if h : l = 8 then h ▸ step10_19_long else step10_19_rest l hl h

def step10_23 : List (Nat × Nat) := [(6, 0), (1, 0), (6, 2), (1, 0), (8, 0), (6, 0), (10, 0), (8, 0), (18, 0), (9, 0)]

set_option maxRecDepth 100000 in
private theorem step10_23_rest : ∀ l, l < 10 → l ≠ 8 → clean 48 23 22 l (step10_23.getD l (0, 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step10_23_long : clean 48 23 22 8 (step10_23.getD 8 (0, 0)) = true := by
  have e : entering 18 48 23 0 = c23 := by
    rw [entering, show 48-23 = 25 from rfl, mid25_eq]; exact c23_eq
  simp only [step10_23, List.getD_cons_succ, List.getD_cons_zero, clean, e]
  decide +kernel

theorem step10_23_ok : ∀ l, l < 10 → clean 48 23 22 l (step10_23.getD l (0, 0)) = true := fun l hl =>
  if h : l = 8 then h ▸ step10_23_long else step10_23_rest l hl h

def step10_26 : List (Nat × Nat) := [(6, 0), (1, 0), (6, 2), (1, 0), (8, 0), (6, 0), (10, 0), (8, 0), (18, 0), (9, 0)]

set_option maxRecDepth 100000 in
private theorem step10_26_rest : ∀ l, l < 10 → l ≠ 8 → clean 48 26 18 l (step10_26.getD l (0, 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step10_26_long : clean 48 26 18 8 (step10_26.getD 8 (0, 0)) = true := by
  have e : entering 18 48 26 0 = d26 := by
    rw [entering, show 48-26 = 22 from rfl, mid22_eq]; exact d26_eq
  simp only [step10_26, List.getD_cons_succ, List.getD_cons_zero, clean, e]
  decide +kernel

theorem step10_26_ok : ∀ l, l < 10 → clean 48 26 18 l (step10_26.getD l (0, 0)) = true := fun l hl =>
  if h : l = 8 then h ▸ step10_26_long else step10_26_rest l hl h

set_option maxRecDepth 100000 in
theorem finish10 : forced 14 11 9 (fimage 14 true (entering 14 48 30 0)) = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
