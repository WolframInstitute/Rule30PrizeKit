module

/-!
# Certificate data for `Rule30EastChannelCapacity`

The transfer operator for the influence of the cell third from the right. After a flip the cells near the
right edge of the light cone are in one of 28 states (`m2_reachable_28_closed`), and the operator `A`, four
times the transition matrix, satisfies `A ^ 2 (A - 2) ^ 2 r = 0` on the read-out vector `r`
(`checkA2AnnihilatorTab_true`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastChannelCapacity.Data

def m2Step (s u x0 : Nat) : Nat :=
  let d0 := (s >>> 4) &&& 1
  let d1 := (s >>> 3) &&& 1
  let d2 := (s >>> 2) &&& 1
  let x1 := (s >>> 1) &&& 1
  let x2 := s &&& 1
  let nd0 := (u ||| x0) ^^^ (u ||| (x0 ^^^ d0))
  let bv1 := u ^^^ (x0 ||| x1)
  let av1 := u ^^^ ((x0 ^^^ d0) ||| (x1 ^^^ d1))
  let nd1 := bv1 ^^^ av1
  let bv2 := x0 ^^^ (x1 ||| x2)
  let av2 := (x0 ^^^ d0) ^^^ ((x1 ^^^ d1) ||| (x2 ^^^ d2))
  let nd2 := bv2 ^^^ av2
  (nd0 <<< 4) ||| (nd1 <<< 3) ||| (nd2 <<< 2) ||| (bv1 <<< 1) ||| bv2

def m2ReachStep (mask : Nat) : Nat :=
  (List.range 32).foldl (fun acc s =>
    if mask.testBit s then
      acc ||| (1 <<< m2Step s 0 0) ||| (1 <<< m2Step s 0 1) |||
              (1 <<< m2Step s 1 0) ||| (1 <<< m2Step s 1 1)
    else acc) mask

def m2ReachIter : Nat → Nat → Nat
  | 0, mask => mask
  | k + 1, mask => m2ReachIter k (m2ReachStep mask)

def m2InitMask : Nat := (1 <<< 16) ||| (1 <<< 17) ||| (1 <<< 18) ||| (1 <<< 19)
def m2ReachMask : Nat := m2ReachIter 10 m2InitMask

def popcount32 (mask : Nat) : Nat :=
  (List.range 32).foldl (fun acc s => if mask.testBit s then acc + 1 else acc) 0

def applyA2 (v : Nat → Int) (s : Nat) : Int :=
  v (m2Step s 0 0) + v (m2Step s 0 1) + v (m2Step s 1 0) + v (m2Step s 1 1)

def applyA2Iter : Nat → (Nat → Int) → (Nat → Int)
  | 0, v => v
  | n + 1, v => applyA2 (applyA2Iter n v)

def rVec (s : Nat) : Int :=
  if ((s >>> 2) &&& 1) == 1 then 1 else 0

def applyA2Tab (tab : List Int) : List Int :=
  (List.range 32).map fun s =>
    tab.getD (m2Step s 0 0) 0 + tab.getD (m2Step s 0 1) 0 +
    tab.getD (m2Step s 1 0) 0 + tab.getD (m2Step s 1 1) 0

def rVecTab : List Int := (List.range 32).map rVec
def a1Tab   : List Int := applyA2Tab rVecTab
def a2Tab   : List Int := applyA2Tab a1Tab
def a3Tab   : List Int := applyA2Tab a2Tab
def a4Tab   : List Int := applyA2Tab a3Tab

def checkA2AnnihilatorTab : Bool :=
  (List.range 32).all fun s =>
    a4Tab.getD s 0 - 4 * a3Tab.getD s 0 + 4 * a2Tab.getD s 0 == 0

theorem m2_reachable_28_closed :
    m2ReachStep m2ReachMask = m2ReachMask ∧ popcount32 m2ReachMask = 28 := by
  decide +kernel

theorem checkA2AnnihilatorTab_true : checkA2AnnihilatorTab = true := by
  decide +kernel

theorem m2Step_bits_lt_32 :
    (List.range 32).all (fun s =>
      m2Step s 0 0 < 32 && m2Step s 0 1 < 32 && m2Step s 1 0 < 32 && m2Step s 1 1 < 32) = true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30EastChannelCapacity.Data

end
