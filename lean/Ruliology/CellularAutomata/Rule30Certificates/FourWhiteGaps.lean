module

public import Ruliology.CellularAutomata.Rule30FivePairRelay

/-!
# The gaps of a long interval with four white dates

The width-15 strip check of `Rule30SparsePhase.Span`. An interval of at least 83 ticks that ends at a white
date and has four whites leaves 21 possible numbers of black ticks after its first white. They fall into nine
groups. For each group the strip images of all its prefixes are joined, and every continuation must force the
nearest eastern cell. `Rule30SparsePhase` proves that the check is sound.
-/

@[expose] public section

/- The finite checks run one after another, so that their memory does not add up. -/
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30SparsePhase.Span
open Rule30FastImage Rule30StripCertificates Rule30FivePairRelay

def extendBlack (A : Nat) : Nat → Nat
  | 0 => A
  | k+1 => fimage 15 true (extendBlack A k)

/-- The final 23 ticks before v contain two whites. Just before them we
have q black ticks, a white, then at least 58-q blacks, reading backwards.
Each test frees the eastern input on every tick. -/
def mask (q : Nat) := extendBlack (fimage 15 false (go 15 (58-q))) q

def combine : List Nat → Nat
  | [] => 0
  | q :: rest => mask q ||| combine rest

def group (q : Nat) : List Nat :=
  if 13 ≤ q then [13,14,15,16,17,18,19,20,21,22,23,24]
  else if q = 7 ∨ q = 11 then [7,11]
  else [q]

/-- A branch with nine or more trailing blacks already forces agreement
at width nine. Skip all such subtrees in the width-15 computation. -/
def pruned (w : Nat) : Nat → Nat → Nat → Bool
 | 0, _, A => agree w A
 | n+1, k, A =>
   if k=0 ∧ 8≤n then true else
   pruned w n k (fimage w true A) &&
   (k == 0 || pruned w n (k-1) (fimage w false A))

def caseOK (q : Nat) := pruned 15 23 2 (combine (group q))

section
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
private theorem case4 : caseOK 4 = true := by decide +kernel
private theorem case5 : caseOK 5 = true := by decide +kernel
private theorem case6 : caseOK 6 = true := by decide +kernel
private theorem case7 : caseOK 7 = true := by decide +kernel
private theorem case8 : caseOK 8 = true := by decide +kernel
private theorem case9 : caseOK 9 = true := by decide +kernel
private theorem case10 : caseOK 10 = true := by decide +kernel
private theorem case12 : caseOK 12 = true := by decide +kernel
private theorem case13 : caseOK 13 = true := by decide +kernel
end

/-- All 21 possible numbers of black ticks after the first white pass the check. -/
theorem caseOK_range (q : Nat) (lo : 4 ≤ q) (hi : q ≤ 24) : caseOK q = true := by
  have : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
    q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨
    q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case7
  · exact case12
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13

end Ruliology.CellularAutomata.Rule30SparsePhase.Span
