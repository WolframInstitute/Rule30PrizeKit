module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Diagonals

/-!
# Four-row parity at the first differing right diagonal

Compare times a, a+s, a+r and a+r+s in right-edge coordinates.
The first-disagreement propagation proof follows the December 1 submission
R30-20261201-8b4ba1. The local OR calculation in Rule30RightPeriods.no_three
is applied here at an arbitrary first disagreement and summed over any window.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FourRowParity
open Ruliology.CellularAutomata.Rule30Diagonals

def mixed (j s a r : Nat) : Bool :=
  xor (xor (R j (a + r + s)) (R j (a + r))) (xor (R j (a + s)) (R j a))

def zeroParity (j a : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (zeroParity j a n) (!(R j (a+n)))

private theorem disagree_step {P t m : Nat}
    (hagree : ∀ i < m, R i t = R i (t + P)) (hne : R m t ≠ R m (t + P)) :
    (∀ i < m, R i (t + 1) = R i (t + 1 + P)) ∧ R m (t + 1) ≠ R m (t + 1 + P) := by
  have e : t + 1 + P = (t + P) + 1 := by omega
  rw [e]
  refine ⟨fun i hi => ?_, ?_⟩
  · match i, hi with
    | 0, _ => rw [R_zero, R_zero]
    | 1, hi => rw [R_one_succ, R_one_succ, hagree 1 hi]
    | j + 2, hi =>
      rw [R_step, R_step, hagree (j + 2) hi, hagree (j + 1) (by omega), hagree j (by omega)]
  · match m, hagree, hne with
    | 0, _, hne => exact absurd (by rw [R_zero, R_zero]) hne
    | 1, _, hne =>
      rw [R_one_succ, R_one_succ]
      intro h
      exact hne (by simpa using h)
    | j + 2, hagree, hne =>
      rw [R_step, R_step, hagree (j + 1) (by omega), hagree j (by omega)]
      intro h
      apply hne
      revert h
      generalize R (j + 2) t = a
      generalize R (j + 2) (t + P) = b
      generalize (R (j + 1) (t + P) || R j (t + P)) = c
      cases a <;> cases b <;> cases c <;> decide


private theorem read_step {s j t : Nat}
    (h : R j t = R j (t+s)) (hn : R (j+1) t ≠ R (j+1) (t+s)) :
    xor (R (j+2) (t+1+s)) (R (j+2) (t+1)) =
    xor (xor (R (j+2) (t+s)) (R (j+2) t)) (!(R j t)) := by
  rw [show t+1+s = (t+s)+1 by omega, R_step, R_step, ← h]
  revert hn
  generalize R j t = a
  generalize R (j+1) t = b
  generalize R (j+1) (t+s) = c
  generalize R (j+2) t = d
  generalize R (j+2) (t+s) = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- If the initial right-edge rows first differ at j+1, every four-row comparison
at an arbitrary starting phase agrees through j+1 and reads zero parity at j+2. -/
theorem four_row_first_depth {s j : Nat}
    (h : ∀ i < j+1, R i 0 = R i s) (hn : R (j+1) 0 ≠ R (j+1) s)
    (a r : Nat) :
    (∀ i ≤ j+1, mixed i s a r = false) ∧
      mixed (j+2) s a r = zeroParity j a r := by
  have allTimes (t : Nat) :
      (∀ i < j+1, R i t = R i (t+s)) ∧ R (j+1) t ≠ R (j+1) (t+s) := by
    induction t with
    | zero => simpa using And.intro h hn
    | succ t ih => exact disagree_step ih.1 ih.2
  constructor
  · intro i hi
    unfold mixed
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · rw [← (allTimes (a+r)).1 i lt, ← (allTimes a).1 i lt]
      simp
    · subst i
      have one (t : Nat) : xor (R (j+1) (t+s)) (R (j+1) t) = true := by
        have ne := (allTimes t).2
        revert ne
        generalize R (j+1) t = b
        generalize R (j+1) (t+s) = c
        cases b <;> cases c <;> decide
      rw [one, one]; decide
  · induction r with
    | zero => simp [zeroParity, mixed]
    | succ r ih =>
      have step := read_step ((allTimes (a+r)).1 j (by omega)) (allTimes (a+r)).2
      unfold mixed at ih ⊢
      rw [show a + (r+1) = a+r+1 by omega, step, zeroParity, ← ih]
      generalize xor (R (j+2) (a+r+s)) (R (j+2) (a+r)) = b
      generalize xor (R (j+2) (a+s)) (R (j+2) a) = c
      generalize R j (a+r) = d
      cases b <;> cases c <;> cases d <;> decide

end Ruliology.CellularAutomata.Rule30FourRowParity
