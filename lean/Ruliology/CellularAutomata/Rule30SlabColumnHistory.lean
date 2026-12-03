module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# The spatial map of temporal histories before a black slab

A column stores its preceding ticks newest first. The terminal row is
black and is represented separately by `next` at lag zero. Left
permutivity reconstructs the history one column farther west. On packed
columns the same map is `(A,B) ↦ (B, ((2*B+1) XOR (A OR B)) % 2^H)`.

A strip of width `d+2` with free endpoint outputs is equivalent to exactly
`d` transfers ending at its western pair. A bound on the number of black
ticks of that pair's western component is therefore a bound on the
center-history budget. Every physical history ending in a black slab
provides such a chain. One extra eastern column can be used because its
terminal output is free.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SlabColumnHistory

open Rule30Jen (rule)
open Rule30Realization (evol)

abbrev Trace (H : Nat) := Fin H → Bool
abbrev Pair (H : Nat) := Trace H × Trace H

/-- The newer tick. Immediately after the most recent stored tick is
the prescribed black terminal row. -/
def next {H : Nat} (B : Trace H) (j : Fin H) : Bool :=
  if j.val = 0 then true else B ⟨j.val-1, by omega⟩

def transfer {H : Nat} (q : Pair H) : Pair H :=
  (q.2, fun j => xor (next q.2 j) (q.1 j || q.2 j))

def packedWest (H A B : Nat) : Nat := ((2*B+1) ^^^ (A ||| B)) % 2^H

def unpack (H a : Nat) : Trace H := fun j => a.testBit j.val

theorem transfer_unpack (H A B : Nat) :
    transfer (unpack H A, unpack H B) = (unpack H B, unpack H (packedWest H A B)) := by
  apply Prod.ext
  · rfl
  funext j
  change xor (next (unpack H B) j) (A.testBit j.val || B.testBit j.val) =
    (packedWest H A B).testBit j.val
  rw [packedWest, Nat.testBit_mod_two_pow, decide_eq_true_eq.mpr j.isLt,
    Bool.true_and, Nat.testBit_xor, Nat.testBit_or]
  have h : next (unpack H B) j = (2*B+1).testBit j.val := by
    obtain ⟨i,hi⟩ := j
    cases i with
    | zero => simp [next, Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, show (2*B+1)/2=B by omega]
      simp [next, unpack]
  rw [h]

def trunc {K H : Nat} (fit : K ≤ H) (B : Trace H) : Trace K :=
  fun j => B (j.castLE fit)

theorem trunc_transfer {K H : Nat} (fit : K ≤ H) (q : Pair H) :
    transfer (trunc fit q.1, trunc fit q.2) =
      (trunc fit (transfer q).1, trunc fit (transfer q).2) := by
  apply Prod.ext
  · rfl
  funext j
  rfl

/-- The inverse fixes the eastern bit exactly where the current bit is
white. A black current bit instead requires a black OR result. -/
theorem inverse_iff {H : Nat} (A B C : Trace H) :
    transfer (A,B) = (B,C) ↔ ∀ j, (A j || B j) = xor (next B j) (C j) := by
  constructor
  · intro step j
    have eq := congrFun (congrArg Prod.snd step) j
    change xor (next B j) (A j || B j) = C j at eq
    rw [← eq]
    simp
  · intro bits
    apply Prod.ext
    · rfl
    funext j
    change xor (next B j) (A j || B j) = C j
    rw [bits]
    simp

theorem predecessor_exists_iff {H : Nat} (B C : Trace H) :
    (∃ A, transfer (A,B) = (B,C)) ↔ ∀ j, B j = true → xor (next B j) (C j) = true := by
  constructor
  · rintro ⟨A, step⟩ j black
    have bit := (inverse_iff A B C).mp step j
    simpa [black] using bit.symm
  · intro compatible
    refine ⟨fun j => xor (next B j) (C j), (inverse_iff _ _ _).mpr ?_⟩
    intro j
    cases bit : B j with
    | false => simp
    | true => simp [compatible j bit]

/-- The observation consists of `H` preceding rows and an all-black
terminal row. Only updates strictly inside the spatial strip are imposed. -/
def FreeStrip {H : Nat} (Y : Nat → Trace H) (w : Nat) : Prop :=
  ∀ x, x+2 < w → ∀ j, next (Y (x+1)) j = rule (Y x j) (Y (x+1) j) (Y (x+2) j)

theorem interior_iff_transfer {H : Nat} (Y : Nat → Trace H) (x : Nat) :
    (∀ j, next (Y (x+1)) j = rule (Y x j) (Y (x+1) j) (Y (x+2) j)) ↔
      transfer (Y (x+2), Y (x+1)) = (Y (x+1), Y x) := by
  constructor
  · intro step
    apply Prod.ext
    · rfl
    funext j
    change xor (next (Y (x+1)) j) (Y (x+2) j || Y (x+1) j) = Y x j
    rw [step]
    simp [rule, Bool.or_comm]
  · intro step j
    have eq := congrFun (congrArg Prod.snd step) j
    change xor (next (Y (x+1)) j) (Y (x+2) j || Y (x+1) j) = Y x j at eq
    rw [← eq]
    simp [rule, Bool.or_comm]

def walk {H : Nat} (start : Pair H) : Nat → Pair H
  | 0 => start
  | d+1 => transfer (walk start d)

private theorem strip_walk {H : Nat} (Y : Nat → Trace H) {d : Nat} (legal : FreeStrip Y (d+2)) :
    walk (Y (d+1), Y d) d = (Y 1,Y 0) := by
  induction d generalizing Y with
  | zero => rfl
  | succ d ih =>
    let Z : Nat → Trace H := fun i => Y (i+1)
    have hZ : FreeStrip Z (d+2) := by
      intro i fit j
      dsimp [Z]
      exact legal (i+1) (by omega) j
    have tail := ih Z hZ
    change walk (Y (d+2),Y (d+1)) d = (Y 2,Y 1) at tail
    exact (congrArg transfer tail).trans ((interior_iff_transfer Y 0).mp (legal 0 (by omega)))

private theorem strip_of_walk {H : Nat} (start : Pair H) (d : Nat) :
    ∃ Y : Nat → Trace H, FreeStrip Y (d+2) ∧ (Y (d+1), Y d) = start ∧
      (Y 1,Y 0) = walk start d := by
  induction d with
  | zero =>
    exact ⟨fun i => if i = 0 then start.2 else start.1, by intro x h; omega,
      by cases start; rfl, by cases start; rfl⟩
  | succ d ih =>
    obtain ⟨Z,hZ,east,west⟩ := ih
    let Y : Nat → Trace H :=
      fun i => if i = 0 then (transfer (Z 1,Z 0)).2 else Z (i-1)
    have shift (i : Nat) : Y (i+1) = Z i := by simp [Y]
    refine ⟨Y, ?_, ?_, ?_⟩
    · intro i fit
      cases i with
      | zero =>
        apply (interior_iff_transfer Y 0).mpr
        rw [show (0:Nat)+2=1+1 from rfl, shift, shift]
        rfl
      | succ i =>
        intro j
        rw [shift, shift, shift]
        exact hZ i (by omega) j
    · rw [shift, shift]
      exact east
    · rw [walk, ← west, shift]
      rfl

/-- The depth is exactly the number of sites other than the two free
endpoints, with the budget carried by the final pair's western column. -/
theorem chain_iff_strip {H : Nat} (d : Nat) (q : Pair H) :
    (∃ start, walk start d = q) ↔
      ∃ Y : Nat → Trace H, FreeStrip Y (d+2) ∧ (Y 1,Y 0) = q := by
  constructor
  · rintro ⟨start, rfl⟩
    obtain ⟨Y, legal, _, west⟩ := strip_of_walk start d
    exact ⟨Y, legal, west⟩
  · rintro ⟨Y, legal, rfl⟩
    exact ⟨(Y (d+1),Y d), strip_walk Y legal⟩

/-- The terminal black tick is excluded. -/
def blackVisits {H : Nat} (B : Trace H) : Nat := ((List.ofFn B).filter id).length

theorem budget_chain_iff_strip {H : Nat} (d b : Nat) :
    (∃ start : Pair H, blackVisits (walk start d).2 ≤ b) ↔
      ∃ Y : Nat → Trace H, FreeStrip Y (d+2) ∧ blackVisits (Y 0) ≤ b := by
  constructor
  · rintro ⟨start, budget⟩
    obtain ⟨Y, legal, _, west⟩ := strip_of_walk start d
    rw [← west] at budget
    exact ⟨Y, legal, budget⟩
  · rintro ⟨Y, legal, budget⟩
    exact ⟨(Y (d+1),Y d), by rwa [strip_walk Y legal]⟩

def history (x : Int → Bool) (a H : Nat) (i : Nat) : Trace H :=
  fun j => evol x (a+(H-1-j.val)) i

/-- A physical black slab on `[0,R]` supplies `R` transfers, since the
history of the column at `R+1` is allowed a free terminal output. -/
theorem physical_slab_chain (x : Int → Bool) (a H R : Nat)
    (slab : ∀ i : Nat, i ≤ R → evol x (a+H) i = true) :
    walk (history x a H (R+1), history x a H R) R =
      (history x a H 1, history x a H 0) := by
  apply strip_walk
  intro i fit j
  have time : (a+(H-1-j.val))+1 = a+(H-j.val) := by have := j.isLt; omega
  have step : evol x (a+(H-j.val)) (i+1 : Nat) =
      rule (history x a H i j) (history x a H (i+1) j) (history x a H (i+2) j) := by
    rw [← time]
    change rule (evol x _ ((↑(i+1):Int)-1)) (evol x _ (i+1 : Nat))
      (evol x _ ((↑(i+1):Int)+1)) = _
    have west : ((↑(i+1):Int)-1) = (i:Int) := by omega
    have east : ((↑(i+1):Int)+1) = (↑(i+2):Int) := by omega
    rw [west,east]
    rfl
  rw [← step]
  by_cases zero : j.val = 0
  · have bit := slab (i+1) (by omega)
    simpa [next, zero] using bit.symm
  · have t : H-1-(j.val-1) = H-j.val := by have := j.isLt; omega
    simp [next, zero, history, t]

end Ruliology.CellularAutomata.Rule30SlabColumnHistory
