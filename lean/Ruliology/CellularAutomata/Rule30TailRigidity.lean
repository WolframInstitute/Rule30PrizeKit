module

public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30SelfCopy
public import Ruliology.CellularAutomata.Rule30Rule210Clock

/-!
# Tail rigidity: a sufficient condition for Problem 1 that fails for rule 90

`TailRigid E`, for the evolution `E` of a rule on the line: if two rows are equal far to the left and
have the same column `0`, and this column is periodic, then their columns `-1` are equal from some time
on, or one of these is eventually periodic. The right sides of the rows are arbitrary.

* `no_periodic_column`, `problem1_of_tailRigid`: if Rule 30 is tail rigid, then no column of any row
  with a leftmost black cell is eventually periodic; in particular Problem 1 holds. The two rows are
  the rows at the times `T` and `T + P` of one evolution. Both are white far to the left, and by Jen's
  theorem their columns `-1` contradict tail rigidity.
* `constant_of_constant`: for every row of Rule 30, if column `0` is constant, then column `-1` is
  constant from some time on. So the condition holds for constant columns.
* `rule90_not_tailRigid`: rule 90 is not tail rigid. The ticks 1 and 2 of its triangle show it.

**Whether Rule 30 is tail rigid is open.** For two rows that are both white far to the left the condition
is equivalent to the conclusion of `no_periodic_column` (if that holds, a periodic column `0` leaves only
the empty row, whose column `-1` is constant). Everything that `TailRigid` asks beyond it concerns rows
with black cells arbitrarily far to the left.

The last theorem is a test for proofs: an argument that uses only what Rule 30 shares with rule 90 (the
new cell is the left cell xor a function of the other two) cannot prove tail rigidity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TailRigidity

open Rule30Jen (EventuallyPeriodic rule)
open Rule30Realization (evol seed evol_seed)
open Rule30Rule210Clock (run90)
open Rule30SingleRowComplexity (r90Cell)
open Rule30SelfCopy (r90_zero r90_outside r90_side r90_side_not_periodic)

/-- Two rows equal far to the left, with the same periodic column `0`, have columns `-1` that are equal
from some time on, unless one of these is eventually periodic. -/
def TailRigid (E : (Int → Bool) → Nat → Int → Bool) : Prop :=
  ∀ x y : Int → Bool, (∃ n : Int, ∀ p, p < n → x p = y p) → (∀ t, E x t 0 = E y t 0) →
    (∃ P, 0 < P ∧ ∀ t, E x (t + P) 0 = E x t 0) →
    (∃ T, ∀ t, T ≤ t → E x t (-1) = E y t (-1)) ∨
      EventuallyPeriodic (fun t => E x t (-1)) ∨ EventuallyPeriodic fun t => E y t (-1)

/-! ### Rule 30 -/

theorem eventuallyPeriodic_of_add {f : Nat → Bool} (a : Nat)
    (h : EventuallyPeriodic fun t => f (a + t)) : EventuallyPeriodic f := by
  obtain ⟨T, P, hP, h⟩ := h
  refine ⟨a + T, P, hP, fun t ht => ?_⟩
  have := h (t - a) (by omega)
  simp only at this
  rwa [show a + (t - a + P) = t + P by omega, show a + (t - a) = t by omega] at this

/-- If Rule 30 is tail rigid, then column `0` of a row with a leftmost black cell never repeats. -/
theorem no_periodic_zero (h : TailRigid evol) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) : ¬ EventuallyPeriodic fun t => evol x t 0 := by
  intro h0
  have jen : ¬ EventuallyPeriodic fun t => evol x t (-1) := fun h1 =>
    Rule30FiniteConfigs.jen hlo hzero (-1) 0 (by decide) ⟨h1, h0⟩
  obtain ⟨T, P, hP, hp⟩ := h0
  have hp (t : Nat) (ht : T ≤ t) : evol x (t + P) 0 = evol x t 0 := hp t ht
  have add (a t : Nat) (i : Int) : evol (evol x a) t i = evol x (a + t) i :=
    congrFun (Rule30FiniteRoots.evol_add x a t) i
  have white {t : Nat} {p : Int} := Rule30FiniteConfigs.evol_eq_false_of_lt hzero t p
  rcases h (evol x T) (evol x (T + P)) ⟨lo - (T + P : Nat), fun p hq => by
      rw [white (by omega), white (by omega)]⟩
    (fun t => by rw [add, add, ← hp (T + t) (by omega)]; congr 1; omega)
    ⟨P, hP, fun t => by rw [add, add, ← hp (T + t) (by omega), Nat.add_assoc]⟩ with ⟨K, hK⟩ | h1 | h1
  · refine jen (eventuallyPeriodic_of_add T ⟨K, P, hP, fun t ht => ?_⟩)
    have := hK t ht
    rw [add, add] at this
    show evol x (T + (t + P)) (-1) = evol x (T + t) (-1)
    rw [this]; congr 1; omega
  · exact jen (eventuallyPeriodic_of_add T (by simpa only [add] using h1))
  · exact jen (eventuallyPeriodic_of_add (T + P) (by simpa only [add] using h1))

/-- **If Rule 30 is tail rigid, then no column of a row with a leftmost black cell is eventually
periodic**, whatever its right side. -/
theorem no_periodic_column (h : TailRigid evol) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) : ¬ EventuallyPeriodic fun t => evol x t i := by
  have := no_periodic_zero h (x := Rule30FiniteConfigs.shiftConfig x i) (lo := lo - i)
    (by show x (lo - i + i) = true; rwa [Int.sub_add_cancel]) (fun p hp => hzero _ (by omega))
  simpa only [Rule30FiniteConfigs.evol_shiftConfig, Int.zero_add] using this

/-- **If Rule 30 is tail rigid, then Problem 1 holds.** -/
theorem problem1_of_tailRigid (h : TailRigid evol) : Rule30Prize.Problem1 := by
  have := no_periodic_column h (x := seed) (lo := 0) (by decide)
    (fun p hp => decide_eq_false (by omega)) 0
  simp only [evol_seed] at this
  exact this

/-- **The constant case.** For every row, if column `0` of Rule 30 is constant, then column `-1` is
constant from some time on. -/
theorem constant_of_constant {x : Int → Bool} {b : Bool} (h : ∀ t, evol x t 0 = b) :
    ∃ T c, ∀ t, T ≤ t → evol x t (-1) = c := by
  have left (t : Nat) := Rule30FiniteConfigs.evol_left x t 0
  cases b
  · obtain ⟨T, c, hc⟩ := Rule30Prize.eventually_const_of_mono (f := fun t => evol x t 1) (T := 0)
      fun t _ h1 => by
        show rule (evol x t 0) (evol x t 1) (evol x t 2) = true
        rw [h t, show evol x t 1 = true from h1]; rfl
    refine ⟨T, c, fun t ht => ?_⟩
    show evol x t (0 - 1) = c
    rw [left, h, h, show evol x t (0 + 1) = c from hc _ ht]
    cases c <;> rfl
  · refine ⟨0, false, fun t _ => ?_⟩
    show evol x t (0 - 1) = false
    rw [left, h, h]; rfl

/-! ### Rule 90 -/

/-- Rule 90 from tick `a` of the triangle of one black cell. -/
theorem run90_r90Cell (a : Nat) : ∀ t i, run90 (r90Cell a) t i = r90Cell (a + t) i
  | 0, _ => rfl
  | t + 1, i => by rw [run90, run90_r90Cell a t, run90_r90Cell a t]; rfl

/-- **Rule 90 is not tail rigid.** The ticks 1 and 2 of its triangle have the black cells `-1, 1` and
`-2, 2`. Column `0` is then white for ever, and column `-1` is black exactly at the ticks `2 ^ k - 2`
and `2 ^ k - 3`. -/
theorem rule90_not_tailRigid : ¬ TailRigid run90 := by
  intro h
  have zero (a t : Nat) : run90 (r90Cell (a + 1)) t 0 = false := by
    rw [run90_r90Cell, Nat.add_right_comm, r90_zero]
  have never (a : Nat) : ¬ EventuallyPeriodic fun t => run90 (r90Cell a) t (-1) := fun h =>
    r90_side_not_periodic (eventuallyPeriodic_of_add a (by simpa only [run90_r90Cell] using h))
  rcases h (r90Cell 1) (r90Cell 2)
    ⟨-2, fun p hp => by rw [r90_outside 1 p (by omega), r90_outside 2 p (by omega)]⟩
    (fun t => by rw [zero 0, zero 1]) ⟨1, by decide, fun t => by rw [zero 0, zero 0]⟩ with ⟨T, e⟩ | e | e
  · have big : T + 2 < 2 ^ (T + 2) := Nat.lt_two_pow_self
    have e := e (2 ^ (T + 2) - 2) (by omega)
    rw [run90_r90Cell, run90_r90Cell, (r90_side _).2 ⟨T + 2, by omega, by omega⟩] at e
    obtain ⟨k, pos, hk⟩ := (r90_side _).1 e.symm
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.pow_succ] at hk big
    rw [Nat.pow_succ] at hk
    omega
  · exact never 1 e
  · exact never 2 e

end Ruliology.CellularAutomata.Rule30TailRigidity
