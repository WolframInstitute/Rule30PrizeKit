module

public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30SelfCopy
public import Ruliology.CellularAutomata.Rule30Rule210Clock
public import Ruliology.CellularAutomata.Rule30CenterRuns

/-!
# Tail rigidity and self rigidity: sufficient conditions for Problem 1 that fail for rule 90

`TailRigid E`, for the evolution `E` of a rule on the line: if two rows are equal far to the left and
have the same column `0`, and this column is periodic, then their columns `-1` are equal from some time
on, or one of these is eventually periodic. The right sides of the rows are arbitrary.

`SelfRigid E` asks this only for a row and its own later row: if column `0` repeats with period `P`, and
the row `P` ticks later is equal far to the left, then column `-1` is eventually periodic.

* `selfRigid_of_tailRigid`: self rigidity follows from tail rigidity.
* `no_periodic_column`, `problem1_of_selfRigid`: if Rule 30 is self rigid, then no column of any row
  with a leftmost black cell is eventually periodic; in particular Problem 1 holds. The row is the row
  at the time `T` from which the column repeats. It and the row `P` ticks later are white far to the
  left, and by Jen's theorem column `-1` contradicts self rigidity. `problem1_of_tailRigid` follows.
* `settles_of_bounded`: for Rule 30 the conclusion of `SelfRigid` holds if the two rows are equal at one
  cell left of `0` from some tick on. What is open is a difference that visits every cell left of `0` at
  arbitrarily late ticks.
* `constant_of_constant`: for every row of Rule 30, if column `0` is constant, then column `-1` is
  constant from some time on. So both conditions hold for constant columns.
* `west`, `run_west`, `run_diag`: one-step difference transport when two rows share the OR on
  `p, p + 1`, agreement across the whole western triangle `s + k ≤ r` beside a shared black run of
  length `r` (including tick `t + r`), and explicit closing-diagonal colors `s + k = r` (inside
  the run `s + k < r` is `Rule30CenterRuns.black_triangle_evol`). Thus in `SelfRigid`, what remains
  open is a periodic column with both colors and a difference visiting every cell left of `0` at
  arbitrarily late ticks while avoiding the triangle beside each black run.
* `fixed`, `same_column_other_left`: the white row and the odd-black stripe are fixed by Rule 30,
  sharing column `0` and differing in column `-1` at every tick. Thus `TailRigid` needs its
  far-left hypothesis, and while Rule 30 is rapidly left expansive at width 2 (J. Kopra,
  arXiv:2202.13809, Definitions 3.1 and 3.4), width-1 left expansivity fails for arbitrary rows at
  every delay and lookahead (neither fixed point has a leftmost black cell, by
  `Rule30FiniteConfigs.no_column_eventually_constant`; for left-edged rows see
  `Rule30TraceMerge.no_left_recovery_from_eventual_finiteness`).
* `rule90_not_selfRigid`, `rule90_not_tailRigid`, `rule90_partner`: rule 90 has neither. The ticks
  1 and 2 of its triangle show it, and under rule 90 every row `x` has a partner `y` equal left of
  `-1` at `t = 0` with the same column `0` (including rows with an all-black column `0`, such as
  `(110)^∞`), whose column `-1` differs from `x`'s at and only at the ticks `2 ^ k - 2` (`k ≥ 1`).

**Whether Rule 30 is tail rigid or self rigid is open.** For rows that are white far to the left each
condition is equivalent to the conclusion of `no_periodic_column` (if that holds, a periodic column `0`
leaves only the empty row, whose column `-1` is constant). Everything that the conditions ask beyond it
concerns rows with black cells arbitrarily far to the left.

The theorems on rule 90 are a test for proofs: an argument that uses only what Rule 30 shares with rule 90
(the new cell is the left cell xor a function of the other two) cannot prove either condition.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TailRigidity

open Rule30Jen (EventuallyPeriodic rule)
open Rule30Realization (evol seed evol_seed)
open Rule30Rule210Clock (run90 run90_xor)
open Rule30SingleRowComplexity (r90Cell)
open Rule30SelfCopy (r90_zero r90_outside r90_side r90_side_not_periodic)
open Rule30FiniteConfigs (evol_left)
open Rule30CenterRuns (black_triangle_evol ev)

/-- Two rows equal far to the left, with the same periodic column `0`, have columns `-1` that are equal
from some time on, unless one of these is eventually periodic. -/
def TailRigid (E : (Int → Bool) → Nat → Int → Bool) : Prop :=
  ∀ x y : Int → Bool, (∃ n : Int, ∀ p, p < n → x p = y p) → (∀ t, E x t 0 = E y t 0) →
    (∃ P, 0 < P ∧ ∀ t, E x (t + P) 0 = E x t 0) →
    (∃ T, ∀ t, T ≤ t → E x t (-1) = E y t (-1)) ∨
      EventuallyPeriodic (fun t => E x t (-1)) ∨ EventuallyPeriodic fun t => E y t (-1)

/-- If column `0` repeats with period `P`, and the row is equal to the row `P` ticks later far to the left, then
column `-1` is eventually periodic. -/
def SelfRigid (E : (Int → Bool) → Nat → Int → Bool) : Prop :=
  ∀ (x : Int → Bool) (P : Nat), 0 < P → (∀ t, E x (t + P) 0 = E x t 0) →
    (∃ n : Int, ∀ p, p < n → E x P p = x p) → EventuallyPeriodic fun t => E x t (-1)

theorem eventuallyPeriodic_of_add {f : Nat → Bool} (a : Nat)
    (h : EventuallyPeriodic fun t => f (a + t)) : EventuallyPeriodic f := by
  obtain ⟨T, P, hP, h⟩ := h
  refine ⟨a + T, P, hP, fun t ht => ?_⟩
  have := h (t - a) (by omega)
  simp only at this
  rwa [show a + (t - a + P) = t + P by omega, show a + (t - a) = t by omega] at this

/-- Self rigidity is weaker than tail rigidity, for every evolution that can be continued from any row. -/
theorem selfRigid_of_tailRigid {E : (Int → Bool) → Nat → Int → Bool} (add : ∀ x a t i, E (E x a) t i = E x (a + t) i)
    (h : TailRigid E) : SelfRigid E := by
  intro x P hP per ⟨n, far⟩
  rcases h x (E x P) ⟨n, fun p hp => (far p hp).symm⟩ (fun t => by rw [add, Nat.add_comm, per]) ⟨P, hP, per⟩
    with ⟨T, e⟩ | e | e
  · exact ⟨T, P, hP, fun t ht => by
      have := e t ht
      rw [add, Nat.add_comm] at this
      exact this.symm⟩
  · exact e
  · exact eventuallyPeriodic_of_add P (by simpa only [add] using e)

/-! ### Rule 30 -/

private theorem evol_add (x : Int → Bool) (a t : Nat) (i : Int) : evol (evol x a) t i = evol x (a + t) i :=
  congrFun (Rule30FiniteRoots.evol_add x a t) i

/-- If Rule 30 is self rigid, then column `0` of a row with a leftmost black cell never repeats. -/
theorem no_periodic_zero (h : SelfRigid evol) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) : ¬ EventuallyPeriodic fun t => evol x t 0 := by
  rintro ⟨T, P, hP, per⟩
  have white {t : Nat} {p : Int} := Rule30FiniteConfigs.evol_eq_false_of_lt hzero t p
  refine Rule30FiniteConfigs.jen hlo hzero (-1) 0 (by decide) ⟨eventuallyPeriodic_of_add T ?_, T, P, hP, per⟩
  have := h (evol x T) P hP (fun t => by rw [evol_add, evol_add, ← Nat.add_assoc]; exact per _ (by omega))
    ⟨lo - (T + P : Nat), fun p hp => by rw [evol_add, white (by omega), white (by omega)]⟩
  simpa only [evol_add] using this

/-- **If Rule 30 is self rigid, then no column of a row with a leftmost black cell is eventually
periodic**, whatever its right side. -/
theorem no_periodic_column (h : SelfRigid evol) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) : ¬ EventuallyPeriodic fun t => evol x t i := by
  have := no_periodic_zero h (x := Rule30FiniteConfigs.shiftConfig x i) (lo := lo - i)
    (by show x (lo - i + i) = true; rwa [Int.sub_add_cancel]) (fun p hp => hzero _ (by omega))
  simpa only [Rule30FiniteConfigs.evol_shiftConfig, Int.zero_add] using this

/-- **If Rule 30 is self rigid, then Problem 1 holds.** -/
theorem problem1_of_selfRigid (h : SelfRigid evol) : Rule30Prize.Problem1 := by
  have := no_periodic_column h (x := seed) (lo := 0) (by decide)
    (fun p hp => decide_eq_false (by omega)) 0
  simp only [evol_seed] at this
  exact this

/-- **If Rule 30 is tail rigid, then Problem 1 holds.** -/
theorem problem1_of_tailRigid (h : TailRigid evol) : Rule30Prize.Problem1 :=
  problem1_of_selfRigid (selfRigid_of_tailRigid evol_add h)

/-- **The bounded case.** If column `0` repeats with period `P`, and the rows `t` and `t + P` are equal at one cell
`-K - 1` from tick `T` on, then every column from `-K` to `-1` is eventually periodic. -/
theorem settles_of_bounded {x : Int → Bool} {P K T : Nat} (hP : 0 < P) (per : ∀ t, evol x (t + P) 0 = evol x t 0)
    (far : ∀ t, T ≤ t → evol x (t + P) (-(K : Int) - 1) = evol x t (-(K : Int) - 1)) :
    ∀ m, m < K → EventuallyPeriodic fun t => evol x t (-(K : Int) + m)
  | 0, _ => by
    have := Rule30FiniteConfigs.between_periodic (x := x) (j := -(K : Int) - 1) (k := 0) (by omega)
      ⟨T, P, hP, far⟩ ⟨0, P, hP, fun t _ => per t⟩
    rwa [show -(K : Int) - 1 + 1 = -(K : Int) + (0 : Nat) by omega] at this
  | m + 1, h => by
    have := Rule30FiniteConfigs.between_periodic (x := x) (by omega) (settles_of_bounded hP per far m (by omega))
      ⟨0, P, hP, fun t _ => per t⟩
    rwa [show -(K : Int) + m + 1 = -(K : Int) + (m + 1 : Nat) by omega] at this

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

/-- One step to the left: where two rows have the same OR on `p, p + 1`, their difference at
`p - 1` equals their difference at `p` one tick later. -/
theorem west {x y : Int → Bool} {t : Nat} {p : Int}
    (same : (evol x t p || evol x t (p + 1)) = (evol y t p || evol y t (p + 1))) :
    xor (evol x t (p - 1)) (evol y t (p - 1)) = xor (evol x (t + 1) p) (evol y (t + 1) p) := by
  rw [evol_left, evol_left, same]
  cases evol x (t + 1) p <;> cases evol y (t + 1) p <;>
    cases (evol y t p || evol y t (p + 1)) <;> rfl

/-- **Black-run western agreement.** Two rows that agree on column `i` over `[t, t + r]` across a
black run of length `r` (`evol x (t + j) i = true` for `j < r`) agree on the whole triangle
`s + k ≤ r` to its left. -/
theorem run_west {x y : Int → Bool} {i : Int} {t r : Nat}
    (same : ∀ j, j ≤ r → evol x (t + j) i = evol y (t + j) i)
    (black : ∀ j, j < r → evol x (t + j) i = true) :
    ∀ k s, s + k ≤ r → evol x (t + s) (i - (k : Int)) = evol y (t + s) (i - (k : Int))
  | 0, s, h => by simpa using same s (by omega)
  | k + 1, s, h => by
    have e (z : Int → Bool) : evol z (t + s) (i - ((k + 1 : Nat) : Int)) =
        xor (evol z (t + (s + 1)) (i - (k : Int)))
          (evol z (t + s) (i - (k : Int)) || evol z (t + s) (i - (k : Int) + 1)) := by
      have := evol_left z (t + s) (i - (k : Int))
      rwa [show i - (k : Int) - 1 = i - ((k + 1 : Nat) : Int) by omega,
        show t + s + 1 = t + (s + 1) by omega] at this
    rw [e x, e y, run_west same black k (s + 1) (by omega),
      run_west same black k s (by omega)]
    cases k with
    | zero =>
      have hy : evol y (t + s) (i - ((0 : Nat) : Int)) = true := by
        simpa using (same s (by omega)).symm.trans (black s (by omega))
      rw [hy]; simp
    | succ m =>
      rw [show i - ((m + 1 : Nat) : Int) + 1 = i - (m : Int) by omega,
        run_west same black m s (by omega)]

/-- Along the closing diagonal `s + k = r` of a black run of length `r` at column `i`, each cell is
the color `evol x (t + r) i` right after the run, flipped when `k` is odd. (Inside the run,
`s + k < r`, the colors are `Rule30CenterRuns.black_triangle_evol`.) -/
theorem run_diag {x : Int → Bool} {i : Int} {t r : Nat}
    (black : ∀ j, j < r → evol x (t + j) i = true) :
    ∀ k s, s + k = r →
      evol x (t + s) (i - (k : Int)) = xor (evol x (t + r) i) (decide (k % 2 = 1))
  | 0, s, h => by
    rw [show t + s = t + r by omega]
    simp
  | k + 1, s, h => by
    have e : evol x (t + s) (i - ((k + 1 : Nat) : Int)) =
        xor (evol x (t + (s + 1)) (i - (k : Int)))
          (evol x (t + s) (i - (k : Int)) || evol x (t + s) (i - (k : Int) + 1)) := by
      have := evol_left x (t + s) (i - (k : Int))
      rwa [show i - (k : Int) - 1 = i - ((k + 1 : Nat) : Int) by omega,
        show t + s + 1 = t + (s + 1) by omega] at this
    have hor : (evol x (t + s) (i - (k : Int)) || evol x (t + s) (i - (k : Int) + 1)) = true := by
      have h1 := black_triangle_evol x i t r black k (t + s) (by omega) (by omega)
      cases k with
      | zero =>
        simp [Int.sub_zero] at h1
        simp [Int.sub_zero, h1, Rule30CenterRuns.ev_zero]
      | succ m =>
        have h2 := black_triangle_evol x i t r black m (t + s) (by omega) (by omega)
        rw [show i - ((m + 1 : Nat) : Int) + 1 = i - (m : Int) by omega, h1, h2,
          Rule30CenterRuns.ev_succ]
        cases ev m <;> rfl
    rw [e, run_diag black k (s + 1) (by omega), hor]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk | hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp [hk, hk1]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp [hk, hk1]

/-- A fixed row of Rule 30 stays equal to itself at every tick. -/
theorem fixed {x : Int → Bool} (h : ∀ p, rule (x (p - 1)) (x p) (x (p + 1)) = x p) :
    ∀ t p, evol x t p = x p
  | 0, _ => rfl
  | t + 1, p => by rw [evol, fixed h t, fixed h t, fixed h t, h]

/-- **Two fixed rows with the same column `0` and different columns `-1` at every tick.** The
white row and the odd-black stripe show why `TailRigid` needs its far-left agreement hypothesis,
and why width-1 left expansivity (J. Kopra, arXiv:2202.13809, Definition 3.1; Rule 30 has width 2
under Definitions 3.1 and 3.4) fails for arbitrary rows at every delay and lookahead. Neither row
has a leftmost black cell (`Rule30FiniteConfigs.no_column_eventually_constant`); for left-edged
rows see `Rule30TraceMerge.no_left_recovery_from_eventual_finiteness`. -/
theorem same_column_other_left :
    ∃ x y : Int → Bool, ∀ t, evol x t 0 = evol y t 0 ∧ evol x t (-1) ≠ evol y t (-1) := by
  refine ⟨fun _ => false, fun p => decide (p % 2 = 1), fun t => ?_⟩
  rw [fixed (x := fun _ => false) (fun _ => rfl), fixed (x := fun _ => false) (fun _ => rfl)]
  have h (p : Int) :
      rule (decide ((p - 1) % 2 = 1)) (decide (p % 2 = 1)) (decide ((p + 1) % 2 = 1)) =
        decide (p % 2 = 1) := by
    rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with e | e
    · simp [rule, e, show (p - 1) % 2 = 1 by omega, show (p + 1) % 2 = 1 by omega]
    · simp [rule, e, show (p - 1) % 2 = 0 by omega]
  rw [fixed h, fixed h]; decide

/-! ### Rule 90 -/

/-- Rule 90 from tick `a` of the triangle of one black cell. -/
theorem run90_r90Cell (a : Nat) : ∀ t i, run90 (r90Cell a) t i = r90Cell (a + t) i
  | 0, _ => rfl
  | t + 1, i => by rw [run90, run90_r90Cell a t, run90_r90Cell a t]; rfl

/-- **Rule 90 is not self rigid.** The ticks 1 and 2 of its triangle have the black cells `-1, 1` and `-2, 2`. Column `0`
is then white for ever, and column `-1` is black exactly at the ticks `2 ^ k - 2`. -/
theorem rule90_not_selfRigid : ¬ SelfRigid run90 := by
  intro h
  have zero (t : Nat) : run90 (r90Cell 1) t 0 = false := by rw [run90_r90Cell, Nat.add_comm, r90_zero]
  have := h (r90Cell 1) 1 (by decide) (fun t => by rw [zero, zero])
    ⟨-2, fun p hp => by rw [run90_r90Cell, r90_outside 2 p (by omega), r90_outside 1 p (by omega)]⟩
  exact r90_side_not_periodic (eventuallyPeriodic_of_add 1 (by simpa only [run90_r90Cell] using this))

/-- **Rule 90 is not tail rigid.** -/
theorem rule90_not_tailRigid : ¬ TailRigid run90 := fun h =>
  rule90_not_selfRigid (selfRigid_of_tailRigid Rule30Rule210Clock.run90_add h)

/-- **Rule 90 partner.** Every row `x` has a partner `y` equal left of `-1` at `t = 0` and sharing
column `0` at every tick (for example an all-black column `0`, as in `p ↦ decide (p % 3 ≠ 2)`),
whose column `-1` differs from `x`'s at and only at the ticks `2 ^ k - 2` (`k ≥ 1`). -/
theorem rule90_partner (x : Int → Bool) :
    ∃ y : Int → Bool, (∀ p, p < -1 → y p = x p) ∧
      (∀ t, run90 y t 0 = run90 x t 0) ∧
      ∀ t, run90 y t (-1) ≠ run90 x t (-1) ↔ ∃ k, 0 < k ∧ t + 2 = 2 ^ k := by
  refine ⟨fun p => xor (x p) (r90Cell 1 p),
    fun p hp => by simp [r90_outside 1 p (by omega)], fun t => ?_, fun t => ?_⟩
  · rw [run90_xor, run90_r90Cell, Nat.add_comm, r90_zero, Bool.xor_false]
  · rw [run90_xor, run90_r90Cell, show t + 2 = 1 + t + 1 by omega, ← r90_side]
    cases run90 x t (-1) <;> cases r90Cell (1 + t) (-1) <;> simp

end Ruliology.CellularAutomata.Rule30TailRigidity
