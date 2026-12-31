module

public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30AlmostEveryLeft

/-!
# Tail rigidity: a sufficient condition for Problem 1 that fails for rule 90

`TailRigid E`, for the evolution `E` of a rule on the line: if two rows are equal far to the left and
have the same column `0`, and this column is periodic, then their columns `-1` are equal from some time
on, or one of these is eventually periodic. The right sides of the rows are arbitrary.

* `no_periodic_column`, `problem1_of_tailRigid`: if Rule 30 is tail rigid, then no column of any row
  with a leftmost black cell is eventually periodic; in particular Problem 1 holds. The two rows are
  the rows at the times `T` and `T + P` of one evolution. Both are white far to the left, and by Jen's
  theorem their columns `-1` contradict tail rigidity.
* `periodic_of_constant`: the conclusion holds, for every row of Rule 30, if column `0` is constant.
* `rule90_not_tailRigid`: rule 90 is not tail rigid. Two rows with two black cells each show it.

**Whether Rule 30 is tail rigid is open**; it is a statement about all rows, so it asks for more than
Problem 1. The last theorem is a test for proofs: an argument that uses only what Rule 30 shares with
rule 90 (the new cell is the left cell xor a function of the other two) cannot prove it.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TailRigidity

open Rule30Jen (EventuallyPeriodic rule)
open Rule30Realization (evol seed evol_seed)
open Rule30AlmostEveryLeft (evol90)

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
eventually periodic. -/
theorem periodic_of_constant {x : Int → Bool} {b : Bool} (h : ∀ t, evol x t 0 = b) :
    EventuallyPeriodic fun t => evol x t (-1) := by
  have left (t : Nat) := Rule30FiniteConfigs.evol_left x t 0
  cases b
  · obtain ⟨T, c, hc⟩ := Rule30Prize.eventually_const_of_mono (f := fun t => evol x t 1) (T := 0)
      fun t _ h1 => by
        show rule (evol x t 0) (evol x t 1) (evol x t 2) = true
        rw [h t, show evol x t 1 = true from h1]; rfl
    refine ⟨T, 1, by omega, fun t ht => ?_⟩
    show evol x (t + 1) (0 - 1) = evol x t (0 - 1)
    rw [left, left, h, h, h, show evol x (t + 1) (0 + 1) = c from hc _ (by omega),
      show evol x t (0 + 1) = c from hc _ ht]
  · refine ⟨0, 1, by omega, fun t _ => ?_⟩
    show evol x (t + 1) (0 - 1) = evol x t (0 - 1)
    rw [left, left, h, h, h]; rfl

/-! ### Rule 90 -/

/-- Rule 90 on the cells `1, 2, 3, ...` beside a white cell, started from cell `1`. -/
def half : Nat → Nat → Bool
  | 0, p => p == 1
  | _ + 1, 0 => false
  | t + 1, p + 1 => xor (half t p) (half t (p + 2))

/-- The row with the black cells `-1` and `1`. -/
def pair (p : Int) : Bool := p.natAbs == 1

theorem half_zero : ∀ t, half t 0 = false
  | 0 => rfl
  | _ + 1 => rfl

/-- The row `pair` stays symmetric, and its halves evolve by `half`. -/
theorem evol90_pair : ∀ (t : Nat) (p : Int), evol90 pair t p = half t p.natAbs
  | 0, _ => rfl
  | t + 1, p => by
    show xor (evol90 pair t (p - 1)) (evol90 pair t (p + 1)) = _
    rw [evol90_pair t, evol90_pair t]
    rcases Int.lt_trichotomy p 0 with h | rfl | h
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, p = -(n + 1 : Nat) := ⟨(-p - 1).toNat, by omega⟩
      rw [show (-((n + 1 : Nat) : Int) - 1).natAbs = n + 2 by omega,
        show (-((n + 1 : Nat) : Int) + 1).natAbs = n by omega,
        show (-((n + 1 : Nat) : Int)).natAbs = n + 1 by omega, Bool.xor_comm]; rfl
    · exact Bool.xor_self _
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, p = (n + 1 : Nat) := ⟨(p - 1).toNat, by omega⟩
      rw [show (((n + 1 : Nat) : Int) - 1).natAbs = n by omega,
        show (((n + 1 : Nat) : Int) + 1).natAbs = n + 2 by omega,
        show ((n + 1 : Nat) : Int).natAbs = n + 1 by omega]; rfl

theorem evol90_add (x : Int → Bool) (a : Nat) : ∀ t p, evol90 (evol90 x a) t p = evol90 x (a + t) p
  | 0, _ => rfl
  | t + 1, p => by
    show xor (evol90 _ t (p - 1)) (evol90 _ t (p + 1)) =
      xor (evol90 x (a + t) (p - 1)) (evol90 x (a + t) (p + 1))
    rw [evol90_add x a t, evol90_add x a t]

/-- At a time `t` the cells `p` of the same parity as `t` are white. -/
theorem half_parity : ∀ t p, (t + p) % 2 = 0 → half t p = false
  | 0, p, h => beq_false_of_ne (by omega)
  | _ + 1, 0, _ => rfl
  | t + 1, p + 1, h => by
    show xor (half t p) (half t (p + 2)) = false
    rw [half_parity t p (by omega), half_parity t (p + 2) (by omega)]; rfl

/-- Every second row, on every second cell, is the same picture again. -/
theorem half_double : ∀ t p, half (2 * t + 1) (2 * p) = half t p
  | 0, p => by
    cases p with
    | zero => rfl
    | succ p => cases p <;> simp [half, Nat.mul_add]
  | t + 1, 0 => rfl
  | t + 1, p + 1 => by
    show xor (xor (half (2 * t + 1) (2 * p)) (half (2 * t + 1) (2 * (p + 1))))
      (xor (half (2 * t + 1) (2 * (p + 1))) (half (2 * t + 1) (2 * (p + 2)))) =
        xor (half t p) (half t (p + 2))
    rw [half_double t p, half_double t (p + 2)]
    cases half t p <;> cases half (2 * t + 1) (2 * (p + 1)) <;> cases half t (p + 2) <;> rfl

/-- Column `1` at time `2 t + 2` is column `1` at time `t`. -/
theorem half_one (t : Nat) : half (2 * t + 2) 1 = half t 1 := by
  show xor (half (2 * t + 1) (2 * 0)) (half (2 * t + 1) (2 * 1)) = _
  rw [half_double, half_double, half_zero, Bool.false_xor]

/-- Column `1` is black at arbitrarily late times (`0, 2, 6, 14, ...`). -/
theorem half_often : ∀ N, ∃ t, N ≤ t ∧ half t 1 = true
  | 0 => ⟨0, Nat.le_refl _, rfl⟩
  | N + 1 => by
    obtain ⟨t, h1, h2⟩ := half_often N
    exact ⟨2 * t + 2, by omega, by rw [half_one, h2]⟩

theorem half_not_periodic : ¬ EventuallyPeriodic fun t => half t 1 := by
  rintro ⟨T, P, hP, h⟩
  replace h : ∀ t, T ≤ t → half (t + P) 1 = half t 1 := h
  induction P using Nat.strongRecOn with
  | ind P ih =>
    obtain ⟨t, h1, h2⟩ := half_often T
    have even (s : Nat) (hs : half s 1 = true) : s % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one s with e | e
      · exact e
      · rw [half_parity s 1 (by omega)] at hs; cases hs
    have e1 := even t h2
    have e2 := even (t + P) ((h t h1).trans h2)
    refine ih (P / 2) (by omega) (by omega) fun s hs => ?_
    show half (s + P / 2) 1 = half s 1
    rw [← half_one, ← half_one s, ← h (2 * s + 2) (by omega)]
    congr 1; omega

/-- **Rule 90 is not tail rigid.** The rows with black cells `-1, 1` and `-2, 2` have a white column `0`
for ever; their columns `-1` are not eventually periodic and differ at arbitrarily late times. -/
theorem rule90_not_tailRigid : ¬ TailRigid evol90 := by
  intro h
  have zero (t : Nat) : evol90 pair t 0 = false := by rw [evol90_pair]; exact half_zero t
  have one (t : Nat) : evol90 pair t (-1) = half t 1 := evol90_pair t (-1)
  rcases h pair (evol90 pair 1) ⟨-2, fun p hp => by
      rw [evol90_pair, half_big (by omega)]; exact beq_false_of_ne (by omega)⟩
    (fun t => by rw [evol90_add, zero, zero]) ⟨1, by omega, fun t => by rw [zero, zero]⟩ with
    ⟨T, hT⟩ | h1 | h1
  · obtain ⟨t, h1, h2⟩ := half_often T
    have := hT t h1
    rw [evol90_add, one, one, h2] at this
    have e : t % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one t with e | e
      · exact e
      · rw [half_parity t 1 (by omega)] at h2; cases h2
    rw [half_parity (1 + t) 1 (by omega)] at this
    cases this
  · exact half_not_periodic (by simpa only [one] using h1)
  · exact half_not_periodic (eventuallyPeriodic_of_add 1 (by simpa only [evol90_add, one] using h1))
where
  half_big {p : Nat} (hp : 2 < p) : half 1 p = false := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    show xor (q == 1) (q + 2 == 1) = false
    rw [beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; rfl

end Ruliology.CellularAutomata.Rule30TailRigidity
