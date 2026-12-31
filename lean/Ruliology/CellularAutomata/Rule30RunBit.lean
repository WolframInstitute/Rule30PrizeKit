module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# One bit beside each black run

Take any column `i` of any Rule 30 evolution and a black run of that column that starts at tick `s`.
Let `e` be the color of the right neighbor at tick `s`. No period, no leftmost black cell and no
assumption on other runs is used.

* `inside`: at tick `s + j` of the run, and at the first tick after it, the right neighbor is white if
  `j` is odd and `e` is black, or `j` is even and `e` is white. In the other two cases one of the two
  cells right of the column is black.
* `next_run`: if a run of length `L` has `e` black and `L` even, or `e` white and `L` odd, then one of
  the two cells right of the column is black at every tick of the next white run, and the next black
  run has `e` black.
* `after_run`: otherwise the right neighbor is white at the first tick after the run.
* `odd_odd`: two consecutive black runs of odd length do not both have `e` white.
* `even_even`: beside runs of even length `e` stays black once it is black.
* `fold`: where `inside` makes the right neighbor white, the two neighbors of the column differ exactly
  if the run ends at that tick.

**Proof.** Write `r` for the right neighbor and `r'` for the cell after it. Beside a black cell,
`r ∨ r'` makes `r` white one tick later, and a white `r` gives `r ∨ r'` one tick later. Beside a white
cell, `r ∨ r'` makes `r` black one tick later.

`Rule30RunTransitions` has the two steps beside a black cell (`pp_or`, `pp_zero`) and their iteration
through one black run (`pp_odd`, `pp_even`) for the center of the single black cell. Here they hold for
every column and row, and `next_run` links one run to the next. The laws do not exclude any center
column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30RunBit

open Rule30Jen Rule30Realization

set_option autoImplicit false

/-- One of the two cells right of column `i` is black at tick `t`. -/
def Near (x : Int → Bool) (i : Int) (t : Nat) : Prop :=
  (evol x t (i + 1) || evol x t (i + 2)) = true

theorem right (x : Int → Bool) (i : Int) (t : Nat) :
    evol x (t + 1) (i + 1) = xor (evol x t i) (evol x t (i + 1) || evol x t (i + 2)) := by
  change rule (evol x t (i + 1 - 1)) (evol x t (i + 1)) (evol x t (i + 1 + 1)) = _
  rw [show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  rfl

theorem second (x : Int → Bool) (i : Int) (t : Nat) :
    evol x (t + 1) (i + 2) = xor (evol x t (i + 1)) (evol x t (i + 2) || evol x t (i + 3)) := by
  change rule (evol x t (i + 2 - 1)) (evol x t (i + 2)) (evol x t (i + 2 + 1)) = _
  rw [show i + 2 - 1 = i + 1 by omega, show i + 2 + 1 = i + 3 by omega]
  rfl

theorem left (x : Int → Bool) (i : Int) (t : Nat) :
    evol x t (i - 1) = xor (evol x (t + 1) i) (evol x t i || evol x t (i + 1)) := by
  change _ = xor (rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1))) _
  unfold rule
  cases evol x t (i - 1) <;> cases evol x t i <;> cases evol x t (i + 1) <;> rfl

variable {x : Int → Bool} {i : Int} {t : Nat}

/-! ### Three steps -/

theorem white_of_near (c : evol x t i = true) (h : Near x i t) : evol x (t + 1) (i + 1) = false := by
  rw [right, c, h]; rfl

theorem near_of_white (c : evol x t i = true) (h : evol x t (i + 1) = false) : Near x i (t + 1) := by
  rw [Near, right, second, c, h]
  cases evol x t (i + 2) <;> simp

theorem black_of_near (c : evol x t i = false) (h : Near x i t) : evol x (t + 1) (i + 1) = true := by
  rw [right, c, h]; rfl

theorem near_of_black (h : evol x t (i + 1) = true) : Near x i t := by
  rw [Near, h]; rfl

/-! ### One run -/

variable {s L m : Nat}

/-- **Inside a black run.** The color `e` at the first tick decides at which ticks the right neighbor
is white. The case `j = L` is the first tick after the run. -/
theorem inside (run : ∀ k, k < L → evol x (s + k) i = true) : ∀ j, j ≤ L →
    if evol x s (i + 1) = decide (j % 2 = 0) then Near x i (s + j)
    else evol x (s + j) (i + 1) = false := by
  intro j
  induction j with
  | zero =>
    intro _
    split
    · next h => exact near_of_black h
    · next h => exact Bool.eq_false_iff.mpr h
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have c := run j (by omega)
    rw [← Nat.add_assoc]
    have flip : decide ((j + 1) % 2 = 0) = !decide (j % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one j with g | g
      · simp [g, show (j + 1) % 2 = 1 by omega]
      · simp [g, show (j + 1) % 2 = 0 by omega]
    rw [flip]
    revert h
    cases evol x s (i + 1) <;> cases decide (j % 2 = 0) <;> intro h
    · exact white_of_near c h
    · exact near_of_white c h
    · exact near_of_white c h
    · exact white_of_near c h

/-- **After a run**, first case: the right neighbor is white at the first tick. -/
theorem after_run (run : ∀ k, k < L → evol x (s + k) i = true)
    (h : evol x s (i + 1) ≠ decide (L % 2 = 0)) : evol x (s + L) (i + 1) = false := by
  have := inside run L (Nat.le_refl _)
  rwa [ite_eq_right h] at this

/-- One of the next two cells stays black through a white run, and the next run starts with a black
right neighbor. -/
theorem through_white (h : Near x i t) (white : ∀ k, k < m → evol x (t + k) i = false) :
    (∀ k, k ≤ m → Near x i (t + k)) ∧ (0 < m → evol x (t + m) (i + 1) = true) := by
  have all : ∀ k, k ≤ m → Near x i (t + k) := by
    intro k
    induction k with
    | zero => intro _; exact h
    | succ k ih => intro hk; exact near_of_black (black_of_near (white k (by omega)) (ih (by omega)))
  refine ⟨all, fun pos => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact black_of_near (white k (by omega)) (all k (by omega))

/-- **After a run**, second case: `e` is black and the length even, or `e` is white and the length
odd. Then the next run has `e` black. -/
theorem next_run (run : ∀ k, k < L → evol x (s + k) i = true)
    (h : evol x s (i + 1) = decide (L % 2 = 0)) (white : ∀ k, k < m → evol x (s + L + k) i = false) :
    (∀ k, k ≤ m → Near x i (s + L + k)) ∧ (0 < m → evol x (s + L + m) (i + 1) = true) := by
  have := inside run L (Nat.le_refl _)
  rw [ite_eq_left h] at this
  exact through_white this white

/-- Two consecutive black runs, the first of odd length, do not both start with a white right neighbor. -/
theorem odd_odd (run : ∀ k, k < L → evol x (s + k) i = true) (odd : L % 2 = 1) (pos : 0 < m)
    (white : ∀ k, k < m → evol x (s + L + k) i = false) :
    evol x s (i + 1) = true ∨ evol x (s + L + m) (i + 1) = true := by
  cases h : evol x s (i + 1)
  · exact Or.inr ((next_run run (by rw [h, odd]; rfl) white).2 pos)
  · exact Or.inl rfl

/-- Beside a run of even length a black `e` is followed by a black `e`. -/
theorem even_even (run : ∀ k, k < L → evol x (s + k) i = true) (even : L % 2 = 0) (pos : 0 < m)
    (white : ∀ k, k < m → evol x (s + L + k) i = false) (h : evol x s (i + 1) = true) :
    evol x (s + L + m) (i + 1) = true :=
  (next_run run (by rw [h, even]; rfl) white).2 pos

/-- Where the right neighbor is known to be white, the neighbors differ exactly if the column is white
one tick later. -/
theorem fold (run : ∀ k, k < L → evol x (s + k) i = true) {j : Nat} (hj : j < L)
    (h : evol x s (i + 1) ≠ decide (j % 2 = 0)) :
    xor (evol x (s + j) (i - 1)) (evol x (s + j) (i + 1)) = !evol x (s + j + 1) i := by
  have := inside run j (Nat.le_of_lt hj)
  rw [ite_eq_right h] at this
  rw [left, run j hj, this]
  cases evol x (s + j + 1) i <;> rfl

end Rule30RunBit
end Ruliology.CellularAutomata
