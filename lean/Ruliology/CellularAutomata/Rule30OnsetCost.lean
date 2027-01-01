module

public import Ruliology.CellularAutomata.Rule30VacuumGapPeriodLocks
public import Ruliology.CellularAutomata.Rule30NineStepQuadruple

/-!
# How far a periodic tail moves out, one tick back at a time

Take rows `X 0, X 1, …`, each one tick before the last, whose far west is spatially periodic. Let `Y j`
be the periodic row that `X j` agrees with far out and `b j ≥ 1` the first depth from which it does
(`Ancestry`). The number `b k` can grow with `k`. A *synchronizing run* is a black run of length `1`
modulo `3`: behind it the earlier row is forced (`Rule30PreimagePeriodLift.reset_block`). For every
number of steps `k`:

* `free_total`: the steps over rows without a synchronizing run together move `b` out by at most `54 k`.
* `gain_total`: the steps at which the spatial period grows together move `b` out by at most `12 k`.
* `onset`: so `b k ≤ b 0 + 54 k` plus the distances from `b j` behind a synchronizing run of `Y j`,
  added over the rows that have one.

The last sum is not bounded here, and nothing is said about the center column. The rows at depth `0` are
free, so the west beside any driven center is covered. `ether_ok` checks the conditions on `Y 0` for the
ether `0110010`, the west beside `0111` with white readings.

**Proof.** Two rows with the same image that differ behind a white cell differ behind every later white
cell, if no synchronizing run comes between (`agree_without_reset`). So over a row without such a run `b`
moves out by at most a black run and one. One tick later that black run is a white gap. A long gap at row
`m` forces an isolated black cell in every row at least `26` ticks later and at most half its length
later (`Rule30VacuumGapPeriodLocks.vacuum_gap_forces_isolatedBlack`), and an isolated black cell is a
synchronizing run. So the cost at `j` is at most `2 (j - i)` for every earlier such row `i ≤ j - 27`.
Sorting the steps into `27` classes gives `54 k` (`charge`). For the period, a synchronizing run keeps it
(`period_of_reset`) and there are at most six doublings in `27` steps
(`Rule30NineStepQuadruple.period_nine_step`), so six classes suffice.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30OnsetCost

open Rule30Jen Rule30Realization Rule30InverseSpatialPeriod Rule30InverseDoublingPause
  Rule30VacuumGapPeriodLocks

set_option autoImplicit false

/-! ### One step back, read toward the west -/

/-- `x` is the row one tick before `y` at the depths `d ≥ 1` (depth `d` is the cell `d` to the left). -/
def Before (x y : Nat → Bool) : Prop :=
  ∀ d, 1 ≤ d → x (d + 1) = xor (y d) (x d || x (d - 1))

/-- A run of `r` black cells between two white cells, the first white cell at depth `d`. -/
def Run (y : Nat → Bool) (d r : Nat) : Prop :=
  y d = false ∧ (∀ s, s < r → y (d + 1 + s) = true) ∧ y (d + 1 + r) = false

/-- No black run from depth `b` on has length `1` modulo `3`. -/
def Free (y : Nat → Bool) (b : Nat) : Prop := ∀ d r, b ≤ d → Run y d r → r % 3 ≠ 1

section Step

variable {x z y : Nat → Bool}

/-- After a white cell at depth `d` the next cell `x (d + 1)` tells everything: it is the OR of the two
cells before it. -/
theorem after_white (h : Before x y) {d : Nat} (hd : 1 ≤ d) (w : y d = false) :
    (x (d + 1) || x d) = x (d + 1) := by
  rw [h d hd, w]; cases x d <;> cases x (d - 1) <;> rfl

/-- The cells behind a white cell, through a black run. -/
theorem through (h : Before x y) {d r : Nat} (hd : 1 ≤ d) (w : y d = false)
    (black : ∀ s, s < r → y (d + 1 + s) = true) :
    ∀ s, s ≤ r → x (d + 1 + s) = (if x (d + 1) then decide (s % 3 = 0) else decide (s % 3 = 1)) ∧
      (x (d + 1 + s) || x (d + s)) =
        (if x (d + 1) then decide (s % 3 ≠ 2) else decide (s % 3 ≠ 0)) := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨by cases x (d + 1) <;> rfl, ?_⟩
    have := after_white h hd w
    rw [show d + 1 + 0 = d + 1 by omega, show d + 0 = d by omega, this]
    cases x (d + 1) <;> rfl
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : x (d + 1 + (s + 1)) = !(x (d + 1 + s) || x (d + s)) := by
      have := h (d + 1 + s) (by omega)
      rw [black s (by omega), show d + 1 + s - 1 = d + s by omega] at this
      rw [show d + 1 + (s + 1) = d + 1 + s + 1 by omega, this]
      cases (x (d + 1 + s) || x (d + s)) <;> rfl
    rw [show d + (s + 1) = d + 1 + s by omega, e, h2, h1]
    rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with m | m | m <;>
      rcases (show (s + 1) % 3 = (s % 3 + 1) % 3 by omega) with m' <;> rw [m] at m' <;>
      cases x (d + 1) <;> simp [m, m']

/-- The cell behind the white cell that ends a run. -/
theorem behind_run (h : Before x y) {d r : Nat} (hd : 1 ≤ d) (run : Run y d r) :
    x (d + 1 + r + 1) = if x (d + 1) then decide (r % 3 ≠ 2) else decide (r % 3 ≠ 0) := by
  rw [h (d + 1 + r) (by omega), run.2.2, show d + 1 + r - 1 = d + r by omega,
    (through h hd run.1 run.2.1 r (Nat.le_refl r)).2]
  simp

/-- Two rows with the same image agree behind a white cell if they agree on the next cell. -/
theorem agree_from (hx : Before x y) (hz : Before z y) {d : Nat} (hd : 1 ≤ d) (w : y d = false)
    (e : x (d + 1) = z (d + 1)) : ∀ n, d + 1 ≤ n → x n = z n := by
  have all : ∀ s, x (d + 1 + s) = z (d + 1 + s) ∧
      (x (d + 1 + s) || x (d + s)) = (z (d + 1 + s) || z (d + s)) := by
    intro s
    induction s with
    | zero =>
      refine ⟨e, ?_⟩
      have a := after_white hx hd w
      have b := after_white hz hd w
      rw [show d + 1 + 0 = d + 1 by omega, show d + 0 = d by omega, a, b, e]
    | succ s ih =>
      have a := hx (d + 1 + s) (by omega)
      have b := hz (d + 1 + s) (by omega)
      rw [show d + 1 + s - 1 = d + s by omega] at a b
      have c : x (d + 1 + (s + 1)) = z (d + 1 + (s + 1)) := by
        rw [show d + 1 + (s + 1) = d + 1 + s + 1 by omega, a, b, ih.2]
      exact ⟨c, by rw [show d + (s + 1) = d + 1 + s by omega, c, ih.1]⟩
  intro n hn
  have := (all (n - (d + 1))).1
  rwa [show d + 1 + (n - (d + 1)) = n by omega] at this

/-- **A synchronizing run.** Behind a black run of length `1` modulo `3` all rows with the same image
agree. -/
theorem agree_behind_reset (hx : Before x y) (hz : Before z y) {d r : Nat} (hd : 1 ≤ d)
    (run : Run y d r) (reset : r % 3 = 1) : ∀ n, d + r + 2 ≤ n → x n = z n := by
  have e : x (d + 1 + r + 1) = z (d + 1 + r + 1) := by
    rw [behind_run hx hd run, behind_run hz hd run, reset]
    cases x (d + 1) <;> cases z (d + 1) <;> rfl
  intro n hn
  exact agree_from hx hz (d := d + 1 + r) (by omega) run.2.2 e n (by omega)

/-- The first white cell at or behind a depth. -/
theorem first_white {b n : Nat} (hn : b ≤ n) (w : y n = false) :
    ∃ i, b ≤ i ∧ i ≤ n ∧ y i = false ∧ ∀ s, b ≤ s → s < i → y s = true := by
  induction n with
  | zero => exact ⟨0, hn, Nat.le_refl 0, w, fun s _ h => absurd h (by omega)⟩
  | succ n ih =>
    by_cases e : ∃ j, b ≤ j ∧ j ≤ n ∧ y j = false
    · obtain ⟨j, hj, hjn, wj⟩ := e
      -- strong induction in disguise: the least white cell below
      have key : ∀ m, m ≤ n → (∃ j, b ≤ j ∧ j ≤ m ∧ y j = false) →
          ∃ i, b ≤ i ∧ i ≤ m ∧ y i = false ∧ ∀ s, b ≤ s → s < i → y s = true := by
        intro m
        induction m with
        | zero =>
          rintro _ ⟨j, h1, h2, h3⟩
          exact ⟨j, h1, h2, h3, fun s _ h => absurd h (by omega)⟩
        | succ m im =>
          rintro hm ⟨j, h1, h2, h3⟩
          by_cases e' : ∃ j, b ≤ j ∧ j ≤ m ∧ y j = false
          · obtain ⟨i, a1, a2, a3, a4⟩ := im (by omega) e'
            exact ⟨i, a1, by omega, a3, a4⟩
          · refine ⟨j, h1, h2, h3, fun s hs hsj => ?_⟩
            cases c : y s
            · exact absurd ⟨s, hs, by omega, c⟩ e'
            · rfl
      obtain ⟨i, a1, a2, a3, a4⟩ := key n (Nat.le_refl n) ⟨j, hj, hjn, wj⟩
      exact ⟨i, a1, by omega, a3, a4⟩
    · refine ⟨n + 1, hn, Nat.le_refl _, w, fun s hs h => ?_⟩
      cases c : y s
      · exact absurd ⟨s, hs, by omega, c⟩ e
      · rfl

/-- **Without a synchronizing run a difference never heals.** So two rows with the same image that agree
far out agree from the first white cell on. -/
theorem agree_without_reset (hx : Before x y) (hz : Before z y) {i : Nat} (hi : 1 ≤ i)
    (w : y i = false) (free : Free y i) (white : ∀ n, ∃ m, n ≤ m ∧ y m = false)
    {far : Nat} (h : ∀ n, far ≤ n → x n = z n) : ∀ n, i + 1 ≤ n → x n = z n := by
  apply Classical.byContradiction
  intro no
  have diff : x (i + 1) ≠ z (i + 1) := fun e => no (agree_from hx hz hi w e)
  have all : ∀ n, ∃ d, n ≤ d ∧ i ≤ d ∧ y d = false ∧ x (d + 1) ≠ z (d + 1) := by
    intro n
    induction n with
    | zero => exact ⟨i, by omega, Nat.le_refl i, w, diff⟩
    | succ n ih =>
      obtain ⟨d, h1, h2, h3, h4⟩ := ih
      obtain ⟨m, hm, wm⟩ := white (d + 1)
      obtain ⟨e, a1, a2, a3, a4⟩ := first_white hm wm
      have run : Run y d (e - (d + 1)) :=
        ⟨h3, fun s hs => a4 _ (by omega) (by omega), by rwa [show d + 1 + (e - (d + 1)) = e by omega]⟩
      have f := free d _ h2 run
      refine ⟨e, by omega, by omega, a3, ?_⟩
      have p := behind_run hx (by omega) run
      have q := behind_run hz (by omega) run
      rw [show d + 1 + (e - (d + 1)) + 1 = e + 1 by omega] at p q
      rw [p, q]
      rcases (show (e - (d + 1)) % 3 = 0 ∨ (e - (d + 1)) % 3 = 2 by omega) with m' | m' <;>
        rw [m'] <;> revert h4 <;> cases x (d + 1) <;> cases z (d + 1) <;> simp
  obtain ⟨d, h1, _, _, h4⟩ := all far
  exact h4 (h (d + 1) (by omega))

end Step

/-! ### Charging separated events -/

/-- `f 0 + ⋯ + f (k - 1)`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total f k + f k

theorem total_add (f g : Nat → Nat) (k : Nat) :
    total (fun j => f j + g j) k = total f k + total g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total, ih]; omega

theorem total_le {f g : Nat → Nat} (k : Nat) (h : ∀ j, j < k → f j ≤ g j) : total f k ≤ total g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih fun j hj => h j (by omega)
    have := h k (by omega)
    simp only [total]; omega

/-- One class of events: the cost of an event is at most twice the time since the event before it. -/
theorem charge_class {c : Nat → Nat} (first : ∀ j, c j ≤ 2 * j + 2)
    (next : ∀ i j, i < j → c i ≠ 0 → c j ≤ 2 * (j - i)) (k : Nat) :
    total c k = 0 ∨ ∃ i, i < k ∧ c i ≠ 0 ∧ total c k ≤ 2 * i + 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [total]
    by_cases z : c k = 0
    · rw [z]
      rcases ih with h | ⟨i, h1, h2, h3⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨i, by omega, h2, by omega⟩
    · refine Or.inr ⟨k, by omega, z, ?_⟩
      rcases ih with h | ⟨i, h1, h2, h3⟩
      · have := first k; omega
      · have := next i k h1 h2; omega

/-- **Charging.** Sort the events into `m` classes. If inside a class the cost of an event is at most
twice the time since the event before it, the costs before `k` add up to at most `2 m k`. -/
theorem charge {c key : Nat → Nat} (first : ∀ j, c j ≤ 2 * j + 2) : ∀ m,
    (∀ i j, i < j → c i ≠ 0 → c j ≠ 0 → key i = key j → key j < m → c j ≤ 2 * (j - i)) → ∀ k,
    total (fun j => if key j < m then c j else 0) k ≤ 2 * m * k := by
  intro m
  induction m with
  | zero =>
    intro _ k
    have : total (fun j => if key j < 0 then c j else 0) k ≤ total (fun _ => 0) k :=
      total_le k fun j _ => by simp
    have z : ∀ k, total (fun _ => 0) k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp only [total, ih]
    rw [z] at this; omega
  | succ m ih =>
    intro next k
    have a := ih (fun i j h ci cj e hk => next i j h ci cj e (by omega)) k
    have b := charge_class (c := fun j => if key j = m then c j else 0)
      (fun j => by split; exact first j; omega)
      (fun i j h ci => by
        split at ci
        · next ei =>
          split
          · next ej =>
            by_cases z : c j = 0
            · omega
            · exact next i j h ci z (by omega) (by omega)
          · omega
        · exact absurd rfl ci) k
    have b' : total (fun j => if key j = m then c j else 0) k ≤ 2 * k := by
      rcases b with h | ⟨i, h1, _, h3⟩ <;> omega
    have s : total (fun j => if key j < m + 1 then c j else 0) k ≤
        total (fun j => (if key j < m then c j else 0) + if key j = m then c j else 0) k :=
      total_le k fun j _ => by
        by_cases h1 : key j < m
        · simp [h1, show key j < m + 1 by omega]
        · by_cases h2 : key j = m
          · simp [h2]
          · simp [h1, h2, show ¬ key j < m + 1 by omega]
    rw [total_add] at s
    have : 2 * (m + 1) * k = 2 * m * k + 2 * k := by rw [Nat.mul_add, Nat.add_mul]
    omega

/-! ### Rows of a backward chain -/

/-- `w` white cells from position `q` on. -/
def White (y : Row) (q : Int) (w : Nat) : Prop := ∀ s : Nat, s < w → y (q + s) = false

theorem step_row (x : Row) (p : Int) : evol x 1 p = xor (x (p - 1)) (x p || x (p + 1)) := rfl

theorem White.next {y : Row} {q : Int} {w : Nat} (h : White y q (w + 2)) :
    White (evol y 1) (q + 1) w := by
  intro s hs
  have a := h s (by omega)
  have b := h (s + 1) (by omega)
  have c := h (s + 2) (by omega)
  rw [step_row, show q + 1 + (s : Int) - 1 = q + s by omega, a,
    show q + 1 + (s : Int) = q + ((s + 1 : Nat) : Int) by omega, b,
    show q + ((s + 1 : Nat) : Int) + 1 = q + ((s + 2 : Nat) : Int) by omega, c]
  rfl

variable {Y : Nat → Row}

theorem white_down (chain : IsBackwardChain Y) : ∀ m w q, White (Y m) q (w + 2 * m) →
    ∃ q', White (Y 0) q' w := by
  intro m
  induction m with
  | zero => intro w q h; exact ⟨q, h⟩
  | succ m ih =>
    intro w q h
    have := White.next (y := Y (m + 1)) (q := q) (w := w + 2 * m) h
    rw [chain m] at this
    exact ih w _ this

theorem period_image {x : Row} {p : Nat} (h : Period x p) : Period (evol x 1) p := by
  intro j
  rw [step_row, step_row, show j + (p : Int) - 1 = j - 1 + p by omega,
    show j + (p : Int) + 1 = j + 1 + p by omega, h, h, h]

theorem period_mul {x : Row} {p : Nat} (h : Period x p) (k : Nat) : Period x (k * p) := by
  induction k with
  | zero => intro j; rw [Nat.zero_mul]; simp
  | succ k ih =>
    intro j
    rw [show j + ((k + 1) * p : Nat) = j + (k * p : Nat) + p by rw [Nat.succ_mul]; omega, h, ih]

/-- Some black run of the row has length `1` modulo `3` (read toward the west). -/
def Reset (y : Row) : Prop :=
  ∃ (a : Int) (r : Nat), r % 3 = 1 ∧ y a = false ∧ (∀ s : Nat, s < r → y (a - 1 - s) = true) ∧
    y (a - 1 - r) = false

theorem Reset.of_isolated {y : Row} {j : Int} (h : IsolatedBlack y j) : Reset y := by
  refine ⟨j + 1, 1, rfl, h.2.2, fun s hs => ?_, ?_⟩
  · rw [show j + 1 - 1 - (s : Int) = j by omega]; exact h.2.1
  · rw [show j + 1 - 1 - ((1 : Nat) : Int) = j - 1 by omega]; exact h.1

/-- The row read toward the west, with depth `1` at position `a`. -/
def west (y : Row) (a : Int) (d : Nat) : Bool := y (a + 1 - d)

theorem before_west {x y : Row} (h : evol x 1 = y) (a : Int) : Before (west x a) (west y a) := by
  intro d hd
  unfold west
  rw [← h, step_row, show a + 1 - ((d + 1 : Nat) : Int) = a + 1 - d - 1 by omega,
    show a + 1 - ((d - 1 : Nat) : Int) = a + 1 - d + 1 by omega]
  cases x (a + 1 - d - 1) <;> cases (x (a + 1 - d) || x (a + 1 - d + 1)) <;> rfl

theorem free_west {y : Row} (h : ¬ Reset y) (a : Int) (b : Nat) : Free (west y a) b := by
  intro d r _ run e
  refine h ⟨a + 1 - d, r, e, run.1, fun s hs => ?_, ?_⟩
  · have := run.2.1 s hs
    unfold west at this
    rwa [show a + 1 - ((d + 1 + s : Nat) : Int) = a + 1 - d - 1 - s by omega] at this
  · have := run.2.2
    unfold west at this
    rwa [show a + 1 - ((d + 1 + r : Nat) : Int) = a + 1 - d - 1 - r by omega] at this

/-- A periodic row with a white cell has white cells arbitrarily far west. -/
theorem white_west {y : Row} {p : Nat} (hp : 0 < p) (per : Period y p) {j : Int} (w : y j = false)
    (a : Int) (n : Nat) : ∃ m, n ≤ m ∧ west y a m = false := by
  let K := n + (j - a).natAbs + 1
  have big : K ≤ K * p := Nat.le_mul_of_pos_right K hp
  have e := period_mul per K (j - ((K * p : Nat) : Int))
  rw [show j - ((K * p : Nat) : Int) + ((K * p : Nat) : Int) = j by omega, w] at e
  refine ⟨(a + 1 - (j - ((K * p : Nat) : Int))).toNat, by omega, ?_⟩
  unfold west
  rw [show a + 1 - (((a + 1 - (j - ((K * p : Nat) : Int))).toNat : Nat) : Int) =
    j - ((K * p : Nat) : Int) by omega]
  exact e.symm

/-- **A synchronizing run keeps the period.** -/
theorem period_of_reset {z : Row} {p P : Nat} (hP : 0 < P) (perP : Period z P)
    (per : Period (evol z 1) p) (reset : Reset (evol z 1)) : Period z p := by
  obtain ⟨a, r, hr, h1, h2, h3⟩ := reset
  have shift : evol (fun i => z (i + p)) 1 = evol z 1 := by
    funext j; rw [translated z p j]; exact per j
  have run : Run (west (evol z 1) a) 1 r := by
    refine ⟨?_, fun s hs => ?_, ?_⟩ <;> unfold west
    · rwa [show a + 1 - ((1 : Nat) : Int) = a by omega]
    · rw [show a + 1 - ((1 + 1 + s : Nat) : Int) = a - 1 - s by omega]; exact h2 s hs
    · rwa [show a + 1 - ((1 + 1 + r : Nat) : Int) = a - 1 - r by omega]
  have agree := agree_behind_reset (before_west shift a) (before_west rfl a) (Nat.le_refl 1) run hr
  intro q
  let K := r + 3 + (q - a).natAbs
  have big : K ≤ K * P := Nat.le_mul_of_pos_right K hP
  have e := agree (a + 1 - (q - ((K * P : Nat) : Int))).toNat (by omega)
  unfold west at e
  rw [show a + 1 - (((a + 1 - (q - ((K * P : Nat) : Int))).toNat : Nat) : Int) =
    q - ((K * P : Nat) : Int) by omega] at e
  have e1 := period_mul perP K (q - ((K * P : Nat) : Int))
  have e2 := period_mul perP K (q - ((K * P : Nat) : Int) + p)
  rw [show q - ((K * P : Nat) : Int) + ((K * P : Nat) : Int) = q by omega] at e1
  rw [show q - ((K * P : Nat) : Int) + p + ((K * P : Nat) : Int) = q + p by omega] at e2
  rw [e1, e2]; exact e

/-- White cells in a periodic row that is not white lie in a gap with a black cell at its right end. -/
theorem gap_of_white {y : Row} {p : Nat} (hp : 0 < p) (per : Period y p) {j : Int} (bl : y j = true)
    {q : Int} {w : Nat} (h : White y q w) : ∃ e, HasVacuumGap y e w := by
  obtain ⟨m, hm, bm⟩ := frequent_of_period hp per bl (q + w)
  have key : ∀ n : Nat, y (q + w + n) = true → ∃ n' : Nat, y (q + w + n') = true ∧
      ∀ s : Nat, s < n' → y (q + w + s) = false := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases e : ∃ s : Nat, s < n ∧ y (q + w + s) = true
      · obtain ⟨s, hs, bs⟩ := e; exact ih s hs bs
      · exact ⟨n, hn, fun s hs => Bool.eq_false_iff.mpr fun c => e ⟨s, hs, c⟩⟩
  obtain ⟨n, bn, wn⟩ := key (m - (q + w)).toNat
    (by rwa [show q + w + (((m - (q + w)).toNat : Nat) : Int) = m by omega])
  refine ⟨q + w + n, bn, fun j h1 h2 => ?_⟩
  by_cases c : j ≤ n
  · have := wn (n - j) (by omega)
    rwa [show q + w + ((n - j : Nat) : Int) = q + w + n - j by omega] at this
  · have := h (w + n - j) (by omega)
    rwa [show q + ((w + n - j : Nat) : Int) = q + w + n - j by omega] at this

/-! ### The setting -/

/-- `Y j` are spatially periodic rows, each the image of the next. `X j` is an actual row read toward the
west, which agrees with `Y j` exactly from depth `b j` on. Nothing is assumed about the rows at depth
`0`, so any boundary may drive them. The last row `Y 0` has an isolated black cell, no three
adjacent white cells and not the period `4`. -/
structure Ancestry (Y : Nat → Row) (X : Nat → Nat → Bool) (b : Nat → Nat) : Prop where
  chain : IsBackwardChain Y
  periodic : ∃ p, 0 < p ∧ Period (Y 0) p
  marker : ∃ i, IsolatedBlack (Y 0) i
  two : ∀ q, ¬ White (Y 0) q 3
  four : ¬ Period (Y 0) 4
  before : ∀ j, Before (X (j + 1)) (X j)
  pos : ∀ j, 1 ≤ b j
  agree : ∀ j d, b j ≤ d → X j d = west (Y j) (-1) d
  least : ∀ j c, 1 ≤ c → (∀ d, c ≤ d → X j d = west (Y j) (-1) d) → b j ≤ c

namespace Ancestry

variable {X : Nat → Nat → Bool} {b : Nat → Nat}

theorem down (h : Ancestry Y X b) (j : Nat) : evol (Y j) j = Y 0 := by
  have := backwardChain_evol Y h.chain j j (Nat.le_refl j)
  rwa [Nat.sub_self] at this

theorem mixed0 (h : Ancestry Y X b) : Nonconstant (Y 0) := by
  obtain ⟨i, h1, h2, _⟩ := h.marker
  exact ⟨i - 1, i, by rw [h1, h2]; decide⟩

theorem mixed (h : Ancestry Y X b) : ∀ j, Nonconstant (Y j)
  | 0 => h.mixed0
  | j + 1 => nonconstant_before (by rw [h.chain j]; exact h.mixed j)

theorem black (h : Ancestry Y X b) (j : Nat) : ∃ i, Y j i = true := by
  obtain ⟨u, v, e⟩ := h.mixed j
  cases hu : Y j u
  · exact ⟨v, by revert e; rw [hu]; cases Y j v <;> simp⟩
  · exact ⟨u, hu⟩

theorem white (h : Ancestry Y X b) (j : Nat) : ∃ i, Y j i = false := by
  obtain ⟨u, v, e⟩ := h.mixed j
  cases hu : Y j u
  · exact ⟨u, hu⟩
  · exact ⟨v, by revert e; rw [hu]; cases Y j v <;> simp⟩

theorem period (h : Ancestry Y X b) (j : Nat) : ∃ p, 0 < p ∧ Period (Y j) p := by
  obtain ⟨p, hp, per⟩ := h.periodic
  exact ⟨2 ^ j * p, Nat.mul_pos (Nat.pow_pos (by decide)) hp,
    period_ancestor (Y j) j hp (by rwa [h.down]) (by rw [h.down]; exact h.mixed0)⟩

theorem not_four (h : Ancestry Y X b) : ∀ j, ¬ Period (Y j) 4
  | 0 => h.four
  | j + 1 => fun e => h.not_four j (by rw [← h.chain j]; exact period_image e)

/-- One step back over a row without a synchronizing run: the onset moves out by at most one more than a
black run of that row. -/
theorem step_free (h : Ancestry Y X b) (j : Nat) (free : ¬ Reset (Y j)) :
    ∃ n q, b (j + 1) ≤ b j + n + 1 ∧ ∀ s : Nat, s < n → Y j (q + s) = true := by
  have hb := h.pos j
  let a : Int := -(b j : Int)
  have wx : ∀ d, west (Y j) a d = west (Y j) (-1) (d + b j - 1) ∨ d = 0 := by
    intro d
    by_cases e : d = 0
    · exact Or.inr e
    · refine Or.inl ?_
      unfold west
      rw [show a + 1 - (d : Int) = -1 + 1 - ((d + b j - 1 : Nat) : Int) by omega]
  have hx : Before (fun d => X (j + 1) (d + b j - 1)) (west (Y j) a) := by
    intro d hd
    have e := h.before j (d + b j - 1) (by omega)
    rcases wx d with w | w
    · rw [w, ← h.agree j _ (by omega)]
      dsimp only
      rw [show d + 1 + b j - 1 = d + b j - 1 + 1 by omega, e,
        show d - 1 + b j - 1 = d + b j - 1 - 1 by omega]
    · omega
  have hz := before_west (h.chain j) a
  obtain ⟨p, hp, per⟩ := h.period j
  obtain ⟨w0, hw0⟩ := h.white j
  have wh := white_west hp per hw0 a
  obtain ⟨m, hm, wm⟩ := wh 1
  obtain ⟨i, h1, _, h3, h4⟩ := first_white hm wm
  have same := agree_without_reset hx hz h1 h3 (free_west free a i) wh (far := b (j + 1) + 1) (by
    intro n hn
    rw [h.agree (j + 1) _ (by omega)]
    unfold west
    rw [show -1 + 1 - ((n + b j - 1 : Nat) : Int) = a + 1 - n by omega])
  refine ⟨i - 1, a + 1 - (i : Int) + 1, ?_, fun s hs => ?_⟩
  · refine Nat.le_trans (h.least (j + 1) (i + b j) (by omega) fun d hd => ?_) (by omega)
    have e := same (d - b j + 1) (by omega)
    rw [show d - b j + 1 + b j - 1 = d by omega] at e
    rw [e]
    unfold west
    rw [show a + 1 - ((d - b j + 1 : Nat) : Int) = -1 + 1 - (d : Int) by omega]
  · have e := h4 (i - 1 - s) (by omega) (by omega)
    unfold west at e
    rwa [show a + 1 - ((i - 1 - s : Nat) : Int) = a + 1 - (i : Int) + 1 + s by omega] at e

/-- Behind a synchronizing run the onset is known. -/
theorem step_reset (h : Ancestry Y X b) (j : Nat) {d r : Nat} (hd : b j ≤ d)
    (run : Run (west (Y j) (-1)) d r) (reset : r % 3 = 1) : b (j + 1) ≤ d + r + 2 := by
  have hb := h.pos j
  have hz := before_west (h.chain j) (-1)
  -- compare from depth `d` on
  have cut : ∀ {x : Nat → Bool}, (∀ e, d ≤ e → x (e + 1) = xor (west (Y j) (-1) e) (x e || x (e - 1))) →
      Before (fun e => x (e + d - 1)) (fun e => west (Y j) (-1) (e + d - 1)) := by
    intro x hx e he
    have := hx (e + d - 1) (by omega)
    dsimp only
    rw [show e + 1 + d - 1 = e + d - 1 + 1 by omega, this,
      show e - 1 + d - 1 = e + d - 1 - 1 by omega]
  have hx := cut (x := X (j + 1)) fun e he => by
    rw [← h.agree j e (by omega)]; exact h.before j e (by omega)
  have hz' := cut (x := west (Y (j + 1)) (-1)) fun e he => hz e (by omega)
  have run' : Run (fun e => west (Y j) (-1) (e + d - 1)) 1 r := by
    refine ⟨?_, fun s hs => ?_, ?_⟩ <;> dsimp only
    · rw [show 1 + d - 1 = d by omega]; exact run.1
    · rw [show 1 + 1 + s + d - 1 = d + 1 + s by omega]; exact run.2.1 s hs
    · rw [show 1 + 1 + r + d - 1 = d + 1 + r by omega]; exact run.2.2
  have same := agree_behind_reset hx hz' (Nat.le_refl 1) run' reset
  refine h.least (j + 1) _ (by omega) fun e he => ?_
  have := same (e - d + 1) (by omega)
  rwa [show e - d + 1 + d - 1 = e by omega] at this

/-- White cells left by a black run one tick later. -/
theorem white_after_black (h : Ancestry Y X b) {j n : Nat} {q : Int}
    (run : ∀ s : Nat, s < n → Y (j + 1) (q + s) = true) : White (Y j) (q + 1) (n - 1) := by
  intro s hs
  have e1 := run s (by omega)
  have e2 := run (s + 1) (by omega)
  rw [← h.chain j, step_row, show q + 1 + (s : Int) - 1 = q + s by omega, e1,
    show q + 1 + (s : Int) = q + ((s + 1 : Nat) : Int) by omega, e2]
  rfl

theorem first_cost (h : Ancestry Y X b) (j : Nat) (free : ¬ Reset (Y j)) :
    b (j + 1) - b j ≤ 2 * j + 2 := by
  obtain ⟨n, q, h1, h2⟩ := h.step_free j free
  cases j with
  | zero => obtain ⟨i, hi⟩ := h.marker; exact absurd (Reset.of_isolated hi) free
  | succ m =>
    have w := h.white_after_black h2
    by_cases big : 3 + 2 * m ≤ n - 1
    · obtain ⟨q', w'⟩ := white_down h.chain m 3 (q + 1) fun s hs => w s (by omega)
      exact absurd w' (h.two q')
    · omega

theorem next_cost (h : Ancestry Y X b) {i j : Nat} (far : i + 27 ≤ j) (fi : ¬ Reset (Y i))
    (fj : ¬ Reset (Y j)) : b (j + 1) - b j ≤ 2 * (j - i) := by
  obtain ⟨n, q, h1, h2⟩ := h.step_free j fj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have w := h.white_after_black h2
  obtain ⟨p, hp, per⟩ := h.period m
  obtain ⟨k, hk⟩ := h.black m
  obtain ⟨e, gap⟩ := gap_of_white hp per hk w
  by_cases big : 2 * (m - i) ≤ n - 1
  · obtain ⟨u, _, _, iso⟩ := vacuum_gap_forces_isolatedBlack (Y m) e (n - 1) (m - i) gap (by omega) big
    rw [backwardChain_evol Y h.chain m (m - i) (by omega), show m - (m - i) = i by omega] at iso
    exact absurd (Reset.of_isolated iso) fi
  · omega

open Classical in
/-- **All steps over rows without a synchronizing run** together move the onset out by at most `54 k`. -/
theorem free_total (h : Ancestry Y X b) (k : Nat) :
    total (fun j => if Reset (Y j) then 0 else b (j + 1) - b j) k ≤ 54 * k := by
  have := charge (c := fun j => if Reset (Y j) then 0 else b (j + 1) - b j) (key := fun j => j % 27)
    (fun j => by split; omega; next f => exact h.first_cost j f) 27
    (fun i j hij ci cj e _ => by
      have fi : ¬ Reset (Y i) := fun r => ci (ite_eq_left r)
      have fj : ¬ Reset (Y j) := fun r => cj (ite_eq_left r)
      rw [ite_eq_right fj]
      exact h.next_cost (by omega) fi fj) k
  refine Nat.le_trans (total_le k fun j _ => ?_) this
  rw [ite_eq_left (Nat.mod_lt j (by decide))]
  exact Nat.le_refl _

/-! ### Doublings of the period -/

/-- The period grows from `Y j` to its predecessor `Y (j + 1)`. -/
def Gain (Y : Nat → Row) (j : Nat) : Prop := ∃ p, 0 < p ∧ Period (Y j) p ∧ ¬ Period (Y (j + 1)) p

theorem free_of_gain (h : Ancestry Y X b) {j : Nat} (g : Gain Y j) : ¬ Reset (Y j) := by
  obtain ⟨p, _, per, no⟩ := g
  obtain ⟨P, hP, perP⟩ := h.period (j + 1)
  intro r
  exact no (period_of_reset hP perP (by rwa [h.chain j]) (by rwa [h.chain j]))

/-- The least period. -/
def Least (y : Row) (l : Nat) : Prop := 0 < l ∧ Period y l ∧ ∀ p, 0 < p → Period y p → l ∣ p

theorem exists_least {y : Row} {p : Nat} (hp : 0 < p) (per : Period y p) : ∃ l, Least y l := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases e : ∃ q, 0 < q ∧ Period y q ∧ q < p
    · obtain ⟨q, h1, h2, h3⟩ := e; exact ih q h3 h1 h2
    · refine ⟨p, hp, per, fun q hq pq => ?_⟩
      have m : Period y (q % p) := by
        intro j
        have a := period_mul per (q / p) (j + ((q % p : Nat) : Int))
        have d := Nat.div_add_mod q p
        rw [Nat.mul_comm] at d
        rw [← a, show j + ((q % p : Nat) : Int) + ((q / p * p : Nat) : Int) = j + q by omega]
        exact pq j
      by_cases z : q % p = 0
      · exact Nat.dvd_of_mod_eq_zero z
      · exact absurd ⟨q % p, by omega, m, Nat.mod_lt q hp⟩ e

open Classical in
/-- The number of doublings before step `j`. -/
noncomputable def gains (Y : Nat → Row) (j : Nat) : Nat := total (fun i => if Gain Y i then 1 else 0) j

theorem gains_succ_of (j : Nat) (g : Gain Y j) : gains Y (j + 1) = gains Y j + 1 := by
  simp [gains, total, g]

theorem gains_succ_le (j : Nat) : gains Y j ≤ gains Y (j + 1) := by
  simp only [gains, total]; omega

theorem gains_mono {i j : Nat} (hij : i ≤ j) : gains Y i ≤ gains Y j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (gains_succ_le j)

/-- Each doubling at least doubles the least period. -/
theorem least_grows (h : Ancestry Y X b) {s l : Nat} (hl : Least (Y s) l) : ∀ n l', Least (Y (s + n)) l' →
    l * 2 ^ gains Y (s + n) ≤ l' * 2 ^ gains Y s := by
  intro n
  induction n with
  | zero =>
    intro l' h'
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd h'.1 (hl.2.2 l' h'.1 h'.2.1))
  | succ n ih =>
    intro l' h'
    obtain ⟨p, hp, per⟩ := h.period (s + n)
    obtain ⟨m, hm⟩ := exists_least hp per
    have a := ih m hm
    have im : Period (Y (s + n)) l' := by rw [← h.chain (s + n)]; exact period_image h'.2.1
    obtain ⟨u, hu⟩ := hm.2.2 l' h'.1 im
    have u0 : 0 < u := by
      cases u with
      | zero => rw [Nat.mul_zero] at hu; have := h'.1; omega
      | succ u => omega
    by_cases g : Gain Y (s + n)
    · have u2 : 2 ≤ u := by
        apply Classical.byContradiction
        intro c
        rw [show u = 1 by omega, Nat.mul_one] at hu
        obtain ⟨p, hp, pp, no⟩ := g
        obtain ⟨v, hv⟩ := hm.2.2 p hp pp
        apply no
        rw [hv, Nat.mul_comm, ← hu]
        exact period_mul h'.2.1 v
      rw [show s + (n + 1) = s + n + 1 by omega, gains_succ_of _ g, Nat.pow_succ, hu]
      calc l * (2 ^ gains Y (s + n) * 2) = l * 2 ^ gains Y (s + n) * 2 := by rw [Nat.mul_assoc]
        _ ≤ m * 2 ^ gains Y s * 2 := Nat.mul_le_mul_right 2 a
        _ ≤ m * 2 ^ gains Y s * u := Nat.mul_le_mul_left _ u2
        _ = m * u * 2 ^ gains Y s := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u]
    · have e : gains Y (s + n + 1) = gains Y (s + n) := by simp [gains, total, g]
      rw [show s + (n + 1) = s + n + 1 by omega, e, hu]
      calc l * 2 ^ gains Y (s + n) ≤ m * 2 ^ gains Y s := a
        _ ≤ m * 2 ^ gains Y s * u := Nat.le_mul_of_pos_right _ u0
        _ = m * u * 2 ^ gains Y s := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u]

/-- At most two doublings in nine steps (`Rule30NineStepQuadruple.period_nine_step`). -/
theorem gains_nine (h : Ancestry Y X b) (s : Nat) : gains Y (s + 9) ≤ gains Y s + 2 := by
  obtain ⟨p, hp, per⟩ := h.period s
  obtain ⟨l, hl⟩ := exists_least hp per
  obtain ⟨p', hp', per'⟩ := h.period (s + 9)
  obtain ⟨l', hl'⟩ := exists_least hp' per'
  have ev : evol (Y (s + 9)) 9 = Y s := by
    have := backwardChain_evol Y h.chain (s + 9) 9 (by omega)
    rwa [show s + 9 - 9 = s by omega] at this
  have four : Period (Y (s + 9)) (4 * l) :=
    Rule30NineStepQuadruple.period_nine_step hl.1 (by rw [ev]; exact hl.2.1)
      (by rw [ev]; exact h.mixed s) (by rw [ev]; exact h.not_four s)
  have small : l' ≤ 4 * l :=
    Nat.le_of_dvd (by have := hl.1; omega) (hl'.2.2 _ (by have := hl.1; omega) four)
  have a := h.least_grows hl 9 l' hl'
  have c : l * 2 ^ gains Y (s + 9) ≤ l * 2 ^ (gains Y s + 2) := by
    refine Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_of_eq ?_))
    rw [Nat.pow_add, Nat.mul_comm 4 l, Nat.mul_assoc, Nat.mul_comm 4]
  exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_mul_le_mul_left c hl.1)

open Classical in
/-- **All doublings of the period** together move the onset out by at most `12 k`. -/
theorem gain_total (h : Ancestry Y X b) (k : Nat) :
    total (fun j => if Gain Y j then b (j + 1) - b j else 0) k ≤ 12 * k := by
  have := charge (c := fun j => if Gain Y j then b (j + 1) - b j else 0)
    (key := fun j => gains Y j % 6)
    (fun j => by
      by_cases g : Gain Y j
      · rw [ite_eq_left g]; exact h.first_cost j (h.free_of_gain g)
      · rw [ite_eq_right g]; omega) 6
    (fun i j hij ci cj e _ => by
      have gi : Gain Y i := Classical.byContradiction fun r => ci (ite_eq_right r)
      have gj : Gain Y j := Classical.byContradiction fun r => cj (ite_eq_right r)
      rw [ite_eq_left gj]
      refine h.next_cost ?_ (h.free_of_gain gi) (h.free_of_gain gj)
      apply Classical.byContradiction
      intro c
      have a1 := gains_succ_of i gi
      have a2 := gains_mono (Y := Y) (show i + 1 ≤ j by omega)
      have a3 := gains_succ_of j gj
      have a4 := gains_mono (Y := Y) (show j + 1 ≤ i + 9 + 9 + 9 by omega)
      have a5 := h.gains_nine i
      have a6 := h.gains_nine (i + 9)
      have a7 := h.gains_nine (i + 9 + 9)
      omega) k
  refine Nat.le_trans (total_le k fun j _ => ?_) this
  rw [ite_eq_left (Nat.mod_lt _ (by decide))]
  exact Nat.le_refl _

open Classical in
/-- **The onset.** If `w j` reaches from the onset `b j` behind some synchronizing run of `Y j` whenever
there is one, the onset after `k` steps is at most `b 0 + 54 k` plus the sum of the `w j`. -/
theorem onset (h : Ancestry Y X b) {w : Nat → Nat}
    (reach : ∀ j, Reset (Y j) → ∃ d r, b j ≤ d ∧ r % 3 = 1 ∧ Run (west (Y j) (-1)) d r ∧
      d + r + 2 ≤ b j + w j) (k : Nat) : b k ≤ b 0 + 54 * k + total w k := by
  have one : ∀ k, b k ≤ b 0 + total (fun j => if Reset (Y j) then 0 else b (j + 1) - b j) k + total w k := by
    intro k
    induction k with
    | zero => exact Nat.le_add_right _ _
    | succ k ih =>
      simp only [total]
      by_cases r : Reset (Y k)
      · obtain ⟨d, n, h1, h2, h3, h4⟩ := reach k r
        have := h.step_reset k h1 h3 h2
        rw [ite_eq_left r]; omega
      · rw [ite_eq_right r]; omega
  have := one k
  have := h.free_total k
  omega

end Ancestry

/-! ### The ether -/

/-- The row `0110010` repeated, read toward the west from depth `0`: the west beside a center that has
read `0111` with a white right neighbor at every white tick for ever. -/
def ether : Row := fun p => decide ((-p) % 7 = 1 ∨ (-p) % 7 = 2 ∨ (-p) % 7 = 5)

theorem ether_ok : Period ether 7 ∧ IsolatedBlack ether (-5) ∧ (∀ q, ¬ White ether q 3) ∧
    ¬ Period ether 4 := by
  refine ⟨fun j => ?_, ⟨by decide, by decide, by decide⟩, fun q h => ?_, fun h => ?_⟩
  · unfold ether
    rw [show (-(j + ((7 : Nat) : Int))) % 7 = (-j) % 7 by omega]
  · have a := of_decide_eq_false (h 0 (by decide))
    have b := of_decide_eq_false (h 1 (by decide))
    have c := of_decide_eq_false (h 2 (by decide))
    omega
  · exact absurd (h (-1)) (by decide)

end Rule30OnsetCost
end Ruliology.CellularAutomata
