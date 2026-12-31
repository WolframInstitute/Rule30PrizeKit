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

* `free_total`: the steps over rows without a synchronizing run together move `b` out by at most `6 k`.
* `gain_total`: the steps at which the spatial period grows together move `b` out by at most `4 k`.
* `onset`: so `b k ≤ b 0 + 6 k` plus the distances from `b j` behind a synchronizing run of `Y j`,
  added over the rows that have one.

The last sum is not bounded here, and nothing is said about the center column. The rows at depth `0` are
free, so the west beside any driven center is covered. `ether_ok` checks the conditions on `Y 0` for the
ether `0110010`, the west beside `0111` with white readings.

**Proof.** Two rows with the same image that differ behind a white cell differ behind every later white
cell, if no synchronizing run comes between (`agree_without_reset`). So over a row without such a run `b`
moves out by at most a black run and one. One tick later that black run is a white gap, which closes by
one cell at each end per tick. The cells at its right edge follow a rule of their own
(`Rule30VacuumGapPeriodLocks.Q`) and show a synchronizing run at every tick from the eighth on
(`Gap.late`). At its left edge there is one at every second tick. So three rows without such a run that
follow while the gap is open lie at ticks of one parity below `8`. Read the whole periodic row from the gap
to its next copy, each tick one cell behind the tick before it (`feed`). A finite list of states shows that
the reading never gets back to white (`marks_closed`), so at most two rows without such a run can follow
(`Gap.two`). The cost at `j` is then at most `2 (j - i)` if `i` is the third such row before `j`, and
sorting these rows into three classes gives `6 k` (`charge`). For the period, a synchronizing run keeps it
(`period_of_reset`) and there are at most two doublings in nine steps
(`Rule30NineStepQuadruple.period_nine_step`), so two classes suffice.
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

open Classical in
/-- The number of `i < j` with `P i`. -/
noncomputable def count (P : Nat → Prop) (j : Nat) : Nat := total (fun i => if P i then 1 else 0) j

theorem count_succ {P : Nat → Prop} {j : Nat} (g : P j) : count P (j + 1) = count P j + 1 := by
  simp [count, total, g]

theorem count_succ_not {P : Nat → Prop} {j : Nat} (g : ¬ P j) : count P (j + 1) = count P j := by
  simp [count, total, g]

theorem count_mono (P : Nat → Prop) {i j : Nat} (hij : i ≤ j) : count P i ≤ count P j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · have := ih (by omega)
      by_cases g : P j
      · rw [count_succ g]; omega
      · rw [count_succ_not g]; exact this

/-- The last event before `j`. -/
theorem count_last (P : Nat → Prop) : ∀ j, 0 < count P j → ∃ i, i < j ∧ P i ∧ count P i + 1 = count P j
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | j + 1, h => by
    by_cases g : P j
    · exact ⟨j, by omega, g, (count_succ g).symm⟩
    · rw [count_succ_not g] at h ⊢
      obtain ⟨i, h1, h2, h3⟩ := count_last P j h
      exact ⟨i, by omega, h2, h3⟩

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

/-! ### The two edges of a white gap -/

/-- Exactly `w` white cells between two black cells, the right one at `b`. -/
def Gap (y : Row) (b : Int) (w : Nat) : Prop :=
  y b = true ∧ y (b - 1 - w) = true ∧ ∀ j : Nat, 1 ≤ j → j ≤ w → y (b - j) = false

theorem Gap.exists {y : Row} {p : Nat} (hp : 0 < p) (per : Period y p) {b : Int} {w : Nat}
    (h : HasVacuumGap y b w) : ∃ W, w ≤ W ∧ Gap y b W := by
  have key : ∀ n : Nat, y (b - 1 - n) = true → ∃ W : Nat, y (b - 1 - W) = true ∧
      ∀ j : Nat, 1 ≤ j → j ≤ W → y (b - j) = false := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases e : ∃ s : Nat, s < n ∧ y (b - 1 - s) = true
      · obtain ⟨s, hs, bs⟩ := e; exact ih s hs bs
      · refine ⟨n, hn, fun j h1 h2 => Bool.eq_false_iff.mpr fun c => e ⟨j - 1, by omega, ?_⟩⟩
        rwa [show b - 1 - ((j - 1 : Nat) : Int) = b - j by omega]
  have back : y (b - p) = true := by
    have := per (b - p)
    rw [show b - (p : Int) + p = b by omega, h.1] at this
    exact this.symm
  obtain ⟨W, h1, h2⟩ := key (p - 1) (by rwa [show b - 1 - ((p - 1 : Nat) : Int) = b - p by omega])
  refine ⟨W, ?_, h.1, h1, h2⟩
  apply Classical.byContradiction
  intro c
  have := h.2 (W + 1) (by omega) (by omega)
  rw [show b - ((W + 1 : Nat) : Int) = b - 1 - W by omega, h1] at this
  exact absurd this (by decide)

theorem Gap.next {y : Row} {b : Int} {w : Nat} (h : Gap y b (w + 2)) :
    Gap (evol y 1) (b - 1) w := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun j j1 j2 => ?_⟩ <;> rw [step_row]
  · have a := h3 1 (by omega) (by omega)
    have c := h3 2 (by omega) (by omega)
    rw [show b - 1 - 1 = b - ((2 : Nat) : Int) by omega, c,
      show b - 1 = b - ((1 : Nat) : Int) by omega, a,
      show b - ((1 : Nat) : Int) + 1 = b by omega, h1]
    rfl
  · have a := h3 (w + 2) (by omega) (by omega)
    have c := h3 (w + 1) (by omega) (by omega)
    rw [show b - 1 - 1 - (w : Int) - 1 = b - 1 - ((w + 2 : Nat) : Int) by omega, h2,
      show b - 1 - 1 - (w : Int) = b - ((w + 2 : Nat) : Int) by omega, a,
      show b - ((w + 2 : Nat) : Int) + 1 = b - ((w + 1 : Nat) : Int) by omega, c]
    rfl
  · have a := h3 (j + 2) (by omega) (by omega)
    have c := h3 (j + 1) (by omega) (by omega)
    have d := h3 j j1 (by omega)
    rw [show b - 1 - (j : Int) - 1 = b - ((j + 2 : Nat) : Int) by omega, a,
      show b - 1 - (j : Int) = b - ((j + 1 : Nat) : Int) by omega, c,
      show b - ((j + 1 : Nat) : Int) + 1 = b - j by omega, d]
    rfl

/-- The first eight bits show a black run of length `1` modulo `3` between two white cells. -/
def Sync (n : Nat) : Prop :=
  ∃ u, u < 8 ∧ ∃ r, r < 8 ∧ u + r < 8 ∧ r % 3 = 1 ∧ (u = 0 ∨ n.testBit (u - 1) = false) ∧
    (∀ s, s < r → n.testBit (u + s) = true) ∧ n.testBit (u + r) = false

instance (n : Nat) : Decidable (Sync n) := by unfold Sync; infer_instance

/-- From tick `8` on the eight cells alternate between two states that show such a run. -/
theorem edge_late : ∀ n, n < 256 → n % 2 = 1 →
    Sync (iterQ 8 8 n) ∧ Sync (iterQ 8 9 n) ∧ iterQ 8 10 n = iterQ 8 8 n := by decide +kernel

theorem sync_late {n : Nat} (hn : n < 256) (odd : n % 2 = 1) :
    ∀ t, Sync (iterQ 8 (8 + t) n) ∧ Sync (iterQ 8 (8 + t + 1) n) ∧ iterQ 8 (8 + t + 2) n = iterQ 8 (8 + t) n
  | 0 => edge_late n hn odd
  | t + 1 => by
    obtain ⟨a, c, e⟩ := sync_late hn odd t
    refine ⟨c, ?_, congrArg (Q 8) e⟩
    rw [show 8 + (t + 1) + 1 = 8 + t + 2 by omega, e]; exact a

/-- The eight cells from the right edge of a gap on, one tick later. -/
theorem Gap.collar {y : Row} {b : Int} {w : Nat} (g : Gap y b (w + 2)) :
    packCollar (evol y 1) (b - 1) 8 = Q 8 (packCollar y b 8) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · have a := g.2.2 1 (by omega) (by omega)
    have c := g.2.2 2 (by omega) (by omega)
    rw [testBit_packCollar _ _ 8 k hk, testBit_Q 8 _ k hk, testBit_packCollar _ _ 8 k hk]
    change rule (y (b - 1 + k - 1)) (y (b - 1 + k)) (y (b - 1 + k + 1)) = _
    have l1 : (if 1 ≤ k then (packCollar y b 8).testBit (k - 1) else false) = y (b - 1 + k) := by
      by_cases e : 1 ≤ k
      · rw [ite_eq_left e, testBit_packCollar _ _ 8 _ (by omega)]
        exact congrArg y (by omega)
      · rw [ite_eq_right e, ← a]
        exact congrArg y (by omega)
    have l2 : (if 2 ≤ k then (packCollar y b 8).testBit (k - 2) else false) = y (b - 1 + k - 1) := by
      by_cases e : 2 ≤ k
      · rw [ite_eq_left e, testBit_packCollar _ _ 8 _ (by omega)]
        exact congrArg y (by omega)
      · rw [ite_eq_right e]
        rcases (show k = 0 ∨ k = 1 by omega) with e | e <;> subst e
        · rw [← c]; exact congrArg y (by omega)
        · rw [← a]; exact congrArg y (by omega)
    rw [l1, l2, show b - 1 + (k : Int) + 1 = b + k by omega]
  · have small : ∀ n, n < 2 ^ 8 → n.testBit k = false := fun n hn =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [small _ (packCollar_lt _ _ 8), small (Q 8 _) (Nat.mod_lt _ (by decide))]

theorem Gap.sync {y : Row} {b : Int} {w : Nat} (g : Gap y b (w + 1)) (s : Sync (packCollar y b 8)) : Reset y := by
  obtain ⟨u, _, r, _, hur, hr, left, black, right⟩ := s
  have h : ∀ k, k < 8 → (packCollar y b 8).testBit k = y (b + k) := testBit_packCollar y b 8
  refine ⟨b + ((u + r : Nat) : Int), r, hr, by rw [← h _ hur]; exact right, fun s hs => ?_, ?_⟩
  · rw [show b + ((u + r : Nat) : Int) - 1 - s = b + ((u + (r - 1 - s) : Nat) : Int) by omega,
      ← h _ (by omega)]
    exact black _ (by omega)
  · rcases left with e | e
    · have := g.2.2 1 (by omega) (by omega)
      rw [← this]; exact congrArg y (by omega)
    · by_cases z : u = 0
      · have := g.2.2 1 (by omega) (by omega)
        rw [← this]; exact congrArg y (by omega)
      · rw [h _ (by omega)] at e
        rw [← e]; exact congrArg y (by omega)

/-- At a row without a synchronizing run the cell left of the gap is black behind the edge. -/
theorem Gap.left_black {y : Row} {b : Int} {w : Nat} (g : Gap y b (w + 1)) (free : ¬ Reset y) :
    y (b - 1 - ((w + 1 : Nat) : Int) - 1) = true := by
  cases e : y (b - 1 - ((w + 1 : Nat) : Int) - 1)
  · refine absurd (Reset.of_isolated (j := b - 1 - ((w + 1 : Nat) : Int)) ⟨e, g.2.1, ?_⟩) free
    have := g.2.2 (w + 1) (by omega) (by omega)
    rw [← this]; exact congrArg y (by omega)
  · rfl

/-- A gap of more than `2 t` cells, `t` ticks later: the edges have moved `t` cells inward, the cells at
the right edge follow `iterQ 8`, and the cell behind the left edge has changed at every tick. -/
theorem Gap.after (y : Row) (b : Int) : ∀ t w, Gap y b (w + 2 * t) →
    Gap (evol y t) (b - t) w ∧ packCollar (evol y t) (b - t) 8 = iterQ 8 t (packCollar y b 8) ∧
      evol y t (b - t - 1 - w - 1) = xor (decide (t % 2 = 1)) (y (b - 1 - ((w + 2 * t : Nat) : Int) - 1)) := by
  intro t
  induction t with
  | zero =>
    intro w g
    rw [show b - ((0 : Nat) : Int) = b by omega]
    refine ⟨g, (Nat.mod_eq_of_lt (packCollar_lt y b 8)).symm, ?_⟩
    show y _ = xor false (y _)
    rw [Bool.false_xor]; exact congrArg y (by omega)
  | succ t ih =>
    intro w g
    obtain ⟨g', l', d⟩ := ih (w + 2) (by rwa [show w + 2 + 2 * t = w + 2 * (t + 1) by omega])
    have e : evol y (t + 1) = evol (evol y t) 1 := rfl
    rw [e, show b - ((t + 1 : Nat) : Int) = b - t - 1 by omega]
    refine ⟨g'.next, by rw [g'.collar, l']; rfl, ?_⟩
    have a := g'.2.1
    rw [step_row, show b - (t : Int) - 1 - 1 - w - 1 = b - t - 1 - ((w + 2 : Nat) : Int) by omega, a,
      Bool.true_or, d, show w + 2 + 2 * t = w + 2 * (t + 1) by omega]
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with m | m <;>
      simp [m, show (t + 1) % 2 = 1 - t % 2 by omega]

/-- **A gap of more than `2 t` cells gives a synchronizing run `t` ticks later, if `t ≥ 8`.** -/
theorem Gap.late {y : Row} {b : Int} {t w : Nat} (g : Gap y b w) (ht : 8 ≤ t) (hw : 2 * t < w) :
    Reset (evol y t) := by
  obtain ⟨g', l', _⟩ := Gap.after y b t (w - 2 * t - 1 + 1)
    (by rwa [show w - 2 * t - 1 + 1 + 2 * t = w by omega])
  refine g'.sync ?_
  have odd : packCollar y b 8 % 2 = 1 := by
    have e := testBit_packCollar y b 8 0 (by omega)
    rw [show b + ((0 : Nat) : Int) = b by omega, g.1, Nat.testBit_zero] at e
    exact of_decide_eq_true e
  have := (sync_late (packCollar_lt y b 8) odd (t - 8)).1
  rwa [show 8 + (t - 8) = t by omega, ← l'] at this

/-! ### Reading a row from one gap to the next -/

/-- The black run that ends at `p` has length `k` modulo `3` (`k = 0` at a white cell). -/
def RunAt (y : Row) (p : Int) (k : Nat) : Prop :=
  ∃ r : Nat, r % 3 = k ∧ y (p - r) = false ∧ ∀ s : Nat, s < r → y (p - s) = true

/-- The next length modulo `3`, at a cell of color `c`. -/
def count3 (c : Bool) (k : Nat) : Nat := if c then (k + 1) % 3 else 0

theorem RunAt.white {y : Row} {p : Int} (h : y p = false) : RunAt y p 0 :=
  ⟨0, rfl, by simpa using h, fun s hs => by omega⟩

theorem RunAt.zero {y : Row} {p : Int} {k : Nat} (r : RunAt y p k) (h : y p = false) : k = 0 := by
  obtain ⟨r, e, _, bl⟩ := r
  cases r with
  | zero => exact e.symm
  | succ r => have := bl 0 (by omega); simp [h] at this

theorem RunAt.next {y : Row} {p : Int} {k : Nat} (free : ¬ Reset y) (h : RunAt y p k) :
    (y (p + 1) = false → k ≠ 1) ∧ RunAt y (p + 1) (count3 (y (p + 1)) k) := by
  obtain ⟨r, e, w, bl⟩ := h
  refine ⟨fun c hk => free ⟨p + 1, r, by omega, c, fun s hs => ?_, ?_⟩, ?_⟩
  · rw [show p + 1 - 1 - (s : Int) = p - s by omega]; exact bl s hs
  · rw [show p + 1 - 1 - (r : Int) = p - r by omega]; exact w
  · cases c : y (p + 1)
    · exact RunAt.white c
    · refine ⟨r + 1, by simp [count3]; omega, ?_, fun s hs => ?_⟩
      · rw [show p + 1 - ((r + 1 : Nat) : Int) = p - r by omega]; exact w
      · cases s with
        | zero => simpa using c
        | succ s =>
          rw [show p + 1 - ((s + 1 : Nat) : Int) = p - s by omega]; exact bl s (by omega)

/-- What is kept of the ticks after the first, each read one cell behind the tick before it. An entry holds
the last two cells of the tick before, and the length modulo `3` of the present black run. -/
abbrev Memory := List (Bool × Bool × Nat)

/-- Read one more cell `c`. The marked ticks may not finish a run of length `1` modulo `3`. -/
def feed : List Bool → Bool → Memory → Option Memory
  | m :: ms, c, (l, s, k) :: r =>
    if m && !(xor s (l || c)) && k == 1 then none
    else (feed ms (xor s (l || c)) r).map ((c, l, if m then count3 (xor s (l || c)) k else 0) :: ·)
  | _, _, _ => some []

def Fits : Row → Int → List Bool → Memory → Prop
  | y, p, m :: ms, (l, s, k) :: r => l = y p ∧ s = y (p - 1) ∧
      (if m then RunAt (evol y 1) (p - 1) k else k = 0) ∧ Fits (evol y 1) (p - 1) ms r
  | _, _, [], [] => True
  | _, _, _, _ => False

/-- The marked ticks have no synchronizing run. -/
def Marked : Row → List Bool → Prop
  | y, m :: ms => (m = true → ¬ Reset (evol y 1)) ∧ Marked (evol y 1) ms
  | _, [] => True

theorem Fits.next : ∀ {ms : List Bool} {y : Row} {p : Int} {r : Memory}, Marked y ms → Fits y p ms r →
    ∃ r', feed ms (y (p + 1)) r = some r' ∧ Fits y (p + 1) ms r'
  | [], _, _, [], _, _ => ⟨[], rfl, trivial⟩
  | [], _, _, _ :: _, _, h => h.elim
  | _ :: _, _, _, [], _, h => h.elim
  | m :: ms, y, p, (l, s, k) :: r, mk, h => by
    obtain ⟨hl, hs, hk, hr⟩ := h
    have d : xor s (l || y (p + 1)) = evol y 1 (p - 1 + 1) := by
      rw [hl, hs, step_row, show p - 1 + 1 = p by omega]
    obtain ⟨r', e, f⟩ := Fits.next mk.2 hr
    simp only [feed, d, e]
    have back : p + 1 - 1 = p - 1 + 1 := by omega
    cases m with
    | false => exact ⟨_, rfl, rfl, by rw [hl]; exact congrArg y (by omega), rfl, by rw [back]; exact f⟩
    | true =>
      have n := RunAt.next (mk.1 rfl) hk
      have no : (true && !(evol y 1 (p - 1 + 1)) && k == 1) = false := by
        cases c : evol y 1 (p - 1 + 1)
        · simpa using n.1 c
        · rfl
      rw [no]
      exact ⟨_, rfl, rfl, by rw [hl]; exact congrArg y (by omega), by rw [back]; exact n.2, by rw [back]; exact f⟩

/-- Inside a gap all memory is white. -/
def blank (ms : List Bool) : Memory := ms.map fun _ => (false, false, 0)

theorem Gap.fits : ∀ {ms : List Bool} {y : Row} {b : Int} {w : Nat}, Gap y b w → 2 * ms.length < w →
    ∀ r, Fits y (b - 1) ms r ↔ r = blank ms
  | [], _, _, _, _, _, [] => ⟨fun _ => rfl, fun _ => trivial⟩
  | [], _, _, _, _, _, _ :: _ => ⟨fun h => h.elim, fun h => by cases h⟩
  | _ :: _, _, _, _, _, _, [] => ⟨fun h => h.elim, fun h => by cases h⟩
  | m :: ms, y, b, w, g, hw, (l, s, k) :: r => by
    rw [List.length_cons] at hw
    obtain ⟨w, rfl⟩ : ∃ v, w = v + 2 := ⟨w - 2, by omega⟩
    have ih := Gap.fits (ms := ms) g.next (by omega) r
    have a : y (b - 1) = false := g.2.2 1 (by omega) (by omega)
    have c : y (b - 1 - 1) = false := by
      have := g.2.2 2 (by omega) (by omega)
      rwa [show b - ((2 : Nat) : Int) = b - 1 - 1 by omega] at this
    have d : evol y 1 (b - 1 - 1) = false := g.next.2.2 1 (by omega) (by omega)
    simp only [Fits, a, c, ih, blank, List.map_cons, List.cons.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2, ?_⟩, h4⟩
      cases m with
      | false => exact h3
      | true => exact RunAt.zero h3 d
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h2, ?_, h4⟩
      cases m with
      | false => exact h3
      | true => rw [h3]; exact RunAt.white d

/-- The memory of all ticks: the run at the first tick, which is always marked, and the later ticks. -/
def feedAll (ms : List Bool) (c : Bool) (st : Nat × Memory) : Option (Nat × Memory) :=
  if !c && st.1 == 1 then none else (feed ms c st.2).map (count3 c st.1, ·)

/-- All states that can be reached in `n` rounds. -/
def reach (ms : List Bool) : Nat → List (Nat × Memory) → List (Nat × Memory)
  | 0, S => S
  | n + 1, S => reach ms n ((S.flatMap fun st => (feedAll ms false st).toList ++ (feedAll ms true st).toList).foldl
      (fun S st => if S.contains st then S else S ++ [st]) S)

/-- The states hold the first one, are closed under reading, and none of them is blank. -/
def Closed (ms : List Bool) (S : List (Nat × Memory)) : Prop :=
  (∀ st, feedAll ms true (0, blank ms) = some st → st ∈ S) ∧
  (∀ st, st ∈ S → ∀ c st', feedAll ms c st = some st' → st' ∈ S) ∧ (0, blank ms) ∉ S

def closed (ms : List Bool) (S : List (Nat × Memory)) : Bool :=
  (feedAll ms true (0, blank ms)).all S.contains &&
    S.all (fun st => (feedAll ms false st).all S.contains && (feedAll ms true st).all S.contains) &&
    !S.contains (0, blank ms)

theorem closed_of {ms : List Bool} {S : List (Nat × Memory)} (h : closed ms S = true) : Closed ms S := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun st e => ?_, fun st hs c st' e => ?_, h3⟩
  · rw [e] at h1; simpa using h1
  · have := h2 st hs
    cases c
    · have := this.1; rw [e] at this; simpa using this
    · have := this.2; rw [e] at this; simpa using this

/-- **No row runs from one gap to the next** if the first tick and the marked ticks have no synchronizing run. -/
theorem Gap.read {y : Row} {p : Nat} (hp : 0 < p) (per : Period y p) {b : Int} {w : Nat} (g : Gap y b w)
    {ms : List Bool} (hw : 2 * ms.length < w) (free : ¬ Reset y) (mk : Marked y ms) {S : List (Nat × Memory)}
    (cl : Closed ms S) : False := by
  have one : ∀ {q : Int} {k : Nat} {r : Memory}, RunAt y q k → Fits y q ms r →
      ∃ st, feedAll ms (y (q + 1)) (k, r) = some st ∧ RunAt y (q + 1) st.1 ∧ Fits y (q + 1) ms st.2 := by
    intro q k r h1 h2
    obtain ⟨r', e, f⟩ := h2.next mk
    have n := h1.next free
    refine ⟨(count3 (y (q + 1)) k, r'), ?_, n.2, f⟩
    have no : (!(y (q + 1)) && k == 1) = false := by
      cases c : y (q + 1)
      · simpa using n.1 c
      · rfl
    simp [feedAll, no, e]
  have wh : y (b - 1) = false := g.2.2 1 (by omega) (by omega)
  have all : ∀ n : Nat, ∃ st, st ∈ S ∧ RunAt y (b + n) st.1 ∧ Fits y (b + n) ms st.2 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨st, e, a, c⟩ := one (RunAt.white wh) ((g.fits hw _).2 rfl)
      rw [show b - 1 + 1 = b by omega] at e a c
      rw [g.1] at e
      rw [show b + ((0 : Nat) : Int) = b by omega]
      exact ⟨st, cl.1 st e, a, c⟩
    | succ n ih =>
      obtain ⟨st, hs, a, c⟩ := ih
      obtain ⟨st', e, a', c'⟩ := one a c
      rw [show b + ((n + 1 : Nat) : Int) = b + n + 1 by omega]
      exact ⟨st', cl.2.1 st hs _ st' e, a', c'⟩
  have per' : ∀ q, y (q + p) = y q := per
  have g' : Gap y (b + p) w := by
    refine ⟨by rw [per', g.1], ?_, fun j h1 h2 => ?_⟩
    · rw [show b + (p : Int) - 1 - w = b - 1 - w + p by omega, per', g.2.1]
    · rw [show b + (p : Int) - j = b - j + p by omega, per', g.2.2 j h1 h2]
  obtain ⟨⟨k, r⟩, hs, a, c⟩ := all (p - 1)
  rw [show b + ((p - 1 : Nat) : Int) = b + p - 1 by omega] at a c
  have e1 := a.zero (g'.2.2 1 (by omega) (by omega))
  have e2 := (g'.fits hw _).1 c
  dsimp at e1 e2
  subst e1 e2
  exact cl.2.2 hs

/-- The first state and the marks for the ticks `0, 2, 4`, for `0, 2, 6` and for `0, 4, 6`. -/
def marks : List (List Bool) :=
  [[false, true, false, true], [false, true, false, false, false, true], [false, false, false, true, false, true]]

theorem marks_closed : ∀ ms, ms ∈ marks →
    closed ms (reach ms 12 (feedAll ms true (0, blank ms)).toList) = true := by decide +kernel

theorem evol_more (y : Row) (s : Nat) : ∀ t, evol (evol y s) t = evol y (s + t)
  | 0 => rfl
  | t + 1 => congrArg (evol · 1) (evol_more y s t)

theorem period_evol {y : Row} {p : Nat} (h : Period y p) : ∀ t, Period (evol y t) p
  | 0 => h
  | t + 1 => period_image (period_evol h t)

/-- **At most two rows without a synchronizing run** can follow a gap while it is open. -/
theorem Gap.two {y : Row} {p : Nat} (hp : 0 < p) (per : Period y p) {b : Int} {w t₁ t₂ t₃ : Nat} (g : Gap y b w)
    (h₁ : t₁ < t₂) (h₂ : t₂ < t₃) (hw : 2 * t₃ < w) (f₁ : ¬ Reset (evol y t₁)) (f₂ : ¬ Reset (evol y t₂))
    (f₃ : ¬ Reset (evol y t₃)) : False := by
  have small : t₃ < 8 := by
    apply Classical.byContradiction
    intro c; exact f₃ (g.late (by omega) hw)
  have at_tick : ∀ t, 2 * t < w → ¬ Reset (evol y t) →
      xor (decide (t % 2 = 1)) (y (b - 1 - w - 1)) = true := by
    intro t ht f
    obtain ⟨g', _, d⟩ := Gap.after y b t (w - 2 * t - 1 + 1)
      (by rwa [show w - 2 * t - 1 + 1 + 2 * t = w by omega])
    rw [show w - 2 * t - 1 + 1 + 2 * t = w by omega] at d
    rw [← d]; exact g'.left_black f
  have par : ∀ {s t : Nat}, xor (decide (s % 2 = 1)) (y (b - 1 - w - 1)) = true →
      xor (decide (t % 2 = 1)) (y (b - 1 - w - 1)) = true → s % 2 = t % 2 := by
    intro s t p q
    rcases (show s % 2 = 0 ∨ s % 2 = 1 by omega) with a | a <;>
      rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with c | c <;>
      cases e : y (b - 1 - w - 1) <;> simp [a, c, e] at p q ⊢
  have q₁ := par (at_tick t₁ (by omega) f₁) (at_tick t₂ (by omega) f₂)
  have q₂ := par (at_tick t₂ (by omega) f₂) (at_tick t₃ hw f₃)
  -- read from the first of the three ticks on
  obtain ⟨g', _, _⟩ := Gap.after y b t₁ (w - 2 * t₁) (by rwa [show w - 2 * t₁ + 2 * t₁ = w by omega])
  have m₂ : ¬ Reset (evol (evol y t₁) (t₂ - t₁)) := by rwa [evol_more, show t₁ + (t₂ - t₁) = t₂ by omega]
  have m₃ : ¬ Reset (evol (evol y t₁) (t₃ - t₁)) := by rwa [evol_more, show t₁ + (t₃ - t₁) = t₃ by omega]
  have go : ∀ ms, ms ∈ marks → 2 * ms.length < w - 2 * t₁ → Marked (evol y t₁) ms → False :=
    fun ms h1 h2 h3 => g'.read hp (period_evol per t₁) h2 f₁ h3 (closed_of (marks_closed ms h1))
  rcases (show t₂ - t₁ = 2 ∧ t₃ - t₁ = 4 ∨ t₂ - t₁ = 2 ∧ t₃ - t₁ = 6 ∨ t₂ - t₁ = 4 ∧ t₃ - t₁ = 6 by omega) with
    ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at m₂ <;> rw [e'] at m₃
  · exact go [false, true, false, true] (by simp [marks]) (by simp; omega)
      ⟨by simp, fun _ => m₂, by simp, fun _ => m₃, trivial⟩
  · exact go [false, true, false, false, false, true] (by simp [marks]) (by simp; omega)
      ⟨by simp, fun _ => m₂, by simp, by simp, by simp, fun _ => m₃, trivial⟩
  · exact go [false, false, false, true, false, true] (by simp [marks]) (by simp; omega)
      ⟨by simp, by simp, by simp, fun _ => m₂, by simp, fun _ => m₃, trivial⟩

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

/-- A step over a row without a synchronizing run that costs more than `2 (j - i)` leaves a gap that is
still open at row `i`. -/
theorem open_gap (h : Ancestry Y X b) {i m : Nat} (hi : i ≤ m) (free : ¬ Reset (Y (m + 1)))
    (big : ¬ b (m + 1 + 1) - b (m + 1) ≤ 2 * (m + 1 - i)) : ∃ e w, Gap (Y m) e w ∧ 2 * (m - i) < w := by
  obtain ⟨n, q, h1, h2⟩ := h.step_free (m + 1) free
  obtain ⟨p, hp, per⟩ := h.period m
  obtain ⟨k, hk⟩ := h.black m
  obtain ⟨e, gap⟩ := gap_of_white hp per hk (h.white_after_black h2)
  obtain ⟨w, hw, g⟩ := Gap.exists hp per gap
  exact ⟨e, w, g, by omega⟩

/-- The row `t` ticks after `Y m`. -/
theorem later (h : Ancestry Y X b) {i m : Nat} (hi : i ≤ m) : evol (Y m) (m - i) = Y i := by
  rw [backwardChain_evol Y h.chain m (m - i) (by omega), show m - (m - i) = i by omega]

theorem next_cost (h : Ancestry Y X b) {i j : Nat} (far : i + 9 ≤ j) (fi : ¬ Reset (Y i))
    (fj : ¬ Reset (Y j)) : b (j + 1) - b j ≤ 2 * (j - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  apply Classical.byContradiction
  intro big
  obtain ⟨e, w, g, hw⟩ := h.open_gap (by omega) fj big
  have := g.late (t := m - i) (by omega) hw
  rw [h.later (by omega)] at this
  exact fi this

open Classical in
/-- **All steps over rows without a synchronizing run** together move the onset out by at most `6 k`. -/
theorem free_total (h : Ancestry Y X b) (k : Nat) :
    total (fun j => if Reset (Y j) then 0 else b (j + 1) - b j) k ≤ 6 * k := by
  have := charge (c := fun j => if Reset (Y j) then 0 else b (j + 1) - b j)
    (key := fun j => count (fun i => ¬ Reset (Y i)) j % 3)
    (fun j => by split; omega; next f => exact h.first_cost j f) 3
    (fun i j hij ci cj e _ => by
      have fi : ¬ Reset (Y i) := fun r => ci (ite_eq_left r)
      have fj : ¬ Reset (Y j) := fun r => cj (ite_eq_left r)
      rw [ite_eq_right fj]
      apply Classical.byContradiction
      intro big
      -- two more rows without a synchronizing run lie between `i` and `j`
      have a := count_succ (P := fun i => ¬ Reset (Y i)) fi
      have a' := count_mono (fun i => ¬ Reset (Y i)) (show i + 1 ≤ j by omega)
      obtain ⟨i₁, l₁, g₁, c₁⟩ := count_last _ j (by omega : 0 < count (fun i => ¬ Reset (Y i)) j)
      obtain ⟨i₂, l₂, g₂, c₂⟩ := count_last _ i₁ (by omega : 0 < count (fun i => ¬ Reset (Y i)) i₁)
      have l₃ : i < i₂ := by
        apply Classical.byContradiction
        intro c
        have := count_mono (fun i => ¬ Reset (Y i)) (show i₂ ≤ i by omega)
        omega
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      obtain ⟨e, w, g, hw⟩ := h.open_gap (by omega) fj big
      obtain ⟨p, hp, per⟩ := h.period m
      exact g.two hp per (t₁ := m - i₁) (t₂ := m - i₂) (t₃ := m - i) (by omega) (by omega) hw
        (by rwa [h.later (by omega)]) (by rwa [h.later (by omega)]) (by rwa [h.later (by omega)])) k
  refine Nat.le_trans (total_le k fun j _ => ?_) this
  rw [ite_eq_left (Nat.mod_lt _ (by decide))]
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

/-- Each doubling at least doubles the least period. -/
theorem least_grows (h : Ancestry Y X b) {s l : Nat} (hl : Least (Y s) l) : ∀ n l', Least (Y (s + n)) l' →
    l * 2 ^ count (Gain Y) (s + n) ≤ l' * 2 ^ count (Gain Y) s := by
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
      rw [show s + (n + 1) = s + n + 1 by omega, count_succ g, Nat.pow_succ, hu]
      calc l * (2 ^ count (Gain Y) (s + n) * 2) = l * 2 ^ count (Gain Y) (s + n) * 2 := by rw [Nat.mul_assoc]
        _ ≤ m * 2 ^ count (Gain Y) s * 2 := Nat.mul_le_mul_right 2 a
        _ ≤ m * 2 ^ count (Gain Y) s * u := Nat.mul_le_mul_left _ u2
        _ = m * u * 2 ^ count (Gain Y) s := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u]
    · have e := count_succ_not (P := Gain Y) g
      rw [show s + (n + 1) = s + n + 1 by omega, e, hu]
      calc l * 2 ^ count (Gain Y) (s + n) ≤ m * 2 ^ count (Gain Y) s := a
        _ ≤ m * 2 ^ count (Gain Y) s * u := Nat.le_mul_of_pos_right _ u0
        _ = m * u * 2 ^ count (Gain Y) s := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm u]

/-- At most two doublings in nine steps (`Rule30NineStepQuadruple.period_nine_step`). -/
theorem gains_nine (h : Ancestry Y X b) (s : Nat) : count (Gain Y) (s + 9) ≤ count (Gain Y) s + 2 := by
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
  have c : l * 2 ^ count (Gain Y) (s + 9) ≤ l * 2 ^ (count (Gain Y) s + 2) := by
    refine Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_of_eq ?_))
    rw [Nat.pow_add, Nat.mul_comm 4 l, Nat.mul_assoc, Nat.mul_comm 4]
  exact (Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_mul_le_mul_left c hl.1)

open Classical in
/-- **All doublings of the period** together move the onset out by at most `4 k`. -/
theorem gain_total (h : Ancestry Y X b) (k : Nat) :
    total (fun j => if Gain Y j then b (j + 1) - b j else 0) k ≤ 4 * k := by
  have := charge (c := fun j => if Gain Y j then b (j + 1) - b j else 0)
    (key := fun j => count (Gain Y) j % 2)
    (fun j => by
      by_cases g : Gain Y j
      · rw [ite_eq_left g]; exact h.first_cost j (h.free_of_gain g)
      · rw [ite_eq_right g]; omega) 2
    (fun i j hij ci cj e _ => by
      have gi : Gain Y i := Classical.byContradiction fun r => ci (ite_eq_right r)
      have gj : Gain Y j := Classical.byContradiction fun r => cj (ite_eq_right r)
      rw [ite_eq_left gj]
      refine h.next_cost ?_ (h.free_of_gain gi) (h.free_of_gain gj)
      apply Classical.byContradiction
      intro c
      have a1 := count_succ (P := Gain Y) gi
      have a2 := count_mono (Gain Y) (show i + 1 ≤ j by omega)
      have a3 := count_succ (P := Gain Y) gj
      have a4 := count_mono (Gain Y) (show j + 1 ≤ i + 9 by omega)
      have a5 := h.gains_nine i
      omega) k
  refine Nat.le_trans (total_le k fun j _ => ?_) this
  rw [ite_eq_left (Nat.mod_lt _ (by decide))]
  exact Nat.le_refl _

open Classical in
/-- **The onset.** If `w j` reaches from the onset `b j` behind some synchronizing run of `Y j` whenever
there is one, the onset after `k` steps is at most `b 0 + 6 k` plus the sum of the `w j`. -/
theorem onset (h : Ancestry Y X b) {w : Nat → Nat}
    (reach : ∀ j, Reset (Y j) → ∃ d r, b j ≤ d ∧ r % 3 = 1 ∧ Run (west (Y j) (-1)) d r ∧
      d + r + 2 ≤ b j + w j) (k : Nat) : b k ≤ b 0 + 6 * k + total w k := by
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
