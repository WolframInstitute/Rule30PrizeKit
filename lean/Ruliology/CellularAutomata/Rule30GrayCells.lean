module

public import Ruliology.CellularAutomata.Rule30EveryColor

/-!
# Rule 30 with a third color: no single column repeats

Call a white cell of Rule 30 gray if its two right neighbors read white, black. The colors white, gray
and black again evolve by a cellular automaton, and forgetting the gray gives Rule 30. From every row with a
leftmost black cell, no column of this three-color automaton is eventually periodic.

This is the case `q = 2` of a statement for the rules `x' = l + [c ≠ 0 or r ≠ 0]` modulo `q` of
`Rule30ManyColors`, `q ≥ 2`. Call cell `i` marked if the cells `i, i + 1, i + 2` read `0, 0, nonzero`. Start
from any row with a leftmost nonzero cell.

* `gray_column_not_periodic`: give the marked cells a new color `q`. This is a cellular automaton with
  `q + 1` colors over the old one (`grayRun`, `plain_grayRun`), and none of its columns is eventually periodic.
* `marked_column_not_periodic`: column `i` and the marks in column `i + d` are not both eventually
  periodic, for every distance `d ≥ 0`.
* `marks_recur`: so beside an eventually periodic column there are marks in column `i + d` after every
  time, for every `d ≥ 0`. For `q = 2` this is about Rule 30 itself.

**Method.** Suppose that column `i` and the marks in column `i + d` repeat with period `Q`. At one time
`s`, and again `Q` ticks later, the cells `i, ..., i + d + 2` agree (`Rule30EveryColor.strip_returns`).
From then on the cells `i, ..., i + d` agree at the lag `Q`, and the two cells after them satisfy the
condition `Good`: a difference in the zeros of cell `i + d + 1` occurs only beside a nonzero cell
`i + d`, and only if the row where cell `i + d + 1` is `0` has a nonzero cell `i + d + 2`. The marks
keep `Good` true for one more tick (`good_step`). So the zeros of column `i + 1` repeat where column `i`
is `0`, against `Rule30ManyColors.key`.

**What this does not show.** Nothing about the center column of plain Rule 30: the gray cells are extra
information. `marks_recur` says what must stand beside a repeating column; it excludes no such column.

**In the kit already.** `Rule30MarkerDecoder` (Dusty Galindo) decodes the next column from the center and
the marks at distance `1`, for one black cell and `q = 2`, with explicit windows, which are not given
here. The present proof follows the same idea; the distance `0`, needed for the new color, all
other distances, all `q` and all rows with a left edge are added.
`Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic` gives the same conclusion as
`gray_column_not_periodic` for `q = 2` if every white cell before a black one is colored gray. Here only
those before white, black are.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30GrayCells
open Rule30ManyColors

/-- Cell `i` is marked at tick `t`: it reads `0 0 (nonzero)` from `i` to the right. -/
def Marked (q : Nat) (x : Int → Nat) (t : Nat) (i : Int) : Prop :=
  run q x t i = 0 ∧ run q x t (i + 1) = 0 ∧ run q x t (i + 1 + 1) ≠ 0

/-- What two ticks with the same color `c` must share: `y, z` and `y', z'` are the two cells right of it. -/
def Good (c y z y' z' : Nat) : Prop :=
  (c = 0 → (y = 0 ↔ y' = 0)) ∧ ((y = 0 ↔ y' = 0) ∨ (y = 0 ∧ z ≠ 0) ∨ (y' = 0 ∧ z' ≠ 0))

theorem f_zero {q l : Nat} (hl : l < q) (c r : Nat) :
    f q l c r = 0 ↔ (l = 0 ∧ c = 0 ∧ r = 0) ∨ (l + 1 = q ∧ ¬ (c = 0 ∧ r = 0)) := by
  have := f_spec hl c r
  omega

theorem good_step {q c d y z w y' z' w' : Nat} (hq : 2 ≤ q) (hc : c < q) (hy : y < q) (hy' : y' < q)
    (h : Good c y z y' z')
    (m : (c = 0 ∧ y = 0 ∧ z ≠ 0) ↔ (c = 0 ∧ y' = 0 ∧ z' ≠ 0))
    (n : (d = 0 ∧ f q c y z = 0 ∧ f q y z w ≠ 0) ↔ (d = 0 ∧ f q c y' z' = 0 ∧ f q y' z' w' ≠ 0)) :
    Good d (f q c y z) (f q y z w) (f q c y' z') (f q y' z' w') := by
  unfold Good at *
  simp only [ne_eq, f_zero hc, f_zero hy, f_zero hy'] at *
  by_cases c0 : c = 0 <;> by_cases y0 : y = 0 <;> by_cases y0' : y' = 0 <;> omega

/-- If from `s` on column `i` and the marks at distance `d` repeat with period `Q`, and the cells
`i, …, i + d + 2` agree at `s` and `s + Q`: impossible. -/
theorem no_return {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int) (d s Q : Nat)
    (hQ : 0 < Q)
    (hc : ∀ t, s ≤ t → run q x (t + Q) i = run q x t i)
    (hm : ∀ t, s ≤ t → (Marked q x (t + Q) (i + d) ↔ Marked q x t (i + d)))
    (g : ∀ j : Nat, j < d + 3 → run q x (s + Q) (i + j) = run q x s (i + j)) : False := by
  have r : ∀ (t : Nat) (j : Int), run q x (t + 1) (j + 1) =
      f q (run q x t j) (run q x t (j + 1)) (run q x t (j + 1 + 1)) := by
    intro t j
    show f q (run q x t (j + 1 - 1)) _ _ = _
    rw [show j + 1 - 1 = j by omega]
  have all : ∀ n, (∀ j : Nat, j ≤ d → run q x (s + n + Q) (i + j) = run q x (s + n) (i + j)) ∧
      Good (run q x (s + n) (i + d)) (run q x (s + n) (i + d + 1)) (run q x (s + n) (i + d + 1 + 1))
        (run q x (s + n + Q) (i + d + 1)) (run q x (s + n + Q) (i + d + 1 + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j hj => g j (by omega), ?_⟩
      have a := g (d + 1) (by omega)
      rw [show i + ((d + 1 : Nat) : Int) = i + d + 1 by omega] at a
      show Good _ _ _ (run q x (s + Q) _) (run q x (s + Q) _)
      unfold Good
      rw [a]
      exact ⟨fun _ => Iff.rfl, Or.inl Iff.rfl⟩
    | succ n ih =>
      obtain ⟨ih, ig⟩ := ih
      have e : s + (n + 1) + Q = s + n + Q + 1 := by omega
      have cols : ∀ j : Nat, j ≤ d → run q x (s + (n + 1) + Q) (i + j) = run q x (s + (n + 1)) (i + j) := by
        intro j hj
        cases j with
        | zero => simpa using hc (s + (n + 1)) (by omega)
        | succ j =>
          have e2 : i + ((j + 1 : Nat) : Int) = i + j + 1 := by omega
          have a0 := ih j (by omega)
          have a1 := ih (j + 1) hj
          rw [e2] at a1
          rw [e, ← Nat.add_assoc, e2, r, r, a0, a1]
          by_cases k : j + 1 = d
          · have g0 := ig.1
            rw [show i + (d : Int) = i + j + 1 by omega] at g0
            unfold f
            by_cases z : run q x (s + n) (i + j + 1) = 0
            · simp only [z, true_and, g0 z]
            · simp only [z, false_and]
          · have a2 := ih (j + 1 + 1) (by omega)
            rw [show i + ((j + 1 + 1 : Nat) : Int) = i + j + 1 + 1 by omega] at a2
            rw [a2]
      refine ⟨cols, ?_⟩
      have m0 := hm (s + n) (by omega)
      have m1 := hm (s + (n + 1)) (by omega)
      have c0 := ih d (Nat.le_refl _)
      have c1 := cols d (Nat.le_refl _)
      unfold Marked at m0 m1
      rw [c0] at m0
      rw [c1, e, ← Nat.add_assoc, r, r, r, r, c0] at m1
      rw [e, ← Nat.add_assoc, r, r, r, r, c0]
      exact good_step hq (run_lt h.colors _ _) (run_lt h.colors _ _) (run_lt h.colors _ _) ig m0.symm m1.symm
  refine key hq h i s Q hQ hc fun t ht h0 => ?_
  have a := all (t - s)
  rw [show s + (t - s) = t by omega] at a
  cases d with
  | zero => simpa using (a.2.1 (by simpa using h0)).symm
  | succ d =>
    have := a.1 1 (by omega)
    rw [show i + ((1 : Nat) : Int) = i + 1 by omega] at this
    rw [this]

/-- **A column and the marks at any distance `d ≥ 0` to its right never both repeat.** All `q ≥ 2`, all
periods, all rows with a leftmost nonzero cell; the two periods and starting ticks may differ. -/
theorem marked_column_not_periodic {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int)
    (d : Nat) (hc : EventuallyPeriodic fun t => run q x t i)
    (hm : ∃ T p, 0 < p ∧ ∀ t, T ≤ t → (Marked q x (t + p) (i + d) ↔ Marked q x t (i + d))) : False := by
  obtain ⟨T, p, hp, hc⟩ := hc
  obtain ⟨T', p', hp', hm⟩ := hm
  let S := T + T'
  let P := p' * p
  have hP : 0 < P := Nat.mul_pos hp' hp
  have c1 : ∀ n t, S ≤ t → run q x (t + n * P) i = run q x t i := fun n t ht => by
    have := Rule30MaskedAnchors.output_period_mul (f := fun t => run q x t i) hc (n * p') t (by omega)
    rwa [Nat.mul_assoc] at this
  have m1 : ∀ n t, S ≤ t → (Marked q x (t + n * P) (i + d) ↔ Marked q x t (i + d)) := fun n t ht => by
    have := Rule30MaskedAnchors.output_period_mul (f := fun t => Marked q x t (i + d))
      (fun t ht => propext (hm t ht)) (n * p) t (by omega)
    rw [Nat.mul_assoc, Nat.mul_comm p p'] at this
    exact iff_of_eq this
  obtain ⟨a, b, hab, e⟩ := Rule30EveryColor.strip_returns (n := d + 3)
    (fun n j => run q x (S + n * P) (i + j)) (fun _ _ => run_lt h.colors _ _)
  have eb : S + b * P = S + a * P + (b - a) * P := by
    rw [Nat.add_assoc S, ← Nat.add_mul, show a + (b - a) = b by omega]
  refine no_return hq h i d (S + a * P) ((b - a) * P) (Nat.mul_pos (by omega) hP)
    (fun t ht => c1 _ t (by omega)) (fun t ht => m1 _ t (by omega)) fun j hj => ?_
  rw [← eb]
  exact (e j hj).symm

/-- Beside a repeating column the pattern `0 0 (nonzero)` recurs for ever at every distance `d ≥ 0`. -/
theorem marks_recur {q : Nat} (hq : 2 ≤ q) {x : Int → Nat} (h : LeftStart q x) (i : Int) (d : Nat)
    (hc : EventuallyPeriodic fun t => run q x t i) (T : Nat) : ∃ t, T ≤ t ∧ Marked q x t (i + d) := by
  refine Classical.byContradiction fun n =>
    marked_column_not_periodic hq h i d hc ⟨T, 1, by omega, fun t ht => ?_⟩
  exact ⟨fun a => (n ⟨_, by omega, a⟩).elim, fun a => (n ⟨_, ht, a⟩).elim⟩

/-! ### As a cellular automaton with one more color -/

/-- The new color `q`, gray, is given to a `0` before `0, nonzero`. -/
def color (q a b c : Nat) : Nat := if a = 0 ∧ b = 0 ∧ c ≠ 0 then q else a

/-- Forget the shade: gray is `0`. -/
def plain (q a : Nat) : Nat := if a = q then 0 else a

/-- The rule with `q + 1` colors. It reads the plain colors of the cells `i - 1, …, i + 3` only. -/
def grayRule (q a b c d e : Nat) : Nat :=
  color q (f q (plain q a) (plain q b) (plain q c)) (f q (plain q b) (plain q c) (plain q d))
    (f q (plain q c) (plain q d) (plain q e))

def grayRun (q : Nat) (u : Int → Nat) : Nat → Int → Nat
  | 0 => u
  | t + 1 => fun i => grayRule q (grayRun q u t (i - 1)) (grayRun q u t i) (grayRun q u t (i + 1))
      (grayRun q u t (i + 2)) (grayRun q u t (i + 3))

theorem plain_color {q a : Nat} (h : a < q) (b c : Nat) : plain q (color q a b c) = a := by
  unfold plain color
  split <;> split at * <;> omega

/-- Forgetting the shade gives the rule with `q` colors, for `q = 2` Rule 30, from every row. -/
theorem plain_grayRun {q : Nat} (hq : 0 < q) (u : Int → Nat) (t : Nat) (i : Int) :
    plain q (grayRun q u t i) = run q (fun j => plain q (u j)) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    show plain q (grayRule q _ _ _ _ _) = f q _ _ _
    rw [grayRule, plain_color (show f q _ _ _ < q from Nat.mod_lt _ hq), ih, ih, ih]

theorem grayRun_eq {q : Nat} (hq : 0 < q) (u : Int → Nat) (t : Nat) (i : Int) :
    let r := run q (fun j => plain q (u j)) (t + 1)
    grayRun q u (t + 1) i = color q (r i) (r (i + 1)) (r (i + 1 + 1)) := by
  show grayRule q _ _ _ _ _ = color q (f q _ _ _) (f q _ _ _) (f q _ _ _)
  rw [grayRule]
  simp only [plain_grayRun hq]
  rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 + 1 = i + 2 by omega,
    show i + 2 + 1 = i + 3 by omega]

/-- **One more color.** From every row of the `q + 1` colors whose plain row has a leftmost nonzero cell, no
single column of `grayRun q` is eventually periodic. For `q = 2` the colors are white, black and gray, over
Rule 30. The gray cells of the starting row are arbitrary. -/
theorem gray_column_not_periodic {q : Nat} (hq : 2 ≤ q) (u : Int → Nat)
    (hu : LeftStart q fun j => plain q (u j)) (i : Int) : ¬ EventuallyPeriodic fun t => grayRun q u t i := by
  rintro ⟨T, p, hp, h⟩
  have h0 : 0 < q := by omega
  have mk : ∀ t, grayRun q u (t + 1) i = q ↔ Marked q (fun j => plain q (u j)) (t + 1) i := by
    intro t
    have lt := run_lt hu.colors (t + 1) i
    rw [grayRun_eq h0]
    unfold Marked color
    split
    · simp_all
    · constructor
      · intro e; omega
      · intro e; contradiction
  refine marked_column_not_periodic hq hu i 0 ⟨T, p, hp, fun t ht => ?_⟩
    ⟨T + 1, p, hp, fun t ht => ?_⟩
  · show run q _ (t + p) i = run q _ t i
    rw [← plain_grayRun h0, ← plain_grayRun h0]; exact congrArg (plain q) (h t ht)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have := h (s + 1) (by omega)
    rw [show s + 1 + p = s + p + 1 by omega] at this ⊢
    rw [show i + ((0 : Nat) : Int) = i by omega, ← mk, ← mk]
    exact iff_of_eq (congrArg (· = q) this)

end Rule30GrayCells
end Ruliology.CellularAutomata
