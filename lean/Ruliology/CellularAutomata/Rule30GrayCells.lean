module

public import Ruliology.CellularAutomata.Rule30EveryColor

/-!
# Rule 30 with a third color: no single column repeats

Call a white cell of Rule 30 gray if its two right neighbors read white, black. The colors white, gray
and black again evolve by a cellular automaton (`rule3`), and forgetting the gray gives Rule 30
(`plain_run3`).

* `three_color_column_not_periodic`: from every row with a leftmost black cell, no column of this
  three-color automaton is eventually periodic.

This is a case of a statement for the rules `x' = l + [c ≠ 0 or r ≠ 0]` modulo `q` of
`Rule30ManyColors`, `q ≥ 2`, where `q = 2` is Rule 30. Call cell `i` marked if the cells
`i, i + 1, i + 2` read `0, 0, nonzero`. Start from any row with a leftmost nonzero cell.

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
here. The present proof follows the same idea; the distance `0`, needed for the three colors, all
other distances, all `q` and all rows with a left edge are added.
`Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic` gives the same conclusion as
`three_color_column_not_periodic` if every white cell before a black one is colored gray. Here only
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

/-! ### As a cellular automaton with three colors over Rule 30 -/

/-- Colors: `1` black, `0` white, `2` gray, a white cell before `white black`. -/
def color (a b c : Nat) : Nat := if a = 0 then if b = 0 ∧ c ≠ 0 then 2 else 0 else 1

/-- Forget the shade: gray is white. -/
def plain (a : Nat) : Nat := if a = 1 then 1 else 0

/-- The three-color rule. It reads the plain colors of the cells `i - 1, …, i + 3` only. -/
def rule3 (a b c d e : Nat) : Nat :=
  color (f 2 (plain a) (plain b) (plain c)) (f 2 (plain b) (plain c) (plain d)) (f 2 (plain c) (plain d) (plain e))

def run3 (u : Int → Nat) : Nat → Int → Nat
  | 0 => u
  | t + 1 => fun i => rule3 (run3 u t (i - 1)) (run3 u t i) (run3 u t (i + 1))
      (run3 u t (i + 2)) (run3 u t (i + 3))

theorem plain_color (a b c : Nat) (h : a < 2) : plain (color a b c) = a := by
  unfold plain color
  split <;> split at * <;> try split at * <;> omega
  all_goals omega

/-- Forgetting the shade gives Rule 30, from every row of the three colors. -/
theorem plain_run3 (u : Int → Nat) (t : Nat) (i : Int) :
    plain (run3 u t i) = run 2 (fun j => plain (u j)) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    show plain (rule3 _ _ _ _ _) = f 2 _ _ _
    rw [rule3, plain_color _ _ _ (show f 2 _ _ _ < 2 from Nat.mod_lt _ (by omega)), ih, ih, ih]

theorem run3_eq (u : Int → Nat) (t : Nat) (i : Int) :
    let r := run 2 (fun j => plain (u j)) (t + 1)
    run3 u (t + 1) i = color (r i) (r (i + 1)) (r (i + 1 + 1)) := by
  show rule3 _ _ _ _ _ = color (f 2 _ _ _) (f 2 _ _ _) (f 2 _ _ _)
  rw [rule3]
  simp only [plain_run3]
  rw [show i + 1 - 1 = i by omega, show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 + 1 = i + 2 by omega,
    show i + 2 + 1 = i + 3 by omega]

/-- **Three colors.** From every row of the three colors with a leftmost black cell, no single column of
`run3` is eventually periodic. The gray cells of the starting row are arbitrary. -/
theorem three_color_column_not_periodic (u : Int → Nat) (hb : ∃ a, u a = 1 ∧ ∀ i, i < a → u i ≠ 1) (i : Int) :
    ¬ EventuallyPeriodic fun t => run3 u t i := by
  rintro ⟨T, p, hp, h⟩
  have hx : LeftStart 2 fun j => plain (u j) := by
    obtain ⟨a, ha, hl⟩ := hb
    refine ⟨fun j => ?_, a, ?_, fun j hj => ?_⟩
    · show plain (u j) < 2
      unfold plain; split <;> omega
    · simp [plain, ha]
    · simp [plain, hl j hj]
  have mk : ∀ t, run3 u (t + 1) i = 2 ↔ Marked 2 (fun j => plain (u j)) (t + 1) i := by
    intro t
    rw [run3_eq]
    unfold Marked color
    split
    · split <;> simp_all
    · simp_all
  refine marked_column_not_periodic (q := 2) (by omega) hx i 0 ⟨T, p, hp, fun t ht => ?_⟩
    ⟨T + 1, p, hp, fun t ht => ?_⟩
  · show run 2 _ (t + p) i = run 2 _ t i
    rw [← plain_run3, ← plain_run3]; exact congrArg plain (h t ht)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have := h (s + 1) (by omega)
    rw [show s + 1 + p = s + p + 1 by omega] at this ⊢
    rw [show i + ((0 : Nat) : Int) = i by omega, ← mk, ← mk]
    exact iff_of_eq (congrArg (· = 2) this)

end Rule30GrayCells
end Ruliology.CellularAutomata
