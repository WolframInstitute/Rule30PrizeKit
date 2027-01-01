module

public import Ruliology.CellularAutomata.Rule30MergingPairs
public import Ruliology.CellularAutomata.Rule30PairCones

/-!
# Rule 30: rows that repeat behind the same beginning end alike at the left edge

Two rows *end alike* (`SameEnd`) if for every `m` their cells left of `m - t` are the same at all late ticks `t`. For rows with leftmost black
cell at `0` these are the first `m` cells counted from the left edge, which moves one cell to the left at every tick.

* `same_end`: **two rows that agree at and left of `n` and whose column `k` has period `P` from tick `T` on, where `k + T + P ≤ n`, end
  alike.** So if `x` and `y` do not end alike, at most one of them has this column (`one_of_two`).
* `ray_splits`: if the cell just left of the first difference of two rows is white, and white again one cell further left at every later
  tick, then the two rows do not end alike: they differ for ever along this line.
* `later_differs`: a row with a leftmost black cell never ends like its own row `Q > 0` ticks later, moved back `Q` cells. This
  follows from `Rule30ZeroWallDiagonals.tail_profile_bound`: the left diagonals have no common period.
* `not_forced`: so a beginning that comes back after `Q` ticks, seen from the left edge, does not force a column to repeat.
* `none_forced`: if behind every beginning there are two rows that do not end alike, then no beginning at all forces a column to repeat.

**What this is for.** Keep a beginning and toss a coin for every cell after it. If a column repeats with positive probability, then a
positive share of all rows ends alike. So the probability is `0` if two random rows almost surely do not end alike. This is a question about
the left edge only, without a column and without a period. There the first `m` cells develop on their own. By `Rule30FourLeftSides` every row
with a leftmost black cell ends like one of four strips, up to a shift in time, for the first 87,867 left diagonals, so two rows that do not
end alike there differ by a shift in time or by the strip.

**What this does not show.** The remark about random rows is not formalized here. It is open whether two random rows almost surely do
not end alike. Under Rule 210 they often do: all rows that begin with `1 1` end alike (`Rule30Rule210Coins.hidden`), although `same_end`,
`later_differs` and `not_forced` hold there by the same argument. The two cells `1 1` do not come back.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftEdgeEnds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30MergingPairs
open Rule30FiniteDiagonals Rule30ZeroWallDiagonals Rule30PairCones
open Rule30LeftReset (EvPer)

/-- For every `m` the two rows have the same cells left of `m - t` at all late ticks `t`. -/
def SameEnd (x y : Int → Bool) : Prop := ∀ m : Int, ∃ S : Nat, ∀ t, S ≤ t → ∀ p : Int, p + t < m → evol x t p = evol y t p

theorem SameEnd.refl (x : Int → Bool) : SameEnd x x := fun _ => ⟨0, fun _ _ _ _ => rfl⟩

theorem SameEnd.symm {x y : Int → Bool} (h : SameEnd x y) : SameEnd y x := fun m =>
  (h m).imp fun _ h t ht p hp => (h t ht p hp).symm

theorem SameEnd.trans {x y z : Int → Bool} (h : SameEnd x y) (g : SameEnd y z) : SameEnd x z := fun m => by
  obtain ⟨S, hS⟩ := h m
  obtain ⟨S', hS'⟩ := g m
  exact ⟨max S S', fun t ht p hp => (hS t (by omega) p hp).trans (hS' t (by omega) p hp)⟩

variable {x y : Int → Bool}

/-- **Two rows with the same beginning and the same repeating column end alike.** -/
theorem same_end {k n : Int} {T P : Nat} (hP : 0 < P) (agree : ∀ p, p ≤ n → x p = y p) (hn : k + T + P ≤ n)
    (hx : ∀ t, T ≤ t → evol x (t + P) k = evol x t k) (hy : ∀ t, T ≤ t → evol y (t + P) k = evol y t k) : SameEnd x y := by
  have left := left_same agree (by omega) (same_column hP agree hn hx hy)
  exact fun m => ⟨max T (m - k).toNat, fun t ht p hp => left t (by omega) p (by omega)⟩

/-- Of two rows with the same beginning that do not end alike at most one has column `k` with period `P` from tick `T` on. -/
theorem one_of_two {k n : Int} {T P : Nat} (hP : 0 < P) (agree : ∀ p, p ≤ n → x p = y p) (hn : k + T + P ≤ n) (ne : ¬ SameEnd x y)
    (hx : ∀ t, T ≤ t → evol x (t + P) k = evol x t k) : ¬ ∀ t, T ≤ t → evol y (t + P) k = evol y t k :=
  fun hy => ne (same_end hP agree hn hx hy)

/-- Beside a white line that moves one cell to the left at every tick the first difference of two rows moves along. -/
theorem along {t : Nat} {i : Int} (h : First (evol x t) (evol y t) i) (white : ∀ s : Nat, evol x (t + s) (i - 1 - s) = false) :
    ∀ s : Nat, First (evol x (t + s)) (evol y (t + s)) (i - s)
  | 0 => by simpa using h
  | s + 1 => by
    have ih := along h white s
    have w := white s
    rw [show i - 1 - (s : Int) = i - s - 1 by omega] at w
    have no : ¬ Merge (evol x (t + s)) (evol y (t + s)) (i - s) := fun m => by have m1 := m.1; rw [w] at m1; exact absurd m1 (by decide)
    rcases first_step ih no with g | g | g
    · rw [show i - ((s + 1 : Nat) : Int) = i - s - 1 by omega]; exact g.2
    · rw [w] at g; exact absurd g.1 (by decide)
    · rw [w] at g; exact absurd g.1 (by decide)

/-- **A white line keeps two rows apart.** -/
theorem ray_splits {t : Nat} {i : Int} (h : First (evol x t) (evol y t) i) (white : ∀ s : Nat, evol x (t + s) (i - 1 - s) = false) :
    ¬ SameEnd x y := by
  intro e
  obtain ⟨S, hS⟩ := e (i + t + 1)
  exact (along h white S).2 (hS (t + S) (by omega) (i - S) (by omega))

/-- The row at tick `Q`, moved `Q` cells to the right, so that its leftmost black cell is at the old place. -/
def later (x : Int → Bool) (Q : Nat) : Int → Bool := fun p => evol x Q (p - Q)

theorem evol_later (x : Int → Bool) (Q : Nat) : ∀ (t : Nat) (p : Int), evol (later x Q) t p = evol x (Q + t) (p - Q)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (later x Q) t (p - 1)) (evol (later x Q) t p) (evol (later x Q) t (p + 1)) =
      rule (evol x (Q + t) (p - Q - 1)) (evol x (Q + t) (p - Q)) (evol x (Q + t) (p - Q + 1))
    rw [evol_later x Q t, evol_later x Q t, evol_later x Q t, show p - 1 - (Q : Int) = p - Q - 1 by omega,
      show p + 1 - (Q : Int) = p - Q + 1 by omega]

/-- **A row with a leftmost black cell and its own later rows never end alike:** there is no common period for all left diagonals. -/
theorem later_differs (left : ∀ p, p < 0 → x p = false) (h0 : x 0 = true) {Q : Nat} (hQ : 0 < Q) : ¬ SameEnd x (later x Q) := by
  intro e
  have per : ∀ j, EvPer (Ld x 0 j) Q := fun j => by
    obtain ⟨S, hS⟩ := e (j + 1)
    refine ⟨S, fun t ht => ?_⟩
    have h := hS t ht (0 - t + j) (by omega)
    rw [evol_later] at h
    unfold Ld
    rw [h, Nat.add_comm t Q]
    congr 1; omega
  have := tail_profile_bound (tailLeft_Ld h0 left) (M := 2 ^ (2 * Q)) hQ fun j _ => per j
  omega

/-- **A beginning that comes back forces no column.** If the first cells of a row, up to `n`, are the same again after `Q` ticks, seen from
the left edge, and `k + T + P ≤ n`, then some row with the same cells up to `n` does not have column `k` with period `P` from tick `T` on:
the row itself or its own row `Q` ticks later. -/
theorem not_forced (left : ∀ p, p < 0 → x p = false) (h0 : x 0 = true) {Q : Nat} (hQ : 0 < Q) {k n : Int} {T P : Nat} (hP : 0 < P)
    (again : ∀ p, p ≤ n → x p = later x Q p) (hn : k + T + P ≤ n) :
    (¬ ∀ t, T ≤ t → evol x (t + P) k = evol x t k) ∨ ¬ ∀ t, T ≤ t → evol (later x Q) (t + P) k = evol (later x Q) t k := by
  by_cases h : ∀ t, T ≤ t → evol x (t + P) k = evol x t k
  · exact Or.inr (one_of_two hP again hn (later_differs left h0 hQ) h)
  · exact Or.inl h

/-- **What is left to show for "no beginning forces a column".** If behind every beginning there are two rows that do not end alike, then
behind every beginning, for every column `k`, tick `T` and period `P`, there is a row whose column `k` does not have period `P` from tick
`T` on. The assumption is open for Rule 30 and false for Rule 210. -/
theorem none_forced (split : ∀ (x : Int → Bool) (n : Int), (∀ p, p < 0 → x p = false) → x 0 = true →
      ∃ y z, (∀ p, p ≤ n → y p = x p) ∧ (∀ p, p ≤ n → z p = x p) ∧ ¬ SameEnd y z)
    (left : ∀ p, p < 0 → x p = false) (h0 : x 0 = true) (n k : Int) (T : Nat) {P : Nat} (hP : 0 < P) :
    ∃ y, (∀ p, p ≤ n → y p = x p) ∧ ¬ ∀ t, T ≤ t → evol y (t + P) k = evol y t k := by
  obtain ⟨y, z, hy, hz, ne⟩ := split x (max n (k + T + P)) left h0
  by_cases h : ∀ t, T ≤ t → evol y (t + P) k = evol y t k
  · exact ⟨z, fun p hp => hz p (by omega), one_of_two hP (fun p hp => (hy p hp).trans (hz p hp).symm) (by omega) ne h⟩
  · exact ⟨y, fun p hp => hy p (by omega), h⟩

end Ruliology.CellularAutomata.Rule30LeftEdgeEnds
