module

public import Ruliology.CellularAutomata.Rule30MergingPairs
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-!
# Rule 30: rows that repeat behind the same beginning end alike at the left edge

Two rows *end alike* (`SameEnd`) if for every `m` their cells left of `m - t` are the same at all late ticks `t`. For rows with leftmost black
cell at `0` these are the first `m` cells counted from the left edge, which moves one cell to the left at every tick.

* `same_end`: **two rows that agree at and left of `n` and whose column `k` has period `P` from tick `T` on, where `k + T + P ≤ n`, end
  alike.** So if `x` and `y` do not end alike, at most one of them has this column (`one_of_two`).
* `ray_splits`: if the cell just left of the first difference of two rows is white, and white again one cell further left at every later
  tick, then the two rows do not end alike: they differ for ever along this line.
* `later_differs`: a row with a leftmost black cell never ends like its own row `Q > 0` ticks later, moved back `Q` cells. In substance this
  is known: the left diagonals have no common period (`Rule30LeftUnbounded` for the single black cell, `Rule30ZeroWallDiagonals` for every
  array with the recurrence of the left diagonals).
* `not_forced`: so a beginning that comes back after `Q` ticks, seen from the left edge, does not force a column to repeat.
* `none_forced`: if behind every beginning there are two rows that do not end alike, then no beginning at all forces a column to repeat.

**What this is for.** Keep a beginning and toss a coin for every cell after it. If a column repeats with positive probability, then a
positive share of all rows ends alike. So the probability is `0` if two random rows almost surely do not end alike. This is a question about
the left edge only, without a column and without a period. There the first `m` cells develop on their own. By `Rule30FourLeftSides` every row
with a leftmost black cell ends like one of four strips, up to a shift in time, for the first 87,867 left diagonals, so two rows that do not
end alike there differ by a shift in time or by the strip.

**What this does not show.** The remark about random rows is not formalized here. It is open that two random rows do not end alike. Under Rule 210 they often do: all rows that begin with `1 1` end alike
(`Rule30Rule210Coins.hidden`), although `same_end`, `later_differs` and `not_forced` hold there by the same proofs. The two cells `1 1` do
not come back.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftEdgeEnds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30MergingPairs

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
  have left := left_same (fun p _ => cone agree T p (by omega)) (same_column hP agree hn hx hy)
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

/-- The left diagonal number `j`, counted from the left edge. -/
def D (x : Int → Bool) (j : Int) (t : Nat) : Bool := evol x t (j - t)

theorem D_step (x : Int → Bool) (j : Int) (t : Nat) : D x (j + 1) (t + 1) = rule (D x (j - 1) t) (D x j t) (D x (j + 1) t) := by
  show rule (evol x t (j + 1 - ((t + 1 : Nat) : Int) - 1)) (evol x t (j + 1 - ((t + 1 : Nat) : Int))) (evol x t (j + 1 - ((t + 1 : Nat) : Int) + 1)) =
    rule (evol x t (j - 1 - t)) (evol x t (j - t)) (evol x t (j + 1 - t))
  rw [show j + 1 - ((t + 1 : Nat) : Int) - 1 = j - 1 - t by omega, show j + 1 - ((t + 1 : Nat) : Int) = j - t by omega,
    show j - (t : Int) + 1 = j + 1 - t by omega]

theorem rule_cancel {a a' b c : Bool} (h : rule a b c = rule a' b c) : a = a' := by
  revert h; cases a <;> cases a' <;> cases b <;> cases c <;> decide

/-- **A row with a leftmost black cell and its own later rows never end alike:** there is no common period for all left diagonals. -/
theorem later_differs (left : ∀ p, p < 0 → x p = false) (h0 : x 0 = true) {Q : Nat} (hQ : 0 < Q) : ¬ SameEnd x (later x Q) := by
  intro e
  obtain ⟨S, hS⟩ := e ((2 ^ (2 * Q) + 1 : Nat) + 1)
  have per : ∀ j : Int, j < ((2 ^ (2 * Q) + 1 : Nat) : Int) + 1 → ∀ t, S ≤ t → D x j (t + Q) = D x j t := by
    intro j hj t ht
    have h := hS t ht (j - t) (by omega)
    rw [evol_later] at h
    show evol x (t + Q) (j - ((t + Q : Nat) : Int)) = evol x t (j - t)
    rw [h, Nat.add_comm t Q, show j - ((Q + t : Nat) : Int) = j - t - Q by omega]
  have ext : ∀ u v : Int, u < ((2 ^ (2 * Q) + 1 : Nat) : Int) + 1 → v < ((2 ^ (2 * Q) + 1 : Nat) : Int) + 1 →
      (∀ r, r < Q → D x u (S + r) = D x v (S + r)) → ∀ r, D x u (S + r) = D x v (S + r) := by
    intro u v hu hv hh r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      by_cases hr : r < Q
      · exact hh r hr
      · have h1 := ih (r - Q) (by omega)
        have p1 := per u hu (S + (r - Q)) (by omega)
        have p2 := per v hv (S + (r - Q)) (by omega)
        rw [show S + (r - Q) + Q = S + r by omega] at p1 p2
        rw [p1, p2, h1]
  let g : Nat → Nat → Bool := fun i r => if r < Q then D x i (S + r) else D x ((i : Int) + 1) (S + (r - Q))
  have key : ∀ i j : Nat, i < j → j < 2 ^ (2 * Q) + 1 →
      Rule30LeftUnbounded.code (g i) (2 * Q) = Rule30LeftUnbounded.code (g j) (2 * Q) → False := by
    intro i j hij hj h
    have c := Rule30LeftUnbounded.code_inj _ _ _ h
    have a0 := ext i j (by omega) (by omega) fun r hr => by
      have := c r (by omega)
      simpa [g, hr] using this
    have a1 := ext ((i : Int) + 1) ((j : Int) + 1) (by omega) (by omega) fun r hr => by
      have := c (Q + r) (by omega)
      simpa [g, show ¬ Q + r < Q by omega] using this
    have back : ∀ k : Nat, (∀ r, D x ((i : Int) - k) (S + r) = D x ((j : Int) - k) (S + r)) ∧
        ∀ r, D x ((i : Int) - k + 1) (S + r) = D x ((j : Int) - k + 1) (S + r) := by
      intro k
      induction k with
      | zero => exact ⟨by simpa using a0, by simpa using a1⟩
      | succ k ih =>
        refine ⟨fun r => ?_, fun r => ?_⟩
        · have s1 := D_step x ((i : Int) - k) (S + r)
          have s2 := D_step x ((j : Int) - k) (S + r)
          have h1 := ih.2 (r + 1)
          rw [← Nat.add_assoc, s1, s2, ih.1 r, ih.2 r] at h1
          have := rule_cancel h1
          rwa [show (i : Int) - k - 1 = (i : Int) - ((k + 1 : Nat) : Int) by omega,
            show (j : Int) - k - 1 = (j : Int) - ((k + 1 : Nat) : Int) by omega] at this
        · rw [show (i : Int) - ((k + 1 : Nat) : Int) + 1 = (i : Int) - k by omega,
            show (j : Int) - ((k + 1 : Nat) : Int) + 1 = (j : Int) - k by omega]
          exact ih.1 r
    have last := (back j).1 0
    have w : D x ((i : Int) - j) (S + 0) = false := evol_eq_false_of_lt left (S + 0) _ (by omega)
    have b : D x ((j : Int) - j) (S + 0) = true := by
      show evol x (S + 0) ((j : Int) - j - ((S + 0 : Nat) : Int)) = true
      rw [show (j : Int) - j - ((S + 0 : Nat) : Int) = 0 - ((S + 0 : Nat) : Int) by omega]
      exact evol_left_edge h0 left (S + 0)
    rw [w, b] at last
    exact absurd last (by decide)
  have := Rule30LeftUnbounded.pigeonhole (2 ^ (2 * Q)) (2 ^ (2 * Q) + 1) (fun i => Rule30LeftUnbounded.code (g i) (2 * Q))
    (fun i _ => Rule30LeftUnbounded.code_lt _ _) fun i j hi hj h => by
      rcases Nat.lt_trichotomy i j with l | l | l
      · exact (key i j l hj h).elim
      · exact l
      · exact (key j i l hi h.symm).elim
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
