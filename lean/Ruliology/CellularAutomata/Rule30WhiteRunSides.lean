module

public import Ruliology.CellularAutomata.Rule30RunBit

/-!
# A white run compares the two sides of its column

Take any column `i` of any Rule 30 evolution and a white run of length `q` of that column that starts
at tick `t`. Let `a` and `b` be the distances from `i` to the nearest black cell on the left and on
the right in the row at tick `t`. No period and no leftmost black cell is assumed.

* `law`: either `a = b < q`, or `a` and `b` differ and the smaller one is `q`.
* `run_of_ne`: conversely, if `a` and `b` differ, the run has length `min a b`.
* `reading`: at tick `t + j` of the run, and at the first tick after it (`j = q`), the right neighbor is
  black exactly if `b ≤ j + 1`. So `b` alone gives the right neighbor at every tick of the run, and the
  bit at the start of the next black run, which `Rule30RunBit` follows from there.
* `sides`: at every tick of the run but the last the two neighbors agree, and at the last they differ.

**Proof.** If the row is white at all distances up to `d`, then `d + 1` ticks later the column is the XOR
of the two cells at distance `d + 1` (`apex`). For `reading`, beside a white cell the cells at distances
`1, …, m` are all white one tick later exactly if those at distances `1, …, m + 1` are white now.

For the center of the single black cell, `Rule30CenterRuns` has `reading` inside the run (`col_one`) and
the case `a = b < q` with more detail, the whole row left of the center down to distance `q - 1`
(`pre_triangle`). Added here: the case of unequal distances, which fixes the end of the run, its
converse, the first tick after the run, and all of it for every column and row. The law does not
exclude any center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WhiteRunSides

open Rule30Jen Rule30Realization

set_option autoImplicit false

/-- The cells at distance less than `a` from column `i` are white at tick `t`. -/
def Clear (x : Int → Bool) (i : Int) (t a : Nat) : Prop :=
  ∀ p : Int, i - a < p → p < i + a → evol x t p = false

theorem step (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t + 1) p = xor (evol x t (p - 1)) (evol x t p || evol x t (p + 1)) := rfl

variable {x : Int → Bool} {i : Int} {t : Nat}

theorem Clear.next {a : Nat} (h : Clear x i t (a + 1)) : Clear x i (t + 1) a := by
  intro p h1 h2
  rw [step, h (p - 1) (by omega) (by omega), h p (by omega) (by omega),
    h (p + 1) (by omega) (by omega)]
  rfl

/-- **The apex.** A white interval around the column passes on the XOR of the two cells at its ends. -/
theorem apex (d : Nat) : ∀ t, Clear x i t (d + 1) →
    evol x (t + (d + 1)) i = xor (evol x t (i - (d + 1 : Nat))) (evol x t (i + (d + 1 : Nat))) := by
  induction d with
  | zero =>
    intro t h
    rw [show t + (0 + 1) = t + 1 by omega, step, h i (by omega) (by omega)]
    simp
  | succ d ih =>
    intro t h
    have l : evol x (t + 1) (i - (d + 1 : Nat)) = evol x t (i - (d + 1 + 1 : Nat)) := by
      rw [step, h (i - (d + 1 : Nat)) (by omega) (by omega),
        h (i - (d + 1 : Nat) + 1) (by omega) (by omega),
        show i - ((d + 1 : Nat) : Int) - 1 = i - ((d + 1 + 1 : Nat) : Int) by omega]
      simp
    have r : evol x (t + 1) (i + (d + 1 : Nat)) = evol x t (i + (d + 1 + 1 : Nat)) := by
      rw [step, h (i + (d + 1 : Nat) - 1) (by omega) (by omega),
        h (i + (d + 1 : Nat)) (by omega) (by omega),
        show i + ((d + 1 : Nat) : Int) + 1 = i + ((d + 1 + 1 : Nat) : Int) by omega]
      simp
    have := ih (t + 1) h.next
    rwa [l, r, show t + 1 + (d + 1) = t + (d + 1 + 1) by omega] at this

/-- Below a white interval the column stays white. -/
theorem Clear.column (a : Nat) : ∀ t, Clear x i t a → ∀ k, k < a → evol x (t + k) i = false := by
  induction a with
  | zero => intro t _ k hk; omega
  | succ a ih =>
    intro t h k hk
    cases k with
    | zero => exact h i (by omega) (by omega)
    | succ k =>
      have := ih (t + 1) h.next k (by omega)
      rwa [show t + 1 + k = t + (k + 1) by omega] at this

theorem Clear.grow {a : Nat} (h : Clear x i t a) (l : evol x t (i - (a : Nat)) = false)
    (r : evol x t (i + (a : Nat)) = false) : Clear x i t (a + 1) := by
  intro p h1 h2
  by_cases e : p = i - (a : Nat)
  · rw [e]; exact l
  · by_cases e' : p = i + (a : Nat)
    · rw [e']; exact r
    · exact h p (by omega) (by omega)

/-- **The two sides of a white run.** At the first tick of a white run of length `q`, either the
nearest black cells on both sides are at the same distance `a < q`, or there is no black cell at
distance less than `q` and exactly one at distance `q`. -/
theorem law {q : Nat} (pos : 0 < q) (white : ∀ k, k < q → evol x (t + k) i = false)
    (black : evol x (t + q) i = true) :
    (∃ a : Nat, 0 < a ∧ a < q ∧ Clear x i t a ∧
      evol x t (i - a) = true ∧ evol x t (i + a) = true) ∨
    (Clear x i t q ∧ evol x t (i - q) ≠ evol x t (i + q)) := by
  have all : ∀ d, d < q → (∃ a : Nat, 0 < a ∧ a < q ∧ Clear x i t a ∧
      evol x t (i - a) = true ∧ evol x t (i + a) = true) ∨ Clear x i t (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine Or.inr fun p h1 h2 => ?_
      rw [show p = i by omega]
      exact white 0 pos
    | succ d ih =>
      intro hd
      rcases ih (by omega) with h | h
      · exact Or.inl h
      · have e := apex d t h
        rw [white (d + 1) hd] at e
        cases l : evol x t (i - (d + 1 : Nat)) <;> cases r : evol x t (i + (d + 1 : Nat)) <;>
          rw [l, r] at e
        · exact Or.inr (h.grow l r)
        · exact absurd e (by decide)
        · exact absurd e (by decide)
        · exact Or.inl ⟨d + 1, by omega, hd, h, l, r⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  rcases all d (by omega) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, fun e => ?_⟩
    have := apex d t h
    rw [black, e, Bool.xor_self] at this
    exact absurd this (by decide)

/-- **Converse for unequal distances.** If the nearest black cell is at distance `q` on one side only,
the column is white for exactly `q` ticks. -/
theorem run_of_ne {q : Nat} (pos : 0 < q) (h : Clear x i t q)
    (ne : evol x t (i - q) ≠ evol x t (i + q)) :
    (∀ k, k < q → evol x (t + k) i = false) ∧ evol x (t + q) i = true := by
  refine ⟨h.column q t, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  rw [apex d t h]
  revert ne
  cases evol x t (i - (d + 1 : Nat)) <;> cases evol x t (i + (d + 1 : Nat)) <;> simp

/-! ### The right neighbor -/

/-- The cells at the distances `1, …, m` to the right are white. -/
def Right (x : Int → Bool) (i : Int) (t m : Nat) : Prop :=
  ∀ k : Nat, 0 < k → k ≤ m → evol x t (i + k) = false

theorem right_step {m : Nat} (pos : 0 < m) (c : evol x t i = false) :
    Right x i (t + 1) m ↔ Right x i t (m + 1) := by
  constructor
  · intro h
    have all : ∀ k : Nat, k ≤ m → evol x t (i + k) = false ∧ (0 < k → evol x t (i + (k + 1 : Nat)) = false) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨by simpa using c, fun h => absurd h (by omega)⟩
      | succ k ih =>
        intro hk
        have e := h (k + 1) (by omega) hk
        rw [step, show i + ((k + 1 : Nat) : Int) - 1 = i + (k : Int) by omega, (ih (by omega)).1,
          show i + ((k + 1 : Nat) : Int) + 1 = i + ((k + 1 + 1 : Nat) : Int) by omega] at e
        simpa using e
    intro k h0 hk
    by_cases e : k = m + 1
    · rw [e]; exact (all m (Nat.le_refl _)).2 pos
    · exact (all k (by omega)).1
  · intro h k h0 hk
    have a : evol x t (i + (k : Int) - 1) = false := by
      by_cases e : k = 1
      · rw [e, show i + ((1 : Nat) : Int) - 1 = i by omega]; exact c
      · rw [show i + (k : Int) - 1 = i + ((k - 1 : Nat) : Int) by omega]
        exact h (k - 1) (by omega) (by omega)
    rw [step, a, h k h0 (by omega),
      show i + (k : Int) + 1 = i + ((k + 1 : Nat) : Int) by omega, h (k + 1) (by omega) (by omega)]
    rfl

theorem right_iff {m : Nat} (pos : 0 < m) : ∀ j, (∀ k, k < j → evol x (t + k) i = false) →
    (Right x i (t + j) m ↔ Right x i t (m + j)) := by
  intro j
  induction j generalizing m with
  | zero => intro _; exact Iff.rfl
  | succ j ih =>
    intro white
    have := right_step pos (white j (by omega))
    rw [← Nat.add_assoc, this, ih (by omega) fun k hk => white k (by omega),
      show m + 1 + j = m + (j + 1) by omega]

/-- **The right neighbor in a white run.** After `j` white ticks the right neighbor is black exactly if
one of the cells at the distances `1, …, j + 1` was black at the first of them. The tick `t + j` may be
the first tick after the run. -/
theorem reading {j : Nat} (white : ∀ k, k < j → evol x (t + k) i = false) :
    evol x (t + j) (i + 1) = true ↔ ∃ k : Nat, 0 < k ∧ k ≤ j + 1 ∧ evol x t (i + k) = true := by
  have h := right_iff (x := x) (i := i) (t := t) (m := 1) (by omega) j white
  constructor
  · intro b
    apply Classical.byContradiction
    intro no
    have : Right x i t (1 + j) := fun k h0 hk =>
      Bool.eq_false_iff.mpr fun e => no ⟨k, h0, by omega, e⟩
    have := h.mpr this 1 (by omega) (by omega)
    rw [show i + ((1 : Nat) : Int) = i + 1 by omega, b] at this
    exact absurd this (by decide)
  · rintro ⟨k, h0, hk, e⟩
    apply Classical.byContradiction
    intro no
    have : Right x i (t + j) 1 := by
      intro k' h0 hk
      rw [show k' = 1 by omega, show i + ((1 : Nat) : Int) = i + 1 by omega]
      exact Bool.eq_false_iff.mpr no
    have := h.mp this k h0 (by omega)
    rw [e] at this
    exact absurd this (by decide)

/-- Beside a white cell the two neighbors differ exactly if the column is black one tick later. -/
theorem sides (c : evol x t i = false) :
    xor (evol x t (i - 1)) (evol x t (i + 1)) = evol x (t + 1) i := by
  rw [step, c]; rfl

end Rule30WhiteRunSides
end Ruliology.CellularAutomata
