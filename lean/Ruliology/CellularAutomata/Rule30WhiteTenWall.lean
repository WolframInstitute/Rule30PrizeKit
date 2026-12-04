module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Rule 30: columns with white runs of at least ten, periodic or not

Say `c` is in the class (`Ten c`) if `c 0` is black and starts a black run, every white run
that follows a black cell has length at least ten, every black run that ends has length 1, 2, 4
or at least 9 (no black run has length 3 or 5 to 8), and `c` has infinitely many black and
infinitely many white cells. Nothing is periodic. By the strip computations of the notes of November 2026 this is the
largest class with white runs of at least ten for which the column on the right is a function of
the column: a black run of length 3 needs white runs of 18, and runs of 5 to 8 need 16
(`Rule30WhiteEighteenWall`).

* `exists_after`: **the right half is captured.** If column `i` of any configuration is in the
  class from time `t0`, then at the first cell of some black run the three cells right of it read
  white, white, black one step later (`After`). A white run is *bad* if the three cells right of
  the column are white at its first cell; after a white run that is not bad, column `i + 1` is
  black from its third cell until the next black run, at least nine steps, and the kit's
  `Rule30FiniteBlackRuns.nine_black`, applied one column to the right, gives `After` there.
  After a black run of at least 9 the white run is never bad (`nine_black` on column `i`). Three
  bad white runs in a row are impossible: a certificate on the ten cells right of the column,
  with the eleventh free at every step and every allowed run length, checked by `decide`.
* `right_of_law`: **the law.** From such a black run on, at every white cell `t` of column `i`,
  column `i + 1` is `U c t`, whatever the right half is: white at the first white cell after a
  black run of length 1 or at least 9, white at the second white cell after a black run of
  length 1, black at every other white cell. (In the notes: `g(1), g(2), g(4), g(r ≥ 9) = 2, 0,
  0, 1` white cells before column `i + 1` turns black.)
* `law_of_evol`: so `c (k + 1) = left k xor (c k || U c k)`, where `left` is column `i - 1`.
* `evol_of_law`: **conversely**, a `c` of the class and a left start whose driven left half
  `Rule30DrivenLeft.L c s` returns `c` through that law give a configuration whose column `0` is
  `c` for ever (with the right half `101` and white beyond).
* `ten_column_iff`: **the equivalence.** Some configuration that is white far to the left has a
  column that is in the class from some time on, if and only if some left start that is white
  far to the left, driven by some wall `c` of the class, satisfies the law at every step.

So "every column of every configuration that is white far to the left, with infinitely many
black and white cells, has infinitely many white runs of length at most 9 after a black cell,
or infinitely many black runs of length 3 or 5 to 8" is equivalent to a statement about a half
line beside a prescribed wall. Whether the class is empty is open, and nothing here decides it.
The class contains the pulse trains of `Rule30SparsePulseWall` (black runs of length 1) and the
columns of `Rule30NineBlackWall` whose white runs are at least ten (both modules proposed in pull
request #475).

Only the start uses the certificate. After it, the proof is three facts about one column: after
`After`, a black run of length 1, 2, 4 or at least 9 leaves column `i + 1` black from the third
white cell on (`resp_one`, `resp_two`, `resp_four`, `resp_nine`); under white cells a black cell
of column `i + 1` stays black (`latch`); and nine black cells of column `i + 1` give `After` at the
next black run (`after_at`). The reduction is from Trevor Cappallo's and Claude's (Anthropic)
notes of November 2026 (class M3 and its largest form).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WhiteTenWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30FiniteBlackRuns
open Rule30BlackRuns (stepRow)

/-! ### The class -/

/-- A black run of `c` starts at `a`. -/
def Start (c : Nat → Bool) (a : Nat) : Prop := c a = true ∧ (a = 0 ∨ c (a - 1) = false)

/-- `c` starts with a black run; every white run after a black cell has length at least ten;
no black run has length 3 or 5 to 8 (so every black run that ends has length 1, 2, 4 or at
least 9); and `c` has infinitely many black and infinitely many white cells. -/
def Ten (c : Nat → Bool) : Prop :=
  c 0 = true ∧
  (∀ t, c t = true → c (t + 1) = false → ∀ s, 1 ≤ s → s ≤ 10 → c (t + s) = false) ∧
  (∀ a, Start c a → c (a + 1) = true → c (a + 2) = true → c (a + 3) = true) ∧
  (∀ a, Start c a → (∀ s, s < 5 → c (a + s) = true) → ∀ s, s < 9 → c (a + s) = true) ∧
  (∀ t, ∃ t', t ≤ t' ∧ c t' = true) ∧ (∀ t, ∃ t', t ≤ t' ∧ c t' = false)

theorem Ten.shift {c : Nat → Bool} (h : Ten c) {T : Nat} (hT : Start c T) :
    Ten (fun k => c (T + k)) := by
  obtain ⟨h0, hw, h3, h9, hb, hwh⟩ := h
  have hS : ∀ a, Start (fun k => c (T + k)) a → Start c (T + a) := by
    rintro a ⟨ha1, ha2⟩
    refine ⟨ha1, ?_⟩
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0; exact hT.2
    · rcases ha2 with ha | ha
      · omega
      · right; rw [show T + a - 1 = T + (a - 1) by omega]; exact ha
  refine ⟨hT.1, fun t ht ht1 s h1 h2 => ?_, fun a ha h1 h2 => ?_, fun a ha h5 s hs => ?_,
    fun t => ?_, fun t => ?_⟩
  · have := hw (T + t) ht ht1 s h1 h2
    rwa [Nat.add_assoc] at this
  · have := h3 (T + a) (hS a ha) h1 h2
    rwa [Nat.add_assoc] at this
  · have := h9 (T + a) (hS a ha) (fun s hs => by
      have := h5 s hs
      show c (T + a + s) = true
      rw [Nat.add_assoc]; exact this) s hs
    show c (T + (a + s)) = true
    rw [← Nat.add_assoc]; exact this
  · obtain ⟨t', h1, h2⟩ := hb (T + t)
    exact ⟨t' - T, by omega, by show c (T + (t' - T)) = true; rw [show T + (t' - T) = t' by omega]; exact h2⟩
  · obtain ⟨t', h1, h2⟩ := hwh (T + t)
    exact ⟨t' - T, by omega, by show c (T + (t' - T)) = false; rw [show T + (t' - T) = t' by omega]; exact h2⟩

/-- Cell `k - j` of `c`, read as white before time `0`. -/
def back (c : Nat → Bool) (k j : Nat) : Bool := decide (j ≤ k) && c (k - j)

/-- **The law** for the column right of the wall, at a white cell `k` of `c`: white at the
first white cell after a black run of length 1 or at least 9, white at the second white cell
after a black run of length 1, black at every other white cell. -/
def U (c : Nat → Bool) (k : Nat) : Bool :=
  !((back c k 1 && (!back c k 2 || back c k 5)) || (!back c k 1 && back c k 2 && !back c k 3))

/-- The first cell after `a` with a given colour. -/
theorem first_after (c : Nat → Bool) (b : Bool) (a : Nat) (h : ∃ t', a + 1 ≤ t' ∧ c t' = b) :
    ∃ p, a < p ∧ c p = b ∧ ∀ j, a < j → j < p → c j = !b := by
  obtain ⟨t', h1, h2⟩ := h
  have key : ∀ n, (∀ j, a < j → j ≤ a + n → c j = !b) ∨
      ∃ p, a < p ∧ c p = b ∧ ∀ j, a < j → j < p → c j = !b := by
    intro n
    induction n with
    | zero => exact Or.inl (fun j h1 h2 => by omega)
    | succ n ih =>
      rcases ih with hw | hp
      · by_cases hc : c (a + n + 1) = b
        · exact Or.inr ⟨a + n + 1, by omega, hc, fun j h1 h2 => hw j h1 (by omega)⟩
        · refine Or.inl (fun j h1 h2 => ?_)
          rcases Nat.lt_or_ge j (a + n + 1) with hlt | hge
          · exact hw j h1 (by omega)
          · rw [show j = a + n + 1 by omega]
            cases b <;> cases hcb : c (a + n + 1) <;> simp_all
      · exact Or.inr hp
  rcases key (t' - a) with hw | hp
  · have := hw t' (by omega) (by omega)
    rw [h2] at this; cases b <;> exact absurd this (by decide)
  · exact hp

/-! ### Local steps -/

theorem evol_step (x : Int → Bool) (t : Nat) (p q r : Int) (hq : q = p + 1) (hr : r = p + 2) :
    evol x (t + 1) q = rule (evol x t p) (evol x t q) (evol x t r) := by
  subst hq; subst hr
  show rule (evol x t (p + 1 - 1)) (evol x t (p + 1)) (evol x t (p + 1 + 1)) = _
  rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega]

/-- The state one step after the first cell `a` of a black run of column `i`: the three cells
right of the column read white, white, black. -/
def After (x : Int → Bool) (i : Int) (a : Nat) : Prop :=
  evol x (a + 1) (i + 1) = false ∧ evol x (a + 1) (i + 2) = false ∧ evol x (a + 1) (i + 3) = true

theorem after_of_start (x : Int → Bool) (i : Int) (a : Nat) (h0 : evol x a i = true)
    (h1 : evol x a (i + 1) = true) (h2 : evol x a (i + 2) = false) (h3 : evol x a (i + 3) = true) :
    After x i a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_step x a i (i + 1) (i + 2) (by omega) (by omega), h0, h1, h2]; rfl
  · rw [evol_step x a (i + 1) (i + 2) (i + 3) (by omega) (by omega), h1, h2, h3]; rfl
  · rw [evol_step x a (i + 2) (i + 3) (i + 4) (by omega) (by omega), h2, h3]
    cases evol x a (i + 4) <;> rfl

/-- A black run of length 1: white, white, black at the first three white cells. -/
theorem resp_one (x : Int → Bool) (i : Int) (a : Nat) (h : After x i a)
    (h1 : evol x (a + 1) i = false) (h2 : evol x (a + 2) i = false) :
    evol x (a + 2) (i + 1) = false ∧ evol x (a + 3) (i + 1) = true := by
  have e1 : evol x (a + 2) (i + 1) =
      rule (evol x (a + 1) i) (evol x (a + 1) (i + 1)) (evol x (a + 1) (i + 2)) :=
    evol_step x (a + 1) i (i + 1) (i + 2) (by omega) (by omega)
  have e2 : evol x (a + 2) (i + 2) =
      rule (evol x (a + 1) (i + 1)) (evol x (a + 1) (i + 2)) (evol x (a + 1) (i + 3)) :=
    evol_step x (a + 1) (i + 1) (i + 2) (i + 3) (by omega) (by omega)
  have e3 : evol x (a + 3) (i + 1) =
      rule (evol x (a + 2) i) (evol x (a + 2) (i + 1)) (evol x (a + 2) (i + 2)) :=
    evol_step x (a + 2) i (i + 1) (i + 2) (by omega) (by omega)
  rw [e3, e1, e2, h1, h2, h.1, h.2.1, h.2.2]
  exact ⟨rfl, rfl⟩

/-- A black run of length 2: black at its first white cell. -/
theorem resp_two (x : Int → Bool) (i : Int) (a : Nat) (h : After x i a)
    (h1 : evol x (a + 1) i = true) : evol x (a + 2) (i + 1) = true := by
  rw [evol_step x (a + 1) i (i + 1) (i + 2) (by omega) (by omega), h1, h.1, h.2.1]; rfl

/-- A black run of length 4: black at its first white cell. -/
theorem resp_four (x : Int → Bool) (i : Int) (a : Nat) (h : After x i a)
    (h1 : evol x (a + 1) i = true) (h2 : evol x (a + 2) i = true) (h3 : evol x (a + 3) i = true) :
    evol x (a + 4) (i + 1) = true := by
  have u2 : evol x (a + 2) (i + 1) = true := resp_two x i a h h1
  have v2 : evol x (a + 2) (i + 2) = true := by
    rw [evol_step x (a + 1) (i + 1) (i + 2) (i + 3) (by omega) (by omega), h.1, h.2.1, h.2.2]; rfl
  have u3 : evol x (a + 3) (i + 1) = false := by
    rw [evol_step x (a + 2) i (i + 1) (i + 2) (by omega) (by omega), h2, u2, v2]; rfl
  have v3 : evol x (a + 3) (i + 2) = false := by
    rw [evol_step x (a + 2) (i + 1) (i + 2) (i + 3) (by omega) (by omega), u2, v2]
    cases evol x (a + 2) (i + 3) <;> rfl
  rw [evol_step x (a + 3) i (i + 1) (i + 2) (by omega) (by omega), h3, u3, v3]; rfl

/-- A black run of length at least 9 ending at `b`: white, then black, at its first two white
cells. -/
theorem resp_nine (x : Int → Bool) (i : Int) (b : Nat)
    (h9 : ∀ s, s < 9 → evol x (b + s) i = true) (hw : evol x (b + 9) i = false) :
    evol x (b + 9) (i + 1) = false ∧ evol x (b + 10) (i + 1) = true := by
  have h := nine_black x b i h9
  refine ⟨h.1, ?_⟩
  rw [evol_step x (b + 9) i (i + 1) (i + 2) (by omega) (by omega), hw, h.1, h.2]; rfl

/-- At a white cell `τ` followed by another white cell, column `i + 1` is black two steps later
unless the three cells right of the column are all white at `τ`. -/
theorem good_two (x : Int → Bool) (i : Int) (τ : Nat) (h0 : evol x τ i = false)
    (h1 : evol x (τ + 1) i = false)
    (hg : (evol x τ (i + 1) || evol x τ (i + 2) || evol x τ (i + 3)) = true) :
    evol x (τ + 2) (i + 1) = true := by
  rw [evol_step x (τ + 1) i (i + 1) (i + 2) (by omega) (by omega), h1,
    evol_step x τ i (i + 1) (i + 2) (by omega) (by omega),
    evol_step x τ (i + 1) (i + 2) (i + 3) (by omega) (by omega), h0]
  revert hg
  cases evol x τ (i + 1) <;> cases evol x τ (i + 2) <;> cases evol x τ (i + 3) <;> decide

/-- Nine black cells of column `i + 1` up to the first cell `a'` of a black run give `After`
there. -/
theorem after_at (x : Int → Bool) (i : Int) (b a' : Nat) (h9 : b + 8 ≤ a')
    (hu : ∀ j, b ≤ j → j ≤ a' → evol x j (i + 1) = true) (hp : evol x a' i = true) :
    After x i a' := by
  have h := nine_black x (a' - 8) (i + 1) (fun s hs => hu (a' - 8 + s) (by omega) (by omega))
  rw [show a' - 8 + 9 = a' + 1 by omega] at h
  have hu' : evol x a' (i + 1) = true := hu a' (by omega) (Nat.le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · rw [evol_step x a' i (i + 1) (i + 2) (by omega) (by omega), hp, hu']
    cases evol x a' (i + 2) <;> rfl
  · have := h.1
    rwa [show i + 1 + 1 = i + 2 by omega] at this
  · have := h.2
    rwa [show i + 1 + 2 = i + 3 by omega] at this

/-- Under white cells, a black cell of column `i + 1` stays black. -/
theorem latch (x : Int → Bool) (i : Int) (b : Nat) (hb : evol x b (i + 1) = true) :
    ∀ m, (∀ j, j < m → evol x (b + j) i = false) → evol x (b + m) (i + 1) = true
  | 0, _ => hb
  | m + 1, hw => by
    have ih := latch x i b hb m (fun j hj => hw j (by omega))
    rw [show b + (m + 1) = b + m + 1 by omega,
      evol_step x (b + m) i (i + 1) (i + 2) (by omega) (by omega), hw m (by omega), ih]
    cases evol x (b + m) (i + 2) <;> rfl

/-! ### Runs of the wall -/

/-- After the first cell `T` of a black run, up to a white cell `t` with no new black run in
between: black on `[T, T + r)`, white on `[T + r, t]`. -/
theorem run_shape (c : Nat → Bool) (T t : Nat) (hT : c T = true) (hTt' : T ≤ t)
    (hns : ∀ j, T < j → j ≤ t → ¬ (c j = true ∧ c (j - 1) = false)) (ht : c t = false) :
    ∃ r, 1 ≤ r ∧ T + r ≤ t ∧ (∀ s, s < r → c (T + s) = true) ∧
      ∀ j, T + r ≤ j → j ≤ t → c j = false := by
  have hTt : T < t := by
    rcases Nat.lt_or_ge T t with h | h
    · exact h
    · have : t = T := by omega
      rw [this, hT] at ht; exact absurd ht (by decide)
  obtain ⟨p, hp1, hp2, hp3⟩ := first_after c false T ⟨t, by omega, ht⟩
  have hpt : p ≤ t := by
    rcases Nat.lt_or_ge t p with h | h
    · have := hp3 t (by omega) h; rw [ht] at this; exact absurd this (by decide)
    · exact h
  refine ⟨p - T, by omega, by omega, fun s hs => ?_, fun j h1 h2 => ?_⟩
  · rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0; simpa using hT
    · have := hp3 (T + s) (by omega) (by omega); simpa using this
  · have key : ∀ n, p + n ≤ t → c (p + n) = false := by
      intro n
      induction n with
      | zero => intro _; simpa using hp2
      | succ n ih =>
        intro hn
        have h0 := ih (by omega)
        cases hc : c (p + (n + 1)) with
        | false => rfl
        | true =>
          exfalso
          exact hns (p + (n + 1)) (by omega) hn ⟨hc, by rw [show p + (n + 1) - 1 = p + n by omega]; exact h0⟩
    have := key (j - p) (by omega)
    rwa [show p + (j - p) = j by omega] at this

/-- Before a black run that does not start at `0`, ten white cells. -/
theorem prev_white {c : Nat → Bool} (h : Ten c) {T : Nat} (hS : Start c T) (hT : 0 < T) :
    ∀ s, 1 ≤ s → s ≤ 10 → c (T - s) = false := by
  have key : ∀ n, (∀ j, T - n ≤ j → j < T → c j = false) ∨
      ∃ b, b < T ∧ c b = true ∧ ∀ j, b < j → j < T → c j = false := by
    intro n
    induction n with
    | zero => exact Or.inl (fun j h1 h2 => by omega)
    | succ n ih =>
      rcases ih with hl | hr
      · rcases Nat.lt_or_ge n T with hn | hn
        · cases hc : c (T - (n + 1)) with
          | true => exact Or.inr ⟨T - (n + 1), by omega, hc, fun j h1 h2 => hl j (by omega) h2⟩
          | false =>
            refine Or.inl (fun j h1 h2 => ?_)
            rcases Nat.lt_or_ge j (T - n) with hj | hj
            · rw [show j = T - (n + 1) by omega]; exact hc
            · exact hl j hj h2
        · exact Or.inl (fun j h1 h2 => hl j (by omega) h2)
      · exact Or.inr hr
  rcases key T with hl | ⟨b, hb1, hb2, hb3⟩
  · have := hl 0 (by omega) hT; rw [h.1] at this; exact absurd this (by decide)
  · have hb1' : b + 1 < T := by
      rcases Nat.lt_or_ge (b + 1) T with h' | h'
      · exact h'
      · have e : b = T - 1 := by omega
        rcases hS.2 with h0 | h1
        · omega
        · rw [← e, hb2] at h1; exact absurd h1 (by decide)
    have hw := h.2.1 b hb2 (hb3 (b + 1) (by omega) hb1')
    have hT11 : b + 11 ≤ T := by
      rcases Nat.lt_or_ge T (b + 11) with h' | h'
      · have := hw (T - b) (by omega) (by omega)
        rw [show b + (T - b) = T by omega, hS.1] at this; exact absurd this (by decide)
      · exact h'
    intro s h1 h2
    exact hb3 (T - s) (by omega) (by omega)

/-- A black run of the class has length 1, 2, 4 or at least 9. -/
theorem run_class {c : Nat → Bool} (h : Ten c) {T r : Nat} (hS : Start c T) (hr : 1 ≤ r)
    (hb : ∀ s, s < r → c (T + s) = true) (hw : c (T + r) = false) :
    r = 1 ∨ r = 2 ∨ r = 4 ∨ 9 ≤ r := by
  rcases Nat.lt_or_ge r 9 with h9 | h9
  · have h3 : r ≠ 3 := by
      intro e; subst e
      have := h.2.2.1 T hS (hb 1 (by omega)) (hb 2 (by omega))
      rw [hw] at this; exact absurd this (by decide)
    have h5 : ¬ (5 ≤ r) := by
      intro h5
      have := h.2.2.2.1 T hS (fun s hs => hb s (by omega)) r h9
      rw [hw] at this; exact absurd this (by decide)
    omega
  · exact Or.inr (Or.inr (Or.inr h9))

/-- After a black run, ten white cells. -/
theorem white_ten {c : Nat → Bool} (h : Ten c) {T r : Nat} (hr : 1 ≤ r)
    (hb : ∀ s, s < r → c (T + s) = true) (hw : c (T + r) = false) :
    ∀ s, s ≤ 9 → c (T + r + s) = false := by
  intro s hs
  have := h.2.1 (T + r - 1) (by rw [show T + r - 1 = T + (r - 1) by omega]; exact hb (r - 1) (by omega))
    (by rw [show T + r - 1 + 1 = T + r by omega]; exact hw) (s + 1) (by omega) (by omega)
  rwa [show T + r - 1 + (s + 1) = T + r + s by omega] at this

/-! ### The law of column `i + 1` -/

/-- From the third white cell of the run on, column `i + 1` is black. -/
theorem latched (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (T r t : Nat)
    (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ 9 ≤ r) (hb : ∀ s, s < r → c (T + s) = true)
    (hw : ∀ j, T + r ≤ j → j ≤ t → c j = false) (h2 : T + r + 2 ≤ t)
    (hcol : ∀ k, k ≤ t → evol x (t0 + k) i = c k) (hA : r < 9 → After x i (t0 + T)) :
    evol x (t0 + t) (i + 1) = true := by
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q, T + r ≤ q ∧ q ≤ t ∧ evol x (t0 + q) (i + 1) = true := by
    rcases hr with e | e | e | e
    · subst e
      have h1 : evol x (t0 + T + 1) i = false := by
        rw [Nat.add_assoc, hcol (T + 1) (by omega)]; exact hw (T + 1) (by omega) (by omega)
      have h2' : evol x (t0 + T + 2) i = false := by
        rw [Nat.add_assoc, hcol (T + 2) (by omega)]; exact hw (T + 2) (by omega) (by omega)
      have := (resp_one x i (t0 + T) (hA (by omega)) h1 h2').2
      exact ⟨T + 1 + 2, by omega, by omega, by rw [show t0 + (T + 1 + 2) = t0 + T + 3 by omega]; exact this⟩
    · subst e
      have h1 : evol x (t0 + T + 1) i = true := by
        rw [Nat.add_assoc, hcol (T + 1) (by omega)]; exact hb 1 (by omega)
      have := resp_two x i (t0 + T) (hA (by omega)) h1
      exact ⟨T + 2, by omega, by omega, by rw [show t0 + (T + 2) = t0 + T + 2 by omega]; exact this⟩
    · subst e
      have h1 : evol x (t0 + T + 1) i = true := by
        rw [Nat.add_assoc, hcol (T + 1) (by omega)]; exact hb 1 (by omega)
      have h2' : evol x (t0 + T + 2) i = true := by
        rw [Nat.add_assoc, hcol (T + 2) (by omega)]; exact hb 2 (by omega)
      have h3 : evol x (t0 + T + 3) i = true := by
        rw [Nat.add_assoc, hcol (T + 3) (by omega)]; exact hb 3 (by omega)
      have := resp_four x i (t0 + T) (hA (by omega)) h1 h2' h3
      exact ⟨T + 4, by omega, by omega, by rw [show t0 + (T + 4) = t0 + T + 4 by omega]; exact this⟩
    · have h9 : ∀ s, s < 9 → evol x (t0 + (T + r - 9) + s) i = true := fun s hs => by
        rw [Nat.add_assoc, hcol (T + r - 9 + s) (by omega),
          show T + r - 9 + s = T + (r - 9 + s) by omega]
        exact hb (r - 9 + s) (by omega)
      have hw9 : evol x (t0 + (T + r - 9) + 9) i = false := by
        rw [Nat.add_assoc, hcol (T + r - 9 + 9) (by omega)]; exact hw _ (by omega) (by omega)
      have := (resp_nine x i (t0 + (T + r - 9)) h9 hw9).2
      exact ⟨T + r + 1, by omega, by omega, by
        rw [show t0 + (T + r + 1) = t0 + (T + r - 9) + 10 by omega]; exact this⟩
  have := latch x i (t0 + q) hq3 (t - q) (fun j hj => by
    rw [Nat.add_assoc, hcol (q + j) (by omega)]; exact hw (q + j) (by omega) (by omega))
  rwa [show t0 + q + (t - q) = t0 + t by omega] at this

/-- The law at a white cell `t` of the white run after a black run that starts at `T`. -/
theorem right_at (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Ten c) (T r t : Nat)
    (hS : Start c T) (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ 9 ≤ r) (hb : ∀ s, s < r → c (T + s) = true)
    (hw : ∀ j, T + r ≤ j → j ≤ t → c j = false) (hrt : T + r ≤ t)
    (hcol : ∀ k, k ≤ t → evol x (t0 + k) i = c k) (hA : r < 9 → After x i (t0 + T)) :
    evol x (t0 + t) (i + 1) = U c t := by
  have hr1 : 1 ≤ r := by omega
  have hback : ∀ j, j ≤ t → back c t j = c (t - j) := fun j hj => by simp [back, hj]
  have hbefore : ∀ j, t - T < j → j ≤ t - T + 10 → back c t j = false := by
    intro j h1 h2
    rcases Nat.lt_or_ge t j with hj | hj
    · simp [back, show ¬ j ≤ t by omega]
    · rw [hback j hj]
      have hT0 : 0 < T := by omega
      have := prev_white h hS hT0 (T - (t - j)) (by omega) (by omega)
      rwa [show T - (T - (t - j)) = t - j by omega] at this
  have hU : ∀ b1 b2 b3 b5 : Bool, back c t 1 = b1 → back c t 2 = b2 → back c t 3 = b3 →
      back c t 5 = b5 → U c t = !((b1 && (!b2 || b5)) || (!b1 && b2 && !b3)) := by
    intro b1 b2 b3 b5 h1 h2 h3 h5; simp only [U, h1, h2, h3, h5]
  have ci : ∀ k, k ≤ t → evol x (t0 + k) i = c k := hcol
  rcases Nat.lt_or_ge t (T + r + 2) with hlt | hge
  · rcases Nat.lt_or_ge t (T + r + 1) with h0 | h1
    · -- the first white cell
      have et : t = T + r := by omega
      subst et
      rcases hr with e | e | e | e
      · subst e
        rw [hU true false false false (by rw [hback 1 (by omega)]; simpa using hb 0 (by omega))
          (hbefore 2 (by omega) (by omega)) (hbefore 3 (by omega) (by omega))
          (hbefore 5 (by omega) (by omega)), show t0 + (T + 1) = t0 + T + 1 by omega]
        exact (hA (by omega)).1
      · subst e
        rw [hU true true false false (by rw [hback 1 (by omega)]; simpa using hb 1 (by omega))
          (by rw [hback 2 (by omega)]; simpa using hb 0 (by omega))
          (hbefore 3 (by omega) (by omega)) (hbefore 5 (by omega) (by omega)),
          show t0 + (T + 2) = t0 + T + 2 by omega]
        exact resp_two x i (t0 + T) (hA (by omega))
          (by rw [Nat.add_assoc, ci (T + 1) (by omega)]; exact hb 1 (by omega))
      · subst e
        rw [hU true true true false (by rw [hback 1 (by omega)]; simpa using hb 3 (by omega))
          (by rw [hback 2 (by omega)]; simpa using hb 2 (by omega))
          (by rw [hback 3 (by omega)]; simpa using hb 1 (by omega))
          (hbefore 5 (by omega) (by omega)), show t0 + (T + 4) = t0 + T + 4 by omega]
        exact resp_four x i (t0 + T) (hA (by omega))
          (by rw [Nat.add_assoc, ci (T + 1) (by omega)]; exact hb 1 (by omega))
          (by rw [Nat.add_assoc, ci (T + 2) (by omega)]; exact hb 2 (by omega))
          (by rw [Nat.add_assoc, ci (T + 3) (by omega)]; exact hb 3 (by omega))
      · have h9 : ∀ s, s < 9 → evol x (t0 + (T + r - 9) + s) i = true := fun s hs => by
          rw [Nat.add_assoc, ci (T + r - 9 + s) (by omega),
            show T + r - 9 + s = T + (r - 9 + s) by omega]
          exact hb (r - 9 + s) (by omega)
        have hw9 : evol x (t0 + (T + r - 9) + 9) i = false := by
          rw [Nat.add_assoc, ci (T + r - 9 + 9) (by omega)]; exact hw _ (by omega) (by omega)
        rw [hU true true true true
          (by rw [hback 1 (by omega), show T + r - 1 = T + (r - 1) by omega]; exact hb _ (by omega))
          (by rw [hback 2 (by omega), show T + r - 2 = T + (r - 2) by omega]; exact hb _ (by omega))
          (by rw [hback 3 (by omega), show T + r - 3 = T + (r - 3) by omega]; exact hb _ (by omega))
          (by rw [hback 5 (by omega), show T + r - 5 = T + (r - 5) by omega]; exact hb _ (by omega)),
          show t0 + (T + r) = t0 + (T + r - 9) + 9 by omega]
        exact (resp_nine x i (t0 + (T + r - 9)) h9 hw9).1
    · -- the second white cell
      have et : t = T + r + 1 := by omega
      subst et
      have hwr : c (T + r) = false := hw (T + r) (by omega) (by omega)
      rcases hr with e | e | e | e
      · subst e
        rw [hU false true false false (by rw [hback 1 (by omega)]; simpa using hwr)
          (by rw [hback 2 (by omega)]; simpa using hb 0 (by omega))
          (hbefore 3 (by omega) (by omega)) (hbefore 5 (by omega) (by omega)),
          show t0 + (T + 1 + 1) = t0 + T + 2 by omega]
        exact (resp_one x i (t0 + T) (hA (by omega))
          (by rw [Nat.add_assoc, ci (T + 1) (by omega)]; exact hwr)
          (by rw [Nat.add_assoc, ci (T + 2) (by omega)]; exact hw _ (by omega) (by omega))).1
      · subst e
        have u2 := resp_two x i (t0 + T) (hA (by omega))
          (by rw [Nat.add_assoc, ci (T + 1) (by omega)]; exact hb 1 (by omega))
        have := latch x i (t0 + T + 2) u2 1 (fun j hj => by
          rw [show t0 + T + 2 + j = t0 + (T + 2) by omega, ci (T + 2) (by omega)]; exact hwr)
        rw [hU false true true false (by rw [hback 1 (by omega)]; simpa using hwr)
          (by rw [hback 2 (by omega)]; simpa using hb 1 (by omega))
          (by rw [hback 3 (by omega)]; simpa using hb 0 (by omega))
          (hbefore 5 (by omega) (by omega)), show t0 + (T + 2 + 1) = t0 + T + 2 + 1 by omega]
        exact this
      · subst e
        have u4 := resp_four x i (t0 + T) (hA (by omega))
          (by rw [Nat.add_assoc, ci (T + 1) (by omega)]; exact hb 1 (by omega))
          (by rw [Nat.add_assoc, ci (T + 2) (by omega)]; exact hb 2 (by omega))
          (by rw [Nat.add_assoc, ci (T + 3) (by omega)]; exact hb 3 (by omega))
        have := latch x i (t0 + T + 4) u4 1 (fun j hj => by
          rw [show t0 + T + 4 + j = t0 + (T + 4) by omega, ci (T + 4) (by omega)]; exact hwr)
        rw [hU false true true true (by rw [hback 1 (by omega)]; simpa using hwr)
          (by rw [hback 2 (by omega)]; simpa using hb 3 (by omega))
          (by rw [hback 3 (by omega)]; simpa using hb 2 (by omega))
          (by rw [hback 5 (by omega)]; simpa using hb 0 (by omega)),
          show t0 + (T + 4 + 1) = t0 + T + 4 + 1 by omega]
        exact this
      · have h9 : ∀ s, s < 9 → evol x (t0 + (T + r - 9) + s) i = true := fun s hs => by
          rw [Nat.add_assoc, ci (T + r - 9 + s) (by omega),
            show T + r - 9 + s = T + (r - 9 + s) by omega]
          exact hb (r - 9 + s) (by omega)
        have hw9 : evol x (t0 + (T + r - 9) + 9) i = false := by
          rw [Nat.add_assoc, ci (T + r - 9 + 9) (by omega), show T + r - 9 + 9 = T + r by omega]
          exact hwr
        rw [hU false true true true (by rw [hback 1 (by omega)]; simpa using hwr)
          (by rw [hback 2 (by omega), show T + r + 1 - 2 = T + (r - 1) by omega]; exact hb _ (by omega))
          (by rw [hback 3 (by omega), show T + r + 1 - 3 = T + (r - 2) by omega]; exact hb _ (by omega))
          (by rw [hback 5 (by omega), show T + r + 1 - 5 = T + (r - 4) by omega]; exact hb _ (by omega)),
          show t0 + (T + r + 1) = t0 + (T + r - 9) + 10 by omega]
        exact (resp_nine x i (t0 + (T + r - 9)) h9 hw9).2
  · -- from the third white cell on
    have h1 : back c t 1 = false := by rw [hback 1 (by omega)]; exact hw _ (by omega) (by omega)
    have h2 : back c t 2 = false := by rw [hback 2 (by omega)]; exact hw _ (by omega) (by omega)
    rw [show U c t = true by simp only [U, h1, h2]; cases back c t 3 <;> cases back c t 5 <;> rfl]
    exact latched x i t0 c T r t hr hb hw hge hcol hA

/-- From the first cell of a black run with `After`, every later time `t` has a last black-run
start `T ≤ t`, and `After` holds there. Only the cells of column `i` up to `t` are used. -/
theorem last_start (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Ten c)
    (hI : After x i t0) : ∀ t, (∀ k, k ≤ t → evol x (t0 + k) i = c k) →
      ∃ T, T ≤ t ∧ Start c T ∧ (∀ j, T < j → j ≤ t → ¬ (c j = true ∧ c (j - 1) = false)) ∧
        After x i (t0 + T)
  | 0, _ => ⟨0, Nat.le_refl 0, ⟨h.1, Or.inl rfl⟩, fun j h1 h2 => by omega, hI⟩
  | t + 1, hcol => by
    obtain ⟨T, hT, hS, hns, hA⟩ := last_start x i t0 c h hI t (fun k hk => hcol k (by omega))
    by_cases hnew : c (t + 1) = true ∧ c t = false
    · obtain ⟨r, hr1, hrt, hb, hw⟩ := run_shape c T t hS.1 hT hns hnew.2
      have hr := run_class h hS hr1 hb (hw (T + r) (by omega) (by omega))
      have hw10 := white_ten h hr1 hb (hw (T + r) (by omega) (by omega))
      have ht9 : T + r + 9 ≤ t := by
        rcases Nat.lt_or_ge t (T + r + 9) with hlt | hge
        · have := hw10 (t + 1 - (T + r)) (by omega)
          rw [show T + r + (t + 1 - (T + r)) = t + 1 by omega, hnew.1] at this
          exact absurd this (by decide)
        · exact hge
      have hu : ∀ j, t0 + (T + r + 2) ≤ j → j ≤ t0 + (t + 1) → evol x j (i + 1) = true := by
        intro j h1 h2
        rcases Nat.lt_or_ge j (t0 + (t + 1)) with hlt | hge
        · have := latched x i t0 c T r (j - t0) hr hb (fun j' h1' h2' => hw j' h1' (by omega))
            (by omega) (fun k hk => hcol k (by omega)) (fun _ => hA)
          rwa [show t0 + (j - t0) = j by omega] at this
        · have h' := latched x i t0 c T r t hr hb hw (by omega) (fun k hk => hcol k (by omega))
            (fun _ => hA)
          have := latch x i (t0 + t) h' 1 (fun j' hj' => by
            rw [show t0 + t + j' = t0 + t by omega, hcol t (by omega)]; exact hnew.2)
          rwa [show j = t0 + t + 1 by omega]
      have hA' := after_at x i (t0 + (T + r + 2)) (t0 + (t + 1)) (by omega) hu
        (by rw [hcol (t + 1) (Nat.le_refl _)]; exact hnew.1)
      exact ⟨t + 1, Nat.le_refl _, ⟨hnew.1, Or.inr (by rw [show t + 1 - 1 = t by omega]; exact hnew.2)⟩,
        fun j h1 h2 => by omega, hA'⟩
    · refine ⟨T, by omega, hS, fun j h1 h2 => ?_, hA⟩
      rcases Nat.lt_or_ge j (t + 1) with hlt | hge
      · exact hns j h1 (by omega)
      · rw [show j = t + 1 by omega, show t + 1 - 1 = t by omega]; exact hnew

/-- **The law of column `i + 1`**, for every right half: from the first cell of a black run with
`After`, at every white cell `t` of column `i`, column `i + 1` is `U c t`. -/
theorem right_of_law (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Ten c)
    (hI : After x i t0) (t : Nat) (hcol : ∀ k, k ≤ t → evol x (t0 + k) i = c k)
    (ht : c t = false) : evol x (t0 + t) (i + 1) = U c t := by
  obtain ⟨T, hT, hS, hns, hA⟩ := last_start x i t0 c h hI t hcol
  obtain ⟨r, hr1, hrt, hb, hw⟩ := run_shape c T t hS.1 hT hns ht
  have hr := run_class h hS hr1 hb (hw (T + r) (by omega) (by omega))
  exact right_at x i t0 c h T r t hS hr hb hw hrt hcol (fun _ => hA)

/-! ### The ten cells right of the column -/

/-- The cells at columns `i + 1, …, i + 10` at time `a`. -/
def win (x : Int → Bool) (i : Int) (a : Nat) : List Bool := rowAt x a (i + 1) 10

theorem rowAt_snoc (x : Int → Bool) (t : Nat) : ∀ (n : Nat) (p : Int),
    rowAt x t p (n + 1) = rowAt x t p n ++ [evol x t (p + n)]
  | 0, p => by
    show [evol x t p] = [evol x t (p + 0)]
    rw [Int.add_zero]
  | n + 1, p => by
    have ih := rowAt_snoc x t n (p + 1)
    show evol x t p :: rowAt x t (p + 1) (n + 1) =
      evol x t p :: (rowAt x t (p + 1) n ++ [evol x t (p + ((n + 1 : Nat) : Int))])
    rw [ih, show p + 1 + (n : Int) = p + ((n + 1 : Nat) : Int) by omega]

/-- One step of the window, with the eleventh cell as a free input. -/
def stepW (a : Bool) (w : List Bool) (f : Bool) : List Bool := stepRow a (w ++ [f])

theorem win_succ (x : Int → Bool) (i : Int) (a : Nat) :
    win x i (a + 1) = stepW (evol x a i) (win x i a) (evol x a (i + 11)) := by
  have h := stepRow_rowAt x a 10 (i + 1)
  rw [show i + 1 - 1 = i by omega, rowAt_snoc x a 10 (i + 1),
    show i + 1 + ((10 : Nat) : Int) = i + 11 by omega] at h
  exact h.symm

theorem length_win (x : Int → Bool) (i : Int) (a : Nat) : (win x i a).length = 10 :=
  length_rowAt x a 10 (i + 1)

/-- The `k` low bits of `n`, lowest first. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: bits k (n / 2)

/-- The number whose low bits are `l`, lowest first. -/
def code : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * code l

theorem bits_code : ∀ l : List Bool, bits l.length (code l) = l
  | [] => rfl
  | b :: l => by
    have ih := bits_code l
    cases b
    · simp [bits, code, ih]
    · have h1 : (1 + 2 * code l) % 2 = 1 := by omega
      have h2 : (1 + 2 * code l) / 2 = code l := by omega
      simp [bits, code, h1, h2, ih]

theorem code_lt : ∀ l : List Bool, code l < 2 ^ l.length
  | [] => by simp [code]
  | b :: l => by
    have ih := code_lt l
    have : 2 ^ (b :: l).length = 2 * 2 ^ l.length := by simp [Nat.pow_succ, Nat.mul_comm]
    rw [this]
    cases b <;> simp [code] <;> omega

/-- A set of windows as a number: bit `code w` is set if `w` is in the set. -/
def InMask (m : Nat) (w : List Bool) : Prop := m.testBit (code w) = true

/-- A white start is bad if the three cells right of the column are white. -/
def badB : List Bool → Bool
  | u :: v :: w :: _ => !(u || v || w)
  | _ => false

theorem badB_win (x : Int → Bool) (i : Int) (a : Nat) :
    badB (win x i a) = !(evol x a (i + 1) || evol x a (i + 2) || evol x a (i + 3)) := by
  show badB (evol x a (i + 1) :: evol x a (i + 1 + 1) :: evol x a (i + 1 + 1 + 1) :: _) = _
  rw [show i + 1 + 1 = i + 2 by omega, show i + 2 + 1 = i + 3 by omega]
  rfl

theorem bits_code10 {w : List Bool} (hw : w.length = 10) : bits 10 (code w) = w := by
  rw [← hw]; exact bits_code w

theorem code_lt10 {w : List Bool} (hw : w.length = 10) : code w ∈ List.range (2 ^ 10) := by
  have := code_lt w
  rw [hw] at this
  exact List.mem_range.mpr this

/-- One step of a window, on its code: bit `j` is cell `j + 1`, `a` the centre cell, `f` the free
cell. -/
def fastStep (a f : Bool) (s : Nat) : Nat :=
  (((s <<< 1) ||| a.toNat) ^^^ (s ||| (s >>> 1) ||| (f.toNat <<< 9))) % 1024

theorem fastStep_all : ((List.range (2 ^ 10)).all fun n =>
    fastStep false false n == code (stepW false (bits 10 n) false) &&
    fastStep false true n == code (stepW false (bits 10 n) true) &&
    fastStep true false n == code (stepW true (bits 10 n) false) &&
    fastStep true true n == code (stepW true (bits 10 n) true)) = true := by decide +kernel

theorem fastStep_eq {w : List Bool} (hw : w.length = 10) (a f : Bool) :
    fastStep a f (code w) = code (stepW a w f) := by
  have h := List.all_eq_true.mp fastStep_all (code w) (code_lt10 hw)
  rw [bits_code10 hw] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  cases a <;> cases f
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-- A window is bad exactly when its code is divisible by 8. -/
theorem badB_code {w : List Bool} (hw : w.length = 10) : badB w = (code w % 8 == 0) := by
  match w, hw with
  | u :: v :: x :: rest, _ =>
    cases u <;> cases v <;> cases x <;> simp [badB, code] <;> omega

/-- Every step from a window of `m`, under the centre cell `a` and either free cell, lands in
`m'`. -/
def stepOK (a : Bool) (m m' : Nat) : Bool :=
  (List.range (2 ^ 10)).all fun n => !m.testBit n ||
    (m'.testBit (fastStep a false n) && m'.testBit (fastStep a true n))

theorem stepOK_sound {a : Bool} {m m' : Nat} (h : stepOK a m m' = true) {w : List Bool}
    (hw : w.length = 10) (hm : InMask m w) (f : Bool) : InMask m' (stepW a w f) := by
  have h' := List.all_eq_true.mp h (code w) (code_lt10 hw)
  rw [show m.testBit (code w) = true from hm, fastStep_eq hw, fastStep_eq hw] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  cases f
  · exact h'.1
  · exact h'.2

/-- A chain of fifteen sets: the windows at a bad white start, one to nine white steps later,
ten or more white steps later, and one to four black steps after that. -/
def chainOK (l : List Nat) : Bool :=
  (List.range 10).all (fun d => stepOK false (l.getD d 0) (l.getD (d + 1) 0)) &&
    stepOK false (l.getD 10 0) (l.getD 10 0) &&
    (List.range 4).all (fun d => stepOK true (l.getD (10 + d) 0) (l.getD (11 + d) 0))

/-- The bad windows after a black run of length 1, 2 or 4 lie in `m`. -/
def linkOK (l : List Nat) (m : Nat) : Bool :=
  (List.range (2 ^ 10)).all fun n =>
    !((n % 8 == 0) && ((l.getD 11 0).testBit n || (l.getD 12 0).testBit n ||
      (l.getD 14 0).testBit n)) || m.testBit n

theorem white_round (x : Int → Bool) (i : Int) (l : List Nat) (hl : chainOK l = true) (a : Nat)
    (h0 : InMask (l.getD 0 0) (win x i a)) :
    ∀ e, (∀ j, j < e → evol x (a + j) i = false) → InMask (l.getD (min e 10) 0) (win x i (a + e)) := by
  simp only [chainOK, Bool.and_eq_true] at hl
  obtain ⟨⟨hl1, hl2⟩, _⟩ := hl
  intro e
  induction e with
  | zero => intro _; simpa using h0
  | succ e ih =>
    intro hw
    have ih' := ih (fun j hj => hw j (by omega))
    have hs : win x i (a + (e + 1)) = stepW false (win x i (a + e)) (evol x (a + e) (i + 11)) := by
      rw [← hw e (by omega), show a + (e + 1) = a + e + 1 by omega]; exact win_succ x i (a + e)
    rw [hs]
    rcases Nat.lt_or_ge e 10 with hlt | hge
    · have h2 := List.all_eq_true.mp hl1 e (List.mem_range.mpr hlt)
      rw [show min e 10 = e by omega] at ih'
      rw [show min (e + 1) 10 = e + 1 by omega]
      exact stepOK_sound h2 (length_win x i _) ih' _
    · rw [show min e 10 = 10 by omega] at ih'
      rw [show min (e + 1) 10 = 10 by omega]
      exact stepOK_sound hl2 (length_win x i _) ih' _

theorem black_round (x : Int → Bool) (i : Int) (l : List Nat) (hl : chainOK l = true) (a : Nat)
    (h0 : InMask (l.getD 10 0) (win x i a)) :
    ∀ r, r ≤ 4 → (∀ j, j < r → evol x (a + j) i = true) →
      InMask (l.getD (10 + r) 0) (win x i (a + r)) := by
  simp only [chainOK, Bool.and_eq_true] at hl
  obtain ⟨_, hl3⟩ := hl
  intro r
  induction r with
  | zero => intro _ _; simpa using h0
  | succ r ih =>
    intro hr hb
    have ih' := ih (by omega) (fun j hj => hb j (by omega))
    have hs : win x i (a + (r + 1)) = stepW true (win x i (a + r)) (evol x (a + r) (i + 11)) := by
      rw [← hb r (by omega), show a + (r + 1) = a + r + 1 by omega]; exact win_succ x i (a + r)
    rw [hs]
    have h2 := List.all_eq_true.mp hl3 r (List.mem_range.mpr (by omega))
    rw [show 10 + (r + 1) = 11 + r by omega]
    exact stepOK_sound h2 (length_win x i _) ih' _

/-! ### The certificate: three bad white starts in a row are impossible -/

def chain1 : List Nat := [704977699946006238325217721878048915144304697624433950091882671206794807080395933853758734597676611847529858352436836696701136348291829892128813453488133821089285856568099942260008704318612133801776795890529434387600590911146913260682012198199322498679805924253279600940969591915606730607197475802447937793,
  11940720521741945165351626756120262628546156116824625492198297762250375552068999184860029701165592116120447155599679146753646001376603874635475324982539063763286344336447126867664987655240842189379547639687205111475366322026942681298566184182477615346762968101503750328975293591342685516364303412809982545921,
  175730090554479770806548222992408546326722458815591078141131197320998551895136206446023764061006456232061069373866710251307996051089397927806711471227882327744517452713649009805934484250689993826797110058359859395960101609371154810376970031514106570317844585969557312114835437283435194916069703265019760705,
  5793604178916293876885636711987562582113889653345671465458127113221908672297669323387628905880121963091589143643698267134535317392233038416020326043985316943976853119963772822010685805678913055194136684007285717283633811691672014826715227309221366201901671196291656413183639565615952208095417207396602742785,
  28264682649197753666019534011340723960677341928304564183798596661985289838652472184273334612408332071753942741069305542729843809040956649305265559653628948318667148304069300175571095846044456817717081091814673290371270597562559951111452048321527975778573961281815289275516732944075475194627214516250269450753,
  118150712283644369336640400076797638303102119006434973996068215092563938144407404539872361148330659086010487721994071838007491640775927623910833003045117427821037298618186971155131505021600665360539480647929368091514623132113864794964311574853181084053360374530375188499382301336587982660310587167574445261345,
  118155169754219645758774792173086994318031732228021846882556190232565481128124612778015292291421968962704505808447637389441560609004256029549187558750377940656644680835224245197305937461592132711091786550430918186808956574391683917381850198885829023203169885884021192853572440503364370431323927940209154990627,
  118171627121885425026413723870601525860852425575655273669931960744185356512278022291974074361774999947532704071909537291116310235974661700312592809140810285398056305563034383120248813361462729395122610947240908980818944779941511916517762358296007600122376843015402290148976452450015636551689386383370162283051,
  22647234841281698284187643153287760278663966074393991736483585785584599507370281732475582745935124067208582459566300265978322505186826241812916954132524485425625089010012782086766915200900451179466570595634774961709415885821675778492541257007230730303799296989296616856064962527053538371309312416306862498347,
  22735014165788589012972798215977909889885173991984530104244086892970330594659675442807561102270958268151302888085668421404557343642413842205528890963994266529814745811617675944558948479620632596868708364232180675713605980731388454641709259510406229636340456546973473342524222566286344606877549895280734249001,
  22756958662063763767711770033154585327775773523231115507158513098355767526586800105137597502597223816674884867006658650771675014408224751940513277046416843875039562962798733137837107758846405585368121756065439090868584565266309817777326682374601797154476303697457682476612576419418055536387705711482930470945,
  11642070448644952502045046999369652121311748274429966734913000124628799723617727168757459820583804787695044356735062111132573110128641057963200377819198206647003160889008133104438665903453606819295670278235756981438707812840280727997935578701685504671928353886617469594388833189504758083260209097099086925842,
  90281720430281378496644947374826284265748189805477160128416070007771923711486523593324498964220889672135929280659646428975014086205189558486947917067272683947285525254041561445970863565810100062170477609736145499327705572424773590375053339449889081230407294375893962036156630775474467157180766006794522820740,
  715995623723817569052342698090213119116982087818245128456456100796810498635200247552690568013417995113278331664957747597072624613489536941158649162665975001545574647063100227404975986497071925740440756593132766707865357392619543616356683930834087919826926867627841686377263344682560657055302503056889938241,
  4220203880629706347126443814648604087426514770519287234143130368968758314270051302806023334346023791067567981990890644384866885200954390979638361903660225084109955736619048811685779230083127860244723332903809601019284563968619629390771057621390750469625941213169524541030558895449219868023678168567681917954]

def chain2 : List Nat := [148701690847914080037958628031995004541017763232893948256802886955423556737747381411929914656131661179348846907258146870559944495271252377006698981820501227950014123581483193692075114881751823098179658911251818491751368886813095987381647658385597173011870065771047034955686545855676416,
  44471792788510296820480939795889381119410571547708354445594193572427326969370599780058013728323901798823861353028223549281100711581717258655149172747063377939578297412288590512947679350669367745984185201545204505284338096980030343662644370204959148922142230254515874441739830181621126459430430310400,
  171441581563767273897751119911121424043276115421603578245493965016657525588968932647811457016424620267043010356619216603804646985099151924309713581105838605136476871679246419379931904020269344976097082813446531080167550421154784870560786484851367196122565201089093919923509252644365807557584406565617664,
  175641691094346986946369844446375840908993716811916813966612367229946872205390664224388435066853098157497879920642281583229217976217541977828319915081568837285649191457042151021962126056616631969241373230263187943345969539775792889070739434494311349032328643907364936360381238331196334872157783546266648576,
  175555975596917803455083342973112770810618558975344286731010586415387765321454390794586647528193579213926130485089170712607700369807951783012791299887668890587506084046966953530858515171555440042244398380554529488282259565922973355387970595096553562929146646492031088686204262868616833793530744989620371456,
  22648263133770169969824615051044065646787812926348746791700421327058588847523549348356362438690299872485228796152845151746744013428574497111133004012192840776325853279246651494943885628967372071295133807335621449084332774672962399397886017087534382635592565686742401064498154824429549682164350758471248379904,
  176070315260749931503193073433262436256853255962857976176350236606201034641718098260295820817060983294392626442176477237798549299988545361679455573624062491540920999628015383086012445021605980476970142605768265264836464046935987406602714903516213288361901129672868686774658271677197091553014386951157448736,
  28286798581454638369204558152081195555250094915048574536574990751910479695627621473800985874939156960783620362920052181912623906191714561881390715960217383477113636250958814935846874983541813063804916899986975737172835871657263938271363168487080687598681224504558028777947704196678075358460238095275679817760,
  22471507403379768032698101890370676063578866035377833632945967244495949463380194116977245527452041382024008301324141452760167186367874377655446645632403946255835483500295279260704861673241846775991991447427300710317694838929734414760288254930296314753790002528840361474168273725477037506162787685664943514144,
  22471508434078965374957194795713558140463798916768704529580369107056211116839660228249527698322182303061353838299028878077047756085084949852972539196954945670273602002593361779543294578765372690209506474662996890865386710743531110968721972520616689737006559886165463211422491345532715764821478336431520751648,
  22559286754046541856222269922177467749974923983437074050162884855054793271160557107132567207229444984653670963477300787745920193290568899672166724544351139724346644185068652109760077799628879078934749799827013301426360690824726248077994304217948573528120062059527840735906267007644183078057033227020454076448,
  11279643366559319686057743154384518571790047817383047493445562563518016316482641402594826169044048052663302473327887744236568878026884541670730422372087930118082569635831207208929225180993482712432653504008082746345579535088208418048936934477599244887494489947608960283098116400014761269431716664745718190096,
  90237145666336457200001536691936328903933088653047750151106387259890434795044502993350540289886655500311867618342054453256118232965938586889467974602404666873170826797305868297614339003429324671722062165527571794130016886830632863608493656148383875423084683102796711331697685493792619820354271081655760355456,
  704977826006473533033376005994387416830740674542230189607950584929368150169132031882487588827168194391343675313464940247892394750192185638703520056090910221248082147889234825813489944822426590129278648161014265666899957152547614573708704744801703292673526254132716675195644720832096546181075434471088521473,
  1409936658954135465239233405209495254421134757581833349716960138280417635707063922449025098507577201749877132831372371213703061734721149356987245298311425318604888019210221078069650701222564182974048591926779738629250053598662966580100837498345338890737583264267168513583548692040554431768970207516252184578]

def chain3 : List Nat := [28638903918474961204418783934036312277436391011780138461243642068820037306070153412906232817509113688236612564396986713310887512209262366540318274828670895622502660671246736337604434231040198085149341188019133938026202647167350621996135461904843800576,
  41855804968213567224547853478906320725177878612970543186334340866614191305081077584566342383951541058954581258459534215230544650959165043772440147682198308245052935978329004762198993011045972046777370063839644966770275264949531452637065470394899959076932491147260687540266570844735949929401169215488,
  163499238157084246970890052651977815332726088331916619609600697407098696718196445591441918438385513489604941394635831807639273992827746054464318081366867261397462373760408018208379235261219258609233408238061759616060285728981927882137177921668317668742909920863389795257563364847985002902959685632,
  163499238157084246970890052651977815332726088331916182614606824192968990621029488883090924759504102194247741665483884190223490578145139084981742428200940454584703079958104627968765570927621498615216676932166471960408368227671905720568409130541564079263836754791614420679744169790511976685521338368,
  175555970201437954670380654434223824097157213749218148360933729602635902909713356519904664346230143053999732990996377062539234085519948526975575197692317277286063550433211930959506478464575388443751189555894212367901441929119115740576831566757187589952115186611775603585711106063781695154319158504981528576,
  175555970201398037864189960037990696642896476977896799335725020451806665931470188436153476108344224479355364628685223783311514527084865242433477332113227317837608910875324096699625291925922362177372589069509652196800601228462536829084711128073384394492636759353299996678253101146609177511363653439484067840,
  1218164251425276863527312854145078114384262530847784678402519057378007556809515704040286567878844595500745173203579641919949185885741537789689263535634950083250005143628002502650791331772480735988472250514918934515948842465381147715581339322988973654762148903142304463246349960085177368576,
  22471164185778948847834479136287809055268885035263230698958313290296968545238256197371020026778074758790256143547035132649158264126087051938788571277339914606198470451494287705722793288618486288311281494551200446456430921134560249905899039127019784130085238744186330556856351291942889590789028918768487628800,
  342882754379439155084884808165455487901123082388469721244343817137372817139135827283361127599821102138664098520824205385746360052016121117883254662303122368604274091428893903805993728535383974651079059525903355948475925497109149051408294585345887786701447032459038911195392904923595040829094382320746528,
  342882754379439155084957416417267543451299638732004647930742402545225343855978884148287958550289878937504130531959180070455317784435072754546801155456132401967190321908900379951538456206496077905643872925620227893227752635972149758702032310429096638851325814038534126237073744945118001446020293049982976,
  22558942170900165105153349562687120563840877986137800115587156126809563367673171147980873946069380820971088776627029852149582584557854517932046069123000549026692328221731372483790562722833559282639718426969470014886523871106411503206880934352993375530671989875125943527095632318811003564927514973652761190432,
  11279471085450082552576674745039436539787063436475577349055771419468498685835447870063854185302567835525729825619492522463669351793755053192242446090910539834951982758840914345926212491063846692201908547359022812931879603631009411693812965220221030706894301736230944076741333203733279524239946754078777806864,
  351111940484865029275481415164256096956820085183863377116847455625889517239724502532059714769539186812424793812815732390726991756365462948223635441778705562619608821888686257599961568077686113851255672729686102732200251145187997697043892947232552478919135494267460647348072349023954769346195489190056067200,
  2743062035038008041214698555970750229180625779833686281385585830560655334588021639910194393676315870298166144933200994267676540220776113002901867306860822010439631890641057594063240274331149701743549345021281268601332568427867029165072223656660198803195505709814746409025721074783570789349841547418468608,
  1404447761938182779303823439977494794245261324044855084439367493301581850856075066268716634187323654625537972715931740395551895623491691527924295961970252625830011430436103418051968863444550849456458299220156942025358027678992764811665201494609910941742260538281609058003407158689615345612255168504998658048]

theorem chain1_ok : chainOK chain1 = true := by decide +kernel
theorem chain2_ok : chainOK chain2 = true := by decide +kernel
theorem chain3_ok : chainOK chain3 = true := by decide +kernel
theorem link1 : linkOK chain1 (chain2.getD 0 0) = true := by decide +kernel
theorem link2 : linkOK chain2 (chain3.getD 0 0) = true := by decide +kernel
theorem link3 : linkOK chain3 0 = true := by decide +kernel

theorem bad_in : (List.range (2 ^ 10)).all (fun n => !(n % 8 == 0) || (chain1.getD 0 0).testBit n) = true := by
  decide +kernel

/-! ### Entry: some black run starts with `After` -/

/-- The first white cell after a black run. -/
def WhiteStart (c : Nat → Bool) (τ : Nat) : Prop := 1 ≤ τ ∧ c τ = false ∧ c (τ - 1) = true

theorem white_after_start {c : Nat → Bool} (h : Ten c) {τ : Nat} (hτ : WhiteStart c τ) :
    ∀ s, s ≤ 9 → c (τ + s) = false := by
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hτ
  have := h.2.1 (τ - 1) h3 (by rw [show τ - 1 + 1 = τ by omega]; exact h2) (s + 1)
    (by omega) (by omega)
  rwa [show τ - 1 + (s + 1) = τ + s by omega] at this

/-- The next black run after a white start: its first cell `a` is at least ten cells later. -/
theorem next_black {c : Nat → Bool} (h : Ten c) {τ : Nat} (hτ : WhiteStart c τ) :
    ∃ a, τ + 10 ≤ a ∧ Start c a ∧ ∀ j, τ ≤ j → j < a → c j = false := by
  obtain ⟨a, ha1, ha2, ha3⟩ := first_after c true τ (h.2.2.2.2.1 (τ + 1))
  have hwh : ∀ j, τ ≤ j → j < a → c j = false := fun j h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · subst e; exact hτ.2.1
    · simpa using ha3 j hlt h2
  have ha10 : τ + 10 ≤ a := by
    rcases Nat.lt_or_ge a (τ + 10) with hlt | hge
    · have := white_after_start h hτ (a - τ) (by omega)
      rw [show τ + (a - τ) = a by omega, ha2] at this; exact absurd this (by decide)
    · exact hge
  exact ⟨a, ha10, ⟨ha2, Or.inr (hwh (a - 1) (by omega) (by omega))⟩, hwh⟩

/-- After a white start that is not bad, the next black run starts with `After`. -/
theorem good_after (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Ten c)
    (hcol : ∀ k, evol x (t0 + k) i = c k) (τ : Nat) (hτ : WhiteStart c τ)
    (hg : badB (win x i (t0 + τ)) = false) : ∃ T, Start c T ∧ After x i (t0 + T) := by
  obtain ⟨a, ha10, hSa, hwh⟩ := next_black h hτ
  have hbadf : (evol x (t0 + τ) (i + 1) || evol x (t0 + τ) (i + 2) ||
      evol x (t0 + τ) (i + 3)) = true := by
    rw [badB_win] at hg
    revert hg
    cases (evol x (t0 + τ) (i + 1) || evol x (t0 + τ) (i + 2) || evol x (t0 + τ) (i + 3)) <;> decide
  have u2 := good_two x i (t0 + τ) (by rw [hcol]; exact hτ.2.1)
    (by rw [Nat.add_assoc, hcol]; exact hwh (τ + 1) (by omega) (by omega)) hbadf
  have hu : ∀ j, t0 + τ + 2 ≤ j → j ≤ t0 + a → evol x j (i + 1) = true := by
    intro j h1 h2
    have := latch x i (t0 + τ + 2) u2 (j - (t0 + τ + 2)) (fun j' hj' => by
      rw [show t0 + τ + 2 + j' = t0 + (τ + 2 + j') by omega, hcol]
      exact hwh _ (by omega) (by omega))
    rwa [show t0 + τ + 2 + (j - (t0 + τ + 2)) = j by omega] at this
  exact ⟨a, hSa, after_at x i (t0 + τ + 2) (t0 + a) (by omega) hu (by rw [hcol]; exact hSa.1)⟩

/-- One round of the certificate: from a white start whose window is in the first set of a
chain, the next white start is good, or bad with its window in `m`. -/
theorem round_step (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Ten c)
    (hcol : ∀ k, evol x (t0 + k) i = c k) (l : List Nat) (hl : chainOK l = true) (m : Nat)
    (hlink : linkOK l m = true) (τ : Nat) (hτ : WhiteStart c τ)
    (h0 : InMask (l.getD 0 0) (win x i (t0 + τ))) :
    ∃ τ', WhiteStart c τ' ∧ (badB (win x i (t0 + τ')) = false ∨ InMask m (win x i (t0 + τ'))) := by
  obtain ⟨a, ha10, hSa, hwh⟩ := next_black h hτ
  have hwa := white_round x i l hl (t0 + τ) h0 (a - τ) (fun j hj => by
    rw [Nat.add_assoc, hcol]; exact hwh (τ + j) (by omega) (by omega))
  rw [show min (a - τ) 10 = 10 by omega, show t0 + τ + (a - τ) = t0 + a by omega] at hwa
  obtain ⟨τ', hτ1, hτ2, hτ3⟩ := first_after c false a (h.2.2.2.2.2 (a + 1))
  have hblk : ∀ s, s < τ' - a → c (a + s) = true := fun s hs => by
    rcases Nat.eq_zero_or_pos s with e | hpos
    · subst e; simpa using hSa.1
    · simpa using hτ3 (a + s) (by omega) (by omega)
  have hWS : WhiteStart c τ' := ⟨by omega, hτ2, by
    have := hblk (τ' - 1 - a) (by omega)
    rwa [show a + (τ' - 1 - a) = τ' - 1 by omega] at this⟩
  have hr := run_class h hSa (r := τ' - a) (by omega) hblk
    (by rw [show a + (τ' - a) = τ' by omega]; exact hτ2)
  refine ⟨τ', hWS, ?_⟩
  rcases Nat.lt_or_ge (τ' - a) 9 with h9 | h9
  · have hwb := black_round x i l hl (t0 + a) hwa (τ' - a) (by omega) (fun j hj => by
      rw [Nat.add_assoc, hcol]; exact hblk j hj)
    rw [show t0 + a + (τ' - a) = t0 + τ' by omega] at hwb
    cases hbd : badB (win x i (t0 + τ')) with
    | false => exact Or.inl rfl
    | true =>
      right
      have hk := List.all_eq_true.mp hlink (code (win x i (t0 + τ'))) (code_lt10 (length_win x i _))
      rw [← badB_code (length_win x i _), hbd] at hk
      have hin : ((l.getD 11 0).testBit (code (win x i (t0 + τ'))) ||
          (l.getD 12 0).testBit (code (win x i (t0 + τ'))) ||
          (l.getD 14 0).testBit (code (win x i (t0 + τ')))) = true := by
        rcases hr with e | e | e | e
        · rw [e] at hwb
          have : (l.getD 11 0).testBit (code (win x i (t0 + τ'))) = true := hwb
          simp only [this, Bool.true_or]
        · rw [e] at hwb
          have : (l.getD 12 0).testBit (code (win x i (t0 + τ'))) = true := hwb
          simp only [this, Bool.or_true, Bool.true_or]
        · rw [e] at hwb
          have : (l.getD 14 0).testBit (code (win x i (t0 + τ'))) = true := hwb
          simp only [this, Bool.or_true]
        · omega
      rw [hin] at hk
      show m.testBit (code (win x i (t0 + τ'))) = true
      simpa using hk
  · left
    have h9b := nine_black x (t0 + (τ' - 9)) i (fun s hs => by
      rw [Nat.add_assoc, hcol, show τ' - 9 + s = a + (τ' - a - 9 + s) by omega]
      exact hblk _ (by omega))
    rw [show t0 + (τ' - 9) + 9 = t0 + τ' by omega] at h9b
    rw [badB_win, h9b.2]
    simp

/-- **The right half is captured.** If column `i` of any configuration is in the class from
time `t0`, some black run of it starts with `After`. -/
theorem exists_after (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Ten (fun k => evol x (t0 + k) i)) :
    ∃ T, Start (fun k => evol x (t0 + k) i) T ∧ After x i (t0 + T) := by
  let c := fun k => evol x (t0 + k) i
  have hcol : ∀ k, evol x (t0 + k) i = c k := fun _ => rfl
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ := first_after c false 0 (h.2.2.2.2.2 1)
  have hWS : WhiteStart c τ := ⟨by omega, hτ2, by
    rcases Nat.eq_or_lt_of_le (show 0 ≤ τ - 1 by omega) with e | hlt
    · rw [← e]; exact h.1
    · simpa using hτ3 (τ - 1) hlt (by omega)⟩
  have fin := good_after x i t0 c h hcol
  cases hb1 : badB (win x i (t0 + τ)) with
  | false => exact fin τ hWS hb1
  | true =>
    have m1 : InMask (chain1.getD 0 0) (win x i (t0 + τ)) := by
      have := List.all_eq_true.mp bad_in (code (win x i (t0 + τ))) (code_lt10 (length_win x i _))
      rw [← badB_code (length_win x i _), hb1] at this
      show (chain1.getD 0 0).testBit (code (win x i (t0 + τ))) = true
      simpa using this
    obtain ⟨τ2, h2, r2⟩ := round_step x i t0 c h hcol chain1 chain1_ok _ link1 τ hWS m1
    rcases r2 with g2 | m2
    · exact fin τ2 h2 g2
    · obtain ⟨τ3, h3, r3⟩ := round_step x i t0 c h hcol chain2 chain2_ok _ link2 τ2 h2 m2
      rcases r3 with g3 | m3
      · exact fin τ3 h3 g3
      · obtain ⟨τ4, h4, r4⟩ := round_step x i t0 c h hcol chain3 chain3_ok 0 link3 τ3 h3 m3
        rcases r4 with g4 | m4
        · exact fin τ4 h4 g4
        · exact absurd m4 (by simp [InMask])

/-! ### The law, and its converse -/

/-- **The law.** If column `i` is in the class from time `t0` and `After` holds there, its next
cell is its left neighbour `xor` (itself or `U`). -/
theorem law_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Ten (fun k => evol x (t0 + k) i)) (hI : After x i t0) (k : Nat) :
    evol x (t0 + (k + 1)) i = xor (evol x (t0 + k) (i - 1))
      (evol x (t0 + k) i || U (fun k => evol x (t0 + k) i) k) := by
  show rule (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i) (evol x (t0 + k) (i + 1)) = _
  cases hc : evol x (t0 + k) i with
  | true => cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) (i + 1) <;> rfl
  | false =>
    rw [right_of_law x i t0 (fun k => evol x (t0 + k) i) h hI k (fun _ _ => rfl) hc]
    rfl

/-- From time `t0` on, the cells at and left of column `i` are the left half driven by column
`i`. -/
theorem evol_eq_L (x : Int → Bool) (i : Int) (t0 : Nat) : ∀ (k : Nat) (p : Int), p ≤ 0 →
    evol x (t0 + k) (i + p) =
      L (fun k => evol x (t0 + k) i) (fun p => evol x t0 (i + p)) k p
  | 0, p, hp => by
    rcases Int.lt_or_eq_of_le hp with h | h
    · rw [L_zero h]; rfl
    · subst h; rw [L_col0, Int.add_zero]
  | k + 1, p, hp => by
    rcases Int.lt_or_eq_of_le hp with h | h
    · rw [L_succ h, ← evol_eq_L x i t0 k (p - 1) (by omega), ← evol_eq_L x i t0 k p hp,
        ← evol_eq_L x i t0 k (p + 1) (by omega)]
      show rule (evol x (t0 + k) (i + p - 1)) (evol x (t0 + k) (i + p))
        (evol x (t0 + k) (i + p + 1)) = _
      rw [show i + p - 1 = i + (p - 1) by omega, show i + p + 1 = i + (p + 1) by omega]
    · subst h; rw [L_col0, Int.add_zero]

/-- A configuration that is white left of `lo` is white left of `lo - t` after `t` steps. -/
theorem evol_white_left (x : Int → Bool) (lo : Int) (h : ∀ p, p < lo → x p = false) :
    ∀ (t : Nat) (p : Int), p < lo - t → evol x t p = false
  | 0, p, hp => h p (by omega)
  | t + 1, p, hp => by
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = false
    rw [evol_white_left x lo h t (p - 1) (by omega), evol_white_left x lo h t p (by omega),
      evol_white_left x lo h t (p + 1) (by omega)]
    rfl

/-- The configuration with left half `s`, centre cell `c0` and right half `r`. -/
def glue (s : Int → Bool) (c0 : Bool) (r : Int → Bool) (p : Int) : Bool :=
  if p < 0 then s p else if p = 0 then c0 else r p

/-- The right half `101`, white beyond. -/
def r3 (p : Int) : Bool := decide (p = 1 ∨ p = 3)

/-- **The converse.** Let `c` be in the class and let the left half driven by `c` from the
start `s` return `c` through the law. Then the configuration `s`, `c 0`, `101` evolves, at and
left of column `0`, as that driven left half. -/
theorem evol_of_law (c : Nat → Bool) (s : Int → Bool) (h : Ten c)
    (hlaw : ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || U c t)) :
    ∀ (t t' : Nat), t' ≤ t → ∀ p : Int, p ≤ 0 → evol (glue s (c 0) r3) t' p = L c s t' p
  | 0, t', ht', p, hp => by
    have : t' = 0 := by omega
    subst this
    rcases Int.lt_or_eq_of_le hp with hlt | heq
    · rw [L_zero hlt]; show glue s (c 0) r3 p = s p; simp [glue, hlt]
    · subst heq; rw [L_col0]; show glue s (c 0) r3 0 = c 0; simp [glue]
  | t + 1, t', ht', p, hp => by
    have ih := evol_of_law c s h hlaw t
    rcases Nat.lt_or_ge t' (t + 1) with hlt | hge
    · exact ih t' (by omega) p hp
    · have : t' = t + 1 := by omega
      subst this
      show rule (evol (glue s (c 0) r3) t (p - 1)) (evol (glue s (c 0) r3) t p)
        (evol (glue s (c 0) r3) t (p + 1)) = _
      rcases Int.lt_or_eq_of_le hp with hneg | hzero
      · rw [ih t (Nat.le_refl t) (p - 1) (by omega), ih t (Nat.le_refl t) p hp,
          ih t (Nat.le_refl t) (p + 1) (by omega), L_succ hneg]
      · subst hzero
        rw [ih t (Nat.le_refl t) (0 - 1) (by omega), ih t (Nat.le_refl t) 0 (by omega), L_col0,
          L_col0, hlaw t, show (0 : Int) - 1 = -1 by omega]
        cases hc : c t with
        | true => cases L c s t (-1) <;> cases evol (glue s (c 0) r3) t (0 + 1) <;> rfl
        | false =>
          have hcol : ∀ k, k ≤ t → evol (glue s (c 0) r3) (0 + k) 0 = c k := fun k hk => by
            rw [Nat.zero_add, ih k hk 0 (by omega), L_col0]
          have hI : After (glue s (c 0) r3) 0 0 :=
            after_of_start (glue s (c 0) r3) 0 0 (by show glue s (c 0) r3 0 = true; simp [glue, h.1])
              (by show glue s (c 0) r3 (0 + 1) = true; simp [glue, r3])
              (by show glue s (c 0) r3 (0 + 2) = false; simp [glue, r3])
              (by show glue s (c 0) r3 (0 + 3) = true; simp [glue, r3])
          have key := right_of_law (glue s (c 0) r3) 0 0 c h hI t hcol hc
          rw [Nat.zero_add] at key
          rw [key]
          cases L c s t (-1) <;> rfl

/-! ### The equivalence -/

/-- White left of some position. -/
def LeftFinite (x : Int → Bool) : Prop := ∃ lo : Int, ∀ p, p < lo → x p = false

/-- Some column of some configuration that is white far to the left is in the class from some
time on. -/
def TenColumn : Prop :=
  ∃ (x : Int → Bool) (i : Int) (t0 : Nat), LeftFinite x ∧ Ten (fun k => evol x (t0 + k) i)

/-- Some left start that is white far to the left, driven by a wall `c` of the class, returns
`c` through the law: column `-1` of the driven left half is `c (t + 1) xor (c t || U c t)`. -/
def TenWall : Prop :=
  ∃ (c : Nat → Bool) (s : Int → Bool), LeftFinite s ∧ Ten c ∧
    ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || U c t)

/-- **The equivalence.** A column in the class exists if and only if a wall of the class with a
left half that follows it exists. -/
theorem ten_column_iff : TenColumn ↔ TenWall := by
  constructor
  · rintro ⟨x, i, t0, ⟨lo, hlo⟩, hT⟩
    obtain ⟨T, hS, hA⟩ := exists_after x i t0 hT
    have hT' : Ten (fun k => evol x (t0 + T + k) i) := by
      have := hT.shift hS
      have e : (fun k => (fun k => evol x (t0 + k) i) (T + k)) =
          (fun k => evol x (t0 + T + k) i) := funext (fun k => by rw [Nat.add_assoc])
      rwa [e] at this
    refine ⟨fun k => evol x (t0 + T + k) i, fun p => evol x (t0 + T) (i + p),
      ⟨lo - (t0 + T : Nat) - i, fun p hp => ?_⟩, hT', fun t => ?_⟩
    · exact evol_white_left x lo hlo (t0 + T) (i + p) (by omega)
    · have := law_of_evol x i (t0 + T) hT' hA t
      rw [← evol_eq_L x i (t0 + T) t (-1) (by omega), show i + (-1 : Int) = i - 1 by omega]
      exact this
  · rintro ⟨c, s, ⟨lo, hlo⟩, hT, hlaw⟩
    have hcol : ∀ k, evol (glue s (c 0) r3) (0 + k) 0 = c k := fun k => by
      rw [Nat.zero_add, evol_of_law c s hT hlaw k k (Nat.le_refl k) 0 (by omega), L_col0]
    refine ⟨glue s (c 0) r3, 0, 0, ⟨min lo 0, fun p hp => ?_⟩, ?_⟩
    · have hp0 : p < 0 := by omega
      show glue s (c 0) r3 p = false
      simp only [glue, hp0, ↓reduceIte]
      exact hlo p (by omega)
    · have e : (fun k => evol (glue s (c 0) r3) (0 + k) 0) = c := funext hcol
      rw [e]; exact hT

end Rule30WhiteTenWall
end Ruliology.CellularAutomata
