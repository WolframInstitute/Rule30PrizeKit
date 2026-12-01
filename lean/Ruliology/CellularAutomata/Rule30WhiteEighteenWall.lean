module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Rule 30: columns with white runs of at least 18 (or 16), periodic or not

`Rule30WhiteTenWall` turns the columns with white runs of at least ten (and black runs of length
1, 2, 4 or at least 9) into a statement about the left half. This module does the same for long
white runs with short black runs of any length, the classes M1 and M2 of the notes: white runs
of at least 18 with black runs arbitrary (`Wall 18`), and white runs of at least 16 without black
runs of length 3 (`Wall 16`). The column must start with nine black cells; that is how the right
half is captured (see below). Nothing is periodic.

* `right_of_law`: **the law**, for every right half. If column `i` of any configuration is in
  `Wall W` from time `t0` (`W ≥ 16`), then at every white cell `t` of it, column `i + 1` is
  `U c t`: at the `j`-th white cell of a run that follows a black run of length `r`, column
  `i + 1` is black exactly when `j ≥ g r`, with `g 1, g 2, g 3, g 4 = 2, 0, 4, 0` and `g r = 1`
  for `r ≥ 5` (`U_eq`).
* `law_of_evol`: so `c (k + 1) = left k xor (c k || U c k)`, where `left` is column `i - 1`.
* `evol_of_law`: **conversely**, a `c` in `Wall W` and a left start whose driven left half
  `Rule30DrivenLeft.L c s` returns `c` through that law give, with any right half, a
  configuration whose column `0` is `c` for ever.
* `eighteen_column_iff`, `sixteen_column_iff`: **the equivalences.** Some configuration that is
  white far to the left has a column that is in `Wall 18` (resp. `Wall 16`) from some time on, if
  and only if some left start that is white far to the left, driven by such a wall, satisfies
  the law at every step.

**How.** Call the window the eight cells right of column `i`, with the ninth free at every step.
`Q k` is the set of windows reachable after `k` steps in which the first window cell (column
`i + 1`) is black; `seed_of_black`: fifteen such steps put the window in `Q 15`, whatever the
right half was. From `Q 15`, a black run of length `r ≤ 8` of column `i` fixes column `i + 1` at
the first `g r` white cells after it (`black_run`, `white_run`, `white_val`); after the cell
`g r` column `i + 1` stays black under white cells (`latch`). If the white run lasts at least
`15 + g r` steps, that is fifteen black steps of column `i + 1`, and the next black run starts in
`Q 15` again. This holds for `g r ≤ 1` when `W ≥ 16`; for `r = 1` (`W ≥ 16`) and `r = 3`
(`W ≥ 18`) the latch comes one step too late, and a chain of fourteen sets from the window at the
latch shows that the window still lands in `Q 15` (`seed_of_latch`). A black run of length at
least 9 needs no set: `Rule30FiniteBlackRuns.nine_black` gives white then black, and fifteen
black steps follow. All sets are bitmasks over the 256 windows, checked by `decide`. So the right
half is captured as soon as one black run of at least nine cells has occurred, which is why
`Wall W` starts with one.

The notes certify the same law for every right half without the initial black run, by a strip
of 14 cells (13 for `Wall 16`) whose reachable sets are too large for a short Lean certificate;
so that the start is assumed here is a gap between this module and the notes, not a gap in the
law. The thresholds 18 and 16 are sharp for the law (in the notes, SAT finds right halves that
break it at white runs of 17 and 15). Whether either class is empty is open, and nothing here
decides it. The reduction is from Trevor Cappallo's and Claude's (Anthropic) notes of November
2026 (classes M1 and M2).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WhiteEighteenWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30FiniteBlackRuns
open Rule30BlackRuns (stepRow)

/-! ### The classes -/

/-- A black run of `c` starts at `a`. -/
def Start (c : Nat → Bool) (a : Nat) : Prop := c a = true ∧ (a = 0 ∨ c (a - 1) = false)

/-- `c` starts with nine black cells; every white run after a black cell has length at least
`W`; if `W < 18`, no black run has length 3; and `c` has infinitely many black and infinitely
many white cells. Black runs are otherwise arbitrary. `Wall 18` and `Wall 16` are the classes of
this module. -/
def Wall (W : Nat) (c : Nat → Bool) : Prop :=
  (∀ s, s < 9 → c s = true) ∧
  (∀ t, c t = true → c (t + 1) = false → ∀ s, 1 ≤ s → s ≤ W → c (t + s) = false) ∧
  (W < 18 → ∀ a, Start c a → c (a + 1) = true → c (a + 2) = true → c (a + 3) = true) ∧
  (∀ t, ∃ t', t ≤ t' ∧ c t' = true) ∧ (∀ t, ∃ t', t ≤ t' ∧ c t' = false)

/-- Cell `k - j` of `c`, read as white before time `0`. -/
def back (c : Nat → Bool) (k j : Nat) : Bool := decide (j ≤ k) && c (k - j)

/-- The law in terms of the seven cells before: `b j` is the cell `j` steps back. -/
def lawOf (b : Nat → Bool) : Bool :=
  !((b 1 && (!b 2 || (b 3 && !b 4) || (b 4 && b 5))) ||
    (!b 1 && b 2 && (!b 3 || (b 4 && !b 5))) ||
    (!b 1 && !b 2 && b 3 && b 5 && !b 6) ||
    (!b 1 && !b 2 && !b 3 && b 4 && b 6 && !b 7))

/-- **The law** for the column right of the wall, at a white cell `k` of `c`: if the white cell
is the `j`-th of its run (from `0`) and the black run before it has length `r`, the column is
black exactly when `j ≥ g r`, with `g 1 = 2`, `g 2 = 0`, `g 3 = 4`, `g 4 = 0` and `g r = 1` for
`r ≥ 5` (`U_eq`). -/
def U (c : Nat → Bool) (k : Nat) : Bool := lawOf (back c k)

/-- The number of white cells before the column right of the wall turns black. -/
def g (r : Nat) : Nat := if r = 1 then 2 else if r = 3 then 4 else if r = 2 ∨ r = 4 then 0 else 1

/-- The law for a white cell `j` steps into its run after a black run of length `r`. -/
def lawJR (j r : Nat) : Bool := lawOf (fun m => decide (j < m ∧ m ≤ j + r))

theorem lawOf_congr {b b' : Nat → Bool} (h : ∀ m, m ≤ 7 → b m = b' m) : lawOf b = lawOf b' := by
  unfold lawOf
  rw [h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega)]

theorem lawJR_cap (j r : Nat) : lawJR j r = lawJR (min j 7) (min r 7) := by
  unfold lawJR
  apply lawOf_congr
  intro m hm
  show decide (j < m ∧ m ≤ j + r) = decide (min j 7 < m ∧ m ≤ min j 7 + min r 7)
  by_cases h1 : j < m
  · by_cases h2 : m ≤ j + r
    · rw [decide_eq_true ⟨h1, h2⟩, decide_eq_true ⟨by omega, by omega⟩]
    · rw [decide_eq_false (fun h => h2 h.2), decide_eq_false (fun h => by omega)]
  · rw [decide_eq_false (fun h => h1 h.1), decide_eq_false (fun h => by omega)]

theorem lawJR_small : ((List.range 8).all fun j => (List.range 8).all fun r =>
    r == 0 || lawJR j r == decide (g r ≤ j)) = true := by decide

theorem g_le (r : Nat) : g r ≤ 4 := by
  unfold g
  by_cases h1 : r = 1
  · simp [h1]
  · by_cases h3 : r = 3
    · simp [h3]
    · by_cases h24 : r = 2 ∨ r = 4
      · simp [h1, h3, h24]
      · simp [h1, h3, h24]

theorem g_min (r : Nat) : g (min r 7) = g r := by
  by_cases h7 : r ≤ 7
  · rw [show min r 7 = r by omega]
  · rw [show min r 7 = 7 by omega]
    unfold g
    simp [show r ≠ 1 by omega, show r ≠ 3 by omega, show r ≠ 2 by omega, show r ≠ 4 by omega]

theorem lawJR_eq (j r : Nat) (hr : 1 ≤ r) : lawJR j r = decide (g r ≤ j) := by
  rw [lawJR_cap]
  have h := List.all_eq_true.mp (List.all_eq_true.mp lawJR_small (min j 7)
    (List.mem_range.mpr (by omega))) (min r 7) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · rw [h, g_min]
    have hg4 := g_le r
    by_cases hj : j ≤ 7
    · rw [show min j 7 = j by omega]
    · rw [show min j 7 = 7 by omega, decide_eq_true (show g r ≤ 7 by omega),
        decide_eq_true (show g r ≤ j by omega)]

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

/-- Before a black run that does not start at `0`, `W` white cells. -/
theorem prev_white {W : Nat} {c : Nat → Bool} (h : Wall W c) {T : Nat} (hS : Start c T)
    (hT : 0 < T) : ∀ s, 1 ≤ s → s ≤ W → c (T - s) = false := by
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
  · have := hl 0 (by omega) hT; rw [h.1 0 (by omega)] at this; exact absurd this (by decide)
  · have hb1' : b + 1 < T := by
      rcases Nat.lt_or_ge (b + 1) T with h' | h'
      · exact h'
      · have e : b = T - 1 := by omega
        rcases hS.2 with h0 | h1
        · omega
        · rw [← e, hb2] at h1; exact absurd h1 (by decide)
    have hw := h.2.1 b hb2 (hb3 (b + 1) (by omega) hb1')
    have hTW : b + W + 1 ≤ T := by
      rcases Nat.lt_or_ge T (b + W + 1) with h' | h'
      · have := hw (T - b) (by omega) (by omega)
        rw [show b + (T - b) = T by omega, hS.1] at this; exact absurd this (by decide)
      · exact h'
    intro s h1 h2
    exact hb3 (T - s) (by omega) (by omega)

/-- **The law, in terms of runs.** At the white cell `t` that is `j` cells into the white run
after a black run of length `r` starting at `T`, `U c t` is black exactly when `j ≥ g r`. -/
theorem U_eq {W : Nat} (hW : 7 ≤ W) {c : Nat → Bool} (h : Wall W c) {T r t : Nat} (hS : Start c T)
    (hr : 1 ≤ r) (hb : ∀ s, s < r → c (T + s) = true) (hw : ∀ j, T + r ≤ j → j ≤ t → c j = false)
    (hrt : T + r ≤ t) : U c t = decide (g r ≤ t - (T + r)) := by
  have hback : ∀ m, m ≤ 7 → back c t m = decide (t - (T + r) < m ∧ m ≤ t - (T + r) + r) := by
    intro m hm
    unfold back
    by_cases h1 : t - (T + r) < m
    · by_cases h2 : m ≤ t - (T + r) + r
      · have hmt : m ≤ t := by omega
        rw [decide_eq_true hmt, Bool.true_and,
          decide_eq_true (show t - (T + r) < m ∧ m ≤ t - (T + r) + r from ⟨h1, h2⟩),
          show t - m = T + (t - m - T) by omega]
        exact hb _ (by omega)
      · rw [decide_eq_false (show ¬ (t - (T + r) < m ∧ m ≤ t - (T + r) + r) from fun h' => h2 h'.2)]
        by_cases h3 : m ≤ t
        · rw [decide_eq_true h3, Bool.true_and]
          have hT0 : 0 < T := by omega
          have := prev_white h hS hT0 (T - (t - m)) (by omega) (by omega)
          rwa [show T - (T - (t - m)) = t - m by omega] at this
        · rw [decide_eq_false h3, Bool.false_and]
    · have hmt : m ≤ t := by omega
      rw [decide_eq_false (show ¬ (t - (T + r) < m ∧ m ≤ t - (T + r) + r) from fun h' => h1 h'.1),
        decide_eq_true hmt, Bool.true_and]
      exact hw _ (by omega) (by omega)
  have : U c t = lawJR (t - (T + r)) r := by
    unfold U lawJR
    exact lawOf_congr (fun m hm => hback m hm)
  rw [this, lawJR_eq _ _ hr]

/-! ### Local steps -/

theorem evol_step (x : Int → Bool) (t : Nat) (p q r : Int) (hq : q = p + 1) (hr : r = p + 2) :
    evol x (t + 1) q = rule (evol x t p) (evol x t q) (evol x t r) := by
  subst hq; subst hr
  show rule (evol x t (p + 1 - 1)) (evol x t (p + 1)) (evol x t (p + 1 + 1)) = _
  rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega]

/-- Under white cells, a black cell of column `i + 1` stays black. -/
theorem latch (x : Int → Bool) (i : Int) (b : Nat) (hb : evol x b (i + 1) = true) :
    ∀ m, (∀ j, j < m → evol x (b + j) i = false) → evol x (b + m) (i + 1) = true
  | 0, _ => hb
  | m + 1, hw => by
    have ih := latch x i b hb m (fun j hj => hw j (by omega))
    rw [show b + (m + 1) = b + m + 1 by omega,
      evol_step x (b + m) i (i + 1) (i + 2) (by omega) (by omega), hw m (by omega), ih]
    cases evol x (b + m) (i + 2) <;> rfl

/-- A black run of length at least 9 ending at `b + 9`: white, then black, at its first two white
cells. -/
theorem resp_nine (x : Int → Bool) (i : Int) (b : Nat)
    (h9 : ∀ s, s < 9 → evol x (b + s) i = true) (hw : evol x (b + 9) i = false) :
    evol x (b + 9) (i + 1) = false ∧ evol x (b + 10) (i + 1) = true := by
  have h := nine_black x b i h9
  refine ⟨h.1, ?_⟩
  rw [evol_step x (b + 9) i (i + 1) (i + 2) (by omega) (by omega), hw, h.1, h.2]; rfl

/-! ### The eight cells right of the column -/

/-- The cells at columns `i + 1, …, i + 8` at time `a`. -/
def win (x : Int → Bool) (i : Int) (a : Nat) : List Bool := rowAt x a (i + 1) 8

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

/-- One step of the window, with the ninth cell as a free input. -/
def step8 (a : Bool) (w : List Bool) (f : Bool) : List Bool := stepRow a (w ++ [f])

theorem win_succ (x : Int → Bool) (i : Int) (a : Nat) :
    win x i (a + 1) = step8 (evol x a i) (win x i a) (evol x a (i + 9)) := by
  have h := stepRow_rowAt x a 8 (i + 1)
  rw [show i + 1 - 1 = i by omega, rowAt_snoc x a 8 (i + 1),
    show i + 1 + ((8 : Nat) : Int) = i + 9 by omega] at h
  exact h.symm

theorem length_win (x : Int → Bool) (i : Int) (a : Nat) : (win x i a).length = 8 :=
  length_rowAt x a 8 (i + 1)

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

theorem bits_code8 {w : List Bool} (hw : w.length = 8) : bits 8 (code w) = w := by
  rw [← hw]; exact bits_code w

theorem code_lt8 {w : List Bool} (hw : w.length = 8) : code w ∈ List.range (2 ^ 8) := by
  have := code_lt w
  rw [hw] at this
  exact List.mem_range.mpr this

/-- The first cell of the window, read off its code. -/
theorem code_win_mod (x : Int → Bool) (i : Int) (a : Nat) :
    (code (win x i a) % 2 == 1) = evol x a (i + 1) := by
  show (code (evol x a (i + 1) :: rowAt x a (i + 1 + 1) 7) % 2 == 1) = _
  cases evol x a (i + 1) <;> simp [code]

/-- A set of windows as a number: bit `code w` is set if `w` is in the set. -/
def InMask (m : Nat) (w : List Bool) : Prop := m.testBit (code w) = true

/-- Every step from a window of `m`, under the centre cell `a` and either free cell, lands in
`m'`. -/
def stepOK (a : Bool) (m m' : Nat) : Bool :=
  (List.range (2 ^ 8)).all fun n => !m.testBit n ||
    (m'.testBit (code (step8 a (bits 8 n) false)) && m'.testBit (code (step8 a (bits 8 n) true)))

theorem stepOK_sound {a : Bool} {m m' : Nat} (h : stepOK a m m' = true) {w : List Bool}
    (hw : w.length = 8) (hm : InMask m w) (f : Bool) : InMask m' (step8 a w f) := by
  have h' := List.all_eq_true.mp h (code w) (code_lt8 hw)
  rw [bits_code8 hw, show m.testBit (code w) = true from hm] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  cases f
  · exact h'.1
  · exact h'.2

/-- A step whose first cell is white, or that lands in `m'`. -/
def okB (m' v : Nat) : Bool := v % 2 == 0 || m'.testBit v

/-- Every step from a window of `m`, under either centre cell and either free cell, that leaves
the first cell black lands in `m'`. -/
def blackOK (m m' : Nat) : Bool :=
  (List.range (2 ^ 8)).all fun n => !m.testBit n ||
    (okB m' (code (step8 false (bits 8 n) false)) && okB m' (code (step8 false (bits 8 n) true)) &&
      okB m' (code (step8 true (bits 8 n) false)) && okB m' (code (step8 true (bits 8 n) true)))

theorem blackOK_sound {m m' : Nat} (h : blackOK m m' = true) {w : List Bool}
    (hw : w.length = 8) (hm : InMask m w) (a f : Bool) (hb : code (step8 a w f) % 2 = 1) :
    InMask m' (step8 a w f) := by
  have h' := List.all_eq_true.mp h (code w) (code_lt8 hw)
  rw [bits_code8 hw, show m.testBit (code w) = true from hm] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : okB m' (code (step8 a w f)) = true := by
    cases a <;> cases f
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold okB at key
  rw [hb] at key
  show m'.testBit (code (step8 a w f)) = true
  simpa using key

/-- All windows of `m` have first cell `b`. -/
def colOK (m : Nat) (b : Bool) : Bool :=
  (List.range (2 ^ 8)).all fun n => !m.testBit n || ((n % 2 == 1) == b)

theorem colOK_sound {m : Nat} {b : Bool} (h : colOK m b = true) {w : List Bool}
    (hw : w.length = 8) (hm : InMask m w) : (code w % 2 == 1) = b := by
  have h' := List.all_eq_true.mp h (code w) (code_lt8 hw)
  rw [show m.testBit (code w) = true from hm] at h'
  simpa using h'

/-- `m ⊆ m'`. -/
def subOK (m m' : Nat) : Bool := (List.range (2 ^ 8)).all fun n => !m.testBit n || m'.testBit n

theorem subOK_sound {m m' : Nat} (h : subOK m m' = true) {w : List Bool} (hw : w.length = 8)
    (hm : InMask m w) : InMask m' w := by
  have h' := List.all_eq_true.mp h (code w) (code_lt8 hw)
  rw [show m.testBit (code w) = true from hm] at h'
  show m'.testBit (code w) = true
  simpa using h'

/-! ### The certificate -/

/-- `Q k`: the windows whose first cell is black and whose other cells are reachable after `k`
steps beside a black first cell, `k = 0, …, 15`. -/
def qChain : List Nat := [77194726158210796949047323339125271902179989777093709359638389338608753093290,
  76968511069019255217995344860190447838506821222446575854335351094161677918762,
  76063885371642097845308147276379141314245161682341074497590999282860479914538,
  76063885370799393823890024632040516571255379289665219520081356063847733142058,
  76060351676669014302952197434017908648142038200778976773140493703797803065898,
  72441848888002883195769444723219905827690892044306128540302714530244532904490,
  72441835084510186400765780587438791702068936475955851501694178602769314750506,
  14544907028839726163240128645794555894803796127313220098550408250031079432234,
  14544906974919832828938849053537522445422164209631228336044525870305360486440,
  14530771982722032366879484185331579343300703915807960234202178190619824889888,
  14530771979352039033485654210815514752756887214282651856524329407831745765408,
  14530771116633745684665180781471031968128705657894030335226010012516217790496,
  14530771116633745684665180781471031968128705657894030335223704169507004096544,
  14530771116633745483797925249097247525383444115248705019358034136299194032160,
  14530550260750648185756727336909654660568965030724488250134815369211991302176,
  14530550260750648185756727290141602265980071648206573603213758740084710973472]

/-- For `r = 1, …, 8`: the windows after a black run of length `r` from `Q 15`, then at the first
`g r` white cells after it. -/
def wLists : List (List Nat) := [[28269553043061878512858223566139344399657295617713744167922241304297213968, 113078212172247514051432894264557355820557699530793315015714089584023322624, 14134776521518083752075039860864636882543529058555813761817978594023440384],
  [226156424344495028102865788529114711641115399061586630031428179168046645248],
  [1766847065189760469009379982608079610317941132319476720227247324252930048, 452312848688578680066401275547668380240063701878001124505271507948469747712, 110427941574360029313086248913004975644546802216308868287419801745231872, 113079937608731367651417288948523898061064727243442639459265176470191865856, 3632637565184358181820185338528885592812576553916508592129577600018025021440],
  [904625697377157360132802551095336760480127403756002249010543015896939495424],
  [441711766297440117252344995652019902578187208865235473149679206980927488, 14134992201091420956427161118565487257633090905430329932408147058773983232],
  [7067496100545710478213580559282743628816545452715164966204073529386991616, 58122201042949730909122965417190065808111787832580745883449470215922405867520],
  [29061100521474865454561482708595032904055893916290372941724735107961202933760, 215682864396536574664206068252539546001750580507612263637518943518728],
  [107841432198268287332103034126269773000875290253806131818759471759364, 58122204507302878441449201160665891486006067082454591149794174382542583496832]]

/-- From the windows at the second white cell after a black run of length 1, fourteen more steps
beside a black first cell. -/
def yChain1 : List Nat := [14134776521518083752075039860864636882543529058555813761817978594023440384,
  14474011158034517762124840817525388167682038460096035984168688254351031926784,
  862718293549687729008486319632851372223021892314913033495467201134624,
  14474232010547673148789625042885736572375340875026536286564023997988450869248,
  13164237325825227479790225530168604113134938008620462509190545440,
  14530771116620581447339355553991955366444890033721424540199808454566007021568,
  56539106086072335008300206211510953008103240222168732796315981319956856864,
  14530550260750648185756727290141602255090869753237069657901658326385593163776,
  56539106086072335008300159443458558419209857704254085875259352192676528160,
  56539106086123757025716447132278677910112696265923543023744068909476618240,
  56539106086072335008300159443458547530174116234223255047271914376093761536,
  56539106086072335008300159443458547530007962734750140563158938493558718464,
  56539106086072335008300159443458547530007962734750140563158938493558718464,
  56539106086072335008300159443458547530007962734750140563158938493558718464,
  56539106086072335008300159443458547530007962734750140563158938493558718464]

/-- From the windows at the fourth white cell after a black run of length 3, fourteen more steps
beside a black first cell. -/
def yChain3 : List Nat := [3632637565184358181820185338528885592812576553916508592129577600018025021440,
  14474011158034520976000929335505939425830795005941734331267207790741317222912,
  57896045494856364595048541410894531921831772535223058194001940553521568940064,
  14474232064467566483090904635142770021756972792550071724041377702527081914370,
  14134992210964699385190095685733327651628897936403039850968142194726141992,
  14530771119990574981600441060881804410623004019362089063981018898019773325344,
  56539968804417307498083172541933406241125399725354591289444380138471956512,
  14530771116633745684665180781471031968128705657894030335226010012516217790464,
  14530771116633745684665180781471029180535555841566137643258920088461815840800,
  14530771116633745483797925249097247525383444115248705019358034136299194032160,
  14530550260750648185756727336909654660568965030724488250134815369211991302176,
  14530550260750648185756727290141602265980071648206573603213758740084710973472,
  56539106086123757025716447132278688799314591235427488335844482608594427936,
  56539106086123757025716447132278677910278849765396657507857044792011661312,
  56539106086072335008300159443458547530174116234223255047271914376093761536]

/-- `Q k`. -/
def qAt (k : Nat) : Nat := qChain.getD k 0

/-- The windows at white cell `j` after a black run of length `r` (`j = 0` is the end of the run). -/
def wAt (r j : Nat) : Nat := (wLists.getD (r - 1) []).getD j 0

theorem q0_full : ((List.range (2 ^ 8)).all fun n => n % 2 == 0 || (qAt 0).testBit n) = true := by
  decide +kernel

theorem q_ok : (((List.range 15).all fun k => blackOK (qAt k) (qAt (k + 1))) &&
    blackOK (qAt 15) (qAt 15)) = true := by decide +kernel

theorem b_ok : (stepOK true (qAt 15) (wAt 1 0) &&
    (List.range 7).all fun r => stepOK true (wAt (r + 1) 0) (wAt (r + 2) 0)) = true := by
  decide +kernel

theorem w_ok : ((List.range 8).all fun r => (List.range (g (r + 1))).all fun j =>
    stepOK false (wAt (r + 1) j) (wAt (r + 1) (j + 1))) = true := by decide +kernel

theorem w_col : ((List.range 8).all fun r => (List.range (g (r + 1) + 1)).all fun j =>
    colOK (wAt (r + 1) j) (decide (g (r + 1) ≤ j))) = true := by decide +kernel

/-- The two chains of fourteen steps. -/
def yAt (r k : Nat) : Nat := if r = 1 then yChain1.getD k 0 else yChain3.getD k 0

theorem y_ok : ((List.range 2).all fun e =>
    subOK (wAt (2 * e + 1) (g (2 * e + 1))) (yAt (2 * e + 1) 0) &&
    ((List.range 14).all fun k => blackOK (yAt (2 * e + 1) k) (yAt (2 * e + 1) (k + 1))) &&
    subOK (yAt (2 * e + 1) 14) (qAt 15)) = true := by decide +kernel

/-! ### Soundness of the chains -/

theorem black_bit (x : Int → Bool) (i : Int) (a : Nat) (h : evol x a (i + 1) = true) :
    code (win x i a) % 2 = 1 := by
  have := code_win_mod x i a
  rw [h] at this
  simpa using this

/-- Steps beside a black first cell, along a chain of sets. -/
theorem black_chain (x : Int → Bool) (i : Int) (S : Nat → Nat) (n : Nat)
    (hS : ∀ k, k < n → blackOK (S k) (S (k + 1)) = true) (b : Nat) (h0 : InMask (S 0) (win x i b)) :
    ∀ m, m ≤ n → (∀ j, 1 ≤ j → j ≤ m → evol x (b + j) (i + 1) = true) →
      InMask (S m) (win x i (b + m))
  | 0, _, _ => by simpa using h0
  | m + 1, hmn, hu => by
    have ih := black_chain x i S n hS b h0 m (by omega) (fun j h1 h2 => hu j h1 (by omega))
    have hb := black_bit x i (b + (m + 1)) (hu (m + 1) (by omega) (Nat.le_refl _))
    rw [show b + (m + 1) = b + m + 1 by omega, win_succ] at hb ⊢
    exact blackOK_sound (hS m (by omega)) (length_win x i _) ih _ _ hb

/-- Steps beside a black first cell, inside a closed set. -/
theorem black_stay (x : Int → Bool) (i : Int) (S : Nat) (hS : blackOK S S = true) (b : Nat)
    (h0 : InMask S (win x i b)) :
    ∀ m, (∀ j, 1 ≤ j → j ≤ m → evol x (b + j) (i + 1) = true) → InMask S (win x i (b + m))
  | 0, _ => by simpa using h0
  | m + 1, hu => by
    have ih := black_stay x i S hS b h0 m (fun j h1 h2 => hu j h1 (by omega))
    have hb := black_bit x i (b + (m + 1)) (hu (m + 1) (by omega) (Nat.le_refl _))
    rw [show b + (m + 1) = b + m + 1 by omega, win_succ] at hb ⊢
    exact blackOK_sound hS (length_win x i _) ih _ _ hb

theorem q_step (k : Nat) (hk : k < 15) : blackOK (qAt k) (qAt (k + 1)) = true := by
  have h := q_ok
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 k (List.mem_range.mpr hk)

theorem q_stay : blackOK (qAt 15) (qAt 15) = true := by
  have h := q_ok
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- **The shield.** Fifteen steps of column `i + 1` black after a black cell put the window in
`Q 15`, whatever was there before. -/
theorem seed_of_black (x : Int → Bool) (i : Int) (b m : Nat) (hm : 15 ≤ m)
    (hu : ∀ j, j ≤ m → evol x (b + j) (i + 1) = true) : InMask (qAt 15) (win x i (b + m)) := by
  have h0 : InMask (qAt 0) (win x i b) := by
    have := List.all_eq_true.mp q0_full (code (win x i b)) (code_lt8 (length_win x i b))
    rw [black_bit x i b (by simpa using hu 0 (by omega))] at this
    show (qAt 0).testBit (code (win x i b)) = true
    simpa using this
  have h15 := black_chain x i qAt 15 q_step b h0 15 (Nat.le_refl _) (fun j h1 h2 => hu j (by omega))
  have := black_stay x i (qAt 15) q_stay (b + 15) h15 (m - 15) (fun j h1 h2 => by
    rw [show b + 15 + j = b + (15 + j) by omega]; exact hu _ (by omega))
  rwa [show b + 15 + (m - 15) = b + m by omega] at this

/-- From `Q 15`, a black run of length `r ≤ 8`. -/
theorem black_run (x : Int → Bool) (i : Int) (a : Nat) (h0 : InMask (qAt 15) (win x i a)) :
    ∀ r, 1 ≤ r → r ≤ 8 → (∀ s, s < r → evol x (a + s) i = true) → InMask (wAt r 0) (win x i (a + r))
  | 0, h, _, _ => absurd h (by omega)
  | r + 1, _, hr, hb => by
    have hbk := b_ok
    simp only [Bool.and_eq_true] at hbk
    rw [show a + (r + 1) = a + r + 1 by omega, win_succ, hb r (by omega)]
    rcases Nat.eq_zero_or_pos r with e | hpos
    · subst e
      exact stepOK_sound hbk.1 (length_win x i _) (by simpa using h0) _
    · have ih := black_run x i a h0 r hpos (by omega) (fun s hs => hb s (by omega))
      have h2 := List.all_eq_true.mp hbk.2 (r - 1) (List.mem_range.mpr (by omega))
      rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at h2
      exact stepOK_sound h2 (length_win x i _) ih _

/-- After a black run of length `r ≤ 8` from `Q 15`, the first `g r` white cells. -/
theorem white_run (x : Int → Bool) (i : Int) (r : Nat) (hr1 : 1 ≤ r) (hr : r ≤ 8) (a : Nat)
    (h0 : InMask (wAt r 0) (win x i a)) :
    ∀ j, j ≤ g r → (∀ s, s < j → evol x (a + s) i = false) → InMask (wAt r j) (win x i (a + j))
  | 0, _, _ => by simpa using h0
  | j + 1, hj, hw => by
    have ih := white_run x i r hr1 hr a h0 j (by omega) (fun s hs => hw s (by omega))
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp w_ok (r - 1) (List.mem_range.mpr (by omega)))
      j (List.mem_range.mpr (by rw [show r - 1 + 1 = r by omega]; omega))
    rw [show r - 1 + 1 = r by omega] at h2
    rw [show a + (j + 1) = a + j + 1 by omega, win_succ, hw j (by omega)]
    exact stepOK_sound h2 (length_win x i _) ih _

/-- The column right of the wall at those white cells. -/
theorem white_val (x : Int → Bool) (i : Int) (r : Nat) (hr1 : 1 ≤ r) (hr : r ≤ 8) (a j : Nat)
    (hj : j ≤ g r) (h : InMask (wAt r j) (win x i a)) : evol x a (i + 1) = decide (g r ≤ j) := by
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp w_col (r - 1) (List.mem_range.mpr (by omega)))
    j (List.mem_range.mpr (by rw [show r - 1 + 1 = r by omega]; omega))
  rw [show r - 1 + 1 = r by omega] at h2
  rw [← code_win_mod]
  exact colOK_sound h2 (length_win x i _) h

/-- After a black run of length 1 or 3 from `Q 15`, fourteen steps of column `i + 1` black from
its latch put the window back in `Q 15`. -/
theorem seed_of_latch (x : Int → Bool) (i : Int) (r : Nat) (hr : r = 1 ∨ r = 3) (a m : Nat)
    (hm : 14 ≤ m) (h0 : InMask (wAt r (g r)) (win x i a))
    (hu : ∀ j, j ≤ m → evol x (a + j) (i + 1) = true) : InMask (qAt 15) (win x i (a + m)) := by
  have hy := List.all_eq_true.mp y_ok (if r = 1 then 0 else 1) (List.mem_range.mpr (by split <;> omega))
  have e : 2 * (if r = 1 then 0 else 1) + 1 = r := by rcases hr with h | h <;> subst h <;> rfl
  rw [e] at hy
  simp only [Bool.and_eq_true] at hy
  obtain ⟨⟨hy0, hyc⟩, hy14⟩ := hy
  have h14 := black_chain x i (yAt r) 14 (fun k hk => List.all_eq_true.mp hyc k (List.mem_range.mpr hk))
    a (subOK_sound hy0 (length_win x i _) h0) 14 (Nat.le_refl _) (fun j h1 h2 => hu j (by omega))
  have hq := subOK_sound hy14 (length_win x i _) h14
  have := black_stay x i (qAt 15) q_stay (a + 14) hq (m - 14) (fun j h1 h2 => by
    rw [show a + 14 + j = a + (14 + j) by omega]; exact hu _ (by omega))
  rwa [show a + 14 + (m - 14) = a + m by omega] at this

/-! ### The law of column `i + 1` -/

/-- A black run starting at `T` is *good* if the window is in `Q 15` there or the run has at
least nine cells. -/
def Good (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (T : Nat) : Prop :=
  InMask (qAt 15) (win x i (t0 + T)) ∨ ∀ s, s < 9 → c (T + s) = true

/-- At the white cells after a good black run of length `r`, column `i + 1` is black exactly from
the `g r`-th white cell on. -/
theorem right_at (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (T r t : Nat)
    (hG : Good x i t0 c T) (hr1 : 1 ≤ r) (hb : ∀ s, s < r → c (T + s) = true)
    (hw : ∀ j, T + r ≤ j → j ≤ t → c j = false) (hrt : T + r ≤ t)
    (hcol : ∀ k, k ≤ t → evol x (t0 + k) i = c k) :
    evol x (t0 + t) (i + 1) = decide (g r ≤ t - (T + r)) := by
  have hbk : ∀ s, s < r → evol x (t0 + T + s) i = true := fun s hs => by
    rw [Nat.add_assoc, hcol (T + s) (by omega)]; exact hb s hs
  have hwk : ∀ s, T + r + s ≤ t → evol x (t0 + (T + r) + s) i = false := fun s hs => by
    rw [Nat.add_assoc, hcol (T + r + s) hs]; exact hw _ (by omega) hs
  -- an anchor: a time `q` at the white cell `g r` of the run, column `i + 1` black there
  have anchor : ∀ q, q = T + r + g r → q ≤ t → evol x (t0 + q) (i + 1) = true := by
    intro q hq hqt
    rcases Nat.lt_or_ge r 9 with h9 | h9
    · have hseed : InMask (qAt 15) (win x i (t0 + T)) := by
        rcases hG with hG | hG
        · exact hG
        · have := hG r h9; rw [hw (T + r) (by omega) (by omega)] at this
          exact absurd this (by decide)
      have hB := black_run x i (t0 + T) hseed r hr1 (by omega) hbk
      rw [show t0 + T + r = t0 + (T + r) by omega] at hB
      have hW := white_run x i r hr1 (by omega) (t0 + (T + r)) hB (g r) (Nat.le_refl _)
        (fun s hs => hwk s (by omega))
      have := white_val x i r hr1 (by omega) _ (g r) (Nat.le_refl _) hW
      rw [show t0 + q = t0 + (T + r) + g r by omega, this]
      simp
    · have hg : g r = 1 := by unfold g; simp [show r ≠ 1 by omega, show r ≠ 3 by omega,
        show r ≠ 2 by omega, show r ≠ 4 by omega]
      have h9s : ∀ s, s < 9 → evol x (t0 + (T + r - 9) + s) i = true := fun s hs => by
        rw [show t0 + (T + r - 9) + s = t0 + T + (r - 9 + s) by omega]; exact hbk _ (by omega)
      have hw9 : evol x (t0 + (T + r - 9) + 9) i = false := by
        rw [show t0 + (T + r - 9) + 9 = t0 + (T + r) + 0 by omega]; exact hwk 0 (by omega)
      have := (resp_nine x i (t0 + (T + r - 9)) h9s hw9).2
      rwa [show t0 + (T + r - 9) + 10 = t0 + q by omega] at this
  rcases Nat.lt_or_ge (t - (T + r)) (g r) with hlt | hge
  · -- before the latch
    rw [decide_eq_false (show ¬ g r ≤ t - (T + r) by omega)]
    rcases Nat.lt_or_ge r 9 with h9 | h9
    · have hseed : InMask (qAt 15) (win x i (t0 + T)) := by
        rcases hG with hG | hG
        · exact hG
        · have := hG r h9; rw [hw (T + r) (by omega) (by omega)] at this
          exact absurd this (by decide)
      have hB := black_run x i (t0 + T) hseed r hr1 (by omega) hbk
      rw [show t0 + T + r = t0 + (T + r) by omega] at hB
      have hW := white_run x i r hr1 (by omega) (t0 + (T + r)) hB (t - (T + r)) (by omega)
        (fun s hs => hwk s (by omega))
      have := white_val x i r hr1 (by omega) _ (t - (T + r)) (by omega) hW
      rw [show t0 + (T + r) + (t - (T + r)) = t0 + t by omega] at this
      rw [this, decide_eq_false (show ¬ g r ≤ t - (T + r) by omega)]
    · have hg : g r = 1 := by unfold g; simp [show r ≠ 1 by omega, show r ≠ 3 by omega,
        show r ≠ 2 by omega, show r ≠ 4 by omega]
      have h9s : ∀ s, s < 9 → evol x (t0 + (T + r - 9) + s) i = true := fun s hs => by
        rw [show t0 + (T + r - 9) + s = t0 + T + (r - 9 + s) by omega]; exact hbk _ (by omega)
      have hw9 : evol x (t0 + (T + r - 9) + 9) i = false := by
        rw [show t0 + (T + r - 9) + 9 = t0 + (T + r) + 0 by omega]; exact hwk 0 (by omega)
      have := (resp_nine x i (t0 + (T + r - 9)) h9s hw9).1
      rwa [show t0 + (T + r - 9) + 9 = t0 + t by omega] at this
  · -- latched
    rw [decide_eq_true hge]
    have ha := anchor (T + r + g r) rfl (by omega)
    have := latch x i (t0 + (T + r + g r)) ha (t - (T + r + g r)) (fun j hj => by
      rw [show t0 + (T + r + g r) + j = t0 + (T + r) + (g r + j) by omega]
      exact hwk _ (by omega))
    rwa [show t0 + (T + r + g r) + (t - (T + r + g r)) = t0 + t by omega] at this

/-- At the first cell of the next black run, the window is in `Q 15`. -/
theorem seed_next {W : Nat} (hW : 16 ≤ W) (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool)
    (h : Wall W c) (T r t : Nat) (hS : Start c T) (hG : Good x i t0 c T) (hr1 : 1 ≤ r)
    (hb : ∀ s, s < r → c (T + s) = true) (hw : ∀ j, T + r ≤ j → j ≤ t → c j = false)
    (hrt : T + r ≤ t) (ht1 : c (t + 1) = true)
    (hcol : ∀ k, k ≤ t + 1 → evol x (t0 + k) i = c k) :
    InMask (qAt 15) (win x i (t0 + (t + 1))) := by
  have hlong : T + r + W ≤ t + 1 := by
    rcases Nat.lt_or_ge (t + 1) (T + r + W) with hlt | hge
    · have := h.2.1 (T + r - 1) (by rw [show T + r - 1 = T + (r - 1) by omega]; exact hb _ (by omega))
        (by rw [show T + r - 1 + 1 = T + r by omega]; exact hw _ (by omega) (by omega))
        (t + 1 - (T + r - 1)) (by omega) (by omega)
      rw [show T + r - 1 + (t + 1 - (T + r - 1)) = t + 1 by omega, ht1] at this
      exact absurd this (by decide)
    · exact hge
  have hg4 := g_le r
  -- column `i + 1` is black from the latch to `t + 1`
  have hu : ∀ j, j ≤ t + 1 - (T + r + g r) →
      evol x (t0 + (T + r + g r) + j) (i + 1) = true := by
    intro j hj
    rcases Nat.lt_or_ge (T + r + g r + j) (t + 1) with hlt | hge
    · have := right_at x i t0 c T r (T + r + g r + j) hG hr1 hb (fun j' h1 h2 => hw j' h1 (by omega))
        (by omega) (fun k hk => hcol k (by omega))
      rw [show t0 + (T + r + g r) + j = t0 + (T + r + g r + j) by omega, this]
      simp only [decide_eq_true_eq]; omega
    · have h' := right_at x i t0 c T r t hG hr1 hb hw hrt (fun k hk => hcol k (by omega))
      have hl := latch x i (t0 + t) (by rw [h']; simp; omega) 1 (fun j' hj' => by
        rw [show t0 + t + j' = t0 + t by omega, hcol t (by omega)]; exact hw t (by omega) (by omega))
      rw [show t0 + (T + r + g r) + j = t0 + t + 1 by omega]; exact hl
  have e : t0 + (t + 1) = t0 + (T + r + g r) + (t + 1 - (T + r + g r)) := by omega
  by_cases h13 : r = 1 ∨ r = 3
  · -- the latch is late: follow the fourteen-step chain
    have h9 : r < 9 := by omega
    have hseed : InMask (qAt 15) (win x i (t0 + T)) := by
      rcases hG with hG | hG
      · exact hG
      · have := hG r h9; rw [hw (T + r) (by omega) (by omega)] at this
        exact absurd this (by decide)
    have hbk : ∀ s, s < r → evol x (t0 + T + s) i = true := fun s hs => by
      rw [Nat.add_assoc, hcol (T + s) (by omega)]; exact hb s hs
    have hB := black_run x i (t0 + T) hseed r hr1 (by omega) hbk
    rw [show t0 + T + r = t0 + (T + r) by omega] at hB
    have hWr := white_run x i r hr1 (by omega) (t0 + (T + r)) hB (g r) (Nat.le_refl _)
      (fun s hs => by rw [Nat.add_assoc, hcol (T + r + s) (by omega)]; exact hw _ (by omega) (by omega))
    rw [show t0 + (T + r) + g r = t0 + (T + r + g r) by omega] at hWr
    have h14 : 14 ≤ t + 1 - (T + r + g r) := by
      rcases h13 with e1 | e3
      · subst e1; simp [g] at hlong ⊢; omega
      · subst e3
        have h18 : 18 ≤ W := by
          rcases Nat.lt_or_ge W 18 with hlt | hge
          · have := h.2.2.1 hlt T hS (hb 1 (by omega)) (hb 2 (by omega))
            rw [hw (T + 3) (by omega) (by omega)] at this; exact absurd this (by decide)
          · exact hge
        simp [g] at hlong ⊢; omega
    rw [e]
    exact seed_of_latch x i r h13 _ _ h14 hWr hu
  · have hg1 : g r ≤ 1 := by
      unfold g; simp only [show r ≠ 1 by omega, show r ≠ 3 by omega, ↓reduceIte]; split <;> omega
    rw [e]
    exact seed_of_black x i _ _ (by omega) hu

/-- Every later time has a last black-run start, and it is good. -/
theorem last_start {W : Nat} (hW : 16 ≤ W) (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool)
    (h : Wall W c) : ∀ t, (∀ k, k ≤ t → evol x (t0 + k) i = c k) →
      ∃ T, T ≤ t ∧ Start c T ∧ (∀ j, T < j → j ≤ t → ¬ (c j = true ∧ c (j - 1) = false)) ∧
        Good x i t0 c T
  | 0, _ => ⟨0, Nat.le_refl 0, ⟨h.1 0 (by omega), Or.inl rfl⟩, fun j h1 h2 => by omega,
      Or.inr (fun s hs => by simpa using h.1 s hs)⟩
  | t + 1, hcol => by
    obtain ⟨T, hT, hS, hns, hG⟩ := last_start hW x i t0 c h t (fun k hk => hcol k (by omega))
    by_cases hnew : c (t + 1) = true ∧ c t = false
    · obtain ⟨r, hr1, hrt, hb, hw⟩ := run_shape c T t hS.1 hT hns hnew.2
      have hseed := seed_next hW x i t0 c h T r t hS hG hr1 hb hw hrt hnew.1 hcol
      exact ⟨t + 1, Nat.le_refl _, ⟨hnew.1, Or.inr (by rw [show t + 1 - 1 = t by omega]; exact hnew.2)⟩,
        fun j h1 h2 => by omega, Or.inl hseed⟩
    · refine ⟨T, by omega, hS, fun j h1 h2 => ?_, hG⟩
      rcases Nat.lt_or_ge j (t + 1) with hlt | hge
      · exact hns j h1 (by omega)
      · rw [show j = t + 1 by omega, show t + 1 - 1 = t by omega]; exact hnew

/-- **The law of column `i + 1`**, for every right half: if column `i` is in `Wall W` from
time `t0` (`W ≥ 16`), then at every white cell `t` of it, column `i + 1` is `U c t`. -/
theorem right_of_law {W : Nat} (hW : 16 ≤ W) (x : Int → Bool) (i : Int) (t0 : Nat)
    (c : Nat → Bool) (h : Wall W c) (t : Nat) (hcol : ∀ k, k ≤ t → evol x (t0 + k) i = c k)
    (ht : c t = false) : evol x (t0 + t) (i + 1) = U c t := by
  obtain ⟨T, hT, hS, hns, hG⟩ := last_start hW x i t0 c h t hcol
  obtain ⟨r, hr1, hrt, hb, hw⟩ := run_shape c T t hS.1 hT hns ht
  rw [right_at x i t0 c T r t hG hr1 hb hw hrt hcol, U_eq (by omega) h hS hr1 hb hw hrt]

/-! ### The law, and its converse -/

/-- **The law.** If column `i` is in `Wall W` from time `t0`, its next cell is its left
neighbour `xor` (itself or `U`). -/
theorem law_of_evol {W : Nat} (hW : 16 ≤ W) (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Wall W (fun k => evol x (t0 + k) i)) (k : Nat) :
    evol x (t0 + (k + 1)) i = xor (evol x (t0 + k) (i - 1))
      (evol x (t0 + k) i || U (fun k => evol x (t0 + k) i) k) := by
  show rule (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i) (evol x (t0 + k) (i + 1)) = _
  cases hc : evol x (t0 + k) i with
  | true => cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) (i + 1) <;> rfl
  | false =>
    rw [right_of_law hW x i t0 (fun k => evol x (t0 + k) i) h k (fun _ _ => rfl) hc]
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

/-- **The converse.** Let `c` be in `Wall W` and let the left half driven by `c` from the start
`s` return `c` through the law. Then for every right half `r` the configuration `s`, `c 0`, `r`
evolves, at and left of column `0`, as that driven left half. -/
theorem evol_of_law {W : Nat} (hW : 16 ≤ W) (c : Nat → Bool) (s r : Int → Bool) (h : Wall W c)
    (hlaw : ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || U c t)) :
    ∀ (t t' : Nat), t' ≤ t → ∀ p : Int, p ≤ 0 → evol (glue s (c 0) r) t' p = L c s t' p
  | 0, t', ht', p, hp => by
    have : t' = 0 := by omega
    subst this
    rcases Int.lt_or_eq_of_le hp with hlt | heq
    · rw [L_zero hlt]; show glue s (c 0) r p = s p; simp [glue, hlt]
    · subst heq; rw [L_col0]; show glue s (c 0) r 0 = c 0; simp [glue]
  | t + 1, t', ht', p, hp => by
    have ih := evol_of_law hW c s r h hlaw t
    rcases Nat.lt_or_ge t' (t + 1) with hlt | hge
    · exact ih t' (by omega) p hp
    · have : t' = t + 1 := by omega
      subst this
      show rule (evol (glue s (c 0) r) t (p - 1)) (evol (glue s (c 0) r) t p)
        (evol (glue s (c 0) r) t (p + 1)) = _
      rcases Int.lt_or_eq_of_le hp with hneg | hzero
      · rw [ih t (Nat.le_refl t) (p - 1) (by omega), ih t (Nat.le_refl t) p hp,
          ih t (Nat.le_refl t) (p + 1) (by omega), L_succ hneg]
      · subst hzero
        rw [ih t (Nat.le_refl t) (0 - 1) (by omega), ih t (Nat.le_refl t) 0 (by omega), L_col0,
          L_col0, hlaw t, show (0 : Int) - 1 = -1 by omega]
        cases hc : c t with
        | true => cases L c s t (-1) <;> cases evol (glue s (c 0) r) t (0 + 1) <;> rfl
        | false =>
          have hcol : ∀ k, k ≤ t → evol (glue s (c 0) r) (0 + k) 0 = c k := fun k hk => by
            rw [Nat.zero_add, ih k hk 0 (by omega), L_col0]
          have key := right_of_law hW (glue s (c 0) r) 0 0 c h t hcol hc
          rw [Nat.zero_add] at key
          rw [key]
          cases L c s t (-1) <;> rfl

/-! ### The equivalence -/

/-- White left of some position. -/
def LeftFinite (x : Int → Bool) : Prop := ∃ lo : Int, ∀ p, p < lo → x p = false

/-- Some column of some configuration that is white far to the left is in `Wall W` from some
time on. -/
def WallColumn (W : Nat) : Prop :=
  ∃ (x : Int → Bool) (i : Int) (t0 : Nat), LeftFinite x ∧ Wall W (fun k => evol x (t0 + k) i)

/-- Some left start that is white far to the left, driven by a wall `c` in `Wall W`, returns
`c` through the law: column `-1` of the driven left half is `c (t + 1) xor (c t || U c t)`. -/
def WallLaw (W : Nat) : Prop :=
  ∃ (c : Nat → Bool) (s : Int → Bool), LeftFinite s ∧ Wall W c ∧
    ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || U c t)

/-- **The equivalence**, for `W ≥ 16` (the classes `Wall 18` and `Wall 16`). -/
theorem wall_column_iff {W : Nat} (hW : 16 ≤ W) : WallColumn W ↔ WallLaw W := by
  constructor
  · rintro ⟨x, i, t0, ⟨lo, hlo⟩, hT⟩
    refine ⟨fun k => evol x (t0 + k) i, fun p => evol x t0 (i + p),
      ⟨lo - t0 - i, fun p hp => ?_⟩, hT, fun t => ?_⟩
    · exact evol_white_left x lo hlo t0 (i + p) (by omega)
    · have := law_of_evol hW x i t0 hT t
      rw [← evol_eq_L x i t0 t (-1) (by omega), show i + (-1 : Int) = i - 1 by omega]
      exact this
  · rintro ⟨c, s, ⟨lo, hlo⟩, hT, hlaw⟩
    have hcol : ∀ k, evol (glue s (c 0) (fun _ => false)) (0 + k) 0 = c k := fun k => by
      rw [Nat.zero_add, evol_of_law hW c s (fun _ => false) hT hlaw k k (Nat.le_refl k) 0 (by omega),
        L_col0]
    refine ⟨glue s (c 0) (fun _ => false), 0, 0, ⟨min lo 0, fun p hp => ?_⟩, ?_⟩
    · have hp0 : p < 0 := by omega
      show glue s (c 0) (fun _ => false) p = false
      simp only [glue, hp0, ↓reduceIte]
      exact hlo p (by omega)
    · have e : (fun k => evol (glue s (c 0) (fun _ => false)) (0 + k) 0) = c := funext hcol
      rw [e]; exact hT

/-- White runs of at least 18, black runs arbitrary (class M1 of the notes). -/
theorem eighteen_column_iff : WallColumn 18 ↔ WallLaw 18 := wall_column_iff (by omega)

/-- White runs of at least 16, no black run of length 3 (class M2 of the notes). -/
theorem sixteen_column_iff : WallColumn 16 ↔ WallLaw 16 := wall_column_iff (by omega)

end Rule30WhiteEighteenWall
end Ruliology.CellularAutomata
