module

public import Ruliology.CellularAutomata.Rule30BlockMachines

/-!
# Problem 1 as a question about one column of a block in a Rule 90 world

* `problem1_iff`: **Problem 1 is true if and only if** the column `1` of one explicit block of 42 cells (`centerBlock`) in a Rule 90 world, from one explicit start with finitely many
  black cells (`centerStart`), is not eventually periodic.
* `same_question`: the same for every cellular automaton `f` with colors of `b` bits, for which white stays white, and for every first row with finitely many cells that are not white:
  a block of `5b+37` cells has a column that is eventually periodic if and only if the center column of `f`, read with any question `see` with the answers yes and no, is eventually
  periodic.
* `stuck_iff`: a walker that tests every period is stuck in the end if and only if a column repeats in the end. This holds for every sequence of two colors.

**What it means.** It is not progress on Problem 1 itself, because the block runs Rule 30 (`Rule30BlockMachines.computes`). It shows that the question "does one column of a block in
a Rule 90 world repeat in the end?" contains Problem 1: whoever answers it for all blocks has answered Problem 1. By `Rule30BlockMachines.periodic_iff_halts` it also contains the
halting problem.

**Method.**
1. The cell `0` sends its color to the right with two speeds. So the cell `p` sees the colors of the center `p` and `2p` ticks ago (`shows`).
2. A walker starts at the cell `1`. It waits at the cell `p`, at least three ticks, until these two colors are different. Then it goes on to the cell `p+1` (`walker`).
3. If the walker stays at the cell `p` forever, the center repeats in the end with the period `p`. If the center repeats with the period `P` from the tick `T` on, the walker never
   leaves the cell `P*(T+1)`: it arrives so late that both colors come from the part that repeats (`stuck_iff`).
4. Mark the arrivals of the walker and use `Rule30BlockMachines.periodic_iff`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlockWatcher

open Rule30BlockComputer (evolve)
open Rule30BlockMachines
open Rule30PeriodTwoSideways (FinConfig)
open Rule30Jen (EventuallyPeriodic)

/-! ### A walker that tests every period -/

section
variable (c : Nat → Bool)

/-- the color `q` ticks ago, and white before the first tick -/
def late (t q : Nat) : Bool := if q ≤ t then c (t-q) else false

/-- **The walker:** its cell and the number of ticks it is already there, where `3` means three or more. It starts at the cell `1`. At the cell `p` it compares the colors `p` and
`2p` ticks ago. When they are different, it goes on to the cell `p+1`, but not before its third tick. -/
def walker : Nat → Nat × Nat
  | 0 => (1, 1)
  | t+1 => if (walker t).2 = 3 ∧ late c t (walker t).1 ≠ late c t (2*(walker t).1) then ((walker t).1 + 1, 1) else ((walker t).1, min ((walker t).2 + 1) 3)

theorem walker_facts (t : Nat) : 1 ≤ (walker c t).1 ∧ 1 ≤ (walker c t).2 ∧ (walker c t).2 ≤ 3 ∧ 3*(walker c t).1 + (walker c t).2 ≤ t + 4 := by
  induction t with
  | zero => show 1 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ 3 ∧ 3*1+1 ≤ 4; decide
  | succ t ih => rw [walker]; split <;> simp only <;> omega

/-- the walker has just arrived -/
theorem moved {t : Nat} (h : (walker c (t+1)).2 = 1) :
    (walker c (t+1)).1 = (walker c t).1 + 1 ∧ (walker c t).2 = 3 ∧ late c t (walker c t).1 ≠ late c t (2*(walker c t).1) := by
  have f := walker_facts c t
  rw [walker] at h ⊢
  split at h
  · next a => rw [ite_eq_left a]; exact ⟨rfl, a⟩
  · simp only at h; omega

/-- the walker stays -/
theorem stays {t : Nat} (h : (walker c (t+1)).2 ≠ 1) : (walker c (t+1)).1 = (walker c t).1 ∧ (walker c (t+1)).2 = min ((walker c t).2 + 1) 3 ∧
    ((walker c t).2 = 3 → late c t (walker c t).1 = late c t (2*(walker c t).1)) := by
  rw [walker] at h ⊢
  split at h
  · exact absurd rfl h
  · next a => rw [ite_eq_right a]; exact ⟨rfl, rfl, fun three => Classical.byContradiction fun no => a ⟨three, no⟩⟩

theorem onward (t j : Nat) : (walker c t).1 ≤ (walker c (t+j)).1 := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    refine Nat.le_trans ih ?_
    by_cases a : (walker c (t+j+1)).2 = 1
    · have := (moved c a).1; show _ ≤ (walker c (t+j+1)).1; omega
    · exact Nat.le_of_eq (stays c a).1.symm

/-- **The walker is stuck if and only if the column repeats in the end.** -/
theorem stuck_iff : (∃ K, ∀ k, K ≤ k → (walker c k).2 ≠ 1) ↔ EventuallyPeriodic c := by
  constructor
  · rintro ⟨K, h⟩
    have fixed : ∀ j, (walker c (K+j)).1 = (walker c K).1 ∧ min (j+1) 3 ≤ (walker c (K+j)).2 := fun j => by
      induction j with
      | zero => exact ⟨rfl, (walker_facts c K).2.1⟩
      | succ j ih =>
        have s := stays c (h (K+j+1) (by omega))
        exact ⟨s.1.trans ih.1, by show _ ≤ (walker c (K+j+1)).2; rw [s.2.1]; omega⟩
    refine ⟨K+2, (walker c K).1, (walker_facts c K).1, fun t ht => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, t + 2*(walker c K).1 = K + j := ⟨t + 2*(walker c K).1 - K, by omega⟩
    have a := fixed j
    have e := (stays c (h (K+j+1) (by omega))).2.2 (by have := walker_facts c (K+j); omega)
    rw [a.1, late, late, ite_eq_left (by omega), ite_eq_left (by omega), show K+j - (walker c K).1 = t + (walker c K).1 by omega,
      show K+j - 2*(walker c K).1 = t by omega] at e
    exact e
  · rintro ⟨T, P, hP, h⟩
    have rep : ∀ n t, T ≤ t → c (t + P*n) = c t := fun n => by
      induction n with
      | zero => exact fun t _ => rfl
      | succ n ih => exact fun t ht => by rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih t ht]
    have size : T+1 ≤ P*(T+1) := Nat.le_mul_of_pos_left _ hP
    have wall : ∀ t, (walker c t).1 ≤ P*(T+1) := fun t => by
      induction t with
      | zero => exact Nat.le_trans (Nat.le_add_left 1 T) size
      | succ t ih =>
        by_cases a : (walker c (t+1)).2 = 1
        · obtain ⟨b, three, no⟩ := moved c a
          rcases Nat.lt_or_eq_of_le ih with l | e
          · omega
          · have f := walker_facts c t
            rw [e] at no f
            refine absurd ?_ no
            rw [late, late, ite_eq_left (by omega), ite_eq_left (by omega), show t - P*(T+1) = (t - 2*(P*(T+1))) + P*(T+1) by omega]
            exact rep (T+1) _ (by omega)
        · rw [(stays c a).1]; exact ih
    apply Classical.byContradiction
    intro no
    have far : ∀ n, ∃ t, n+1 ≤ (walker c t).1 := fun n => by
      induction n with
      | zero => exact ⟨0, Nat.le_refl 1⟩
      | succ n ih =>
        obtain ⟨t, ht⟩ := ih
        obtain ⟨k, hk, a⟩ : ∃ k, t+1 ≤ k ∧ (walker c k).2 = 1 := Classical.byContradiction fun none => no ⟨t+1, fun k hk a => none ⟨k, hk, a⟩⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = t+j+1 := ⟨k-t-1, by omega⟩
        have := (moved c a).1
        have := onward c t j
        exact ⟨t+j+1, by omega⟩
    obtain ⟨t, ht⟩ := far (P*(T+1))
    have := wall t
    omega

end

/-! ### An automaton with the walker -/

/-- A cell of the watching automaton: the color `a` of the automaton `f`, a signal that moves one cell each tick, a signal that moves one cell every two ticks (two bits), the mark of
the cell `0`, and two bits for the walker: `w1` alone at its first tick here, `w2` alone at its second tick, both from the third tick on. -/
structure Cell where
  a : Nat
  fast : Bool
  half : Bool
  slow : Bool
  origin : Bool
  w1 : Bool
  w2 : Bool

/-- The rule of the watching automaton. Both signals start at the cell `0` with the answer of `see` for its color. -/
def step (f : Nat → Nat → Nat → Nat) (see : Nat → Bool) (l c r : Cell) : Cell where
  a := f l.a c.a r.a
  fast := if l.origin then see l.a else l.fast
  half := if l.origin then see l.a else l.slow
  slow := c.half
  origin := c.origin
  w1 := (l.w1 && l.w2 && (l.fast != l.slow)) || (c.w2 && !(c.w1 && (c.fast != c.slow)))
  w2 := (c.w1 || c.w2) && !(c.w1 && c.w2 && (c.fast != c.slow))

/-- a cell as a number: six bits, then the color of `f` -/
def code (x : Cell) : Nat := x.fast.toNat + 2*(x.half.toNat + 2*(x.slow.toNat + 2*(x.origin.toNat + 2*(x.w1.toNat + 2*(x.w2.toNat + 2*x.a)))))

def read (n : Nat) : Cell where
  a := n/64
  fast := n % 2 == 1
  half := n/2 % 2 == 1
  slow := n/4 % 2 == 1
  origin := n/8 % 2 == 1
  w1 := n/16 % 2 == 1
  w2 := n/32 % 2 == 1

theorem bit_eq {n : Nat} {b : Bool} (h : n % 2 = b.toNat) : (n % 2 == 1) = b := by rw [h]; cases b <;> rfl

theorem read_code (x : Cell) : read (code x) = x := by
  obtain ⟨a, x1, x2, x3, x4, x5, x6⟩ := x
  have h1 := x1.toNat_le; have h2 := x2.toNat_le; have h3 := x3.toNat_le; have h4 := x4.toNat_le; have h5 := x5.toNat_le; have h6 := x6.toNat_le
  unfold read code
  simp only [Cell.mk.injEq]
  exact ⟨by omega, bit_eq (by omega), bit_eq (by omega), bit_eq (by omega), bit_eq (by omega), bit_eq (by omega), bit_eq (by omega)⟩

/-- An automaton with any set of colors, written with numbers. -/
theorem run_code {α : Type} {step : α → α → α → α} {code : α → Nat} {read : Nat → α} (h : ∀ x, read (code x) = x) {row : Nat → Int → α}
    (next : ∀ k p, row (k+1) p = step (row k (p-1)) (row k p) (row k (p+1))) (k : Nat) (p : Int) :
    run (fun l c r => code (step (read l) (read c) (read r))) (fun p => code (row 0 p)) k p = code (row k p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [run, ih, ih, ih, h, h, h, next]

/-- the watching automaton, with colors of `b+6` bits -/
def watch (f : Nat → Nat → Nat → Nat) (see : Nat → Bool) (l c r : Nat) : Nat := code (step f see (read l) (read c) (read r))

/-- the marked colors: the walker has just arrived here -/
def arrived (n : Nat) : Bool := (read n).w1 && !(read n).w2

/-- the first row: the cell `0` has its mark, and the walker is at the cell `1` -/
def watchRow (s : Int → Nat) (p : Int) : Nat := code ⟨s p, false, false, false, decide (p = 0), decide (p = 1), false⟩

section
variable {f : Nat → Nat → Nat → Nat} {see : Nat → Bool} {s : Int → Nat} {b M : Nat}

/-- what the cell `p` shows in the row `k` -/
def shows (f : Nat → Nat → Nat → Nat) (see : Nat → Bool) (s : Int → Nat) (k : Nat) (p : Int) : Cell where
  a := run f s k p
  fast := decide (1 ≤ p) && late (fun t => see (run f s t 0)) k p.toNat
  half := decide (1 ≤ p) && late (fun t => see (run f s t 0)) k (2*p.toNat-1)
  slow := decide (1 ≤ p) && late (fun t => see (run f s t 0)) k (2*p.toNat)
  origin := decide (p = 0)
  w1 := decide (p = (walker (fun t => see (run f s t 0)) k).1) && decide ((walker (fun t => see (run f s t 0)) k).2 ≠ 2)
  w2 := decide (p = (walker (fun t => see (run f s t 0)) k).1) && decide ((walker (fun t => see (run f s t 0)) k).2 ≠ 1)

theorem late_succ (c : Nat → Bool) (k q : Nat) : late c (k+1) (q+1) = late c k q := by
  unfold late
  by_cases h : q ≤ k
  · rw [ite_eq_left h, ite_eq_left (by omega), Nat.add_sub_add_right]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem shows_zero (p : Int) : code (shows f see s 0 p) = watchRow s p := by
  have no : ∀ q : Nat, (1 ≤ p → 1 ≤ q) → (decide (1 ≤ p) && late (fun t => see (run f s t 0)) 0 q) = false := fun q hq => by
    by_cases h : 1 ≤ p
    · rw [late, ite_eq_right (by have := hq h; omega), Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  unfold shows watchRow
  rw [no _ (by omega), no _ (by omega), no _ (by omega)]
  congr 2
  · show (decide (p = ((1:Nat):Int)) && true) = decide (p = 1); rw [Bool.and_true]; rfl
  · show (decide (p = ((1:Nat):Int)) && false) = false; rw [Bool.and_false]

/-- one tick of the walker, seen from the cell `p` -/
theorem walk {P J : Nat} (x y : Nat → Bool) (hP : 1 ≤ P) (h1 : 1 ≤ J) (h3 : J ≤ 3) (p : Int) {q : Nat × Nat}
    (hq : q = if J = 3 ∧ x P ≠ y P then (P+1, 1) else (P, min (J+1) 3)) :
    let w1 := fun p : Int => decide (p = P) && decide (J ≠ 2)
    let w2 := fun p : Int => decide (p = P) && decide (J ≠ 1)
    let d := fun p : Int => (decide (1 ≤ p) && x p.toNat) != (decide (1 ≤ p) && y p.toNat)
    (decide (p = q.1) && decide (q.2 ≠ 2)) = ((w1 (p-1) && w2 (p-1) && d (p-1)) || (w2 p && !(w1 p && d p))) ∧
    (decide (p = q.1) && decide (q.2 ≠ 1)) = ((w1 p || w2 p) && !(w1 p && w2 p && d p)) := by
  intro w1 w2 d
  have off : ∀ r : Int, r ≠ P → w1 r = false ∧ w2 r = false := fun r h => by
    constructor
    · show (decide (r = P) && _) = false; rw [decide_eq_false h, Bool.false_and]
    · show (decide (r = P) && _) = false; rw [decide_eq_false h, Bool.false_and]
  have on : w1 P = decide (J ≠ 2) ∧ w2 P = decide (J ≠ 1) ∧ d P = (x P != y P) := by
    refine ⟨?_, ?_, ?_⟩
    · show (decide ((P:Int) = P) && _) = _; rw [decide_eq_true rfl, Bool.true_and]
    · show (decide ((P:Int) = P) && _) = _; rw [decide_eq_true rfl, Bool.true_and]
    · show ((decide (1 ≤ (P:Int)) && x (P:Int).toNat) != (decide (1 ≤ (P:Int)) && y (P:Int).toNat)) = _
      rw [decide_eq_true (show 1 ≤ (P:Int) by omega), Bool.true_and, Bool.true_and, Int.toNat_natCast]
  have J' : J = 1 ∨ J = 2 ∨ J = 3 := by omega
  by_cases a : p = (P:Int) + 1
  · rw [a, show (P:Int)+1-1 = P by omega, (off ((P:Int)+1) (by omega)).1, (off ((P:Int)+1) (by omega)).2, on.1, on.2.1, on.2.2, hq]
    rcases J' with r | r | r <;> subst r <;> cases x P <;> cases y P <;> simp <;> omega
  · rw [(off (p-1) (by omega)).1, (off (p-1) (by omega)).2]
    by_cases e : p = P
    · rw [e, on.1, on.2.1, on.2.2, hq]
      rcases J' with r | r | r <;> subst r <;> cases x P <;> cases y P <;> simp <;> omega
    · rw [(off p e).1, (off p e).2, hq]
      rcases J' with r | r | r <;> subst r <;> cases x P <;> cases y P <;> simp <;> omega

theorem shows_succ (k : Nat) (p : Int) : shows f see s (k+1) p = step f see (shows f see s k (p-1)) (shows f see s k p) (shows f see s k (p+1)) := by
  have signals : ∀ n r : Nat, (p = 1 → n = 1) → (2 ≤ p → n = r+1) →
      (decide (1 ≤ p) && late (fun t => see (run f s t 0)) (k+1) n) =
        if decide (p-1 = 0) then see (run f s k (p-1)) else (decide (1 ≤ p-1) && late (fun t => see (run f s t 0)) k r) := fun n r h1 h2 => by
    by_cases o : p = 1
    · rw [h1 o, o, late_succ]; rfl
    · rw [decide_eq_false (show ¬ p-1 = 0 by omega)]
      by_cases g : 2 ≤ p
      · rw [h2 g, late_succ, decide_eq_true (show 1 ≤ p by omega), decide_eq_true (show 1 ≤ p-1 by omega)]; rfl
      · rw [decide_eq_false (show ¬ 1 ≤ p by omega), decide_eq_false (show ¬ 1 ≤ p-1 by omega)]; rfl
  have w := walker_facts (fun t => see (run f s t 0)) k
  have go := walk (late (fun t => see (run f s t 0)) k) (fun q => late (fun t => see (run f s t 0)) k (2*q)) w.1 w.2.1 w.2.2.1 p (q := walker (fun t => see (run f s t 0)) (k+1)) rfl
  show Cell.mk _ _ _ _ _ _ _ = Cell.mk _ _ _ _ _ _ _
  rw [Cell.mk.injEq]
  refine ⟨rfl, signals _ _ (by omega) (by omega), signals _ _ (by omega) (by omega), ?_, rfl, go.1, go.2⟩
  show (decide (1 ≤ p) && _) = (decide (1 ≤ p) && _)
  by_cases h : 1 ≤ p
  · rw [show 2*p.toNat = 2*p.toNat-1+1 by omega, late_succ, Nat.add_sub_cancel]
  · rw [decide_eq_false h]; rfl

/-- the marked colors are the arrivals of the walker -/
theorem arrived_iff (k : Nat) (p : Int) : arrived (code (shows f see s k p)) = true ↔ p = (walker (fun t => see (run f s t 0)) k).1 ∧ (walker (fun t => see (run f s t 0)) k).2 = 1 := by
  rw [arrived, read_code]
  simp only [shows, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

variable (small : ∀ l c r, f l c r < 2^b) (quiet : f 0 0 0 = 0) (colors : ∀ p, s p < 2^b) (fin : ∀ p : Int, M < p.natAbs → s p = 0)

theorem code_lt {x : Cell} (h : x.a < 2^b) : code x < 2^(b+6) := by
  have e : 2^(b+6) = 2^b*64 := Nat.pow_add 2 b 6
  have h1 := x.fast.toNat_le; have h2 := x.half.toNat_le; have h3 := x.slow.toNat_le; have h4 := x.origin.toNat_le; have h5 := x.w1.toNat_le; have h6 := x.w2.toNat_le
  unfold code; omega

include small quiet colors fin in
/-- **The same question for one column of a block.** For every cellular automaton `f` with colors of `b` bits, for which white stays white, for every first row `s` with finitely many
cells that are not white, and for every question `see` with the answers yes and no about a color: the column `1` of a block of `5*(b+6)+7` cells in a Rule 90 world is eventually periodic
if and only if the center column of the automaton, read with `see`, is eventually periodic. The block does not depend on `s`. -/
theorem same_question {d : Nat} (deep : ∀ k, 3*((b+6)*(3*k+2*(M+1)+1)) ≤ 2^(d+k)) :
    EventuallyPeriodic (fun t => evolve (5*(b+6)+6) (blockOf (b+6) (watch f see) arrived) (startOf (b+6) (watch f see) arrived d (M+1) (watchRow s)) t 1) ↔
      EventuallyPeriodic fun t => see (run f s t 0) := by
  refine Iff.trans (periodic_iff (f := watch f see) (s := watchRow s) (fun l c r => code_lt (small _ _ _)) ?_ (fun p => code_lt (colors p)) (fun p hp => ?_) (by omega) rfl deep)
    (Iff.trans ?_ (stuck_iff _))
  · show code ⟨f 0 0 0, false, false, false, false, false, false⟩ = 0; rw [quiet]; rfl
  · rw [watchRow, fin p (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  · have e : ∀ k p, run (watch f see) (watchRow s) k p = code (shows f see s k p) := fun k p => by
      rw [← run_code read_code shows_succ k p, show (fun p => code (shows f see s 0 p)) = watchRow s from funext shows_zero]; rfl
    constructor
    · rintro ⟨K, h⟩
      refine ⟨K, fun k hk a => ?_⟩
      have := h k hk (walker (fun t => see (run f s t 0)) k).1
      rw [e, (arrived_iff k _).2 ⟨rfl, a⟩] at this
      exact Bool.noConfusion this
    · rintro ⟨K, h⟩
      refine ⟨K, fun k hk p => ?_⟩
      cases a : arrived (run (watch f see) (watchRow s) k p) with
      | false => rfl
      | true => rw [e] at a; exact absurd ((arrived_iff k p).1 a).2 (h k hk)

end

/-! ### Problem 1 -/

/-- Rule 30 with the colors `0` and `1` -/
def thirtyRule (l c r : Nat) : Nat := (Rule30Jen.rule (l == 1) (c == 1) (r == 1)).toNat

/-- a single black cell -/
def oneCell (p : Int) : Nat := (decide (p = 0)).toNat

theorem run_thirty (k : Nat) (p : Int) : run thirtyRule oneCell k p = (Rule30Jen.cell k p).toNat :=
  run_code (step := Rule30Jen.rule) (code := Bool.toNat) (read := fun n => n == 1) (fun x => by cases x <;> rfl) (row := Rule30Jen.cell) (fun _ _ => rfl) k p

/-- The joint rule of 42 cells, with a walker that tests the center column of Rule 30 for every period. -/
def centerBlock : Bool → (Nat → Bool) → Bool → Nat → Bool := blockOf 7 (watch thirtyRule fun n => n == 1) arrived

/-- The start of that block. -/
def centerStart : Int → Bool := startOf 7 (watch thirtyRule fun n => n == 1) arrived 6 1 (watchRow oneCell)

theorem centerStart_finite : FinConfig centerStart := start_finite 6

/-- **Problem 1 is a question about one column of a finite block.** The cells `0, …, 41` follow the joint rule `centerBlock`, every other cell follows Rule 90, and the start has
finitely many black cells. The column `1` of this world is eventually periodic if and only if the center column of Rule 30 from a single black cell is eventually periodic. -/
theorem center_iff : EventuallyPeriodic (fun t => evolve 41 centerBlock centerStart t 1) ↔ EventuallyPeriodic fun t => Rule30Jen.cell t 0 := by
  have bit : ∀ x : Bool, x.toNat < 2^1 := fun x => by cases x <;> decide
  have law := same_question (f := thirtyRule) (see := fun n => n == 1) (s := oneCell) (b := 1) (M := 0) (fun _ _ _ => bit _) rfl (fun _ => bit _)
    (fun p hp => by unfold oneCell; rw [decide_eq_false (by omega)]; rfl) (d := 6) fun k => by
      have := @Nat.lt_two_pow_self k
      rw [Nat.pow_add]; omega
  rw [show (fun t => run thirtyRule oneCell t 0 == 1) = fun t => Rule30Jen.cell t 0 from funext fun t => by rw [run_thirty]; cases Rule30Jen.cell t 0 <;> rfl] at law
  exact law

/-- **Problem 1 is true if and only if this column is not eventually periodic.** -/
theorem problem1_iff : Rule30Prize.Problem1 ↔ ¬ EventuallyPeriodic fun t => evolve 41 centerBlock centerStart t 1 := not_congr center_iff.symm

end Ruliology.CellularAutomata.Rule30BlockWatcher
