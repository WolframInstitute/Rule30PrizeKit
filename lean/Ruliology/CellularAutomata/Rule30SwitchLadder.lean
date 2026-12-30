module

public import Ruliology.CellularAutomata.Rule30SingleRowComplexity

/-!
# The switch ladder: Rule 30 as Rules 90 and 150 with its own pattern as the switch

Beside a black right neighbour Rule 30 acts as Rule 90, beside a white one as Rule 150
(`rule_eq`; `rule_eq_r150_xor_and` of `Rule30DyadicDefectParity` is a close form). So Rule 30 is
the machine `left xor right xor (m and cell)` whose switch `m` is "right neighbour white" in its
own pattern. In the switch ladder every rung reads its switches from the rung below: `ladder 0`
is Rule 90 from one black cell, and `ladder (k + 1)` reads the right neighbours in the pattern of
`ladder k`.

* `ladder_eq_cell`: rung `k` is Rule 30 through tick `k`.
* `B_law`, `one_centre`: the exact picture of rung 1; its centre is white from tick 2 on.
* `two_side`: in rung 2 the column at `-1` is black from tick `2 ^ k` to `2 ^ (k + 1) - 2`, `k ≥ 1`.
* `two_not_periodic`: **the centre of rung 2 is not eventually periodic.**
* `edge_white`: on every rung, more and more cells inside the right end are white at the ticks `2 ^ k`.

The proof for rung 2. Rung 1 is symmetric about `0` and a switch reads the cell to the right, so
the switches of rung 2 are symmetric about `-1`. At a power of two a row of rung 2 is its two end
cells plus a part that is symmetric about `-1`, and this keeps the column at `-1` black. If the
centre repeats too, two neighbouring columns repeat, and the columns to the right follow. The
white cells at the right end then make all these columns white, but the column at `-1` is black.

Limits. Agreement through tick `k` says nothing about later ticks, and nothing here applies to
Rule 30 itself. For the rungs from 3 on nothing is proved about the centre.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SwitchLadder
open Rule30Jen (rule cell EventuallyPeriodic)
open Rule30SingleRowComplexity (r90Cell)

/-- Rule 90 where the switch `m` is off, Rule 150 where it is on. -/
def next (m x : Int → Bool) (i : Int) : Bool := xor (xor (x (i - 1)) (x (i + 1))) (m i && x i)

/-- The rows from one black cell with prescribed switches. -/
def run (m : Nat → Int → Bool) : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => next (m t) (run m t) i

/-- The switch ladder. -/
def ladder : Nat → Nat → Int → Bool
  | 0 => run fun _ _ => false
  | k + 1 => run fun t i => !ladder k t (i + 1)

theorem rule_eq (a b c : Bool) : rule a b c = xor (xor a c) (!c && b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ladder_eq_cell (k t : Nat) (h : t ≤ k) : ladder k t = cell t := by
  induction k generalizing t with
  | zero => obtain rfl : t = 0 := by omega
            funext i; simp [ladder, run, cell]
  | succ k ih =>
    induction t with
    | zero => funext i; simp [ladder, run, cell]
    | succ t iht =>
      funext i
      have a := iht (by omega)
      rw [ladder] at a ⊢
      rw [run, next, a, ih t (by omega), cell, rule_eq]

theorem run_outside (m : Nat → Int → Bool) (t : Nat) :
    ∀ i : Int, i < -(t : Int) ∨ (t : Int) < i → run m t i = false := by
  induction t with
  | zero => intro i h; simp only [run]; exact decide_eq_false (by omega)
  | succ t ih =>
    intro i h
    rw [run, next, ih (i - 1) (by omega), ih (i + 1) (by omega), ih i (by omega)]; simp

abbrev A := ladder 0
abbrev B := ladder 1
abbrev C := ladder 2

theorem A_succ (t : Nat) (i : Int) : A (t + 1) i = xor (A t (i - 1)) (A t (i + 1)) := by
  simp [A, ladder, run, next]
theorem B_succ (t : Nat) (i : Int) :
    B (t + 1) i = xor (xor (B t (i - 1)) (B t (i + 1))) (!A t (i + 1) && B t i) := by
  simp only [B, ladder, run, next]
theorem C_succ (t : Nat) (i : Int) :
    C (t + 1) i = xor (xor (C t (i - 1)) (C t (i + 1))) (!B t (i + 1) && C t i) := by
  simp only [C, ladder, run, next]
theorem zero_row (k : Nat) (i : Int) : ladder k 0 i = decide (i = 0) := by
  cases k <;> simp [ladder, run]
theorem outside (k t : Nat) (i : Int) (h : i < -(t : Int) ∨ (t : Int) < i) :
    ladder k t i = false := by
  cases k <;> exact run_outside _ t i h

/-! ### Rungs 0 and 1 -/

/-- Rung 0 is Rule 90 from one black cell. -/
theorem zero_eq (t : Nat) : ∀ i : Int, ladder 0 t i = r90Cell t i := by
  induction t with
  | zero => intro i; rw [zero_row, r90Cell]; rfl
  | succ t ih => intro i; rw [r90Cell, ← ih, ← ih]; exact A_succ t i

theorem A_symm (t : Nat) : ∀ i : Int, A t (-i) = A t i := by
  induction t with
  | zero => intro i; simp [A, zero_row]
  | succ t ih =>
    intro i
    rw [A_succ, A_succ, show -i - 1 = -(i + 1) by omega, show -i + 1 = -(i - 1) by omega, ih, ih,
      Bool.xor_comm]

theorem A_two (t : Nat) (i : Int) : A (t + 2) i = xor (A t (i - 2)) (A t (i + 2)) := by
  rw [show t + 2 = t + 1 + 1 by omega, A_succ, A_succ, A_succ, show i - 1 - 1 = i - 2 by omega,
    show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
  cases A t (i - 2) <;> cases A t i <;> cases A t (i + 2) <;> rfl

theorem A_mod (n : Nat) : ∀ i : Int, A (2 * n) i = true → (i - 2 * n) % 4 = 0 := by
  induction n with
  | zero => intro i h; simp [A, zero_row] at h; omega
  | succ n ih =>
    intro i h
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, A_two] at h
    cases a : A (2 * n) (i - 2) with
    | true => have := ih _ a; omega
    | false =>
      cases b : A (2 * n) (i + 2) with
      | true => have := ih _ b; omega
      | false => rw [a, b] at h; cases h

theorem A_even_off (n : Nat) (i : Int) (h : ¬ (i - 2 * n) % 4 = 0) : A (2 * n) i = false := by
  cases a : A (2 * n) i with
  | false => rfl
  | true => exact absurd (A_mod n i a) h

/-- The exact picture of rung 1. -/
theorem B_law (n : Nat) : (∀ i, B (2 * n) i = A (2 * n) i) ∧
    ∀ i, B (2 * n + 1) i = xor (A (2 * n + 1) i) (A (2 * n) i) := by
  have odd (n : Nat) (h : ∀ i, B (2 * n) i = A (2 * n) i) (i : Int) :
      B (2 * n + 1) i = xor (A (2 * n + 1) i) (A (2 * n) i) := by
    rw [B_succ, h, h, h, A_succ]
    by_cases c : (i - 2 * n) % 4 = 0
    · rw [A_even_off n (i + 1) (by omega)]; simp
    · rw [A_even_off n i c]; simp
  induction n with
  | zero => exact ⟨fun i => by simp [A, B, zero_row], odd 0 fun i => by simp [A, B, zero_row]⟩
  | succ n ih =>
    have even : ∀ i, B (2 * (n + 1)) i = A (2 * (n + 1)) i := by
      intro i
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, B_succ, ih.2, ih.2, ih.2, A_succ (2 * n + 1)]
      simp only [A_succ (2 * n)]
      rw [show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]
      by_cases c : (i - 2 * n) % 4 = 0
      · rw [A_even_off n (i - 1) (by omega), A_even_off n (i + 1) (by omega),
          A_even_off n (i + 1 + 1) (by omega)]
        cases A (2 * n) i <;> cases A (2 * n) (i - 1 - 1) <;> rfl
      · rw [A_even_off n i c]
        by_cases e : (i - 2 * n) % 2 = 0
        · rw [A_even_off n (i - 1) (by omega), A_even_off n (i + 1) (by omega)]
          cases A (2 * n) (i - 1 - 1) <;> cases A (2 * n) (i + 1 + 1) <;> rfl
        · rw [A_even_off n (i + 1 + 1) (by omega), A_even_off n (i - 1 - 1) (by omega)]
          cases A (2 * n) (i - 1) <;> cases A (2 * n) (i + 1) <;> rfl
    exact ⟨even, odd _ even⟩

theorem B_symm (t : Nat) (i : Int) : B t (-i) = B t i := by
  obtain ⟨n, h | h⟩ : ∃ n, t = 2 * n ∨ t = 2 * n + 1 := ⟨t / 2, by omega⟩ <;> subst h
  · rw [(B_law n).1, (B_law n).1, A_symm]
  · rw [(B_law n).2, (B_law n).2, A_symm, A_symm]

theorem A_centre (t : Nat) (h : 1 ≤ t) : A t 0 = false := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [A_succ, show (0 : Int) - 1 = -(0 + 1) by omega, A_symm]; simp

/-- The centre of rung 1 is white from tick 2 on. -/
theorem one_centre (t : Nat) (h : 2 ≤ t) : B t 0 = false := by
  obtain ⟨n, e | e⟩ : ∃ n, t = 2 * n ∨ t = 2 * n + 1 := ⟨t / 2, by omega⟩ <;> subst e
  · rw [(B_law n).1, A_centre _ (by omega)]
  · rw [(B_law n).2, A_centre _ (by omega), A_centre _ (by omega)]; rfl

/-! ### Copies at powers of two -/

theorem A_copy {N : Nat} (h : ∀ i, A N i = xor (decide (i = N)) (decide (i = -(N : Int)))) (s : Nat) :
    ∀ i, A (N + s) i = xor (A s (i - N)) (A s (i + N)) := by
  induction s with
  | zero =>
    intro i
    rw [Nat.add_zero, h, A, zero_row, zero_row]
    congr 1 <;> apply decide_eq_decide.2 <;> omega
  | succ s ih =>
    intro i
    rw [← Nat.add_assoc, A_succ, ih, ih, A_succ, A_succ, show i - 1 - N = i - N - 1 by omega,
      show i - 1 + N = i + N - 1 by omega, show i + 1 - N = i - N + 1 by omega,
      show i + 1 + N = i + N + 1 by omega]
    cases A s (i - N - 1) <;> cases A s (i + N - 1) <;> cases A s (i - N + 1) <;>
      cases A s (i + N + 1) <;> rfl

theorem A_pow (k : Nat) :
    ∀ i, A (2 ^ k) i = xor (decide (i = (2 ^ k : Nat))) (decide (i = -((2 ^ k : Nat) : Int))) := by
  induction k with
  | zero =>
    intro i
    rw [Nat.pow_zero, show 1 = 0 + 1 from rfl, A_succ, A, zero_row, zero_row]
    congr 1 <;> apply decide_eq_decide.2 <;> omega
  | succ k ih =>
    intro i
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, Nat.mul_two, A_copy ih, ih, ih]
    generalize 2 ^ k = N at pos
    rw [show decide (i - N = -(N : Int)) = decide (i = 0) from decide_eq_decide.2 (by omega),
      show decide (i + N = (N : Int)) = decide (i = 0) from decide_eq_decide.2 (by omega),
      show decide (i - N = (N : Int)) = decide (i = ((N + N : Nat) : Int)) from
        decide_eq_decide.2 (by omega),
      show decide (i + N = -(N : Int)) = decide (i = -((N + N : Nat) : Int)) from
        decide_eq_decide.2 (by omega)]
    cases decide (i = 0) <;> cases decide (i = ((N + N : Nat) : Int)) <;>
      cases decide (i = -((N + N : Nat) : Int)) <;> rfl

theorem B_copy (k s : Nat) (i : Int) :
    B (2 ^ (k + 1) + s) i = xor (B s (i - (2 ^ (k + 1) : Nat))) (B s (i + (2 ^ (k + 1) : Nat))) := by
  have copy := A_copy (A_pow (k + 1))
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨n, h | h⟩ : ∃ n, s = 2 * n ∨ s = 2 * n + 1 := ⟨s / 2, by omega⟩ <;> subst h
  · rw [(B_law n).1, (B_law n).1, ← copy, show 2 ^ (k + 1) + 2 * n = 2 * (2 ^ k + n) by omega,
      (B_law _).1]
  · have a := copy (2 * n + 1) i
    have b := copy (2 * n) i
    rw [show 2 ^ (k + 1) + (2 * n + 1) = 2 * (2 ^ k + n) + 1 by omega] at a ⊢
    rw [show 2 ^ (k + 1) + 2 * n = 2 * (2 ^ k + n) by omega] at b
    rw [(B_law n).2, (B_law n).2, (B_law _).2, a, b]
    cases A (2 * n + 1) (i - (2 ^ (k + 1) : Nat)) <;> cases A (2 * n + 1) (i + (2 ^ (k + 1) : Nat)) <;>
      cases A (2 * n) (i - (2 ^ (k + 1) : Nat)) <;> cases A (2 * n) (i + (2 ^ (k + 1) : Nat)) <;> rfl

/-- Between `N = 2 ^ (k + 1)` and `2 N`, rung 1 is white inside the cone of the centre. -/
theorem B_cone (k s : Nat) (i : Int) (hi : -((2 ^ (k + 1) : Nat) : Int) < i - s)
    (h : i + s < (2 ^ (k + 1) : Nat)) : B (2 ^ (k + 1) + s) i = false := by
  rw [B_copy, B, outside 1 s _ (by omega), outside 1 s _ (by omega)]; rfl

/-! ### The mirror line at -1 -/

/-- The symmetric part of a row, moved on with the switches of rung 2. -/
def part (N : Nat) (P : Int → Bool) : Nat → Int → Bool
  | 0 => P
  | s + 1 => next (fun i => !B (N + s) (i + 1)) (part N P s)

theorem part_symm (N : Nat) {P : Int → Bool} (h : ∀ i, P (-2 - i) = P i) (s : Nat) :
    ∀ i, part N P s (-2 - i) = part N P s i := by
  induction s with
  | zero => exact h
  | succ s ih =>
    intro i
    simp only [part, next]
    rw [show -2 - i - 1 = -2 - (i + 1) by omega, show -2 - i + 1 = -2 - (i - 1) by omega, ih, ih, ih,
      show -2 - (i - 1) = -(i + 1) by omega, B_symm, Bool.xor_comm (part N P s (i + 1))]

theorem part_side {N : Nat} (hN : 2 ≤ N) {P : Int → Bool} (h : ∀ i, P (-2 - i) = P i)
    (black : P (-1) = true) (s : Nat) : part N P s (-1) = true := by
  induction s with
  | zero => exact black
  | succ s ih =>
    simp only [part, next]
    rw [show (-1 : Int) - 1 = -2 - (-1 + 1) by omega, part_symm N h, ih,
      show (-1 : Int) + 1 = 0 by omega, one_centre _ (by omega)]
    simp

/-- A row of rung 2 at tick `N`: the two end cells and a part symmetric about `-1`. -/
def Split (N : Nat) (P : Int → Bool) : Prop :=
  (∀ i, C N i = xor (xor (decide (i = N)) (decide (i = -(N : Int)))) (P i)) ∧
  (∀ i, P (-2 - i) = P i) ∧ P (-1) = true

theorem C_copy (k : Nat) {P : Int → Bool} (h : Split (2 ^ (k + 1)) P) (s : Nat)
    (hs : s ≤ 2 ^ (k + 1)) : ∀ i, C (2 ^ (k + 1) + s) i =
      xor (xor (C s (i - (2 ^ (k + 1) : Nat))) (C s (i + (2 ^ (k + 1) : Nat))))
        (part (2 ^ (k + 1)) P s i) := by
  induction s with
  | zero =>
    intro i
    rw [Nat.add_zero, h.1, C, zero_row, zero_row, part]
    congr 2 <;> apply decide_eq_decide.2 <;> omega
  | succ s ih =>
    intro i
    have c := ih (by omega)
    have b := B_copy k s (i + 1)
    rw [← Nat.add_assoc, C_succ, c, c, c, C_succ, C_succ]
    simp only [part, next]
    rw [b]
    generalize 2 ^ (k + 1) = N at *
    rw [show i - 1 - (N : Int) = i - N - 1 by omega, show i - 1 + (N : Int) = i + N - 1 by omega,
      show i + 1 - (N : Int) = i - N + 1 by omega, show i + 1 + (N : Int) = i + N + 1 by omega]
    have x : (C s (i - N) && B s (i + N + 1)) = false := by
      by_cases q : i - N < -(s : Int)
      · rw [C, outside 2 s _ (by omega)]; rfl
      · rw [B, outside 1 s _ (by omega), Bool.and_false]
    have y : (C s (i + N) && B s (i - N + 1)) = false := by
      by_cases q : (s : Int) < i + N
      · rw [C, outside 2 s _ (by omega)]; rfl
      · rw [B, outside 1 s _ (by omega), Bool.and_false]
    revert x y
    generalize C s (i - N) = c1
    generalize C s (i + N) = c2
    generalize B s (i + N + 1) = b1
    generalize B s (i - N + 1) = b2
    generalize C s (i - N - 1) = d1
    generalize C s (i + N - 1) = d2
    generalize C s (i - N + 1) = d3
    generalize C s (i + N + 1) = d4
    generalize part N P s (i - 1) = p1
    generalize part N P s (i + 1) = p2
    generalize part N P s i = p3
    cases c1 <;> cases c2 <;> cases b1 <;> cases b2 <;> cases d1 <;> cases d2 <;> cases d3 <;>
      cases d4 <;> cases p1 <;> cases p2 <;> cases p3 <;> decide

theorem split (k : Nat) : ∃ P, Split (2 ^ (k + 1)) P := by
  induction k with
  | zero =>
    refine ⟨fun i => decide (i = -1), ?_, ?_, by decide⟩
    · intro i
      by_cases o : i < -2 ∨ 2 < i
      · rw [C, outside 2 _ i (by simpa using o)]
        have a : ¬ i = ((2 ^ (0 + 1) : Nat) : Int) := by simp; omega
        have b : ¬ i = -((2 ^ (0 + 1) : Nat) : Int) := by simp; omega
        have c : ¬ i = -1 := by omega
        simp only [a, b, c, decide_false]; rfl
      · have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i; apply decide_eq_decide.2; omega
  | succ k ih =>
    obtain ⟨P, h⟩ := ih
    have two : 2 ≤ 2 ^ (k + 1) := by
      have : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    have copy := C_copy k h _ (Nat.le_refl _)
    have ps := part_symm (2 ^ (k + 1)) h.2.1 (2 ^ (k + 1))
    have pb := part_side two h.2.1 h.2.2 (2 ^ (k + 1))
    rw [Nat.pow_succ 2 (k + 1), Nat.mul_two]
    generalize 2 ^ (k + 1) = N at *
    refine ⟨fun i => xor (xor (P (i - N)) (P (i + N))) (part N P N i), ?_, ?_, ?_⟩
    · intro i
      show _ = xor (xor (decide (i = ((N + N : Nat) : Int))) (decide (i = -((N + N : Nat) : Int))))
        (xor (xor (P (i - N)) (P (i + N))) (part N P N i))
      rw [copy, h.1, h.1]
      rw [show decide (i - N = -(N : Int)) = decide (i = 0) from decide_eq_decide.2 (by omega),
        show decide (i + N = (N : Int)) = decide (i = 0) from decide_eq_decide.2 (by omega),
        show decide (i - N = (N : Int)) = decide (i = ((N + N : Nat) : Int)) from
          decide_eq_decide.2 (by omega),
        show decide (i + N = -(N : Int)) = decide (i = -((N + N : Nat) : Int)) from
          decide_eq_decide.2 (by omega)]
      cases decide (i = 0) <;> cases decide (i = ((N + N : Nat) : Int)) <;>
        cases decide (i = -((N + N : Nat) : Int)) <;> cases P (i - N) <;> cases P (i + N) <;>
        cases part N P N i <;> rfl
    · intro i
      show xor (xor (P (-2 - i - N)) (P (-2 - i + N))) (part N P N (-2 - i)) = _
      rw [show -2 - i - (N : Int) = -2 - (i + N) by omega,
        show -2 - i + (N : Int) = -2 - (i - N) by omega, h.2.1, h.2.1, ps, Bool.xor_comm (P (i + N))]
    · show xor (xor (P (-1 - N)) (P (-1 + N))) (part N P N (-1)) = true
      rw [show (-1 : Int) - N = -2 - (-1 + N) by omega, h.2.1, pb]; simp

/-- In rung 2 the column at `-1` is black from tick `N = 2 ^ (k + 1)` to `2 N - 2`. -/
theorem two_side (k s : Nat) (hs : s + 2 ≤ 2 ^ (k + 1)) : C (2 ^ (k + 1) + s) (-1) = true := by
  obtain ⟨P, h⟩ := split k
  rw [C_copy k h s (by omega), part_side (by omega) h.2.1 h.2.2, C, outside 2 s _ (by omega),
    outside 2 s _ (by omega)]; rfl

/-! ### White cells at the right edge -/

theorem double_period {g f : Nat → Bool} {M : Nat} (step : ∀ t, g (t + 1) = xor (g t) (f t))
    (hf : ∀ t, f (t + M) = f t) : ∀ t, g (t + 2 * M) = g t := by
  have const : ∀ t, xor (g (t + M)) (g t) = xor (g M) (g 0) := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add]
    | succ t ih =>
      rw [show t + 1 + M = t + M + 1 by omega, step, step, hf, ← ih]
      cases g (t + M) <;> cases g t <;> cases f t <;> rfl
  intro t
  have a := const (t + M)
  rw [← const t, show t + M + M = t + 2 * M by omega] at a
  revert a
  cases g (t + 2 * M) <;> cases g (t + M) <;> cases g t <;> decide

/-- The cell at depth `e - 2` from the right edge. -/
def depth (k e t : Nat) : Bool := ladder k t ((t : Int) + 2 - e)

theorem depth_out (k e t : Nat) (h : e < 2) : depth k e t = false :=
  outside k t _ (by omega)

theorem depth_zero_step (e t : Nat) :
    depth 0 (e + 2) (t + 1) = xor (depth 0 (e + 2) t) (depth 0 e t) := by
  unfold depth
  have h := A_succ t (((t + 1 : Nat) : Int) + 2 - ((e + 2 : Nat) : Int))
  rw [show ((t + 1 : Nat) : Int) + 2 - ((e + 2 : Nat) : Int) - 1 = (t : Int) + 2 - ((e + 2 : Nat) : Int) by omega,
    show ((t + 1 : Nat) : Int) + 2 - ((e + 2 : Nat) : Int) + 1 = (t : Int) + 2 - (e : Int) by omega] at h
  exact h

theorem depth_succ_step (k e t : Nat) : depth (k + 1) (e + 2) (t + 1) =
    xor (depth (k + 1) (e + 2) t)
      (xor (depth (k + 1) e t) (!depth k e t && depth (k + 1) (e + 1) t)) := by
  unfold depth
  have h : ∀ i, ladder (k + 1) (t + 1) i =
      xor (xor (ladder (k + 1) t (i - 1)) (ladder (k + 1) t (i + 1)))
        (!ladder k t (i + 1) && ladder (k + 1) t i) := by
    intro i; simp only [ladder, run, next]
  rw [h, show ((t + 1 : Nat) : Int) + 2 - ((e + 2 : Nat) : Int) - 1 = (t : Int) + 2 - ((e + 2 : Nat) : Int) by omega,
    show ((t + 1 : Nat) : Int) + 2 - ((e + 2 : Nat) : Int) + 1 = (t : Int) + 2 - (e : Int) by omega,
    show ((t + 1 : Nat) : Int) + 2 - ((e + 2 : Nat) : Int) = (t : Int) + 2 - ((e + 1 : Nat) : Int) by omega,
    Bool.xor_assoc]

/-- The cells near the right edge have a power of two as period. -/
theorem depth_period (k e : Nat) : ∀ t, depth k e (t + 2 ^ e) = depth k e t := by
  have lift {k e : Nat} (h : ∀ t, depth k e (t + 2 ^ e) = depth k e t) (t : Nat) :
      depth k e (t + 2 ^ (e + 1)) = depth k e t := by
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc, h, h]
  induction k generalizing e with
  | zero =>
    induction e using Nat.strongRecOn with
    | ind e ih =>
      by_cases c : e < 2
      · intro t; rw [depth_out _ _ _ c, depth_out _ _ _ c]
      · obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
        rw [show 2 ^ (d + 2) = 2 * 2 ^ (d + 1) by rw [Nat.pow_succ 2 (d + 1), Nat.mul_comm]]
        exact double_period (depth_zero_step d) (lift (ih d (by omega)))
  | succ k ihk =>
    induction e using Nat.strongRecOn with
    | ind e ih =>
      by_cases c : e < 2
      · intro t; rw [depth_out _ _ _ c, depth_out _ _ _ c]
      · obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
        rw [show 2 ^ (d + 2) = 2 * 2 ^ (d + 1) by rw [Nat.pow_succ 2 (d + 1), Nat.mul_comm]]
        refine double_period (depth_succ_step k d) fun t => ?_
        rw [lift (ih d (by omega)), lift (ihk d), ih (d + 1) (by omega)]

/-- At tick `2 ^ k` the `k - 2` cells inside the right end are white. -/
theorem edge_white (j k d : Nat) (pos : 0 < d) (h : d + 2 ≤ k) :
    ladder j (2 ^ k) (((2 ^ k : Nat) : Int) - d) = false := by
  have many : ∀ m, depth j (d + 2) (m * 2 ^ (d + 2)) = depth j (d + 2) 0 := by
    intro m
    induction m with
    | zero => rw [Nat.zero_mul]
    | succ m ih => rw [Nat.succ_mul, depth_period, ih]
  have e := many (2 ^ (k - (d + 2)))
  rw [← Nat.pow_add, show k - (d + 2) + (d + 2) = k by omega] at e
  unfold depth at e
  rw [show ((2 ^ k : Nat) : Int) + 2 - ((d + 2 : Nat) : Int) = ((2 ^ k : Nat) : Int) - d by omega,
    zero_row] at e
  rw [e]; exact decide_eq_false (by omega)

/-! ### The theorem -/

/-- **The centre of rung 2 is not eventually periodic.** -/
theorem two_not_periodic : ¬ EventuallyPeriodic (fun t => C t 0) := by
  rintro ⟨T, p, hp, per⟩
  obtain ⟨k, hk⟩ : ∃ k, k = T + 2 * p + 8 := ⟨_, rfl⟩
  have big : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have cone := B_cone k
  have side := two_side k
  have edge := edge_white 2 (k + 1)
  generalize 2 ^ (k + 1) = N at big cone side edge
  -- inside the cone the machine is Rule 150
  have pure (s : Nat) (i : Int) (lo : -1 ≤ i) (hi : i + 1 + s < N) :
      C (N + s + 1) i = xor (xor (C (N + s) (i - 1)) (C (N + s) (i + 1))) (C (N + s) i) := by
    rw [C_succ, cone s (i + 1) (by omega) hi]; simp
  -- all columns to the right repeat
  have rep (n : Nat) : ∀ s : Nat, s + p + n + 1 < N →
      C (N + (s + p)) ((n : Int) - 1) = C (N + s) ((n : Int) - 1) ∧
      (s + p + n + 2 < N → C (N + (s + p)) (n : Int) = C (N + s) (n : Int)) := by
    induction n with
    | zero =>
      intro s hs
      refine ⟨?_, fun _ => ?_⟩
      · rw [show ((0 : Nat) : Int) - 1 = -1 by omega, side _ (by omega), side _ (by omega)]
      · have := per (N + s) (by omega)
        rwa [Nat.add_assoc] at this
    | succ n ih =>
      intro s hs
      have a := (ih s (by omega)).2 (by omega)
      refine ⟨by rwa [show ((n + 1 : Nat) : Int) - 1 = n by omega], fun hs' => ?_⟩
      have b := (ih s (by omega)).1
      have c := (ih (s + 1) (by omega)).2 (by omega)
      have u := pure (s + p) n (by omega) (by omega)
      have v := pure s n (by omega) (by omega)
      rw [show N + (s + 1 + p) = N + (s + p) + 1 by omega, ← Nat.add_assoc N s 1, u, v, a, b] at c
      rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]
      revert c
      cases C (N + (s + p)) ((n : Int) + 1) <;> cases C (N + s) ((n : Int) + 1) <;>
        cases C (N + s) ((n : Int) - 1) <;> cases C (N + s) (n : Int) <;> decide
  -- a white triangle hangs from the white cells at the edge
  have tri (s : Nat) : ∀ d : Nat, s < d → d + s + 1 ≤ k → C (N + s) ((N : Int) - d) = false := by
    induction s with
    | zero => intro d a b; exact edge d (by omega) (by omega)
    | succ s ih =>
      intro d a b
      rw [← Nat.add_assoc, C_succ, show (N : Int) - d - 1 = N - ((d + 1 : Nat) : Int) by omega,
        show (N : Int) - d + 1 = N - ((d - 1 : Nat) : Int) by omega, ih _ (by omega) (by omega),
        ih _ (by omega) (by omega), ih d (by omega) (by omega)]
      simp
  -- so all columns between are white
  have down (m : Nat) : ∀ i : Int, i = (N : Int) - ((p + 4 + m : Nat) : Int) → -1 ≤ i →
      (∀ s < p, C (N + s) i = false) ∧ ∀ s < p, C (N + s) (i + 1) = false := by
    induction m with
    | zero =>
      intro i hi _
      subst hi
      refine ⟨fun s hs => tri s _ (by omega) (by omega), fun s hs => ?_⟩
      rw [show (N : Int) - ((p + 4 + 0 : Nat) : Int) + 1 = N - ((p + 3 : Nat) : Int) by omega]
      exact tri s _ (by omega) (by omega)
    | succ m ih =>
      intro i hi lo
      obtain ⟨a, b⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨fun s hs => ?_, a⟩
      have u := pure s (i + 1) (by omega) (by omega)
      have next : C (N + s + 1) (i + 1) = false := by
        by_cases l : s + 1 < p
        · exact a (s + 1) l
        · obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = i + 1 := ⟨(i + 1).toNat, by omega⟩
          have r := (rep n 0 (by omega)).2 (by omega)
          rw [hn, a 0 hp] at r
          rw [show N + s + 1 = N + (0 + p) by omega]; exact r
      rw [next, a s hs, b s hs, show i + 1 - 1 = i by omega] at u
      revert u
      cases C (N + s) i <;> decide
  have last := (down (N + 1 - (p + 4)) (-1) (by omega) (by omega)).1 0 hp
  rw [side 0 (by omega)] at last
  cases last

end Ruliology.CellularAutomata.Rule30SwitchLadder
