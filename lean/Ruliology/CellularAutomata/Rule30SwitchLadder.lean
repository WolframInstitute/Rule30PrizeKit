module

public import Ruliology.CellularAutomata.Rule30Rule210Clock
public import Ruliology.CellularAutomata.Rule30RunBoundarySources
public import Ruliology.CellularAutomata.Rule30GateClocks

/-!
# The switch ladder: Rule 30 as Rules 90 and 150 with its own pattern as the switch

Beside a black right neighbour Rule 30 acts as Rule 90, beside a white one as Rule 150
(`Rule30RunBoundarySources.rule90_source_identity`). So Rule 30 is the machine
`left xor right xor (m and cell)` whose switch `m` is "right neighbour white" in its own pattern.
In the switch ladder every rung reads its switches from the rung below: `ladder 0` is Rule 90 from
one black cell, and `ladder (k + 1)` reads the right neighbours in the pattern of `ladder k`.

* `ladder_eq_cell`: rung `k` is Rule 30 through tick `k`.
* `one_law`, `one_centre`: the exact picture of rung 1; its centre is white from tick 2 on.
* `two_side`: in rung 2 the column at `-1` is black from tick `2 ^ k` to `2 ^ (k + 1) - 2`, `k ≥ 1`.
* `two_block`: **in rung 2 every period `p` of the centre breaks inside the single block of ticks
  from `N = 2 ^ (k + 1)` to `2 N`, as soon as `(p + 1) (p + 2) < N`.** So on a block of length `N`
  the centre has no period up to about the square root of `N`.
* `two_not_periodic`: hence the centre of rung 2 is not eventually periodic.
* `edge_white`: **on every rung `j ≥ 1`, at tick `2 ^ k`, each cell at a distance `d ≥ 1` from the
  right end with `(d + 1) ^ j < 2 ^ (j + k)` is white**, about `2 * 2 ^ (k / j)` cells.
  `rung_edge` is the sharper recursive form.

The proof for rung 2. Rung 1 is symmetric about `0` and a switch reads the cell to the right, so
the switches of rung 2 are symmetric about `-1`. At a power of two a row of rung 2 is its two end
cells plus a part that is symmetric about `-1`, and this keeps the column at `-1` black. If the
centre repeats too, two neighbouring columns repeat, and the columns to the right follow. The
white cells at the right end then make all these columns white, but the column at `-1` is black.

This needs about `2 p` white cells at the right end. The cell at a fixed distance `d` from the
right end, as a function of the tick, has an identically white difference of some order (`Vanish` of
`Rule30DifferenceOrder`). On rung 0 the order grows like `d / 2`, and by the exact picture the same
holds on rung 1. A step of a higher rung multiplies by a switch from the rung below, so its order is
at most a sum of orders from below (`rung_order`), and on rung `j` it is at most `((d + 1) / 2) ^ j + 1`
(`order_le`). If the order is at most `2 ^ k`, the cell has period `2 ^ k` and is white at tick
`2 ^ k`, as it is at tick 0.

Limits. Agreement through tick `k` says nothing about later ticks, and nothing here applies to
Rule 30 itself. For the rungs from 3 on nothing is proved about the centre.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SwitchLadder
open Rule30Jen (rule cell EventuallyPeriodic)
open Rule30Rule210Clock (run90 run90_succ run90_add run90_pow2)
open Rule30RunBoundarySources (rule90_source_identity)
open Rule30DifferenceOrder (dif difs difs_succ' difs_two_pow Vanish)
open Rule30GateClocks (vanish_xor vanish_const vanish_comp)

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

/-- **Rung `k` is Rule 30 through tick `k`.** -/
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
      rw [run, next, a, ih t (by omega), cell, rule90_source_identity, Bool.and_comm (cell t i)]

theorem run_outside (m : Nat → Int → Bool) (t : Nat) :
    ∀ i : Int, i < -(t : Int) ∨ (t : Int) < i → run m t i = false := by
  induction t with
  | zero => intro i h; simp only [run]; exact decide_eq_false (by omega)
  | succ t ih =>
    intro i h
    rw [run, next, ih (i - 1) (by omega), ih (i + 1) (by omega), ih i (by omega)]; simp

/-- Rung 0, a short name for the proofs. -/
abbrev A := ladder 0
/-- Rung 1, a short name for the proofs. -/
abbrev B := ladder 1
/-- Rung 2, a short name for the proofs. -/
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
theorem zero_eq (t : Nat) : ∀ i : Int, ladder 0 t i = run90 (fun j => decide (j = 0)) t i := by
  induction t with
  | zero => intro i; exact zero_row 0 i
  | succ t ih => intro i; rw [run90_succ, ← ih, ← ih]; exact A_succ t i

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

/-- **The exact picture of rung 1**: Rule 90 at the even ticks, and at an odd tick the sum of the
Rule 90 rows of this tick and the one before. -/
theorem one_law (n : Nat) : (∀ i, ladder 1 (2 * n) i = ladder 0 (2 * n) i) ∧
    ∀ i, ladder 1 (2 * n + 1) i = xor (ladder 0 (2 * n + 1) i) (ladder 0 (2 * n) i) :=
  B_law n

theorem B_symm (t : Nat) (i : Int) : B t (-i) = B t i := by
  obtain ⟨n, h | h⟩ : ∃ n, t = 2 * n ∨ t = 2 * n + 1 := ⟨t / 2, by omega⟩ <;> subst h
  · rw [(B_law n).1, (B_law n).1, A_symm]
  · rw [(B_law n).2, (B_law n).2, A_symm, A_symm]

theorem A_centre (t : Nat) (h : 1 ≤ t) : A t 0 = false := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [A_succ, show (0 : Int) - 1 = -(0 + 1) by omega, A_symm]; simp

theorem B_centre (t : Nat) (h : 2 ≤ t) : B t 0 = false := by
  obtain ⟨n, e | e⟩ : ∃ n, t = 2 * n ∨ t = 2 * n + 1 := ⟨t / 2, by omega⟩ <;> subst e
  · rw [(B_law n).1, A_centre _ (by omega)]
  · rw [(B_law n).2, A_centre _ (by omega), A_centre _ (by omega)]; rfl

/-- The centre of rung 1 is white from tick 2 on. -/
theorem one_centre (t : Nat) (h : 2 ≤ t) : ladder 1 t 0 = false := B_centre t h

/-! ### Copies at powers of two -/

/-- Rule 90 from any row: `2 ^ n` ticks later there are two copies of every later row. -/
theorem run90_copy (x : Int → Bool) (n s : Nat) (i : Int) :
    run90 x (2 ^ n + s) i = xor (run90 x s (i - 2 ^ n)) (run90 x s (i + 2 ^ n)) := by
  rw [Nat.add_comm, ← run90_add, run90_pow2]

theorem A_copy (k s : Nat) (i : Int) :
    A (2 ^ k + s) i = xor (A s (i - (2 ^ k : Nat))) (A s (i + (2 ^ k : Nat))) := by
  rw [A, zero_eq, zero_eq, zero_eq, run90_copy, Int.natCast_pow]; rfl

theorem B_copy (k s : Nat) (i : Int) :
    B (2 ^ (k + 1) + s) i = xor (B s (i - (2 ^ (k + 1) : Nat))) (B s (i + (2 ^ (k + 1) : Nat))) := by
  have copy := A_copy (k + 1)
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
      show (-1 : Int) + 1 = 0 by omega, B_centre _ (by omega)]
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

theorem C_side (k s : Nat) (hs : s + 2 ≤ 2 ^ (k + 1)) : C (2 ^ (k + 1) + s) (-1) = true := by
  obtain ⟨P, h⟩ := split k
  rw [C_copy k h s (by omega), part_side (by omega) h.2.1 h.2.2, C, outside 2 s _ (by omega),
    outside 2 s _ (by omega)]; rfl

/-- **In rung 2 the column at `-1` is black from tick `N = 2 ^ (k + 1)` to `2 N - 2`.** -/
theorem two_side (k s : Nat) (hs : s + 2 ≤ 2 ^ (k + 1)) :
    ladder 2 (2 ^ (k + 1) + s) (-1) = true := C_side k s hs

/-! ### The cells near the right end, as functions of the tick -/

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

/-! ### Difference orders -/

theorem vanish_of_dif {k : Nat} {g : Nat → Bool} (h : Vanish k (dif g)) : Vanish (k + 1) g := by
  intro t; rw [difs_succ']; exact h t

theorem vanish_white (k : Nat) : Vanish k (fun _ => false) := by
  have h : Vanish 0 (fun _ => false) := fun _ => rfl
  exact h.mono (Nat.zero_le k)

/-- The orders of a product add up. -/
theorem vanish_and (n : Nat) : ∀ (a b : Nat) (f g : Nat → Bool), a + b = n → Vanish (a + 1) f →
    Vanish (b + 1) g → Vanish (n + 1) (fun t => f t && g t) := by
  induction n with
  | zero =>
    intro a b f g h hf hg
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    intro t
    have x := hf t
    have y := hg t
    simp only [difs, dif] at x y ⊢
    revert x y
    cases f (t + 1) <;> cases f t <;> cases g (t + 1) <;> cases g t <;> decide
  | succ n ih =>
    intro a b f g h hf hg
    have low : ∀ (a b : Nat) (f g : Nat → Bool), a + b = n + 1 → Vanish a f → Vanish (b + 1) g →
        Vanish (n + 1) (fun t => f t && g t) := by
      intro a b f g h hf hg
      rcases a with _ | a
      · have e : (fun t => f t && g t) = fun _ => false := by
          funext t; have := hf t; simp only [difs] at this; rw [this]; rfl
        rw [e]; exact vanish_white _
      · exact ih a b f g (by omega) hf hg
    have df : Vanish a (dif f) := fun t => by rw [← difs_succ']; exact hf t
    have dg : Vanish b (dif g) := fun t => by rw [← difs_succ']; exact hg t
    have swap : (fun t => f t && dif g t) = fun t => dif g t && f t := by
      funext t; exact Bool.and_comm _ _
    have e : dif (fun t => f t && g t) = fun t => xor (dif f t && g t)
        (xor (f t && dif g t) (dif f t && dif g t)) := by
      funext t; simp only [dif]
      cases f (t + 1) <;> cases f t <;> cases g (t + 1) <;> cases g t <;> rfl
    refine vanish_of_dif ?_
    rw [e]
    refine vanish_xor (low a b _ _ h df hg) (vanish_xor ?_ (low a b _ _ h df dg.succ))
    rw [swap]; exact low b a _ _ (by omega) dg hf

theorem vanish_odd : Vanish 2 (fun t => decide (t % 2 = 1)) := by
  intro t
  simp only [difs, dif]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [decide_eq_true (show (t + 1) % 2 = 1 by omega), decide_eq_false (show ¬ t % 2 = 1 by omega),
      decide_eq_false (show ¬ (t + 1 + 1) % 2 = 1 by omega)]; rfl
  · rw [decide_eq_false (show ¬ (t + 1) % 2 = 1 by omega), decide_eq_true h,
      decide_eq_true (show (t + 1 + 1) % 2 = 1 by omega)]; rfl

theorem depth_white {k e : Nat} (h : e < 2) (n : Nat) : Vanish n (depth k e) := by
  rw [show depth k e = fun _ => false from funext fun t => depth_out k e t h]; exact vanish_white n

theorem dif_of_step {g f : Nat → Bool} (h : ∀ t, g (t + 1) = xor (g t) (f t)) : dif g = f := by
  funext t; rw [dif, h]; cases g t <;> cases f t <;> rfl

theorem zero_order (e : Nat) : Vanish (e / 2) (depth 0 e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases c : e < 2
    · exact depth_white c _
    · obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
      rw [show (d + 2) / 2 = d / 2 + 1 by omega]
      refine vanish_of_dif ?_
      rw [dif_of_step (depth_zero_step d)]; exact ih d (by omega)

/-- `one_law` along the right end. -/
theorem depth_one (e t : Nat) : depth 1 (e + 1) t = xor (depth 0 (e + 1) t)
    (decide (t % 2 = 1) && (decide (e % 4 = 2) && depth 0 e t)) := by
  unfold depth
  obtain ⟨n, h | h⟩ : ∃ n, t = 2 * n ∨ t = 2 * n + 1 := ⟨t / 2, by omega⟩ <;> subst h
  · rw [(one_law n).1, decide_eq_false (show ¬ 2 * n % 2 = 1 by omega)]; simp
  · rw [(one_law n).2, decide_eq_true (show (2 * n + 1) % 2 = 1 by omega), Bool.true_and]
    congr 1
    have a := A_succ (2 * n) (((2 * n + 1 : Nat) : Int) + 2 - (e : Int))
    rw [show ((2 * n + 1 : Nat) : Int) + 2 - (e : Int) - 1 =
      ((2 * n + 1 : Nat) : Int) + 2 - ((e + 1 : Nat) : Int) by omega] at a
    change ladder 0 (2 * n + 1) _ = _ at a
    by_cases c : e % 4 = 2
    · rw [a, A_even_off n (((2 * n + 1 : Nat) : Int) + 2 - (e : Int) + 1) (by omega),
        decide_eq_true c]; simp
    · rw [decide_eq_false c]
      exact A_even_off n _ (by omega)

theorem one_order (e : Nat) : Vanish ((e + 1) / 2) (depth 1 e) := by
  rcases e with _ | e
  · exact depth_white (by omega) _
  · rw [show depth 1 (e + 1) = _ from funext (depth_one e)]
    refine vanish_xor ((zero_order (e + 1)).mono (by omega)) ?_
    by_cases c : e % 4 = 2
    · rw [decide_eq_true c]
      simp only [Bool.true_and]
      have h := zero_order e
      rw [show e / 2 = e / 2 - 1 + 1 by omega] at h
      exact (vanish_and _ 1 (e / 2 - 1) _ _ rfl vanish_odd h).mono (by omega)
    · rw [decide_eq_false c]
      simp only [Bool.false_and, Bool.and_false]
      exact vanish_white _

/-- A bound for the difference order of the cell at distance `d` from the right end of rung `j + 1`:
on a higher rung it is a sum of the bounds one rung below. -/
def order : Nat → Nat → Nat
  | 0, d => (d + 3) / 2
  | _ + 1, 0 => 1
  | _ + 1, 1 => 2
  | j + 1, d + 2 => order j d + order (j + 1) (d + 1)

theorem order_pos (j d : Nat) : 1 ≤ order j d := by
  induction j, d using order.induct with
  | case1 d => simp only [order]; omega
  | case2 => simp only [order]; omega
  | case3 => simp only [order]; omega
  | case4 j d _ ih => simp only [order]; omega

theorem order_mono (j d : Nat) : order j d ≤ order j (d + 1) := by
  rcases j with _ | j
  · simp only [order]; omega
  · rcases d with _ | d
    · simp only [order]; omega
    · simp only [order]; omega

/-- **On every rung from 1 on, the cell at a fixed distance from the right end has a difference of
order `order j d` that is identically white.** -/
theorem rung_order (j d : Nat) : Vanish (order j d) (depth (j + 1) (d + 2)) := by
  induction j generalizing d with
  | zero => simp only [order]; exact one_order (d + 2)
  | succ j ihj =>
    induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases d with _ | _ | d
      · refine vanish_of_dif (k := 0) ?_
        rw [dif_of_step (depth_succ_step (j + 1) 0)]
        intro t; simp [difs, depth_out]
      · refine vanish_of_dif (k := 1) ?_
        rw [dif_of_step (depth_succ_step (j + 1) 1)]
        simp only [depth_out _ 1 _ (by omega), Bool.not_false, Bool.true_and, Bool.false_xor]
        exact ih 0 (by omega)
      · have a := order_pos j d
        have b := order_pos (j + 1) (d + 1)
        have low : order (j + 1) d ≤ order (j + 1) (d + 1) := order_mono _ _
        show Vanish (order j d + order (j + 1) (d + 1)) (depth (j + 1 + 1) (d + 2 + 2))
        rw [show order j d + order (j + 1) (d + 1) = order j d + order (j + 1) (d + 1) - 1 + 1 by omega]
        refine vanish_of_dif ?_
        rw [dif_of_step (depth_succ_step (j + 1) (d + 2))]
        refine vanish_xor ((ih d (by omega)).mono (by omega)) ?_
        have sw := ihj d
        rw [show order j d = order j d - 1 + 1 by omega] at sw
        have cl := ih (d + 1) (by omega)
        rw [show order (j + 1) (d + 1) = order (j + 1) (d + 1) - 1 + 1 by omega] at cl
        exact (vanish_and _ _ _ _ _ rfl (vanish_comp (fun b => !b) sw) cl).mono (by omega)

/-- **White cells inside the right end, on every rung.** At tick `2 ^ k` the cell at distance
`d ≥ 1` from the right end of rung `j + 1` is white as soon as `order j d ≤ 2 ^ k`. -/
theorem rung_edge (j k d : Nat) (pos : 0 < d) (h : order j d ≤ 2 ^ k) :
    ladder (j + 1) (2 ^ k) (((2 ^ k : Nat) : Int) - d) = false := by
  have v := (rung_order j d).mono h 0
  rw [difs_two_pow] at v
  unfold depth at v
  simp only at v
  rw [zero_row, decide_eq_false (by omega), Bool.xor_false, Nat.zero_add] at v
  rwa [show ((2 ^ k : Nat) : Int) + 2 - ((d + 2 : Nat) : Int) = ((2 ^ k : Nat) : Int) - d by omega] at v

theorem pow_add_le (x y n : Nat) : x ^ (n + 1) + y ^ (n + 1) ≤ (x + y) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := Nat.mul_le_mul_right (x + y) ih
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at a
    rw [Nat.pow_succ x (n + 1), Nat.pow_succ y (n + 1), Nat.pow_succ (x + y) (n + 1)]
    omega

theorem pow_step (i d : Nat) (hd : 2 ≤ d) :
    2 * (d - 1) ^ (i + 2) + d ^ (i + 3) + 2 ^ (i + 3) ≤ (d + 1) ^ (i + 3) := by
  have grow : d ^ (i + 2) + 2 * d ^ (i + 1) ≤ (d + 1) ^ (i + 2) := by
    have m : d ^ i ≤ (d + 1) ^ i := Nat.pow_le_pow_left (by omega) i
    calc d ^ (i + 2) + 2 * d ^ (i + 1) = d ^ i * (d * d + 2 * d) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm 2]
      _ ≤ (d + 1) ^ i * ((d + 1) * (d + 1)) :=
          Nat.mul_le_mul m (by rw [Nat.mul_add, Nat.add_mul]; omega)
      _ = (d + 1) ^ (i + 2) := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
  have a : (d - 1) ^ (i + 2) ≤ d ^ (i + 2) := Nat.pow_le_pow_left (by omega) _
  have b : 2 ^ (i + 2) ≤ d ^ (i + 2) := Nat.pow_le_pow_left hd _
  have c : d ^ (i + 3) + 2 * d ^ (i + 2) ≤ (d + 1) ^ (i + 2) * d := by
    have c := Nat.mul_le_mul_right d grow
    rw [Nat.add_mul, Nat.mul_assoc] at c
    exact c
  have e : (d - 1) ^ (i + 2) + 2 ^ (i + 2) ≤ (d - 1 + 2) ^ (i + 2) := pow_add_le (d - 1) 2 (i + 1)
  rw [show d - 1 + 2 = d + 1 by omega] at e
  rw [Nat.pow_succ (d + 1) (i + 2), Nat.mul_add, Nat.mul_one, Nat.pow_succ 2 (i + 2)]
  omega

/-- The bound in closed form: on rung `j` it grows like `(d / 2) ^ j`. -/
theorem order_le (j d : Nat) : 2 ^ (j + 1) * (order j d - 1) ≤ (d + 1) ^ (j + 1) := by
  rcases j with _ | j
  · rw [Nat.zero_add, Nat.pow_one, Nat.pow_one]; simp only [order]; omega
  · induction j generalizing d with
    | zero =>
      have sq : ∀ d, order 1 d = (d + 1) * (d + 1) / 4 + 1 := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          rcases d with _ | _ | d
          · rfl
          · rfl
          · simp only [order]
            rw [ih (d + 1) (by omega)]
            obtain ⟨a, h | h⟩ : ∃ a, d = 2 * a ∨ d = 2 * a + 1 := ⟨d / 2, by omega⟩ <;> subst h
            · rw [show (2 * a + 1 + 1) * (2 * a + 1 + 1) = 4 * (a * a) + 8 * a + 4 by
                  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm a 2 a]; omega,
                show (2 * a + 2 + 1) * (2 * a + 2 + 1) = 4 * (a * a) + 12 * a + 9 by
                  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm a 2 a]; omega]
              omega
            · rw [show (2 * a + 1 + 1 + 1) * (2 * a + 1 + 1 + 1) = 4 * (a * a) + 12 * a + 9 by
                  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm a 2 a]; omega,
                show (2 * a + 1 + 2 + 1) * (2 * a + 1 + 2 + 1) = 4 * (a * a) + 16 * a + 16 by
                  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm a 2 a]; omega]
              omega
      show 2 ^ 2 * (order 1 d - 1) ≤ (d + 1) ^ 2
      rw [sq, show (d + 1) ^ 2 = (d + 1) * (d + 1) by rw [Nat.pow_succ, Nat.pow_one]]
      omega
    | succ j ihj =>
      induction d with
      | zero => simp [order]
      | succ d ihd =>
        rcases d with _ | d
        · simp [order]
        · have a := ihj d
          have b := order_pos (j + 1) d
          have c := order_pos (j + 1 + 1) (d + 1)
          have p := pow_step j (d + 2) (by omega)
          rw [show d + 2 - 1 = d + 1 by omega] at p
          simp only [order]
          rw [show order (j + 1) d + order (j + 1 + 1) (d + 1) - 1 =
            (order (j + 1) d - 1) + (order (j + 1 + 1) (d + 1) - 1) + 1 by omega, Nat.mul_add, Nat.mul_add,
            Nat.mul_one]
          have a' : 2 ^ (j + 1 + 1 + 1) * (order (j + 1) d - 1) ≤ 2 * (d + 1) ^ (j + 1 + 1) := by
            rw [Nat.pow_succ 2 (j + 1 + 1), Nat.mul_comm _ 2, Nat.mul_assoc]
            exact Nat.mul_le_mul_left 2 a
          exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add a' ihd) _) p

/-- **The white edge in closed form, on every rung `j ≥ 1`**: at tick `2 ^ k` every cell at a
distance `d ≥ 1` from the right end with `(d + 1) ^ j < 2 ^ (j + k)` is white, that is, about
`2 * 2 ^ (k / j)` cells. -/
theorem edge_white (j k d : Nat) (hj : 1 ≤ j) (pos : 0 < d) (h : (d + 1) ^ j < 2 ^ (j + k)) :
    ladder j (2 ^ k) (((2 ^ k : Nat) : Int) - d) = false := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine rung_edge j k d pos ?_
  have a := Nat.lt_of_le_of_lt (order_le j d) h
  rw [Nat.pow_add 2 (j + 1) k] at a
  have b := Nat.lt_of_mul_lt_mul_left a
  omega

/-! ### The theorem -/

/-- A period `p` of the centre of rung 2 breaks inside the block from `N = 2 ^ (k + 1)` to `2 N` if
the `2 p + 2` cells inside the right end are white at tick `N`. -/
theorem block_of_edge (p k : Nat) (hp : 1 ≤ p) (big : p + 2 < 2 ^ (k + 1))
    (edge : ∀ d, 0 < d → d ≤ 2 * p + 2 →
      ladder 2 (2 ^ (k + 1)) (((2 ^ (k + 1) : Nat) : Int) - d) = false) :
    ∃ t, 2 ^ (k + 1) ≤ t ∧ t + p + 2 < 2 ^ (k + 2) ∧ ladder 2 (t + p) 0 ≠ ladder 2 t 0 := by
  apply Classical.byContradiction
  intro none
  have per (t : Nat) (a : 2 ^ (k + 1) ≤ t) (b : t + p + 2 < 2 ^ (k + 2)) : C (t + p) 0 = C t 0 :=
    Classical.byContradiction fun c => none ⟨t, a, b, c⟩
  have cone := B_cone k
  have side := C_side k
  have edge (d : Nat) (a : 0 < d) (b : d ≤ 2 * p + 2) :
      C (2 ^ (k + 1)) (((2 ^ (k + 1) : Nat) : Int) - d) = false := edge d a b
  rw [Nat.pow_succ 2 (k + 1)] at per
  generalize 2 ^ (k + 1) = N at big cone side edge per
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
      · have := per (N + s) (by omega) (by omega)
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
  have tri (s : Nat) : ∀ d : Nat, s < d → d + s ≤ 2 * p + 2 → C (N + s) ((N : Int) - d) = false := by
    induction s with
    | zero => intro d a b; exact edge d (by omega) (by omega)
    | succ s ih =>
      intro d a b
      rw [← Nat.add_assoc, C_succ, show (N : Int) - d - 1 = N - ((d + 1 : Nat) : Int) by omega,
        show (N : Int) - d + 1 = N - ((d - 1 : Nat) : Int) by omega, ih _ (by omega) (by omega),
        ih _ (by omega) (by omega), ih d (by omega) (by omega)]
      simp
  -- so all columns between are white
  have down (m : Nat) : ∀ i : Int, i = (N : Int) - ((p + 3 + m : Nat) : Int) → -1 ≤ i →
      (∀ s < p, C (N + s) i = false) ∧ ∀ s < p, C (N + s) (i + 1) = false := by
    induction m with
    | zero =>
      intro i hi _
      subst hi
      refine ⟨fun s hs => tri s _ (by omega) (by omega), fun s hs => ?_⟩
      rw [show (N : Int) - ((p + 3 + 0 : Nat) : Int) + 1 = N - ((p + 2 : Nat) : Int) by omega]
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
  have last := (down (N + 1 - (p + 3)) (-1) (by omega) (by omega)).1 0 hp
  rw [side 0 (by omega)] at last
  cases last

/-- **Every period of the centre of rung 2 breaks inside one block.** For `p ≥ 1` and a block from
`N = 2 ^ (k + 1)` to `2 N` with `(p + 1) (p + 2) < N`, two ticks of the block at distance `p` have
different colours at the centre. -/
theorem two_block (p k : Nat) (hp : 1 ≤ p) (h : (p + 1) * (p + 2) < 2 ^ (k + 1)) :
    ∃ t, 2 ^ (k + 1) ≤ t ∧ t + p + 2 < 2 ^ (k + 2) ∧ ladder 2 (t + p) 0 ≠ ladder 2 t 0 := by
  have big : p + 2 ≤ (p + 1) * (p + 2) := Nat.le_mul_of_pos_left _ (by omega)
  refine block_of_edge p k hp (by omega) fun d a b => edge_white 2 (k + 1) d (by omega) a ?_
  rw [Nat.pow_add 2 2 (k + 1), Nat.pow_succ (d + 1) 1, Nat.pow_one]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul (show d + 1 ≤ 2 * p + 3 by omega)
    (show d + 1 ≤ 2 * p + 3 by omega)) ?_
  have x : (2 * p + 3) * (2 * p + 3) = 4 * (p * p) + 12 * p + 9 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm p 2 p]; omega
  have y : (p + 1) * (p + 2) = p * p + 3 * p + 2 := by rw [Nat.mul_add, Nat.add_mul]; omega
  omega

/-- **The centre of rung 2 is not eventually periodic.** -/
theorem two_not_periodic : ¬ EventuallyPeriodic (fun t => ladder 2 t 0) := by
  rintro ⟨T, p, hp, per⟩
  have a : T < 2 ^ T := Nat.lt_two_pow_self
  have b : p + 2 < 2 ^ (p + 2) := Nat.lt_two_pow_self
  have c : 2 ^ (T + 2 * p + 3 + 1) = 2 ^ T * (2 ^ (p + 2) * 2 ^ (p + 2)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have d : (p + 1) * (p + 2) < 2 ^ (p + 2) * 2 ^ (p + 2) :=
    Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  have e : 2 ^ (p + 2) * 2 ^ (p + 2) ≤ 2 ^ T * (2 ^ (p + 2) * 2 ^ (p + 2)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have f : 2 ^ T ≤ 2 ^ T * (2 ^ (p + 2) * 2 ^ (p + 2)) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨t, lo, _, ne⟩ := two_block p (T + 2 * p + 3) hp (by omega)
  exact ne (per t (by omega))

end Ruliology.CellularAutomata.Rule30SwitchLadder
