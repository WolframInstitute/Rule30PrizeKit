module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30: the parity of the black cells of the next row is the parity of the black runs

Read a finite row of Rule 30 as a natural number `y`, bit `i` the cell at position `lo + i`, so
that `y < 2 ^ W` when the row fits in `W` cells. One step of Rule 30, `left xor (center || right)`,
gives the row one cell wider on each side; read from position `lo - 1` it is
`step y = E (2 * y)` with `E r = (r <<< 1) ^^^ (r ||| (r >>> 1))` (`testBit_step`).

* `black_parity_eq_run_parity`: for every `W` and every `y < 2 ^ W`, the number of black cells of
  `step y` and the number of maximal black runs of `y` have the same parity. With `xs n f` the
  exclusive or of `f 0, …, f (n - 1)`:
  `xs (W + 2) (step y).testBit = xs (W + 1) (fun i => y.testBit i && !(left neighbour black))`.
* `black_parity_eq_run_parity_iter`: the same at every time `t` of the orbit of any finite row,
  in particular of the single black cell.

**Method.** `a || b = a ^^ b ^^ (a && b)`, and a run starts at `i` exactly when
`y i ^^ (y i && y (i - 1))`. Summed modulo two, the shifted copies of the row cancel, and both
sides reduce to the parity of the black cells of `y` plus the parity of the adjacent black pairs.
No finite check is used.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30RowRunParity

/-- Exclusive or of `f 0, …, f (n - 1)`. -/
def xs : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xs n f ^^ f n

theorem xs_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) : xs n f = xs n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xs]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem xs_xor (n : Nat) (f g : Nat → Bool) :
    xs n (fun i => f i ^^ g i) = (xs n f ^^ xs n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xs, ih]
    cases xs n f <;> cases xs n g <;> cases f n <;> cases g n <;> rfl

theorem xs_succ_left (n : Nat) (f : Nat → Bool) : xs (n + 1) f = (f 0 ^^ xs n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [xs]
  | succ n ih =>
    rw [xs, ih, xs]
    cases f 0 <;> cases xs n (fun i => f (i + 1)) <;> cases f (n + 1) <;> rfl

theorem xs_tail (n k : Nat) (f : Nat → Bool) (h : ∀ i, n ≤ i → f i = false) :
    xs (n + k) f = xs n f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show n + (k + 1) = (n + k) + 1 by omega, xs, ih, h (n + k) (by omega)]; simp

/-- One step of the right-going driven half with a white driver. -/
def E (r : Nat) : Nat := (r <<< 1) ^^^ (r ||| (r >>> 1))

/-- One step of Rule 30 on a finite row, read from one cell further left. -/
def step (y : Nat) : Nat := E (2 * y)

/-- Cell `j` of a row, with every cell left of the row white. -/
def cellAt (y : Nat) (j : Int) : Bool := if j < 0 then false else y.testBit j.toNat

theorem testBit_two_mul (y i : Nat) : (2 * y).testBit i = (decide (1 ≤ i) && y.testBit (i - 1)) := by
  have e : 2 * y = y <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  rw [e, Nat.testBit_shiftLeft]

/-- `step` is Rule 30: cell `i` of `step y` is `left xor (center || right)` of the cells of `y` at
`i - 2`, `i - 1` and `i`. -/
theorem cellAt_sub (y i k : Nat) :
    cellAt y ((i : Int) - (k : Int)) = (decide (k ≤ i) && y.testBit (i - k)) := by
  unfold cellAt
  by_cases h : k ≤ i
  · have h1 : ¬ ((i : Int) - (k : Int) < 0) := by omega
    have h2 : ((i : Int) - (k : Int)).toNat = i - k := by omega
    simp [h1, h2, h]
  · have h1 : (i : Int) - (k : Int) < 0 := by omega
    simp [h1, h]

theorem testBit_step (y i : Nat) :
    (step y).testBit i =
      (cellAt y ((i : Int) - 2) ^^ (cellAt y ((i : Int) - 1) || cellAt y ((i : Int) - 0))) := by
  rw [show ((2 : Int)) = ((2 : Nat) : Int) by rfl, show ((1 : Int)) = ((1 : Nat) : Int) by rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) by rfl, cellAt_sub, cellAt_sub, cellAt_sub]
  simp only [step, E, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_two_mul]
  rcases i with _ | _ | i
  · simp
  · simp
  · simp [show 1 + (i + 2) = i + 3 by omega, show i + 1 + 1 = i + 2 by omega]

/-- A black run of `y` starts at `i`. -/
def runStart (y i : Nat) : Bool := y.testBit i && !(decide (1 ≤ i) && y.testBit (i - 1))

theorem black_parity_eq_run_parity (W y : Nat) (hy : y < 2 ^ W) :
    xs (W + 2) (fun i => (step y).testBit i) = xs (W + 1) (fun i => runStart y i) := by
  have hz : ∀ i, W ≤ i → y.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi))
  -- the three shifted copies of the row and the adjacent pairs
  let a : Nat → Bool := fun i => decide (2 ≤ i) && y.testBit (i - 2)
  let b : Nat → Bool := fun i => decide (1 ≤ i) && y.testBit (i - 1)
  let c : Nat → Bool := fun i => y.testBit i
  let d : Nat → Bool := fun i => b i && c i
  have hstep : ∀ i, (step y).testBit i = (a i ^^ (b i ^^ (c i ^^ d i))) := by
    intro i
    rw [testBit_step, show ((2 : Int)) = ((2 : Nat) : Int) by rfl,
      show ((1 : Int)) = ((1 : Nat) : Int) by rfl, show ((0 : Int)) = ((0 : Nat) : Int) by rfl,
      cellAt_sub, cellAt_sub, cellAt_sub]
    simp only [a, b, c, d, Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and]
    cases decide (2 ≤ i) && y.testBit (i - 2) <;> cases decide (1 ≤ i) && y.testBit (i - 1) <;>
      cases y.testBit i <;> rfl
  have hrun : ∀ i, runStart y i = (c i ^^ d i) := by
    intro i
    simp only [runStart, c, d, b]
    cases decide (1 ≤ i) && y.testBit (i - 1) <;> cases y.testBit i <;> rfl
  rw [xs_congr _ _ _ (fun i _ => hstep i), xs_congr _ _ _ (fun i _ => hrun i)]
  rw [xs_xor, xs_xor, xs_xor, xs_xor]
  -- the shifted copies `a` and `b` have the same parity
  have hab : xs (W + 2) a = xs (W + 2) b := by
    rw [xs_succ_left]
    have : xs (W + 1) (fun i => a (i + 1)) = xs (W + 1) b := by
      apply xs_congr; intro i _
      simp only [a, b]
      rcases i with _ | i
      · simp
      · simp [show 2 ≤ i + 1 + 1 by omega, show i + 1 + 1 - 2 = i + 1 - 1 by omega]
    rw [this]
    simp only [a, show ¬ 2 ≤ 0 by omega, decide_false, Bool.false_and, Bool.false_xor]
    exact (xs_tail (W + 1) 1 b (fun i hi => by
      simp [b, hz (i - 1) (by omega), show 1 ≤ i by omega])).symm
  have hb : xs (W + 2) b = xs (W + 1) c := by
    rw [xs_succ_left]
    have : xs (W + 1) (fun i => b (i + 1)) = xs (W + 1) c := by
      apply xs_congr; intro i _; simp [b, c]
    rw [this]; simp [b]
  have hc : xs (W + 2) c = xs (W + 1) c := by
    rw [show W + 2 = (W + 1) + 1 by omega]
    exact xs_tail (W + 1) 1 c (fun i hi => hz i (by omega))
  have hd : xs (W + 2) d = xs (W + 1) d := by
    rw [show W + 2 = (W + 1) + 1 by omega]
    exact xs_tail (W + 1) 1 d (fun i hi => by simp [d, c, hz i (by omega)])
  rw [hab, hb, hc, hd]
  cases xs (W + 1) c <;> cases xs (W + 1) d <;> rfl

/-- The orbit of a finite row: `step` applied `t` times. -/
def orbit (y : Nat) : Nat → Nat
  | 0 => y
  | t + 1 => step (orbit y t)

theorem step_lt (W y : Nat) (hy : y < 2 ^ W) : step y < 2 ^ (W + 2) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_step]
  have hz : ∀ j : Int, (W : Int) ≤ j → cellAt y j = false := by
    intro j hj
    simp only [cellAt, show ¬ j < 0 by omega, ite_false]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [hz _ (by omega), hz _ (by omega), hz _ (by omega)]
  rfl

theorem orbit_lt (W y : Nat) (hy : y < 2 ^ W) : ∀ t, orbit y t < 2 ^ (W + 2 * t)
  | 0 => by simpa [orbit] using hy
  | t + 1 => by
    have := step_lt _ _ (orbit_lt W y hy t)
    simpa [orbit, show W + 2 * t + 2 = W + 2 * (t + 1) by omega] using this

/-- At every time of the orbit of a finite row, the black cells of the next row and the black
runs of the current row have the same parity. -/
theorem black_parity_eq_run_parity_iter (W y : Nat) (hy : y < 2 ^ W) (t : Nat) :
    xs (W + 2 * t + 2) (fun i => (orbit y (t + 1)).testBit i) =
      xs (W + 2 * t + 1) (fun i => runStart (orbit y t) i) :=
  black_parity_eq_run_parity (W + 2 * t) (orbit y t) (orbit_lt W y hy t)

/-- The single black cell: row `t` of the classic pattern. -/
theorem seed_parity (t : Nat) :
    xs (2 * t + 3) (fun i => (orbit 1 (t + 1)).testBit i) =
      xs (2 * t + 2) (fun i => runStart (orbit 1 t) i) := by
  have := black_parity_eq_run_parity_iter 1 1 (by decide) t
  rwa [show 1 + 2 * t + 2 = 2 * t + 3 by omega, show 1 + 2 * t + 1 = 2 * t + 2 by omega] at this

end Rule30RowRunParity
end Ruliology.CellularAutomata
