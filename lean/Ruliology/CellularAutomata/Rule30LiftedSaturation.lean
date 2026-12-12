module

public import Ruliology.CellularAutomata.Rule30FiniteDiagonals

/-!
# Rule 30 on Boolean functions: the seed `abcd1e1` never computes `¬a`

Castronuovo, Dennunzio and Margara (*Computing functions through the orbits of dynamical systems:
the case of cellular automata*, arXiv:2610.34096) lift a cellular automaton to cells that hold
Boolean functions. A seed is a finite configuration of variables and the constants `0`, `1` on a
white background; the local rule acts pointwise, so every cell of the space-time diagram holds a
Boolean function of the variables. A seed is *complete* if every Boolean function of its variables
appears somewhere in the diagram (their Definition 2.13). For the five-variable seed
`a b c d 1 e 1` under rule 30 their count of distinct functions stops at
`1677721600 = (25/64) 2^32`, and they ask (Question 5.5) whether this saturation is permanent or
only a long transient.

It is permanent. Write a point of `{0,1}^5` as `abcde`, with index `u = a + 2b + 4c + 8d + 16e`.

* `lifted_mem`: **every function in the diagram restricts, on the eight points
  `00001, 11011, 00010, 00000, 11000, 01100, 00100, 10100`, to one of 100 of the 256 patterns**
  (`Qmask`, `card_Q`; by `Qmask_eq_image` the 100 patterns are exactly the image of the map `win`
  below).
* `lifted_ne_not_a`, `lifted_ne_not_b`, `not_complete`: so no cell ever holds `¬a` or `¬b`, and the
  seed is not complete.

The other 24 points are free. An exhaustive computation outside Lean (the paper's count, rerun with
a bitmap of all `2^32` functions to `t = 750000`) finds all `100 · 2^24` combinations, the last at
`t = 266753`. By `lifted_mem` nothing else ever appears: the set of functions in the diagram is
exactly the product of the 100 patterns with `{0,1}^24`, the paper's `1677721600`. This also answers
the general half of the question: the eight points give a space-time restriction that rules out
completeness of a simple seed although rule 30 with constants is functionally complete and the
evaluations never merge.

**Proof.** Read each row leftward from the right edge as a number (`row`, `evol_row`). Rule 30 then
acts as `Φ(x) = x ⊕ (2x ∨ 4x)` (`Phi`, the kit's `Rule30Equivalents.TFunction.Phi`), and the
evaluation `u` of the seed starts at `X u = 5 + 2e + 8d + 16c + 32b + 64a`.

1. *Appending a cell* (`orbit_append_white`, `orbit_append_black`, `testBit_orbit_of_appends`). Let
   `y` be odd. Append a black cell right of its right edge, and give the old edge cell the color
   opposite to its left neighbor (`Appends z y`). Then for all time only the two edge diagonals
   change: below them the orbit of `z` is the orbit of `y`, one cell deeper. The equivalents
   library has the first step and the iterate in terms of the black wall
   (`Rule30Equivalents.AutomatonGroup.Phi_two_mul_add_one`, `FrozenBoundary.iterate_Phi_odd`), and
   the analogue for frozen boundaries (`FrozenBoundaryCore.iterate_two_mul_add_one`).
2. *Shifting time*: `Φ(1) = 7`, `Φ(7) = 25`, `Φ(25) = 111` (`orbit_7`, `orbit_25`, `orbit_111`).
3. Chains of the two (`pat_eq`) put the eight points on the diagram of the single black cell. With
   `c(j, s)` its cell at depth `j` and time `s`, at depth `k ≥ 7` and time `t` they read
   `c(k, t+1), c(k, t+3), c(k-1, t+1), c(k-2, t), c(k-2, t+2), c(k-3, t+1), c(k-4, t), c(k-6, t)`.
4. These eight cells are functions of the seven cells `c(k, t), …, c(k-6, t)` (`win`), and the 128
   choices give 100 patterns (`win_mem`, `window`). This holds for every configuration with a right
   edge, not only for the single black cell.
5. Depths `k < 7` repeat with period `64` (`Rule30FiniteDiagonals.Rd_periodic`), so a finite check
   covers them (`pat_low_check`).

`pat_mem` combines the steps and `lifted_mem` translates back to the evolution.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30LiftedSaturation

open Rule30Jen Rule30Realization Rule30FiniteDiagonals

/-! ## The step in the frame of the right edge -/

/-- Rule 30 on a finite configuration, read leftward from its right edge:
`Φ(x) = x ⊕ (2x ∨ 4x)` (the kit's `Rule30Equivalents.TFunction.Phi`). -/
def Phi (x : Nat) : Nat := x ^^^ ((x <<< 1) ||| (x <<< 2))

/-- `orbit a t = Φ^t(a)`. -/
def orbit (a : Nat) : Nat → Nat
  | 0 => a
  | t + 1 => Phi (orbit a t)

theorem orbit_succ (a t : Nat) : orbit a (t + 1) = Phi (orbit a t) := rfl

theorem orbit_Phi (a : Nat) : ∀ t, orbit (Phi a) t = orbit a (t + 1)
  | 0 => rfl
  | t + 1 => by
    show Phi (orbit (Phi a) t) = Phi (orbit a (t + 1))
    rw [orbit_Phi a t]

-- The three bit lemmas avoid the default simp set, so that they elaborate the same way with and
-- without Mathlib (the prize verifier's copy of this file imports `Rule30PrizeKit`).
theorem testBit_Phi_zero (x : Nat) : (Phi x).testBit 0 = x.testBit 0 := by
  rw [Phi, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  cases x.testBit 0 <;> rfl

theorem testBit_Phi_one (x : Nat) : (Phi x).testBit 1 = xor (x.testBit 1) (x.testBit 0) := by
  rw [Phi, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  cases x.testBit 1 <;> cases x.testBit 0 <;> rfl

theorem testBit_Phi_add_two (x j : Nat) :
    (Phi x).testBit (j + 2) = xor (x.testBit (j + 2)) (x.testBit (j + 1) || x.testBit j) := by
  rw [Phi, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  rfl

theorem testBit_Phi_two (x : Nat) :
    (Phi x).testBit 2 = xor (x.testBit 2) (x.testBit 1 || x.testBit 0) :=
  testBit_Phi_add_two x 0

/-! ## The dictionary with the evolution

`row a` has the bits `0, 1, 2, …` of `a` at the positions `0, -1, -2, …` and is white right of `0`
(the kit's `Rule30Equivalents.TFunction.row`). `evol_row` is `TFunction.testBit_orbit`, proved here
again because the core library does not import the equivalents library. -/

/-- The finite configuration whose cells at the positions `0, -1, -2, …` are the bits of `a`. -/
def row (a : Nat) (p : Int) : Bool := if p ≤ 0 then a.testBit (-p).toNat else false

theorem row_white (a : Nat) : ∀ p : Int, (0 : Int) < p → row a p = false := by
  intro p hp
  simp only [row]
  rw [ite_eq_right (by omega)]

theorem row_neg (a j : Nat) : row a (-(j : Int)) = a.testBit j := by
  unfold row
  rw [ite_eq_left (show -(j : Int) ≤ 0 by omega), show (-(-(j : Int))).toNat = j by omega]

/-- The right diagonals of `row a` are the bits of `Φ^t(a)`. -/
theorem Rd_row (a : Nat) : ∀ t j, Rd (row a) 0 j t = (orbit a t).testBit j
  | 0, j => by
    show row a ((0 : Int) + ((0 : Nat) : Int) - (j : Int)) = a.testBit j
    rw [show (0 : Int) + ((0 : Nat) : Int) - (j : Int) = -(j : Int) by omega, row_neg]
  | t + 1, 0 => by
    rw [Rd_zero_succ (row_white a) t, Rd_row a t 0, orbit_succ, testBit_Phi_zero]
  | t + 1, 1 => by
    rw [Rd_one_succ (row_white a) t, Rd_row a t 1, Rd_row a t 0, orbit_succ, testBit_Phi_one]
  | t + 1, j + 2 => by
    rw [Rd_step, Rd_row a t (j + 2), Rd_row a t (j + 1), Rd_row a t j, orbit_succ,
      testBit_Phi_add_two]

/-- **Row `t` of the evolution of `row a`, read leftward from position `t`, is `Φ^t(a)`.** -/
theorem evol_row (a t i : Nat) : evol (row a) t ((t : Int) - i) = (orbit a t).testBit i := by
  rw [← Rd_row a t i]
  exact evol_congr (by omega)

theorem evol_row_white (a t : Nat) (p : Int) (hp : (t : Int) < p) : evol (row a) t p = false :=
  evol_eq_false_of_gt (row_white a) t p (by omega)

/-- Every bit of `Φ^t(a)` up to bit `6` repeats with period `64` in `t`. -/
theorem testBit_orbit_add_64 (a k t : Nat) (hk : k ≤ 6) :
    (orbit a (t + 64)).testBit k = (orbit a t).testBit k := by
  rw [← Rd_row, ← Rd_row]
  have h64 : t + 64 = t + 2 ^ (6 - k) * 2 ^ k := by
    rw [← Nat.pow_add, show 6 - k + k = 6 by omega]
  rw [h64]
  exact Rd_periodic_mul (row_white a) k (2 ^ (6 - k)) t

theorem testBit_orbit_mod_64 (a k t : Nat) (hk : k ≤ 6) :
    (orbit a t).testBit k = (orbit a (t % 64)).testBit k := by
  have h : ∀ n s, (orbit a (s + 64 * n)).testBit k = (orbit a s).testBit k := by
    intro n s
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show s + 64 * (n + 1) = (s + 64 * n) + 64 by omega, testBit_orbit_add_64 a k _ hk, ih]
  have e := h (t / 64) (t % 64)
  rw [Nat.mod_add_div] at e
  exact e

/-! ## Appending a black cell to the right edge -/

theorem testBit_two_mul_add_one_zero (z : Nat) : (2 * z + 1).testBit 0 = true := by
  rw [Nat.testBit_zero]
  exact decide_eq_true (by omega)

theorem testBit_two_mul_add_one_succ (z i : Nat) : (2 * z + 1).testBit (i + 1) = z.testBit i := by
  rw [Nat.testBit_succ, show (2 * z + 1) / 2 = z by omega]

theorem testBit_lt_two_succ (c i : Nat) (hc : c < 2) : c.testBit (i + 1) = false := by
  rw [Nat.testBit_succ, show c / 2 = 0 by omega, Nat.zero_testBit]

theorem testBit_one_succ (i : Nat) : (1 : Nat).testBit (i + 1) = false :=
  testBit_lt_two_succ 1 i (by decide)

theorem testBit_three_add_two (i : Nat) : (3 : Nat).testBit (i + 2) = false := by
  rw [Nat.testBit_succ, Nat.testBit_succ, show (3 : Nat) / 2 / 2 = 0 by decide, Nat.zero_testBit]

theorem testBit_zero_of_odd {w : Nat} (hw : w % 2 = 1) : w.testBit 0 = true := by
  rw [Nat.testBit_zero]; exact decide_eq_true hw

theorem testBit_zero_of_even {w : Nat} (hw : w % 2 = 0) : w.testBit 0 = false := by
  rw [Nat.testBit_zero]; exact decide_eq_false (by omega)

/-- One step after appending, `w` odd (the kit's `AutomatonGroup.PhiS_three` and
`Phi_two_mul_add_one`, combined). -/
theorem Phi_two_mul_add_one_of_odd (w : Nat) (hw : w % 2 = 1) :
    Phi (2 * w + 1) = 2 * (Phi w ^^^ 1) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have w0 := testBit_zero_of_odd hw
  match i with
  | 0 => rw [testBit_Phi_zero, testBit_two_mul_add_one_zero, testBit_two_mul_add_one_zero]
  | 1 =>
    simp only [testBit_Phi_one, testBit_two_mul_add_one_succ, testBit_two_mul_add_one_zero,
      Nat.testBit_xor, testBit_Phi_zero, w0]
    rfl
  | 2 =>
    simp only [testBit_Phi_two, testBit_two_mul_add_one_succ, testBit_two_mul_add_one_zero,
      Nat.testBit_xor, testBit_Phi_one, w0]
    cases w.testBit 1 <;> rfl
  | j + 3 =>
    rw [show j + 3 = (j + 1) + 2 from rfl]
    simp only [testBit_Phi_add_two, testBit_two_mul_add_one_succ, Nat.testBit_xor,
      testBit_one_succ, Bool.xor_false]

/-- One step after appending, `w` even. -/
theorem Phi_two_mul_add_one_of_even (w : Nat) (hw : w % 2 = 0) :
    Phi (2 * w + 1) = 2 * (Phi w ^^^ 3) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have w0 := testBit_zero_of_even hw
  match i with
  | 0 => rw [testBit_Phi_zero, testBit_two_mul_add_one_zero, testBit_two_mul_add_one_zero]
  | 1 =>
    simp only [testBit_Phi_one, testBit_two_mul_add_one_succ, testBit_two_mul_add_one_zero,
      Nat.testBit_xor, testBit_Phi_zero, w0]
    rfl
  | 2 =>
    simp only [testBit_Phi_two, testBit_two_mul_add_one_succ, testBit_two_mul_add_one_zero,
      Nat.testBit_xor, testBit_Phi_one, w0]
    cases w.testBit 1 <;> rfl
  | j + 3 =>
    rw [show j + 3 = (j + 1) + 2 from rfl]
    simp only [testBit_Phi_add_two, testBit_two_mul_add_one_succ, Nat.testBit_xor,
      testBit_three_add_two, Bool.xor_false]

/-- Making the edge cell of an odd `v` white, when its left neighbor is black, changes `Φ(v)` only
in its two lowest bits. -/
theorem Phi_xor_one (v : Nat) (hv : v % 2 = 1) (hv1 : v.testBit 1 = true) :
    Phi (v ^^^ 1) = Phi v ^^^ 3 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have v0 := testBit_zero_of_odd hv
  match i with
  | 0 =>
    simp only [testBit_Phi_zero, Nat.testBit_xor, v0]
    rfl
  | 1 =>
    simp only [testBit_Phi_one, Nat.testBit_xor, v0, hv1]
    rfl
  | 2 =>
    simp only [testBit_Phi_two, Nat.testBit_xor, v0, hv1]
    cases v.testBit 2 <;> rfl
  | j + 3 =>
    rw [show j + 3 = (j + 1) + 2 from rfl]
    simp only [testBit_Phi_add_two, Nat.testBit_xor, testBit_one_succ, testBit_three_add_two,
      Bool.xor_false]

theorem orbit_testBit_zero (y : Nat) : ∀ s, (orbit y s).testBit 0 = y.testBit 0
  | 0 => rfl
  | s + 1 => by rw [orbit_succ, testBit_Phi_zero, orbit_testBit_zero y s]

theorem orbit_odd {y : Nat} (hy : y % 2 = 1) (s : Nat) : orbit y s % 2 = 1 := by
  have h := orbit_testBit_zero y s
  rw [testBit_zero_of_odd hy, Nat.testBit_zero] at h
  exact of_decide_eq_true h

/-- The cell next to the right edge of an odd number blinks. -/
theorem orbit_testBit_one {y : Nat} (hy : y % 2 = 1) :
    ∀ s, (orbit y s).testBit 1 = xor (y.testBit 1) (decide (s % 2 = 1))
  | 0 => by simp [orbit]
  | s + 1 => by
    rw [orbit_succ, testBit_Phi_one, orbit_testBit_one hy s, testBit_zero_of_odd (orbit_odd hy s)]
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · rw [h, show (s + 1) % 2 = 1 by omega]; cases y.testBit 1 <;> rfl
    · rw [h, show (s + 1) % 2 = 0 by omega]; cases y.testBit 1 <;> rfl

theorem xor_one_even {v : Nat} (hv : v % 2 = 1) : (v ^^^ 1) % 2 = 0 := by
  have h : (v ^^^ 1).testBit 0 = false := by
    rw [Nat.testBit_xor, testBit_zero_of_odd hv]; rfl
  rw [Nat.testBit_zero] at h
  have := of_decide_eq_false h
  omega

/-- **Append lemma, white neighbor.** If `y` is odd and the cell left of its edge is white, then
appending a black cell right of the edge (`2y + 1`) moves the whole orbit one cell deeper; only
the old edge diagonal changes, and it blinks: `Φ^s(2y + 1) = 2 (Φ^s(y) ⊕ (s mod 2)) + 1`. -/
theorem orbit_append_white {y : Nat} (h0 : y % 2 = 1) (h1 : y.testBit 1 = false) :
    ∀ s, orbit (2 * y + 1) s = 2 * (orbit y s ^^^ (s % 2)) + 1
  | 0 => by simp [orbit]
  | s + 1 => by
    rw [orbit_succ, orbit_append_white h0 h1 s, orbit_succ]
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · rw [hs, Nat.xor_zero, Phi_two_mul_add_one_of_odd _ (orbit_odd h0 s),
        show (s + 1) % 2 = 1 by omega]
    · have hv1 : (orbit y s).testBit 1 = true := by simp [orbit_testBit_one h0 s, h1, hs]
      rw [hs, Phi_two_mul_add_one_of_even _ (xor_one_even (orbit_odd h0 s)),
        Phi_xor_one _ (orbit_odd h0 s) hv1, Nat.xor_assoc, show (3 : Nat) ^^^ 3 = 0 by decide,
        show (s + 1) % 2 = 0 by omega]

/-- **Append lemma, black neighbor.** If `y` is odd and the cell left of its edge is black, then
appending a black cell and making the old edge cell white (`2 (y ⊕ 1) + 1`) moves the orbit one
cell deeper: `Φ^s(2 (y ⊕ 1) + 1) = 2 (Φ^s(y) ⊕ ((s + 1) mod 2)) + 1`. -/
theorem orbit_append_black {y : Nat} (h0 : y % 2 = 1) (h1 : y.testBit 1 = true) :
    ∀ s, orbit (2 * (y ^^^ 1) + 1) s = 2 * (orbit y s ^^^ ((s + 1) % 2)) + 1
  | 0 => rfl
  | s + 1 => by
    rw [orbit_succ, orbit_append_black h0 h1 s, orbit_succ]
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · have hv1 : (orbit y s).testBit 1 = true := by simp [orbit_testBit_one h0 s, h1, hs]
      rw [show (s + 1) % 2 = 1 by omega,
        Phi_two_mul_add_one_of_even _ (xor_one_even (orbit_odd h0 s)),
        Phi_xor_one _ (orbit_odd h0 s) hv1, Nat.xor_assoc, show (3 : Nat) ^^^ 3 = 0 by decide,
        show (s + 1 + 1) % 2 = 0 by omega]
    · rw [show (s + 1) % 2 = 0 by omega, Nat.xor_zero,
        Phi_two_mul_add_one_of_odd _ (orbit_odd h0 s), show (s + 1 + 1) % 2 = 1 by omega]

/-- `z` is the odd `y` with a black cell appended right of its right edge, its old edge cell
taking the color opposite to its left neighbor. -/
abbrev Appends (z y : Nat) : Prop :=
  y % 2 = 1 ∧ ((y.testBit 1 = false ∧ z = 2 * y + 1) ∨ (y.testBit 1 = true ∧ z = 2 * (y ^^^ 1) + 1))

/-- **Below the old edge, an appended orbit is the old orbit one cell deeper, for all time.** -/
theorem testBit_orbit_of_appends {z y : Nat} (h : Appends z y) (s i : Nat) :
    (orbit z s).testBit (i + 2) = (orbit y s).testBit (i + 1) := by
  obtain ⟨h0, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := h
  · rw [orbit_append_white h0 h1 s, testBit_two_mul_add_one_succ, Nat.testBit_xor,
      testBit_lt_two_succ _ _ (Nat.mod_lt _ (by decide)), Bool.xor_false]
  · rw [orbit_append_black h0 h1 s, testBit_two_mul_add_one_succ, Nat.testBit_xor,
      testBit_lt_two_succ _ _ (Nat.mod_lt _ (by decide)), Bool.xor_false]

/-! ## An eight-cell window of rule 30 -/

/-- Eight bits as a number below `256`, `b0` lowest. -/
def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat +
    64 * b6.toNat + 128 * b7.toNat

/-- The 100 admissible patterns: bit `p` of `Qmask` is `1` iff the pattern `p` is admissible. -/
def Qmask : Nat := 0x960000690099990096966969969669699600006996999969969669699f0000f9

/-- The eight window cells as functions of seven consecutive cells `r0, …, r6` (depths
`k, k - 1, …, k - 6`) of one row. In the order of `pack8`: depth `k` one step later, depth `k`
three steps later, depth `k - 1` one step later, depth `k - 2` now, depth `k - 2` two steps later,
depth `k - 3` one step later, depth `k - 4` now, depth `k - 6` now. -/
def win (r0 r1 r2 r3 r4 r5 r6 : Bool) : Nat :=
  let s0 := xor r0 (r1 || r2)
  let s1 := xor r1 (r2 || r3)
  let s2 := xor r2 (r3 || r4)
  let s3 := xor r3 (r4 || r5)
  let s4 := xor r4 (r5 || r6)
  let u0 := xor s0 (s1 || s2)
  let u1 := xor s1 (s2 || s3)
  let u2 := xor s2 (s3 || s4)
  let v0 := xor u0 (u1 || u2)
  pack8 s0 v0 s1 r2 u2 s3 r4 r6

/-- **Certificate**: all 128 choices of the seven cells give admissible windows. -/
theorem win_mem :
    ∀ r0 r1 r2 r3 r4 r5 r6 : Bool, Qmask.testBit (win r0 r1 r2 r3 r4 r5 r6) = true := by
  decide +kernel

/-- `Qmask` has exactly 100 bits set. -/
theorem card_Q : ((List.range 256).filter (fun p => Qmask.testBit p)).length = 100 := by
  decide +kernel

/-- Whether the pattern `p` is a window, `n < 128` coding the seven cells. -/
def winImage (p : Nat) : Bool :=
  (List.range 128).any fun n =>
    win (n.testBit 0) (n.testBit 1) (n.testBit 2) (n.testBit 3) (n.testBit 4) (n.testBit 5)
      (n.testBit 6) == p

/-- The 100 admissible patterns are exactly the windows. -/
theorem Qmask_eq_image : ∀ p, p < 256 → Qmask.testBit p = winImage p := by
  decide +kernel

/-- **The window theorem.** For every finite configuration (every `a`), every depth `m + 6` and
every time `s`, the eight cells at the offsets (depth below `m + 6`, steps after `s`) `(0, 1),
(0, 3), (1, 1), (2, 0), (2, 2), (3, 1), (4, 0), (6, 0)` form one of the 100 admissible patterns. -/
theorem window (a m s : Nat) :
    Qmask.testBit (pack8 ((orbit a (s + 1)).testBit (m + 6)) ((orbit a (s + 3)).testBit (m + 6))
      ((orbit a (s + 1)).testBit (m + 5)) ((orbit a s).testBit (m + 4))
      ((orbit a (s + 2)).testBit (m + 4)) ((orbit a (s + 1)).testBit (m + 3))
      ((orbit a s).testBit (m + 2)) ((orbit a s).testBit m)) = true := by
  have step : ∀ t j, (orbit a (t + 1)).testBit (j + 2) =
      xor ((orbit a t).testBit (j + 2)) ((orbit a t).testBit (j + 1) || (orbit a t).testBit j) :=
    fun t j => testBit_Phi_add_two (orbit a t) j
  have e36 : (orbit a (s + 3)).testBit (m + 6) = xor ((orbit a (s + 2)).testBit (m + 6))
      ((orbit a (s + 2)).testBit (m + 5) || (orbit a (s + 2)).testBit (m + 4)) :=
    step (s + 2) (m + 4)
  have e26 : (orbit a (s + 2)).testBit (m + 6) = xor ((orbit a (s + 1)).testBit (m + 6))
      ((orbit a (s + 1)).testBit (m + 5) || (orbit a (s + 1)).testBit (m + 4)) :=
    step (s + 1) (m + 4)
  have e25 : (orbit a (s + 2)).testBit (m + 5) = xor ((orbit a (s + 1)).testBit (m + 5))
      ((orbit a (s + 1)).testBit (m + 4) || (orbit a (s + 1)).testBit (m + 3)) :=
    step (s + 1) (m + 3)
  have e24 : (orbit a (s + 2)).testBit (m + 4) = xor ((orbit a (s + 1)).testBit (m + 4))
      ((orbit a (s + 1)).testBit (m + 3) || (orbit a (s + 1)).testBit (m + 2)) :=
    step (s + 1) (m + 2)
  have e16 : (orbit a (s + 1)).testBit (m + 6) = xor ((orbit a s).testBit (m + 6))
      ((orbit a s).testBit (m + 5) || (orbit a s).testBit (m + 4)) := step s (m + 4)
  have e15 : (orbit a (s + 1)).testBit (m + 5) = xor ((orbit a s).testBit (m + 5))
      ((orbit a s).testBit (m + 4) || (orbit a s).testBit (m + 3)) := step s (m + 3)
  have e14 : (orbit a (s + 1)).testBit (m + 4) = xor ((orbit a s).testBit (m + 4))
      ((orbit a s).testBit (m + 3) || (orbit a s).testBit (m + 2)) := step s (m + 2)
  have e13 : (orbit a (s + 1)).testBit (m + 3) = xor ((orbit a s).testBit (m + 3))
      ((orbit a s).testBit (m + 2) || (orbit a s).testBit (m + 1)) := step s (m + 1)
  have e12 : (orbit a (s + 1)).testBit (m + 2) = xor ((orbit a s).testBit (m + 2))
      ((orbit a s).testBit (m + 1) || (orbit a s).testBit m) := step s m
  rw [e36, e26, e25, e24, e16, e15, e14, e13, e12]
  exact win_mem _ _ _ _ _ _ _

/-! ## The seed `abcd1e1` -/

/-- Evaluation `u = a + 2b + 4c + 8d + 16e` of the seed `a b c d 1 e 1`, read leftward from its
right end: `X u = 5 + 2e + 8d + 16c + 32b + 64a`. -/
def X (u : Nat) : Nat :=
  5 + 2 * (u / 16 % 2) + 8 * (u / 8 % 2) + 16 * (u / 4 % 2) + 32 * (u / 2 % 2) + 64 * (u % 2)

/-- `row (X u)` is the seed `a b c d 1 e 1` with its right end at position `0`. -/
theorem row_X : ∀ u, u < 32 →
    row (X u) (-6) = u.testBit 0 ∧ row (X u) (-5) = u.testBit 1 ∧ row (X u) (-4) = u.testBit 2 ∧
    row (X u) (-3) = u.testBit 3 ∧ row (X u) (-2) = true ∧ row (X u) (-1) = u.testBit 4 ∧
    row (X u) 0 = true := by
  decide +kernel

theorem X_lt (u : Nat) : X u < 128 := by
  unfold X; omega

/-- Left of the seed everything is white. -/
theorem row_X_left (u n : Nat) : row (X u) (-((n : Int) + 7)) = false := by
  rw [show -((n : Int) + 7) = -((n + 7 : Nat) : Int) by omega, row_neg]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (X_lt u)
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 7 ≤ n + 7 by omega)))

/-- The value of evaluation `u` at depth `k` (from the right edge) and time `t`. -/
def L (k t u : Nat) : Bool := (orbit (X u) t).testBit k

/-- The eight points `00001, 11011, 00010, 00000, 11000, 01100, 00100, 10100` (written `abcde`),
that is `u = 16, 27, 8, 0, 3, 6, 4, 5`, as one pattern. -/
def pat (k t : Nat) : Nat :=
  pack8 (L k t 16) (L k t 27) (L k t 8) (L k t 0) (L k t 3) (L k t 6) (L k t 4) (L k t 5)

theorem appends_5_3 : Appends 5 3 := by decide
theorem appends_3_1 : Appends 3 1 := by decide
theorem appends_13_7 : Appends 13 7 := by decide
theorem appends_101_51 : Appends 101 51 := by decide
theorem appends_51_25 : Appends 51 25 := by decide
theorem appends_53_27 : Appends 53 27 := by decide
theorem appends_27_13 : Appends 27 13 := by decide
theorem appends_21_11 : Appends 21 11 := by decide
theorem appends_11_5 : Appends 11 5 := by decide
theorem appends_85_43 : Appends 85 43 := by decide
theorem appends_43_21 : Appends 43 21 := by decide

theorem orbit_7 (t : Nat) : orbit 7 t = orbit 1 (t + 1) := by
  rw [show (7 : Nat) = Phi 1 by decide, orbit_Phi]

theorem orbit_25 (t : Nat) : orbit 25 t = orbit 1 (t + 2) := by
  rw [show (25 : Nat) = Phi 7 by decide, orbit_Phi, orbit_7]

theorem orbit_111 (t : Nat) : orbit 111 t = orbit 1 (t + 3) := by
  rw [show (111 : Nat) = Phi 25 by decide, orbit_Phi, orbit_25]

/-- **Eight evaluations read the diagram of one black cell.** At depth `i + 7` and time `t` the
eight points are the cells of `Φ^s(1)` at the offsets of `window`. -/
theorem pat_eq (i t : Nat) :
    pat (i + 7) t = pack8 ((orbit 1 (t + 1)).testBit (i + 7)) ((orbit 1 (t + 3)).testBit (i + 7))
      ((orbit 1 (t + 1)).testBit (i + 6)) ((orbit 1 t).testBit (i + 5))
      ((orbit 1 (t + 2)).testBit (i + 5)) ((orbit 1 (t + 1)).testBit (i + 4))
      ((orbit 1 t).testBit (i + 3)) ((orbit 1 t).testBit (i + 1)) := by
  have x16 : X 16 = 7 := by decide
  have x27 : X 27 = 111 := by decide
  have x8 : X 8 = 13 := by decide
  have x0 : X 0 = 5 := by decide
  have x3 : X 3 = 101 := by decide
  have x6 : X 6 = 53 := by decide
  have x4 : X 4 = 21 := by decide
  have x5 : X 5 = 85 := by decide
  have l16 : L (i + 7) t 16 = (orbit 1 (t + 1)).testBit (i + 7) := by rw [L, x16, orbit_7]
  have l27 : L (i + 7) t 27 = (orbit 1 (t + 3)).testBit (i + 7) := by rw [L, x27, orbit_111]
  have l8 : L (i + 7) t 8 = (orbit 1 (t + 1)).testBit (i + 6) := by
    rw [L, x8, show i + 7 = (i + 5) + 2 from rfl, testBit_orbit_of_appends appends_13_7, orbit_7]
  have l0 : L (i + 7) t 0 = (orbit 1 t).testBit (i + 5) := by
    rw [L, x0, show i + 7 = (i + 5) + 2 from rfl, testBit_orbit_of_appends appends_5_3,
      show i + 5 + 1 = (i + 4) + 2 from rfl, testBit_orbit_of_appends appends_3_1]
  have l3 : L (i + 7) t 3 = (orbit 1 (t + 2)).testBit (i + 5) := by
    rw [L, x3, show i + 7 = (i + 5) + 2 from rfl, testBit_orbit_of_appends appends_101_51,
      show i + 5 + 1 = (i + 4) + 2 from rfl, testBit_orbit_of_appends appends_51_25, orbit_25]
  have l6 : L (i + 7) t 6 = (orbit 1 (t + 1)).testBit (i + 4) := by
    rw [L, x6, show i + 7 = (i + 5) + 2 from rfl, testBit_orbit_of_appends appends_53_27,
      show i + 5 + 1 = (i + 4) + 2 from rfl, testBit_orbit_of_appends appends_27_13,
      show i + 4 + 1 = (i + 3) + 2 from rfl, testBit_orbit_of_appends appends_13_7, orbit_7]
  have l4 : L (i + 7) t 4 = (orbit 1 t).testBit (i + 3) := by
    rw [L, x4, show i + 7 = (i + 5) + 2 from rfl, testBit_orbit_of_appends appends_21_11,
      show i + 5 + 1 = (i + 4) + 2 from rfl, testBit_orbit_of_appends appends_11_5,
      show i + 4 + 1 = (i + 3) + 2 from rfl, testBit_orbit_of_appends appends_5_3,
      show i + 3 + 1 = (i + 2) + 2 from rfl, testBit_orbit_of_appends appends_3_1]
  have l5 : L (i + 7) t 5 = (orbit 1 t).testBit (i + 1) := by
    rw [L, x5, show i + 7 = (i + 5) + 2 from rfl, testBit_orbit_of_appends appends_85_43,
      show i + 5 + 1 = (i + 4) + 2 from rfl, testBit_orbit_of_appends appends_43_21,
      show i + 4 + 1 = (i + 3) + 2 from rfl, testBit_orbit_of_appends appends_21_11,
      show i + 3 + 1 = (i + 2) + 2 from rfl, testBit_orbit_of_appends appends_11_5,
      show i + 2 + 1 = (i + 1) + 2 from rfl, testBit_orbit_of_appends appends_5_3,
      show i + 1 + 1 = i + 2 from rfl, testBit_orbit_of_appends appends_3_1]
  rw [pat, l16, l27, l8, l0, l3, l6, l4, l5]

/-- Depths `0` to `6` over one period `64`: a finite check. -/
theorem pat_low_check : ∀ k, k < 7 → ∀ t, t < 64 → Qmask.testBit (pat k t) = true := by
  decide +kernel

/-- **At every depth and time the eight points form an admissible pattern.** -/
theorem pat_mem (k t : Nat) : Qmask.testBit (pat k t) = true := by
  by_cases hk : k < 7
  · have hm : ∀ a, (orbit a t).testBit k = (orbit a (t % 64)).testBit k :=
      fun a => testBit_orbit_mod_64 a k t (by omega)
    have e : pat k t = pat k (t % 64) := by simp only [pat, L, hm]
    rw [e]
    exact pat_low_check k hk (t % 64) (Nat.mod_lt _ (by decide))
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 7 := ⟨k - 7, by omega⟩
    rw [pat_eq]
    exact window 1 (i + 1) t

/-! ## The lifted evolution -/

/-- The lifted seed: at time `t`, cell `p` holds the Boolean function `u ↦ evol (row (X u)) t p` of
the five variables `u = (a, b, c, d, e)`. The seed `a b c d 1 e 1` sits at the positions
`-6, …, 0` (`row_X`, `row_X_left`). -/
def lifted (t : Nat) (p : Int) (u : Fin 32) : Bool := evol (row (X u.val)) t p

/-- The restriction of a Boolean function of five variables to the eight points. -/
def res (g : Fin 32 → Bool) : Nat := pack8 (g 16) (g 27) (g 8) (g 0) (g 3) (g 6) (g 4) (g 5)

/-- **Main theorem.** Every function anywhere in the space-time diagram of the lifted seed
`abcd1e1` restricts on the eight points to one of the 100 admissible patterns. -/
theorem lifted_mem (t : Nat) (p : Int) : Qmask.testBit (res (lifted t p)) = true := by
  by_cases hp : p ≤ t
  · obtain ⟨i, rfl⟩ : ∃ i : Nat, p = (t : Int) - i := ⟨(t - p).toNat, by omega⟩
    have e : res (lifted t ((t : Int) - i)) = pat i t := by
      simp only [res, lifted, pat, L, evol_row]
      rfl
    rw [e]
    exact pat_mem i t
  · have hw : ∀ a, evol (row a) t p = false := fun a => evol_row_white a t p (by omega)
    have e : res (lifted t p) = 0 := by
      simp only [res, lifted, hw]
      rfl
    rw [e]
    decide +kernel

/-- **The seed `abcd1e1` never computes `¬a`.** -/
theorem lifted_ne_not_a (t : Nat) (p : Int) : lifted t p ≠ fun u => !(u.val % 2 == 1) := by
  intro h
  have hm := lifted_mem t p
  rw [h] at hm
  revert hm
  decide +kernel

/-- Nor `¬b`. -/
theorem lifted_ne_not_b (t : Nat) (p : Int) : lifted t p ≠ fun u => !(u.val / 2 % 2 == 1) := by
  intro h
  have hm := lifted_mem t p
  rw [h] at hm
  revert hm
  decide +kernel

/-- **The seed `abcd1e1` is not complete** under rule 30. With the computed count (all `100 · 2^24`
functions of `lifted_mem` appear by `t = 266753`) this answers Question 5.5 of Castronuovo,
Dennunzio and Margara: the saturation at `(25/64) 2^32` functions is permanent. -/
theorem not_complete : ¬ ∀ g : Fin 32 → Bool, ∃ (t : Nat) (p : Int), lifted t p = g := by
  intro h
  obtain ⟨t, p, hp⟩ := h fun u => !(u.val % 2 == 1)
  exact lifted_ne_not_a t p hp

end Rule30LiftedSaturation
end Ruliology.CellularAutomata
