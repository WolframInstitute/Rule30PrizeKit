module

public import Ruliology.CellularAutomata.Rule30FiniteDiagonals

/-!
# Lifted rule 30: the shortest complete seeds

Castronuovo, Dennunzio and Margara (*Computing functions through the orbits of dynamical systems:
the case of cellular automata*, arXiv:2610.34096) lift rule 30 to cells that hold Boolean functions
of `k` variables. A seed on the line is a word over the constants `0, 1` and the variables on a white
background; it is *simple* if each variable occurs exactly once, and *complete* if every Boolean
function of the `k` variables appears somewhere in its space-time diagram (their Definitions 2.10 and
2.13). Their survey finds complete simple rule-30 seeds of length `k + 2` for `k = 2, 3, 4` (`ab11`,
`1abc1`, `abc11d`; Section 4.3.7 and Table 2) and none shorter, and adds that “the absence of a
length-5 success must not be used as a minimality theorem without an orbit-closure or other
exclusion proof”.

This module gives the exclusion proof.

* `not_complete_short`: **for `k = 2, 3, 4`, no simple seed of length at most `k + 1` on the white
  background is complete under rule 30.**
* `least_length_two`, `least_length_three`: with `complete_ab11` and `complete_1abc1` (tables of
  witness cells, checked by the kernel), the least length of a complete simple rule-30 seed on the
  white background is exactly `4` for two variables and `5` for three. For four variables the
  paper's `abc11d` (all `65536` functions by time `1083`, recomputed outside Lean) gives length `6`,
  and `not_complete_short` shows that nothing shorter works.

## The calculus

Read a finite row leftward from its right edge as a number (`row`, `evol_row`); rule 30 becomes
`Φ(x) = x ⊕ (2x ∨ 4x)` (`Phi`, the kit's `Rule30Equivalents.TFunction.Phi`).

1. **Two moves commute with `Φ`.** `D(y) = 2y` appends a white cell at the right edge
   (`Phi_two_mul`). For odd `y`, `A(y)` appends a black cell and gives the old edge cell the color
   opposite to its left neighbor (`A`, `Phi_A`, `orbit_A`). Both move the whole orbit one cell
   deeper, `A` except for the edge diagonal (`Deeper`, `deeper_two_mul`, `deeper_A`).
2. **Roots.** Every row `x ≥ 1` is `D^c A^a Φ^b(r)` for a unique root `r` and unique `c, a, b`
   (an argument outside Lean, not needed below: the three inverse moves commute, so the reduction
   is confluent).
   Evaluations of a seed with the same root are cells of one space-time diagram at fixed offsets, so
   their joint values are constrained at every deep cell:
   * `not_complete_pair`: two evaluations at the same depth offset and time offset agree;
   * `not_complete_tri`: four evaluations at the offsets `(m, b)`, `(m, b + 1)`, `(m + 1, b)`,
     `(m + 2, b)` satisfy the rule-30 step `v₂ = v₁ ⊕ (v₃ ∨ v₄)`;
   * `not_complete_zero`: an evaluation that is the empty row stays white (the paper's clone trap).
   Shallow cells repeat with period `64` (`Rule30FiniteDiagonals.Rd_periodic_mul`); a finite check
   covers them (`not_complete_of`).
3. **The short seeds.** `short_cover2`, `short_cover3`, `short_cover4` enumerate the words of length
   at most `k + 1` with ordered variables: `5 + 7 + 9` seeds, each with one of the three
   certificates (`not_complete_short2`, `not_complete_short3`, `not_complete_short4`).

Ordering the variables loses nothing: renaming the variables permutes the inputs of every function in
the diagram, and the paper's survey makes the same reduction. Nor does excluding a white end: such a
seed is a shorter seed, moved by one cell.

Outside Lean, the same calculus decides every rule-30 seed of the paper's survey. Group the
evaluations by root. At deep cells each group's joint values are a function of one window of its
root's diagram, and the groups and the remaining evaluations combine as a product; shallow cells are
periodic and listed. For the simple seeds with ordered variables on the white background, `k = 3` up
to length `9` (`3584` seeds, `2271` complete) and `k = 4` up to length `9` (`2912` seeds, `1340`
complete), this bound is below `2^(2^k)` for every seed that a run does not complete, and it equals
the number of functions the run shows. The same holds on the black background, whose first step
leaves a finite row on a white background (`2989` and `88` complete seeds for `k = 3` and `k = 4` up
to lengths `9` and `7`). So the counts of the survey are exact, including `254` and `1035` for `k = 4`
at lengths `8` and `9`, which the paper gives as lower bounds. For `k = 5` the bound excludes all
eleven simple seeds of length at most `6`.

The frame lemmas (`Phi`, `orbit`, `row`, `evol_row`, the period `64`, the one-step append identities)
are those of `Rule30LiftedSaturation` (kit PR #649, the permanent saturation of `abcd1e1`), repeated
here so that the module stands alone. `orbit_A` restates that module's append lemma as a commutation.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30LiftedShortSeeds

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

-- The bit lemmas avoid the default simp set, so that they elaborate the same way with and without
-- Mathlib (a prize submission file imports `Rule30PrizeKit`).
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
(the kit's `Rule30Equivalents.TFunction.row`). -/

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

/-! ## One step after appending a cell (from `Rule30LiftedSaturation`) -/

theorem testBit_two_mul_add_one_zero (z : Nat) : (2 * z + 1).testBit 0 = true := by
  rw [Nat.testBit_zero]
  exact decide_eq_true (by omega)

theorem testBit_two_mul_add_one_succ (z i : Nat) : (2 * z + 1).testBit (i + 1) = z.testBit i := by
  rw [Nat.testBit_succ, show (2 * z + 1) / 2 = z by omega]

theorem testBit_two_mul_zero (z : Nat) : (2 * z).testBit 0 = false := by
  rw [Nat.testBit_zero]
  exact decide_eq_false (by omega)

theorem testBit_two_mul_succ (z i : Nat) : (2 * z).testBit (i + 1) = z.testBit i := by
  rw [Nat.testBit_succ, show 2 * z / 2 = z by omega]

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

theorem xor_one_even {v : Nat} (hv : v % 2 = 1) : (v ^^^ 1) % 2 = 0 := by
  have h : (v ^^^ 1).testBit 0 = false := by
    rw [Nat.testBit_xor, testBit_zero_of_odd hv]; rfl
  rw [Nat.testBit_zero] at h
  have := of_decide_eq_false h
  omega

/-! ## Two moves that commute with rule 30 -/

/-- **Appending a white cell** at the right edge commutes with rule 30: `Φ(2y) = 2 Φ(y)`. -/
theorem Phi_two_mul (y : Nat) : Phi (2 * y) = 2 * Phi y := by
  apply Nat.eq_of_testBit_eq
  intro i
  match i with
  | 0 => rw [testBit_Phi_zero, testBit_two_mul_zero, testBit_two_mul_zero]
  | 1 =>
    simp only [testBit_Phi_one, testBit_two_mul_succ, testBit_two_mul_zero, testBit_Phi_zero,
      Bool.xor_false]
  | 2 =>
    simp only [testBit_Phi_two, testBit_two_mul_succ, testBit_two_mul_zero, testBit_Phi_one,
      Bool.or_false]
  | j + 3 =>
    rw [show j + 3 = (j + 1) + 2 from rfl]
    simp only [testBit_Phi_add_two, testBit_two_mul_succ]

theorem orbit_two_mul (y : Nat) : ∀ s, orbit (2 * y) s = 2 * orbit y s
  | 0 => rfl
  | s + 1 => by rw [orbit_succ, orbit_two_mul y s, Phi_two_mul, orbit_succ]

/-- `A y` appends a black cell right of the right edge of `y` and gives the old edge cell the
color opposite to its left neighbor: `2y + 1` if bit `1` of `y` is `0`, else `2 (y ⊕ 1) + 1`. For odd
`y` the result is odd with different bits `1` and `2`, and every such number arises once. -/
def A (y : Nat) : Nat := cond (y.testBit 1) (2 * (y ^^^ 1) + 1) (2 * y + 1)

theorem A_of_false {y : Nat} (h : y.testBit 1 = false) : A y = 2 * y + 1 := by
  rw [A, h]; rfl

theorem A_of_true {y : Nat} (h : y.testBit 1 = true) : A y = 2 * (y ^^^ 1) + 1 := by
  rw [A, h]; rfl

theorem testBit_one_Phi_of_odd {y : Nat} (hy : y % 2 = 1) :
    (Phi y).testBit 1 = !y.testBit 1 := by
  rw [testBit_Phi_one, testBit_zero_of_odd hy]
  cases y.testBit 1 <;> rfl

/-- **Appending a black cell** at the right edge of an odd row, the old edge cell taking the color
opposite to its left neighbor, commutes with rule 30: `Φ(A y) = A(Φ y)`. -/
theorem Phi_A {y : Nat} (hy : y % 2 = 1) : Phi (A y) = A (Phi y) := by
  cases h : y.testBit 1
  · have h' : (Phi y).testBit 1 = true := by rw [testBit_one_Phi_of_odd hy, h]; rfl
    rw [A_of_false h, A_of_true h', Phi_two_mul_add_one_of_odd y hy]
  · have h' : (Phi y).testBit 1 = false := by rw [testBit_one_Phi_of_odd hy, h]; rfl
    rw [A_of_true h, A_of_false h', Phi_two_mul_add_one_of_even _ (xor_one_even hy),
      Phi_xor_one y hy h, Nat.xor_assoc, show (3 : Nat) ^^^ 3 = 0 by decide, Nat.xor_zero]

theorem orbit_A {y : Nat} (hy : y % 2 = 1) : ∀ s, orbit (A y) s = A (orbit y s)
  | 0 => rfl
  | s + 1 => by rw [orbit_succ, orbit_A hy s, Phi_A (orbit_odd hy s), orbit_succ]

theorem testBit_A_add_two (y i : Nat) : (A y).testBit (i + 2) = y.testBit (i + 1) := by
  cases h : y.testBit 1
  · rw [A_of_false h, testBit_two_mul_add_one_succ]
  · rw [A_of_true h, testBit_two_mul_add_one_succ, Nat.testBit_xor, testBit_one_succ,
      Bool.xor_false]

/-! ## Depth offsets -/

/-- `Deeper m z y`: at every time `s`, the orbit of `z` below depth `m` is the orbit of `y` moved
`m` cells deeper, the edge diagonal of `y` excepted: bit `m + i + 1` of `Φ^s(z)` is bit `i + 1` of
`Φ^s(y)`. -/
def Deeper (m z y : Nat) : Prop :=
  ∀ s i, (orbit z s).testBit (m + i + 1) = (orbit y s).testBit (i + 1)

theorem Deeper.refl (y : Nat) : Deeper 0 y y := fun s i => by rw [Nat.zero_add]

theorem Deeper.trans {m n z y x : Nat} (h₁ : Deeper m z y) (h₂ : Deeper n y x) :
    Deeper (m + n) z x := by
  intro s i
  rw [show m + n + i + 1 = m + (n + i) + 1 by omega, h₁ s (n + i), h₂ s i]

theorem Deeper.of_eq {m z z' y : Nat} (h : z = z') (d : Deeper m z' y) : Deeper m z y := h ▸ d

/-- A white cell appended at the edge moves the orbit one cell deeper. -/
theorem deeper_two_mul {y z : Nat} (h : 2 * y = z) : Deeper 1 z y := by
  intro s i
  rw [← h, orbit_two_mul, show 1 + i + 1 = (i + 1) + 1 by omega, testBit_two_mul_succ]

/-- A black cell appended at the edge of an odd row (`A`) moves the orbit one cell deeper below the
edge diagonal. -/
theorem deeper_A {y z : Nat} (hy : y % 2 = 1) (h : A y = z) : Deeper 1 z y := by
  intro s i
  rw [← h, orbit_A hy, show 1 + i + 1 = i + 2 by omega, testBit_A_add_two]

/-! ## Lifted seeds -/

/-- A letter of a seed: a constant, or the variable `var i`. -/
inductive Letter where
  | zero
  | one
  | var (i : Nat)
  deriving DecidableEq

namespace Letter

/-- The variable `a`, bit `0` of a point. -/
abbrev a : Letter := .var 0
/-- The variable `b`, bit `1` of a point. -/
abbrev b : Letter := .var 1
/-- The variable `c`, bit `2` of a point. -/
abbrev c : Letter := .var 2
/-- The variable `d`, bit `3` of a point. -/
abbrev d : Letter := .var 3

/-- The value of a letter at the point `u` of `{0,1}^k`: bit `i` of `u` is the value of variable `i`. -/
def val : Letter → Nat → Bool
  | .zero, _ => false
  | .one, _ => true
  | .var i, u => u.testBit i

/-- The index of a variable. -/
def idx : Letter → Option Nat
  | .var i => some i
  | _ => none

end Letter

/-- The evaluation at `u` of a word written from its right end: bit `j` is letter `j`. -/
def evalR : List Letter → Nat → Nat
  | [], _ => 0
  | s :: r, u => (s.val u).toNat + 2 * evalR r u

/-- The evaluation at `u` of the word `w` (leftmost letter first), read leftward from its last
letter. -/
def evalW (w : List Letter) (u : Nat) : Nat := evalR w.reverse u

theorem toNat_add_two_mul_div (b : Bool) (e : Nat) : (b.toNat + 2 * e) / 2 = e := by
  cases b
  · show (0 + 2 * e) / 2 = e; omega
  · show (1 + 2 * e) / 2 = e; omega

theorem toNat_add_two_mul_testBit_zero (b : Bool) (e : Nat) : (b.toNat + 2 * e).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b
  · show decide ((0 + 2 * e) % 2 = 1) = false; exact decide_eq_false (by omega)
  · show decide ((1 + 2 * e) % 2 = 1) = true; exact decide_eq_true (by omega)

theorem testBit_evalR (u : Nat) :
    ∀ (r : List Letter) (j : Nat), (evalR r u).testBit j = (r.getD j .zero).val u
  | [], j => by rw [evalR, Nat.zero_testBit]; rfl
  | s :: r, 0 => by rw [evalR, toNat_add_two_mul_testBit_zero]; rfl
  | s :: r, j + 1 => by
    rw [evalR, Nat.testBit_succ, toNat_add_two_mul_div, testBit_evalR u r j]; rfl

/-- **The evaluation at `u` is the word on a white background**: cell `-j` holds letter `j` from
the right end, evaluated at `u`, and every other cell is white. -/
theorem row_evalW (w : List Letter) (u j : Nat) :
    row (evalW w u) (-(j : Int)) = (w.reverse.getD j .zero).val u := by
  rw [row_neg, evalW, testBit_evalR]

/-- The lifted seed: at time `t`, cell `p` holds the Boolean function `u ↦ evol (row (evalW w u)) t p`
of the point `u` (rule 30 acts pointwise on the evaluations; the paper's Proposition 2.8). The word
`w` occupies the positions `1 - w.length, …, 0` (`row_evalW`). -/
def lifted (w : List Letter) (t : Nat) (p : Int) (u : Nat) : Bool := evol (row (evalW w u)) t p

/-- The seed `w` in `k` variables is complete if every Boolean function of the `k` variables, a map
`g` on the points `u < 2 ^ k`, appears in some cell. -/
def Complete (w : List Letter) (k : Nat) : Prop :=
  ∀ g : Nat → Bool, ∃ (t : Nat) (p : Int), ∀ u, u < 2 ^ k → lifted w t p u = g u

/-- `w` is a simple seed in the variables `0, …, k - 1` on the white background, the variables in
order: each variable occurs once, in this order, and neither end is `0` (the words of the paper's
survey, Section 4.1). -/
def Simple (k : Nat) (w : List Letter) : Prop :=
  w.filterMap Letter.idx = List.range k ∧ w.head? ≠ some .zero ∧ w.getLast? ≠ some .zero

instance (k : Nat) (w : List Letter) : Decidable (Simple k w) :=
  inferInstanceAs (Decidable (w.filterMap Letter.idx = List.range k ∧ w.head? ≠ some .zero ∧
    w.getLast? ≠ some .zero))

/-- The lifted diagram in the frame: cell `t - i` at time `t` holds `u ↦` bit `i` of
`Φ^t(evalW w u)`. -/
theorem lifted_eq (w : List Letter) (t i u : Nat) :
    lifted w t ((t : Int) - i) u = (orbit (evalW w u) t).testBit i :=
  evol_row _ t i

/-- Cells right of the light cone are white. -/
theorem lifted_white (w : List Letter) (t : Nat) (p : Int) (hp : (t : Int) < p) (u : Nat) :
    lifted w t p u = false :=
  evol_row_white _ t p hp

/-! ## Certificates -/

/-- `g` is not the function at depth `i` and time `t`. -/
abbrev Misses (w : List Letter) (k : Nat) (g : Nat → Bool) (t i : Nat) : Prop :=
  ¬ ∀ u, u < 2 ^ k → (orbit (evalW w u) t).testBit i = g u

-- Index arithmetic, kept out of the large contexts below (where `omega` would build a proof
-- through `Classical.choice`).
theorem exists_nat_sub {p : Int} {t : Nat} (h : p ≤ (t : Int)) : ∃ i : Nat, p = (t : Int) - i :=
  ⟨(t - p).toNat, by omega⟩

theorem int_lt_of_not_le {p : Int} {t : Nat} (h : ¬ p ≤ (t : Int)) : (t : Int) < p := by omega

theorem nat_lt_of_not_le {J i : Nat} (h : ¬ J ≤ i) : i < J := by omega

theorem le_six_of_lt {J i : Nat} (hJ : J ≤ 7) (h : i < J) : i ≤ 6 := by omega

theorem exists_eq_add_one {m i : Nat} (h : m + 1 ≤ i) : ∃ j, i = m + j + 1 := ⟨i - m - 1, by omega⟩

theorem exists_eq_add_three {m i : Nat} (h : m + 3 ≤ i) : ∃ j, i = m + (j + 2) + 1 :=
  ⟨i - m - 3, by omega⟩

theorem add_three_eq_one (m j : Nat) : m + (j + 2) + 1 = m + 1 + (j + 1) + 1 := by omega

theorem add_three_eq_two (m j : Nat) : m + (j + 2) + 1 = m + 2 + j + 1 := by omega

/-- **A function missed at all deep cells and at the shallow cells of one period is never
realized.** -/
theorem not_complete_of {w : List Letter} {k J : Nat} (g : Nat → Bool) (hJ : J ≤ 7)
    (hg : ∃ u, u < 2 ^ k ∧ g u = true)
    (hdeep : ∀ t i, J ≤ i → Misses w k g t i)
    (hlow : ∀ i, i < J → ∀ t, t < 64 → Misses w k g t i) :
    ¬ Complete w k := by
  intro hc
  obtain ⟨t, p, hp⟩ := hc g
  by_cases hpt : p ≤ (t : Int)
  · obtain ⟨i, rfl⟩ := exists_nat_sub hpt
    have e : ∀ u, u < 2 ^ k → (orbit (evalW w u) t).testBit i = g u := fun u hu => by
      rw [← lifted_eq]; exact hp u hu
    by_cases hi : J ≤ i
    · exact hdeep t i hi e
    · refine hlow i (nat_lt_of_not_le hi) (t % 64) (Nat.mod_lt _ (by decide)) fun u hu => ?_
      rw [← testBit_orbit_mod_64 _ _ _ (le_six_of_lt hJ (nat_lt_of_not_le hi))]
      exact e u hu
  · obtain ⟨u, hu, hgu⟩ := hg
    have h := hp u hu
    rw [lifted_white w t p (int_lt_of_not_le hpt), hgu] at h
    exact absurd h (by decide)

theorem orbit_zero : ∀ s, orbit 0 s = 0
  | 0 => rfl
  | s + 1 => by rw [orbit_succ, orbit_zero s]; decide

/-- **Clone trap.** An evaluation that is the empty row stays white, so the constant `1` is never
realized. -/
theorem not_complete_zero {w : List Letter} {k u : Nat} (hu : u < 2 ^ k) (h0 : evalW w u = 0) :
    ¬ Complete w k :=
  not_complete_of (J := 0) (fun _ => true) (by decide) ⟨u, hu, rfl⟩
    (fun t i _ e => by
      have h := e u hu
      rw [h0, orbit_zero, Nat.zero_testBit] at h
      exact Bool.false_ne_true h)
    (fun i hi => absurd hi (Nat.not_lt_zero i))

/-- **Pair certificate.** Two evaluations at the same depth offset from one orbit agree at every
cell below that depth. A function that separates them, and is missed at the shallow cells, is never
realized. -/
theorem not_complete_pair {w : List Letter} {k m u v y : Nat} (hu : u < 2 ^ k) (hv : v < 2 ^ k)
    (du : Deeper m (evalW w u) y) (dv : Deeper m (evalW w v) y) (g : Nat → Bool)
    (hg : g u ≠ g v) (hm : m ≤ 6) (hlow : ∀ i, i < m + 1 → ∀ t, t < 64 → Misses w k g t i) :
    ¬ Complete w k := by
  refine not_complete_of g (J := m + 1) (Nat.succ_le_succ hm) ?_ ?_ hlow
  · cases hgu : g u
    · cases hgv : g v
      · rw [hgu, hgv] at hg; exact absurd rfl hg
      · exact ⟨v, hv, hgv⟩
    · exact ⟨u, hu, hgu⟩
  · intro t i hi e
    obtain ⟨j, rfl⟩ := exists_eq_add_one hi
    apply hg
    rw [← e u hu, ← e v hv, du t j, dv t j]

/-- **Step certificate.** Four evaluations at the depth and time offsets `(m, 0)`, `(m, 1)`,
`(m + 1, 0)`, `(m + 2, 0)` from one orbit satisfy the rule-30 step `v₂ = v₁ ⊕ (v₃ ∨ v₄)` at every
cell below depth `m + 2`. A function that breaks it, and is missed at the shallow cells, is never
realized. -/
theorem not_complete_tri {w : List Letter} {k m y u₁ u₂ u₃ u₄ : Nat} (h₁ : u₁ < 2 ^ k)
    (h₂ : u₂ < 2 ^ k) (h₃ : u₃ < 2 ^ k) (h₄ : u₄ < 2 ^ k)
    (d₁ : Deeper m (evalW w u₁) y) (d₂ : Deeper m (evalW w u₂) (Phi y))
    (d₃ : Deeper (m + 1) (evalW w u₃) y) (d₄ : Deeper (m + 2) (evalW w u₄) y)
    (g : Nat → Bool) (hg : g u₂ ≠ xor (g u₁) (g u₃ || g u₄)) (hm : m ≤ 4)
    (hlow : ∀ i, i < m + 3 → ∀ t, t < 64 → Misses w k g t i) :
    ¬ Complete w k := by
  refine not_complete_of g (J := m + 3) (Nat.add_le_add_right hm 3) ?_ ?_ hlow
  · cases e₁ : g u₁
    · cases e₂ : g u₂
      · cases e₃ : g u₃
        · cases e₄ : g u₄
          · rw [e₁, e₂, e₃, e₄] at hg; exact absurd rfl hg
          · exact ⟨u₄, h₄, e₄⟩
        · exact ⟨u₃, h₃, e₃⟩
      · exact ⟨u₂, h₂, e₂⟩
    · exact ⟨u₁, h₁, e₁⟩
  · intro t i hi e
    obtain ⟨j, rfl⟩ := exists_eq_add_three hi
    apply hg
    have r₂ : (orbit (evalW w u₂) t).testBit (m + (j + 2) + 1) = xor ((orbit y t).testBit (j + 3))
        ((orbit y t).testBit (j + 2) || (orbit y t).testBit (j + 1)) := by
      rw [d₂ t (j + 2), orbit_Phi, orbit_succ, show j + 2 + 1 = (j + 1) + 2 from rfl,
        testBit_Phi_add_two]
    have r₁ : (orbit (evalW w u₁) t).testBit (m + (j + 2) + 1) = (orbit y t).testBit (j + 3) :=
      d₁ t (j + 2)
    have r₃ : (orbit (evalW w u₃) t).testBit (m + (j + 2) + 1) = (orbit y t).testBit (j + 2) := by
      rw [add_three_eq_one]; exact d₃ t (j + 1)
    have r₄ : (orbit (evalW w u₄) t).testBit (m + (j + 2) + 1) = (orbit y t).testBit (j + 1) := by
      rw [add_three_eq_two]; exact d₄ t j
    rw [← e u₂ h₂, ← e u₁ h₁, ← e u₃ h₃, ← e u₄ h₄, r₂, r₁, r₃, r₄]

/-! ## The short seeds

Below, `u` codes a point with bit `0` for `a`, bit `1` for `b`, and so on; `Xu` is its evaluation.
In each certificate the separating function is the point function `u ↦ (u = u₀)`. -/

section Short

open Letter

/-! ### Two variables -/

/-- `ab`: the evaluation at `00` is empty. -/
theorem nc_ab : ¬ Complete [a, b] 2 := not_complete_zero (u := 0) (by decide) (by decide)

/-- `a0b`: the evaluation at `00` is empty. -/
theorem nc_a0b : ¬ Complete [a, .zero, b] 2 := not_complete_zero (u := 0) (by decide) (by decide)

/-- `ab1`: `X0 = 1`, `X3 = 7 = Φ 1`, `X2 = 3 = A 1`, `X1 = 5 = A 3`. -/
theorem nc_ab1 : ¬ Complete [a, b, .one] 2 :=
  not_complete_tri (m := 0) (y := 1) (u₁ := 0) (u₂ := 3) (u₃ := 2) (u₄ := 1)
    (by decide) (by decide) (by decide) (by decide)
    (Deeper.of_eq (by decide) (Deeper.refl 1))
    (Deeper.of_eq (by decide) (Deeper.refl (Phi 1)))
    (Deeper.of_eq (by decide) (deeper_A (y := 1) (z := 3) (by decide) (by decide)))
    (Deeper.of_eq (by decide)
      ((deeper_A (y := 3) (z := 5) (by decide) (by decide)).trans
        (deeper_A (y := 1) (z := 3) (by decide) (by decide))))
    (fun u => u == 0) (by decide) (by decide) (by decide +kernel)

/-- `a1b`: `X0 = 2 = D 1` and `X2 = 3 = A 1`. -/
theorem nc_a1b : ¬ Complete [a, .one, b] 2 :=
  not_complete_pair (m := 1) (y := 1) (u := 0) (v := 2) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 1) (z := 2) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 1) (z := 3) (by decide) (by decide)))
    (fun u => u == 0) (by decide) (by decide) (by decide +kernel)

/-- `1ab`: `X0 = 4 = D D 1` and `X1 = 6 = D A 1`. -/
theorem nc_1ab : ¬ Complete [.one, a, b] 2 :=
  not_complete_pair (m := 2) (y := 1) (u := 0) (v := 1) (by decide) (by decide)
    (Deeper.of_eq (by decide)
      ((deeper_two_mul (y := 2) (z := 4) (by decide)).trans
        (deeper_two_mul (y := 1) (z := 2) (by decide))))
    (Deeper.of_eq (by decide)
      ((deeper_two_mul (y := 3) (z := 6) (by decide)).trans
        (deeper_A (y := 1) (z := 3) (by decide) (by decide))))
    (fun u => u == 1) (by decide) (by decide) (by decide +kernel)

/-! ### Three variables -/

theorem nc_abc : ¬ Complete [a, b, c] 3 := not_complete_zero (u := 0) (by decide) (by decide)

theorem nc_ab0c : ¬ Complete [a, b, .zero, c] 3 :=
  not_complete_zero (u := 0) (by decide) (by decide)

theorem nc_a0bc : ¬ Complete [a, .zero, b, c] 3 :=
  not_complete_zero (u := 0) (by decide) (by decide)

/-- `abc1`: `X0 = 1`, `X6 = 7 = Φ 1`, `X4 = 3 = A 1`, `X2 = 5 = A 3`. -/
theorem nc_abc1 : ¬ Complete [a, b, c, .one] 3 :=
  not_complete_tri (m := 0) (y := 1) (u₁ := 0) (u₂ := 6) (u₃ := 4) (u₄ := 2)
    (by decide) (by decide) (by decide) (by decide)
    (Deeper.of_eq (by decide) (Deeper.refl 1))
    (Deeper.of_eq (by decide) (Deeper.refl (Phi 1)))
    (Deeper.of_eq (by decide) (deeper_A (y := 1) (z := 3) (by decide) (by decide)))
    (Deeper.of_eq (by decide)
      ((deeper_A (y := 3) (z := 5) (by decide) (by decide)).trans
        (deeper_A (y := 1) (z := 3) (by decide) (by decide))))
    (fun u => u == 0) (by decide) (by decide) (by decide +kernel)

/-- `ab1c`: `X0 = 2 = D 1` and `X4 = 3 = A 1`. -/
theorem nc_ab1c : ¬ Complete [a, b, .one, c] 3 :=
  not_complete_pair (m := 1) (y := 1) (u := 0) (v := 4) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 1) (z := 2) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 1) (z := 3) (by decide) (by decide)))
    (fun u => u == 0) (by decide) (by decide) (by decide +kernel)

/-- `a1bc`: `X3 = 14 = D 7` and `X5 = 13 = A 7`, with `7 = Φ 1`. -/
theorem nc_a1bc : ¬ Complete [a, .one, b, c] 3 :=
  not_complete_pair (m := 1) (y := 7) (u := 3) (v := 5) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 7) (z := 14) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 7) (z := 13) (by decide) (by decide)))
    (fun u => u == 3) (by decide) (by decide) (by decide +kernel)

/-- `1abc`: `X3 = 14 = D 7` and `X5 = 13 = A 7`. -/
theorem nc_1abc : ¬ Complete [.one, a, b, c] 3 :=
  not_complete_pair (m := 1) (y := 7) (u := 3) (v := 5) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 7) (z := 14) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 7) (z := 13) (by decide) (by decide)))
    (fun u => u == 3) (by decide) (by decide) (by decide +kernel)

/-! ### Four variables -/

theorem nc_abcd : ¬ Complete [a, b, c, d] 4 := not_complete_zero (u := 0) (by decide) (by decide)

theorem nc_abc0d : ¬ Complete [a, b, c, .zero, d] 4 :=
  not_complete_zero (u := 0) (by decide) (by decide)

theorem nc_ab0cd : ¬ Complete [a, b, .zero, c, d] 4 :=
  not_complete_zero (u := 0) (by decide) (by decide)

theorem nc_a0bcd : ¬ Complete [a, .zero, b, c, d] 4 :=
  not_complete_zero (u := 0) (by decide) (by decide)

/-- `abcd1`: `X0 = 1`, `X12 = 7 = Φ 1`, `X8 = 3 = A 1`, `X4 = 5 = A 3`. At every cell below depth
`2`, the values at `0000, 0011, 0001, 0010` (written `abcd`) obey `v₂ = v₁ ⊕ (v₃ ∨ v₄)`, so the
function true only at `0000` never appears. -/
theorem nc_abcd1 : ¬ Complete [a, b, c, d, .one] 4 :=
  not_complete_tri (m := 0) (y := 1) (u₁ := 0) (u₂ := 12) (u₃ := 8) (u₄ := 4)
    (by decide) (by decide) (by decide) (by decide)
    (Deeper.of_eq (by decide) (Deeper.refl 1))
    (Deeper.of_eq (by decide) (Deeper.refl (Phi 1)))
    (Deeper.of_eq (by decide) (deeper_A (y := 1) (z := 3) (by decide) (by decide)))
    (Deeper.of_eq (by decide)
      ((deeper_A (y := 3) (z := 5) (by decide) (by decide)).trans
        (deeper_A (y := 1) (z := 3) (by decide) (by decide))))
    (fun u => u == 0) (by decide) (by decide) (by decide +kernel)

/-- `abc1d`: `X0 = 2 = D 1` and `X8 = 3 = A 1` agree below depth `1`. -/
theorem nc_abc1d : ¬ Complete [a, b, c, .one, d] 4 :=
  not_complete_pair (m := 1) (y := 1) (u := 0) (v := 8) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 1) (z := 2) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 1) (z := 3) (by decide) (by decide)))
    (fun u => u == 0) (by decide) (by decide) (by decide +kernel)

/-- `ab1cd`: `X6 = 14 = D 7` and `X10 = 13 = A 7`. -/
theorem nc_ab1cd : ¬ Complete [a, b, .one, c, d] 4 :=
  not_complete_pair (m := 1) (y := 7) (u := 6) (v := 10) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 7) (z := 14) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 7) (z := 13) (by decide) (by decide)))
    (fun u => u == 6) (by decide) (by decide) (by decide +kernel)

/-- `a1bcd`: `X6 = 14 = D 7` and `X10 = 13 = A 7`. -/
theorem nc_a1bcd : ¬ Complete [a, .one, b, c, d] 4 :=
  not_complete_pair (m := 1) (y := 7) (u := 6) (v := 10) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 7) (z := 14) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 7) (z := 13) (by decide) (by decide)))
    (fun u => u == 6) (by decide) (by decide) (by decide +kernel)

/-- `1abcd`: `X4 = 18 = D 9` and `X12 = 19 = A 9`; the root `9` is not `Φ` of a row. -/
theorem nc_1abcd : ¬ Complete [.one, a, b, c, d] 4 :=
  not_complete_pair (m := 1) (y := 9) (u := 4) (v := 12) (by decide) (by decide)
    (Deeper.of_eq (by decide) (deeper_two_mul (y := 9) (z := 18) (by decide)))
    (Deeper.of_eq (by decide) (deeper_A (y := 9) (z := 19) (by decide) (by decide)))
    (fun u => u == 4) (by decide) (by decide) (by decide +kernel)

/-- The simple seeds of length at most `3` in two ordered variables. -/
def short2 : List (List Letter) := [[a, b], [a, b, .one], [a, .zero, b], [a, .one, b], [.one, a, b]]

/-- The simple seeds of length at most `4` in three ordered variables. -/
def short3 : List (List Letter) :=
  [[a, b, c], [a, b, c, .one], [a, b, .zero, c], [a, b, .one, c], [a, .zero, b, c],
    [a, .one, b, c], [.one, a, b, c]]

/-- The simple seeds of length at most `5` in four ordered variables. -/
def short4 : List (List Letter) :=
  [[a, b, c, d], [a, b, c, d, .one], [a, b, c, .zero, d], [a, b, c, .one, d], [a, b, .zero, c, d],
    [a, b, .one, c, d], [a, .zero, b, c, d], [a, .one, b, c, d], [.one, a, b, c, d]]

theorem not_complete_short2 : ∀ w ∈ short2, ¬ Complete w 2 :=
  List.forall_mem_cons.2 ⟨nc_ab, List.forall_mem_cons.2 ⟨nc_ab1, List.forall_mem_cons.2 ⟨nc_a0b,
    List.forall_mem_cons.2 ⟨nc_a1b, List.forall_mem_cons.2 ⟨nc_1ab, fun _ h => nomatch h⟩⟩⟩⟩⟩

theorem not_complete_short3 : ∀ w ∈ short3, ¬ Complete w 3 :=
  List.forall_mem_cons.2 ⟨nc_abc, List.forall_mem_cons.2 ⟨nc_abc1,
    List.forall_mem_cons.2 ⟨nc_ab0c, List.forall_mem_cons.2 ⟨nc_ab1c,
    List.forall_mem_cons.2 ⟨nc_a0bc, List.forall_mem_cons.2 ⟨nc_a1bc,
    List.forall_mem_cons.2 ⟨nc_1abc, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

theorem not_complete_short4 : ∀ w ∈ short4, ¬ Complete w 4 :=
  List.forall_mem_cons.2 ⟨nc_abcd, List.forall_mem_cons.2 ⟨nc_abcd1,
    List.forall_mem_cons.2 ⟨nc_abc0d, List.forall_mem_cons.2 ⟨nc_abc1d,
    List.forall_mem_cons.2 ⟨nc_ab0cd, List.forall_mem_cons.2 ⟨nc_ab1cd,
    List.forall_mem_cons.2 ⟨nc_a0bcd, List.forall_mem_cons.2 ⟨nc_a1bcd,
    List.forall_mem_cons.2 ⟨nc_1abcd, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Short

/-! ## The enumeration -/

/-- The letters of a seed in `k` variables. -/
def alph (k : Nat) : List Letter := .zero :: .one :: (List.range k).map .var

/-- `allWords l p n`: the test `p` passes on every word of length at most `n` over `l`. The words
are visited letter by letter, so the kernel never builds the list of all words. -/
def allWords (l : List Letter) (p : List Letter → Bool) : Nat → Bool
  | 0 => p []
  | n + 1 => p [] && l.all fun s => allWords l (fun w => p (s :: w)) n

theorem allWords_spec (l : List Letter) :
    ∀ (n : Nat) (p : List Letter → Bool), allWords l p n = true →
      ∀ w : List Letter, w.length ≤ n → (∀ s ∈ w, s ∈ l) → p w = true
  | 0, _, h, [], _, _ => h
  | 0, _, _, _ :: _, hl, _ => absurd hl (by rw [List.length_cons]; omega)
  | n + 1, p, h, [], _, _ => by
    rw [allWords, Bool.and_eq_true] at h
    exact h.1
  | n + 1, p, h, s :: w, hl, hs => by
    rw [allWords, Bool.and_eq_true, List.all_eq_true] at h
    refine allWords_spec l n (fun w => p (s :: w)) (h.2 s (hs s List.mem_cons_self)) w ?_
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons] at hl
    omega

theorem mem_alph_of_simple {k : Nat} {w : List Letter} (h : Simple k w) : ∀ s ∈ w, s ∈ alph k := by
  intro s hs
  match s with
  | .zero => exact List.mem_cons_self
  | .one => exact List.mem_cons_of_mem _ List.mem_cons_self
  | .var i =>
    have hi : i ∈ w.filterMap Letter.idx := List.mem_filterMap.2 ⟨.var i, hs, rfl⟩
    rw [h.1, List.mem_range] at hi
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

/-- An exhaustive check: every simple word of length at most `3` in two variables is in `short2`. -/
theorem short_cover2 : allWords (alph 2) (fun w => decide (Simple 2 w → w ∈ short2)) 3 = true := by
  decide +kernel

/-- Every simple word of length at most `4` in three variables is in `short3`. -/
theorem short_cover3 : allWords (alph 3) (fun w => decide (Simple 3 w → w ∈ short3)) 4 = true := by
  decide +kernel

/-- Every simple word of length at most `5` in four variables is in `short4` (`9331` words). -/
theorem short_cover4 : allWords (alph 4) (fun w => decide (Simple 4 w → w ∈ short4)) 5 = true := by
  decide +kernel

/-- **No short simple seed is complete.** For `k = 2, 3, 4`, no simple seed in `k` ordered variables
of length at most `k + 1` on the white background is complete under rule 30. The paper's complete
seeds `ab11`, `1abc1`, `abc11d` have length `k + 2`, so `k + 2` is the least length. -/
theorem not_complete_short {k : Nat} (hk : 2 ≤ k ∧ k ≤ 4) {w : List Letter} (hw : Simple k w)
    (hl : w.length ≤ k + 1) : ¬ Complete w k := by
  have hs := mem_alph_of_simple hw
  obtain ⟨h2, h4⟩ := hk
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl
  · exact not_complete_short2 w (of_decide_eq_true (allWords_spec _ 3 _ short_cover2 w hl hs) hw)
  · exact not_complete_short3 w (of_decide_eq_true (allWords_spec _ 4 _ short_cover3 w hl hs) hw)
  · exact not_complete_short4 w (of_decide_eq_true (allWords_spec _ 5 _ short_cover4 w hl hs) hw)

/-! ## Completeness from a table of witnesses -/

/-- The truth table of `g` on the points `j, …, j + n - 1`, as a number: bit `u` is `g (j + u)`. -/
def table (g : Nat → Bool) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (g j).toNat + 2 * table g (j + 1) n

theorem testBit_table (g : Nat → Bool) :
    ∀ (n j u : Nat), u < n → (table g j n).testBit u = g (j + u)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, 0, _ => by rw [table, toNat_add_two_mul_testBit_zero, Nat.add_zero]
  | n + 1, j, u + 1, h => by
    rw [table, Nat.testBit_succ, toNat_add_two_mul_div, testBit_table g n (j + 1) u (by omega),
      show j + 1 + u = j + (u + 1) by omega]

theorem table_lt (g : Nat → Bool) : ∀ (n j : Nat), table g j n < 2 ^ n
  | 0, _ => by show 0 < 1; decide
  | n + 1, j => by
    have h := table_lt g n (j + 1)
    rw [table, Nat.pow_succ]
    cases g j
    · show 0 + 2 * table g (j + 1) n < 2 ^ n * 2; omega
    · show 1 + 2 * table g (j + 1) n < 2 ^ n * 2; omega

/-- **Completeness from a table of witnesses.** If for every truth table `n` the cell at depth `I n`
and time `T n` holds the function with truth table `n`, the seed is complete. -/
theorem complete_of_table {w : List Letter} {k : Nat} (T I : Nat → Nat)
    (h : ∀ n, n < 2 ^ 2 ^ k → ∀ u, u < 2 ^ k →
      (orbit (evalW w u) (T n)).testBit (I n) = n.testBit u) :
    Complete w k := by
  intro g
  refine ⟨T (table g 0 (2 ^ k)), (T (table g 0 (2 ^ k)) : Int) - I (table g 0 (2 ^ k)),
    fun u hu => ?_⟩
  rw [lifted_eq, h _ (table_lt g _ 0) u hu, testBit_table g _ 0 u hu, Nat.zero_add]

section Least

open Letter

/-- The first cell (time, depth) of each of the `16` functions in the diagram of `ab11`, by truth
table (bit `u` of the index is the value at the point `u = a + 2b`). -/
def witAb11 : List (Nat × Nat) :=
  [(0, 4), (5, 6), (5, 4), (1, 2), (6, 8), (1, 3), (2, 3), (3, 4), (6, 7), (2, 4), (0, 3), (5, 5),
   (0, 2), (6, 9), (1, 4), (0, 0)]

/-- The first cell (time, depth) of each of the `256` functions in the diagram of `1abc1`. -/
def wit1abc1 : List (Nat × Nat) :=
  [(0, 5), (16, 15), (21, 7), (22, 14), (30, 24), (37, 46), (24, 16), (29, 18), (21, 15), (25, 9),
   (26, 17), (11, 10), (13, 16), (22, 26), (37, 18), (1, 1), (7, 11), (1, 4), (20, 9), (16, 25),
   (27, 28), (27, 23), (16, 20), (27, 22), (44, 35), (15, 12), (43, 10), (13, 11), (8, 10),
   (20, 17), (7, 6), (35, 38), (17, 27), (4, 6), (23, 29), (15, 20), (7, 8), (14, 15), (21, 18),
   (12, 15), (25, 29), (29, 34), (34, 21), (25, 18), (26, 16), (11, 6), (42, 48), (7, 9), (6, 5),
   (15, 18), (22, 9), (1, 2), (26, 26), (12, 14), (33, 27), (43, 14), (23, 15), (28, 9), (11, 8),
   (12, 16), (4, 4), (24, 18), (6, 7), (13, 9), (27, 31), (43, 37), (23, 10), (18, 15), (14, 21),
   (27, 20), (5, 8), (24, 27), (7, 4), (23, 28), (29, 10), (43, 46), (40, 23), (16, 11), (24, 26),
   (11, 14), (19, 21), (41, 51), (25, 21), (24, 22), (19, 25), (39, 40), (1, 3), (3, 7), (4, 5),
   (31, 29), (8, 7), (9, 12), (37, 32), (5, 6), (15, 14), (43, 54), (9, 8), (19, 18), (12, 7),
   (27, 8), (8, 12), (29, 13), (2, 4), (19, 10), (14, 6), (2, 3), (19, 20), (30, 9), (21, 24),
   (32, 17), (25, 30), (9, 13), (18, 23), (9, 9), (15, 11), (21, 27), (12, 10), (13, 8), (36, 17),
   (11, 9), (14, 13), (29, 25), (11, 13), (20, 7), (37, 28), (15, 16), (18, 13), (23, 8), (22, 8),
   (17, 13), (21, 20), (12, 17), (26, 8), (7, 7), (29, 20), (35, 31), (10, 9), (28, 36), (8, 9),
   (3, 4), (16, 21), (11, 7), (31, 39), (18, 16), (6, 9), (18, 10), (16, 10), (27, 27), (10, 13),
   (3, 3), (18, 11), (12, 8), (11, 11), (9, 7), (31, 26), (6, 8), (22, 30), (15, 17), (13, 6),
   (31, 12), (44, 54), (12, 12), (24, 12), (14, 14), (14, 11), (6, 4), (31, 18), (9, 10), (2, 5),
   (34, 27), (0, 3), (6, 6), (25, 33), (22, 20), (34, 42), (40, 32), (21, 21), (9, 11), (16, 9),
   (10, 14), (18, 20), (30, 10), (20, 12), (20, 22), (4, 7), (17, 12), (26, 23), (8, 8), (13, 17),
   (19, 15), (42, 24), (22, 25), (12, 13), (5, 7), (14, 9), (8, 6), (30, 15), (24, 15), (29, 17),
   (3, 5), (12, 9), (32, 33), (20, 11), (14, 18), (0, 2), (19, 22), (18, 18), (14, 19), (39, 32),
   (19, 12), (5, 4), (25, 16), (13, 14), (35, 40), (10, 10), (26, 30), (29, 16), (30, 18), (14, 16),
   (25, 26), (22, 18), (7, 5), (15, 15), (15, 22), (19, 17), (30, 19), (12, 6), (27, 26), (27, 11),
   (22, 19), (5, 5), (12, 11), (32, 28), (36, 33), (17, 22), (14, 8), (10, 12), (14, 12), (3, 6),
   (10, 15), (0, 1), (34, 34), (29, 35), (26, 9), (27, 12), (34, 38), (24, 28), (26, 10), (26, 18),
   (25, 31), (23, 30), (23, 16), (23, 24), (22, 7), (39, 33), (0, 0)]

/-- `ab11` is complete: all `16` functions appear by time `6` (the paper's Table 2). -/
theorem complete_ab11 : Complete [a, b, .one, .one] 2 :=
  complete_of_table (fun n => (witAb11.getD n (0, 0)).1) (fun n => (witAb11.getD n (0, 0)).2)
    (by decide +kernel)

/-- `1abc1` is complete: all `256` functions appear by time `44` (the paper's Table 2). -/
theorem complete_1abc1 : Complete [.one, a, b, c, .one] 3 :=
  complete_of_table (fun n => (wit1abc1.getD n (0, 0)).1) (fun n => (wit1abc1.getD n (0, 0)).2)
    (by decide +kernel)

/-- **Two variables: the least length of a complete simple rule-30 seed on the white background
is `4`.** -/
theorem least_length_two : Simple 2 [a, b, .one, .one] ∧ Complete [a, b, .one, .one] 2 ∧
    ∀ w, Simple 2 w → w.length ≤ 3 → ¬ Complete w 2 :=
  ⟨by decide, complete_ab11, fun _ hw hl => not_complete_short ⟨Nat.le_refl 2, by decide⟩ hw hl⟩

/-- **Three variables: the least length is `5`.** -/
theorem least_length_three : Simple 3 [.one, a, b, c, .one] ∧ Complete [.one, a, b, c, .one] 3 ∧
    ∀ w, Simple 3 w → w.length ≤ 4 → ¬ Complete w 3 :=
  ⟨by decide, complete_1abc1, fun _ hw hl => not_complete_short ⟨by decide, by decide⟩ hw hl⟩

end Least

end Rule30LiftedShortSeeds
end Ruliology.CellularAutomata
