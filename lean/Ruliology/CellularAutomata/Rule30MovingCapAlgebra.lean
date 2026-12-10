module

public import Ruliology.CellularAutomata.Rule30Ether

/-!
# Moving-cap factorization, bit-extension doubling parity, and wall-agnostic cancellation

For any time-dependent column-`0` wall `wall : Nat → Bool` and any finitely supported initial
right half encoded as `n : Nat`, the driven eastern evolution `numDrive wall n t` agrees bit-for-bit
with `Rule30Ether.drv` (`numDrive_eq_drv`). Dropping the `t` bits nearest the wall leaves
`numDrive wall n t >>> t = rd t n` (`step_factor`, `moving_factor`), where `rd` is one Rule 30 step in
the frame moving right at light speed; the right-hand side does not depend on `wall`.

Extending a finite cap `n` by one low bit `appendBit n b = (n <<< 1) ||| b.toNat` tracks the
accumulated low-pair OR parity `correction n p` (`iterate_append`), giving:

* Wall-shift commutation (`wall_correction`, `corrected_drive`).
* Low-bit XOR equivariance (`xor_one_rd`) and `rd (2 ^ width) n = n` for every `n < 2 ^ width`
  (`power_of_two_return`).
* Odd-correction period doubling (`odd_phase_swap`, `odd_doubles_least_period`), the
  next-extension parity law `correction (appendBit n b) (p + p) = decide (p % 2 = 1) ^^ lowParity n p`
  (`next_correction`), and concrete consecutive-doubling witnesses `4 → 8 → 16` (periods `2, 4, 8`)
  and `32 → 64 → 128` (periods `8, 16, 32`) (`consecutive_doubling_examples`).
* Three wall-agnostic identities that follow from `moving_factor`: aligned return
  (`diagonal_return`), single-bit boundary generation (`wall_flip_boundary`), and mixed
  four-trajectory cancellation (`mixed_wall_flip`).

**Relation to the catalog.** Read from the top bit down, the first `width` bits of a cap
`n < 2 ^ width` evolve under `rd` like the first `width` bits of the right-edge recurrence of
`Rule30GateClocks` with every gate `(· || ·)`, and `correction n p` is the forcing parity that
`Rule30GateClocks.prefixExp` tests over a period when it lifts the period by one bit. So
`power_of_two_return` corresponds to `Rule30GateClocks.prefix_period_iff` with
`Rule30GateClocks.prefixExp_succ_cases`; `odd_phase_swap` and `odd_doubles_least_period` correspond
to `Rule30GateClocks.prefixExp_succ` and `Rule30GateClocks.col_antiperiod`; and `next_correction` is
`Rule30RightEdgeDoublingParity.forcing_parity` for the appended bit (anti-periodic at `p`) and the
old lowest bit (periodic at `p`). These are reproved here for the integer encoding, without
importing those modules. The new part is the wall-independent factorization `moving_factor` and
the identities derived from it.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MovingCapAlgebra

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Ether (drv)

/-- Append a low bit `b` to `n`: `(n <<< 1) ||| b.toNat`. -/
def appendBit (n : Nat) (b : Bool) : Nat := (n <<< 1) ||| b.toNat

/-- One step of the autonomous lightspeed right-quotient map on finitely supported caps. -/
def rdInt (n : Nat) : Nat := n ^^^ ((n >>> 1) ||| (n >>> 2))

/-- `t`-fold iterate of `rdInt`. -/
def rd : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => rdInt (rd t n)

/-- One driven eastern Rule 30 step with column-`0` wall bit `b` on integer-encoded right half `n`. -/
def wide (b : Bool) (n : Nat) : Nat := appendBit n b ^^^ (n ||| (n >>> 1))

/-- Iterated driven eastern Rule 30 evolution under time-dependent column-`0` wall `wall`. -/
def numDrive (wall : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => n
  | t + 1 => wide (wall t) (numDrive wall n t)

/-- Initial right-half tape encoding `n : Nat` on columns `p ≥ 1` (`p = 0` unused by `drv`). -/
def rightTapeOfNat (n : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => n.testBit k

/-- Cumulative XOR of the first `p` low-pair OR readings `(rd k n).testBit 0 || (rd k n).testBit 1`. -/
def correction (n : Nat) : Nat → Bool
  | 0 => false
  | p + 1 => correction n p ^^ ((rd p n).testBit 0 || (rd p n).testBit 1)

/-- Cumulative XOR parity of the lowest bit `(rd k n).testBit 0` for `k < t`. -/
def lowParity (n : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => lowParity n t ^^ (rd t n).testBit 0

/-- `p` is the least positive return period of `n` under `rd`. -/
def LeastReturn (n p : Nat) : Prop :=
  0 < p ∧ rd p n = n ∧ ∀ t : Fin p, 0 < t.val → rd t.val n ≠ n

private theorem append_low (n : Nat) (b : Bool) : (appendBit n b).testBit 0 = b := by
  unfold appendBit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
  simp

private theorem append_high (n : Nat) (b : Bool) (i : Nat) :
    (appendBit n b).testBit (i + 1) = n.testBit i := by
  unfold appendBit
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
  simp

private theorem encode_append (n : Nat) : appendBit (n / 2) (n.testBit 0) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => exact append_low _ _
  | succ i => rw [append_high, Nat.testBit_div_two]

/-- **Bridge to `Rule30Ether.drv`:** Every bit `j` of `numDrive wall n t` equals column `j + 1`
of `Rule30Ether.drv wall (rightTapeOfNat n) t`. -/
theorem numDrive_eq_drv (wall : Nat → Bool) (n : Nat) :
    ∀ t j : Nat, (numDrive wall n t).testBit j = drv wall (rightTapeOfNat n) t (j + 1)
  | 0, j => by simp [numDrive, drv, rightTapeOfNat]
  | t + 1, j => by
    simp only [numDrive, wide, drv, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
    cases j with
    | zero =>
      rw [append_low, Rule30Ether.drv_col0, numDrive_eq_drv wall n t 0, numDrive_eq_drv wall n t 1]
      rfl
    | succ j' =>
      rw [append_high, Nat.add_comm 1 (j' + 1), numDrive_eq_drv wall n t j',
          numDrive_eq_drv wall n t (j' + 1), numDrive_eq_drv wall n t (j' + 2)]
      rfl

private theorem rdInt_append (n : Nat) (b : Bool) :
    rdInt (appendBit n b) = appendBit (rdInt n) (b ^^ (n.testBit 0 || n.testBit 1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp only [rdInt, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_zero,
      append_low, append_high]
  | succ i =>
    simp only [rdInt, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
      Nat.add_comm 1 (i + 1), Nat.add_comm 2 (i + 1), Nat.add_comm 1 i, Nat.add_comm 2 i,
      show i + 1 + 2 = i + 2 + 1 by omega, append_high]

/-- One driven step factors as `rdInt n` above a single newly created low bit. -/
theorem step_factor (n : Nat) (b : Bool) :
    wide b n = appendBit (rdInt n) (b ^^ (n.testBit 0 || n.testBit 1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    change (appendBit n b ^^^ (n ||| (n >>> 1))).testBit 0 = _
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, append_low, append_low]
  | succ i =>
    change (appendBit n b ^^^ (n ||| (n >>> 1))).testBit (i + 1) = _
    simp [rdInt, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, append_high,
      show 1 + (i + 1) = 2 + i by omega, Nat.add_comm 1 i]

private theorem wide_shift_one (b : Bool) (n : Nat) : wide b n >>> 1 = rdInt n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, step_factor, Nat.add_comm 1 i, append_high]

/-- **Moving-cap factorization:** Shifting `numDrive wall n t` right by `t` gives `rd t n`, which
does not depend on the wall history `wall`. -/
theorem moving_factor (wall : Nat → Bool) (n : Nat) :
    ∀ t : Nat, numDrive wall n t >>> t = rd t n
  | 0 => rfl
  | t + 1 => by
    have hsh : ∀ x : Nat, x >>> (t + 1) = (x >>> 1) >>> t := fun x => by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      congr 1; omega
    have hcomm : ∀ k m : Nat, rdInt (m >>> k) = (rdInt m) >>> k := fun k m => by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [rdInt, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
      congr 1; congr 1
      · congr 1; omega
      · congr 1; omega
    have hstep : (numDrive wall n (t + 1)) >>> (t + 1) = rdInt (numDrive wall n t >>> t) := by
      rw [numDrive, hsh, wide_shift_one, hcomm]
    rw [hstep, moving_factor wall n t, rd]

/-- **Bit-extension iteration law:** Iterating `rd` on `appendBit n b` appends `b ^^ correction n p`
below `rd p n`. -/
theorem iterate_append (p n : Nat) (b : Bool) :
    rd p (appendBit n b) = appendBit (rd p n) (b ^^ correction n p) := by
  induction p with
  | zero => simp [rd, correction]
  | succ p ih =>
    simp only [rd, ih, rdInt_append, correction, Bool.xor_assoc]

private theorem driven_eq (n : Nat) (b : Bool) : wide b n = rdInt (appendBit n b) := by
  rw [step_factor, rdInt_append]

private theorem iterate_commutes (p n : Nat) : rd p (rdInt n) = rdInt (rd p n) := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [rd, ih]

/-- Translating a finite cap by `p` along its moving orbit shifts the wall bit by `correction n p`. -/
theorem wall_correction (p n : Nat) (b : Bool) :
    rd p (wide b n) = wide (b ^^ correction n p) (rd p n) := by
  rw [driven_eq, iterate_commutes, iterate_append, ← driven_eq]

/-- Across an entire driven trajectory, translating by `p` shifts each wall bit `wall k` by
`correction (numDrive wall n k) p`. -/
theorem corrected_drive (wall : Nat → Bool) (p n : Nat) :
    ∀ t : Nat, rd p (numDrive wall n t) =
      numDrive (fun k => wall k ^^ correction (numDrive wall n k) p) (rd p n) t
  | 0 => rfl
  | t + 1 => by simp only [numDrive, wall_correction, corrected_drive wall p n t]

private theorem rd_add (a b n : Nat) : rd (a + b) n = rd b (rd a n) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [show a + (b + 1) = a + b + 1 by omega, rd, ih, rd]

private theorem complement_append (n t : Nat) (b : Bool) :
    rd t (appendBit n (!b)) = rd t (appendBit n b) ^^^ 1 := by
  rw [iterate_append, iterate_append]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, append_low, append_low]
    cases b <;> cases correction n t <;> rfl
  | succ i =>
    rw [Nat.testBit_xor, append_high, append_high,
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : i + 1 ≠ 0))]
    simp

/-- **Low-bit XOR equivariance:** Flipping bit `0` of `n` commutes with every iterate `rd t`. -/
theorem xor_one_rd (n t : Nat) : rd t (n ^^^ 1) = rd t n ^^^ 1 := by
  have flip := complement_append (n / 2) 0 (n.testBit 0)
  change appendBit (n / 2) (!n.testBit 0) = appendBit (n / 2) (n.testBit 0) ^^^ 1 at flip
  rw [encode_append n] at flip
  rw [← flip, complement_append, encode_append]

/-- **Universal power-of-two return:** Every `n < 2 ^ width` returns under `rd (2 ^ width)`. -/
theorem power_of_two_return (width n : Nat) (fit : n < 2 ^ width) : rd (2 ^ width) n = n := by
  induction width generalizing n with
  | zero =>
    have zero : n = 0 := by omega
    subst n
    rfl
  | succ width ih =>
    let q := n / 2
    let b := n.testBit 0
    let p := 2 ^ width
    have h : rd p q = q := ih q (by
      rw [Nat.pow_succ] at fit
      dsimp [q]
      omega)
    have step (c : Bool) : rd p (appendBit q c) = appendBit q (c ^^ correction q p) := by
      rw [iterate_append, h]
    rw [show 2 ^ (width + 1) = p + p by rw [Nat.pow_succ]; dsimp [p]; omega,
        ← encode_append n, rd_add, step, step]
    change appendBit q ((b ^^ correction q p) ^^ correction q p) = appendBit q b
    cases b <;> cases correction q p <;> rfl

/-- An odd correction over a return period `p` swaps the two bit extensions and gives period `2 * p`. -/
theorem odd_phase_swap (p n : Nat) (b : Bool) (returning : rd p n = n)
    (odd : correction n p = true) :
    rd p (appendBit n b) = appendBit n (!b) ∧
      rd (p + p) (appendBit n b) = appendBit n b := by
  have swap (c : Bool) : rd p (appendBit n c) = appendBit n (!c) := by
    rw [iterate_append, returning, odd]
    cases c <;> rfl
  refine ⟨swap b, ?_⟩
  rw [rd_add, swap b, swap (!b), Bool.not_not]

/-- When `n` has least positive return period `p` and odd correction, `appendBit n b` has least
positive return period `p + p`. -/
theorem odd_doubles_least_period (p n : Nat) (b : Bool) (returning : rd p n = n)
    (least : ∀ q, 0 < q → q < p → rd q n ≠ n) (odd : correction n p = true) :
    rd (p + p) (appendBit n b) = appendBit n b ∧
      ∀ q, 0 < q → q < p + p → rd q (appendBit n b) ≠ appendBit n b := by
  have swap := odd_phase_swap p n b returning odd
  refine ⟨swap.2, fun q positive small returns => ?_⟩
  have upper : rd q n = n := by
    rw [iterate_append] at returns
    apply Nat.eq_of_testBit_eq
    intro i
    simpa only [append_high] using congrArg (fun x : Nat => x.testBit (i + 1)) returns
  by_cases low : q < p
  · exact least q positive low upper
  by_cases equal : q = p
  · subst q
    have mismatch := congrArg (fun x : Nat => x.testBit 0) (swap.1.symm.trans returns)
    simp only [append_low] at mismatch
    cases b <;> contradiction
  rw [show q = p + (q - p) by omega, rd_add, returning] at upper
  exact least (q - p) (by omega) (by omega) upper

private theorem paired_or (n : Nat) (b : Bool) (p t : Nat)
    (returns : rd p n = n) (odd : correction n p = true) :
    (((rd (p + t) (appendBit n b)).testBit 0 || (rd (p + t) (appendBit n b)).testBit 1) ^^
     ((rd t (appendBit n b)).testBit 0 || (rd t (appendBit n b)).testBit 1)) =
      !(rd t n).testBit 0 := by
  rw [rd_add, (odd_phase_swap p n b returns odd).1]
  simp only [iterate_append, append_low, append_high]
  cases b <;> cases correction n t <;> cases (rd t n).testBit 0 <;> rfl

private theorem shuffle_bool (a b c d e : Bool) :
    (((a ^^ b) ^^ c) ^^ (d ^^ e)) = (((a ^^ c) ^^ d) ^^ (b ^^ e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem parity_succ_bool (n : Nat) (b : Bool) :
    (decide ((n + 1) % 2 = 1) ^^ b) = (decide (n % 2 = 1) ^^ !b) := by
  have eq : ((n + 1) % 2 = 1) ↔ ¬(n % 2 = 1) := by omega
  simp only [eq, decide_not]
  cases b <;> cases decide (n % 2 = 1) <;> rfl

/-- **Next-extension doubling parity law:** When `n` returns at `p` with odd correction, the next
extension's correction over `p + p` equals `decide (p % 2 = 1) ^^ lowParity n p`. -/
theorem next_correction (n p : Nat) (b : Bool)
    (returns : rd p n = n) (odd : correction n p = true) :
    correction (appendBit n b) (p + p) = (decide (p % 2 = 1) ^^ lowParity n p) := by
  have accumulate (t : Nat) :
      ((correction (appendBit n b) (p + t) ^^ correction (appendBit n b) p) ^^
        correction (appendBit n b) t) = (decide (t % 2 = 1) ^^ lowParity n t) := by
    induction t with
    | zero => simp [correction, lowParity]
    | succ t ih =>
      rw [show p + (t + 1) = p + t + 1 by omega]
      simp only [correction, lowParity]
      rw [shuffle_bool, paired_or n b p t returns odd, ih, parity_succ_bool]
      generalize decide (t % 2 = 1) = a
      generalize lowParity n t = c
      generalize (rd t n).testBit 0 = d
      cases a <;> cases c <;> cases d <;> rfl
  simpa only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using accumulate p

/-- **Concrete consecutive-doubling witnesses:** Two consecutive zero-bit extensions double the
least return period twice in a row from both `4` (`2 → 4 → 8`) and `32` (`8 → 16 → 32`). -/
theorem consecutive_doubling_examples :
    LeastReturn 4 2 ∧ LeastReturn (appendBit 4 false) 4 ∧
      LeastReturn (appendBit (appendBit 4 false) false) 8 ∧
    LeastReturn 32 8 ∧ LeastReturn (appendBit 32 false) 16 ∧
      LeastReturn (appendBit (appendBit 32 false) false) 32 := by
  unfold LeastReturn
  decide +kernel

/-- **Aligned diagonal return:** At any return period `p` of `n` under `rd`, removing the `p`-cell
spatial advance aligns the moving caps of two trajectories with arbitrary wall histories `w, v`. -/
theorem diagonal_return (w v : Nat → Bool) (n p t : Nat) (returns : rd p n = n) :
    (((numDrive w n (t + p)) >>> p) ^^^ numDrive v n t) >>> t = 0 := by
  rw [Nat.shiftRight_xor_distrib, ← Nat.shiftRight_add, Nat.add_comm p t,
      moving_factor, moving_factor, Nat.add_comm t p, rd_add, returns, Nat.xor_self]

/-- **Single-bit boundary generation:** Flipping the initial wall bit generates exactly one
differing cell on the moving boundary `>>> t`, regardless of the two subsequent wall histories. -/
theorem wall_flip_boundary (w v : Nat → Bool) (n t : Nat) :
    (numDrive w (wide false n) t ^^^ numDrive v (wide true n) t) >>> t = 1 := by
  have hwide : wide true n = wide false n ^^^ 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      simp only [wide, Nat.testBit_xor, append_low]
      cases (n ||| n >>> 1).testBit 0 <;> rfl
    | succ i =>
      simp only [wide, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, append_high,
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : i + 1 ≠ 0)), Bool.xor_false]
  rw [Nat.shiftRight_xor_distrib, moving_factor, moving_factor, hwide,
      xor_one_rd, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- **Mixed four-trajectory boundary cancellation:** The mixed XOR of two wall-flip pairs vanishes
identically on the moving cap `>>> t` for arbitrary wall histories `a, b, c, d` and seeds `x, y`. -/
theorem mixed_wall_flip (a b c d : Nat → Bool) (x y t : Nat) :
    ((numDrive a (wide false x) t ^^^ numDrive b (wide true x) t) ^^^
      (numDrive c (wide false y) t ^^^ numDrive d (wide true y) t)) >>> t = 0 := by
  rw [Nat.shiftRight_xor_distrib, wall_flip_boundary, wall_flip_boundary, Nat.xor_self]

end Ruliology.CellularAutomata.Rule30MovingCapAlgebra
