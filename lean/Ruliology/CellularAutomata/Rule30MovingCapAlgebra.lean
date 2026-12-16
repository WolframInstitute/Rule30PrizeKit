module

public import Ruliology.CellularAutomata.Rule30Ether
public import Ruliology.CellularAutomata.Rule30GateClocks
public import Ruliology.CellularAutomata.Rule30RightEdgeDoublingParity

/-!
# Moving-cap factorization, bit-extension doubling parity, and wall-agnostic cancellation

For any time-dependent column-`0` wall `wall : Nat → Bool` and any finitely supported initial
right half encoded as `n : Nat`, bit `k` of the driven eastern evolution `numDrive wall n t` is
column `k + 1` of `Rule30Ether.drv wall (rightTapeOfNat n) t` (`numDrive_eq_drv`). Shifting right
by `t` drops the `t` columns `1, …, t` inside the light cone of column `0`; the remaining columns
beyond `t` at time `t` lie outside the light cone of column `0`, do not depend on `wall`, and
evolve autonomously by `rdInt` (`step_factor`, `moving_factor`; see `Rule30LightCone.evol_window`
for the whole-line light-cone theorem).

**Bridge to `Rule30GateClocks` and `Rule30RightEdgeDoublingParity`.** Reading a `width`-bit cap
`n < 2 ^ width` from its top bit down (`topBits width n`), the bits of `rd t n` evolve identically
to the `Rule30GateClocks` right-edge recurrence with every gate `orGate = (· || ·)`
(`rd_eq_gateClocks_col`), `rd p n = n` is equivalent to `Rule30GateClocks.PrefixPer`
(`rd_return_iff_prefixPer`), and the low-pair OR parity `correction n p` coincides with
`Rule30GateClocks.xsum (Rule30GateClocks.force orGate ... width) 0 p` (`correction_eq_xsum_force`).
From this bridge and `Rule30GateClocks` / `Rule30RightEdgeDoublingParity` we derive:

* `power_of_two_return` (`rd (2 ^ width) n = n` for `n < 2 ^ width`), from
  `Rule30GateClocks.prefix_period_iff` and `Rule30GateClocks.prefixExp_succ_cases`.
* `odd_phase_swap` and `odd_doubles_least_period`, from `Rule30GateClocks.prefix_period_iff`,
  `Rule30GateClocks.prefixExp_succ`, and `Rule30GateClocks.col_antiperiod`.
* `next_correction` (`correction (appendBit n b) (p + p) = decide (p % 2 = 1) ^^ lowParity n p`),
  from `Rule30RightEdgeDoublingParity.forcing_parity`.

We also include wall-shift commutation (`wall_correction`, `corrected_drive`), low-bit XOR
equivariance (`xor_one_rd`), concrete consecutive-doubling witnesses (`consecutive_doubling_examples`),
and three wall-agnostic identities derived from `moving_factor`: aligned return (`diagonal_return`),
single-bit boundary generation (`wall_flip_boundary`), and mixed four-trajectory cancellation
(`mixed_wall_flip`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MovingCapAlgebra

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Ether (drv)
open Ruliology.CellularAutomata.Rule30GateClocks
  (col force xsum xsum_mul prefixExp PrefixPer prefixExp_succ prefixExp_succ_cases
   prefix_period_iff col_antiperiod col_step)
open Ruliology.CellularAutomata.Rule30RightEdgeDoublingParity
  (Period AntiPeriod parity forcing_parity)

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

/-- Constant OR gate family for `Rule30GateClocks`. -/
def orGate (_ : Nat) (a b : Bool) : Bool := a || b

/-- Top-down `width`-bit seed of `n` for `Rule30GateClocks`: index `k < width` reads bit
`width - 1 - k` of `n`. -/
def topBits (width n : Nat) (k : Nat) : Bool :=
  if k < width then n.testBit (width - 1 - k) else false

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

/-- **Moving-cap factorization (light-cone independence):** Since bit `k` of `numDrive wall n t`
is column `k + 1` (`numDrive_eq_drv`), shifting right by `t` retains exactly the columns strictly
beyond `t` at time `t`—which lie outside the light cone of column `0`—and shows that they do not
depend on `wall` and evolve autonomously by `rdInt` (`rd t n`). Compare
`Rule30LightCone.evol_window` for the whole-line light-cone statement. -/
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

/-! ## Bridge to `Rule30GateClocks` and `Rule30RightEdgeDoublingParity` -/

private theorem rdInt_testBit_ge {width n : Nat} (fit : n < 2 ^ width) {i : Nat} (hi : width ≤ i) :
    (rdInt n).testBit i = false := by
  simp only [rdInt, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
  have h0 : n < 2 ^ i := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) hi)
  have h1 : n < 2 ^ (1 + i) := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : n < 2 ^ (2 + i) := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow h0, Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  rfl

private theorem rdInt_lt_two_pow {width n : Nat} (fit : n < 2 ^ width) : rdInt n < 2 ^ width := by
  have h1 : n >>> 1 < 2 ^ width := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fit
  have h2 : n >>> 2 < 2 ^ width := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fit
  exact Nat.xor_lt_two_pow fit (Nat.or_lt_two_pow h1 h2)

private theorem rd_lt_two_pow {width n : Nat} (fit : n < 2 ^ width) (t : Nat) :
    rd t n < 2 ^ width := by
  induction t with
  | zero => exact fit
  | succ t ih => exact rdInt_lt_two_pow ih

private theorem rd_testBit_ge {width n : Nat} (fit : n < 2 ^ width) (t : Nat) {i : Nat}
    (hi : width ≤ i) : (rd t n).testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rd_lt_two_pow fit t)
    (Nat.pow_le_pow_right (by decide) hi))

/-- **Bridge to `Rule30GateClocks`:** For every `n < 2 ^ width`, reading the `width` bits of
`rd t n` from the top bit down equals `Rule30GateClocks.col orGate (topBits width n) (k + 1) t`. -/
theorem rd_eq_gateClocks_col {width n : Nat} (fit : n < 2 ^ width) (t : Nat) :
    ∀ k < width, (rd t n).testBit (width - 1 - k) = col orGate (topBits width n) (k + 1) t := by
  induction t with
  | zero =>
    intro k hk
    simp [rd, col, Rule30GateClocks.orbit, topBits, hk]
  | succ t ih =>
    intro k hk
    rw [rd, col_step]
    simp only [rdInt, force, orGate, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
    rw [ih k hk]
    match k with
    | 0 =>
      have h1 : (rd t n).testBit (1 + (width - 1 - 0)) = false := rd_testBit_ge fit t (by omega)
      have h2 : (rd t n).testBit (2 + (width - 1 - 0)) = false := rd_testBit_ge fit t (by omega)
      rw [h1, h2]; rfl
    | 1 =>
      have h0 : 1 + (width - 1 - 1) = width - 1 - 0 := by omega
      have h2 : (rd t n).testBit (2 + (width - 1 - 1)) = false := rd_testBit_ge fit t (by omega)
      rw [h0, ih 0 (by omega), h2]; rfl
    | j + 2 =>
      have h1 : 1 + (width - 1 - (j + 2)) = width - 1 - (j + 1) := by omega
      have h2 : 2 + (width - 1 - (j + 2)) = width - 1 - j := by omega
      rw [h1, h2, ih (j + 1) (by omega), ih j (by omega)]
      simp

private theorem topBits_append_lt {width n : Nat} (b : Bool) {k : Nat} (hk : k < width) :
    topBits (width + 1) (appendBit n b) k = topBits width n k := by
  have hk1 : k < width + 1 := by omega
  simp only [topBits, hk, hk1, ite_true]
  rw [show width + 1 - 1 - k = (width - 1 - k) + 1 by omega, append_high]

private theorem col_topBits_append {width n : Nat} (b : Bool) :
    ∀ t i, i ≤ width →
      col orGate (topBits (width + 1) (appendBit n b)) i t = col orGate (topBits width n) i t
  | 0, 0, _ => rfl
  | 0, k + 1, hk => by
    simp only [col, Rule30GateClocks.orbit]
    exact topBits_append_lt b (by omega)
  | t + 1, 0, _ => rfl
  | t + 1, k + 1, hk => by
    rw [col_step, col_step]
    simp only [force, orGate]
    rw [col_topBits_append b t (k + 1) hk, col_topBits_append b t k (by omega),
        col_topBits_append b t (k - 1) (by omega)]

private theorem appendBit_lt_two_pow {width n : Nat} (fit : n < 2 ^ width) (b : Bool) :
    appendBit n b < 2 ^ (width + 1) := by
  have h1 : n <<< 1 < 2 ^ (width + 1) := by
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.pow_succ]; omega
  have h2 : b.toNat < 2 ^ (width + 1) := by
    have : 2 ≤ 2 ^ (width + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := width); omega
    cases b <;> simp <;> omega
  exact Nat.or_lt_two_pow h1 h2

/-- **Forcing-parity bridge:** `correction n p` coincides with `Rule30GateClocks.xsum` of the
OR-gate forcing stream driving the newly appended low bit of `appendBit n b`. -/
theorem correction_eq_xsum_force {width n : Nat} (fit : n < 2 ^ width) (b : Bool) (p : Nat) :
    correction n p = xsum (force orGate (topBits (width + 1) (appendBit n b)) width) 0 p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [correction, xsum, Nat.zero_add, ih, force, orGate]
    rw [col_topBits_append b p width (Nat.le_refl _),
        col_topBits_append b p (width - 1) (by omega)]
    cases width with
    | zero =>
      have h0 : (rd p n).testBit 0 = false := rd_testBit_ge fit p (by omega)
      have h1 : (rd p n).testBit 1 = false := rd_testBit_ge fit p (by omega)
      rw [h0, h1]; rfl
    | succ w =>
      have e0 : (rd p n).testBit 0 = col orGate (topBits (w + 1) n) (w + 1) p := by
        simpa [show w + 1 - 1 - w = 0 by omega] using rd_eq_gateClocks_col fit p w (by omega)
      cases w with
      | zero =>
        have e1 : (rd p n).testBit 1 = false := rd_testBit_ge fit p (by omega)
        rw [e0, e1]; rfl
      | succ w' =>
        have e1 : (rd p n).testBit 1 = col orGate (topBits (w' + 2) n) (w' + 1) p := by
          simpa [show w' + 2 - 1 - w' = 1 by omega] using rd_eq_gateClocks_col fit p w' (by omega)
        rw [e0, e1]
        rfl

private theorem prefixExp_topBits_append (width n : Nat) (b : Bool) :
    ∀ m ≤ width,
      prefixExp orGate (topBits (width + 1) (appendBit n b)) m =
        prefixExp orGate (topBits width n) m
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := prefixExp_topBits_append width n b m (by omega)
    rw [prefixExp_succ, prefixExp_succ, ih]
    have hforce : ∀ t,
        force orGate (topBits (width + 1) (appendBit n b)) m t =
          force orGate (topBits width n) m t := fun t => by
      simp only [force, orGate]
      rw [col_topBits_append b t m (by omega), col_topBits_append b t (m - 1) (by omega)]
    have hxsum : ∀ k,
        xsum (force orGate (topBits (width + 1) (appendBit n b)) m) 0 k =
          xsum (force orGate (topBits width n) m) 0 k := fun k => by
      induction k with
      | zero => rfl
      | succ k ihk => simp only [xsum, Nat.zero_add, ihk, hforce]
    rw [hxsum]

/-- **Return-period bridge:** For `n < 2 ^ width`, `rd p n = n` if and only if `p` is a
`Rule30GateClocks.PrefixPer` period of the first `width` bits of `topBits width n`. -/
theorem rd_return_iff_prefixPer {width n : Nat} (fit : n < 2 ^ width) (p : Nat) :
    rd p n = n ↔ PrefixPer orGate (topBits width n) width p := by
  constructor
  · intro hret i hi t
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < width := by omega
      rw [← rd_eq_gateClocks_col fit (t + p) k hk, ← rd_eq_gateClocks_col fit t k hk,
          Nat.add_comm t p, rd_add, hret]
  · intro hper
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < width
    · have hk : width - 1 - j < width := by omega
      have hidx : width - 1 - (width - 1 - j) = j := by omega
      have h0 := hper (width - 1 - j + 1) (by omega) 0
      rw [Nat.zero_add, ← rd_eq_gateClocks_col fit p (width - 1 - j) hk,
          ← rd_eq_gateClocks_col fit 0 (width - 1 - j) hk, hidx] at h0
      exact h0
    · rw [rd_testBit_ge fit p (by omega),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem prefixExp_le_width (g : Nat → Bool → Bool → Bool) (x : Nat → Bool) :
    ∀ width, prefixExp g x width ≤ width
  | 0 => Nat.le_refl 0
  | width + 1 => by
    have ih := prefixExp_le_width g x width
    rcases prefixExp_succ_cases g x width with h | h <;> omega

/-- **Universal power-of-two return:** Every `n < 2 ^ width` returns under `rd (2 ^ width)`,
derived directly from `Rule30GateClocks.prefix_period_iff` and `prefixExp_succ_cases`. -/
theorem power_of_two_return (width n : Nat) (fit : n < 2 ^ width) : rd (2 ^ width) n = n := by
  rw [rd_return_iff_prefixPer fit, prefix_period_iff]
  exact Nat.pow_dvd_pow 2 (prefixExp_le_width orGate (topBits width n) width)

private theorem exists_width (n : Nat) : ∃ width, n < 2 ^ width :=
  ⟨n, Nat.lt_two_pow_self⟩

/-- An odd correction over a return period `p` swaps the two bit extensions and gives period `2 * p`,
derived from `Rule30GateClocks.prefix_period_iff`, `prefixExp_succ`, and `col_antiperiod`. -/
theorem odd_phase_swap (p n : Nat) (b : Bool) (returning : rd p n = n)
    (odd : correction n p = true) :
    rd p (appendBit n b) = appendBit n (!b) ∧
      rd (p + p) (appendBit n b) = appendBit n b := by
  obtain ⟨width, fit⟩ := exists_width n
  have fit' : appendBit n b < 2 ^ (width + 1) := appendBit_lt_two_pow fit b
  let x := topBits (width + 1) (appendBit n b)
  let e := prefixExp orGate x width
  have heq : e = prefixExp orGate (topBits width n) width :=
    prefixExp_topBits_append width n b width (Nat.le_refl _)
  have hper : PrefixPer orGate (topBits width n) width p :=
    (rd_return_iff_prefixPer fit p).mp returning
  obtain ⟨q, hq⟩ := (prefix_period_iff orGate (topBits width n) width p).mp hper
  rw [← heq] at hq
  have hforce : ∀ t, force orGate x width (t + 2 ^ e) = force orGate x width t := by
    have hp := (prefix_period_iff orGate x width (2 ^ e)).mpr (Nat.dvd_refl _)
    intro t
    unfold force
    rw [hp width (Nat.le_refl _) t, hp (width - 1) (by omega) t]
  have hmul : correction n p = (xsum (force orGate x width) 0 (2 ^ e) && (q % 2 == 1)) := by
    rw [correction_eq_xsum_force fit b p, hq]
    exact xsum_mul hforce 0 q
  rw [odd] at hmul
  have hxs : xsum (force orGate x width) 0 (2 ^ e) = true := by
    cases h : xsum (force orGate x width) 0 (2 ^ e) <;> simp [h] at hmul; rfl
  have hqodd : q % 2 = 1 := by
    rw [hxs, Bool.true_and] at hmul
    exact beq_iff_eq.mp hmul.symm
  have hsucc : prefixExp orGate x (width + 1) = e + 1 := by
    rw [prefixExp_succ, hxs]; rfl
  have hanti : ∀ m, col orGate x (width + 1) (2 ^ e * m) =
      if m % 2 = 1 then !col orGate x (width + 1) 0 else col orGate x (width + 1) 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.mul_succ, col_antiperiod orGate x hsucc (2 ^ e * m), ihm]
      by_cases hm : m % 2 = 1
      · simp [hm, show (m + 1) % 2 ≠ 1 by omega]
      · simp [hm, show (m + 1) % 2 = 1 by omega]
  have hswap : rd p (appendBit n b) = appendBit n (!b) := by
    apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      have hlow : (rd p (appendBit n b)).testBit 0 = col orGate x (width + 1) p := by
        simpa [show width + 1 - 1 - width = 0 by omega] using
          rd_eq_gateClocks_col fit' p width (by omega)
      have hlow0 : col orGate x (width + 1) 0 = b := by
        have h0 := rd_eq_gateClocks_col fit' 0 width (by omega)
        simp only [rd, show width + 1 - 1 - width = 0 by omega, append_low] at h0
        exact h0.symm
      rw [hlow, hq, hanti q, hqodd, ite_eq_left rfl, hlow0, append_low]
    | succ j =>
      rw [append_high]
      by_cases hj : j < width
      · have h1 := rd_eq_gateClocks_col fit' p (width - 1 - j) (by omega)
        have h2 := rd_eq_gateClocks_col fit p (width - 1 - j) (by omega)
        rw [show width + 1 - 1 - (width - 1 - j) = j + 1 by omega] at h1
        rw [show width - 1 - (width - 1 - j) = j by omega, returning] at h2
        rw [h1, col_topBits_append b p (width - 1 - j + 1) (by omega), ← h2]
      · rw [rd_testBit_ge fit' p (by omega),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))]
  have h2p : rd (p + p) (appendBit n b) = appendBit n b := by
    rw [rd_return_iff_prefixPer fit', prefix_period_iff, hsucc]
    refine ⟨q, ?_⟩
    rw [hq, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]
  exact ⟨hswap, h2p⟩

/-- When `n` has least positive return period `p` and odd correction, `appendBit n b` has least
positive return period `p + p`, derived from `Rule30GateClocks.prefix_period_iff` and
`Rule30GateClocks.prefixExp_succ`. -/
theorem odd_doubles_least_period (p n : Nat) (b : Bool) (returning : rd p n = n)
    (least : ∀ q, 0 < q → q < p → rd q n ≠ n) (odd : correction n p = true) :
    rd (p + p) (appendBit n b) = appendBit n b ∧
      ∀ q, 0 < q → q < p + p → rd q (appendBit n b) ≠ appendBit n b := by
  obtain ⟨width, fit⟩ := exists_width n
  have fit' : appendBit n b < 2 ^ (width + 1) := appendBit_lt_two_pow fit b
  let x := topBits (width + 1) (appendBit n b)
  let e := prefixExp orGate x width
  have heq : e = prefixExp orGate (topBits width n) width :=
    prefixExp_topBits_append width n b width (Nat.le_refl _)
  have hp_dvd : 2 ^ e ∣ p := by
    rw [heq]; exact (prefix_period_iff orGate (topBits width n) width p).mp
      ((rd_return_iff_prefixPer fit p).mp returning)
  have hp_pos : 0 < p := by
    cases p with
    | zero => simp [correction] at odd
    | succ p' => omega
  have hpow_ret : rd (2 ^ e) n = n := by
    rw [rd_return_iff_prefixPer fit, prefix_period_iff, ← heq]
    exact Nat.dvd_refl _
  have hp_eq : p = 2 ^ e := by
    have hle : 2 ^ e ≤ p := Nat.le_of_dvd hp_pos hp_dvd
    rcases Nat.lt_or_eq_of_le hle with hlt | heq'
    · exact absurd hpow_ret (least (2 ^ e) (Nat.two_pow_pos e) hlt)
    · exact heq'.symm
  have hsucc : prefixExp orGate x (width + 1) = e + 1 := by
    rw [prefixExp_succ, ← hp_eq, ← correction_eq_xsum_force fit b p, odd]; rfl
  have hiff (q : Nat) : rd q (appendBit n b) = appendBit n b ↔ (p + p) ∣ q := by
    rw [rd_return_iff_prefixPer fit', prefix_period_iff, hsucc, Nat.pow_succ, ← hp_eq]
    rw [show p * 2 = p + p by omega]
  refine ⟨(hiff (p + p)).mpr (Nat.dvd_refl _), fun q hpos hlt hret => ?_⟩
  have hdvd := (hiff q).mp hret
  have hle := Nat.le_of_dvd hpos hdvd
  omega

private theorem correction_eq_parity (m : Nat) :
    ∀ k, correction m k = parity (fun t => (rd t m).testBit 0 || (rd t m).testBit 1) k
  | 0 => rfl
  | k + 1 => by simp only [correction, parity, correction_eq_parity m k]

private theorem parity_not_eq (n : Nat) :
    ∀ k, parity (fun t => !(rd t n).testBit 0) k = (decide (k % 2 = 1) ^^ lowParity n k)
  | 0 => rfl
  | k + 1 => by
    simp only [parity, lowParity, parity_not_eq n k]
    have hmod : ((k + 1) % 2 = 1) ↔ ¬(k % 2 = 1) := by omega
    simp only [hmod, decide_not]
    cases decide (k % 2 = 1) <;> cases lowParity n k <;> cases (rd k n).testBit 0 <;> rfl

/-- **Next-extension doubling parity law:** When `n` returns at `p` with odd correction, the next
extension's correction over `p + p` equals `decide (p % 2 = 1) ^^ lowParity n p`, derived directly
from `Rule30RightEdgeDoublingParity.forcing_parity`. -/
theorem next_correction (n p : Nat) (b : Bool)
    (returns : rd p n = n) (odd : correction n p = true) :
    correction (appendBit n b) (p + p) = (decide (p % 2 = 1) ^^ lowParity n p) := by
  let u : Nat → Bool := fun t => (rd t (appendBit n b)).testBit 0
  let v : Nat → Bool := fun t => (rd t n).testBit 0
  have hanti : AntiPeriod p u := fun t => by
    dsimp [u]
    rw [Nat.add_comm t p, rd_add, (odd_phase_swap p n b returns odd).1,
        iterate_append, iterate_append, append_low, append_low]
    cases b <;> cases correction n t <;> rfl
  have hper : Period p v := fun t => by
    dsimp [v]
    rw [Nat.add_comm t p, rd_add, returns]
  have hbit1 : ∀ t, (rd t (appendBit n b)).testBit 1 = v t := fun t => by
    dsimp [v]; rw [iterate_append, append_high]
  have hcorr : correction (appendBit n b) (p + p) = parity (fun t => u t || v t) (2 * p) := by
    rw [show p + p = 2 * p by omega, correction_eq_parity]
    have heq : (fun t => (rd t (appendBit n b)).testBit 0 || (rd t (appendBit n b)).testBit 1) =
        (fun t => u t || v t) := funext fun t => by rw [hbit1 t]
    rw [heq]
  rw [hcorr, forcing_parity hanti hper, parity_not_eq]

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
