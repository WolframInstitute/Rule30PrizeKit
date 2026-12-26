module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightSpeedEntropy
public import Ruliology.CellularAutomata.Rule30LagDiscrepancy
public import Ruliology.CellularAutomata.Rule30WalshFourier
public import Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW3

/-!
# Exponential Walsh nonlinearity ladder for the Rule 30 light-cone apex

Proves a ladder of exact all-`N` Hamming-distance lower bounds between the `(2 * N + 1)`-bit
Rule 30 light-cone apex Boolean function `apexN N` (defined via `Rule30Realization.evol` and
matching arbitrary shifted tapes by `evol_eq_apexN`) and every affine Boolean function `affFn`:

1. `rule30_apex_walsh_or_decomposition` (`N ≥ 2`): decomposes the `2 * N`-bit reduced apex
   `apexH N` across its rightmost pair of bits via `f0Apex N` and `FApex N`, giving exact integer
   Walsh-Hadamard formulas for `walshSum (2 * N) (apexH N)`, a `2 ^ N` magnitude cap off the
   `(0, 0)` rightmost-pair frequency, and three affine Hamming-distance lower bounds for `apexN N`.
2. `rule30_apex_B1na_eq_A1nc_all_nk` (`2 ≤ k ≤ N`): factors the right-hand dependence of `apexH N`
   through a `k - 1`-step boundary signature and proves a wavefront invariant showing that every
   non-constant `r' ↦ apexH N (w + 2 ^ (2 * (N - k)) * (1 + 2 * r'))` restriction is non-affine
   (`apexB1na N k = apexA1 N k`), yielding `hamDist (2 * N + 1) (apexN N) L ≥ 2 * apexA1 N k`.
3. `rule30_apex_b2_binomial_nonlinearity_bound`: proves `hamDist ≥ 2 ^ (N - k + 1) * binom (N + 6 - 3 * k) (k - 2)`
   for all `k ≥ 3` and `N ≥ k + 1`, and the elementary exponential bound
   `2 * (5 * (N / 8) + 1) * hamDist ≥ 2 ^ N * 6 ^ (N / 8)` for all `N ≥ 8`.
4. `rule30_apex_w2_four_var_zero_min_25804` (`N ≥ 17`): collapses a six-function width-2 first-hit
   recurrence to a four-variable recurrence with a forcing term with integer sub-eigenvector witness for `25804 / 10000`,
   proving `(N - 4) * 10000 ^ (N - 17) * hamDist ≥ 4 * (344557 + 100000) * 25804 ^ (N - 17)`.
5. `rule30_apex_w3_19var_26217_certificate` (`N ≥ 19`): uses the width-3 19-variable certificate in
   `Rule30Certificates.ApexNonlinearityW3` with integer sub-eigenvector witness for `26217 / 10000`,
   proving `(2 * N - 7) * 10000 ^ (N - 19) * hamDist ≥ 2 * 1000000 * 26217 ^ (N - 19)`.

## Relation to existing modules

This module reuses `Rule30Realization.evol`, `Rule30LightSpeedEntropy.bv`, and
`Rule30WalshFourier.pm1`. `Rule30WalshFourier` proves the `2 ^ t` affine nonlinearity lower bound for `t ≥ 1`, and
`Rule30ConeWesternInfluence` proves `2 ^ (2 * t - k)` for `1 ≤ k ≤ t` when `C(t, k)` is odd (which falls back
to `2 ^ t` at powers of two `t = 2 ^ r`). The bounds here hold unconditionally for every `N` above
their threshold, including all powers of two. These results concern the finite-width light-cone map
`apexN` on arbitrary initial rows and do not decide Rule 30 Prize Problem 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ApexNonlinearityLadder

set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightSpeedEntropy (bv)
open Ruliology.CellularAutomata.Rule30WalshFourier (pm1)
open Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW2
open Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW3

/-! ## Section 1: Light-Cone `apexN`, Walsh Transform, and Nonlinearity -/

/-- Reduced `2 * n`-bit light-cone apex function `H_n(y_1, ..., y_{2n})`. -/
def apexH : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, x => (x.testBit 0 || x.testBit 1) ^^ apexH n (apexStep x)

/-- Rule 30 light-cone apex function on `2 * n + 1` input bits (bit `k` placed at tape site `k`),
defined directly through `Rule30Realization.evol`. -/
def apexN (n : Nat) (y : Nat) : Bool :=
  evol (fun i => if 0 ≤ i then y.testBit i.toNat else false) n (n : Int)

private def apexNBit (n : Nat) (y : Nat) : Bool :=
  y.testBit 0 ^^ apexH n (y >>> 1)

private theorem apexStep_shiftRight_one (y : Nat) :
    (apexStep y) >>> 1 = apexStep (y >>> 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_shiftRight, testBit_apexStep]
  have h1 : 1 + i + 1 = 1 + (i + 1) := by omega
  have h2 : 1 + i + 2 = 1 + (i + 2) := by omega
  rw [h1, h2]

private theorem apexNBit_apexStep (n y : Nat) :
    apexNBit n (apexStep y) = apexNBit (n + 1) y := by
  simp only [apexNBit, apexH, testBit_apexStep, apexStep_shiftRight_one, Nat.testBit_shiftRight]
  have h1 : 1 + 0 = 1 := rfl
  have h2 : 1 + 1 = 2 := rfl
  rw [h1, h2]
  cases y.testBit 0 <;> cases y.testBit 1 <;> cases y.testBit 2 <;>
    cases apexH n (apexStep (y >>> 1)) <;> rfl

private theorem evol_succ_eq_evol_step (tape : Int → Bool) :
    ∀ (t : Nat) (p : Int),
      evol tape (t + 1) p =
        evol (fun i => Rule30Jen.rule (tape (i - 1)) (tape i) (tape (i + 1))) t p
  | 0, _ => rfl
  | t + 1, p => by
    show Rule30Jen.rule (evol tape (t + 1) (p - 1)) (evol tape (t + 1) p) (evol tape (t + 1) (p + 1)) = _
    rw [evol_succ_eq_evol_step tape t (p - 1),
        evol_succ_eq_evol_step tape t p,
        evol_succ_eq_evol_step tape t (p + 1)]
    rfl

private theorem evol_eq_apexNBit (n : Nat) :
    ∀ (tape : Int → Bool) (j : Int) (y : Nat),
      (∀ k, k ≤ 2 * n → y.testBit k = tape (j + (k : Int))) →
      evol tape n (j + (n : Int)) = apexNBit n y := by
  induction n with
  | zero =>
    intro tape j y hy
    have h0 := hy 0 (by omega)
    simp [evol, apexNBit, apexH, h0]
  | succ n ih =>
    intro tape j y hy
    have hstep : evol tape (n + 1) (j + ((n + 1 : Nat) : Int)) =
        evol (fun i => Rule30Jen.rule (tape (i - 1)) (tape i) (tape (i + 1))) n ((j + 1) + (n : Int)) := by
      rw [evol_succ_eq_evol_step]
      exact congrArg (evol _ n) (by omega)
    rw [hstep, ← apexNBit_apexStep]
    apply ih (fun i => Rule30Jen.rule (tape (i - 1)) (tape i) (tape (i + 1))) (j + 1) (apexStep y)
    intro k hk
    rw [testBit_apexStep]
    have h0 := hy k (by omega)
    have h1 := hy (k + 1) (by omega)
    have h2 := hy (k + 2) (by omega)
    rw [h0, h1, h2]
    simp only [Rule30Jen.rule]
    have e0 : j + 1 + (k : Int) - 1 = j + (k : Int) := by omega
    have e1 : j + 1 + (k : Int) = j + ((k + 1 : Nat) : Int) := by omega
    have e2 : j + 1 + (k : Int) + 1 = j + ((k + 2 : Nat) : Int) := by omega
    rw [e0, e2, e1]

private theorem apexN_eq_apexNBit (n y : Nat) : apexN n y = apexNBit n y := by
  have h := evol_eq_apexNBit n (fun i => if 0 ≤ i then y.testBit i.toNat else false) 0 y (by
    intro k _
    have hk0 : (0 : Int) ≤ 0 + (k : Int) := by omega
    simp only [hk0, ↓reduceIte]
    congr 1; omega)
  simpa [apexN] using h

/-- Equivalence between `Rule30Realization.evol` on any infinite tape `tape : Int → Bool`
at any spatial offset `j : Int` and the finite bit-packed apex function `apexN n`. -/
theorem evol_eq_apexN (n : Nat) (tape : Int → Bool) (j : Int) (y : Nat)
    (hy : ∀ k, k ≤ 2 * n → y.testBit k = tape (j + (k : Int))) :
    evol tape n (j + (n : Int)) = apexN n y := by
  rw [evol_eq_apexNBit n tape j y hy, apexN_eq_apexNBit]

private theorem apexH_congr (n : Nat) :
    ∀ x y : Nat, (∀ i, i < 2 * n → x.testBit i = y.testBit i) → apexH n x = apexH n y := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro x y hxy
    simp only [apexH]
    rw [hxy 0 (by omega), hxy 1 (by omega)]
    congr 1
    apply ih
    intro i hi
    rw [testBit_apexStep, testBit_apexStep, hxy i (by omega), hxy (i + 1) (by omega), hxy (i + 2) (by omega)]


def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n


private theorem sumRangeInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ x < n, f x = g x) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeInt, h n (Nat.lt_succ_self n)]
    rw [ih (fun x hx => h x (Nat.lt_succ_of_lt hx))]

private theorem sumRangeInt_add_fn (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun x => f x + g x) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih => simp [sumRangeInt, ih]; omega

private theorem sumRangeInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun x => c * f x) = c * sumRangeInt n f := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ n ih => simp [sumRangeInt, ih, Int.mul_add]

private theorem sumRangeInt_add_range (a b : Nat) (f : Nat → Int) :
    sumRangeInt (a + b) f = sumRangeInt a f + sumRangeInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRangeInt]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRangeInt, ih, sumRangeInt]
    omega


/-- `m`-bit inner product parity `⟨mask, x⟩ mod 2`. -/
def innerPar : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m + 1, mask, x => (mask.testBit m && x.testBit m) ^^ innerPar m mask x

private theorem innerPar_congr (m mask x y : Nat) (h : ∀ i < m, x.testBit i = y.testBit i) :
    innerPar m mask x = innerPar m mask y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [innerPar, h m (Nat.lt_succ_self m)]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private theorem innerPar_xor_right (m mask x y : Nat) :
    innerPar m mask (x ^^^ y) = (innerPar m mask x ^^ innerPar m mask y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [innerPar, Nat.testBit_xor, ih]
    cases mask.testBit m <;> cases x.testBit m <;> cases y.testBit m <;>
      cases innerPar m mask x <;> cases innerPar m mask y <;> rfl

private theorem innerPar_unit (m mask j : Nat) (hj : j < m) :
    innerPar m mask (1 <<< j) = mask.testBit j := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [innerPar]
    by_cases heq : j = m
    · subst heq
      have h1 : (1 <<< j).testBit j = true := by
        rw [Nat.testBit_shiftLeft]; simp
      have hlo : innerPar j mask (1 <<< j) = false := by
        have hzero : ∀ i < j, (1 <<< j).testBit i = (0 : Nat).testBit i := by
          intro i hi
          rw [Nat.testBit_shiftLeft, Nat.zero_testBit]
          simp [Nat.not_le_of_gt hi]
        rw [innerPar_congr j mask (1 <<< j) 0 hzero]
        clear hzero
        induction j with
        | zero => rfl
        | succ t iht => simp [innerPar, iht]
      rw [h1, hlo]; cases mask.testBit j <;> rfl
    · have hlt : j < m := by omega
      have h0 : (1 <<< j).testBit m = false := by
        rw [Nat.testBit_shiftLeft]
        have hge : j ≤ m := by omega
        have hne : m - j ≠ 0 := by omega
        simp [hge]
        exact Nat.testBit_lt_two_pow (by
          have : 1 < 2 ^ (m - j) := Nat.one_lt_two_pow hne
          omega)
      rw [h0, Bool.and_false, Bool.false_xor, ih hlt]

private theorem innerPar_split (m1 m2 maskL maskH xL xH : Nat)
    (hmL : maskL < 2 ^ m1) (hxL : xL < 2 ^ m1) :
    innerPar (m1 + m2) (maskL + maskH * 2 ^ m1) (xL + xH * 2 ^ m1) =
      (innerPar m1 maskL xL ^^ innerPar m2 maskH xH) := by
  induction m2 with
  | zero =>
    simp only [Nat.add_zero, innerPar, Bool.xor_false]
    have h1 : innerPar m1 (maskL + maskH * 2 ^ m1) (xL + xH * 2 ^ m1) =
        innerPar m1 (maskL + maskH * 2 ^ m1) xL := by
      apply innerPar_congr
      intro i hi
      rw [testBit_add_mul_two_pow xL xH m1 i hxL, ite_eq_left hi]
    rw [h1]
    clear h1
    have h2 : ∀ k ≤ m1, innerPar k (maskL + maskH * 2 ^ m1) xL = innerPar k maskL xL := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [innerPar]
        rw [testBit_add_mul_two_pow maskL maskH m1 k hmL, ite_eq_left (by omega)]
        rw [ihk (by omega)]
    exact h2 m1 (Nat.le_refl m1)
  | succ m2 ih =>
    rw [← Nat.add_assoc, innerPar, ih, innerPar]
    rw [testBit_add_mul_two_pow maskL maskH m1 (m1 + m2) hmL,
        testBit_add_mul_two_pow xL xH m1 (m1 + m2) hxL]
    have hnot : ¬ (m1 + m2 < m1) := by omega
    have hsub : m1 + m2 - m1 = m2 := by omega
    simp only [hnot, ↓reduceIte, hsub]
    cases maskH.testBit m2 <;> cases xH.testBit m2 <;>
      cases innerPar m1 maskL xL <;> cases innerPar m2 maskH xH <;> rfl

/-- `m`-bit affine Boolean function `c ⊕ ⟨mask, x⟩`. -/
def affFn (m : Nat) (c : Bool) (mask : Nat) (x : Nat) : Bool :=
  c ^^ innerPar m mask x

/-- Hamming distance between `f` and `g` on `[0, 2^m)`. -/
def hamDist (m : Nat) (f g : Nat → Bool) : Nat :=
  countRange (2 ^ m) (fun x => f x != g x)


/-- Walsh-Hadamard transform `W_f(mask) = ∑_{x < 2^m} (-1)^{f(x) ⊕ ⟨mask, x⟩}`. -/
def walshSum (m : Nat) (f : Nat → Bool) (mask : Nat) : Int :=
  sumRangeInt (2 ^ m) (fun x => pm1 (f x ^^ innerPar m mask x))

private theorem walshSum_eq_hamDist (m : Nat) (f : Nat → Bool) (mask : Nat) :
    walshSum m f mask = ((2 ^ m : Nat) : Int) - 2 * (hamDist m f (affFn m false mask) : Int) := by
  simp only [walshSum, hamDist, affFn, Bool.false_xor]
  suffices ∀ k, sumRangeInt k (fun x => pm1 (f x ^^ innerPar m mask x)) =
      (k : Int) - 2 * (countRange k (fun x => f x != innerPar m mask x) : Int) by
    exact this (2 ^ m)
  intro k
  induction k with
  | zero => simp [sumRangeInt, countRange]
  | succ k ih =>
    simp only [sumRangeInt, countRange, ih]
    cases f k <;> cases innerPar m mask k <;> simp [pm1, bv] <;> omega

private theorem neg_walshSum_eq_hamDist (m : Nat) (f : Nat → Bool) (mask : Nat) :
    -walshSum m f mask = ((2 ^ m : Nat) : Int) - 2 * (hamDist m f (affFn m true mask) : Int) := by
  simp only [walshSum, hamDist, affFn, Bool.true_xor]
  suffices ∀ k, -sumRangeInt k (fun x => pm1 (f x ^^ innerPar m mask x)) =
      (k : Int) - 2 * (countRange k (fun x => f x != !innerPar m mask x) : Int) by
    exact this (2 ^ m)
  intro k
  induction k with
  | zero => simp [sumRangeInt, countRange]
  | succ k ih =>
    simp only [sumRangeInt, countRange]
    have hneg : -(sumRangeInt k (fun x => pm1 (f x ^^ innerPar m mask x)) +
        pm1 (f k ^^ innerPar m mask k)) =
        -sumRangeInt k (fun x => pm1 (f x ^^ innerPar m mask x)) -
        pm1 (f k ^^ innerPar m mask k) := by omega
    rw [hneg, ih]
    cases f k <;> cases innerPar m mask k <;> simp [pm1, bv] <;> omega

private theorem hamDist_affFn_ge_of_walsh (m : Nat) (f : Nat → Bool) (c : Bool) (mask : Nat) :
    2 * hamDist m f (affFn m c mask) ≥ 2 ^ m - (walshSum m f mask).natAbs := by
  cases c
  · have h := walshSum_eq_hamDist m f mask
    omega
  · have h := neg_walshSum_eq_hamDist m f mask
    omega

private theorem walsh_natAbs_le_of_hamDist (m : Nat) (f : Nat → Bool) (mask B : Nat)
    (h0 : hamDist m f (affFn m false mask) ≥ B)
    (h1 : hamDist m f (affFn m true mask) ≥ B) :
    (walshSum m f mask).natAbs + 2 * B ≤ 2 ^ m := by
  have e0 := walshSum_eq_hamDist m f mask
  have e1 := neg_walshSum_eq_hamDist m f mask
  omega

/-- Exact identity `hamDist(2n+1, apexN n, affFn c mask)` in terms of `apexH n`:
- if bit 0 of `mask` is `0`: `= 2^(2n)`
- if bit 0 of `mask` is `1`: `= 2 * hamDist(2n, apexH n, affFn c (mask / 2))`. -/
private theorem hamDist_apexN_affFn (n : Nat) (c : Bool) (mask : Nat) :
    hamDist (2 * n + 1) (apexN n) (affFn (2 * n + 1) c mask) =
      if mask.testBit 0 then 2 * hamDist (2 * n) (apexH n) (affFn (2 * n) c (mask >>> 1))
      else 2 ^ (2 * n) := by
  have hcongr : hamDist (2 * n + 1) (apexN n) (affFn (2 * n + 1) c mask) =
      hamDist (2 * n + 1) (apexNBit n) (affFn (2 * n + 1) c mask) := by
    simp only [hamDist]
    exact countRange_congr _ _ _ (fun y _ => by rw [apexN_eq_apexNBit])
  rw [hcongr]
  simp only [hamDist]
  have hpow : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, countRange_mul 2 (2 ^ (2 * n))]
  have hterm : ∀ x < 2 ^ (2 * n),
      countRange 2 (fun i => apexNBit n (x * 2 + i) != affFn (2 * n + 1) c mask (x * 2 + i)) =
        if mask.testBit 0 then 2 * bv (apexH n x != affFn (2 * n) c (mask >>> 1) x) else 1 := by
    intro x hx
    simp only [countRange, Nat.add_zero]
    have hmask : mask = bv (mask.testBit 0) + (mask >>> 1) * 2 ^ 1 := by
      rw [Nat.pow_one, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have h0 : mask % 2 = bv (mask.testBit 0) := by
        have hm := Nat.mod_lt mask (by omega : 0 < 2)
        have htb : mask.testBit 0 = (mask % 2 == 1) := by
          rw [Nat.testBit_zero]
          have : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        rw [htb]
        have : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
        rcases this with h | h <;> simp [h, bv]
      rw [← h0]; omega
    have hsplit : ∀ b : Bool,
        innerPar (2 * n + 1) mask (bv b + x * 2 ^ 1) =
          ((mask.testBit 0 && b) ^^ innerPar (2 * n) (mask >>> 1) x) := by
      intro b
      have h1 : 1 + 2 * n = 2 * n + 1 := by omega
      rw [← h1]
      conv => lhs; rw [hmask]
      rw [innerPar_split 1 (2 * n) (bv (mask.testBit 0)) (mask >>> 1) (bv b) x
            (bv_lt_two _) (bv_lt_two _)]
      congr 1
      simp only [innerPar, Bool.xor_false]
      cases mask.testBit 0 <;> cases b <;> rfl
    have h0eq : x * 2 = bv false + x * 2 ^ 1 := by simp [bv]
    have h1eq : x * 2 + 1 = bv true + x * 2 ^ 1 := by simp [bv]; omega
    have hap0 : apexNBit n (x * 2) = apexH n x := by
      simp only [apexNBit]
      have hb0 : (x * 2).testBit 0 = false := by
        rw [Nat.testBit_zero]; simp
      have hsr : (x * 2) >>> 1 = x := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]
      rw [hb0, hsr, Bool.false_xor]
    have hap1 : apexNBit n (x * 2 + 1) = !apexH n x := by
      simp only [apexNBit]
      have hb1 : (x * 2 + 1).testBit 0 = true := by
        rw [Nat.testBit_zero]; simp
      have hsr : (x * 2 + 1) >>> 1 = x := by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      rw [hb1, hsr, Bool.true_xor]
    simp only [affFn]
    rw [hap0, hap1]
    have hsp0 : innerPar (2 * n + 1) mask (x * 2) =
        ((mask.testBit 0 && false) ^^ innerPar (2 * n) (mask >>> 1) x) := by
      rw [h0eq]; exact hsplit false
    have hsp1 : innerPar (2 * n + 1) mask (x * 2 + 1) =
        ((mask.testBit 0 && true) ^^ innerPar (2 * n) (mask >>> 1) x) := by
      rw [h1eq]; exact hsplit true
    rw [hsp0, hsp1]
    cases mask.testBit 0 <;> cases c <;> cases apexH n x <;>
      cases innerPar (2 * n) (mask >>> 1) x <;> rfl
  rw [sumRangeNat_congr (2 ^ (2 * n)) _ _ hterm]
  cases mask.testBit 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    suffices ∀ k, sumRangeNat k (fun _ => 1) = k from this (2 ^ (2 * n))
    intro k; induction k with | zero => rfl | succ k ih => simp [sumRangeNat, ih]
  · simp only [↓reduceIte]
    suffices ∀ k (P : Nat → Bool), sumRangeNat k (fun x => 2 * bv (P x)) = 2 * countRange k P from
      this (2 ^ (2 * n)) _
    intro k P
    induction k with
    | zero => simp [sumRangeNat, countRange]
    | succ k ih => simp [sumRangeNat, countRange, ih]; omega

/-- Bridge: any lower bound `B ≤ 2^(2*n)` on `2 * hamDist(2*n, apexH n, affFn)` immediately
gives a lower bound `B` on `hamDist(2*n + 1, apexN n, L)` for EVERY affine function `L`! -/
private theorem nl_apexN_of_walsh (n B : Nat) (hB : B ≤ 2 ^ (2 * n))
    (hW : ∀ mask, (walshSum (2 * n) (apexH n) mask).natAbs + B ≤ 2 ^ (2 * n)) :
    ∀ c mask, hamDist (2 * n + 1) (apexN n) (affFn (2 * n + 1) c mask) ≥ B := by
  intro c mask
  rw [hamDist_apexN_affFn]
  cases mask.testBit 0
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hB
  · simp only [↓reduceIte]
    have h1 := hamDist_affFn_ge_of_walsh (2 * n) (apexH n) c (mask >>> 1)
    have h2 := hW (mask >>> 1)
    omega

/-! ## Section 2: Walsh OR-Decomposition of `apexH` and `apexN` -/

def f0Apex (N u : Nat) : Bool := apexH N (u % 2 ^ (2 * N - 2))
def FApex (N u : Nat) : Bool := apexH N (u % 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2))
private def f1Apex (N u : Nat) : Bool := f0Apex N u ^^ FApex N u

/-- Core OR-form of `apexH N`: the rightmost two bits `(a, b)` enter `H_N` ONLY via `(a || b)`. -/
private theorem apexH_or_form (N : Nat) (hN : 1 ≤ N) :
    ∀ u < 2 ^ (2 * N - 2), ∀ a b : Bool,
      apexH N (u + 2 ^ (2 * N - 2) * (bv a + 2 * bv b)) =
        (f0Apex N u ^^ ((a || b) && f1Apex N u)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    intro u hu a b
    by_cases hN0 : N = 0
    · subst hN0
      have hu0 : u = 0 := by simp at hu; omega
      subst hu0
      cases a <;> cases b <;> decide
    · have hN1 : 1 ≤ N := by omega
      have hm : 2 * (N + 1) - 2 = 2 * N := by omega
      have hm' : 2 * N - 2 = 2 * N - 2 := rfl
      -- Helper: for any `a, b`, `apexH (N + 1) (u + 2^(2N) * (bv a + 2 * bv b))` depends on `(a, b)`
      -- only through `a || b`:
      have hdep : ∀ a1 b1 a2 b2 : Bool, (a1 || b1) = (a2 || b2) →
          apexH (N + 1) (u + 2 ^ (2 * N) * (bv a1 + 2 * bv b1)) =
          apexH (N + 1) (u + 2 ^ (2 * N) * (bv a2 + 2 * bv b2)) := by
        intro a1 b1 a2 b2 hor
        have hu2 : u < 2 ^ (2 * N) := by simpa [hm] using hu
        simp only [apexH]
        have hb01 : ∀ k < 2, ∀ a' b' : Bool,
            (u + 2 ^ (2 * N) * (bv a' + 2 * bv b')).testBit k = u.testBit k := by
          intro k hk a' b'
          rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) k hu2, ite_eq_left (by omega)]
        rw [hb01 0 (by omega) a1 b1, hb01 1 (by omega) a1 b1,
            hb01 0 (by omega) a2 b2, hb01 1 (by omega) a2 b2]
        congr 1
        -- Apply `ih` to `apexStep (u + 2^(2N) * ...)`!
        let u' := (apexStep u) % 2 ^ (2 * N - 2)
        have hu' : u' < 2 ^ (2 * N - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hstep_eq : ∀ a' b' : Bool,
            apexH N (apexStep (u + 2 ^ (2 * N) * (bv a' + 2 * bv b'))) =
            apexH N (u' + 2 ^ (2 * N - 2) *
              (bv (u.testBit (2 * N - 2) ^^ (u.testBit (2 * N - 1) || a')) +
               2 * bv (u.testBit (2 * N - 1) ^^ (a' || b')))) := by
          intro a' b'
          apply apexH_congr
          intro i hi
          rw [testBit_apexStep, Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u' _ (2 * N - 2) i hu']
          by_cases hil : i < 2 * N - 2
          · simp only [hil, ↓reduceIte, u', Nat.testBit_mod_two_pow, decide_true, Bool.true_and, testBit_apexStep]
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) i hu2,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (i + 1) hu2,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (i + 2) hu2]
            simp only [show i < 2 * N by omega, show i + 1 < 2 * N by omega, show i + 2 < 2 * N by omega, ↓reduceIte]
          · simp only [hil, ↓reduceIte]
            by_cases hi0 : i = 2 * N - 2
            · subst hi0
              rw [Nat.sub_self,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 2) hu2,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 2 + 1) hu2,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 2 + 2) hu2]
              have hnot : ¬ (2 * N - 2 + 2 < 2 * N) := by omega
              have hsub : 2 * N - 2 + 2 - 2 * N = 0 := by omega
              have h1 : 2 * N - 2 + 1 = 2 * N - 1 := by omega
              simp only [show 2 * N - 2 < 2 * N by omega, h1, show 2 * N - 1 < 2 * N by omega, hnot, ↓reduceIte, hsub]
              generalize u.testBit (2 * N - 2) = b2
              generalize u.testBit (2 * N - 1) = b1
              cases a' <;> cases b' <;> cases b2 <;> cases b1 <;> decide
            · have hi1 : i = 2 * N - 1 := by omega
              subst hi1
              have hsub1 : 2 * N - 1 - (2 * N - 2) = 1 := by omega
              rw [hsub1,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 1) hu2,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 1 + 1) hu2,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 1 + 2) hu2]
              have hnot1 : ¬ (2 * N - 1 + 1 < 2 * N) := by omega
              have hnot2 : ¬ (2 * N - 1 + 2 < 2 * N) := by omega
              have hsubA : 2 * N - 1 + 1 - 2 * N = 0 := by omega
              have hsubB : 2 * N - 1 + 2 - 2 * N = 1 := by omega
              simp only [show 2 * N - 1 < 2 * N by omega, hnot1, hnot2, ↓reduceIte, hsubA, hsubB]
              generalize u.testBit (2 * N - 2) = b2
              generalize u.testBit (2 * N - 1) = b1
              cases a' <;> cases b' <;> cases b2 <;> cases b1 <;> decide
        rw [hstep_eq a1 b1, hstep_eq a2 b2,
            ih hN1 u' hu', ih hN1 u' hu']
        -- Now check that the two ORs `a1' || b1'` and `a2' || b2'` are EQUAL!
        have hor' :
            ((u.testBit (2 * N - 2) ^^ (u.testBit (2 * N - 1) || a1)) ||
             (u.testBit (2 * N - 1) ^^ (a1 || b1))) =
            ((u.testBit (2 * N - 2) ^^ (u.testBit (2 * N - 1) || a2)) ||
             (u.testBit (2 * N - 1) ^^ (a2 || b2))) := by
          generalize u.testBit (2 * N - 2) = x
          generalize u.testBit (2 * N - 1) = y
          revert hor
          cases x <;> cases y <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide
        rw [hor']
      -- Conclude from `hdep`:
      simp only [f0Apex, FApex, f1Apex, Nat.mod_eq_of_lt hu]
      rw [hm]
      cases a <;> cases b
      · simp [bv]
      · have h1 := hdep false true true false rfl
        have h1' : apexH (N + 1) (u + 2 ^ (2 * N) * 2) = apexH (N + 1) (u + 2 ^ (2 * N)) := by
          simpa [bv] using h1
        have heq : apexH (N + 1) (u + 2 ^ (2 * N) * (bv false + 2 * bv true)) =
            apexH (N + 1) (u + 2 ^ (2 * N) * 2) := rfl
        rw [heq, h1']
        simp only [Bool.false_or, Bool.true_and]
        generalize apexH (N + 1) u = x; generalize apexH (N + 1) (u + 2 ^ (2 * N)) = y
        cases x <;> cases y <;> rfl
      · have heq : apexH (N + 1) (u + 2 ^ (2 * N) * (bv true + 2 * bv false)) =
            apexH (N + 1) (u + 2 ^ (2 * N)) := by simp [bv]
        rw [heq]
        simp only [Bool.true_or, Bool.true_and]
        generalize apexH (N + 1) u = x; generalize apexH (N + 1) (u + 2 ^ (2 * N)) = y
        cases x <;> cases y <;> rfl
      · have h1 := hdep true true true false rfl
        have h1' : apexH (N + 1) (u + 2 ^ (2 * N) * 3) = apexH (N + 1) (u + 2 ^ (2 * N)) := by
          simpa [bv] using h1
        have heq : apexH (N + 1) (u + 2 ^ (2 * N) * (bv true + 2 * bv true)) =
            apexH (N + 1) (u + 2 ^ (2 * N) * 3) := rfl
        rw [heq, h1']
        simp only [Bool.true_or, Bool.true_and]
        generalize apexH (N + 1) u = x; generalize apexH (N + 1) (u + 2 ^ (2 * N)) = y
        cases x <;> cases y <;> rfl

/-- Exact Hamming weight `wt(f_1^{(N)}) = 2^{N - 1}` for ALL `N ≥ 1`. -/
private theorem wt_f1Apex (N : Nat) (hN : 1 ≤ N) :
    countRange (2 ^ (2 * N - 2)) (f1Apex N) = 2 ^ (N - 1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; decide
    · have hN1 : 1 ≤ N := by omega
      have hm : 2 * (N + 1) - 2 = 2 * N := by omega
      rw [hm]
      have hpow : 2 ^ (2 * N) = 2 ^ (2 * N - 2) * 4 := by
        have : 2 * N = (2 * N - 2) + 2 := by omega
        rw [this, Nat.pow_add]; rfl
      rw [hpow, countRange_mul (2 ^ (2 * N - 2)) 4]
      -- Split into the 4 pairs `(u_{2N-2}, u_{2N-1}) = j ∈ {0, 1, 2, 3}`:
      -- For `j = 0` (`00`) and `j = 3` (`11`), `f1Apex (N+1) (v + j * 2^(2N-2)) = f1Apex N (apexStep ...)`
      -- For `j = 1` (`10`) and `j = 2` (`01`), `f1Apex (N+1) (v + j * 2^(2N-2)) = false`!
      have hcase : ∀ j < 4, ∀ v < 2 ^ (2 * N - 2),
          f1Apex (N + 1) (j * 2 ^ (2 * N - 2) + v) =
            if j == 0 || j == 3 then f1Apex N ((apexStep (v + j * 2 ^ (2 * N - 2))) % 2 ^ (2 * N - 2))
            else false := by
        intro j hj v hv
        let u := j * 2 ^ (2 * N - 2) + v
        have hu : u < 2 ^ (2 * N) := by
          have h4 : 2 ^ (2 * N) = 4 * 2 ^ (2 * N - 2) := by rw [hpow, Nat.mul_comm]
          have hmul : j * 2 ^ (2 * N - 2) ≤ 3 * 2 ^ (2 * N - 2) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hu_comm : u = v + j * 2 ^ (2 * N - 2) := by omega
        have hstep_f : ∀ a' b' : Bool,
            apexH (N + 1) (u + 2 ^ (2 * N) * (bv a' + 2 * bv b')) =
              ((u.testBit 0 || u.testBit 1) ^^
               (f0Apex N ((apexStep u) % 2 ^ (2 * N - 2)) ^^
                (((u.testBit (2 * N - 2) ^^ (u.testBit (2 * N - 1) || a')) ||
                  (u.testBit (2 * N - 1) ^^ (a' || b'))) &&
                 f1Apex N ((apexStep u) % 2 ^ (2 * N - 2))))) := by
          intro a' b'
          simp only [apexH]
          have hb0 : (u + 2 ^ (2 * N) * (bv a' + 2 * bv b')).testBit 0 = u.testBit 0 := by
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) 0 hu]; simp [show 0 < 2 * N by omega]
          have hb1 : (u + 2 ^ (2 * N) * (bv a' + 2 * bv b')).testBit 1 = u.testBit 1 := by
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) 1 hu]; simp [show 1 < 2 * N by omega]
          rw [hb0, hb1]
          congr 1
          let u' := (apexStep u) % 2 ^ (2 * N - 2)
          have hu' : u' < 2 ^ (2 * N - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
          rw [← apexH_or_form N hN1 u' hu']
          apply apexH_congr
          intro i hi
          rw [testBit_apexStep, Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u' _ (2 * N - 2) i hu']
          by_cases hil : i < 2 * N - 2
          · simp only [hil, ↓reduceIte, u', Nat.testBit_mod_two_pow, decide_true, Bool.true_and, testBit_apexStep]
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) i hu,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (i + 1) hu,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (i + 2) hu]
            simp only [show i < 2 * N by omega, show i + 1 < 2 * N by omega, show i + 2 < 2 * N by omega, ↓reduceIte]
          · simp only [hil, ↓reduceIte]
            by_cases hi0 : i = 2 * N - 2
            · subst hi0
              rw [Nat.sub_self,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 2) hu,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 2 + 1) hu,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 2 + 2) hu]
              have hnot : ¬ (2 * N - 2 + 2 < 2 * N) := by omega
              have hsub : 2 * N - 2 + 2 - 2 * N = 0 := by omega
              have h1 : 2 * N - 2 + 1 = 2 * N - 1 := by omega
              simp only [show 2 * N - 2 < 2 * N by omega, h1, show 2 * N - 1 < 2 * N by omega, hnot, ↓reduceIte, hsub]
              generalize u.testBit (2 * N - 2) = b2
              generalize u.testBit (2 * N - 1) = b1
              cases a' <;> cases b' <;> cases b2 <;> cases b1 <;> decide
            · have hi1 : i = 2 * N - 1 := by omega
              subst hi1
              have hsub1 : 2 * N - 1 - (2 * N - 2) = 1 := by omega
              rw [hsub1,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 1) hu,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 1 + 1) hu,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 u _ (2 * N) (2 * N - 1 + 2) hu]
              have hnot1 : ¬ (2 * N - 1 + 1 < 2 * N) := by omega
              have hnot2 : ¬ (2 * N - 1 + 2 < 2 * N) := by omega
              have hsubA : 2 * N - 1 + 1 - 2 * N = 0 := by omega
              have hsubB : 2 * N - 1 + 2 - 2 * N = 1 := by omega
              simp only [show 2 * N - 1 < 2 * N by omega, hnot1, hnot2, ↓reduceIte, hsubA, hsubB]
              generalize u.testBit (2 * N - 2) = b2
              generalize u.testBit (2 * N - 1) = b1
              cases a' <;> cases b' <;> cases b2 <;> cases b1 <;> decide
        have h00 : apexH (N + 1) u =
            ((u.testBit 0 || u.testBit 1) ^^
             (f0Apex N ((apexStep u) % 2 ^ (2 * N - 2)) ^^
              (((u.testBit (2 * N - 2) ^^ u.testBit (2 * N - 1)) || u.testBit (2 * N - 1)) &&
               f1Apex N ((apexStep u) % 2 ^ (2 * N - 2))))) := by
          have h := hstep_f false false
          have harg : u + 2 ^ (2 * N) * (bv false + 2 * bv false) = u := by simp [bv]
          rw [harg] at h
          simpa only [Bool.or_false, Bool.xor_false] using h
        have h10 : apexH (N + 1) (u + 2 ^ (2 * N)) =
            ((u.testBit 0 || u.testBit 1) ^^
             (f0Apex N ((apexStep u) % 2 ^ (2 * N - 2)) ^^
              (((!u.testBit (2 * N - 2)) || (!u.testBit (2 * N - 1))) &&
               f1Apex N ((apexStep u) % 2 ^ (2 * N - 2))))) := by
          have h := hstep_f true false
          have harg : u + 2 ^ (2 * N) * (bv true + 2 * bv false) = u + 2 ^ (2 * N) := by simp [bv]
          rw [harg] at h
          simpa only [Bool.or_true, Bool.true_or, Bool.xor_true] using h
        have hf0 : f0Apex (N + 1) u = apexH (N + 1) u := by
          simp [f0Apex, hm, Nat.mod_eq_of_lt hu]
        have hF : FApex (N + 1) u = apexH (N + 1) (u + 2 ^ (2 * N)) := by
          simp [FApex, hm, Nat.mod_eq_of_lt hu]
        change f1Apex (N + 1) u = _
        simp only [f1Apex, hf0, hF, h00, h10]
        have htb0 : u.testBit (2 * N - 2) = j.testBit 0 := by
          rw [hu_comm, testBit_add_mul_two_pow v j (2 * N - 2) (2 * N - 2) hv]
          simp
        have htb1 : u.testBit (2 * N - 1) = j.testBit 1 := by
          rw [hu_comm, testBit_add_mul_two_pow v j (2 * N - 2) (2 * N - 1) hv]
          have hnot : ¬ (2 * N - 1 < 2 * N - 2) := by omega
          have hsub : 2 * N - 1 - (2 * N - 2) = 1 := by omega
          simp only [hnot, ↓reduceIte, hsub]
        rw [htb0, htb1]
        have hu_step : (apexStep (v + j * 2 ^ (2 * N - 2))) % 2 ^ (2 * N - 2) = (apexStep u) % 2 ^ (2 * N - 2) := by
          rw [← hu_comm]
        rw [hu_step]
        have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj4 with rfl | rfl | rfl | rfl <;>
          generalize (u.testBit 0 || u.testBit 1) = b01 <;>
          generalize f0Apex N ((apexStep u) % 2 ^ (2 * N - 2)) = bf0 <;>
          generalize FApex N ((apexStep u) % 2 ^ (2 * N - 2)) = bF <;>
          cases b01 <;> cases bf0 <;> cases bF <;> decide
      simp only [sumRangeNat]
      have h0 : countRange (2 ^ (2 * N - 2)) (fun i => f1Apex (N + 1) (0 * 2 ^ (2 * N - 2) + i)) =
          2 ^ (N - 1) := by
        rw [countRange_congr _ _ _ (fun v hv => hcase 0 (by omega) v hv)]
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        rw [countRange_apexStep_prefix (2 * N - 2) 0 (f1Apex N), ih hN1]
      have h3 : countRange (2 ^ (2 * N - 2)) (fun i => f1Apex (N + 1) (3 * 2 ^ (2 * N - 2) + i)) =
          2 ^ (N - 1) := by
        rw [countRange_congr _ _ _ (fun v hv => hcase 3 (by omega) v hv)]
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
        rw [countRange_apexStep_prefix (2 * N - 2) 3 (f1Apex N), ih hN1]
      have h1 : countRange (2 ^ (2 * N - 2)) (fun i => f1Apex (N + 1) (1 * 2 ^ (2 * N - 2) + i)) = 0 := by
        rw [countRange_congr _ _ _ (fun v hv => hcase 1 (by omega) v hv)]
        have hf : ((1 == 0 || 1 == 3) : Bool) = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        induction (2 ^ (2 * N - 2)) with | zero => rfl | succ k ihk => simp [countRange, bv, ihk]
      have h2 : countRange (2 ^ (2 * N - 2)) (fun i => f1Apex (N + 1) (2 * 2 ^ (2 * N - 2) + i)) = 0 := by
        rw [countRange_congr _ _ _ (fun v hv => hcase 2 (by omega) v hv)]
        have hf : ((2 == 0 || 2 == 3) : Bool) = false := rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        induction (2 ^ (2 * N - 2)) with | zero => rfl | succ k ihk => simp [countRange, bv, ihk]
      rw [h0, h1, h2, h3]
      have hpowN : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
        have : N = (N - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
        omega
      have hsubN : N + 1 - 1 = N := by omega
      rw [hsubN]; omega

/-- Exact Walsh OR-decomposition of `apexH N` on `2 * N` bits and three resulting
Hamming-distance lower bounds for `apexN N` against all affine functions for every `N ≥ 2`. -/
theorem rule30_apex_walsh_or_decomposition (N : Nat) (hN : 2 ≤ N) :
    -- (1) Exact Walsh transform for `(S_u, 0, 0)`:
    (∀ Su, Su < 2 ^ (2 * N - 2) →
      walshSum (2 * N) (apexH N) Su =
        walshSum (2 * N - 2) (f0Apex N) Su + 3 * walshSum (2 * N - 2) (FApex N) Su) ∧
    -- (2) Exact Walsh transform and `≤ 2^N` magnitude bound for `(S_u, α, β)` with `(α, β) ≠ (0, 0)`:
    (∀ Su, Su < 2 ^ (2 * N - 2) → ∀ α β : Bool, (α || β) = true →
      walshSum (2 * N) (apexH N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) =
        walshSum (2 * N - 2) (f0Apex N) Su - walshSum (2 * N - 2) (FApex N) Su ∧
      (walshSum (2 * N) (apexH N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β))).natAbs ≤ 2 ^ N) ∧
    -- (3) Nonlinearity lower bounds on `apexN N` from any `NL(f0)` and `NL(F)` bounds:
    (∀ d0 dF : Nat,
      (∀ c Su, hamDist (2 * N - 2) (f0Apex N) (affFn (2 * N - 2) c Su) ≥ d0) →
      (∀ c Su, hamDist (2 * N - 2) (FApex N) (affFn (2 * N - 2) c Su) ≥ dF) →
      ∀ c mask,
        hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
          min (2 ^ (2 * N) - 2 ^ N) (2 * d0 + 6 * dF) ∧
        hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
          min (2 ^ (2 * N) - 2 ^ N) (8 * d0 - 3 * 2 ^ N) ∧
        hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
          min (2 ^ (2 * N) - 2 ^ N) (8 * dF - 2 ^ N)) := by
  have hm : 2 * N = (2 * N - 2) + 2 := by omega
  have h4 : 2 ^ (2 * N) = 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) := by
    have hpow : 2 ^ (2 * N) = 2 ^ (2 * N - 2) * 4 := by rw [hm, Nat.pow_add]; rfl
    omega
  -- Helper: split `walshSum (2*N) (apexH N) (Su + 2^(2N-2) * (bv α + 2 * bv β))` over `(a, b) ∈ {0,1}^2`:
  have hsplitW : ∀ Su, Su < 2 ^ (2 * N - 2) → ∀ α β : Bool,
      walshSum (2 * N) (apexH N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) =
        sumRangeInt (2 ^ (2 * N - 2)) (fun u =>
          pm1 (f0Apex N u ^^ innerPar (2 * N - 2) Su u) *
            (if (α || β) = false then
              (if f1Apex N u then -2 else 4)
             else
              (if f1Apex N u then 2 else 0))) := by
    intro Su hSu α β
    simp only [walshSum]
    rw [h4, sumRangeInt_add_range, sumRangeInt_add_range, sumRangeInt_add_range]
    rw [← sumRangeInt_add_fn, ← sumRangeInt_add_fn, ← sumRangeInt_add_fn]
    apply sumRangeInt_congr
    intro u hu
    have hev : ∀ a b : Bool,
        apexH N (u + 2 ^ (2 * N - 2) * (bv a + 2 * bv b)) =
          (f0Apex N u ^^ ((a || b) && f1Apex N u)) :=
      apexH_or_form N (by omega) u hu
    have hip : ∀ a b : Bool,
        innerPar (2 * N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β))
          (u + 2 ^ (2 * N - 2) * (bv a + 2 * bv b)) =
        (innerPar (2 * N - 2) Su u ^^ ((α && a) ^^ (β && b))) := by
      intro a b
      have hcomm1 : Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β) = Su + (bv α + 2 * bv β) * 2 ^ (2 * N - 2) := by
        rw [Nat.mul_comm]
      have hcomm2 : u + 2 ^ (2 * N - 2) * (bv a + 2 * bv b) = u + (bv a + 2 * bv b) * 2 ^ (2 * N - 2) := by
        rw [Nat.mul_comm]
      rw [hcomm1, hcomm2, hm]
      exact (innerPar_split (2 * N - 2) 2 Su (bv α + 2 * bv β) u (bv a + 2 * bv b) hSu hu).trans (by
        congr 1; cases α <;> cases β <;> cases a <;> cases b <;> decide)
    have e0 : u = u + 2 ^ (2 * N - 2) * (bv false + 2 * bv false) := by simp [bv]
    have e1 : 2 ^ (2 * N - 2) + u = u + 2 ^ (2 * N - 2) * (bv true + 2 * bv false) := by simp [bv]; omega
    have e2 : 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + u =
        u + 2 ^ (2 * N - 2) * (bv false + 2 * bv true) := by simp [bv]; omega
    have e3 : 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + u =
        u + 2 ^ (2 * N - 2) * (bv true + 2 * bv true) := by simp [bv]; omega
    have h00 : apexH N u = (f0Apex N u ^^ ((false || false) && f1Apex N u)) := by rw [e0]; exact hev false false
    have h10 : apexH N (2 ^ (2 * N - 2) + u) = (f0Apex N u ^^ ((true || false) && f1Apex N u)) := by rw [e1]; exact hev true false
    have h01 : apexH N (2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + u) = (f0Apex N u ^^ ((false || true) && f1Apex N u)) := by rw [e2]; exact hev false true
    have h11 : apexH N (2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + u) = (f0Apex N u ^^ ((true || true) && f1Apex N u)) := by rw [e3]; exact hev true true
    have p00 : innerPar (2 * N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) u =
        (innerPar (2 * N - 2) Su u ^^ ((α && false) ^^ (β && false))) := by rw [e0]; exact hip false false
    have p10 : innerPar (2 * N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) (2 ^ (2 * N - 2) + u) =
        (innerPar (2 * N - 2) Su u ^^ ((α && true) ^^ (β && false))) := by rw [e1]; exact hip true false
    have p01 : innerPar (2 * N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) (2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + u) =
        (innerPar (2 * N - 2) Su u ^^ ((α && false) ^^ (β && true))) := by rw [e2]; exact hip false true
    have p11 : innerPar (2 * N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) (2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + 2 ^ (2 * N - 2) + u) =
        (innerPar (2 * N - 2) Su u ^^ ((α && true) ^^ (β && true))) := by rw [e3]; exact hip true true
    rw [h00, h10, h01, h11, p00, p10, p01, p11]
    cases f0Apex N u <;> cases f1Apex N u <;> cases innerPar (2 * N - 2) Su u <;>
      cases α <;> cases β <;> decide
  have hpart1 : ∀ Su, Su < 2 ^ (2 * N - 2) →
      walshSum (2 * N) (apexH N) Su =
        walshSum (2 * N - 2) (f0Apex N) Su + 3 * walshSum (2 * N - 2) (FApex N) Su := by
    intro Su hSu
    have h0 := hsplitW Su hSu false false
    have h0' : Su + 2 ^ (2 * N - 2) * (bv false + 2 * bv false) = Su := by simp [bv]
    rw [h0'] at h0
    simp only [Bool.or_self, ↓reduceIte] at h0
    rw [h0]
    simp only [walshSum, ← sumRangeInt_mul_left, ← sumRangeInt_add_fn]
    apply sumRangeInt_congr
    intro u _
    simp only [f1Apex]
    suffices ∀ b0 bF bp : Bool,
        pm1 (b0 ^^ bp) * (if (b0 ^^ bF) = true then -2 else 4) =
        pm1 (b0 ^^ bp) + 3 * pm1 (bF ^^ bp) from this _ _ _
    intro b0 bF bp; cases b0 <;> cases bF <;> cases bp <;> decide
  have hpart2 : ∀ Su, Su < 2 ^ (2 * N - 2) → ∀ α β : Bool, (α || β) = true →
      walshSum (2 * N) (apexH N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β)) =
        walshSum (2 * N - 2) (f0Apex N) Su - walshSum (2 * N - 2) (FApex N) Su ∧
      (walshSum (2 * N) (apexH N) (Su + 2 ^ (2 * N - 2) * (bv α + 2 * bv β))).natAbs ≤ 2 ^ N := by
    intro Su hSu α β hab
    have h1 := hsplitW Su hSu α β
    rw [hab] at h1
    simp only [Bool.true_eq_false, ↓reduceIte] at h1
    constructor
    · rw [h1]
      simp only [walshSum]
      have hsub : sumRangeInt (2 ^ (2 * N - 2)) (fun x => pm1 (f0Apex N x ^^ innerPar (2 * N - 2) Su x)) -
          sumRangeInt (2 ^ (2 * N - 2)) (fun x => pm1 (FApex N x ^^ innerPar (2 * N - 2) Su x)) =
          sumRangeInt (2 ^ (2 * N - 2)) (fun x =>
            pm1 (f0Apex N x ^^ innerPar (2 * N - 2) Su x) -
            pm1 (FApex N x ^^ innerPar (2 * N - 2) Su x)) := by
        have hneg : ∀ k (g : Nat → Int), -sumRangeInt k g = sumRangeInt k (fun x => -g x) := by
          intro k g; induction k with | zero => rfl | succ k ih => simp [sumRangeInt]; omega
        rw [Int.sub_eq_add_neg, hneg, ← sumRangeInt_add_fn]
        apply sumRangeInt_congr; intro x _; omega
      rw [hsub]
      apply sumRangeInt_congr
      intro u _
      simp only [f1Apex]
      suffices ∀ b0 bF bp : Bool,
          pm1 (b0 ^^ bp) * (if (b0 ^^ bF) = true then 2 else 0) =
          pm1 (b0 ^^ bp) - pm1 (bF ^^ bp) from this _ _ _
      intro b0 bF bp; cases b0 <;> cases bF <;> cases bp <;> decide
    · rw [h1]
      have habs : ∀ k, (sumRangeInt k (fun u =>
          pm1 (f0Apex N u ^^ innerPar (2 * N - 2) Su u) * (if f1Apex N u then 2 else 0))).natAbs ≤
          2 * countRange k (f1Apex N) := by
        intro k
        induction k with
        | zero => simp [sumRangeInt, countRange]
        | succ k ih =>
          simp only [sumRangeInt, countRange]
          generalize sumRangeInt k (fun u => pm1 (f0Apex N u ^^ innerPar (2 * N - 2) Su u) *
            if f1Apex N u then 2 else 0) = S at ih ⊢
          generalize f1Apex N k = b1
          generalize (f0Apex N k ^^ innerPar (2 * N - 2) Su k) = bp
          cases b1 <;> cases bp <;> simp [pm1, bv] <;> omega
      have hle := habs (2 ^ (2 * N - 2))
      rw [wt_f1Apex N (by omega)] at hle
      have h2N : 2 * 2 ^ (N - 1) = 2 ^ N := by
        have : N = (N - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
  refine ⟨hpart1, hpart2, ?_⟩
  intro d0 dF hd0 hdF c mask
  have hW_all : ∀ M,
      (walshSum (2 * N) (apexH N) M).natAbs +
        min (2 ^ (2 * N) - 2 ^ N) (2 * d0 + 6 * dF) ≤ 2 ^ (2 * N) ∧
      (walshSum (2 * N) (apexH N) M).natAbs +
        min (2 ^ (2 * N) - 2 ^ N) (8 * d0 - 3 * 2 ^ N) ≤ 2 ^ (2 * N) ∧
      (walshSum (2 * N) (apexH N) M).natAbs +
        min (2 ^ (2 * N) - 2 ^ N) (8 * dF - 2 ^ N) ≤ 2 ^ (2 * N) := by
    intro M
    have hMmod : walshSum (2 * N) (apexH N) M = walshSum (2 * N) (apexH N) (M % 2 ^ (2 * N)) := by
      simp only [walshSum]
      apply sumRangeInt_congr
      intro x _
      congr 2
      have : ∀ k ≤ 2 * N, innerPar k M x = innerPar k (M % 2 ^ (2 * N)) x := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [innerPar, Nat.testBit_mod_two_pow, show k < 2 * N by omega, decide_true, Bool.true_and, ih (by omega)]
      exact this (2 * N) (Nat.le_refl _)
    rw [hMmod]
    let M' := M % 2 ^ (2 * N)
    let Su := M' % 2 ^ (2 * N - 2)
    let hi := M' / 2 ^ (2 * N - 2)
    have hSu : Su < 2 ^ (2 * N - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hhi : hi < 4 := by
      have hM'lt : M' < 2 ^ (2 * N) := Nat.mod_lt _ (Nat.two_pow_pos _)
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    have hhi4 : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 := by
      have h1 : hi < 4 := hhi
      generalize hi = q at h1 ⊢
      omega
    have hM'eq : M' = Su + 2 ^ (2 * N - 2) * (bv (hi.testBit 0) + 2 * bv (hi.testBit 1)) := by
      have hhi_eq : hi = bv (hi.testBit 0) + 2 * bv (hi.testBit 1) := by
        rcases hhi4 with h | h | h | h <;> rw [h] <;> decide
      rw [← hhi_eq]
      exact (Nat.mod_add_div M' (2 ^ (2 * N - 2))).symm
    by_cases hhi0 : hi = 0
    · have hM'Su : M' = Su := by rw [hM'eq, hhi0]; simp [bv]
      change (walshSum (2 * N) (apexH N) M').natAbs + _ ≤ _ ∧
             (walshSum (2 * N) (apexH N) M').natAbs + _ ≤ _ ∧
             (walshSum (2 * N) (apexH N) M').natAbs + _ ≤ _
      simp only [hM'Su, hpart1 Su hSu]
      have hw0 := walsh_natAbs_le_of_hamDist (2 * N - 2) (f0Apex N) Su d0 (hd0 false Su) (hd0 true Su)
      have hwF := walsh_natAbs_le_of_hamDist (2 * N - 2) (FApex N) Su dF (hdF false Su) (hdF true Su)
      have hdiff := (hpart2 Su hSu true false rfl)
      have hdiff_abs : (walshSum (2 * N - 2) (f0Apex N) Su - walshSum (2 * N - 2) (FApex N) Su).natAbs ≤ 2 ^ N := by
        rw [← hdiff.1]; exact hdiff.2
      have h2Nle : 2 ^ N ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
      have htri1 : (walshSum (2 * N - 2) (f0Apex N) Su + 3 * walshSum (2 * N - 2) (FApex N) Su).natAbs ≤
          (walshSum (2 * N - 2) (f0Apex N) Su).natAbs + 3 * (walshSum (2 * N - 2) (FApex N) Su).natAbs := by omega
      have htri2 : (walshSum (2 * N - 2) (f0Apex N) Su + 3 * walshSum (2 * N - 2) (FApex N) Su).natAbs ≤
          4 * (walshSum (2 * N - 2) (f0Apex N) Su).natAbs + 3 * (walshSum (2 * N - 2) (f0Apex N) Su - walshSum (2 * N - 2) (FApex N) Su).natAbs := by omega
      have htri3 : (walshSum (2 * N - 2) (f0Apex N) Su + 3 * walshSum (2 * N - 2) (FApex N) Su).natAbs ≤
          4 * (walshSum (2 * N - 2) (FApex N) Su).natAbs + (walshSum (2 * N - 2) (f0Apex N) Su - walshSum (2 * N - 2) (FApex N) Su).natAbs := by omega
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (by omega)
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (by omega)
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (by omega)
    · have hor : (hi.testBit 0 || hi.testBit 1) = true := by
        rcases hhi4 with h | h | h | h
        · exact absurd h hhi0
        · rw [h]; decide
        · rw [h]; decide
        · rw [h]; decide
      change (walshSum (2 * N) (apexH N) M').natAbs + _ ≤ _ ∧
             (walshSum (2 * N) (apexH N) M').natAbs + _ ≤ _ ∧
             (walshSum (2 * N) (apexH N) M').natAbs + _ ≤ _
      simp only [hM'eq]
      have hle := (hpart2 Su hSu (hi.testBit 0) (hi.testBit 1) hor).2
      have h2Nle : 2 ^ N ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) (by omega)
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) (by omega)
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left _ _) _) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact nl_apexN_of_walsh N _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)) (fun M => (hW_all M).1) c mask
  · exact nl_apexN_of_walsh N _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)) (fun M => (hW_all M).2.1) c mask
  · exact nl_apexN_of_walsh N _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.sub_le _ _)) (fun M => (hW_all M).2.2) c mask

/-! ## Section 3: Right-Boundary Signature Factorization -/

/-- Check if `f` is non-constant on `[0, 2^m)`. -/
def isNonConst (m : Nat) (f : Nat → Bool) : Bool :=
  0 < countRange (2 ^ m) (fun x => f x != f 0)

/-- Check if `f` is non-affine on `[0, 2^m)`. -/
def isNonAff (m : Nat) (f : Nat → Bool) : Bool :=
  -- `f` is affine iff `∃ mask < 2^m, ∀ x < 2^m, f x = f 0 ^^ innerPar m mask x`
  countRange (2 ^ m) (fun mask =>
    countRange (2 ^ m) (fun x => f x != affFn m (f 0) mask x) == 0) == 0

private theorem countRange_eq_zero_iff (n : Nat) (P : Nat → Bool) :
    countRange n P = 0 ↔ ∀ x < n, P x = false := by
  induction n with
  | zero => simp [countRange]
  | succ n ih =>
    simp only [countRange]
    constructor
    · intro h x hx
      have h1 : countRange n P = 0 := by omega
      have h2 : bv (P n) = 0 := by omega
      by_cases heq : x = n
      · rw [heq]; cases hPn : P n <;> simp [hPn, bv] at h2 ⊢
      · exact (ih.mp h1) x (by omega)
    · intro h
      have h1 : countRange n P = 0 := ih.mpr (fun x hx => h x (Nat.lt_succ_of_lt hx))
      have h2 : P n = false := h n (Nat.lt_succ_self n)
      simp [h1, h2, bv]

private theorem countRange_pos_iff (n : Nat) (P : Nat → Bool) :
    0 < countRange n P ↔ ∃ x < n, P x = true := by
  constructor
  · intro h
    by_cases hall : ∀ x < n, P x = false
    · have := (countRange_eq_zero_iff n P).mpr hall; omega
    · -- Find the witness constructively by induction on `n`:
      clear hall
      induction n with
      | zero => simp [countRange] at h
      | succ n ih =>
        simp only [countRange] at h
        cases hPn : P n
        · simp [hPn, bv] at h
          rcases ih h with ⟨x, hx, hPx⟩
          exact ⟨x, Nat.lt_succ_of_lt hx, hPx⟩
        · exact ⟨n, Nat.lt_succ_self n, hPn⟩
  · rintro ⟨x, hx, hPx⟩
    by_cases h0 : countRange n P = 0
    · have := (countRange_eq_zero_iff n P).mp h0 x hx
      simp [hPx] at this
    · omega

private theorem isNonConst_iff (m : Nat) (f : Nat → Bool) :
    isNonConst m f = true ↔ ∃ x < 2 ^ m, f x ≠ f 0 := by
  simp only [isNonConst, decide_eq_true_eq, countRange_pos_iff, bne_iff_ne]

private theorem isNonAff_iff (m : Nat) (f : Nat → Bool) :
    isNonAff m f = true ↔ ∀ c mask, ∃ x < 2 ^ m, f x ≠ affFn m c mask x := by
  simp only [isNonAff, beq_iff_eq, countRange_eq_zero_iff]
  constructor
  · intro h c mask
    let mask' := mask % 2 ^ m
    have hm' : mask' < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hne := h mask' hm'
    simp only [beq_eq_false_iff_ne] at hne
    by_cases hc : c = f 0
    · subst hc
      have hpos : 0 < countRange (2 ^ m) (fun x => f x != affFn m (f 0) mask' x) := by omega
      rcases (countRange_pos_iff _ _).mp hpos with ⟨x, hx, hfx⟩
      refine ⟨x, hx, ?_⟩
      simp only [bne_iff_ne] at hfx
      have hmod : affFn m (f 0) mask' x = affFn m (f 0) mask x := by
        simp only [affFn]; congr 1
        have : ∀ k ≤ m, innerPar k mask' x = innerPar k mask x := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [innerPar, mask', Nat.testBit_mod_two_pow, show k < m by omega, decide_true, Bool.true_and, ih (by omega)]
        exact this m (Nat.le_refl m)
      rwa [← hmod]
    · refine ⟨0, Nat.two_pow_pos m, ?_⟩
      have h0 : innerPar m mask 0 = false := by
        suffices ∀ k, innerPar k mask 0 = false from this m
        intro k; induction k with | zero => rfl | succ k ih => simp [innerPar, ih]
      simp [affFn, h0]; exact fun heq => hc heq.symm
  · intro h mask hmask
    simp only [beq_eq_false_iff_ne]
    rcases h (f 0) mask with ⟨x, hx, hfx⟩
    intro h0
    have := (countRange_eq_zero_iff _ _).mp h0 x hx
    simp only [bne_eq_false_iff_eq] at this
    exact hfx this

/-- `A_1(N, k)`: count of `w < 2^(2*(N-k))` where `r' ↦ H_N(w, 1, r')` is non-constant. -/
def apexA1 (N k : Nat) : Nat :=
  countRange (2 ^ (2 * (N - k))) (fun w =>
    isNonConst (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * (N - k)) * (1 + 2 * r'))))

/-- `B_{1,na}(N, k)`: count of `w < 2^(2*(N-k))` where `r' ↦ H_N(w, 1, r')` is non-affine. -/
def apexB1na (N k : Nat) : Nat :=
  countRange (2 ^ (2 * (N - k))) (fun w =>
    isNonAff (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * (N - k)) * (1 + 2 * r'))))

/-- `t`-step right-boundary signature `sig_t(z)` (length `t` list of `(a, a || b)` pairs, last `(false, a || b)`). -/
private def sig : Nat → Nat → List (Bool × Bool)
  | 0, _ => []
  | 1, z => [(false, z.testBit 0 || z.testBit 1)]
  | t + 2, z => (z.testBit 0, z.testBit 0 || z.testBit 1) :: sig (t + 1) (apexStep z)

/-- `apexH (m + t) (w + 2^(2m) * z)` depends on `z` ONLY through `sig t z`. -/
private theorem apexH_eq_of_sig_eq (t : Nat) (ht : 1 ≤ t) :
    ∀ m w z1 z2, w < 2 ^ (2 * m) → sig t z1 = sig t z2 →
      apexH (m + t) (w + 2 ^ (2 * m) * z1) = apexH (m + t) (w + 2 ^ (2 * m) * z2) := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro m w z1 z2 hw hsig
    by_cases ht0 : t = 0
    · subst ht0
      simp only [sig, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hsig
      -- `m + 1`: by `apexH_or_form` (`N = m + 1`), `apexH (m+1)` depends on bits `2m, 2m+1` only via OR!
      have hmod : ∀ z, apexH (m + 1) (w + 2 ^ (2 * m) * z) =
          apexH (m + 1) (w + 2 ^ (2 * m) * (bv (z.testBit 0) + 2 * bv (z.testBit 1))) := by
        intro z
        apply apexH_congr
        intro i hi
        rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) i hw,
            Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) i hw]
        by_cases him : i < 2 * m
        · simp [him]
        · rw [ite_eq_right him, ite_eq_right him]
          have h01 : i - 2 * m = 0 ∨ i - 2 * m = 1 := by omega
          rcases h01 with h | h <;> rw [h] <;> cases z.testBit 0 <;> cases z.testBit 1 <;> decide
      have hw' : w < 2 ^ (2 * (m + 1) - 2) := by
        have : 2 * (m + 1) - 2 = 2 * m := by omega
        rwa [this]
      rw [hmod z1, hmod z2]
      have h2m : 2 * m = 2 * (m + 1) - 2 := by omega
      rw [h2m, apexH_or_form (m + 1) (by omega) w hw', apexH_or_form (m + 1) (by omega) w hw', hsig]
    · have ht1 : 1 ≤ t := by omega
      have hsig_eq : sig (t + 1) z1 = sig (t + 1) z2 := hsig
      -- Unpack `t = t' + 1`:
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [sig, List.cons.injEq, Prod.mk.injEq] at hsig_eq
      rcases hsig_eq with ⟨⟨h0, hor⟩, htail⟩
      have hm1 : m + (t' + 2) = (m + (t' + 1)) + 1 := by omega
      rw [hm1, apexH, apexH]
      by_cases hm0 : m = 0
      · subst hm0
        have hw0 : w = 0 := by simp at hw; omega
        subst hw0
        simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, hor]
        congr 1
        have := ih (by omega) 0 0 (apexStep z1) (apexStep z2) (by decide) htail
        simpa using this
      · have hb0 : ∀ z, (w + 2 ^ (2 * m) * z).testBit 0 = w.testBit 0 := fun z => by
          rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) 0 hw]; simp [show 0 < 2 * m by omega]
        have hb1 : ∀ z, (w + 2 ^ (2 * m) * z).testBit 1 = w.testBit 1 := fun z => by
          rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) 1 hw]; simp [show 1 < 2 * m by omega]
        rw [hb0 z1, hb1 z1, hb0 z2, hb1 z2]
        congr 1
        let w' := (apexStep (w + 2 ^ (2 * m) * z1)) % 2 ^ (2 * m)
        have hw' : w' < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hdecomp : ∀ z, z.testBit 0 = z1.testBit 0 →
            (z.testBit 0 || z.testBit 1) = (z1.testBit 0 || z1.testBit 1) →
            apexStep (w + 2 ^ (2 * m) * z) = w' + 2 ^ (2 * m) * apexStep z := by
          intro z hz0 hzor
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w' (apexStep z) (2 * m) i hw']
          by_cases him : i < 2 * m
          · simp only [him, ↓reduceIte, w', Nat.testBit_mod_two_pow, decide_true, Bool.true_and, testBit_apexStep]
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) i hw,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z1 (2 * m) i hw]
            simp only [him, ↓reduceIte]
            by_cases hi1 : i + 1 < 2 * m
            · rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 1) hw,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z1 (2 * m) (i + 1) hw]
              simp only [hi1, ↓reduceIte]
              by_cases hi2 : i + 2 < 2 * m
              · rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 2) hw,
                    Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z1 (2 * m) (i + 2) hw]
                simp only [hi2, ↓reduceIte]
              · have hsub : i + 2 - 2 * m = 0 := by omega
                rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 2) hw,
                    Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z1 (2 * m) (i + 2) hw]
                simp only [hi2, ↓reduceIte, hsub, hz0]
            · have hsub1 : i + 1 - 2 * m = 0 := by omega
              have hsub2 : i + 2 - 2 * m = 1 := by omega
              have hnot2 : ¬ (i + 2 < 2 * m) := by omega
              rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 1) hw, ite_eq_right hi1, hsub1,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z1 (2 * m) (i + 1) hw, ite_eq_right hi1, hsub1,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 2) hw, ite_eq_right hnot2, hsub2,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z1 (2 * m) (i + 2) hw, ite_eq_right hnot2, hsub2, hzor]
          · rw [ite_eq_right him, testBit_apexStep, testBit_apexStep]
            have hnot1 : ¬ (i + 1 < 2 * m) := by omega
            have hnot2 : ¬ (i + 2 < 2 * m) := by omega
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) i hw, ite_eq_right him,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 1) hw, ite_eq_right hnot1,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w z (2 * m) (i + 2) hw, ite_eq_right hnot2]
            have s1 : i + 1 - 2 * m = (i - 2 * m) + 1 := by omega
            have s2 : i + 2 - 2 * m = (i - 2 * m) + 2 := by omega
            rw [s1, s2]
        rw [hdecomp z1 rfl rfl, hdecomp z2 h0.symm hor.symm]
        exact ih (by omega) m w' (apexStep z1) (apexStep z2) hw' htail

/-- Exact Type (I) / Type (II) wavefront invariant at index `p ≥ 1`:
- Type (I): `a[p-1] = true`, `(a[p], a[p+1]) = (true, false)`, `(b[p], b[p+1]) = (false, true)`
- Type (II): `a[p-1] = false`, `(a[p], a[p+1]) = (true, false)`, `(b[p], b[p+1]) = (true, true)`
Notice `apexStep` swaps Type (I) ↔ Type (II) at the SAME index `p` while preserving `a[i] = b[i]` for `i < p`! -/
private def wfInvExact (p a b : Nat) : Prop :=
  1 ≤ p ∧
  (∀ i < p, a.testBit i = b.testBit i) ∧
  (∀ i, p + 2 ≤ i → a.testBit i = false ∧ b.testBit i = false) ∧
  ((a.testBit (p - 1) = true ∧
    a.testBit p = true ∧ a.testBit (p + 1) = false ∧ b.testBit p = false ∧ b.testBit (p + 1) = true) ∨
   (a.testBit (p - 1) = false ∧
    a.testBit p = true ∧ a.testBit (p + 1) = false ∧ b.testBit p = true ∧ b.testBit (p + 1) = true))

private theorem wfInvExact_stepT (p a b : Nat) (h : wfInvExact p a b) :
    wfInvExact p (apexStep a) (apexStep b) := by
  rcases h with ⟨hp, hlo, hhi, hmid⟩
  have ha2 : a.testBit (p + 2) = false := (hhi (p + 2) (Nat.le_refl _)).1
  have hb2 : b.testBit (p + 2) = false := (hhi (p + 2) (Nat.le_refl _)).2
  have ha3 : a.testBit (p + 3) = false := (hhi (p + 3) (by omega)).1
  have hb3 : b.testBit (p + 3) = false := (hhi (p + 3) (by omega)).2
  have hpm1 : p - 1 + 1 = p := by omega
  have hpm2 : p - 1 + 2 = p + 1 := by omega
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro i hi
    rw [testBit_apexStep, testBit_apexStep, hlo i hi]
    by_cases hi1 : i + 1 < p
    · rw [hlo (i + 1) hi1]
      by_cases hi2 : i + 2 < p
      · rw [hlo (i + 2) hi2]
      · have e1 : i + 1 = p - 1 := by omega
        have e2 : i + 2 = p := by omega
        rw [e1, e2]
        rcases hmid with ⟨ham1, hap, _, hbp, _⟩ | ⟨_, hap, _, hbp, _⟩
        · rw [← hlo (p - 1) (by omega), ham1]; simp
        · rw [hap, hbp]
    · have e1 : i + 1 = p := by omega
      have e2 : i + 2 = p + 1 := by omega
      rw [e1, e2]
      rcases hmid with ⟨_, hap, hap1, hbp, hbp1⟩ | ⟨_, hap, hap1, hbp, hbp1⟩ <;>
        simp [hap, hap1, hbp, hbp1]
  · intro i hi
    rw [testBit_apexStep, testBit_apexStep]
    have h0 := hhi i hi
    have h1 := hhi (i + 1) (by omega)
    have h2 := hhi (i + 2) (by omega)
    simp [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · rcases hmid with ⟨ham1, hap, hap1, hbp, hbp1⟩ | ⟨ham1, hap, hap1, hbp, hbp1⟩
    · right
      simp only [testBit_apexStep, hpm1, hpm2, ham1, hap, hap1, hbp, hbp1, ha2, hb2, ha3, hb3]
      decide
    · left
      simp only [testBit_apexStep, hpm1, hpm2, ham1, hap, hap1, hbp, hbp1, ha2, hb2, ha3, hb3]
      decide

private theorem sig_eq_of_wfInvExact (t : Nat) :
    ∀ p a b, 2 ≤ p → wfInvExact p a b → sig t a = sig t b := by
  induction t with
  | zero => intro _ _ _ _ _; rfl
  | succ t ih =>
    intro p a b hp hwf
    cases t with
    | zero =>
      simp only [sig, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
      rw [hwf.2.1 0 (by omega), hwf.2.1 1 (by omega)]
    | succ t =>
      simp only [sig, List.cons.injEq, Prod.mk.injEq]
      refine ⟨⟨hwf.2.1 0 (by omega), ?_⟩, ih p (apexStep a) (apexStep b) hp (wfInvExact_stepT p a b hwf)⟩
      rw [hwf.2.1 0 (by omega), hwf.2.1 1 (by omega)]

/-- Period-2 invariant for `e_2 ⊕ e_3`: `(0,0,1,0,...)` vs `(0,0,1,1,0,...)` swapping with
`(1,1,1,0,...)` vs `(1,1,0,1,0,...)`. -/
private theorem sig_eq_e23 (t : Nat) :
    sig t (apexStep (1 + 2 * 3)) = sig t (apexStep (1 + 2 * 5)) := by
  have h1 : apexStep (1 + 2 * 3) = 4 := by decide
  have h2 : apexStep (1 + 2 * 5) = 12 := by decide
  rw [h1, h2]
  have hpair : ∀ k, sig k 4 = sig k 12 ∧ sig k 7 = sig k 11 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k =>
        have s4 : apexStep 4 = 7 := by decide
        have s12 : apexStep 12 = 11 := by decide
        have s7 : apexStep 7 = 4 := by decide
        have s11 : apexStep 11 = 12 := by decide
        simp only [sig, s4, s12, s7, s11]
        exact ⟨by rw [ih.2]; rfl, by rw [ih.1]; rfl⟩
  exact (hpair t).1

/-- Period-2 invariant for `e_1 ⊕ e_2`: `(0,1,0,...)` vs `(0,1,1,0,...)` swapping with
`(1,1,0,...)` vs `(1,0,1,0,...)`. -/
private theorem sig_eq_e12 (t : Nat) :
    sig t (apexStep (1 + 2 * 1)) = sig t (apexStep (1 + 2 * 2)) := by
  have h1 : apexStep (1 + 2 * 1) = 2 := by decide
  have h2 : apexStep (1 + 2 * 2) = 6 := by decide
  rw [h1, h2]
  have hpair : ∀ k, sig k 2 = sig k 6 ∧ sig k 3 = sig k 5 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k =>
        have s2 : apexStep 2 = 3 := by decide
        have s6 : apexStep 6 = 5 := by decide
        have s3 : apexStep 3 = 2 := by decide
        have s5 : apexStep 5 = 6 := by decide
        simp only [sig, s2, s6, s3, s5]
        exact ⟨by rw [ih.2]; rfl, by rw [ih.1]; rfl⟩
  exact (hpair t).1

/-- Basis witnesses `e_j` (`2 ≤ j < 2*t + 1` in `r'`-indexing, corresponding to bit `j+1 ≥ 3` in `1 + 2*r'`):
`r_a = 1 <<< (j - 1)`, `r_b = (1 <<< (j - 1)) ^^^ (1 <<< j)` satisfy `wfInvExact j (apexStep (1 + 2*r_a)) (apexStep (1 + 2*r_b))`! -/
private theorem wfInvExact_basis (j : Nat) (hj : 2 ≤ j) :
    wfInvExact j
      (apexStep (1 + 2 * (1 <<< (j - 1))))
      (apexStep (1 + 2 * ((1 <<< (j - 1)) ^^^ (1 <<< j)))) := by
  have hxa : ∀ i, (1 + 2 * (1 <<< (j - 1))).testBit i = (i == 0 || i == j) := by
    intro i
    have h1 : 1 + 2 * (1 <<< (j - 1)) = 1 + (1 <<< j) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have : 2 * 2 ^ (j - 1) = 2 ^ j := by
        have : j = (j - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    have hlt : 1 < 2 ^ j := Nat.one_lt_two_pow (by omega)
    have hadd : 1 + 2 ^ j = 1 + 1 * 2 ^ j := by omega
    rw [hadd, testBit_add_mul_two_pow 1 1 j i hlt]
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      have hne : (i == j) = false := beq_false_of_ne (by omega)
      rw [hne, Bool.or_false]
      cases i with
      | zero => decide
      | succ i' =>
        have h1lt : 1 < 2 ^ (i' + 1) := Nat.one_lt_two_pow (by omega)
        simp [Nat.testBit_lt_two_pow h1lt]
    · rw [ite_eq_right hij]
      have hne0 : (i == 0) = false := beq_false_of_ne (by omega)
      rw [hne0, Bool.false_or]
      by_cases heq : i = j
      · subst heq; simp
      · have hne : (i == j) = false := beq_false_of_ne heq
        rw [hne]
        have h1lt : 1 < 2 ^ (i - j) := Nat.one_lt_two_pow (by omega)
        exact Nat.testBit_lt_two_pow h1lt
  have hxb : ∀ i, (1 + 2 * ((1 <<< (j - 1)) ^^^ (1 <<< j))).testBit i =
      (i == 0 || i == j || i == j + 1) := by
    intro i
    have hxor : (1 <<< (j - 1)) ^^^ (1 <<< j) = 2 ^ (j - 1) + 2 ^ j := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
      have hadd1 : 2 ^ (j - 1) + 2 ^ j = 2 ^ (j - 1) + 1 * 2 ^ j := by omega
      rw [hadd1]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow,
          testBit_add_mul_two_pow (2 ^ (j - 1)) 1 j k (Nat.pow_lt_pow_right (by omega) (by omega))]
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte, Nat.testBit_two_pow]
        have hne : decide (j = k) = false := decide_eq_false (by omega)
        rw [hne, Bool.xor_false]
      · simp only [hkj, ↓reduceIte]
        have hne1 : decide (j - 1 = k) = false := decide_eq_false (by omega)
        rw [hne1, Bool.false_xor]
        by_cases heq : j = k
        · rw [heq]; simp only [decide_true, Nat.sub_self]; decide
        · have hne2 : decide (j = k) = false := decide_eq_false heq
          rw [hne2]
          exact (Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))).symm
    have h1 : 1 + 2 * ((1 <<< (j - 1)) ^^^ (1 <<< j)) = 1 + 3 * 2 ^ j := by
      rw [hxor]
      have : 2 * 2 ^ (j - 1) = 2 ^ j := by
        have : j = (j - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      omega
    rw [h1, testBit_add_mul_two_pow 1 3 j i (Nat.one_lt_two_pow (by omega))]
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      have h1' : (i == j) = false := beq_false_of_ne (by omega)
      have h2' : (i == j + 1) = false := beq_false_of_ne (by omega)
      rw [h1', h2', Bool.or_false, Bool.or_false]
      cases i with
      | zero => decide
      | succ i' =>
        have h1lt : 1 < 2 ^ (i' + 1) := Nat.one_lt_two_pow (by omega)
        simp [Nat.testBit_lt_two_pow h1lt]
    · rw [ite_eq_right hij]
      have h0' : (i == 0) = false := beq_false_of_ne (by omega)
      rw [h0', Bool.false_or]
      by_cases heq0 : i = j
      · subst heq0; simp
      · by_cases heq1 : i = j + 1
        · subst heq1
          have h1' : j + 1 - j = 1 := by omega
          rw [h1']
          simp only [beq_self_eq_true, Bool.or_true]
          decide
        · have h1' : (i == j) = false := beq_false_of_ne heq0
          have h2' : (i == j + 1) = false := beq_false_of_ne heq1
          rw [h1', h2', Bool.or_false]
          have h3lt : 3 < 2 ^ (i - j) := by
            have : 2 ≤ i - j := by omega
            have h4 : 2 ^ 2 ≤ 2 ^ (i - j) := Nat.pow_le_pow_right (by omega) this
            omega
          exact Nat.testBit_lt_two_pow h3lt
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    rw [testBit_apexStep, testBit_apexStep, hxa i, hxa (i + 1), hxa (i + 2),
        hxb i, hxb (i + 1), hxb (i + 2)]
    by_cases h1 : i + 1 = j
    · have e0 : (i == 0) = (i == 0) := rfl
      have e1 : (i == j) = false := beq_false_of_ne (by omega)
      have e2 : (i == j + 1) = false := beq_false_of_ne (by omega)
      have e3 : (i + 1 == j) = true := beq_iff_eq.mpr h1
      have e4 : (i + 2 == j + 1) = true := beq_iff_eq.mpr (by omega)
      simp [e1, e2, e3, e4]
    · have e1 : (i == j + 1) = false := beq_false_of_ne (by omega)
      have e2 : (i + 1 == j + 1) = false := beq_false_of_ne (by omega)
      have e3 : (i + 2 == j + 1) = false := beq_false_of_ne (by omega)
      simp [e1, e2, e3]
  · intro i hi
    rw [testBit_apexStep, testBit_apexStep, hxa i, hxa (i + 1), hxa (i + 2),
        hxb i, hxb (i + 1), hxb (i + 2)]
    have a0 : (i == 0) = false := beq_false_of_ne (by omega)
    have a1 : (i == j) = false := beq_false_of_ne (by omega)
    have a2 : (i == j + 1) = false := beq_false_of_ne (by omega)
    have b0 : (i + 1 == 0) = false := beq_false_of_ne (by omega)
    have b1 : (i + 1 == j) = false := beq_false_of_ne (by omega)
    have b2 : (i + 1 == j + 1) = false := beq_false_of_ne (by omega)
    have c0 : (i + 2 == 0) = false := beq_false_of_ne (by omega)
    have c1 : (i + 2 == j) = false := beq_false_of_ne (by omega)
    have c2 : (i + 2 == j + 1) = false := beq_false_of_ne (by omega)
    simp [a0, a1, a2, b0, b1, b2, c0, c1, c2]
  · left
    simp only [testBit_apexStep, hxa, hxb]
    have h0 : (j - 1 == 0) = false := beq_false_of_ne (by omega)
    have h1 : (j - 1 == j) = false := beq_false_of_ne (by omega)
    have h2 : (j - 1 + 1 == j) = true := beq_iff_eq.mpr (by omega)
    have h3 : (j == 0) = false := beq_false_of_ne (by omega)
    have h4 : (j + 1 == 0) = false := beq_false_of_ne (by omega)
    have h5 : (j + 1 == j) = false := beq_false_of_ne (by omega)
    have h6 : (j + 2 == 0) = false := beq_false_of_ne (by omega)
    have h7 : (j + 2 == j) = false := beq_false_of_ne (by omega)
    have h8 : (j + 2 == j + 1) = false := beq_false_of_ne (by omega)
    have h9 : (j + 3 == 0) = false := beq_false_of_ne (by omega)
    have h10 : (j + 3 == j) = false := beq_false_of_ne (by omega)
    have h11 : (j + 3 == j + 1) = false := beq_false_of_ne (by omega)
    have h12 : (j == j + 1) = false := beq_false_of_ne (by omega)
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- Internal proof of the right-boundary signature factorization and `2 * apexA1 N k` bound. -/
private theorem apexB1na_eq_apexA1_and_nl (N k : Nat) (hk : 2 ≤ k) (hkN : k ≤ N) :
    apexB1na N k = apexA1 N k ∧
    ∀ c mask, hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥ 2 * apexA1 N k := by
  let m := N - k
  let t := k - 1
  have ht : 1 ≤ t := by omega
  have hNeq : N = (m + t) + 1 := by omega
  -- Step 1: for any `w < 2^(2m)`, `r' ↦ apexH N (w + 2^(2m) * (1 + 2 * r'))` factors through `sig t (apexStep (1 + 2 * r'))`:
  have hfactor : ∀ w < 2 ^ (2 * m), ∀ r1 r2 : Nat,
      sig t (apexStep (1 + 2 * r1)) = sig t (apexStep (1 + 2 * r2)) →
      apexH N (w + 2 ^ (2 * m) * (1 + 2 * r1)) = apexH N (w + 2 ^ (2 * m) * (1 + 2 * r2)) := by
    intro w hw r1 r2 hsig
    rw [hNeq, apexH, apexH]
    by_cases hm0 : m = 0
    · have hw0 : w = 0 := by rw [hm0] at hw; simp at hw; omega
      subst hw0
      have hb0 : ∀ r, (1 + 2 * r).testBit 0 = true := by
        intro r; rw [Nat.testBit_zero]; simp
      simp only [hm0, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add, hb0, Bool.true_or]
      congr 1
      have := apexH_eq_of_sig_eq t ht 0 0 (apexStep (1 + 2 * r1)) (apexStep (1 + 2 * r2)) (by decide) hsig
      simpa using this
    · have hb0 : ∀ r, (w + 2 ^ (2 * m) * (1 + 2 * r)).testBit 0 = w.testBit 0 := fun r => by
        rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) 0 hw]; simp [show 0 < 2 * m by omega]
      have hb1 : ∀ r, (w + 2 ^ (2 * m) * (1 + 2 * r)).testBit 1 = w.testBit 1 := fun r => by
        rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) 1 hw]; simp [show 1 < 2 * m by omega]
      rw [hb0 r1, hb1 r1, hb0 r2, hb1 r2]
      congr 1
      -- `apexStep (w + 2^(2m) * (1 + 2*r))` has low `2m` bits INDEPENDENT of `r` (since `(1 + 2*r).testBit 0 = true`!):
      let w' := (apexStep (w + 2 ^ (2 * m) * 1)) % 2 ^ (2 * m)
      have hw' : w' < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hdecomp : ∀ r, apexStep (w + 2 ^ (2 * m) * (1 + 2 * r)) =
          w' + 2 ^ (2 * m) * apexStep (1 + 2 * r) := by
        intro r
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w' _ (2 * m) i hw']
        by_cases him : i < 2 * m
        · simp only [him, ↓reduceIte, w', Nat.testBit_mod_two_pow, decide_true, Bool.true_and, testBit_apexStep]
          rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) i hw,
              Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) i hw]
          simp only [him, ↓reduceIte]
          by_cases hi1 : i + 1 < 2 * m
          · rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 1) hw,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 1) hw]
            simp only [hi1, ↓reduceIte]
            by_cases hi2 : i + 2 < 2 * m
            · rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw]
              simp only [hi2, ↓reduceIte]
            · have hsub : i + 2 - 2 * m = 0 := by omega
              rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw,
                  Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw]
              simp only [hi2, ↓reduceIte, hsub]
              have hbit0 : (1 + 2 * r).testBit 0 = true := by rw [Nat.testBit_zero]; simp
              simp [hbit0]
          · have hsub1 : i + 1 - 2 * m = 0 := by omega
            have hsub2 : i + 2 - 2 * m = 1 := by omega
            have hnot2 : ¬ (i + 2 < 2 * m) := by omega
            rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 1) hw,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 1) hw,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw,
                Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw]
            simp only [hi1, hnot2, ↓reduceIte, hsub1, hsub2]
            have hbit0 : (1 + 2 * r).testBit 0 = true := by rw [Nat.testBit_zero]; simp
            simp [hbit0]
        · simp only [him, ↓reduceIte, testBit_apexStep]
          have hnot1 : ¬ (i + 1 < 2 * m) := by omega
          have hnot2 : ¬ (i + 2 < 2 * m) := by omega
          rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) i hw,
              Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 1) hw,
              Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w _ (2 * m) (i + 2) hw]
          simp only [him, hnot1, hnot2, ↓reduceIte]
          have s1 : i + 1 - 2 * m = (i - 2 * m) + 1 := by omega
          have s2 : i + 2 - 2 * m = (i - 2 * m) + 2 := by omega
          rw [s1, s2]
      rw [hdecomp r1, hdecomp r2]
      exact apexH_eq_of_sig_eq t ht m w' (apexStep (1 + 2 * r1)) (apexStep (1 + 2 * r2)) hw' hsig
  -- Step 2: if `f(r') := apexH N (w + 2^(2m) * (1 + 2*r'))` is affine on `2*k - 1 = 2*t + 1` bits, then `f` is constant!
  have hpointwise : ∀ w < 2 ^ (2 * m),
      isNonAff (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * m) * (1 + 2 * r'))) =
      isNonConst (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * m) * (1 + 2 * r'))) := by
    intro w hw
    let f : Nat → Bool := fun r' => apexH N (w + 2 ^ (2 * m) * (1 + 2 * r'))
    apply Bool.eq_iff_iff.mpr
    rw [isNonAff_iff, isNonConst_iff]
    constructor
    · intro hna
      rcases hna (f 0) 0 with ⟨x, hx, hfx⟩
      have h0 : innerPar (2 * k - 1) 0 x = false := by
        suffices ∀ d, innerPar d 0 x = false from this (2 * k - 1)
        intro d; induction d with | zero => rfl | succ d ihd => simp [innerPar, ihd]
      simp only [affFn, h0, Bool.xor_false] at hfx
      exact ⟨x, hx, hfx⟩
    · intro ⟨x, hx, hfx⟩ c mask
      -- By contradiction: if `∀ r' < 2^(2k-1), f r' = c ^^ innerPar (2k-1) mask r'`, then
      -- `mask.testBit j = false` for ALL `j < 2*k - 1`, contradicting `f x ≠ f 0`!
      by_cases hall : ∀ r' < 2 ^ (2 * k - 1), f r' = affFn (2 * k - 1) c mask r'
      · exfalso
        have hzero_diff : ∀ r1 r2, r1 < 2 ^ (2 * k - 1) → r2 < 2 ^ (2 * k - 1) →
            sig t (apexStep (1 + 2 * r1)) = sig t (apexStep (1 + 2 * r2)) →
            innerPar (2 * k - 1) mask (r1 ^^^ r2) = false := by
          intro r1 r2 hr1 hr2 hsig
          have heq := hfactor w hw r1 r2 hsig
          have h1 := hall r1 hr1
          have h2 := hall r2 hr2
          change f r1 = f r2 at heq
          rw [h1, h2] at heq
          simp only [affFn] at heq
          rw [innerPar_xor_right]
          generalize innerPar (2 * k - 1) mask r1 = b1 at heq ⊢
          generalize innerPar (2 * k - 1) mask r2 = b2 at heq ⊢
          revert heq; cases c <;> cases b1 <;> cases b2 <;> decide
        have hmask0 : ∀ j < 2 * k - 1, mask.testBit j = false := by
          by_cases ht1 : t = 1
          · -- Base `t = 1` (`2*k - 1 = 3`): `0, 1, 2, 4` all have `sig 1 (apexStep (1 + 2*r)) = [(false, true)]`!
            intro j hj
            have h3 : 2 * k - 1 = 3 := by omega
            have hsig0 : sig 1 (apexStep (1 + 2 * 0)) = [(false, true)] := by decide
            have hsig1 : sig 1 (apexStep (1 + 2 * 1)) = [(false, true)] := by decide
            have hsig2 : sig 1 (apexStep (1 + 2 * 2)) = [(false, true)] := by decide
            have hsig4 : sig 1 (apexStep (1 + 2 * 4)) = [(false, true)] := by decide
            have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hj3 with rfl | rfl | rfl
            · have h8 : 2 ^ (2 * k - 1) = 8 := by rw [h3]
              have := hzero_diff 0 1 (by omega) (by omega) (by rw [ht1, hsig0, hsig1])
              have e1 : (0 ^^^ 1) = 1 <<< 0 := by decide
              rw [e1, innerPar_unit (2 * k - 1) mask 0 (by omega)] at this; exact this
            · have h8 : 2 ^ (2 * k - 1) = 8 := by rw [h3]
              have := hzero_diff 0 2 (by omega) (by omega) (by rw [ht1, hsig0, hsig2])
              have e2 : (0 ^^^ 2) = 1 <<< 1 := by decide
              rw [e2, innerPar_unit (2 * k - 1) mask 1 (by omega)] at this; exact this
            · have h8 : 2 ^ (2 * k - 1) = 8 := by rw [h3]
              have := hzero_diff 0 4 (by omega) (by omega) (by rw [ht1, hsig0, hsig4])
              have e4 : (0 ^^^ 4) = 1 <<< 2 := by decide
              rw [e4, innerPar_unit (2 * k - 1) mask 2 (by omega)] at this; exact this
          · -- General `t ≥ 2` (`2*k - 1 ≥ 5`):
            have ht2 : 2 ≤ t := by omega
            have hge2 : ∀ j, 2 ≤ j → j < 2 * k - 1 → mask.testBit j = false := by
              intro j hj2 hjlt
              let ra := 1 <<< (j - 1)
              let rb := (1 <<< (j - 1)) ^^^ (1 <<< j)
              have hra : ra < 2 ^ (2 * k - 1) := by
                simp only [ra, Nat.shiftLeft_eq, Nat.one_mul]
                exact Nat.pow_lt_pow_right (by omega) (by omega)
              have hrb : rb < 2 ^ (2 * k - 1) := by
                have hxor : rb = 2 ^ (j - 1) + 2 ^ j := by
                  simp only [rb, Nat.shiftLeft_eq, Nat.one_mul]
                  have hadd1 : 2 ^ (j - 1) + 2 ^ j = 2 ^ (j - 1) + 1 * 2 ^ j := by omega
                  rw [hadd1]
                  apply Nat.eq_of_testBit_eq; intro q
                  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow,
                      testBit_add_mul_two_pow (2 ^ (j - 1)) 1 j q (Nat.pow_lt_pow_right (by omega) (by omega))]
                  by_cases hqj : q < j
                  · simp only [hqj, ↓reduceIte, Nat.testBit_two_pow]
                    have hne : decide (j = q) = false := decide_eq_false (by omega)
                    rw [hne, Bool.xor_false]
                  · simp only [hqj, ↓reduceIte]
                    have hne1 : decide (j - 1 = q) = false := decide_eq_false (by omega)
                    rw [hne1, Bool.false_xor]
                    by_cases heq : j = q
                    · rw [heq]; simp only [decide_true, Nat.sub_self]; decide
                    · have hne2 : decide (j = q) = false := decide_eq_false heq
                      rw [hne2]
                      exact (Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))).symm
                rw [hxor]
                have h1 : 2 ^ (j - 1) < 2 ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
                have h2 : 2 ^ (j + 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                rw [Nat.pow_succ] at h2; omega
              have hsig := sig_eq_of_wfInvExact t j _ _ hj2 (wfInvExact_basis j hj2)
              have hz := hzero_diff ra rb hra hrb hsig
              have hxoreq : ra ^^^ rb = 1 <<< j := by
                simp only [ra, rb, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              rw [hxoreq, innerPar_unit (2 * k - 1) mask j hjlt] at hz
              exact hz
            have hm2 : mask.testBit 2 = false := hge2 2 (by omega) (by omega)
            have hm12 : (mask.testBit 1 ^^ mask.testBit 2) = false := by
              have h5lt : 5 < 2 ^ (2 * k - 1) := by
                have : 2 ^ 5 ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              have hz := hzero_diff 3 5 (by omega) h5lt (sig_eq_e23 t)
              have e35 : 3 ^^^ 5 = (1 <<< 1) ^^^ (1 <<< 2) := by decide
              rw [e35, innerPar_xor_right, innerPar_unit (2 * k - 1) mask 1 (by omega),
                  innerPar_unit (2 * k - 1) mask 2 (by omega)] at hz
              exact hz
            have hm1 : mask.testBit 1 = false := by
              rw [hm2, Bool.xor_false] at hm12; exact hm12
            have hm01 : (mask.testBit 0 ^^ mask.testBit 1) = false := by
              have h2lt : 2 < 2 ^ (2 * k - 1) := by
                have : 2 ^ 5 ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              have hz := hzero_diff 1 2 (by omega) h2lt (sig_eq_e12 t)
              have e12 : 1 ^^^ 2 = (1 <<< 0) ^^^ (1 <<< 1) := by decide
              rw [e12, innerPar_xor_right, innerPar_unit (2 * k - 1) mask 0 (by omega),
                  innerPar_unit (2 * k - 1) mask 1 (by omega)] at hz
              exact hz
            have hm0 : mask.testBit 0 = false := by
              rw [hm1, Bool.xor_false] at hm01; exact hm01
            intro j hj
            by_cases hj0 : j = 0
            · subst hj0; exact hm0
            · by_cases hj1 : j = 1
              · subst hj1; exact hm1
              · exact hge2 j (by omega) hj
        -- Now `innerPar (2k-1) mask r' = false` for ALL `r'`, so `f x = c = f 0`, contradiction!
        have hip0 : ∀ r', innerPar (2 * k - 1) mask r' = false := by
          intro r'
          have : ∀ d ≤ 2 * k - 1, innerPar d mask r' = false := by
            intro d hd
            induction d with
            | zero => rfl
            | succ d ihd =>
              simp only [innerPar, hmask0 d (by omega), Bool.false_and, Bool.false_xor, ihd (by omega)]
          exact this (2 * k - 1) (Nat.le_refl _)
        have hfx_eq := hall x hx
        have hf0_eq := hall 0 (Nat.two_pow_pos _)
        simp only [affFn, hip0, Bool.xor_false] at hfx_eq hf0_eq
        exact hfx (hfx_eq.trans hf0_eq.symm)
      · -- Constructively find a witness `r' < 2^(2k-1)` with `f r' ≠ affFn (2k-1) c mask r'`:
        have hpos : 0 < countRange (2 ^ (2 * k - 1)) (fun r' => f r' != affFn (2 * k - 1) c mask r') := by
          by_cases h0 : countRange (2 ^ (2 * k - 1)) (fun r' => f r' != affFn (2 * k - 1) c mask r') = 0
          · exfalso; apply hall; intro r' hr'
            have := (countRange_eq_zero_iff _ _).mp h0 r' hr'
            simpa [bne_eq_false_iff_eq] using this
          · omega
        rcases (countRange_pos_iff _ _).mp hpos with ⟨r', hr', hne⟩
        exact ⟨r', hr', by simpa [bne_iff_ne] using hne⟩
  have hB1eq : apexB1na N k = apexA1 N k := countRange_congr _ _ _ hpointwise
  refine ⟨hB1eq, ?_⟩
  -- Step 3: `hamDist (2*N + 1) (apexN N) (affFn (2*N + 1) c mask) ≥ 2 * apexA1 N k`!
  intro c mask
  rw [hamDist_apexN_affFn]
  cases mask.testBit 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hA1le : apexA1 N k ≤ 2 ^ (2 * m) := countRange_le _ _
    have hpowle : 2 * 2 ^ (2 * m) ≤ 2 ^ (2 * N) := by
      have : 2 * m + 1 ≤ 2 * N := by omega
      have h1 : 2 ^ (2 * m + 1) ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) this
      rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1
    omega
  · simp only [↓reduceIte]
    -- Show `hamDist (2*N) (apexH N) (affFn (2*N) c M) ≥ apexB1na N k`!
    let M := mask >>> 1
    have hge : hamDist (2 * N) (apexH N) (affFn (2 * N) c M) ≥ apexB1na N k := by
      simp only [hamDist]
      have hsplit2N : 2 ^ (2 * N) = 2 ^ (2 * m) * 2 ^ (2 * k) := by
        rw [← Nat.pow_add]; congr 1; omega
      -- Swap order of summation: for each `w < 2^(2m)`, count `r' < 2^(2k-1)` with `r = 1 + 2*r'`!
      -- Even simpler: prove `countRange (2^(2m) * 2^(2k)) P ≥ countRange (2^(2m)) (fun w => 0 < countRange (2^(2k-1)) (fun r' => P (w + 2^(2m) * (1 + 2*r'))))`!
      let P : Nat → Bool := fun x => apexH N x != affFn (2 * N) c M x
      have hsum_swap : countRange (2 ^ (2 * m) * 2 ^ (2 * k)) P =
          sumRangeNat (2 ^ (2 * m)) (fun w =>
            countRange (2 ^ (2 * k)) (fun r => P (w + 2 ^ (2 * m) * r))) := by
        rw [countRange_mul]
        -- Swap `sumRangeNat (2^(2k)) (fun r => countRange (2^(2m)) (fun w => P (r * 2^(2m) + w)))`:
        have hswap : ∀ A B (Q : Nat → Nat → Bool),
            sumRangeNat B (fun r => countRange A (fun w => Q w r)) =
            sumRangeNat A (fun w => countRange B (fun r => Q w r)) := by
          intro A B Q
          induction B with
          | zero =>
            simp only [sumRangeNat]
            symm
            suffices ∀ a, sumRangeNat a (fun _ => 0) = 0 from this A
            intro a; induction a with | zero => rfl | succ a iha => simp [sumRangeNat, iha]
          | succ B ihB =>
            simp only [sumRangeNat, ihB]
            have hadd : sumRangeNat A (fun w => countRange (B + 1) (fun r => Q w r)) =
                sumRangeNat A (fun w => countRange B (fun r => Q w r)) +
                sumRangeNat A (fun w => bv (Q w B)) := by
              rw [← sumRangeNat_add_fn]; rfl
            rw [hadd]; congr 1
            suffices ∀ a, countRange a (fun w => Q w B) = sumRangeNat a (fun w => bv (Q w B)) from this A
            intro a; induction a with | zero => rfl | succ a iha => simp [countRange, sumRangeNat, iha]
        rw [hswap (2 ^ (2 * m)) (2 ^ (2 * k)) (fun w r => P (r * 2 ^ (2 * m) + w))]
        apply sumRangeNat_congr
        intro w _
        apply countRange_congr
        intro r _
        have : r * 2 ^ (2 * m) + w = w + 2 ^ (2 * m) * r := by rw [Nat.mul_comm, Nat.add_comm]
        rw [this]
      rw [hsplit2N, hsum_swap]
      -- Now for each `w < 2^(2m)`, if `isNonAff (2k-1) (f_w) = true`, then `countRange (2^(2k)) ... ≥ 1`!
      have hterm_ge : ∀ w < 2 ^ (2 * m),
          bv (isNonAff (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * m) * (1 + 2 * r')))) ≤
          countRange (2 ^ (2 * k)) (fun r => P (w + 2 ^ (2 * m) * r)) := by
        intro w hw
        cases hna : isNonAff (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * m) * (1 + 2 * r')))
        · simp [bv]
        · simp only [bv]
          have hna' := (isNonAff_iff _ _).mp hna
          -- Restriction of `affFn (2*N) c M` to `w + 2^(2m) * (1 + 2 * r')` is affine in `r'`!
          let c' := c ^^ innerPar (2 * m) (M % 2 ^ (2 * m)) w ^^ (M / 2 ^ (2 * m)).testBit 0
          let mask' := (M / 2 ^ (2 * m)) >>> 1
          rcases hna' c' mask' with ⟨r', hr', hne⟩
          have hr_lt : 1 + 2 * r' < 2 ^ (2 * k) := by
            have : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
            omega
          -- Show `P (w + 2^(2m) * (1 + 2*r')) = true`:
          have hPtrue : P (w + 2 ^ (2 * m) * (1 + 2 * r')) = true := by
            simp only [P, bne_iff_ne]
            intro heq
            apply hne
            rw [heq]
            simp only [affFn]
            have h2N : 2 * N = 2 * m + 2 * k := by omega
            have hMeq : M = M % 2 ^ (2 * m) + (M / 2 ^ (2 * m)) * 2 ^ (2 * m) := by
              rw [Nat.mul_comm (M / 2 ^ (2 * m)) (2 ^ (2 * m))]; exact (Nat.mod_add_div M (2 ^ (2 * m))).symm
            have hMhi_eq : M / 2 ^ (2 * m) = bv ((M / 2 ^ (2 * m)).testBit 0) + mask' * 2 ^ 1 := by
              simp only [mask', Nat.pow_one, Nat.shiftRight_eq_div_pow]
              have h0 : (M / 2 ^ (2 * m)) % 2 = bv ((M / 2 ^ (2 * m)).testBit 0) := by
                have hm := Nat.mod_lt (M / 2 ^ (2 * m)) (by omega : 0 < 2)
                have h01 : (M / 2 ^ (2 * m)) % 2 = 0 ∨ (M / 2 ^ (2 * m)) % 2 = 1 := by omega
                rcases h01 with h | h <;> simp [Nat.testBit_zero, h, bv]
              rw [← h0]; omega
            rw [h2N, Nat.mul_comm (2 ^ (2 * m))]
            conv => lhs; rw [hMeq]
            rw [innerPar_split (2 * m) (2 * k) (M % 2 ^ (2 * m)) (M / 2 ^ (2 * m)) w (1 + 2 * r')
                  (Nat.mod_lt _ (Nat.two_pow_pos _)) hw]
            have h2k : 2 * k = 1 + (2 * k - 1) := by omega
            have hr1_eq : 1 + 2 * r' = 1 + r' * 2 ^ 1 := by omega
            have hsplit2 : innerPar (2 * k) (M / 2 ^ (2 * m)) (1 + 2 * r') =
                ((M / 2 ^ (2 * m)).testBit 0 ^^ innerPar (2 * k - 1) mask' r') := by
              conv => lhs; rw [h2k, hr1_eq, hMhi_eq]
              rw [innerPar_split 1 (2 * k - 1) _ mask' 1 r' (bv_lt_two _) (by decide)]
              have h1 : ∀ b : Bool, innerPar 1 (bv b) 1 = b := by intro b; cases b <;> decide
              rw [h1]
            rw [hsplit2]
            simp only [c']
            cases c <;> cases innerPar (2 * m) (M % 2 ^ (2 * m)) w <;>
              cases (M / 2 ^ (2 * m)).testBit 0 <;> cases innerPar (2 * k - 1) mask' r' <;> rfl
          have hpos := (countRange_pos_iff (2 ^ (2 * k)) (fun r => P (w + 2 ^ (2 * m) * r))).mpr
            ⟨1 + 2 * r', hr_lt, hPtrue⟩
          change 1 ≤ countRange (2 ^ (2 * k)) (fun r => P (w + 2 ^ (2 * m) * r))
          omega
      have hsum_le := sumRangeNat_le (2 ^ (2 * m)) _ _ hterm_ge
      have hcr_eq : sumRangeNat (2 ^ (2 * m)) (fun w =>
          bv (isNonAff (2 * k - 1) (fun r' => apexH N (w + 2 ^ (2 * m) * (1 + 2 * r'))))) = apexB1na N k := by
        simp only [apexB1na]
        suffices ∀ a (Q : Nat → Bool), sumRangeNat a (fun w => bv (Q w)) = countRange a Q from this _ _
        intro a Q; induction a with | zero => rfl | succ a iha => simp [sumRangeNat, countRange, iha]
      omega
    have hge2 : hamDist (2 * N) (apexH N) (affFn (2 * N) c M) ≥ apexB1na N k := hge
    change 2 * hamDist (2 * N) (apexH N) (affFn (2 * N) c M) ≥ 2 * apexA1 N k
    omega


/-- For all `N ≥ k ≥ 2`, `apexB1na N k = apexA1 N k` and every affine function on `2 * N + 1`
bits has Hamming distance at least `2 * apexA1 N k` from `apexN N`. -/
theorem rule30_apex_B1na_eq_A1nc_all_nk (N k : Nat) (hk : 2 ≤ k) (hkN : k ≤ N) :
    apexB1na N k = apexA1 N k ∧
    ∀ c mask, hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥ 2 * apexA1 N k :=
  apexB1na_eq_apexA1_and_nl N k hk hkN

/-! ## Section 4: Pair Bridges and Exponential Nonlinearity Ladder -/

private theorem apexH_ne_of_isFirstHit (nt : Nat) :
    ∀ x1 x2, isFirstHit nt x1 x2 = true → apexH (nt + 1) x1 ≠ apexH (nt + 1) x2 := by
  induction nt with
  | zero =>
    intro x1 x2 h
    simp only [isFirstHit, bne_iff_ne] at h
    simp only [apexH, Bool.xor_false]
    exact h
  | succ nt ih =>
    intro x1 x2 h
    simp only [isFirstHit, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨heq, hrec⟩
    have hne := ih (apexStep x1) (apexStep x2) hrec
    change ((x1.testBit 0 || x1.testBit 1) ^^ apexH (nt + 1) (apexStep x1)) ≠
           ((x2.testBit 0 || x2.testBit 1) ^^ apexH (nt + 1) (apexStep x2))
    rw [heq]
    intro hcontra
    apply hne
    generalize (x2.testBit 0 || x2.testBit 1) = b at hcontra
    generalize apexH (nt + 1) (apexStep x1) = a1 at hcontra ⊢
    generalize apexH (nt + 1) (apexStep x2) = a2 at hcontra ⊢
    cases b <;> cases a1 <;> cases a2 <;> first | rfl | (exfalso; exact Bool.noConfusion hcontra)


/-- Even pair bridge (`r1 = 5, r2 = 1`) from `goodExact` to `apexA1`. -/
private theorem even_r0_1_bridge (N m : Nat) (hm1 : 1 ≤ m) (hmN : m ≤ N - 2) :
    apexA1 N (N - m) ≥ goodExact 1 6 false (2 * m) (N - 2) + goodExact 1 6 true (2 * m) (N - 2) := by
  have hk : 2 ≤ N - m := by omega
  have hsub : N - (N - m) = m := by omega
  rw [goodExact_sum_b 1 6 (2 * m) (N - 2) (by omega)]
  rw [← countRange_apexStep_prefix (2 * m) 1
        (fun u => isFirstHit (N - 2) (u + 1 * 2 ^ (2 * m)) (u + 6 * 2 ^ (2 * m)))]
  simp only [apexA1, hsub]
  apply countRange_mono
  intro w hw hhit
  rw [isNonConst_iff]
  have h2lt : 2 < 2 ^ (2 * (N - m) - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (2 * (N - m) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨2, h2lt, ?_⟩
  have hstep1 : apexStep (w + 2 ^ (2 * m) * 1) =
      (apexStep (w + 1 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 1 * 2 ^ (2 * m) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_add_mul_two_pow _ 1 (2 * m) i (Nat.mod_lt _ (Nat.two_pow_pos _))]
    by_cases hi : i < 2 * m
    · simp only [hi, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and, Nat.mul_comm (2 ^ (2 * m)) 1]
    · simp only [hi, ↓reduceIte, testBit_apexStep, Nat.mul_comm (2 ^ (2 * m))]
      rw [testBit_add_mul_two_pow w 1 (2 * m) i hw,
          testBit_add_mul_two_pow w 1 (2 * m) (i + 1) hw,
          testBit_add_mul_two_pow w 1 (2 * m) (i + 2) hw]
      simp only [hi, show ¬ (i + 1 < 2 * m) by omega, show ¬ (i + 2 < 2 * m) by omega, ↓reduceIte]
      have s1 : i + 1 - 2 * m = (i - 2 * m) + 1 := by omega
      have s2 : i + 2 - 2 * m = (i - 2 * m) + 2 := by omega
      rw [s1, s2]
      cases hq : i - 2 * m with
      | zero => decide
      | succ q =>
        have h1lt : ∀ d, 1 ≤ d → (1 : Nat).testBit d = false := fun d hd =>
          Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
        simp [h1lt (q + 1) (by omega), h1lt (q + 2) (by omega), h1lt (q + 3) (by omega)]
  have hstep5 : apexStep (w + 2 ^ (2 * m) * 5) =
      (apexStep (w + 1 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 6 * 2 ^ (2 * m) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_add_mul_two_pow _ 6 (2 * m) i (Nat.mod_lt _ (Nat.two_pow_pos _))]
    by_cases hi : i < 2 * m
    · simp only [hi, ↓reduceIte, Nat.testBit_mod_two_pow, decide_true, Bool.true_and, testBit_apexStep, Nat.mul_comm (2 ^ (2 * m))]
      rw [testBit_add_mul_two_pow w 5 (2 * m) i hw, testBit_add_mul_two_pow w 1 (2 * m) i hw]
      simp only [hi, ↓reduceIte]
      by_cases hi1 : i + 1 < 2 * m
      · rw [testBit_add_mul_two_pow w 5 (2 * m) (i + 1) hw, testBit_add_mul_two_pow w 1 (2 * m) (i + 1) hw]
        simp only [hi1, ↓reduceIte]
        by_cases hi2 : i + 2 < 2 * m
        · rw [testBit_add_mul_two_pow w 5 (2 * m) (i + 2) hw, testBit_add_mul_two_pow w 1 (2 * m) (i + 2) hw]
          simp only [hi2, ↓reduceIte]
        · have s : i + 2 - 2 * m = 0 := by omega
          rw [testBit_add_mul_two_pow w 5 (2 * m) (i + 2) hw, testBit_add_mul_two_pow w 1 (2 * m) (i + 2) hw]
          simp only [hi2, ↓reduceIte, s]; rfl
      · have s1 : i + 1 - 2 * m = 0 := by omega
        have s2 : i + 2 - 2 * m = 1 := by omega
        rw [testBit_add_mul_two_pow w 5 (2 * m) (i + 1) hw, testBit_add_mul_two_pow w 1 (2 * m) (i + 1) hw,
            testBit_add_mul_two_pow w 5 (2 * m) (i + 2) hw, testBit_add_mul_two_pow w 1 (2 * m) (i + 2) hw]
        simp only [hi1, show ¬ (i + 2 < 2 * m) by omega, ↓reduceIte, s1, s2]; rfl
    · simp only [hi, ↓reduceIte, testBit_apexStep, Nat.mul_comm (2 ^ (2 * m))]
      rw [testBit_add_mul_two_pow w 5 (2 * m) i hw,
          testBit_add_mul_two_pow w 5 (2 * m) (i + 1) hw,
          testBit_add_mul_two_pow w 5 (2 * m) (i + 2) hw]
      simp only [hi, show ¬ (i + 1 < 2 * m) by omega, show ¬ (i + 2 < 2 * m) by omega, ↓reduceIte]
      have s1 : i + 1 - 2 * m = (i - 2 * m) + 1 := by omega
      have s2 : i + 2 - 2 * m = (i - 2 * m) + 2 := by omega
      rw [s1, s2]
      have hT5 : (apexStep 5).testBit (i - 2 * m) = (6 : Nat).testBit (i - 2 * m) := by
        have : apexStep 5 = 6 := by decide
        rw [this]
      rw [← testBit_apexStep 5 (i - 2 * m)]; exact hT5
  have hN1 : N = (N - 2) + 1 + 1 := by omega
  have hb0 : ∀ r, (w + 2 ^ (2 * m) * r).testBit 0 = w.testBit 0 := fun r => by
    rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w r (2 * m) 0 hw]; simp [show 0 < 2 * m by omega]
  have hb1 : ∀ r, (w + 2 ^ (2 * m) * r).testBit 1 = w.testBit 1 := fun r => by
    rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w r (2 * m) 1 hw]; simp [show 1 < 2 * m by omega]
  have h1 : 1 + 2 * 2 = 5 := rfl
  have h0 : 1 + 2 * 0 = 1 := rfl
  rw [hN1, h1, h0]
  change (((w + 2 ^ (2 * m) * 5).testBit 0 || (w + 2 ^ (2 * m) * 5).testBit 1) ^^
            apexH (N - 2 + 1) (apexStep (w + 2 ^ (2 * m) * 5))) ≠
         (((w + 2 ^ (2 * m) * 1).testBit 0 || (w + 2 ^ (2 * m) * 1).testBit 1) ^^
            apexH (N - 2 + 1) (apexStep (w + 2 ^ (2 * m) * 1)))
  rw [hb0 5, hb1 5, hb0 1, hb1 1, hstep5, hstep1]
  have hne := apexH_ne_of_isFirstHit (N - 2) _ _ hhit
  intro heq
  apply hne
  have : apexH (N - 2 + 1) ((apexStep (w + 1 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 6 * 2 ^ (2 * m)) =
      apexH (N - 2 + 1) ((apexStep (w + 1 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 1 * 2 ^ (2 * m)) := by
    generalize (w.testBit 0 || w.testBit 1) = b01 at heq
    generalize apexH (N - 2 + 1) ((apexStep (w + 1 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 6 * 2 ^ (2 * m)) = a6 at heq ⊢
    generalize apexH (N - 2 + 1) ((apexStep (w + 1 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 1 * 2 ^ (2 * m)) = a1 at heq ⊢
    cases b01 <;> cases a6 <;> cases a1 <;> first | rfl | (exfalso; exact Bool.noConfusion heq)
  exact this.symm

/-- Odd pair bridge (`r1 = 7, r2 = 3`) from `goodExact` to `apexA1`. -/
private theorem odd_r0_1_bridge (N m : Nat) (hm1 : 1 ≤ m) (hmN : m ≤ N - 2) :
    apexA1 N (N - m) ≥ goodExact 1 2 false (2 * m + 1) (N - 2) := by
  have hk : 2 ≤ N - m := by omega
  have hsub : N - (N - m) = m := by omega
  have hp0 : 2 * m + 1 ≠ 0 := by omega
  simp only [goodExact, hp0, ↓reduceIte, bv, Bool.false_eq_true, Nat.zero_mul, Nat.add_zero]
  have hsub1 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub1]
  rw [← countRange_apexStep_prefix (2 * m) 3
        (fun u => isFirstHit (N - 2) (u + 1 * 2 ^ (2 * m + 1)) (u + 2 * 2 ^ (2 * m + 1)))]
  simp only [apexA1, hsub]
  apply countRange_mono
  intro w hw hhit
  -- Notice `r1' = 3` (`1 + 2*3 = 7`) vs `r2' = 1` (`1 + 2*1 = 3`): since `f(3) ≠ f(1)`, at least one of
  -- `f(3), f(1)` differs from `f(0)`!
  rw [isNonConst_iff]
  have h3lt : 3 < 2 ^ (2 * (N - m) - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (2 * (N - m) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hstep3 : apexStep (w + 2 ^ (2 * m) * 3) =
      (apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 1 * 2 ^ (2 * m + 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    have hmodlt : (apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) < 2 ^ (2 * m) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt1 : (apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) < 2 ^ (2 * m + 1) := by
      have : 2 ^ (2 * m) < 2 ^ (2 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    rw [testBit_add_mul_two_pow _ 1 (2 * m + 1) i hlt1]
    by_cases hi : i < 2 * m
    · simp only [show i < 2 * m + 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, Nat.mul_comm (2 ^ (2 * m)) 3]
    · by_cases hi0 : i = 2 * m
      · subst hi0
        simp only [show 2 * m < 2 * m + 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.lt_irrefl, decide_false, Bool.false_and,
            testBit_apexStep, Nat.mul_comm (2 ^ (2 * m))]
        rw [testBit_add_mul_two_pow w 3 (2 * m) (2 * m) hw,
            testBit_add_mul_two_pow w 3 (2 * m) (2 * m + 1) hw,
            testBit_add_mul_two_pow w 3 (2 * m) (2 * m + 2) hw]
        have s1 : 2 * m + 1 - 2 * m = 1 := by omega
        have s2 : 2 * m + 2 - 2 * m = 2 := by omega
        simp only [Nat.lt_irrefl, show ¬ (2 * m + 1 < 2 * m) by omega, show ¬ (2 * m + 2 < 2 * m) by omega,
            ↓reduceIte, Nat.sub_self, s1, s2]; decide
      · rw [ite_eq_right (by omega), testBit_apexStep, Nat.mul_comm (2 ^ (2 * m)),
            testBit_add_mul_two_pow w 3 (2 * m) i hw, ite_eq_right hi,
            testBit_add_mul_two_pow w 3 (2 * m) (i + 1) hw, ite_eq_right (by omega),
            testBit_add_mul_two_pow w 3 (2 * m) (i + 2) hw, ite_eq_right (by omega)]
        have s1 : i + 1 - 2 * m = (i - 2 * m) + 1 := by omega
        have s2 : i + 2 - 2 * m = (i - 2 * m) + 2 := by omega
        rw [s1, s2, ← testBit_apexStep 3 (i - 2 * m)]
        have hT3 : apexStep 3 = 2 := by decide
        rw [hT3]
        have h2eq : (2 : Nat).testBit (i - 2 * m) = (1 : Nat).testBit (i - (2 * m + 1)) := by
          have : i - 2 * m = (i - (2 * m + 1)) + 1 := by omega
          rw [this]
          have : (2 : Nat) = 1 <<< 1 := rfl
          rw [this, Nat.testBit_shiftLeft]; simp
        exact h2eq
  have hstep7 : apexStep (w + 2 ^ (2 * m) * 7) =
      (apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 2 * 2 ^ (2 * m + 1) := by
    apply Nat.eq_of_testBit_eq; intro i
    have hlt1 : (apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) < 2 ^ (2 * m + 1) := by
      have : (apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have : 2 ^ (2 * m) < 2 ^ (2 * m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    rw [testBit_add_mul_two_pow _ 2 (2 * m + 1) i hlt1]
    by_cases hi : i < 2 * m
    · simp only [show i < 2 * m + 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, testBit_apexStep,
          Nat.mul_comm (2 ^ (2 * m))]
      rw [testBit_add_mul_two_pow w 7 (2 * m) i hw, testBit_add_mul_two_pow w 3 (2 * m) i hw]
      simp only [hi, ↓reduceIte]
      by_cases hi1 : i + 1 < 2 * m
      · rw [testBit_add_mul_two_pow w 7 (2 * m) (i + 1) hw, testBit_add_mul_two_pow w 3 (2 * m) (i + 1) hw]
        simp only [hi1, ↓reduceIte]
        by_cases hi2 : i + 2 < 2 * m
        · rw [testBit_add_mul_two_pow w 7 (2 * m) (i + 2) hw, testBit_add_mul_two_pow w 3 (2 * m) (i + 2) hw]
          simp only [hi2, ↓reduceIte]
        · have s : i + 2 - 2 * m = 0 := by omega
          rw [testBit_add_mul_two_pow w 7 (2 * m) (i + 2) hw, testBit_add_mul_two_pow w 3 (2 * m) (i + 2) hw]
          simp only [hi2, ↓reduceIte, s]; rfl
      · have s1 : i + 1 - 2 * m = 0 := by omega
        have s2 : i + 2 - 2 * m = 1 := by omega
        rw [testBit_add_mul_two_pow w 7 (2 * m) (i + 1) hw, testBit_add_mul_two_pow w 3 (2 * m) (i + 1) hw,
            testBit_add_mul_two_pow w 7 (2 * m) (i + 2) hw, testBit_add_mul_two_pow w 3 (2 * m) (i + 2) hw]
        simp only [hi1, show ¬ (i + 2 < 2 * m) by omega, ↓reduceIte, s1, s2]; rfl
    · by_cases hi0 : i = 2 * m
      · subst hi0
        simp only [show 2 * m < 2 * m + 1 by omega, ↓reduceIte, Nat.testBit_mod_two_pow, Nat.lt_irrefl, decide_false, Bool.false_and,
            testBit_apexStep, Nat.mul_comm (2 ^ (2 * m))]
        rw [testBit_add_mul_two_pow w 7 (2 * m) (2 * m) hw,
            testBit_add_mul_two_pow w 7 (2 * m) (2 * m + 1) hw,
            testBit_add_mul_two_pow w 7 (2 * m) (2 * m + 2) hw]
        have s1 : 2 * m + 1 - 2 * m = 1 := by omega
        have s2 : 2 * m + 2 - 2 * m = 2 := by omega
        simp only [Nat.lt_irrefl, show ¬ (2 * m + 1 < 2 * m) by omega, show ¬ (2 * m + 2 < 2 * m) by omega,
            ↓reduceIte, Nat.sub_self, s1, s2]; decide
      · rw [ite_eq_right (by omega), testBit_apexStep, Nat.mul_comm (2 ^ (2 * m)),
            testBit_add_mul_two_pow w 7 (2 * m) i hw, ite_eq_right hi,
            testBit_add_mul_two_pow w 7 (2 * m) (i + 1) hw, ite_eq_right (by omega),
            testBit_add_mul_two_pow w 7 (2 * m) (i + 2) hw, ite_eq_right (by omega)]
        have s1 : i + 1 - 2 * m = (i - 2 * m) + 1 := by omega
        have s2 : i + 2 - 2 * m = (i - 2 * m) + 2 := by omega
        rw [s1, s2, ← testBit_apexStep 7 (i - 2 * m)]
        have hT7 : apexStep 7 = 4 := by decide
        rw [hT7]
        have h4eq : (4 : Nat).testBit (i - 2 * m) = (2 : Nat).testBit (i - (2 * m + 1)) := by
          have : i - 2 * m = (i - (2 * m + 1)) + 1 := by omega
          rw [this]
          have : (4 : Nat) = 2 <<< 1 := rfl
          rw [this, Nat.testBit_shiftLeft]; simp
        exact h4eq
  have hne37 : apexH N (w + 2 ^ (2 * m) * 7) ≠ apexH N (w + 2 ^ (2 * m) * 3) := by
    have hN1 : N = (N - 2) + 1 + 1 := by omega
    have hb0 : ∀ r, (w + 2 ^ (2 * m) * r).testBit 0 = w.testBit 0 := fun r => by
      rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w r (2 * m) 0 hw]; simp [show 0 < 2 * m by omega]
    have hb1 : ∀ r, (w + 2 ^ (2 * m) * r).testBit 1 = w.testBit 1 := fun r => by
      rw [Rule30LagDiscrepancy.Pack.testBit_add_mul_pow2 w r (2 * m) 1 hw]; simp [show 1 < 2 * m by omega]
    rw [hN1]
    change (((w + 2 ^ (2 * m) * 7).testBit 0 || (w + 2 ^ (2 * m) * 7).testBit 1) ^^
              apexH (N - 2 + 1) (apexStep (w + 2 ^ (2 * m) * 7))) ≠
           (((w + 2 ^ (2 * m) * 3).testBit 0 || (w + 2 ^ (2 * m) * 3).testBit 1) ^^
              apexH (N - 2 + 1) (apexStep (w + 2 ^ (2 * m) * 3)))
    rw [hb0 7, hb1 7, hb0 3, hb1 3, hstep7, hstep3]
    have hne := apexH_ne_of_isFirstHit (N - 2) _ _ hhit
    intro heq
    apply hne
    have : apexH (N - 2 + 1) ((apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 2 * 2 ^ (2 * m + 1)) =
        apexH (N - 2 + 1) ((apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 1 * 2 ^ (2 * m + 1)) := by
      generalize (w.testBit 0 || w.testBit 1) = b01 at heq
      generalize apexH (N - 2 + 1) ((apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 2 * 2 ^ (2 * m + 1)) = a2 at heq ⊢
      generalize apexH (N - 2 + 1) ((apexStep (w + 3 * 2 ^ (2 * m))) % 2 ^ (2 * m) + 1 * 2 ^ (2 * m + 1)) = a1 at heq ⊢
      cases b01 <;> cases a2 <;> cases a1 <;> first | rfl | (exfalso; exact Bool.noConfusion heq)
    exact this.symm
  by_cases h10 : apexH N (w + 2 ^ (2 * m) * (1 + 2 * 1)) ≠ apexH N (w + 2 ^ (2 * m) * (1 + 2 * 0))
  · exact ⟨1, by omega, h10⟩
  · refine ⟨3, h3lt, ?_⟩
    intro heq
    apply hne37
    have h1 : 1 + 2 * 1 = 3 := rfl
    have h3 : 1 + 2 * 3 = 7 := rfl
    rw [← h3, ← h1]
    have h10eq : apexH N (w + 2 ^ (2 * m) * (1 + 2 * 1)) = apexH N (w + 2 ^ (2 * m) * (1 + 2 * 0)) :=
      Classical.byContradiction h10
    exact heq.trans h10eq.symm

/-- Derived 1-step `W = 2` bridge from `odd_r0_1_bridge`:
for `1 ≤ m ≤ N - 2` (`N ≥ 3`, `k = N - m`),
`A_1(N, k) ≥ goodExact 7 14 false (2m-1) (N-3) + goodExact 7 14 true (2m-1) (N-3) + goodExact 15 6 false (2m-1) (N-3) + goodExact 15 6 true (2m-1) (N-3)`. -/
private theorem odd_r0_1_bridge_S11_pair (N m : Nat) (hm1 : 1 ≤ m) (hmN : m ≤ N - 2) (hN3 : 3 ≤ N) :
    apexA1 N (N - m) ≥
      goodExact 7 14 false (2 * m - 1) (N - 3) + goodExact 7 14 true (2 * m - 1) (N - 3) +
      goodExact 15 6 false (2 * m - 1) (N - 3) + goodExact 15 6 true (2 * m - 1) (N - 3) := by
  have h1 := odd_r0_1_bridge N m hm1 hmN
  have hN2 : N - 2 = (N - 3) + 1 := by omega
  rw [hN2] at h1
  have hstep := (goodExact_step 1 2 false (2 * m + 1) (N - 3) (by omega)).1 (by decide)
  have ht1 : apexStep (1 * 4 + bv false * 2) = 7 := by decide
  have ht2 : apexStep (2 * 4 + bv false * 2) = 14 := by decide
  have hx1 : (7 ^^^ 1) = 6 := by decide
  have hx2 : (14 ^^^ 1) = 15 := by decide
  have hsub : 2 * m + 1 - 2 = 2 * m - 1 := by omega
  rw [ht1, ht2, hx1, hx2, hsub, goodExact_symm 6 15 false, goodExact_symm 6 15 true] at hstep
  omega


/-- Binomial lower bound on the affine Hamming distance of `apexN N` for all `k ≥ 3` and
`N ≥ k + 1`, together with the `2 * (5 * (N / 8) + 1) * hamDist ≥ 2 ^ N * 6 ^ (N / 8)` bound
for all `N ≥ 8`. -/
theorem rule30_apex_b2_binomial_nonlinearity_bound :
    (∀ k N, 3 ≤ k → k + 1 ≤ N →
      ∀ c mask, hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
        2 ^ (N - k + 1) * binom ((N + 6) - 3 * k) (k - 2)) ∧
    (∀ N, 8 ≤ N →
      let r := N / 8
      ∀ c mask, 2 * (5 * r + 1) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
        2 ^ N * 6 ^ r) := by
  have hmain : ∀ k N, 3 ≤ k → k + 1 ≤ N →
      ∀ c mask, hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
        2 ^ (N - k + 1) * binom ((N + 6) - 3 * k) (k - 2) := by
    intro k N hk hkN c mask
    have hnl := (apexB1na_eq_apexA1_and_nl N k (by omega) (by omega)).2 c mask
    let m := N - k
    have hm1 : 1 ≤ m := by omega
    have hmN : m ≤ N - 2 := by omega
    have hkeq : N - m = k := by omega
    have hbridge := odd_r0_1_bridge_S11_pair N m hm1 hmN (by omega)
    rw [hkeq] at hbridge
    let j := m - 1
    let r := k - 2
    have hbin := binom_lb_goodW2 (N - 3) j r (by omega)
    have hp_eq : 2 * j + 1 = 2 * m - 1 := by omega
    have h7 : (7 : Nat) = 3 + 4 * 1 := rfl
    have h14 : (14 : Nat) = 2 + 4 * 3 := rfl
    have h15 : (15 : Nat) = 3 + 4 * 3 := rfl
    have h6 : (6 : Nat) = 2 + 4 * 1 := rfl
    have hb1 := hbin.2.2.2.1 1 3; rw [hp_eq, ← h7, ← h14] at hb1
    have hc1 := hbin.2.2.2.2 1 3; rw [hp_eq, ← h7, ← h14] at hc1
    have hb2 := hbin.2.2.2.1 3 1; rw [hp_eq, ← h15, ← h6] at hb2
    have hc2 := hbin.2.2.2.2 3 1; rw [hp_eq, ← h15, ← h6] at hc2
    -- Now `hamDist ≥ 2 * apexA1 ≥ 4 * (bBin j r + cBin j r) = 2^(j + 2) * C(j + 3 - 2*r, r)`:
    have hsum_bc : 4 * (bBin j r + cBin j r) = 2 ^ (N - k + 1) * binom ((N + 6) - 3 * k) (k - 2) := by
      simp only [bBin, cBin]
      have hr0 : r ≠ 0 := by omega
      rw [ite_eq_right hr0]
      have hpow : 4 * 2 ^ j = 2 ^ (N - k + 1) := by
        have : N - k + 1 = j + 2 := by omega
        rw [this, Nat.pow_add]; omega
      by_cases hlt : j + 2 < 2 * r
      · simp only [hlt, ↓reduceIte, Nat.add_zero, Nat.mul_zero]
        have hlt2 : (N + 6) - 3 * k < k - 2 := by omega
        rw [binom_eq_zero_of_lt _ _ hlt2, Nat.mul_zero]
      · simp only [hlt, ↓reduceIte]
        have hpas : binom (j + 2 - 2 * r) r + binom (j + 2 - 2 * r) (r - 1) =
            binom ((N + 6) - 3 * k) (k - 2) := by
          have e1 : (N + 6) - 3 * k = (j + 2 - 2 * r) + 1 := by omega
          have e2 : k - 2 = (r - 1) + 1 := by omega
          rw [e1, e2, binom_succ_succ, Nat.add_comm]
          have e3 : r - 1 + 1 = r := by omega
          rw [e3]
        rw [← Nat.mul_add, ← Nat.mul_assoc, hpow, hpas]
    omega
  refine ⟨hmain, ?_⟩
  intro N hN8 r c mask
  let k := r + 2
  have hk3 : 3 ≤ k := by omega
  have hkN : k + 1 ≤ N := by omega
  have h1 := hmain k N hk3 hkN c mask
  have h5r : 5 * r ≤ (N + 6) - 3 * k := by omega
  have hmono : ∀ a b, a ≤ b → binom a r ≤ binom b r := by
    intro a b hab
    have hstep : ∀ n, binom n r ≤ binom (n + 1) r := by
      intro n; cases r with | zero => simp [binom_zero_right] | succ r' => rw [binom_succ_succ]; omega
    have : ∀ d, binom a r ≤ binom (a + d) r := by
      intro d; induction d with | zero => exact Nat.le_refl _ | succ d ih => exact Nat.le_trans ih (hstep _)
    have heq : a + (b - a) = b := by omega
    rw [← heq]; exact this (b - a)
  have hch : binom (5 * r) r ≤ binom ((N + 6) - 3 * k) (k - 2) := by
    have : k - 2 = r := by omega
    rw [this]; exact hmono (5 * r) ((N + 6) - 3 * k) h5r
  have h5r_lb := binom_5r_lb r
  -- Multiply by `4^(4*r) = 2^(8*r)`:
  -- `2 * (5r + 1) * hamDist * 2^(8*r) ≥ 2 * (5r + 1) * 2^(N - r - 1) * C(5r, r) * 4^(4r) ≥ 2^(N - r) * 5^(5r) ≥ 2^(N - r) * (6 * 2^9)^r = 2^N * 6^r * 2^(8r)`!
  have hpow4 : 4 ^ (4 * r) = 2 ^ (8 * r) := by
    have : (4 : Nat) = 2 ^ 2 := rfl
    rw [this, ← Nat.pow_mul]; congr 1; omega
  have h5_6 : 6 ^ r * 2 ^ (9 * r) ≤ 5 ^ (5 * r) := by
    have hbase : 6 * 2 ^ 9 ≤ 5 ^ 5 := by decide
    have h1' : (6 * 2 ^ 9) ^ r ≤ (5 ^ 5) ^ r := Nat.pow_le_pow_left hbase r
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1'
    exact h1'
  have hmul : 2 ^ (8 * r) * (2 * (5 * r + 1) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask)) ≥
      2 ^ (8 * r) * (2 ^ N * 6 ^ r) := by
    have hstep1 : 2 ^ (N - k + 1) * binom (5 * r) r ≤
        hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) :=
      Nat.le_trans (Nat.mul_le_mul_left _ hch) h1
    have hstep2 : 2 ^ (N - r) * ((5 * r + 1) * binom (5 * r) r * 4 ^ (4 * r)) ≤
        2 ^ (8 * r) * (2 * (5 * r + 1) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask)) := by
      have hpowN : 2 * 2 ^ (N - k + 1) = 2 ^ (N - r) := by
        have hNr : N - r = (N - k + 1) + 1 := by omega
        conv => rhs; rw [hNr, Nat.pow_succ, Nat.mul_comm]
      rw [hpow4]
      have hL : 2 ^ (N - r) * ((5 * r + 1) * binom (5 * r) r * 2 ^ (8 * r)) =
          2 ^ (8 * r) * (2 * (5 * r + 1) * (2 ^ (N - k + 1) * binom (5 * r) r)) := by
        rw [← hpowN]
        have h1 : 2 * 2 ^ (N - k + 1) * ((5 * r + 1) * binom (5 * r) r * 2 ^ (8 * r)) =
            2 ^ (8 * r) * (2 * 2 ^ (N - k + 1) * ((5 * r + 1) * binom (5 * r) r)) := by
          rw [Nat.mul_comm ((5 * r + 1) * binom (5 * r) r) (2 ^ (8 * r)),
              Nat.mul_left_comm (2 * 2 ^ (N - k + 1)) (2 ^ (8 * r))]
        rw [h1]
        congr 1
        calc 2 * 2 ^ (N - k + 1) * ((5 * r + 1) * binom (5 * r) r)
            = 2 * (2 ^ (N - k + 1) * ((5 * r + 1) * binom (5 * r) r)) := by rw [Nat.mul_assoc]
          _ = 2 * ((5 * r + 1) * (2 ^ (N - k + 1) * binom (5 * r) r)) := by
              rw [Nat.mul_left_comm (2 ^ (N - k + 1)) (5 * r + 1)]
          _ = 2 * (5 * r + 1) * (2 ^ (N - k + 1) * binom (5 * r) r) := by rw [Nat.mul_assoc]
      rw [hL]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstep1)
    have hstep3 : 2 ^ (N - r) * 5 ^ (5 * r) ≤
        2 ^ (N - r) * ((5 * r + 1) * binom (5 * r) r * 4 ^ (4 * r)) :=
      Nat.mul_le_mul_left _ h5r_lb
    have hstep4 : 2 ^ (8 * r) * (2 ^ N * 6 ^ r) ≤ 2 ^ (N - r) * 5 ^ (5 * r) := by
      have hpow_eq : 2 ^ (8 * r) * (2 ^ N * 6 ^ r) = 2 ^ (N - r) * (6 ^ r * 2 ^ (9 * r)) := by
        have h9 : 2 ^ (8 * r) * 2 ^ N = 2 ^ (N - r) * 2 ^ (9 * r) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        calc 2 ^ (8 * r) * (2 ^ N * 6 ^ r)
            = (2 ^ (8 * r) * 2 ^ N) * 6 ^ r := by rw [Nat.mul_assoc]
          _ = (2 ^ (N - r) * 2 ^ (9 * r)) * 6 ^ r := by rw [h9]
          _ = 2 ^ (N - r) * (6 ^ r * 2 ^ (9 * r)) := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (9 * r))]
      rw [hpow_eq]
      exact Nat.mul_le_mul_left _ h5_6
    exact Nat.le_trans (Nat.le_trans hstep4 hstep3) hstep2
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos (8 * r))


/-- Width-2 four-variable collapse lower bound: for every `N ≥ 17`, `c : Bool`, and `mask : Nat`,
`(N - 4) * 10000 ^ (N - 17) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
4 * (344557 + 100000) * 25804 ^ (N - 17)`. -/
theorem rule30_apex_w2_four_var_zero_min_25804 (N : Nat) (hN : 17 ≤ N)
    (c : Bool) (mask : Nat) :
    (N - 4) * 10000 ^ (N - 17) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
      4 * (344557 + 100000) * 25804 ^ (N - 17) := by
  let nt := N - 3
  let D := hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask)
  have hterm_same : ∀ r, 1 ≤ r → r ≤ N - 4 → 4 * (w2B nt r + w2C nt r) ≤ D := by
    intro r hr1 hr2
    let j := nt - r
    let m := j + 1
    let k := N - m
    have hm1 : 1 ≤ m := by omega
    have hmN : m ≤ N - 2 := by omega
    have hnl := (apexB1na_eq_apexA1_and_nl N k (by omega) (by omega)).2 c mask
    have hbr := odd_r0_1_bridge_S11_pair N m hm1 hmN (by omega)
    have hsnd := w2_soundness nt r (by omega)
    have hp_eq : 2 * j + 1 = 2 * m - 1 := by omega
    have h7 : (7 : Nat) = 3 + 4 * 1 := rfl
    have h14 : (14 : Nat) = 2 + 4 * 3 := rfl
    have h15 : (15 : Nat) = 3 + 4 * 3 := rfl
    have h6 : (6 : Nat) = 2 + 4 * 1 := rfl
    have hb1 := hsnd.2.2.2.1 1 3; rw [hp_eq, ← h7, ← h14] at hb1
    have hc1 := hsnd.2.2.2.2.1 1 3; rw [hp_eq, ← h7, ← h14] at hc1
    have hb2 := hsnd.2.2.2.1 3 1; rw [hp_eq, ← h15, ← h6] at hb2
    have hc2 := hsnd.2.2.2.2.1 3 1; rw [hp_eq, ← h15, ← h6] at hc2
    have hkeq : N - m = k := rfl
    rw [hkeq] at hbr
    dsimp only [nt, D] at hnl hbr hb1 hc1 hb2 hc2 ⊢
    omega
  -- Sum over `i ∈ [0, N - 4)` (`r = i + 1 ∈ [1, N - 4]`):
  have hsum_ge : 4 * (sB nt + sC nt) ≤ (N - 4) * D := by
    have hsB_eq : sB nt = sumRangeNat (N - 4) (fun i => w2B nt (i + 1)) := by
      simp only [sB]
      have hnt_eq : nt = (N - 4) + 1 := by omega
      rw [hnt_eq, sumRangeNat]
      have htop := (w2_top_zero nt (by omega)).2.1
      have : N - 4 + 1 = nt := by omega
      rw [this, htop, Nat.add_zero]
    have hsC_le : sC nt ≤ sumRangeNat (N - 4) (fun i => w2C nt (i + 1)) := by
      simp only [sC]
      have hsub : nt - 1 = N - 4 := by omega
      rw [hsub]
      have hpeel : ∀ k (f : Nat → Nat), sumRangeNat (k + 1) f = f 0 + sumRangeNat k (fun i => f (i + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumRangeNat]
        | succ k ih =>
          change sumRangeNat (k + 1) f + f (k + 1) = f 0 + (sumRangeNat k (fun i => f (i + 1)) + f (k + 1))
          rw [ih]; omega
      have hN4 : N - 4 = (N - 5) + 1 := by omega
      have hstep_sum : ∀ k (f : Nat → Nat), sumRangeNat (k + 1) f = sumRangeNat k f + f k := fun _ _ => rfl
      have hsL := hstep_sum (N - 5) (fun i => w2C nt (i + 2)); rw [← hN4] at hsL
      have hpR := hpeel (N - 5) (fun i => w2C nt (i + 1)); rw [← hN4] at hpR
      rw [hsL, hpR]
      have hlast : w2C nt (N - 5 + 2) = 0 := by
        have e1 : N - 5 + 2 = nt := by omega
        have e2 : nt = (nt - 2) + 2 := by omega
        rw [e1]
        have hzero : ∀ k, w2C (k + 2) (k + 2) = 0 := fun k => by simp [w2C, w2Vec]
        rw [e2]; exact hzero (nt - 2)
      have heq_sum : sumRangeNat (N - 5) (fun i => w2C nt (i + 2)) =
          sumRangeNat (N - 5) (fun i => w2C nt (i + 1 + 1)) := rfl
      rw [hlast, Nat.add_zero, heq_sum]; omega
    have hsum_le := sumRangeNat_le_mul_max (N - 4) D (fun i => 4 * (w2B nt (i + 1) + w2C nt (i + 1)))
      (fun i hi => hterm_same (i + 1) (by omega) (by omega))
    have h4dist : sumRangeNat (N - 4) (fun i => 4 * (w2B nt (i + 1) + w2C nt (i + 1))) =
        4 * (sumRangeNat (N - 4) (fun i => w2B nt (i + 1)) +
             sumRangeNat (N - 4) (fun i => w2C nt (i + 1))) := by
      have h4 : ∀ k (f : Nat → Nat), sumRangeNat k (fun i => 4 * f i) = 4 * sumRangeNat k f := by
        intro k f; induction k with | zero => rfl | succ k ih => simp [sumRangeNat, ih]; omega
      rw [h4, sumRangeNat_add_fn]
    rw [h4dist, ← hsB_eq] at hsum_le
    omega
  have hsub := w2_subeig_25804 (N - 17)
  have hnt_eq : N - 17 + 14 = nt := by omega
  rw [hnt_eq] at hsub
  calc 4 * (344557 + 100000) * 25804 ^ (N - 17)
      = 4 * (344557 * 25804 ^ (N - 17) + 100000 * 25804 ^ (N - 17)) := by
          rw [Nat.mul_assoc, Nat.add_mul]
    _ ≤ 4 * (10000 ^ (N - 17) * sB nt + 10000 ^ (N - 17) * sC nt) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 10000 ^ (N - 17) * (4 * (sB nt + sC nt)) := by
        rw [← Nat.mul_add, Nat.mul_left_comm]
    _ ≤ 10000 ^ (N - 17) * ((N - 4) * D) := Nat.mul_le_mul_left _ hsum_ge
    _ = (N - 4) * 10000 ^ (N - 17) * D := by rw [← Nat.mul_assoc, Nat.mul_comm (10000 ^ (N - 17))]


/-- Width-3 19-variable certificate lower bound: for every `N ≥ 19`, `c : Bool`, and `mask : Nat`,
`(2 * N - 7) * 10000 ^ (N - 19) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
2 * 1000000 * 26217 ^ (N - 19)`. -/
theorem rule30_apex_w3_19var_26217_certificate (N : Nat) (hN : 19 ≤ N)
    (c : Bool) (mask : Nat) :
    (2 * N - 7) * 10000 ^ (N - 19) * hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask) ≥
      2 * 1000000 * 26217 ^ (N - 19) := by
  let D := hamDist (2 * N + 1) (apexN N) (affFn (2 * N + 1) c mask)
  let n := N - 6
  have hn_eq : n + 4 = N - 2 := by omega
  -- Variable `k = 3` (`w3Vars[3] = [2]`, `w3Members[2] = [2, 6]`, states `2 = (1, 2, false)` and `6 = (1, 6, false)`, `v_3 = 1000000`)!
  have hmem2 : 2 ∈ w3VarStates 3 := by decide
  have hmem6 : 6 ∈ w3VarStates 3 := by decide
  -- For EVERY `p ∈ [2, 2*N - 6]` (`2*N - 7` values), `2 * w3X n 3 p ≤ D`!
  have hterm : ∀ i < 2 * N - 7, 2 * w3X n 3 (i + 2) ≤ D := by
    intro i hi
    let p := i + 2
    let m := p / 2
    have hm1 : 1 ≤ m := by omega
    have hmN : m ≤ N - 2 := by omega
    have hnl := (apexB1na_eq_apexA1_and_nl N (N - m) (by omega) (by omega)).2 c mask
    by_cases hev : p % 2 = 0
    · have hp_eq : p = 2 * m := by omega
      have hle := w3X_le_goodExact n 3 (by decide) p 6 hmem6 0 0
      have hx1 : w3X1 6 = 1 := rfl
      have hx2 : w3X2 6 = 6 := rfl
      have hb : w3B 6 = false := rfl
      rw [hx1, hx2, hb, Nat.mul_zero, Nat.add_zero, Nat.add_zero, hn_eq, hp_eq] at hle
      have hbr := even_r0_1_bridge N m hm1 hmN
      change 2 * w3X n 3 p ≤ D
      rw [hp_eq]
      omega
    · have hp_eq : p = 2 * m + 1 := by omega
      have hle := w3X_le_goodExact n 3 (by decide) p 2 hmem2 0 0
      have hx1 : w3X1 2 = 1 := rfl
      have hx2 : w3X2 2 = 2 := rfl
      have hb : w3B 2 = false := rfl
      rw [hx1, hx2, hb, Nat.mul_zero, Nat.add_zero, Nat.add_zero, hn_eq, hp_eq] at hle
      have hbr := odd_r0_1_bridge N m hm1 hmN
      change 2 * w3X n 3 p ≤ D
      rw [hp_eq]
      omega
  -- Sum over `p = 2 .. 2*N - 6` (`2*N - 7` terms):
  have hsum_eq : sumRangeNat (2 * N - 7) (fun i => w3X n 3 (i + 2)) = (sW3Step n).getD 3 0 := by
    have hfull := w3X_sum_eq n 3 (by decide)
    have hlen : 2 * (n + 4) - 1 = 2 + (2 * N - 7) := by omega
    rw [hlen, sumRangeNat_add_range] at hfull
    have hz0 : w3X n 3 0 = 0 := w3X_support n 3 (by decide) 0 (Or.inl (by omega))
    have hz1 : w3X n 3 1 = 0 := w3X_support n 3 (by decide) 1 (Or.inl (by omega))
    simp only [sumRangeNat, hz0, hz1, Nat.zero_add] at hfull
    have hcongr : sumRangeNat (2 * N - 7) (fun i => w3X n 3 (2 + i)) =
        sumRangeNat (2 * N - 7) (fun i => w3X n 3 (i + 2)) :=
      sumRangeNat_congr _ _ _ (fun i _ => congrArg (w3X n 3) (by omega))
    rw [← hcongr]; exact hfull
  have hsum_le : 2 * (sW3Step n).getD 3 0 ≤ (2 * N - 7) * D := by
    have h1 := sumRangeNat_le_mul_max (2 * N - 7) D (fun i => 2 * w3X n 3 (i + 2)) hterm
    have h2 : sumRangeNat (2 * N - 7) (fun i => 2 * w3X n 3 (i + 2)) =
        2 * sumRangeNat (2 * N - 7) (fun i => w3X n 3 (i + 2)) := by
      have h2dist : ∀ t (g : Nat → Nat), sumRangeNat t (fun i => 2 * g i) = 2 * sumRangeNat t g := by
        intro t g; induction t with | zero => rfl | succ t iht => simp [sumRangeNat, iht]; omega
      exact h2dist (2 * N - 7) (fun i => w3X n 3 (i + 2))
    rw [h2, hsum_eq] at h1; exact h1
  have hsub := w3_subeig_26217 (N - 19) 3 (by decide)
  have hstep_eq : N - 19 + 13 = n := by omega
  have hv3 : w3VInt.getD 3 0 = 1000000 := rfl
  rw [hstep_eq, hv3] at hsub
  calc 2 * 1000000 * 26217 ^ (N - 19)
      = 2 * (1000000 * 26217 ^ (N - 19)) := by rw [Nat.mul_assoc]
    _ ≤ 2 * (10000 ^ (N - 19) * (sW3Step n).getD 3 0) := Nat.mul_le_mul_left _ hsub
    _ = 10000 ^ (N - 19) * (2 * (sW3Step n).getD 3 0) := by rw [Nat.mul_left_comm]
    _ ≤ 10000 ^ (N - 19) * ((2 * N - 7) * D) := Nat.mul_le_mul_left _ hsum_le
    _ = (2 * N - 7) * 10000 ^ (N - 19) * D := by rw [← Nat.mul_assoc, Nat.mul_comm (10000 ^ (N - 19))]

/-! ## Section 5: Kernel-Verified Small-`N` Calibration Checks -/

private theorem hamDist_apexN_eq_apexNBit (m n : Nat) (c : Bool) (mask : Nat) :
    hamDist m (apexN n) (affFn m c mask) = hamDist m (apexNBit n) (affFn m c mask) := by
  simp only [hamDist]
  exact countRange_congr _ _ _ (fun y _ => by rw [apexN_eq_apexNBit])

private example :
    hamDist 3 (apexN 1) (affFn 3 false 3) = 2 ∧
    hamDist 3 (apexN 1) (affFn 3 false 0) = 4 ∧
    (List.range 8).all (fun m =>
      2 ≤ hamDist 3 (apexN 1) (affFn 3 false m) &&
      2 ≤ hamDist 3 (apexN 1) (affFn 3 true m)) = true := by
  simp only [hamDist_apexN_eq_apexNBit]
  decide +kernel

private example :
    hamDist 5 (apexN 2) (affFn 5 true 7) = 4 ∧
    hamDist 5 (apexN 2) (affFn 5 false 1) = 12 ∧
    apexA1 2 2 = 1 ∧ apexB1na 2 2 = 1 := by
  simp only [hamDist_apexN_eq_apexNBit]
  decide +kernel

end Ruliology.CellularAutomata.Rule30ApexNonlinearityLadder
