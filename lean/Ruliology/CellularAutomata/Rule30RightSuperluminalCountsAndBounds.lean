module

public import Ruliology.CellularAutomata.Rule30SuperluminalWaves
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30FiveColumnBound

/-!
# Rule 30: universal cycle bijections and subset-automaton bounds for rightward superluminal waves

This module builds on `Ruliology.CellularAutomata.Rule30SuperluminalWaves`, which
proves that every configuration `x : Int → Bool` satisfying `Recurs k d x` (`F^k x = σ^d x`) with
`d < -k` is determined by a window of `wsize k d = k - d` cells (`window_injective`), giving the
upper bound `2^(k - d)`, and notes that Rule 30 is not right-permutive so the true counts are
smaller than `2^(k - d)`. For `s = m > p = k`, the forward direction of `recurs_neg_iff_leftStep`
is the Rule 30 instance (at window width `k + m`) of
`Rule30LeftPermutiveShiftNoGo.rule30_off_lightspeed_rev_functional_and_constant_words`; this module
adds the converse, a universal cycle-bijection certifier, universal lower bounds, and the exact
whole-word four-state subset-automaton upper bound `2^(m - 1) + phiExcess (m - 1)` for every
`m ≥ 2`.

* Section 1 (Universal leftward window dynamics and certified cycle bijections, `∀ k ≥ 1, ∀ m > k`):
  Proves `wsize_neg_of_lt` (`wsize k (-m) = k + m`) and `recurs_neg_iff_leftStep`, reducing
  `Recurs k (-m) x` to the deterministic leftward window map `leftStep k m` and its integer code
  `leftStepCode k m` on `0 ..< 2^(k + m)`. Provides the total Kahn-queue functional-graph cycle
  certifier (`buildCycleCert`, `checkCycleCert`) and proves `recurs_neg_bijection_of_cert`,
  yielding an explicit two-sided bijection `CardEq {x // Recurs k (-m) x} (countTrue onCyc (2^(k + m)))`.
* Section 2 (Universal infinite-family lower bounds and subset-automaton acceptance):
  Proves `allWhite_recurs`, the three-solution lower bound `even_shift_three_solutions` for every
  `k` and every even shift `d = -2q`, the one-step recurrence `recurs_one_neg_step`, the forbidden
  quarter constraint `recurs_one_neg_forbidden_quarter`, and acceptance by the four-state subset
  automaton over `Bool × Bool` (`recurs_one_neg_phiAccepts`) for every `m ≥ 2`.
* Section 3 (Exact subset-automaton count and universal upper bounds for `k = 1, d = -m`, `∀ m ≥ 2`):
  Tracks the accepted-word counter `accCount mask n` across the reachable subset masks of `phi` to
  prove `phiAccepted_count_eq` (`phiAcceptedCount n = 2^n + phiExcess n`) and the explicit
  two-sided bijection `phiAccepted_card`, where `phiExcess` satisfies the fourth-order recurrence
  `phiExcess_rec4` (`phiExcess (n + 4) + phiExcess (n + 2) + 2 * phiExcess n = 2 * phiExcess (n + 3) + 2 * phiExcess (n + 1)`).
  Deduces the universal upper bound `2^(m - 1) + phiExcess (m - 1)` for every `m ≥ 2` in both
  injective (`recurs_one_neg_injective_exact_bound`) and `List.Nodup`
  (`recurs_one_neg_exact_bound_nodup`) forms, the universal half-bound
  `recurs_one_neg_injective_two_pow` (`≤ 2^m` for every `m ≥ 2`, using kernel checks of
  `buildCycleCert` at `m = 2, 3, 4` and `phiExcess (m - 1) ≤ 2^(m - 1)` for `m ≥ 5`), the
  comparison with the eight-step prefix bound `95 * 2^(m - 7)` (`phiBound_nine_eq` at `m = 9` and
  `phiBound_lt_95` for all `m ≥ 10`), and the exponential growth bound `phiExcess_growth_bound`
  (`10^n * phiExcess n ≤ 3 * 17^n` for all `n`).

Nothing here resolves Rule 30 Prize Problems 1 to 3 or gives a closed-form formula for the exact
count at arbitrary `(k, d)`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30RightSuperluminalCountsAndBounds

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30SuperluminalWaves (Recurs wsize window_injective recurs_one_iff_staircase)

/-! ### Common bijection predicate and predicate-rank helpers -/

/-- Explicit two-sided bijection between `α` and `Fin n`. -/
def CardEq (α : Type) (n : Nat) : Prop :=
  ∃ (toFin : α → Fin n) (ofFin : Fin n → α),
    (∀ x, ofFin (toFin x) = x) ∧ (∀ j, toFin (ofFin j) = j)

/-- Number of `j < n` satisfying `p j = true`. -/
def countPred (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred p n + if p n then 1 else 0

/-- The `k`-th index `j < n` satisfying `p j = true` (0-indexed). -/
private def nthPred (p : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k =>
    if p n then
      if k == countPred p n then n else nthPred p n k
    else
      nthPred p n k

private theorem countPred_mono (p : Nat → Bool) : ∀ {a b : Nat}, a ≤ b → countPred p a ≤ countPred p b
  | a, b, h => by
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Nat.le_refl _
    | succ b ih =>
      by_cases hab : a ≤ b
      · have h1 := ih hab
        simp only [countPred]
        omega
      · have : a = b + 1 := by omega
        subst this; exact Nat.le_refl _

private theorem countPred_lt_of_true (p : Nat → Bool) {j n : Nat} (hj : j < n) (hp : p j = true) :
    countPred p j < countPred p n := by
  have h1 : countPred p (j + 1) ≤ countPred p n := countPred_mono p (by omega)
  simp only [countPred, hp, ite_true] at h1
  omega

private theorem nthPred_lt (p : Nat → Bool) :
    ∀ {n k : Nat}, k < countPred p n → nthPred p n k < n
  | 0, _, hk => by simp [countPred] at hk
  | n + 1, k, hk => by
    simp only [nthPred]
    by_cases hpn : p n = true
    · simp only [hpn, ite_true]
      by_cases hkeq : k = countPred p n
      · simp only [hkeq, beq_self_eq_true, ite_true]; omega
      · have hb : (k == countPred p n) = false := beq_false_of_ne hkeq
        simp only [hb, Bool.false_eq_true, ite_false]
        simp only [countPred, hpn, ite_true] at hk
        have hlt := nthPred_lt p (n := n) (k := k) (by omega)
        omega
    · have hpf : p n = false := Bool.eq_false_iff.mpr hpn
      simp only [hpf, Bool.false_eq_true, ite_false]
      simp only [countPred, hpf, Bool.false_eq_true, ite_false, Nat.add_zero] at hk
      have hlt := nthPred_lt p (n := n) (k := k) hk
      omega

private theorem nthPred_true (p : Nat → Bool) :
    ∀ {n k : Nat}, k < countPred p n → p (nthPred p n k) = true
  | 0, _, hk => by simp [countPred] at hk
  | n + 1, k, hk => by
    simp only [nthPred]
    by_cases hpn : p n = true
    · simp only [hpn, ite_true]
      by_cases hkeq : k = countPred p n
      · simp only [hkeq, beq_self_eq_true, ite_true]; exact hpn
      · have hb : (k == countPred p n) = false := beq_false_of_ne hkeq
        simp only [hb, Bool.false_eq_true, ite_false]
        simp only [countPred, hpn, ite_true] at hk
        exact nthPred_true p (n := n) (k := k) (by omega)
    · have hpf : p n = false := Bool.eq_false_iff.mpr hpn
      simp only [hpf, Bool.false_eq_true, ite_false]
      simp only [countPred, hpf, Bool.false_eq_true, ite_false, Nat.add_zero] at hk
      exact nthPred_true p (n := n) (k := k) hk

private theorem nthPred_countPred (p : Nat → Bool) :
    ∀ {n j : Nat}, j < n → p j = true → nthPred p n (countPred p j) = j
  | 0, _, hj, _ => by omega
  | n + 1, j, hj, hpj => by
    simp only [nthPred]
    by_cases hjn : j = n
    · subst hjn
      simp only [hpj, ite_true, beq_self_eq_true]
    · have hjlt : j < n := by omega
      by_cases hpn : p n = true
      · simp only [hpn, ite_true]
        have hlt : countPred p j < countPred p n := countPred_lt_of_true p hjlt hpj
        have hb : (countPred p j == countPred p n) = false := beq_false_of_ne (by omega)
        simp only [hb, Bool.false_eq_true, ite_false]
        exact nthPred_countPred p hjlt hpj
      · have hpf : p n = false := Bool.eq_false_iff.mpr hpn
        simp only [hpf, Bool.false_eq_true, ite_false]
        exact nthPred_countPred p hjlt hpj

private theorem countPred_nthPred (p : Nat → Bool) :
    ∀ {n k : Nat}, k < countPred p n → countPred p (nthPred p n k) = k
  | 0, _, hk => by simp [countPred] at hk
  | n + 1, k, hk => by
    simp only [nthPred]
    by_cases hpn : p n = true
    · simp only [hpn, ite_true]
      by_cases hkeq : k = countPred p n
      · simp only [hkeq, beq_self_eq_true, ite_true]
      · have hb : (k == countPred p n) = false := beq_false_of_ne hkeq
        simp only [hb, Bool.false_eq_true, ite_false]
        simp only [countPred, hpn, ite_true] at hk
        exact countPred_nthPred p (n := n) (k := k) (by omega)
    · have hpf : p n = false := Bool.eq_false_iff.mpr hpn
      simp only [hpf, Bool.false_eq_true, ite_false]
      simp only [countPred, hpf, Bool.false_eq_true, ite_false, Nat.add_zero] at hk
      exact countPred_nthPred p (n := n) (k := k) hk

/-! ### Section 1: Universal leftward window dynamics and certified cycle bijections -/

/-- For `k < m`, the superluminal window size at shift `d = -m` is `k + m`. -/
theorem wsize_neg_of_lt (k m : Nat) (hkm : k < m) :
    wsize k (-(m : Int)) = k + m := by
  unfold wsize
  have hlt : -(m : Int) < -(k : Int) := by omega
  simp only [hlt, ite_true]
  omega

/-- Window of `W` adjacent cells of `x` starting at `i`. -/
def winAt (W : Nat) (x : Int → Bool) (i : Int) : Fin W → Bool :=
  fun q => x (i + (q.val : Int))

/-- Little-endian binary encoding of a `W`-bit window into `0 ..< 2^W`. -/
def encodeWindow : {W : Nat} → (Fin W → Bool) → Nat
  | 0, _ => 0
  | W + 1, w =>
    (if w ⟨0, Nat.zero_lt_succ W⟩ then 1 else 0) +
      2 * encodeWindow (fun q : Fin W => w q.succ)

/-- Decoding an integer into a `W`-bit window via `Nat.testBit`. -/
def decodeWindow (W : Nat) (v : Nat) : Fin W → Bool :=
  fun q => v.testBit q.val

private theorem encodeWindow_lt : ∀ {W : Nat} (w : Fin W → Bool), encodeWindow w < 2 ^ W
  | 0, _ => by simp [encodeWindow]
  | W + 1, w => by
    have ih := encodeWindow_lt (fun q : Fin W => w q.succ)
    simp only [encodeWindow, Nat.pow_succ]
    cases w ⟨0, Nat.zero_lt_succ W⟩ <;> simp <;> omega

private theorem encodeWindow_testBit :
    ∀ {W : Nat} (w : Fin W → Bool) (q : Nat),
      (encodeWindow w).testBit q = if h : q < W then w ⟨q, h⟩ else false
  | 0, _, q => by
    simp [encodeWindow]
  | W + 1, w, q => by
    cases q with
    | zero =>
      simp only [encodeWindow, Nat.zero_lt_succ, dite_true]
      cases h0 : w ⟨0, Nat.zero_lt_succ W⟩ <;>
        simp [Nat.testBit_zero, Nat.add_mod]
    | succ q =>
      have ih := encodeWindow_testBit (fun r : Fin W => w r.succ) q
      simp only [encodeWindow]
      have hdiv :
          ((if w ⟨0, Nat.zero_lt_succ W⟩ then 1 else 0) +
              2 * encodeWindow (fun r : Fin W => w r.succ)) / 2 =
            encodeWindow (fun r : Fin W => w r.succ) := by
        cases w ⟨0, Nat.zero_lt_succ W⟩ <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih]
      by_cases hq : q < W
      · have hq' : q + 1 < W + 1 := by omega
        simp [hq, hq', Fin.succ]
      · have hq' : ¬ (q + 1 < W + 1) := by omega
        simp [hq, hq']

private theorem decodeWindow_encodeWindow {W : Nat} (w : Fin W → Bool) :
    decodeWindow W (encodeWindow w) = w := by
  funext q
  simp [decodeWindow, encodeWindow_testBit, q.isLt]

private theorem encodeWindow_decodeWindow {W : Nat} {v : Nat} (hv : v < 2 ^ W) :
    encodeWindow (decodeWindow W v) = v := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [encodeWindow_testBit]
  by_cases hq : q < W
  · simp [decodeWindow, hq]
  · simp only [hq, dite_false]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Bit-parallel single step of Rule 30 (shifted one bit right): bit `p` of `rule30BitStep v` is
`rule (v.testBit p) (v.testBit (p + 1)) (v.testBit (p + 2))`. -/
def rule30BitStep (v : Nat) : Nat :=
  v ^^^ ((v >>> 1) ||| (v >>> 2))

/-- `k`-fold iteration of `rule30BitStep`. -/
def rule30BitIter : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => rule30BitStep (rule30BitIter k v)

/-- Bit `0` of `rule30BitIter k bits`: the `k`-step Rule 30 output from the `2k + 1` low bits of `bits`. -/
def evolBit (k : Nat) (bits : Nat) : Bool :=
  (rule30BitIter k bits).testBit 0

private theorem rule30BitStep_testBit (v p : Nat) :
    (rule30BitStep v).testBit p =
      rule (v.testBit p) (v.testBit (p + 1)) (v.testBit (p + 2)) := by
  simp [rule30BitStep, rule, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.add_comm]

/-- Coherence between `rule30BitIter` and `Rule30Realization.evol`. -/
private theorem rule30BitIter_testBit_eq_evol :
    ∀ (t : Nat) (v : Nat) (x : Int → Bool) (a : Int) (off : Nat),
      (∀ r : Nat, r ≤ 2 * t → x (a + (r : Int)) = v.testBit (off + r)) →
      evol x t (a + (t : Int)) = (rule30BitIter t v).testBit off
  | 0, v, x, a, off, h => by
    simpa [evol, rule30BitIter] using h 0 (Nat.le_refl 0)
  | t + 1, v, x, a, off, h => by
    simp only [evol, rule30BitIter, rule30BitStep_testBit]
    have h0 := rule30BitIter_testBit_eq_evol t v x a off (fun r hr => h r (by omega))
    have h1 := rule30BitIter_testBit_eq_evol t v x (a + 1) (off + 1) (fun r hr => by
      have e := h (r + 1) (by omega)
      simpa [show a + 1 + (r : Int) = a + ((r + 1 : Nat) : Int) by omega,
        show off + 1 + r = off + (r + 1) by omega] using e)
    have h2 := rule30BitIter_testBit_eq_evol t v x (a + 2) (off + 2) (fun r hr => by
      have e := h (r + 2) (by omega)
      simpa [show a + 2 + (r : Int) = a + ((r + 2 : Nat) : Int) by omega,
        show off + 2 + r = off + (r + 2) by omega] using e)
    rw [show a + ((t + 1 : Nat) : Int) - 1 = a + (t : Int) by omega,
      show a + ((t + 1 : Nat) : Int) = a + 1 + (t : Int) by omega,
      show a + 1 + (t : Int) + 1 = a + 2 + (t : Int) by omega, h0, h1, h2]

/-- Integer code for the deterministic leftward window map on `0 ..< 2^(k + m)`.
Bit `q` of `v` represents `x (i + 1 + q)`; bit `0` of `leftStepCode k m v` is the `k`-step Rule 30
evolution of bits `m - k - 1 .. m + k - 1` of `v`, and bits `1 .. k + m - 1` shift bits
`0 .. k + m - 2` of `v` left by one. -/
def leftStepCode (k m : Nat) (v : Nat) : Nat :=
  let b0 : Nat := if evolBit k (v >>> (m - k - 1)) then 1 else 0
  ((v <<< 1) % (2 ^ (k + m))) ||| b0

/-- Deterministic leftward window map on `Fin (k + m) → Bool`. -/
def leftStep (k m : Nat) (w : Fin (k + m) → Bool) : Fin (k + m) → Bool :=
  decodeWindow (k + m) (leftStepCode k m (encodeWindow w))

private theorem or_one_of_even {a : Nat} (ha : a % 2 = 0) : a ||| 1 = a + 1 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.testBit_or]
  cases q with
  | zero =>
    simp [Nat.testBit_zero, Nat.add_mod, ha]
  | succ q =>
    have hdiv : (a + 1) / 2 = a / 2 := by omega
    simp [Nat.testBit_succ, hdiv]

private theorem leftStepCode_lt (k m : Nat) (hk : 1 ≤ k) (v : Nat) :
    leftStepCode k m v < 2 ^ (k + m) := by
  unfold leftStepCode
  have hpow : 2 ≤ 2 ^ (k + m) := by
    have : 1 ≤ k + m := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k + m) := Nat.pow_le_pow_right (by decide) this
  have hmod : (v <<< 1) % 2 ^ (k + m) < 2 ^ (k + m) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have heven : ((v <<< 1) % 2 ^ (k + m)) % 2 = 0 := by
    have h2dvd : 2 ∣ 2 ^ (k + m) := by
      have : k + m = (k + m - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.shiftLeft_eq]
    simp
  cases evolBit k (v >>> (m - k - 1)) with
  | false =>
    simpa using hmod
  | true =>
    simp only [ite_true]
    rw [or_one_of_even heven]
    have h2even : 2 ^ (k + m) % 2 = 0 := by
      have : k + m = (k + m - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      simp
    omega

private theorem leftStepCode_testBit_zero (k m : Nat) (hk : 1 ≤ k) (v : Nat) :
    (leftStepCode k m v).testBit 0 = evolBit k (v >>> (m - k - 1)) := by
  unfold leftStepCode
  have h2dvd : 2 ∣ 2 ^ (k + m) := by
    have : k + m = (k + m - 1) + 1 := by omega
    rw [this, Nat.pow_succ]
    exact Nat.dvd_mul_left 2 _
  have heven : ((v <<< 1) % 2 ^ (k + m)) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ h2dvd, Nat.shiftLeft_eq]
    simp
  rw [Nat.testBit_or, Nat.testBit_zero, heven]
  cases evolBit k (v >>> (m - k - 1)) <;> simp

private theorem leftStepCode_testBit_succ (k m : Nat) (v q : Nat) (hq : q + 1 < k + m) :
    (leftStepCode k m v).testBit (q + 1) = v.testBit q := by
  unfold leftStepCode
  rw [Nat.testBit_or]
  have hb : (if evolBit k (v >>> (m - k - 1)) then (1 : Nat) else 0).testBit (q + 1) = false := by
    cases evolBit k (v >>> (m - k - 1)) <;> simp [Nat.testBit_succ]
  rw [hb, Bool.or_false, Nat.testBit_mod_two_pow]
  simp only [hq, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
  simp

private theorem encodeWindow_leftStep (k m : Nat) (hk : 1 ≤ k) (w : Fin (k + m) → Bool) :
    encodeWindow (leftStep k m w) = leftStepCode k m (encodeWindow w) :=
  encodeWindow_decodeWindow (leftStepCode_lt k m hk (encodeWindow w))

private theorem leftStep_zero_eq_evol (k m : Nat) (hk : 1 ≤ k) (hkm : k < m) (x : Int → Bool) (i : Int) :
    leftStep k m (winAt (k + m) x (i + 1)) ⟨0, by omega⟩ = evol x k (i + (m : Int)) := by
  unfold leftStep decodeWindow
  rw [leftStepCode_testBit_zero k m hk]
  unfold evolBit
  have hev := rule30BitIter_testBit_eq_evol k ((encodeWindow (winAt (k + m) x (i + 1))) >>> (m - k - 1))
    x (i + (m : Int) - (k : Int)) 0 (fun r hr => by
      rw [Nat.zero_add, Nat.testBit_shiftRight, encodeWindow_testBit]
      have hlt : m - k - 1 + r < k + m := by omega
      simp only [hlt, dite_true, winAt]
      congr 1
      omega)
  rw [show i + (m : Int) - (k : Int) + (k : Int) = i + (m : Int) by omega] at hev
  exact hev.symm

/-- Universal leftward window recurrence (`∀ k ≥ 1, ∀ m > k`): `Recurs k (-m) x` holds iff
every `(k + m)`-cell window of `x` is the `leftStep k m` image of the window one cell to its right.
For `s = m > p = k`, the forward direction is the Rule 30 instance at width `k + m` of
`Rule30LeftPermutiveShiftNoGo.rule30_off_lightspeed_rev_functional_and_constant_words`. -/
theorem recurs_neg_iff_leftStep (k m : Nat) (hk : 1 ≤ k) (hkm : k < m) (x : Int → Bool) :
    Recurs k (-(m : Int)) x ↔ ∀ i : Int, winAt (k + m) x i = leftStep k m (winAt (k + m) x (i + 1)) := by
  constructor
  · intro hx i
    funext q
    cases hq : q.val with
    | zero =>
      have hq0 : q = ⟨0, by omega⟩ := Fin.ext hq
      rw [hq0, leftStep_zero_eq_evol k m hk hkm x i]
      have e := hx (i + (m : Int))
      rw [show i + (m : Int) + -(m : Int) = i by omega] at e
      simpa [winAt] using e.symm
    | succ r =>
      have hlt : r + 1 < k + m := by have := q.isLt; omega
      have hqr : q = ⟨r + 1, hlt⟩ := Fin.ext hq
      rw [hqr]
      unfold leftStep decodeWindow
      rw [leftStepCode_testBit_succ k m _ r hlt, encodeWindow_testBit]
      have hr : r < k + m := by omega
      simp only [hr, dite_true, winAt]
      congr 1
      omega
  · intro h i
    have hi := congrFun (h (i + -(m : Int))) ⟨0, by omega⟩
    rw [leftStep_zero_eq_evol k m hk hkm x (i + -(m : Int))] at hi
    rw [show i + -(m : Int) + (m : Int) = i by omega] at hi
    simpa [winAt] using hi.symm

private theorem recurs_neg_iff_leftStepCode (k m : Nat) (hk : 1 ≤ k) (hkm : k < m) (x : Int → Bool) :
    Recurs k (-(m : Int)) x ↔
      ∀ i : Int,
        encodeWindow (winAt (k + m) x i) = leftStepCode k m (encodeWindow (winAt (k + m) x (i + 1))) := by
  rw [recurs_neg_iff_leftStep k m hk hkm x]
  constructor
  · intro h i
    rw [h i, encodeWindow_leftStep k m hk]
  · intro h i
    have h1 : decodeWindow (k + m) (encodeWindow (winAt (k + m) x i)) =
        decodeWindow (k + m) (leftStepCode k m (encodeWindow (winAt (k + m) x (i + 1)))) :=
      congrArg (decodeWindow (k + m)) (h i)
    rwa [decodeWindow_encodeWindow] at h1

/-! #### Functional-graph cycle walk and Kahn-queue cycle certifier -/

/-- `n`-fold function iteration. -/
private def iterFn (g : Nat → Nat) : Nat → Nat → Nat
  | 0, u => u
  | n + 1, u => g (iterFn g n u)

/-- Two-sided trajectory of a cycle node: moving right applies `invFn`, moving left applies `f`. -/
private def cycleWalk (f invFn : Nat → Nat) (u : Nat) (i : Int) : Nat :=
  if 0 ≤ i then iterFn invFn i.toNat u else iterFn f (-i).toNat u

private theorem cycleWalk_in_cycle {f invFn : Nat → Nat} {onCyc : Nat → Bool}
    (hf : ∀ v, onCyc v = true → onCyc (f v) = true)
    (hinv : ∀ v, onCyc v = true → onCyc (invFn v) = true)
    {u : Nat} (hu : onCyc u = true) (i : Int) :
    onCyc (cycleWalk f invFn u i) = true := by
  unfold cycleWalk
  by_cases hi : 0 ≤ i
  · simp only [hi, ite_true]
    induction i.toNat with
    | zero => exact hu
    | succ n ih => exact hinv _ ih
  · simp only [hi, ite_false]
    induction (-i).toNat with
    | zero => exact hu
    | succ n ih => exact hf _ ih

private theorem cycleWalk_step {f invFn : Nat → Nat} {onCyc : Nat → Bool}
    (hf : ∀ v, onCyc v = true → onCyc (f v) = true)
    (hinv : ∀ v, onCyc v = true → onCyc (invFn v) = true)
    (hfinv : ∀ v, onCyc v = true → f (invFn v) = v)
    {u : Nat} (hu : onCyc u = true) (i : Int) :
    f (cycleWalk f invFn u (i + 1)) = cycleWalk f invFn u i := by
  by_cases hi : 0 ≤ i
  · have hi1 : 0 ≤ i + 1 := by omega
    have hto : (i + 1).toNat = i.toNat + 1 := by omega
    simp only [cycleWalk, hi, hi1, ite_true, hto, iterFn]
    have hcur : onCyc (iterFn invFn i.toNat u) = true := by
      have := cycleWalk_in_cycle hf hinv hu i
      simpa [cycleWalk, hi] using this
    exact hfinv _ hcur
  · by_cases hi1 : 0 ≤ i + 1
    · have hi' : i = -1 := by omega
      subst hi'
      simp [cycleWalk, iterFn]
    · have hto : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
      simp only [cycleWalk, hi, hi1, ite_false, hto, iterFn]

/-- Configuration reconstructed from a cycle state `u` using functional inverse `invFn`. -/
private def configOfCycleFn (k m : Nat) (invFn : Nat → Nat) (u : Nat) (i : Int) : Bool :=
  (cycleWalk (leftStepCode k m) invFn u i).testBit 0

private theorem configOfCycleFn_window {k m : Nat}
    {invFn : Nat → Nat} {onCyc : Nat → Bool}
    (hbound : ∀ v, onCyc v = true → v < 2 ^ (k + m))
    (hf : ∀ v, onCyc v = true → onCyc (leftStepCode k m v) = true)
    (hinv : ∀ v, onCyc v = true → onCyc (invFn v) = true)
    (hfinv : ∀ v, onCyc v = true → leftStepCode k m (invFn v) = v)
    {u : Nat} (hu : onCyc u = true) (i : Int) :
    encodeWindow (winAt (k + m) (configOfCycleFn k m invFn u) i) =
      cycleWalk (leftStepCode k m) invFn u i := by
  have hbits : ∀ q : Nat, q < k + m → ∀ j : Int,
      (cycleWalk (leftStepCode k m) invFn u j).testBit q =
        configOfCycleFn k m invFn u (j + (q : Int)) := by
    intro q
    induction q with
    | zero =>
      intro _ j
      simp [configOfCycleFn]
    | succ q ih =>
      intro hq j
      rw [← cycleWalk_step hf hinv hfinv hu j, leftStepCode_testBit_succ k m _ q hq]
      rw [ih (by omega) (j + 1)]
      congr 1
      omega
  apply Nat.eq_of_testBit_eq
  intro q
  rw [encodeWindow_testBit]
  by_cases hq : q < k + m
  · simp only [hq, dite_true, winAt]
    exact (hbits q hq i).symm
  · simp only [hq, dite_false]
    have hlt : cycleWalk (leftStepCode k m) invFn u i < 2 ^ (k + m) :=
      hbound _ (cycleWalk_in_cycle hf hinv hu i)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem configOfCycleFn_recurs {k m : Nat} (hk : 1 ≤ k) (hkm : k < m)
    {invFn : Nat → Nat} {onCyc : Nat → Bool}
    (hbound : ∀ v, onCyc v = true → v < 2 ^ (k + m))
    (hf : ∀ v, onCyc v = true → onCyc (leftStepCode k m v) = true)
    (hinv : ∀ v, onCyc v = true → onCyc (invFn v) = true)
    (hfinv : ∀ v, onCyc v = true → leftStepCode k m (invFn v) = v)
    {u : Nat} (hu : onCyc u = true) :
    Recurs k (-(m : Int)) (configOfCycleFn k m invFn u) := by
  rw [recurs_neg_iff_leftStepCode k m hk hkm]
  intro i
  rw [configOfCycleFn_window hbound hf hinv hfinv hu i,
    configOfCycleFn_window hbound hf hinv hfinv hu (i + 1)]
  exact (cycleWalk_step hf hinv hfinv hu i).symm

private theorem encodeWindow_zero_injective {k m : Nat} (_hk : 1 ≤ k) (hkm : k < m)
    {x y : {z : Int → Bool // Recurs k (-(m : Int)) z}}
    (h : encodeWindow (winAt (k + m) x.1 0) = encodeWindow (winAt (k + m) y.1 0)) :
    x = y := by
  have hd : -(m : Int) ≠ -(k : Int) := by omega
  have hW : wsize k (-(m : Int)) = k + m := wsize_neg_of_lt k m hkm
  apply window_injective hd
  funext q
  have hq : q.val < k + m := by have := q.isLt; omega
  have hb := congrArg (fun n => n.testBit q.val) h
  rw [encodeWindow_testBit, encodeWindow_testBit] at hb
  simp only [hq, dite_true, winAt, Int.zero_add] at hb
  exact hb

/-- Build in-degree array for `f : 0 ..< N → 0 ..< N`. -/
def buildIndegLoop (N : Nat) (f : Nat → Nat) : Nat → Array Nat → Array Nat
  | 0, indeg => indeg
  | v + 1, indeg =>
    let u := f v
    let indeg' := if u < N then indeg.set! u (indeg.getD u 0 + 1) else indeg
    buildIndegLoop N f v indeg'

/-- Collect all `v < N` with `indeg[v] = 0` into the initial Kahn queue. -/
def initZeroQueue (N : Nat) (indeg : Array Nat) : Nat → Array Nat → Array Nat
  | 0, q => q
  | v + 1, q =>
    let q' := if indeg.getD v 0 == 0 then q.push v else q
    initZeroQueue N indeg v q'

/-- Bounded-fuel Kahn topological peeling loop computing `onCyc` and leaf-to-root `rank`. -/
def kahnPeelLoop (N : Nat) (f : Nat → Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Bool → Array Nat → Array Bool × Array Nat
  | 0, _, _, _, onCyc, rank => (onCyc, rank)
  | fuel + 1, head, q, indeg, onCyc, rank =>
    if head < q.size then
      let v := q.getD head 0
      let onCyc' := onCyc.set! v false
      let u := f v
      if u < N then
        let rv := rank.getD v 0
        let ru := rank.getD u 0
        let rank' := if rv + 1 > ru then rank.set! u (rv + 1) else rank
        let d := indeg.getD u 0 - 1
        let indeg' := indeg.set! u d
        let q' := if d == 0 then q.push u else q
        kahnPeelLoop N f fuel (head + 1) q' indeg' onCyc' rank'
      else
        kahnPeelLoop N f fuel (head + 1) q indeg onCyc' rank
    else
      (onCyc, rank)

/-- Populate cycle inverse array `inv[f v] = v` for every cycle node `v`. -/
def buildInvLoop (N : Nat) (f : Nat → Nat) (onCyc : Array Bool) : Nat → Array Nat → Array Nat
  | 0, inv => inv
  | v + 1, inv =>
    let inv' :=
      if onCyc.getD v false then
        let u := f v
        if u < N then inv.set! u v else inv
      else inv
    buildInvLoop N f onCyc v inv'

/-- Total Kahn-queue functional-graph cycle certifier computing `(onCyc, inv, rank)`. -/
def buildCycleCert (N : Nat) (f : Nat → Nat) : Array Bool × Array Nat × Array Nat :=
  let indeg := buildIndegLoop N f N (Array.replicate N 0)
  let q := initZeroQueue N indeg N #[]
  let (onCyc, rank) := kahnPeelLoop N f N 0 q indeg (Array.replicate N true) (Array.replicate N 0)
  let inv := buildInvLoop N f onCyc N (Array.replicate N 0)
  (onCyc, inv, rank)

/-- Single-node check in `checkCycleCert`. -/
def checkCycleNode (N : Nat) (f : Nat → Nat) (onCyc : Array Bool) (inv rank : Array Nat) (v : Nat) : Bool :=
  let u := f v
  let inRange := decide (u < N)
  let cycOk :=
    if onCyc.getD v false then
      let p := inv.getD v 0
      decide (p < N) && onCyc.getD p false && (f p == v) && onCyc.getD u false && (inv.getD u 0 == v)
    else true
  let rankOk :=
    if !onCyc.getD u false then
      !onCyc.getD v false && decide (rank.getD v 0 < rank.getD u 0)
    else true
  inRange && cycOk && rankOk

def checkCycleCertLoop (N : Nat) (f : Nat → Nat) (onCyc : Array Bool) (inv rank : Array Nat) : Nat → Bool
  | 0 => true
  | v + 1 => checkCycleNode N f onCyc inv rank v && checkCycleCertLoop N f onCyc inv rank v

/-- Single-pass boolean verifier for a functional-graph cycle certificate `(onCyc, inv, rank)`. -/
def checkCycleCert (N : Nat) (f : Nat → Nat) (onCyc : Array Bool) (inv rank : Array Nat) : Bool :=
  (onCyc.size == N) && (inv.size == N) && (rank.size == N) &&
    checkCycleCertLoop N f onCyc inv rank N

/-- Number of `true` entries among indices `0 ..< N` in `onCyc`. -/
def countTrue (onCyc : Array Bool) (N : Nat) : Nat :=
  countPred (fun v => onCyc.getD v false) N

/-- Configuration reconstructed from a cycle state `u` using an `Array Nat` inverse table `inv`. -/
private def configOfCycle (k m : Nat) (inv : Array Nat) (u : Nat) : Int → Bool :=
  configOfCycleFn k m (fun v => inv.getD v 0) u

private theorem checkCycleCertLoop_sound (N : Nat) (f : Nat → Nat) (onCyc : Array Bool) (inv rank : Array Nat) :
    ∀ {n : Nat}, checkCycleCertLoop N f onCyc inv rank n = true →
      ∀ v, v < n → checkCycleNode N f onCyc inv rank v = true
  | 0, _, _, hv => by omega
  | n + 1, h, v, hv => by
    simp only [checkCycleCertLoop, Bool.and_eq_true] at h
    by_cases hvn : v = n
    · subst hvn; exact h.1
    · exact checkCycleCertLoop_sound N f onCyc inv rank h.2 v (by omega)

/-- Universal cycle-certificate bijection theorem (`∀ k ≥ 1, ∀ m > k`): any certificate
`(onCyc, inv, rank)` passing `checkCycleCert` for `leftStepCode k m` on `2^(k + m)` states yields
an explicit two-sided bijection between `{x // Recurs k (-m) x}` and `Fin (countTrue onCyc (2^(k + m)))`. -/
theorem recurs_neg_bijection_of_cert (k m : Nat) (hk : 1 ≤ k) (hkm : k < m)
    (onCyc : Array Bool) (inv rank : Array Nat)
    (hcert : checkCycleCert (2 ^ (k + m)) (leftStepCode k m) onCyc inv rank = true) :
    CardEq {x : Int → Bool // Recurs k (-(m : Int)) x} (countTrue onCyc (2 ^ (k + m))) := by
  let N := 2 ^ (k + m)
  let f := leftStepCode k m
  let p : Nat → Bool := fun v => decide (v < N) && onCyc.getD v false
  let invFn : Nat → Nat := fun v => inv.getD v 0
  have hloop : ∀ v, v < N → checkCycleNode N f onCyc inv rank v = true := by
    simp only [checkCycleCert, Bool.and_eq_true] at hcert
    exact checkCycleCertLoop_sound N f onCyc inv rank hcert.2
  have hp_lt : ∀ v, p v = true → v < N := by
    intro v hv; simp only [p, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1
  have hp_on : ∀ v, p v = true → onCyc.getD v false = true := by
    intro v hv; simp only [p, Bool.and_eq_true] at hv; exact hv.2
  have hnode : ∀ v, v < N →
      f v < N ∧
      (onCyc.getD v false = true →
        invFn v < N ∧ onCyc.getD (invFn v) false = true ∧ f (invFn v) = v ∧
        onCyc.getD (f v) false = true ∧ invFn (f v) = v) ∧
      (onCyc.getD (f v) false = false →
        onCyc.getD v false = false ∧ rank.getD v 0 < rank.getD (f v) 0) := by
    intro v hv
    have hn := hloop v hv
    simp only [checkCycleNode, Bool.and_eq_true] at hn
    refine ⟨of_decide_eq_true hn.1.1, ?_, ?_⟩
    · intro hon
      have hc := hn.1.2
      simp only [hon, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
    · intro hoff
      have hr := hn.2
      simp only [hoff, Bool.not_false, ite_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hr
      exact hr
  have hf_closed : ∀ v, p v = true → p (f v) = true := by
    intro v hv
    have h1 := hnode v (hp_lt v hv)
    have h2 := h1.2.1 (hp_on v hv)
    simp only [p, h1.1, h2.2.2.2.1, decide_true, Bool.and_true]
  have hinv_closed : ∀ v, p v = true → p (invFn v) = true := by
    intro v hv
    have h1 := hnode v (hp_lt v hv)
    have h2 := h1.2.1 (hp_on v hv)
    simp only [p, h2.1, h2.2.1, decide_true, Bool.and_true]
  have hfinv : ∀ v, p v = true → f (invFn v) = v := by
    intro v hv
    exact ((hnode v (hp_lt v hv)).2.1 (hp_on v hv)).2.2.1
  have hno_trans : ∀ r : Nat, ∀ (x : Int → Bool), Recurs k (-(m : Int)) x → ∀ i : Int,
      let u := encodeWindow (winAt (k + m) x i)
      rank.getD u 0 ≤ r → onCyc.getD u false = true := by
    intro r
    induction r with
    | zero =>
      intro x hx i u hr
      cases hon : onCyc.getD u false
      · exfalso
        have hstep := (recurs_neg_iff_leftStepCode k m hk hkm x).1 hx i
        let v := encodeWindow (winAt (k + m) x (i + 1))
        have hvlt : v < N := encodeWindow_lt _
        have hfv : f v = u := hstep.symm
        have hrank := ((hnode v hvlt).2.2 (by rw [hfv]; exact hon)).2
        rw [hfv] at hrank
        omega
      · rfl
    | succ r ih =>
      intro x hx i u hr
      cases hon : onCyc.getD u false
      · exfalso
        have hstep := (recurs_neg_iff_leftStepCode k m hk hkm x).1 hx i
        let v := encodeWindow (winAt (k + m) x (i + 1))
        have hvlt : v < N := encodeWindow_lt _
        have hfv : f v = u := hstep.symm
        have hdec := (hnode v hvlt).2.2 (by rw [hfv]; exact hon)
        rw [hfv] at hdec
        have htr := ih x hx (i + 1) (show rank.getD v 0 ≤ r by omega)
        rw [hdec.1] at htr
        cases htr
      · rfl
  have hon_win : ∀ (x : {z : Int → Bool // Recurs k (-(m : Int)) z}),
      onCyc.getD (encodeWindow (winAt (k + m) x.1 0)) false = true :=
    fun x => hno_trans _ x.1 x.2 0 (Nat.le_refl _)
  let qPred : Nat → Bool := fun v => onCyc.getD v false
  let toFin : {z : Int → Bool // Recurs k (-(m : Int)) z} → Fin (countTrue onCyc N) :=
    fun x =>
      ⟨countPred qPred (encodeWindow (winAt (k + m) x.1 0)),
        countPred_lt_of_true qPred (encodeWindow_lt _) (hon_win x)⟩
  let ofFin : Fin (countTrue onCyc N) → {z : Int → Bool // Recurs k (-(m : Int)) z} :=
    fun j =>
      let u := nthPred qPred N j.val
      have hu_lt : u < N := nthPred_lt qPred j.isLt
      have hu_on : qPred u = true := nthPred_true qPred j.isLt
      have hpu : p u = true := by
        simp only [p, hu_lt, decide_true, Bool.true_and]
        exact hu_on
      ⟨configOfCycle k m inv u,
        configOfCycleFn_recurs hk hkm hp_lt hf_closed hinv_closed hfinv hpu⟩
  refine ⟨toFin, ofFin, ?_, ?_⟩
  · intro x
    apply encodeWindow_zero_injective hk hkm
    let u := encodeWindow (winAt (k + m) x.1 0)
    have hult : u < N := encodeWindow_lt _
    have huon : qPred u = true := hon_win x
    have hpu : p (nthPred qPred N (countPred qPred u)) = true := by
      rw [nthPred_countPred qPred hult huon]
      simp only [p, hult, decide_true, Bool.true_and]
      exact huon
    show encodeWindow (winAt (k + m) (configOfCycle k m inv (nthPred qPred N (countPred qPred u))) 0) = u
    rw [configOfCycle, configOfCycleFn_window hp_lt hf_closed hinv_closed hfinv hpu 0]
    simp only [cycleWalk, Int.le_refl, ite_true, Int.toNat_zero, iterFn]
    exact nthPred_countPred qPred hult huon
  · intro j
    apply Fin.ext
    let u := nthPred qPred N j.val
    have hult : u < N := nthPred_lt qPred j.isLt
    have huon : qPred u = true := nthPred_true qPred j.isLt
    have hpu : p u = true := by
      simp only [p, hult, decide_true, Bool.true_and]
      exact huon
    show countPred qPred (encodeWindow (winAt (k + m) (configOfCycle k m inv u) 0)) = j.val
    rw [configOfCycle, configOfCycleFn_window hp_lt hf_closed hinv_closed hfinv hpu 0]
    simp only [cycleWalk, Int.le_refl, ite_true, Int.toNat_zero, iterFn]
    exact countPred_nthPred qPred j.isLt

/-! ### Section 2: Universal infinite-family lower bounds and subset-automaton acceptance -/

/-- The all-white configuration recurs for every step `k` and every shift `d`. -/
theorem allWhite_recurs (k : Nat) (d : Int) : Recurs k d (fun _ => false) :=
  fun i => Rule30LightCone.evol_const_false k i

private theorem oddAlt_recurs_even (k q : Nat) :
    Recurs k (-(2 * (q : Int))) (fun i => decide (i % 2 = 1)) := by
  intro i
  have h : evol (fun j => decide (j % 2 = 1)) k i = decide (i % 2 = 1) :=
    Rule30CheckerboardLock.evol_cb k i
  rw [h]
  have hmod : (i + -(2 * (q : Int))) % 2 = i % 2 := by omega
  change decide (i % 2 = 1) = decide ((i + -(2 * (q : Int))) % 2 = 1)
  rw [hmod]

private theorem evenAlt_recurs_even (k q : Nat) :
    Recurs k (-(2 * (q : Int))) (fun i => decide (i % 2 = 0)) := by
  intro i
  have h : evol (fun j => decide (j % 2 = 0)) k i = decide (i % 2 = 0) :=
    Rule30FiveColumnBound.evol_alternating k i
  rw [h]
  have hmod : (i + -(2 * (q : Int))) % 2 = i % 2 := by omega
  change decide (i % 2 = 0) = decide ((i + -(2 * (q : Int))) % 2 = 0)
  rw [hmod]

/-- Universal three-solution lower bound for every even shift: for every `k` and every `q`,
the all-white configuration and the two alternating configurations satisfy `Recurs k (-2q)` and
are pairwise distinct, yielding an explicit injection `Fin 3 → {x // Recurs k (-2q) x}`. -/
theorem even_shift_three_solutions (k q : Nat) :
    ∃ f : Fin 3 → {x : Int → Bool // Recurs k (-(2 * (q : Int))) x}, Function.Injective f := by
  let f : Fin 3 → {x : Int → Bool // Recurs k (-(2 * (q : Int))) x} := fun j =>
    match j.val with
    | 0 => ⟨fun _ => false, allWhite_recurs k _⟩
    | 1 => ⟨fun i => decide (i % 2 = 1), oddAlt_recurs_even k q⟩
    | _ => ⟨fun i => decide (i % 2 = 0), evenAlt_recurs_even k q⟩
  refine ⟨f, ?_⟩
  intro a b hab
  have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
  have h0 := congrFun hval 0
  have h1 := congrFun hval 1
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  apply Fin.ext
  match a, b with
  | 0, 0 => rfl
  | 1, 1 => rfl
  | 2, 2 => rfl
  | 0, 1 => simp [f] at h1
  | 0, 2 => simp [f] at h0
  | 1, 0 => simp [f] at h1
  | 1, 2 => simp [f] at h0
  | 2, 0 => simp [f] at h0
  | 2, 1 => simp [f] at h0

/-- One-step rightward superluminal recurrence: `Recurs 1 (-m) x` holds iff
`x i = xor (x (i + m - 1)) (x (i + m) || x (i + m + 1))` for all `i : Int`. -/
theorem recurs_one_neg_step (m : Nat) (x : Int → Bool) :
    Recurs 1 (-(m : Int)) x ↔
      ∀ i : Int, x i = xor (x (i + (m : Int) - 1)) (x (i + (m : Int)) || x (i + (m : Int) + 1)) := by
  rw [recurs_one_iff_staircase (-(m : Int)) x]
  constructor
  · intro h i
    have e := h (i + (m : Int) - 1)
    rw [show i + (m : Int) - 1 + (-(m : Int) + 1) = i by omega,
      show i + (m : Int) - 1 + 1 = i + (m : Int) by omega,
      show i + (m : Int) - 1 + 2 = i + (m : Int) + 1 by omega] at e
    exact e
  · intro h j
    have e := h (j + (-(m : Int) + 1))
    rw [show j + (-(m : Int) + 1) + (m : Int) - 1 = j by omega,
      show j + (-(m : Int) + 1) + (m : Int) + 1 = j + 2 by omega,
      show j + (-(m : Int) + 1) + (m : Int) = j + 1 by omega] at e
    exact e

/-- Forbidden quarter constraint (`∀ m ≥ 2`): whenever `x (i + m) = true`, a configuration
with `Recurs 1 (-m) x` forces `x i = !x (i + m - 1)` regardless of `x (i + m + 1)`. -/
theorem recurs_one_neg_forbidden_quarter (m : Nat) (_hm : 2 ≤ m) (x : Int → Bool)
    (hx : Recurs 1 (-(m : Int)) x) (i : Int) (h1 : x (i + (m : Int)) = true) :
    x i = !x (i + (m : Int) - 1) := by
  have h := (recurs_one_neg_step m x).1 hx i
  rw [h1] at h
  cases hx1 : x (i + (m : Int) - 1) <;> cases hx2 : x (i + (m : Int) + 1) <;> simp_all

/-! #### Four-state subset automaton over `Bool × Bool` -/

/-- Bit index in `0 ..< 4` for a pair `(a, b) : Bool × Bool`. -/
def pairBit (a b : Bool) : Nat :=
  (if a then 2 else 0) + (if b then 1 else 0)

/-- One subset-automaton step tracking reachable `(w_s, w_{s+1})` pairs under output bit `y`. -/
def phiStepMask (mask : Nat) (y : Bool) : Nat :=
  let bit (a b c : Bool) : Nat :=
    if mask.testBit (pairBit a b) && (xor a (b || c) == y) then 1 <<< pairBit b c else 0
  bit false false false ||| bit false false true |||
  bit false true false  ||| bit false true true  |||
  bit true false false  ||| bit true false true  |||
  bit true true false   ||| bit true true true

/-- Fold `phiStepMask` over a list of output bits. -/
def phiRunMask (mask : Nat) : List Bool → Nat
  | [] => mask
  | y :: ys => phiRunMask (phiStepMask mask y) ys

/-- Subset automaton acceptance predicate starting from singleton `{(a0, b0)}`. -/
def phiAccepts (a0 b0 : Bool) (ys : List Bool) : Bool :=
  phiRunMask (1 <<< pairBit a0 b0) ys != 0

private theorem phiStepMask_sound {mask : Nat} {a b c y : Bool}
    (hm : mask.testBit (pairBit a b) = true) (hy : y = xor a (b || c)) :
    (phiStepMask mask y).testBit (pairBit b c) = true := by
  subst hy
  have hb1 : Nat.testBit 2 1 = true := by decide
  have hb2 : Nat.testBit 4 2 = true := by decide
  have hb3 : Nat.testBit 8 3 = true := by decide
  cases a <;> cases b <;> cases c <;>
    (simp [pairBit] at hm; simp [phiStepMask, pairBit, hm, Nat.testBit_or, hb1, hb2, hb3])

private theorem phiRunMask_sound :
    ∀ (L : Nat) (w : Nat → Bool) (mask : Nat),
      mask.testBit (pairBit (w 0) (w 1)) = true →
      (phiRunMask mask (List.ofFn (fun q : Fin L => xor (w q.val) (w (q.val + 1) || w (q.val + 2))))).testBit
        (pairBit (w L) (w (L + 1))) = true
  | 0, w, mask, hm => by simpa [phiRunMask] using hm
  | L + 1, w, mask, hm => by
    rw [List.ofFn_succ, phiRunMask]
    have hstep := phiStepMask_sound (a := w 0) (b := w 1) (c := w 2) hm rfl
    have ih := phiRunMask_sound L (fun s => w (s + 1)) (phiStepMask mask (xor (w 0) (w 1 || w 2))) hstep
    have hlist :
        List.ofFn (fun q : Fin L => xor (w (q.val + 1)) (w (q.val + 1 + 1) || w (q.val + 2 + 1))) =
        List.ofFn (fun i : Fin L => xor (w i.succ.val) (w (i.succ.val + 1) || w (i.succ.val + 2))) := by
      congr 1
    rw [← hlist]
    exact ih

private theorem recurs_one_neg_phiAccepts_prefix (m : Nat) (_hm : 2 ≤ m) (x : Int → Bool)
    (hx : Recurs 1 (-(m : Int)) x) (L : Nat) :
    phiAccepts (x ((m : Int) - 1)) (x (m : Int)) (List.ofFn (fun q : Fin L => x (q.val : Int))) = true := by
  let w : Nat → Bool := fun s => x ((m : Int) - 1 + (s : Int))
  have hlist : List.ofFn (fun q : Fin L => x (q.val : Int)) =
      List.ofFn (fun q : Fin L => xor (w q.val) (w (q.val + 1) || w (q.val + 2))) := by
    congr 1
    funext q
    have hstep := (recurs_one_neg_step m x).1 hx (q.val : Int)
    simp only [w]
    rw [hstep]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1; omega
      · congr 1; omega
  have hinit : (1 <<< pairBit (w 0) (w 1)).testBit (pairBit (w 0) (w 1)) = true := by
    simp [Nat.testBit_shiftLeft]
  have hrun := phiRunMask_sound L w (1 <<< pairBit (w 0) (w 1)) hinit
  have hne : phiRunMask (1 <<< pairBit (w 0) (w 1))
      (List.ofFn (fun q : Fin L => xor (w q.val) (w (q.val + 1) || w (q.val + 2)))) ≠ 0 := by
    intro h0
    rw [h0] at hrun
    simp at hrun
  unfold phiAccepts
  have hw0 : w 0 = x ((m : Int) - 1) := by simp [w]
  have hw1 : w 1 = x (m : Int) := by
    simp only [w]
    congr 1
    omega
  rw [← hw0, ← hw1, hlist]
  exact bne_iff_ne.mpr hne

/-- Universal subset-automaton acceptance (`∀ m ≥ 2`): every configuration with `Recurs 1 (-m) x`
is accepted by the four-state subset automaton started at `(x (m - 1), x m)` on output bits
`x 0, …, x (m - 2)`. -/
theorem recurs_one_neg_phiAccepts (m : Nat) (hm : 2 ≤ m) (x : Int → Bool)
    (hx : Recurs 1 (-(m : Int)) x) :
    phiAccepts (x ((m : Int) - 1)) (x (m : Int))
      (List.ofFn (fun q : Fin (m - 1) => x (q.val : Int))) = true :=
  recurs_one_neg_phiAccepts_prefix m hm x hx (m - 1)

/-! ### Section 3: Exact whole-word subset-automaton count and universal upper bounds -/

/-- Exact number of words of length `n` over `Bool` accepted by `phiRunMask` starting from `mask`. -/
def accCount (mask : Nat) : Nat → Nat
  | 0 => if mask != 0 then 1 else 0
  | n + 1 => accCount (phiStepMask mask false) n + accCount (phiStepMask mask true) n

/-- Total number of `(start_pair, word_of_length_n)` pairs accepted by the four-state subset
automaton `phi`. -/
def phiAcceptedCount (n : Nat) : Nat :=
  accCount 1 n + accCount 2 n + accCount 4 n + accCount 8 n

/-- Excess `phiAcceptedCount n - 2^n` over `2^n` for words of length `n`. Has initial values
`3, 4, 6, 10` (`n = 0, 1, 2, 3`), satisfies the third-order recurrence
`phiExcess (n + 3) + 2 = phiExcess (n + 2) + 2 * phiExcess n`, and therefore satisfies the
homogeneous fourth-order recurrence
`phiExcess (n + 4) + phiExcess (n + 2) + 2 * phiExcess n = 2 * phiExcess (n + 3) + 2 * phiExcess (n + 1)`. -/
def phiExcess : Nat → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | n + 3 => phiExcess (n + 2) + 2 * phiExcess n - 2

private theorem phiExcess_ge_three : ∀ n : Nat, 3 ≤ phiExcess n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have h0 := phiExcess_ge_three n
    have h2 := phiExcess_ge_three (n + 2)
    simp only [phiExcess]
    omega

private theorem phiExcess_rec3 (n : Nat) :
    phiExcess (n + 3) + 2 = phiExcess (n + 2) + 2 * phiExcess n := by
  have h0 := phiExcess_ge_three n
  have h2 := phiExcess_ge_three (n + 2)
  simp only [phiExcess]
  omega

/-- Fourth-order homogeneous linear recurrence for `phiExcess`:
`phiExcess (n + 4) + phiExcess (n + 2) + 2 * phiExcess n = 2 * phiExcess (n + 3) + 2 * phiExcess (n + 1)`. -/
theorem phiExcess_rec4 (n : Nat) :
    phiExcess (n + 4) + phiExcess (n + 2) + 2 * phiExcess n =
      2 * phiExcess (n + 3) + 2 * phiExcess (n + 1) := by
  have h0 := phiExcess_rec3 n
  have h1 : phiExcess (n + 4) + 2 = phiExcess (n + 3) + 2 * phiExcess (n + 1) := by
    simpa [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega] using
      phiExcess_rec3 (n + 1)
  omega

private theorem phiStepMask_0_false : phiStepMask 0 false = 0 := by decide
private theorem phiStepMask_0_true : phiStepMask 0 true = 0 := by decide
private theorem phiStepMask_1_false : phiStepMask 1 false = 1 := by decide
private theorem phiStepMask_1_true : phiStepMask 1 true = 2 := by decide
private theorem phiStepMask_2_false : phiStepMask 2 false = 0 := by decide
private theorem phiStepMask_2_true : phiStepMask 2 true = 12 := by decide
private theorem phiStepMask_3_false : phiStepMask 3 false = 1 := by decide
private theorem phiStepMask_3_true : phiStepMask 3 true = 14 := by decide
private theorem phiStepMask_4_false : phiStepMask 4 false = 2 := by decide
private theorem phiStepMask_4_true : phiStepMask 4 true = 1 := by decide
private theorem phiStepMask_8_false : phiStepMask 8 false = 12 := by decide
private theorem phiStepMask_8_true : phiStepMask 8 true = 0 := by decide
private theorem phiStepMask_12_false : phiStepMask 12 false = 14 := by decide
private theorem phiStepMask_12_true : phiStepMask 12 true = 1 := by decide
private theorem phiStepMask_13_false : phiStepMask 13 false = 15 := by decide
private theorem phiStepMask_13_true : phiStepMask 13 true = 3 := by decide
private theorem phiStepMask_14_false : phiStepMask 14 false = 14 := by decide
private theorem phiStepMask_14_true : phiStepMask 14 true = 13 := by decide
private theorem phiStepMask_15_false : phiStepMask 15 false = 15 := by decide
private theorem phiStepMask_15_true : phiStepMask 15 true = 15 := by decide

private theorem accCount_zero : ∀ n : Nat, accCount 0 n = 0
  | 0 => by decide
  | n + 1 => by
    simp only [accCount, phiStepMask_0_false, phiStepMask_0_true, accCount_zero n]

private theorem accCount_fifteen : ∀ n : Nat, accCount 15 n = 2 ^ n
  | 0 => by decide
  | n + 1 => by
    simp only [accCount, phiStepMask_15_false, phiStepMask_15_true, accCount_fifteen n,
      Nat.pow_succ]
    omega

private theorem accCount_four_eq (n : Nat) : accCount 4 n = accCount 1 n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [accCount, phiStepMask_4_false, phiStepMask_4_true, phiStepMask_1_false,
      phiStepMask_1_true]
    omega

private theorem accCount_eight_eq (n : Nat) : accCount 8 n = accCount 2 n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [accCount, phiStepMask_8_false, phiStepMask_8_true, phiStepMask_2_false,
      phiStepMask_2_true]
    omega

private theorem accCount_twelve_eq (n : Nat) : accCount 12 n = accCount 3 n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [accCount, phiStepMask_12_false, phiStepMask_12_true, phiStepMask_3_false,
      phiStepMask_3_true]
    omega

private theorem accCount_one_succ (n : Nat) :
    accCount 1 (n + 1) = accCount 1 n + accCount 2 n := by
  simp only [accCount, phiStepMask_1_false, phiStepMask_1_true]

private theorem accCount_two_succ (n : Nat) :
    accCount 2 (n + 1) = accCount 3 n := by
  simp only [accCount, phiStepMask_2_false, phiStepMask_2_true, accCount_zero, accCount_twelve_eq,
    Nat.zero_add]

private theorem accCount_three_succ (n : Nat) :
    accCount 3 (n + 1) = accCount 1 n + accCount 14 n := by
  simp only [accCount, phiStepMask_3_false, phiStepMask_3_true]

private theorem accCount_thirteen_succ (n : Nat) :
    accCount 13 (n + 1) = accCount 2 (n + 1) + 2 ^ n := by
  simp only [accCount, phiStepMask_13_false, phiStepMask_13_true, accCount_fifteen,
    phiStepMask_2_false, phiStepMask_2_true, accCount_zero, accCount_twelve_eq, Nat.zero_add]
  omega

private theorem accCount_fourteen_succ (n : Nat) :
    accCount 14 (n + 1) = accCount 14 n + accCount 13 n := by
  simp only [accCount, phiStepMask_14_false, phiStepMask_14_true]

private theorem accCount_fourteen_rel :
    ∀ n : Nat, accCount 14 (n + 1) + 1 = accCount 1 (n + 1) + 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := accCount_fourteen_rel n
    have h14 := accCount_fourteen_succ (n + 1)
    have h13 := accCount_thirteen_succ n
    have h1 := accCount_one_succ (n + 1)
    rw [Nat.pow_succ]
    omega

private theorem accCount_one_rec4 (n : Nat) :
    accCount 1 (n + 4) + 1 = accCount 1 (n + 3) + 2 * accCount 1 (n + 1) + 2 ^ n := by
  have h1 : accCount 1 (n + 4) = accCount 1 (n + 3) + accCount 2 (n + 3) :=
    accCount_one_succ (n + 3)
  have h2 : accCount 2 (n + 3) = accCount 3 (n + 2) := accCount_two_succ (n + 2)
  have h3 : accCount 3 (n + 2) = accCount 1 (n + 1) + accCount 14 (n + 1) :=
    accCount_three_succ (n + 1)
  have h14 := accCount_fourteen_rel n
  omega

private theorem phiAcceptedCount_eq_two_mul (n : Nat) :
    phiAcceptedCount n = 2 * accCount 1 (n + 1) := by
  unfold phiAcceptedCount
  rw [accCount_four_eq, accCount_eight_eq, accCount_one_succ]
  omega

private theorem phiAcceptedCount_rec3 (n : Nat) :
    phiAcceptedCount (n + 3) + 2 =
      phiAcceptedCount (n + 2) + 2 * phiAcceptedCount n + 2 ^ (n + 1) := by
  rw [phiAcceptedCount_eq_two_mul (n + 3), phiAcceptedCount_eq_two_mul (n + 2),
    phiAcceptedCount_eq_two_mul n, Nat.pow_succ]
  have h := accCount_one_rec4 n
  have h31 : n + 3 + 1 = n + 4 := by omega
  have h21 : n + 2 + 1 = n + 3 := by omega
  rw [h31, h21]
  omega

/-- Exact closed-form count of accepted `(start_pair, word_of_length_n)` pairs for the four-state
subset automaton `phi`: `phiAcceptedCount n = 2^n + phiExcess n` for every `n : Nat`. -/
theorem phiAccepted_count_eq : ∀ n : Nat, phiAcceptedCount n = 2 ^ n + phiExcess n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have hA := phiAcceptedCount_rec3 n
    have hE := phiExcess_rec3 n
    have ih0 := phiAccepted_count_eq n
    have ih2 := phiAccepted_count_eq (n + 2)
    have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_succ, hp1]; omega
    have hp3 : 2 ^ (n + 3) = 8 * 2 ^ n := by rw [Nat.pow_succ, hp2]; omega
    omega

/-! #### Explicit lexicographic rank/unrank bijection for `phiAccepts` -/

private def phiRankMask (mask : Nat) : List Bool → Nat
  | [] => 0
  | false :: ys => phiRankMask (phiStepMask mask false) ys
  | true :: ys => accCount (phiStepMask mask false) ys.length + phiRankMask (phiStepMask mask true) ys

private def phiUnrankMask (mask : Nat) : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, r =>
    let c0 := accCount (phiStepMask mask false) n
    if r < c0 then
      false :: phiUnrankMask (phiStepMask mask false) n r
    else
      true :: phiUnrankMask (phiStepMask mask true) n (r - c0)

private theorem phiRankMask_lt :
    ∀ (ys : List Bool) (mask : Nat),
      (phiRunMask mask ys != 0) = true →
      phiRankMask mask ys < accCount mask ys.length
  | [], mask, h => by
    simp only [phiRunMask] at h
    simp [phiRankMask, accCount, h]
  | false :: ys, mask, h => by
    simp only [phiRunMask] at h
    have ih := phiRankMask_lt ys (phiStepMask mask false) h
    simp only [phiRankMask, List.length_cons, accCount]
    omega
  | true :: ys, mask, h => by
    simp only [phiRunMask] at h
    have ih := phiRankMask_lt ys (phiStepMask mask true) h
    simp only [phiRankMask, List.length_cons, accCount]
    omega

private theorem phiUnrankMask_phiRankMask :
    ∀ (ys : List Bool) (mask : Nat),
      (phiRunMask mask ys != 0) = true →
      phiUnrankMask mask ys.length (phiRankMask mask ys) = ys
  | [], _, _ => rfl
  | false :: ys, mask, h => by
    simp only [phiRunMask] at h
    have hlt := phiRankMask_lt ys (phiStepMask mask false) h
    simp only [phiRankMask, List.length_cons, phiUnrankMask, hlt, ite_true]
    rw [phiUnrankMask_phiRankMask ys (phiStepMask mask false) h]
  | true :: ys, mask, h => by
    simp only [phiRunMask] at h
    simp only [phiRankMask, List.length_cons, phiUnrankMask]
    have hge : ¬ (accCount (phiStepMask mask false) ys.length +
        phiRankMask (phiStepMask mask true) ys < accCount (phiStepMask mask false) ys.length) := by
      omega
    simp only [hge, ite_false, Nat.add_sub_cancel_left]
    rw [phiUnrankMask_phiRankMask ys (phiStepMask mask true) h]

private theorem phiRankMask_phiUnrankMask :
    ∀ (n : Nat) (mask r : Nat),
      r < accCount mask n →
      (phiUnrankMask mask n r).length = n ∧
      (phiRunMask mask (phiUnrankMask mask n r) != 0) = true ∧
      phiRankMask mask (phiUnrankMask mask n r) = r
  | 0, mask, r, hr => by
    simp only [accCount] at hr
    cases hm : (mask != 0) with
    | false => simp [hm] at hr
    | true =>
      simp only [hm, ite_true] at hr
      have hr0 : r = 0 := by omega
      subst hr0
      simp [phiUnrankMask, phiRunMask, phiRankMask, hm]
  | n + 1, mask, r, hr => by
    simp only [accCount] at hr
    simp only [phiUnrankMask]
    by_cases hlt : r < accCount (phiStepMask mask false) n
    · simp only [hlt, ite_true]
      obtain ⟨hlen, hacc, hrk⟩ := phiRankMask_phiUnrankMask n (phiStepMask mask false) r hlt
      exact ⟨by simp [hlen], by simpa [phiRunMask] using hacc, by simpa [phiRankMask] using hrk⟩
    · simp only [hlt, ite_false]
      have hsub : r - accCount (phiStepMask mask false) n < accCount (phiStepMask mask true) n := by
        omega
      obtain ⟨hlen, hacc, hrk⟩ :=
        phiRankMask_phiUnrankMask n (phiStepMask mask true) (r - accCount (phiStepMask mask false) n) hsub
      refine ⟨by simp [hlen], by simpa [phiRunMask] using hacc, ?_⟩
      simp only [phiRankMask, hlen, hrk]
      omega

private def phiRank (a0 b0 : Bool) (ys : List Bool) : Nat :=
  let n := ys.length
  match a0, b0 with
  | false, false => phiRankMask 1 ys
  | false, true  => accCount 1 n + phiRankMask 2 ys
  | true,  false => accCount 1 n + accCount 2 n + phiRankMask 4 ys
  | true,  true  => accCount 1 n + accCount 2 n + accCount 4 n + phiRankMask 8 ys

private def phiUnrank (n r : Nat) : Bool × Bool × List Bool :=
  let c1 := accCount 1 n
  let c2 := accCount 2 n
  let c4 := accCount 4 n
  if r < c1 then
    (false, false, phiUnrankMask 1 n r)
  else if r < c1 + c2 then
    (false, true, phiUnrankMask 2 n (r - c1))
  else if r < c1 + c2 + c4 then
    (true, false, phiUnrankMask 4 n (r - c1 - c2))
  else
    (true, true, phiUnrankMask 8 n (r - c1 - c2 - c4))

private theorem phiRank_lt (a0 b0 : Bool) (ys : List Bool) (h : phiAccepts a0 b0 ys = true) :
    phiRank a0 b0 ys < phiAcceptedCount ys.length := by
  unfold phiAccepts pairBit at h
  cases a0 <;> cases b0 <;> simp only [phiRank, phiAcceptedCount]
  · have h1 := phiRankMask_lt ys 1 (by simpa using h)
    omega
  · have h2 := phiRankMask_lt ys 2 (by simpa using h)
    omega
  · have h4 := phiRankMask_lt ys 4 (by simpa using h)
    omega
  · have h8 := phiRankMask_lt ys 8 (by simpa using h)
    omega

private theorem phiUnrank_phiRank (a0 b0 : Bool) (ys : List Bool) (h : phiAccepts a0 b0 ys = true) :
    phiUnrank ys.length (phiRank a0 b0 ys) = (a0, b0, ys) := by
  unfold phiAccepts pairBit at h
  unfold phiRank phiUnrank
  cases a0 <;> cases b0
  · have hlt := phiRankMask_lt ys 1 (by simpa using h)
    simp only [hlt, ite_true]
    rw [phiUnrankMask_phiRankMask ys 1 (by simpa using h)]
  · have hlt := phiRankMask_lt ys 2 (by simpa using h)
    have h1 : ¬ (accCount 1 ys.length + phiRankMask 2 ys < accCount 1 ys.length) := by omega
    have h2 : accCount 1 ys.length + phiRankMask 2 ys < accCount 1 ys.length + accCount 2 ys.length := by
      omega
    simp only [h1, h2, ite_false, ite_true, Nat.add_sub_cancel_left]
    rw [phiUnrankMask_phiRankMask ys 2 (by simpa using h)]
  · have hlt := phiRankMask_lt ys 4 (by simpa using h)
    have h1 : ¬ (accCount 1 ys.length + accCount 2 ys.length + phiRankMask 4 ys < accCount 1 ys.length) := by
      omega
    have h2 : ¬ (accCount 1 ys.length + accCount 2 ys.length + phiRankMask 4 ys <
        accCount 1 ys.length + accCount 2 ys.length) := by omega
    have h3 : accCount 1 ys.length + accCount 2 ys.length + phiRankMask 4 ys <
        accCount 1 ys.length + accCount 2 ys.length + accCount 4 ys.length := by omega
    have hsub : accCount 1 ys.length + accCount 2 ys.length + phiRankMask 4 ys -
        accCount 1 ys.length - accCount 2 ys.length = phiRankMask 4 ys := by omega
    simp only [h1, h2, h3, ite_false, ite_true, hsub]
    rw [phiUnrankMask_phiRankMask ys 4 (by simpa using h)]
  · have hlt := phiRankMask_lt ys 8 (by simpa using h)
    have h1 : ¬ (accCount 1 ys.length + accCount 2 ys.length + accCount 4 ys.length +
        phiRankMask 8 ys < accCount 1 ys.length) := by omega
    have h2 : ¬ (accCount 1 ys.length + accCount 2 ys.length + accCount 4 ys.length +
        phiRankMask 8 ys < accCount 1 ys.length + accCount 2 ys.length) := by omega
    have h3 : ¬ (accCount 1 ys.length + accCount 2 ys.length + accCount 4 ys.length +
        phiRankMask 8 ys < accCount 1 ys.length + accCount 2 ys.length + accCount 4 ys.length) := by
      omega
    have hsub : accCount 1 ys.length + accCount 2 ys.length + accCount 4 ys.length +
        phiRankMask 8 ys - accCount 1 ys.length - accCount 2 ys.length - accCount 4 ys.length =
        phiRankMask 8 ys := by omega
    simp only [h1, h2, h3, ite_false, hsub]
    rw [phiUnrankMask_phiRankMask ys 8 (by simpa using h)]

private theorem phiRank_phiUnrank (n r : Nat) (hr : r < phiAcceptedCount n) :
    let p := phiUnrank n r
    p.2.2.length = n ∧ phiAccepts p.1 p.2.1 p.2.2 = true ∧ phiRank p.1 p.2.1 p.2.2 = r := by
  unfold phiAcceptedCount at hr
  unfold phiUnrank
  by_cases h1 : r < accCount 1 n
  · simp only [h1, ite_true]
    obtain ⟨hlen, hacc, hrk⟩ := phiRankMask_phiUnrankMask n 1 r h1
    exact ⟨hlen, by simpa [phiAccepts, pairBit] using hacc, by simpa [phiRank] using hrk⟩
  · simp only [h1, ite_false]
    by_cases h2 : r < accCount 1 n + accCount 2 n
    · simp only [h2, ite_true]
      obtain ⟨hlen, hacc, hrk⟩ := phiRankMask_phiUnrankMask n 2 (r - accCount 1 n) (by omega)
      refine ⟨hlen, by simpa [phiAccepts, pairBit] using hacc, ?_⟩
      simp only [phiRank, hlen, hrk]
      omega
    · simp only [h2, ite_false]
      by_cases h3 : r < accCount 1 n + accCount 2 n + accCount 4 n
      · simp only [h3, ite_true]
        obtain ⟨hlen, hacc, hrk⟩ :=
          phiRankMask_phiUnrankMask n 4 (r - accCount 1 n - accCount 2 n) (by omega)
        refine ⟨hlen, by simpa [phiAccepts, pairBit] using hacc, ?_⟩
        simp only [phiRank, hlen, hrk]
        omega
      · simp only [h3, ite_false]
        obtain ⟨hlen, hacc, hrk⟩ :=
          phiRankMask_phiUnrankMask n 8 (r - accCount 1 n - accCount 2 n - accCount 4 n) (by omega)
        refine ⟨hlen, by simpa [phiAccepts, pairBit] using hacc, ?_⟩
        simp only [phiRank, hlen, hrk]
        omega

/-- Explicit two-sided bijection between the `(start_pair, word_of_length_n)` pairs accepted by
`phiAccepts` and `Fin (2^n + phiExcess n)` for every `n : Nat`. -/
theorem phiAccepted_card (n : Nat) :
    CardEq {p : Bool × Bool × (Fin n → Bool) // phiAccepts p.1 p.2.1 (List.ofFn p.2.2) = true}
      (2 ^ n + phiExcess n) := by
  rw [← phiAccepted_count_eq n]
  let toFin :
      {p : Bool × Bool × (Fin n → Bool) // phiAccepts p.1 p.2.1 (List.ofFn p.2.2) = true} →
      Fin (phiAcceptedCount n) := fun x =>
    ⟨phiRank x.1.1 x.1.2.1 (List.ofFn x.1.2.2), by
      have h := phiRank_lt x.1.1 x.1.2.1 (List.ofFn x.1.2.2) x.2
      simpa [List.length_ofFn] using h⟩
  let ofFin :
      Fin (phiAcceptedCount n) →
      {p : Bool × Bool × (Fin n → Bool) // phiAccepts p.1 p.2.1 (List.ofFn p.2.2) = true} := fun j =>
    let u := phiUnrank n j.val
    have hu := phiRank_phiUnrank n j.val j.isLt
    let w : Fin n → Bool := fun q => u.2.2[q.val]'(hu.1.symm ▸ q.isLt)
    have hofFn : List.ofFn w = u.2.2 := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hu.1.symm
      · intro i hi1 hi2
        simp [w]
    ⟨(u.1, u.2.1, w), by rw [hofFn]; exact hu.2.1⟩
  refine ⟨toFin, ofFin, ?_, ?_⟩
  · intro ⟨⟨a0, b0, w⟩, hw⟩
    apply Subtype.ext
    have hret := phiUnrank_phiRank a0 b0 (List.ofFn w) hw
    rw [List.length_ofFn] at hret
    simp only [toFin, ofFin]
    have ha : (phiUnrank n (phiRank a0 b0 (List.ofFn w))).1 = a0 := by rw [hret]
    have hb : (phiUnrank n (phiRank a0 b0 (List.ofFn w))).2.1 = b0 := by rw [hret]
    have hw' : (fun q : Fin n =>
        (phiUnrank n (phiRank a0 b0 (List.ofFn w))).2.2[q.val]'(by
          have := (phiRank_phiUnrank n (phiRank a0 b0 (List.ofFn w)) (by
            have h := phiRank_lt a0 b0 (List.ofFn w) hw; simpa [List.length_ofFn] using h)).1
          omega)) = w := by
      funext q
      have hlist : (phiUnrank n (phiRank a0 b0 (List.ofFn w))).2.2 = List.ofFn w := by rw [hret]
      simp [hlist]
    exact Prod.ext ha (Prod.ext hb hw')
  · intro j
    apply Fin.ext
    have hu := phiRank_phiUnrank n j.val j.isLt
    have hofFn : List.ofFn (fun q : Fin n => (phiUnrank n j.val).2.2[q.val]'(hu.1.symm ▸ q.isLt)) =
        (phiUnrank n j.val).2.2 := by
      apply List.ext_getElem
      · rw [List.length_ofFn]; exact hu.1.symm
      · intro i hi1 hi2
        simp
    show phiRank (phiUnrank n j.val).1 (phiUnrank n j.val).2.1
        (List.ofFn (fun q : Fin n => (phiUnrank n j.val).2.2[q.val]'(hu.1.symm ▸ q.isLt))) = j.val
    rw [hofFn]
    exact hu.2.2

/-- Universal exact whole-word subset-automaton upper bound (`∀ m ≥ 2`): there is an explicit
injection `{x // Recurs 1 (-m) x} → Fin (2^(m - 1) + phiExcess (m - 1))`. -/
theorem recurs_one_neg_injective_exact_bound (m : Nat) (hm : 2 ≤ m) :
    ∃ f : {x : Int → Bool // Recurs 1 (-(m : Int)) x} → Fin (2 ^ (m - 1) + phiExcess (m - 1)),
      Function.Injective f := by
  obtain ⟨toFin, ofFin, hleft, _⟩ := phiAccepted_card (m - 1)
  let embed : {x : Int → Bool // Recurs 1 (-(m : Int)) x} →
      {p : Bool × Bool × (Fin (m - 1) → Bool) // phiAccepts p.1 p.2.1 (List.ofFn p.2.2) = true} :=
    fun x =>
      ⟨(x.1 ((m : Int) - 1), x.1 (m : Int), fun q : Fin (m - 1) => x.1 (q.val : Int)),
        recurs_one_neg_phiAccepts m hm x.1 x.2⟩
  refine ⟨fun x => toFin (embed x), ?_⟩
  intro x y hxy
  have hem : embed x = embed y := by
    have h1 := congrArg ofFin hxy
    rwa [hleft (embed x), hleft (embed y)] at h1
  have hval : (embed x).1 = (embed y).1 := congrArg Subtype.val hem
  have ha : x.1 ((m : Int) - 1) = y.1 ((m : Int) - 1) := congrArg Prod.fst hval
  have hb : x.1 (m : Int) = y.1 (m : Int) := congrArg (fun p => p.2.1) hval
  have hw : (fun q : Fin (m - 1) => x.1 (q.val : Int)) =
      (fun q : Fin (m - 1) => y.1 (q.val : Int)) := congrArg (fun p => p.2.2) hval
  apply encodeWindow_zero_injective (by decide) (by omega)
  apply Nat.eq_of_testBit_eq
  intro q
  rw [encodeWindow_testBit, encodeWindow_testBit]
  by_cases hq : q < 1 + m
  · simp only [hq, dite_true, winAt, Int.zero_add]
    by_cases hqm1 : q < m - 1
    · exact congrFun hw ⟨q, hqm1⟩
    · by_cases hqm : q = m - 1
      · subst hqm
        simpa [show ((m - 1 : Nat) : Int) = (m : Int) - 1 by omega] using ha
      · have hqeq : q = m := by omega
        subst hqeq
        exact hb
  · simp [hq]

private theorem nodup_nat_lt_length_le :
    ∀ (B : Nat) (L : List Nat), L.Nodup → (∀ a ∈ L, a < B) → L.length ≤ B
  | 0, [], _, _ => Nat.le_refl 0
  | 0, a :: _, _, hlt => absurd (hlt a List.mem_cons_self) (by omega)
  | B + 1, L, hnd, hlt => by
    by_cases hmem : B ∈ L
    · let L' := L.erase B
      have hnd' : L'.Nodup := hnd.erase B
      have hnot : B ∉ L' := by
        intro h
        exact absurd h (List.Nodup.not_mem_erase hnd)
      have hlt' : ∀ a ∈ L', a < B := by
        intro a ha
        have haL : a ∈ L := List.mem_of_mem_erase ha
        have hltB : a < B + 1 := hlt a haL
        have hne : a ≠ B := fun heq => hnot (heq ▸ ha)
        omega
      have ih := nodup_nat_lt_length_le B L' hnd' hlt'
      have hlen : L'.length = L.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < L.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ a ∈ L, a < B := by
        intro a ha
        have hltB : a < B + 1 := hlt a ha
        have hne : a ≠ B := fun heq => hmem (heq ▸ ha)
        omega
      exact Nat.le_trans (nodup_nat_lt_length_le B L hnd hlt') (Nat.le_succ B)

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) : ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hf hnd'⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hnot (hf b a hfb ▸ hb)

private theorem nodup_attach {α : Type} : ∀ {L : List α}, L.Nodup → L.attach.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.attach_cons]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨b, hb⟩, _, hEq⟩
      have hba : b = a := congrArg Subtype.val hEq
      exact hnot (hba ▸ hb)
    · exact nodup_map_of_inj (f := fun x : {y // y ∈ rest} => (⟨x.1, List.mem_cons_of_mem a x.2⟩ : {y // y ∈ a :: rest}))
        (fun x y h => Subtype.ext (congrArg (fun z : {y // y ∈ a :: rest} => z.val) h)) (nodup_attach hnd')

/-- `List.Nodup` cardinality form of the universal subset-automaton upper bound (`∀ m ≥ 2`):
every duplicate-free list of configurations satisfying `Recurs 1 (-m)` has length at most
`2^(m - 1) + phiExcess (m - 1)`. -/
theorem recurs_one_neg_exact_bound_nodup (m : Nat) (hm : 2 ≤ m) (L : List (Int → Bool))
    (hnd : L.Nodup) (hmem : ∀ x ∈ L, Recurs 1 (-(m : Int)) x) :
    L.length ≤ 2 ^ (m - 1) + phiExcess (m - 1) := by
  obtain ⟨f, hf⟩ := recurs_one_neg_injective_exact_bound m hm
  let g : {x : Int → Bool // x ∈ L} → Nat := fun x => (f ⟨x.1, hmem x.1 x.2⟩).val
  let M : List Nat := L.attach.map g
  have hMlen : M.length = L.length := by simp [M]
  have hMlt : ∀ a ∈ M, a < 2 ^ (m - 1) + phiExcess (m - 1) := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
    exact (f ⟨x.1, hmem x.1 x.2⟩).isLt
  have hMnd : M.Nodup :=
    nodup_map_of_inj (fun a b hab => by
      have hf_eq : f ⟨a.1, hmem a.1 a.2⟩ = f ⟨b.1, hmem b.1 b.2⟩ := Fin.ext hab
      have hsub : (⟨a.1, hmem a.1 a.2⟩ : {z : Int → Bool // Recurs 1 (-(m : Int)) z}) =
          ⟨b.1, hmem b.1 b.2⟩ := hf hf_eq
      exact Subtype.ext (congrArg (fun z : {z : Int → Bool // Recurs 1 (-(m : Int)) z} => z.val) hsub)) (nodup_attach hnd)
  rw [← hMlen]
  exact nodup_nat_lt_length_le _ M hMnd hMlt

private theorem phiExcess_le_two_pow : ∀ n : Nat, 4 ≤ n → phiExcess n ≤ 2 ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, hn => by omega
  | 3, hn => by omega
  | 4, _ => by decide
  | 5, _ => by decide
  | 6, _ => by decide
  | n + 7, _ => by
    have hrec : phiExcess (n + 7) + 2 = phiExcess (n + 6) + 2 * phiExcess (n + 4) := by
      simpa [show n + 4 + 3 = n + 7 by omega, show n + 4 + 2 = n + 6 by omega] using
        phiExcess_rec3 (n + 4)
    have ih0 := phiExcess_le_two_pow (n + 4) (by omega)
    have ih2 := phiExcess_le_two_pow (n + 6) (by omega)
    have hp1 : 2 ^ (n + 5) = 2 * 2 ^ (n + 4) := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (n + 6) = 4 * 2 ^ (n + 4) := by rw [Nat.pow_succ, hp1]; omega
    have hp3 : 2 ^ (n + 7) = 8 * 2 ^ (n + 4) := by rw [Nat.pow_succ, hp2]; omega
    omega

private theorem recurs_one_neg_injective_of_card_le {m C B : Nat}
    (hC : CardEq {x : Int → Bool // Recurs 1 (-(m : Int)) x} C) (hCB : C ≤ B) :
    ∃ f : {x : Int → Bool // Recurs 1 (-(m : Int)) x} → Fin B, Function.Injective f := by
  obtain ⟨toFin, ofFin, hleft, _⟩ := hC
  refine ⟨fun x => ⟨(toFin x).val, Nat.lt_of_lt_of_le (toFin x).isLt hCB⟩, ?_⟩
  intro a b hab
  have h1 : toFin a = toFin b := Fin.ext (congrArg (fun z : Fin B => z.val) hab)
  have h2 := congrArg ofFin h1
  rwa [hleft a, hleft b] at h2

private theorem recurs_one_neg_two_card :
    CardEq {x : Int → Bool // Recurs 1 (-2) x} 3 := by
  let c := buildCycleCert 8 (leftStepCode 1 2)
  have hok : checkCycleCert 8 (leftStepCode 1 2) c.1 c.2.1 c.2.2 = true := by decide
  have hcnt : countTrue c.1 8 = 3 := by decide
  simpa [hcnt] using recurs_neg_bijection_of_cert 1 2 (by decide) (by decide) c.1 c.2.1 c.2.2 hok

private theorem recurs_one_neg_three_card :
    CardEq {x : Int → Bool // Recurs 1 (-3) x} 6 := by
  let c := buildCycleCert 16 (leftStepCode 1 3)
  have hok : checkCycleCert 16 (leftStepCode 1 3) c.1 c.2.1 c.2.2 = true := by decide
  have hcnt : countTrue c.1 16 = 6 := by decide
  simpa [hcnt] using recurs_neg_bijection_of_cert 1 3 (by decide) (by decide) c.1 c.2.1 c.2.2 hok

private theorem recurs_one_neg_four_card :
    CardEq {x : Int → Bool // Recurs 1 (-4) x} 3 := by
  let c := buildCycleCert 32 (leftStepCode 1 4)
  have hok : checkCycleCert 32 (leftStepCode 1 4) c.1 c.2.1 c.2.2 = true := by decide +kernel
  have hcnt : countTrue c.1 32 = 3 := by decide +kernel
  simpa [hcnt] using recurs_neg_bijection_of_cert 1 4 (by decide) (by decide) c.1 c.2.1 c.2.2 hok

/-- Universal half-bound (`∀ m ≥ 2`): there is an explicit injection
`{x // Recurs 1 (-m) x} → Fin (2^m)`, cutting `Rule30SuperluminalWaves.window_injective`'s
`2^(m + 1)` bound in half for every `m ≥ 2`. -/
theorem recurs_one_neg_injective_two_pow (m : Nat) (hm : 2 ≤ m) :
    ∃ f : {x : Int → Bool // Recurs 1 (-(m : Int)) x} → Fin (2 ^ m), Function.Injective f := by
  by_cases hm2 : m = 2
  · subst hm2; exact recurs_one_neg_injective_of_card_le recurs_one_neg_two_card (by decide)
  by_cases hm3 : m = 3
  · subst hm3; exact recurs_one_neg_injective_of_card_le recurs_one_neg_three_card (by decide)
  by_cases hm4 : m = 4
  · subst hm4; exact recurs_one_neg_injective_of_card_le recurs_one_neg_four_card (by decide)
  obtain ⟨f, hf⟩ := recurs_one_neg_injective_exact_bound m hm
  have hle : 2 ^ (m - 1) + phiExcess (m - 1) ≤ 2 ^ m := by
    have hE := phiExcess_le_two_pow (m - 1) (by omega)
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv => lhs; rw [hm1]
      rw [Nat.pow_succ]
      omega
    omega
  refine ⟨fun x => ⟨(f x).val, Nat.lt_of_lt_of_le (f x).isLt hle⟩, ?_⟩
  intro a b hab
  exact hf (Fin.ext (congrArg (fun z : Fin (2 ^ m) => z.val) hab))

/-! #### Companion comparison and exponential growth lemmas -/

/-- At `m = 9` (`n = 8`), the whole-word subset-automaton bound equals `380 = 95 * 2^(9 - 7)`. -/
theorem phiBound_nine_eq : 2 ^ 8 + phiExcess 8 = 380 := by decide

private theorem phiExcess_lt_31_mul : ∀ k : Nat, phiExcess (k + 9) < 31 * 2 ^ (k + 3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
    have hrec := phiExcess_rec3 (k + 9)
    have ih0 := phiExcess_lt_31_mul k
    have ih2 := phiExcess_lt_31_mul (k + 2)
    have h1 : k + 9 + 2 = k + 2 + 9 := by omega
    have h2 : k + 9 + 3 = k + 3 + 9 := by omega
    have h3 : k + 2 + 3 = k + 5 := by omega
    have h4 : k + 3 + 3 = k + 6 := by omega
    rw [h1, h2] at hrec
    rw [h3] at ih2
    rw [h4]
    have hp1 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by rw [Nat.pow_succ]; omega
    have hp2 : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by rw [Nat.pow_succ, hp1]; omega
    have hp3 : 2 ^ (k + 6) = 8 * 2 ^ (k + 3) := by rw [Nat.pow_succ, hp2]; omega
    omega

/-- For every `m ≥ 10`, the whole-word subset-automaton bound `2^(m - 1) + phiExcess (m - 1)` is
strictly smaller than the eight-step prefix bound `95 * 2^(m - 7)`. -/
theorem phiBound_lt_95 (m : Nat) (hm : 10 ≤ m) :
    2 ^ (m - 1) + phiExcess (m - 1) < 95 * 2 ^ (m - 7) := by
  have hm1 : m - 1 = (m - 10) + 9 := by omega
  have hm7 : m - 7 = (m - 10) + 3 := by omega
  rw [hm1, hm7]
  have hE := phiExcess_lt_31_mul (m - 10)
  have hpow : 2 ^ ((m - 10) + 9) = 64 * 2 ^ ((m - 10) + 3) := by
    have h6 : (m - 10) + 9 = ((m - 10) + 3) + 6 := by omega
    rw [h6, Nat.pow_add]
    have : 2 ^ 6 = 64 := by decide
    rw [this]
    omega
  omega

/-- Exponential growth bound for `phiExcess`: `10^n * phiExcess n ≤ 3 * 17^n` for every `n : Nat`
(bounding `phiExcess n` by `3 * (17 / 10) ^ n`). -/
theorem phiExcess_growth_bound : ∀ n : Nat, 10 ^ n * phiExcess n ≤ 3 * 17 ^ n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have hrec := phiExcess_rec3 n
    have ih0 := phiExcess_growth_bound n
    have ih2 := phiExcess_growth_bound (n + 2)
    have h10_3 : 10 ^ (n + 3) = 10 * 10 ^ (n + 2) := by rw [Nat.pow_succ]; omega
    have h10_3' : 10 ^ (n + 3) = 1000 * 10 ^ n := by
      have : n + 3 = n + 3 := rfl
      rw [Nat.pow_add]
      have : 10 ^ 3 = 1000 := by decide
      rw [this]
      omega
    have h17_2 : 17 ^ (n + 2) = 289 * 17 ^ n := by
      rw [Nat.pow_add]
      have : 17 ^ 2 = 289 := by decide
      rw [this]
      omega
    have h17_3 : 17 ^ (n + 3) = 4913 * 17 ^ n := by
      rw [Nat.pow_add]
      have : 17 ^ 3 = 4913 := by decide
      rw [this]
      omega
    have hstep : 10 ^ (n + 3) * phiExcess (n + 3) ≤
        10 ^ (n + 3) * (phiExcess (n + 2) + 2 * phiExcess n) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsplit : 10 ^ (n + 3) * (phiExcess (n + 2) + 2 * phiExcess n) =
        10 * (10 ^ (n + 2) * phiExcess (n + 2)) + 2000 * (10 ^ n * phiExcess n) := by
      rw [Nat.mul_add]
      have hA : 10 ^ (n + 3) * phiExcess (n + 2) = 10 * (10 ^ (n + 2) * phiExcess (n + 2)) := by
        rw [h10_3, Nat.mul_assoc]
      have hB : 10 ^ (n + 3) * (2 * phiExcess n) = 2000 * (10 ^ n * phiExcess n) := by
        calc 10 ^ (n + 3) * (2 * phiExcess n)
            = (1000 * 10 ^ n) * (2 * phiExcess n) := by rw [h10_3']
          _ = 1000 * (10 ^ n * (2 * phiExcess n)) := by rw [Nat.mul_assoc]
          _ = 1000 * (2 * (10 ^ n * phiExcess n)) := by rw [Nat.mul_left_comm (10 ^ n) 2 (phiExcess n)]
          _ = (1000 * 2) * (10 ^ n * phiExcess n) := by rw [← Nat.mul_assoc]
          _ = 2000 * (10 ^ n * phiExcess n) := rfl
      rw [hA, hB]
    have hbound : 10 * (10 ^ (n + 2) * phiExcess (n + 2)) + 2000 * (10 ^ n * phiExcess n) ≤
        10 * (3 * 17 ^ (n + 2)) + 2000 * (3 * 17 ^ n) :=
      Nat.add_le_add (Nat.mul_le_mul_left 10 ih2) (Nat.mul_le_mul_left 2000 ih0)
    have hfin : 10 * (3 * 17 ^ (n + 2)) + 2000 * (3 * 17 ^ n) ≤ 3 * 17 ^ (n + 3) := by
      rw [h17_2, h17_3]
      omega
    exact Nat.le_trans hstep (Nat.le_trans (Nat.le_of_eq hsplit) (Nat.le_trans hbound hfin))

end Rule30RightSuperluminalCountsAndBounds
end Ruliology.CellularAutomata
