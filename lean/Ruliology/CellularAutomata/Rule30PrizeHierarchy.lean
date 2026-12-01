module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds

/-!
# Bitwise RAM row encoding, periodic discrepancy collapse, 2-automatic compiler, and Thue-Morse separation

`Rule30Prize` states Prize Problems 1 (`¬ EventuallyPeriodic center`) and 2 (`o(n)` integer
discrepancy of `center`), while `Rule30Problem3` and `Rule30Problem3Bounds` formalize Prize Problem 3
on a deterministic one-tape LSB-first Turing machine (`Problem3`, `Problem3Verbal`, `Problem3Robust`)
and prove `Problem3 → Problem3Verbal → Problem3Robust → Problem1`. This module develops four
unconditional structural links across those definitions in core Lean:

* `ramRow_testBit_eq_cell`, `center_eq_ramCenter`, `ramRow_edges_and_bound`: formalizes the full-cone
  bitwise operator `ramStep x = x ^^^ ((x <<< 1) ||| (x <<< 2))` noted in `Rule30Problem3`, proving
  that bit `i` of `ramRow t` equals `cell t (t - i)` across the entire space-time cone, bit `n` of
  `ramRow n` equals `center n`, and `ramRow t` has exact bit-envelope `[0, 2 * t]` with `1`s at both
  frontier bits `0` and `2 * t`.
* `eventuallyPeriodic_discrepancy_dichotomy`, `problem1_and_problem2_iff`,
  `problem1_of_problem2_and_unboundedDiscrepancy`: for every eventually periodic sequence, the
  integer discrepancy `|2 · countOnes f n − n|` is either bounded (`O(1)`, when `2 · B_P = P`) or
  grows linearly (`Θ(n)`, refuting `HalfDensity`), yielding the closed equivalence
  `(Problem1 ∧ Problem2) ↔ (Problem2 ∧ ¬ BalancedPeriodic center)`.
* `computes_dfaMachine`, `not_isTwoAutomatic_of_hardRobust`,
  `not_isTwoAutomatic_center_of_problem3Robust`: compiles any LSB-first finite 2-automaton `A` into a
  `0`-extra-symbol `Rule30Problem3.Machine` halting in exact time `bitLen n + 1`, strengthening
  `Problem3Robust → Problem1` to `Problem3Robust → ¬ IsTwoAutomatic center`.
* `computes_thueMorse_log`, `thueMorse_halfDensity`, `thueMorse_aperiodic`,
  `exists_aperiodic_halfDensity_not_hardRobust`: proves that the Thue-Morse sequence is aperiodic
  (`¬ EventuallyPeriodic`), satisfies `HalfDensity` with discrepancy at most `1`, yet is computed in
  `bitLen n + 1` steps on `Rule30Problem3.Machine`, showing that aperiodicity and `1/2`-density do
  not by themselves force `HardRobust`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PrizeHierarchy

open Rule30Jen
open Rule30Prize
open Rule30Problem3
open Rule30Problem3Bounds

/-! ### 1. Exact full-cone bitwise RAM encoding and bit-envelope -/

/-- One step of the full-cone integer Rule 30 operator `x XOR (2x OR 4x)`. -/
def ramStep (x : Nat) : Nat :=
  x ^^^ ((x <<< 1) ||| (x <<< 2))

/-- Packed full-cone Rule 30 row at step `t` starting from `1` at `t = 0`. -/
def ramRow : Nat → Nat
  | 0 => 1
  | t + 1 => ramStep (ramRow t)

/-- Bitwise center-column readout: bit `n` of `ramRow n`. -/
def ramCenter (n : Nat) : Bool :=
  (ramRow n).testBit n

private theorem cell_eq_false_of_gt : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => by simp [cell]; omega
  | t + 1, p, h => by
      show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
      rw [cell_eq_false_of_gt t (p - 1) (by omega),
          cell_eq_false_of_gt t p (by omega),
          cell_eq_false_of_gt t (p + 1) (by omega)]
      rfl

private theorem cell_right_edge : ∀ t : Nat, cell t (t : Int) = true
  | 0 => rfl
  | t + 1 => by
      show rule (cell t (((t + 1 : Nat) : Int) - 1)) (cell t ((t + 1 : Nat) : Int))
        (cell t (((t + 1 : Nat) : Int) + 1)) = true
      rw [congrArg (cell t) (show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega),
          cell_right_edge t,
          cell_eq_false_of_gt t ((t + 1 : Nat) : Int) (by omega),
          cell_eq_false_of_gt t (((t + 1 : Nat) : Int) + 1) (by omega)]
      rfl

private theorem testBit_shiftLeft_one_zero (x : Nat) : (x <<< 1).testBit 0 = false := by
  simp

private theorem testBit_shiftLeft_one_succ (x i : Nat) : (x <<< 1).testBit (i + 1) = x.testBit i := by
  simp [Nat.testBit_shiftLeft]

private theorem shiftLeft_two_eq (x : Nat) : x <<< 2 = (x <<< 1) <<< 1 := by
  simp [Nat.shiftLeft_eq, Nat.mul_assoc]

private theorem one_testBit_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false := by
  apply Nat.testBit_lt_two_pow
  have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Bit `i` of `ramRow t` equals `cell t (t - i)` at every time `t` and bit index `i`. -/
theorem ramRow_testBit_eq_cell : ∀ (t i : Nat),
    (ramRow t).testBit i = cell t ((t : Int) - (i : Int))
  | 0, 0 => by decide
  | 0, m + 1 => by
      rw [ramRow, one_testBit_succ m]
      unfold cell
      exact (decide_eq_false (by omega)).symm
  | t + 1, i => by
      rw [ramRow, ramStep, Nat.testBit_xor, Nat.testBit_or, shiftLeft_two_eq]
      show xor ((ramRow t).testBit i)
        (((ramRow t <<< 1).testBit i) || (((ramRow t <<< 1) <<< 1).testBit i)) =
        xor (cell t ((((t + 1 : Nat) : Int) - (i : Int)) - 1))
          (cell t (((t + 1 : Nat) : Int) - (i : Int)) ||
           cell t ((((t + 1 : Nat) : Int) - (i : Int)) + 1))
      have hleft : (ramRow t).testBit i = cell t ((((t + 1 : Nat) : Int) - (i : Int)) - 1) := by
        rw [ramRow_testBit_eq_cell t i]
        exact congrArg (cell t) (by omega)
      rw [hleft]
      cases i with
      | zero =>
          rw [testBit_shiftLeft_one_zero, testBit_shiftLeft_one_zero,
            cell_eq_false_of_gt t (((t + 1 : Nat) : Int) - ((0 : Nat) : Int)) (by omega),
            cell_eq_false_of_gt t ((((t + 1 : Nat) : Int) - ((0 : Nat) : Int)) + 1) (by omega)]
      | succ j =>
          cases j with
          | zero =>
              rw [testBit_shiftLeft_one_succ, testBit_shiftLeft_one_succ,
                testBit_shiftLeft_one_zero, ramRow_testBit_eq_cell t 0,
                congrArg (cell t) (show (t : Int) - ((0 : Nat) : Int) = ((t + 1 : Nat) : Int) - ((0 + 1 : Nat) : Int) by omega),
                cell_eq_false_of_gt t ((((t + 1 : Nat) : Int) - ((0 + 1 : Nat) : Int)) + 1) (by omega)]
          | succ m =>
              rw [testBit_shiftLeft_one_succ, testBit_shiftLeft_one_succ,
                testBit_shiftLeft_one_succ,
                ramRow_testBit_eq_cell t (m + 1), ramRow_testBit_eq_cell t m,
                congrArg (cell t) (show (t : Int) - ((m + 1 : Nat) : Int) = ((t + 1 : Nat) : Int) - ((m + 1 + 1 : Nat) : Int) by omega),
                congrArg (cell t) (show (t : Int) - (m : Int) = (((t + 1 : Nat) : Int) - ((m + 1 + 1 : Nat) : Int)) + 1 by omega)]

/-- Exact bitwise formula for the Rule 30 center column: `center n = (ramRow n).testBit n`. -/
theorem center_eq_ramCenter (n : Nat) : center n = ramCenter n := by
  unfold center ramCenter
  rw [ramRow_testBit_eq_cell n n]
  exact congrArg (cell n) (by omega)

/-- Exact `[0, 2 * t]` bit-envelope of `ramRow t`: both frontier bits `0` (right edge `+t`) and
`2 * t` (left edge `-t`) are `true`, and every bit strictly above `2 * t` is `false`. -/
theorem ramRow_edges_and_bound (t : Nat) :
    (ramRow t).testBit 0 = true ∧
    (ramRow t).testBit (2 * t) = true ∧
    ∀ i, 2 * t < i → (ramRow t).testBit i = false := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [ramRow_testBit_eq_cell t 0,
        congrArg (cell t) (show (t : Int) - ((0 : Nat) : Int) = (t : Int) by omega)]
    exact cell_right_edge t
  · rw [ramRow_testBit_eq_cell t (2 * t),
        congrArg (cell t) (show (t : Int) - ((2 * t : Nat) : Int) = -(t : Int) by omega)]
    exact cell_left_edge t
  · rw [ramRow_testBit_eq_cell t i]
    exact cell_eq_false_of_lt t ((t : Int) - (i : Int)) (by omega)

/-! ### 2. Discrepancy collapse on eventually periodic sequences and `Problem1`–`Problem2` identities -/

/-- Number of `true` values of `f` on `0, …, n - 1`. -/
def countOnes (f : Nat → Bool) (n : Nat) : Nat :=
  ((List.range n).filter f).length

/-- Integer discrepancy `|2 · countOnes f n − n|`. -/
def discrepancy (f : Nat → Bool) (n : Nat) : Nat :=
  (2 * (countOnes f n : Int) - (n : Int)).natAbs

/-- Density-`1/2` (`o(n)` discrepancy) predicate for an arbitrary Boolean sequence `f`. -/
def HalfDensity (f : Nat → Bool) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * discrepancy f n ≤ n

/-- Uniformly bounded (`O(1)`) discrepancy predicate. -/
def BoundedDiscrepancy (f : Nat → Bool) : Prop :=
  ∃ B : Nat, ∀ n : Nat, discrepancy f n ≤ B

/-- `f` is eventually periodic with an even-length balanced period (`2 · B_P = P`). -/
def BalancedPeriodic (f : Nat → Bool) : Prop :=
  ∃ T P : Nat, 0 < P ∧ (∀ t, T ≤ t → f (t + P) = f t) ∧
    2 * countOnes (fun j => f (T + j)) P = P

private theorem countOnes_zero (f : Nat → Bool) : countOnes f 0 = 0 := rfl

private theorem countOnes_succ (f : Nat → Bool) (n : Nat) :
    countOnes f (n + 1) = countOnes f n + (f n).toNat := by
  unfold countOnes
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [List.filter, h, Bool.toNat]

private theorem countOnes_le (f : Nat → Bool) : ∀ n, countOnes f n ≤ n
  | 0 => Nat.zero_le _
  | n + 1 => by
      rw [countOnes_succ]
      have ih := countOnes_le f n
      cases f n <;> simp [Bool.toNat] <;> omega

private theorem discrepancy_le (f : Nat → Bool) (n : Nat) : discrepancy f n ≤ n := by
  unfold discrepancy
  have hc := countOnes_le f n
  omega

theorem halfDensity_of_boundedDiscrepancy {f : Nat → Bool} (hb : BoundedDiscrepancy f) :
    HalfDensity f := by
  rcases hb with ⟨B, hB⟩
  intro k _
  refine ⟨k * B, fun n hn => ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left k (hB n)) hn

private theorem periodic_mul_shift {f : Nat → Bool} {T P : Nat}
    (hper : ∀ t, T ≤ t → f (t + P) = f t) :
    ∀ q t, T ≤ t → f (t + q * P) = f t
  | 0, t, _ => by simp
  | q + 1, t, ht => by
      rw [show t + (q + 1) * P = (t + q * P) + P by rw [Nat.succ_mul, Nat.add_assoc],
          hper (t + q * P) (by omega),
          periodic_mul_shift hper q t ht]

private theorem countOnes_add_shift {f : Nat → Bool} {T P : Nat}
    (hper : ∀ t, T ≤ t → f (t + P) = f t) (q : Nat) :
    ∀ r, countOnes f (T + q * P + r) = countOnes f (T + q * P) + countOnes (fun j => f (T + j)) r
  | 0 => by rw [Nat.add_zero, countOnes_zero, Nat.add_zero]
  | r + 1 => by
      rw [show T + q * P + (r + 1) = (T + q * P + r) + 1 by omega,
          countOnes_succ, countOnes_add_shift hper q r, countOnes_succ]
      have hf : f (T + q * P + r) = f (T + r) := by
        rw [show T + q * P + r = (T + r) + q * P by omega]
        exact periodic_mul_shift hper q (T + r) (by omega)
      rw [hf, Nat.add_assoc]

private theorem countOnes_mul_period {f : Nat → Bool} {T P : Nat}
    (hper : ∀ t, T ≤ t → f (t + P) = f t) :
    ∀ q, countOnes f (T + q * P) = countOnes f T + q * countOnes (fun j => f (T + j)) P
  | 0 => by simp
  | q + 1 => by
      rw [show T + (q + 1) * P = T + q * P + P by rw [Nat.succ_mul, Nat.add_assoc],
          countOnes_add_shift hper q P, countOnes_mul_period hper q,
          Nat.succ_mul, Nat.add_assoc]

private theorem boundedDiscrepancy_of_balanced {f : Nat → Bool} {T P : Nat}
    (hP : 0 < P) (hper : ∀ t, T ≤ t → f (t + P) = f t)
    (hbal : 2 * countOnes (fun j => f (T + j)) P = P) :
    BoundedDiscrepancy f := by
  refine ⟨T + P, fun n => ?_⟩
  by_cases hlt : n < T
  · have hd := discrepancy_le f n
    omega
  · obtain ⟨q, hq⟩ : ∃ q, q = (n - T) / P := ⟨(n - T) / P, rfl⟩
    obtain ⟨r, hr_def⟩ : ∃ r, r = (n - T) % P := ⟨(n - T) % P, rfl⟩
    have hr : r < P := by rw [hr_def]; exact Nat.mod_lt (n - T) hP
    have hdiv : n - T = r + q * P := by
      rw [hq, hr_def, Nat.mul_comm ((n - T) / P) P]
      exact (Nat.mod_add_div (n - T) P).symm
    obtain ⟨M, hM⟩ : ∃ M, M = q * P := ⟨q * P, rfl⟩
    have hn_eq : n = T + M + r := by omega
    have h2c : 2 * countOnes f n =
        2 * countOnes f T + M + 2 * countOnes (fun j => f (T + j)) r := by
      rw [hn_eq, hM, countOnes_add_shift hper q r, countOnes_mul_period hper q,
          Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 2 q _, Nat.mul_comm 2 q,
          Nat.mul_assoc q 2 _, hbal]
    unfold discrepancy
    have hcast : 2 * (countOnes f n : Int) = ((2 * countOnes f n : Nat) : Int) := by omega
    rw [hcast, h2c, hn_eq]
    have hcT := countOnes_le f T
    have hcr := countOnes_le (fun j => f (T + j)) r
    generalize countOnes f T = cT at hcT ⊢
    generalize countOnes (fun j => f (T + j)) r = cr at hcr ⊢
    omega

/-- On any eventually periodic sequence `f`, `HalfDensity f` (`o(n)` discrepancy) is equivalent to
`BoundedDiscrepancy f` (`O(1)` discrepancy) and to `BalancedPeriodic f`. -/
theorem eventuallyPeriodic_discrepancy_dichotomy {f : Nat → Bool} (hep : EventuallyPeriodic f) :
    (HalfDensity f ↔ BoundedDiscrepancy f) ∧
    (HalfDensity f ↔ BalancedPeriodic f) := by
  rcases hep with ⟨T, P, hP, hper⟩
  obtain ⟨bp, hbp_def⟩ : ∃ bp, bp = countOnes (fun j => f (T + j)) P := ⟨_, rfl⟩
  by_cases hbal : 2 * bp = P
  · have hbal' : 2 * countOnes (fun j => f (T + j)) P = P := by rwa [← hbp_def]
    have hbnd : BoundedDiscrepancy f := boundedDiscrepancy_of_balanced hP hper hbal'
    have hhd : HalfDensity f := halfDensity_of_boundedDiscrepancy hbnd
    have hbp : BalancedPeriodic f := ⟨T, P, hP, hper, hbal'⟩
    exact ⟨⟨fun _ => hbnd, fun _ => hhd⟩, ⟨fun _ => hbp, fun _ => hhd⟩⟩
  · have hnot_hd : ¬ HalfDensity f := by
      intro hhd
      obtain ⟨N, hN⟩ := hhd (P + 1) (by omega)
      obtain ⟨B, hB⟩ : ∃ B, B = P * T := ⟨P * T, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = N + B + 2 * T + 1 := ⟨N + B + 2 * T + 1, rfl⟩
      obtain ⟨M, hM⟩ : ∃ M, M = q * P := ⟨q * P, rfl⟩
      have hq_le_M : q ≤ M := by
        rw [hM]; simpa using Nat.mul_le_mul_left q hP
      have hnN : N ≤ T + M := by omega
      obtain ⟨qbp, hqbp⟩ : ∃ qbp, qbp = q * bp := ⟨q * bp, rfl⟩
      obtain ⟨cn, hcn⟩ : ∃ cn, cn = countOnes f (T + M) := ⟨countOnes f (T + M), rfl⟩
      have hc_n : cn = countOnes f T + qbp := by
        rw [hcn, hM, countOnes_mul_period hper q, ← hbp_def, ← hqbp]
      have hcT : countOnes f T ≤ T := countOnes_le f T
      obtain ⟨disc, hdisc⟩ : ∃ disc, disc = discrepancy f (T + M) := ⟨discrepancy f (T + M), rfl⟩
      have hdisc_val : disc = (2 * (cn : Int) - ((T + M : Nat) : Int)).natAbs := by
        rw [hdisc]; unfold discrepancy; rw [← hcn]
      have hq_disc : q - T ≤ disc := by
        by_cases hgt : P < 2 * bp
        · have hle1 : q * (P + 1) ≤ q * (2 * bp) := Nat.mul_le_mul_left q (by omega)
          rw [Nat.mul_succ, ← hM, ← Nat.mul_assoc q 2 bp, Nat.mul_comm q 2,
              Nat.mul_assoc 2 q bp, ← hqbp] at hle1
          have hle2 : M + q ≤ 2 * cn := by omega
          rw [hdisc_val]
          omega
        · have hlt_bp : 2 * bp + 1 ≤ P := by omega
          have hle1 : q * (2 * bp + 1) ≤ q * P := Nat.mul_le_mul_left q hlt_bp
          rw [Nat.mul_succ, ← hM, ← Nat.mul_assoc q 2 bp, Nat.mul_comm q 2,
              Nat.mul_assoc 2 q bp, ← hqbp] at hle1
          have hle2 : 2 * cn + q ≤ 2 * T + M := by omega
          rw [hdisc_val]
          omega
      obtain ⟨qt, hqt⟩ : ∃ qt, qt = q - T := ⟨q - T, rfl⟩
      have hqt_val : qt = N + B + T + 1 := by omega
      have hq_split : q = qt + T := by omega
      obtain ⟨A, hA⟩ : ∃ A, A = P * qt := ⟨P * qt, rfl⟩
      have hlhs : (P + 1) * qt = A + qt := by rw [Nat.succ_mul, ← hA]
      have hrhs : M = A + B := by
        rw [hM, Nat.mul_comm q P, hq_split, Nat.mul_add, ← hA, ← hB]
      have hle_chain : (P + 1) * qt ≤ T + M := by
        have h1 : (P + 1) * qt ≤ (P + 1) * disc := by
          rw [hqt]; exact Nat.mul_le_mul_left (P + 1) hq_disc
        have h2 : (P + 1) * disc ≤ T + M := by
          rw [hdisc]; exact hN (T + M) hnN
        exact Nat.le_trans h1 h2
      rw [hlhs, hrhs] at hle_chain
      omega
    have hnot_bnd : ¬ BoundedDiscrepancy f := fun hb => hnot_hd (halfDensity_of_boundedDiscrepancy hb)
    have hnot_bp : ¬ BalancedPeriodic f := by
      rintro ⟨T', P', hP', hper', hbal'⟩
      exact hnot_bnd (boundedDiscrepancy_of_balanced hP' hper' hbal')
    exact ⟨⟨fun h => absurd h hnot_hd, fun h => absurd h hnot_bnd⟩,
           ⟨fun h => absurd h hnot_hd, fun h => absurd h hnot_bp⟩⟩

/-- Closed biconditional identity for `Problem1 ∧ Problem2`: once `Problem2` holds, `Problem1` is
equivalent to excluding balanced periodic tails (`¬ BalancedPeriodic center`). -/
theorem problem1_and_problem2_iff :
    (Problem1 ∧ Problem2) ↔ (Problem2 ∧ ¬ BalancedPeriodic center) := by
  constructor
  · rintro ⟨hp1, hp2⟩
    refine ⟨hp2, ?_⟩
    rintro ⟨T, P, hP, hper, _⟩
    exact hp1 ⟨T, P, hP, hper⟩
  · rintro ⟨hp2, hnbp⟩
    refine ⟨?_, hp2⟩
    intro hep
    exact hnbp ((eventuallyPeriodic_discrepancy_dichotomy hep).2.1 hp2)

/-- `Problem2` combined with unbounded integer discrepancy unconditionally implies `Problem1`. -/
theorem problem1_of_problem2_and_unboundedDiscrepancy
    (hp2 : Problem2) (hunb : ∀ B : Nat, ∃ n : Nat, B < discrepancy center n) :
    Problem1 := by
  intro hep
  have hbnd : BoundedDiscrepancy center :=
    (eventuallyPeriodic_discrepancy_dichotomy hep).1.1 hp2
  rcases hbnd with ⟨B, hB⟩
  rcases hunb B with ⟨n, hn⟩
  have hle := hB n
  omega

/-! ### 3. General LSB-first 2-automatic Turing compiler and strengthening of `Problem3Robust` -/

/-- Deterministic finite LSB-first 2-automaton with states `0, …, q` starting in state `0`. -/
structure TwoAutomaton where
  q : Nat
  step : Fin (q + 1) → Bool → Fin (q + 1)
  out : Fin (q + 1) → Bool

/-- State of `A` after reading the lowest `t` binary bits of `n` (`0` up to `t - 1`). -/
def TwoAutomaton.runBits (A : TwoAutomaton) (n : Nat) : Nat → Fin (A.q + 1)
  | 0 => ⟨0, Nat.succ_pos A.q⟩
  | t + 1 => A.step (A.runBits n t) (n.testBit t)

/-- Output of `A` on `n` upon reaching the first blank cell `bitLen n`. -/
def TwoAutomaton.eval (A : TwoAutomaton) (n : Nat) : Bool :=
  A.out (A.runBits n (bitLen n))

/-- `f` is 2-automatic if some finite LSB-first `TwoAutomaton` evaluates to `f` on every `n`. -/
def IsTwoAutomatic (f : Nat → Bool) : Prop :=
  ∃ A : TwoAutomaton, ∀ n, f n = A.eval n

/-- One-tape `Rule30Problem3.Machine` compiling `A` with `0` extra tape symbols. -/
def dfaMachine (A : TwoAutomaton) : Machine where
  q := A.q
  s := 0
  δ := fun p sym =>
    if sym.val == 0 then .inl (A.out p)
    else .inr (A.step p (sym.val == 2), sym, .right)

private theorem tape_self_write {α : Type} (τ : Int → α) (h : Int) :
    (fun i : Int => if i = h then τ h else τ i) = τ := by
  funext i
  by_cases hi : i = h
  · subst hi; simp
  · simp [hi]

private theorem dfaMachine_delta_active (A : TwoAutomaton) (p : Fin (A.q + 1)) (sym : Fin 3)
    (hz0 : (sym.val == 0) = false) :
    (dfaMachine A).δ p sym = .inr (A.step p (sym.val == 2), sym, .right) := by
  unfold dfaMachine
  dsimp only
  rw [hz0]
  rfl

private theorem dfaMachine_delta_halt (A : TwoAutomaton) (p : Fin (A.q + 1)) (sym : Fin 3)
    (hz0 : (sym.val == 0) = true) :
    (dfaMachine A).δ p sym = .inl (A.out p) := by
  unfold dfaMachine
  dsimp only
  rw [hz0]
  rfl

private theorem run_dfaMachine_active (A : TwoAutomaton) (n : Nat) :
    ∀ t, t ≤ bitLen n →
      (dfaMachine A).run n t =
        .inr ⟨A.runBits n t, (t : Int), ((dfaMachine A).init n).tape⟩
  | 0, _ => rfl
  | t + 1, ht => by
      have ih := run_dfaMachine_active A n t (by omega)
      simp only [Machine.run, ih]
      have hlt : t < bitLen n := by omega
      have hpow : 2 ^ t ≤ n := two_pow_le_of_lt_bitLen hlt
      have hz0 : ((((dfaMachine A).init n).tape (t : Int)).val == 0) = false := by
        rw [init_tape_val_eq_zero_iff_lt_two_pow (dfaMachine A) n t]
        exact decide_eq_false (by omega)
      have hz2 : ((((dfaMachine A).init n).tape (t : Int)).val == 2) = n.testBit t :=
        init_tape_val_eq_two_iff_testBit (dfaMachine A) n t
      have hδ := dfaMachine_delta_active A (A.runBits n t) (((dfaMachine A).init n).tape (t : Int)) hz0
      unfold Cfg.step
      dsimp only
      rw [hδ]
      dsimp only
      rw [hz2, tape_self_write]
      have hhead : Move.right.apply (t : Int) = ((t + 1 : Nat) : Int) := by
        simp [Move.apply]
      rw [hhead]
      rfl

/-- Every `TwoAutomaton A` is computed by `dfaMachine A` in exact logarithmic time `bitLen n + 1`. -/
theorem computes_dfaMachine (A : TwoAutomaton) :
    Computes (dfaMachine A) A.eval (fun n => bitLen n + 1) := by
  intro n
  have hact := run_dfaMachine_active A n (bitLen n) (Nat.le_refl _)
  simp only [Machine.run, hact]
  have hz0 : ((((dfaMachine A).init n).tape (bitLen n : Int)).val == 0) = true := by
    rw [init_tape_val_eq_zero_iff_lt_two_pow (dfaMachine A) n (bitLen n)]
    exact decide_eq_true (lt_two_pow_bitLen n)
  have hδ := dfaMachine_delta_halt A (A.runBits n (bitLen n)) (((dfaMachine A).init n).tape (bitLen n : Int)) hz0
  unfold Cfg.step
  dsimp only
  rw [hδ]
  rfl

/-- Abstract `Problem3Robust` super-`n^o(1)` complexity predicate for an arbitrary `f`. -/
def HardRobust (f : Nat → Bool) : Prop :=
  ¬ ∃ (M : Machine) (T : Nat → Nat), Computes M f T ∧ ∀ k, ∃ N, ∀ n, N ≤ n → T n ^ k ≤ n

/-- No sequence satisfying `HardRobust` can be 2-automatic. -/
theorem not_isTwoAutomatic_of_hardRobust {f : Nat → Bool} (h : HardRobust f) :
    ¬ IsTwoAutomatic f := by
  rintro ⟨A, hA⟩
  have hfeq : f = A.eval := funext hA
  rw [hfeq] at h
  exact h ⟨dfaMachine A, fun n => bitLen n + 1, computes_dfaMachine A, exists_bitLen_succ_pow_le⟩

/-- `Problem3Robust` implies the Rule 30 center column is not 2-automatic. -/
theorem not_isTwoAutomatic_center_of_problem3Robust (h : Problem3Robust) :
    ¬ IsTwoAutomatic center :=
  not_isTwoAutomatic_of_hardRobust h

/-! ### 4. Strict separation of `(Problem1, Problem2)` predicates from `Problem3Robust` via Thue-Morse -/

/-- Prefix XOR of the lowest `k` binary bits of `n`. -/
def parityBits (n : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (parityBits n k) (n.testBit k)

/-- The Thue-Morse sequence: parity of the binary `1`-bits of `n`. -/
def thueMorse (n : Nat) : Bool :=
  parityBits n (bitLen n)

/-- Explicit 2-state LSB-first automaton computing `thueMorse`. -/
def thueMorseDFA : TwoAutomaton where
  q := 1
  step := fun p b => if xor (p.val == 1) b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  out := fun p => p.val == 1

private theorem thueMorseDFA_step_val (p : Fin (thueMorseDFA.q + 1)) (b : Bool) :
    ((thueMorseDFA.step p b).val == 1) = xor (p.val == 1) b := by
  change ((if xor (p.val == 1) b then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩).val == 1) =
    xor (p.val == 1) b
  cases xor (p.val == 1) b <;> decide

private theorem thueMorseDFA_runBits (n : Nat) :
    ∀ k, ((thueMorseDFA.runBits n k).val == 1) = parityBits n k
  | 0 => rfl
  | k + 1 => by
      rw [TwoAutomaton.runBits, thueMorseDFA_step_val, thueMorseDFA_runBits n k, ← parityBits]

theorem thueMorse_isTwoAutomatic : IsTwoAutomatic thueMorse :=
  ⟨thueMorseDFA, fun n => (thueMorseDFA_runBits n (bitLen n)).symm⟩

/-- `thueMorse` is computed on a 2-state one-tape Turing machine in `bitLen n + 1` steps. -/
theorem computes_thueMorse_log :
    Computes (dfaMachine thueMorseDFA) thueMorse (fun n => bitLen n + 1) := by
  have hfeq : thueMorse = thueMorseDFA.eval :=
    funext fun n => (thueMorseDFA_runBits n (bitLen n)).symm
  rw [hfeq]
  exact computes_dfaMachine thueMorseDFA

private theorem parityBits_add_ge (n : Nat) :
    ∀ d, parityBits n (bitLen n + d) = thueMorse n
  | 0 => by rw [Nat.add_zero]; rfl
  | d + 1 => by
      rw [show bitLen n + (d + 1) = (bitLen n + d) + 1 by omega, parityBits, parityBits_add_ge n d]
      have hlt : n < 2 ^ (bitLen n + d) :=
        Nat.lt_of_lt_of_le (lt_two_pow_bitLen n) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]
      cases thueMorse n <;> rfl

private theorem parityBits_stabilize (n k : Nat) (hk : bitLen n ≤ k) :
    parityBits n k = thueMorse n := by
  rw [show k = bitLen n + (k - bitLen n) by omega]
  exact parityBits_add_ge n (k - bitLen n)

private theorem testBit_two_mul_succ (n i : Nat) : (2 * n).testBit (i + 1) = n.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_succ 2 i, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul,
      show (2 * n) / 2 = n by omega]

private theorem testBit_two_mul_add_one_succ (n i : Nat) :
    (2 * n + 1).testBit (i + 1) = n.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.pow_succ 2 i, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul,
      show (2 * n + 1) / 2 = n by omega]

private theorem parityBits_two_mul (n : Nat) : ∀ k, parityBits (2 * n) (k + 1) = parityBits n k
  | 0 => by
      simp only [parityBits, Nat.testBit_zero]
      have h0 : decide ((2 * n) % 2 = 1) = false := decide_eq_false (by omega)
      rw [h0]
      rfl
  | k + 1 => by
      rw [parityBits, parityBits_two_mul n k, testBit_two_mul_succ, ← parityBits]

private theorem parityBits_two_mul_add_one (n : Nat) :
    ∀ k, parityBits (2 * n + 1) (k + 1) = !parityBits n k
  | 0 => by
      simp only [parityBits, Nat.testBit_zero]
      have h1 : decide ((2 * n + 1) % 2 = 1) = true := decide_eq_true (by omega)
      rw [h1]
      rfl
  | k + 1 => by
      rw [parityBits, parityBits_two_mul_add_one n k, testBit_two_mul_add_one_succ, parityBits]
      cases parityBits n k <;> cases n.testBit k <;> rfl

theorem thueMorse_two_mul (n : Nat) : thueMorse (2 * n) = thueMorse n := by
  let M := bitLen n + bitLen (2 * n)
  rw [← parityBits_stabilize (2 * n) (M + 1) (by dsimp [M]; omega),
      parityBits_two_mul n M,
      parityBits_stabilize n M (by dsimp [M]; omega)]

theorem thueMorse_two_mul_add_one (n : Nat) : thueMorse (2 * n + 1) = !thueMorse n := by
  let M := bitLen n + bitLen (2 * n + 1)
  rw [← parityBits_stabilize (2 * n + 1) (M + 1) (by dsimp [M]; omega),
      parityBits_two_mul_add_one n M,
      parityBits_stabilize n M (by dsimp [M]; omega)]

private theorem countOnes_thueMorse_even : ∀ m, countOnes thueMorse (2 * m) = m
  | 0 => rfl
  | m + 1 => by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          countOnes_succ, countOnes_succ, countOnes_thueMorse_even m,
          thueMorse_two_mul_add_one, thueMorse_two_mul]
      cases thueMorse m <;> simp [Bool.toNat] <;> omega

theorem discrepancy_thueMorse_le_one (n : Nat) : discrepancy thueMorse n ≤ 1 := by
  unfold discrepancy
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, countOnes_thueMorse_even (n / 2)]
    omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, countOnes_succ, countOnes_thueMorse_even (n / 2)]
    cases thueMorse (2 * (n / 2)) <;> simp [Bool.toNat] <;> omega

/-- `thueMorse` satisfies the `Problem2` density-`1/2` predicate (`HalfDensity`). -/
theorem thueMorse_halfDensity : HalfDensity thueMorse :=
  halfDensity_of_boundedDiscrepancy ⟨1, discrepancy_thueMorse_le_one⟩

private theorem thueMorse_disjoint_add :
    ∀ (s q r : Nat), r < 2 ^ s →
      thueMorse (2 ^ s * q + r) = xor (thueMorse q) (thueMorse r)
  | 0, q, r, hr => by
      have hr0 : r = 0 := by omega
      subst hr0
      have hz : thueMorse 0 = false := by decide
      rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero, hz]
      cases thueMorse q <;> rfl
  | s + 1, q, r, hr => by
      have hr_div : r / 2 < 2 ^ s := by
        rw [Nat.pow_succ 2 s] at hr; omega
      have hmul2 : 2 ^ (s + 1) * q = 2 * (2 ^ s * q) := by
        rw [Nat.pow_succ 2 s, Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc,
            Nat.mul_comm (2 ^ s * q) 2]
      rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
      · have hr_eq : r = 2 * (r / 2) := by omega
        have htot : 2 ^ (s + 1) * q + r = 2 * (2 ^ s * q + r / 2) := by
          rw [hmul2]
          generalize 2 ^ s * q = A
          omega
        rw [htot, thueMorse_two_mul, thueMorse_disjoint_add s q (r / 2) hr_div]
        conv => rhs; rw [hr_eq, thueMorse_two_mul]
      · have hr_eq : r = 2 * (r / 2) + 1 := by omega
        have htot : 2 ^ (s + 1) * q + r = 2 * (2 ^ s * q + r / 2) + 1 := by
          rw [hmul2]
          generalize 2 ^ s * q = A
          omega
        rw [htot, thueMorse_two_mul_add_one, thueMorse_disjoint_add s q (r / 2) hr_div]
        conv => rhs; rw [hr_eq, thueMorse_two_mul_add_one]
        cases thueMorse q <;> cases thueMorse (r / 2) <;> rfl

/-- `thueMorse` satisfies the `Problem1` aperiodicity predicate (`¬ EventuallyPeriodic`). -/
theorem thueMorse_aperiodic : ¬ EventuallyPeriodic thueMorse := by
  rintro ⟨T, P, hP, hper⟩
  have hbl_pos : 1 ≤ bitLen P := by
    refine Classical.byContradiction fun h0 => ?_
    have hbz : bitLen P = 0 := by omega
    have hlt := lt_two_pow_bitLen P
    rw [hbz] at hlt
    omega
  let k := bitLen P - 1
  have hk_eq : k + 1 = bitLen P := by omega
  have hPk_lo : 2 ^ k ≤ P := two_pow_le_of_lt_bitLen (show k < bitLen P by omega)
  have hPk_hi : P < 2 ^ (k + 1) := by rw [hk_eq]; exact lt_two_pow_bitLen P
  let x := 2 ^ (k + 1) * (T + 1)
  have hx_ge : T ≤ x := by
    have h1 : 1 * (T + 1) ≤ 2 ^ (k + 1) * (T + 1) :=
      Nat.mul_le_mul_right (T + 1) (Nat.two_pow_pos (k + 1))
    dsimp [x]; omega
  have htm0 : thueMorse 0 = false := by decide
  have htm1 : thueMorse 1 = true := by decide
  have hx_val : thueMorse x = thueMorse (T + 1) := by
    have hd := thueMorse_disjoint_add (k + 1) (T + 1) 0 (Nat.two_pow_pos (k + 1))
    rw [Nat.add_zero, htm0] at hd
    dsimp [x]
    rw [hd]
    cases thueMorse (T + 1) <;> rfl
  have hxp_val : thueMorse (x + P) = xor (thueMorse (T + 1)) (thueMorse P) :=
    thueMorse_disjoint_add (k + 1) (T + 1) P hPk_hi
  have hper_x := hper x hx_ge
  rw [hx_val, hxp_val] at hper_x
  have htmP : thueMorse P = false := by
    revert hper_x
    cases thueMorse (T + 1) <;> cases thueMorse P <;> decide
  let r := P - 2 ^ k
  have hr_lt : r < 2 ^ k := by
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    dsimp [r]; omega
  have hP_split : P = 2 ^ k * 1 + r := by dsimp [r]; omega
  have htm_r : thueMorse r = true := by
    have hd := thueMorse_disjoint_add k 1 r hr_lt
    rw [← hP_split, htmP, htm1] at hd
    revert hd
    cases thueMorse r <;> decide
  let y := 2 ^ (k + 2) * (T + 1) + 2 ^ k
  have hy_ge : T ≤ y := by
    have h1 : 1 * (T + 1) ≤ 2 ^ (k + 2) * (T + 1) :=
      Nat.mul_le_mul_right (T + 1) (Nat.two_pow_pos (k + 2))
    dsimp [y]; omega
  have h2k_lt : 2 ^ k < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have htm_2k : thueMorse (2 ^ k) = true := by
    have hd := thueMorse_disjoint_add k 1 0 (Nat.two_pow_pos k)
    rw [Nat.mul_one, Nat.add_zero, htm1, htm0] at hd
    exact hd
  have hy_val : thueMorse y = xor (thueMorse (T + 1)) true := by
    have hd := thueMorse_disjoint_add (k + 2) (T + 1) (2 ^ k) h2k_lt
    rw [htm_2k] at hd
    exact hd
  have hsum_eq : 2 ^ k + P = 2 ^ (k + 1) * 1 + r := by
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    dsimp [r]; omega
  have hsum_lt : 2 ^ (k + 1) * 1 + r < 2 ^ (k + 2) := by
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    have hr_lt1 : r < 2 ^ (k + 1) := Nat.lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    omega
  have htm_sum : thueMorse (2 ^ (k + 1) * 1 + r) = false := by
    have hr_lt1 : r < 2 ^ (k + 1) := Nat.lt_trans hr_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hd := thueMorse_disjoint_add (k + 1) 1 r hr_lt1
    rw [htm1, htm_r] at hd
    exact hd
  have hyp_val : thueMorse (y + P) = xor (thueMorse (T + 1)) false := by
    have hyP : y + P = 2 ^ (k + 2) * (T + 1) + (2 ^ (k + 1) * 1 + r) := by
      dsimp [y]; omega
    rw [hyP, thueMorse_disjoint_add (k + 2) (T + 1) (2 ^ (k + 1) * 1 + r) hsum_lt, htm_sum]
  have hper_y := hper y hy_ge
  rw [hy_val, hyp_val] at hper_y
  revert hper_y
  cases thueMorse (T + 1) <;> decide

/-- Strict separation of the Prize predicates: there exists a sequence (`thueMorse`) that is
aperiodic (`¬ EventuallyPeriodic`) and has density `1/2` (`HalfDensity`), yet fails `HardRobust`. -/
theorem exists_aperiodic_halfDensity_not_hardRobust :
    ∃ f : Nat → Bool,
      ¬ EventuallyPeriodic f ∧ HalfDensity f ∧ ¬ HardRobust f := by
  refine ⟨thueMorse, thueMorse_aperiodic, thueMorse_halfDensity, ?_⟩
  intro hhr
  exact not_isTwoAutomatic_of_hardRobust hhr thueMorse_isTwoAutomatic

end Ruliology.CellularAutomata.Rule30PrizeHierarchy
