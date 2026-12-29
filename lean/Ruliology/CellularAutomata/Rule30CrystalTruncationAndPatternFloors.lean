module

public import Ruliology.CellularAutomata.Rule30PeriodTwoNoFloor

@[expose] public section

/-!
# Rule 30: exact crystal truncation horizons, constant-center `GValid` bounds, and ring preimages

This module builds on `Rule30PeriodTwoNoFloor`, proving the measured `n + O(1)`
finite truncation survival statement for the eternal rows `row9` and `row14` and settling `GValid`
density floors on the two constant center patterns.

## Overview

1. Sideways seed reconstruction, constant-center `GValid` bounds, localized kick pulses, and ring preimages.
   - `orb_testBit_eq_sideways` (and its `t = 0` specialization `seed_testBit_eq_sideways`)
     expresses every bit of the finite driven evolution `orb c X t` in terms of the sideways map
     `u c (tr c X)`.
   - For the all-black center `fun _ => true`, `GValid (fun _ => true) X H` forces the kick and
     wall trace to vanish on `t < H`, pinning every seed bit `X.testBit i = decide (i % 2 = 1)`
     for `i < H` (`gvalid_constTrue_bits`). Consequently `A X H = H / 2` (`gvalid_constTrue_weight`)
     and `H ≤ 2 * A X H + 1` (`gvalid_constTrue_floor`), with equality attained at every odd `H`
     (and `A X H = H / 2` realized at every `H`) by truncating the alternating row
     (`gvalid_constTrue_floor_sharp`).
   - By contrast, the all-white center admits `X = 0` for every `H` (`no_uniform_floor_constFalse`),
     and any white-to-black center transition `c u = false`, `c (u + 1) = true` admits an eternal
     row whose kick is the single pulse `fun t => decide (t = u)` (`free_kick_of_white_to_black`).
   - On every ring of size `n ≥ 3`, the weight-`(n - 1)` state `((2 ^ (n - 2) - 1) <<< 2) ||| 1`
     steps under `ringStep n` to the single black cell `1` (`ringStep_preimage_one`).

2. Lower-triangular diagonal cutoff automaton.
   - Along the inward causal boundary `d(t) = N - t` (`0 ≤ t ≤ N`), the `J` bits of `orb c X t`
     at depths `N - t, …, N - t + J - 1` evolve by the lower-triangular map `diagStep J` driven
     only by the crystal boundary bits (`testBit_diagStep`, `orb_trunc_diag_eq`), and post-cutoff
     evolution at depth `0` depends only on the `J`-bit remainder at `t = N` (`orb_mod_two_pow_step`).
   - More generally, on any space-time periodic crystal of depth period `P ≥ 2` and time period `Q`,
     each interior `P`-step diagonal block depends only on `((P * m) % Q, w)`
     (`crystal_diagBlock_periodic`).

3. Exact periodic truncation survival horizons for `row9` and `row14`.
   - Every finite truncation satisfies `trunc row9 n = trunc row9 (9 * ((n + 1) / 9))` and
     `trunc row14 n = trunc row14 (14 * (n / 14))` (`trunc_row9_eq_mul`, `trunc_row14_eq_mul`).
   - Checked by `decide +kernel` over the specialized finite-state diagonal transducer cycles
     (`diagRun_c9s_step`, `32` blocks of `9` steps at width `12` for `row9`; `diagRun_c14_step`,
     `1,632` blocks of `14` steps at width `24` for `row14`), periodic computable horizon functions
     `survival9 n` and `survival14 n` give the exact maximum `GValid` horizon of `trunc row9 n`
     and `trunc row14 n` for every `n : Nat`:
     `trunc_row9_gvalid_exact`, `trunc_row9_not_gvalid_succ`, `survival9_bounds` (`n ≤ · ≤ n + 12`),
     `survival9_eq_self_infinitely_often`, `survival9_eq_add_12_infinitely_often`,
     `trunc_row9_not_gvalid_add_13`; and
     `trunc_row14_gvalid_exact`, `trunc_row14_not_gvalid_succ`, `survival14_bounds` (`n ≤ · ≤ n + 23`),
     `survival14_eq_self_infinitely_often`, `survival14_eq_add_23_infinitely_often`,
     `trunc_row14_not_gvalid_add_24`.

Whether `c9`, `c14`, or other non-constant periodic center patterns of period `P ≥ 2` have positive
per-pattern finite `GValid` density floors or sparser eternal rows beyond `1/14`, together with
`Rule30Coupled.CQ` and Rule 30 Prize Problems 1 to 3, remains open.
-/

namespace Ruliology.CellularAutomata
namespace Rule30CrystalTruncationAndPatternFloors

open Rule30PeriodTwoNoFloor

/-! ## Section 1: Sideways seed reconstruction, constant-center bounds, localized kick pulses, and ring preimages -/

private theorem xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

/-- Every bit of the finite driven evolution `orb c X t` is reconstructed by the sideways map `u`
from the center column `c` and the wall trace `tr c X`. -/
theorem orb_testBit_eq_sideways (c : Nat → Bool) (X : Nat) :
    ∀ i t, (orb c X t).testBit i = u c (tr c X) (i + 1) t := by
  suffices h : ∀ i,
      (∀ t, (orb c X t).testBit i = u c (tr c X) (i + 1) t) ∧
      (∀ t, (orb c X t).testBit (i + 1) = u c (tr c X) (i + 2) t) by
    exact fun i => (h i).1
  intro i
  induction i with
  | zero =>
    refine ⟨fun t => rfl, fun t => ?_⟩
    show (orb c X t).testBit 1 =
      xor (u c (tr c X) 1 (t + 1)) (u c (tr c X) 1 t || u c (tr c X) 0 t)
    change (orb c X t).testBit 1 =
      xor ((L (c t) (orb c X t)).testBit 0) ((orb c X t).testBit 0 || c t)
    rw [testBit_L (c t) (orb c X t) 0]
    exact (xor_cancel_right _ _).symm
  | succ i ih =>
    refine ⟨ih.2, fun t => ?_⟩
    show (orb c X t).testBit (i + 2) =
      xor (u c (tr c X) (i + 2) (t + 1)) (u c (tr c X) (i + 2) t || u c (tr c X) (i + 1) t)
    rw [← ih.2 (t + 1), ← ih.2 t, ← ih.1 t]
    change (orb c X t).testBit (i + 2) =
      xor ((L (c t) (orb c X t)).testBit (i + 1))
        ((orb c X t).testBit (i + 1) || (orb c X t).testBit i)
    rw [testBit_L (c t) (orb c X t) (i + 1)]
    exact (xor_cancel_right _ _).symm

/-- At `t = 0`, every bit of the finite seed `X` is determined sideways by `c` and `tr c X`. -/
theorem seed_testBit_eq_sideways (c : Nat → Bool) (X i : Nat) :
    X.testBit i = u c (tr c X) (i + 1) 0 :=
  orb_testBit_eq_sideways c X i 0

/-- Under the all-black center `fun _ => true`, `GValid` forces the wall trace to be white on
`t < H`. -/
private theorem tr_constTrue_false {X H : Nat} (hv : GValid (fun _ => true) X H)
    (t : Nat) (ht : t < H) : tr (fun _ => true) X t = false := by
  have hk1 := (hv t ht).1
  have hk : kick (fun _ => true) X t = false := by
    cases h : kick (fun _ => true) X t
    · rfl
    · have hc := hk1 h; cases hc
  unfold kick at hk
  cases ht0 : tr (fun _ => true) X t
  · rfl
  · rw [ht0] at hk; cases hk

/-- Sideways evaluation of `u (fun _ => true) s` inside the causal triangle `t + d ≤ H` when `s`
vanishes below `H`. -/
private theorem u_constTrue_zero_trace (s : Nat → Bool) (H : Nat)
    (hs : ∀ t, t < H → s t = false) :
    ∀ i, (∀ t, t + i < H → u (fun _ => true) s (i + 1) t = decide (i % 2 = 1)) ∧
         (∀ t, t + (i + 1) < H → u (fun _ => true) s (i + 2) t = decide ((i + 1) % 2 = 1)) := by
  intro i
  induction i with
  | zero =>
    refine ⟨fun t ht => by simpa [u] using hs t (by omega), fun t ht => ?_⟩
    show xor (s (t + 1)) (s t || true) = true
    rw [hs (t + 1) (by omega), hs t (by omega)]
    rfl
  | succ i ih =>
    refine ⟨ih.2, fun t ht => ?_⟩
    show xor (u (fun _ => true) s (i + 2) (t + 1))
        (u (fun _ => true) s (i + 2) t || u (fun _ => true) s (i + 1) t) =
      decide ((i + 2) % 2 = 1)
    rw [ih.2 (t + 1) (by omega), ih.2 t (by omega), ih.1 t (by omega)]
    have hm : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases hm with h0 | h1
    · have h1' : (i + 1) % 2 = 1 := by omega
      have h2' : (i + 2) % 2 = 0 := by omega
      simp [h0, h1', h2']
    · have h1' : (i + 1) % 2 = 0 := by omega
      have h2' : (i + 2) % 2 = 1 := by omega
      simp [h1, h1', h2']

/-- Under `GValid (fun _ => true) X H`, every bit `i < H` of `X` is uniquely pinned to the
alternating pattern `decide (i % 2 = 1)`. -/
theorem gvalid_constTrue_bits (H X : Nat) (hv : GValid (fun _ => true) X H)
    (i : Nat) (hi : i < H) : X.testBit i = decide (i % 2 = 1) := by
  rw [seed_testBit_eq_sideways]
  exact (u_constTrue_zero_trace (tr (fun _ => true) X) H (tr_constTrue_false hv) i).1 0 (by omega)

private theorem cnt_alt : ∀ H, cnt (fun i => decide (i % 2 = 1)) H = H / 2
  | 0 => rfl
  | H + 1 => by
    simp only [cnt, cnt_alt H]
    by_cases h : H % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

/-- Exact seed weight under the all-black center: every `GValid (fun _ => true) X H` seed has
weight `A X H = H / 2` below `H`. -/
theorem gvalid_constTrue_weight (H X : Nat) (hv : GValid (fun _ => true) X H) :
    A X H = H / 2 := by
  unfold A
  rw [cnt_congr (fun i hi => gvalid_constTrue_bits H X hv i hi) H (Nat.le_refl _), cnt_alt]

/-- Sharp per-pattern linear density floor for the all-black center (requiring no `X < 2 ^ H`
bound): `H ≤ 2 * A X H + 1`. -/
theorem gvalid_constTrue_floor (H X : Nat) (hv : GValid (fun _ => true) X H) :
    H ≤ 2 * A X H + 1 := by
  have hw := gvalid_constTrue_weight H X hv
  omega

private theorem stepF_true_alt :
    stepF true (fun i => decide (i % 2 = 1)) = (fun i => decide (i % 2 = 1)) := by
  funext i
  cases i with
  | zero => decide
  | succ j =>
    show xor (decide ((j + 2) % 2 = 1)) (decide ((j + 1) % 2 = 1) || decide (j % 2 = 1)) =
      decide ((j + 1) % 2 = 1)
    have hm : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hm with h0 | h1
    · have h1' : (j + 1) % 2 = 1 := by omega
      have h2' : (j + 2) % 2 = 0 := by omega
      simp [h0, h1', h2']
    · have h1' : (j + 1) % 2 = 0 := by omega
      have h2' : (j + 2) % 2 = 1 := by omega
      simp [h1, h1', h2']

private theorem orbF_constTrue_alt :
    ∀ t, orbF (fun _ => true) (fun i => decide (i % 2 = 1)) t = (fun i => decide (i % 2 = 1))
  | 0 => rfl
  | t + 1 => by show stepF true (orbF _ _ t) = _; rw [orbF_constTrue_alt t, stepF_true_alt]

private theorem eternal_constTrue_alt :
    Eternal (fun _ => true) (fun i => decide (i % 2 = 1)) := by
  intro t
  have hk : kickF (fun _ => true) (fun i => decide (i % 2 = 1)) t = false := by
    unfold kickF
    rw [orbF_constTrue_alt t]
    rfl
  refine ⟨(fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h)⟩

/-- Sharpness of `gvalid_constTrue_floor`: for every `H : Nat`, `trunc (fun i => decide (i % 2 = 1)) H`
is `< 2 ^ H`, `GValid` beside `fun _ => true`, and has weight `H / 2` (attaining `H = 2 * A X H + 1`
at every odd `H`). -/
theorem gvalid_constTrue_floor_sharp (H : Nat) :
    let X := trunc (fun i => decide (i % 2 = 1)) H
    X < 2 ^ H ∧ GValid (fun _ => true) X H ∧ A X H = H / 2 := by
  refine ⟨trunc_lt _ _, gvalid_of_eternal eternal_constTrue_alt _ H (fun i hi => testBit_trunc _ H i hi), ?_⟩
  rw [A_trunc, cnt_alt]

private theorem orb_constFalse_zero : ∀ t, orb (fun _ => false) 0 t = 0
  | 0 => rfl
  | t + 1 => by show L false (orb (fun _ => false) 0 t) = 0; rw [orb_constFalse_zero t]; rfl

private theorem gvalid_constFalse_zero (H : Nat) : GValid (fun _ => false) 0 H := by
  intro t _
  have hk : kick (fun _ => false) 0 t = false := by
    unfold kick tr
    rw [orb_constFalse_zero t]
    rfl
  refine ⟨fun _ => rfl, (fun h _ _ => by rw [hk] at h; cases h),
    (fun h _ _ => by rw [hk] at h; cases h)⟩

private theorem A_zero : ∀ H, A 0 H = 0
  | 0 => rfl
  | H + 1 => by unfold A; simp only [cnt, Nat.zero_testBit]; exact A_zero H

/-- Control showing why a uniform floor across all periodic center patterns fails directly on the
constant all-white pattern `fun _ => false` (with `X = 0` and `A 0 H = 0` for all `H`). -/
theorem no_uniform_floor_constFalse (q d : Nat) :
    ¬ ∀ (c : Nat → Bool), (∃ P, 0 < P ∧ ∀ t, c (t + P) = c t) →
      ∀ H X, X < 2 ^ H → GValid c X H → H ≤ q * A X H + d := by
  intro h
  have h0 := h (fun _ => false) ⟨1, by decide, fun _ => rfl⟩ (d + 1) 0
    (Nat.pow_pos (by decide)) (gvalid_constFalse_zero (d + 1))
  rw [A_zero] at h0
  omega

/-- Kick freedom at any white-to-black center transition: if `c t₀ = false` and `c (t₀ + 1) = true`,
then there is an eternal left row `x` beside `c` whose kick sequence is the localized single pulse
`fun t => decide (t = t₀)`. -/
theorem free_kick_of_white_to_black (c : Nat → Bool) (t₀ : Nat)
    (h0 : c t₀ = false) (h1 : c (t₀ + 1) = true) :
    ∃ x : Nat → Bool, Eternal c x ∧ ∀ t, kickF c x t = decide (t = t₀) := by
  let s : Nat → Bool := fun t => xor (xor (decide (t = t₀)) (c t)) (c (t + 1))
  let x : Nat → Bool := fun i => u c s (i + 1) 0
  have htr : ∀ t, orbF c x t 0 = s t := fun t => by
    show orbF c (fun i => u c s (i + 1) 0) t 0 = s t
    rw [orbF_sideways c s t 0]
    rfl
  have hk : ∀ t, kickF c x t = decide (t = t₀) := fun t => by
    unfold kickF
    rw [htr t]
    show xor (xor (xor (xor (decide (t = t₀)) (c t)) (c (t + 1))) (c t)) (c (t + 1)) =
      decide (t = t₀)
    cases decide (t = t₀) <;> cases c t <;> cases c (t + 1) <;> rfl
  refine ⟨x, fun t => ?_, hk⟩
  unfold KRules
  rw [hk t, hk (t + 1), hk (t + 2)]
  refine ⟨fun ht => ?_, fun ht hc1 => ?_, fun ht _ => ?_⟩
  · have heq : t = t₀ := of_decide_eq_true ht
    subst heq; exact h0
  · have heq : t = t₀ := of_decide_eq_true ht
    subst heq; rw [h1] at hc1; cases hc1
  · have heq : t = t₀ := of_decide_eq_true ht
    subst heq
    exact decide_eq_false (by omega)

/-- Universal single-black-cell ring preimage: for every ring size `n ≥ 3`, the weight-`(n - 1)`
ring state `((2 ^ (n - 2) - 1) <<< 2) ||| 1` steps in one tick of `ringStep n` to `1`. -/
theorem ringStep_preimage_one (n : Nat) (hn : 3 ≤ n) :
    ringStep n (((2 ^ (n - 2) - 1) <<< 2) ||| 1) = 1 := by
  generalize hR_def : ((2 ^ (n - 2) - 1) <<< 2) ||| 1 = R
  have hpow : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow (n - 2) 2 (by decide)
  have h8 : 8 ≤ 2 ^ n := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hn)
  have hR_val : R = 2 ^ n - 3 := by
    have hshift : (2 ^ (n - 2) - 1) <<< 2 = (2 ^ (n - 2) - 1) * 4 := Nat.shiftLeft_eq _ 2
    have h4 : (2 ^ (n - 2) - 1) * 4 = 2 ^ n - 4 := by
      have h2n : 2 ^ (n - 2) * 4 = 2 ^ n := by
        rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add, show n - 2 + 2 = n by omega]
      omega
    have hor : ((2 ^ (n - 2) - 1) <<< 2) ||| 1 = ((2 ^ (n - 2) - 1) <<< 2) + 1 := by
      rw [hshift]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or]
      cases j with
      | zero =>
        rw [show (2 ^ (n - 2) - 1) * 4 = 2 * ((2 ^ (n - 2) - 1) * 2) by omega]
        simp [Nat.testBit_zero]
      | succ j =>
        have h1 : (1 : Nat).testBit (j + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h1, Bool.or_false]
        rw [show (2 ^ (n - 2) - 1) * 4 + 1 = 2 * ((2 ^ (n - 2) - 1) * 2) + 1 by omega,
            show (2 ^ (n - 2) - 1) * 4 = 2 * ((2 ^ (n - 2) - 1) * 2) + 0 by omega]
        rw [Rule30ZeroBoundary.IntegerForm.testBit_two_mul_add_succ _ 0 j (by decide),
            Rule30ZeroBoundary.IntegerForm.testBit_two_mul_add_succ _ 1 j (by decide)]
    rw [← hR_def, hor, hshift, h4]
    omega
  have hR_lt : R < 2 ^ n := by omega
  have hR_bit : ∀ j, R.testBit j = (decide (j = 0) || (decide (2 ≤ j) && decide (j < n))) := by
    intro j
    have hbit : R.testBit j =
        (((2 ^ (n - 2) - 1) <<< 2).testBit j || (1 : Nat).testBit j) := by
      rw [← hR_def]; exact Nat.testBit_or _ _ j
    rw [hbit, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero =>
        have h11 : (1 : Nat).testBit 1 = false := by decide
        simp [h11]
      | succ j =>
        have h1 : (1 : Nat).testBit (j + 2) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h1, Bool.or_false]
        simp only [Nat.testBit_two_pow_sub_one]
        by_cases hlt : j + 2 < n
        · have hj : j < n - 2 := by omega
          have hsub : j + 2 - 2 = j := by omega
          simp [hlt, hj, hsub]
        · have hj : ¬ j < n - 2 := by omega
          have hsub : j + 2 - 2 = j := by omega
          simp [hlt, hj, hsub]
  have hR_mod2 : R % 2 = 1 := by
    have h2 : 2 ∣ 2 ^ n := by
      rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    omega
  have hR_shr : R >>> (n - 1) = 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [← hn1]
        _ = 2 * 2 ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge4 : 4 ≤ 2 ^ (n - 1) :=
      Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  unfold ringStep
  rw [hR_mod2, hR_shr]
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : R.testBit 1 = false := by rw [hR_bit]; simp
    have h0 : R.testBit 0 = true := by rw [hR_bit]; simp
    have hn1 : ¬ (n - 1 ≤ 0) := by omega
    simp [h1, h0, hn1]
  · by_cases hj1 : j = 1
    · subst hj1
      have h2 : R.testBit 2 = true := by rw [hR_bit]; simp [show 2 < n by omega]
      have h1 : R.testBit 1 = false := by rw [hR_bit]; simp
      have h0 : R.testBit 0 = true := by rw [hR_bit]; simp
      have h1lt : 1 < n := by omega
      have h11 : (1 : Nat).testBit 1 = false := by decide
      simp [h2, h1, h0, h1lt, h11]
    · by_cases hjlt : j < n
      · have h1j : (1 : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have hRj : R.testBit j = true := by rw [hR_bit]; simp [hjlt, show 2 ≤ j by omega]
        by_cases hjlast : j = n - 1
        · subst hjlast
          have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self _
          simp [hRj, h1j, hsub]
        · have hsucc : R.testBit (1 + j) = true := by
            rw [hR_bit]; simp [show 2 ≤ 1 + j by omega, show 1 + j < n by omega]
          simp [hRj, h1j, hsucc]
      · have h1j : (1 : Nat).testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        have hRj : R.testBit j = false := by rw [hR_bit]; simp [hj0, hjlt]
        have hsucc : R.testBit (1 + j) = false := by
          rw [hR_bit]; simp [show ¬ (1 + j < n) by omega]
        have hshift1 : (1 : Nat).testBit (j - (n - 1)) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hRj, h1j, hsucc, hjlt, hshift1]

/-! ## Section 2: Universal lower-triangular diagonal cutoff automaton -/

/-- One step of the `J`-bit lower-triangular diagonal boundary word driven by the two inward
boundary cells `b1` (depth `N - t`) and `b2` (depth `N - t - 1`, or center `c t` when `N - t = 1`). -/
def diagStep (J w : Nat) (b1 b2 : Bool) : Nat :=
  (w ^^^ (((w <<< 1) ||| b1.toNat) ||| ((w <<< 2) ||| (b1.toNat <<< 1) ||| b2.toNat))) % 2 ^ J

/-- Bitwise specification of `diagStep` on `j < J`. -/
theorem testBit_diagStep (J w : Nat) (b1 b2 : Bool) (j : Nat) (hj : j < J) :
    (diagStep J w b1 b2).testBit j =
      xor (w.testBit j)
        ((if j = 0 then b1 else w.testBit (j - 1)) ||
         (if j = 0 then b2 else if j = 1 then b1 else w.testBit (j - 2))) := by
  unfold diagStep
  rw [Nat.testBit_mod_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  cases j with
  | zero =>
    cases b1 <;> cases b2 <;> simp
  | succ j =>
    cases j with
    | zero =>
      have h11 : (1 : Nat).testBit 1 = false := by decide
      cases b1 <;> cases b2 <;> simp [Nat.testBit_zero, h11]
    | succ k =>
      have h1 : b1.toNat.testBit (k + 2) = false := by
        cases b1
        · exact Nat.zero_testBit _
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have h1' : b1.toNat.testBit (k + 1) = false := by
        cases b1
        · exact Nat.zero_testBit _
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have h2 : b2.toNat.testBit (k + 2) = false := by
        cases b2
        · exact Nat.zero_testBit _
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      have hs1 : k + 2 - 1 = k + 1 := by omega
      have hs2 : k + 2 - 2 = k := by omega
      simp [h1, h1', h2, hs1, hs2]

/-- Iterating `diagStep J` for `t` steps from initial `J`-bit boundary word `w₀` along the
inward causal diagonal `d(s) = N - s`. -/
def diagRunFrom (c x : Nat → Bool) (N J w₀ : Nat) : Nat → Nat
  | 0 => w₀ % 2 ^ J
  | t + 1 =>
    let b1 := orbF c x t (N - t - 1)
    let b2 := if 2 ≤ N - t then orbF c x t (N - t - 2) else c t
    diagStep J (diagRunFrom c x N J w₀ t) b1 b2

/-- Diagonal boundary run starting from the zero tail `w₀ = 0` (for pure truncations `trunc x N`). -/
def diagRun (c x : Nat → Bool) (N J t : Nat) : Nat :=
  diagRunFrom c x N J 0 t

private theorem diagRunFrom_lt (c x : Nat → Bool) (N J w₀ : Nat) :
    ∀ t, diagRunFrom c x N J w₀ t < 2 ^ J
  | 0 => Nat.mod_lt _ (Nat.pow_pos (by decide))
  | t + 1 => Nat.mod_lt _ (Nat.pow_pos (by decide))

/-- General diagonal causal-cone theorem: if `X` agrees with `x` below `N` and with `w₀` on
`N .. N + J - 1`, then for every `t ≤ N` and `j < J`, bit `N - t + j` of `orb c X t` equals bit
`j` of `diagRunFrom c x N J w₀ t`. -/
theorem orb_diag_eq_of_init (c x : Nat → Bool) (X N J w₀ : Nat)
    (hAgree : ∀ i, i < N → X.testBit i = x i)
    (hTail : ∀ j, j < J → X.testBit (N + j) = w₀.testBit j) :
    ∀ t, t ≤ N → ∀ j, j < J →
      (orb c X t).testBit (N - t + j) = (diagRunFrom c x N J w₀ t).testBit j := by
  intro t
  induction t with
  | zero =>
    intro _ j hj
    simp only [orb, diagRunFrom, Nat.sub_zero, Nat.testBit_mod_two_pow, hj, decide_true,
      Bool.true_and]
    exact hTail j hj
  | succ t ih =>
    intro ht j hj
    have ih' := ih (by omega)
    have hAg := orb_agree c X x t N hAgree
    show (L (c t) (orb c X t)).testBit (N - (t + 1) + j) =
      (diagStep J (diagRunFrom c x N J w₀ t)
        (orbF c x t (N - t - 1))
        (if 2 ≤ N - t then orbF c x t (N - t - 2) else c t)).testBit j
    rw [testBit_L, testBit_diagStep J _ _ _ j hj]
    have htop : N - (t + 1) + j + 1 = N - t + j := by omega
    rw [htop, ih' j hj]
    cases j with
    | zero =>
      have hi : N - (t + 1) + 0 = N - t - 1 := by omega
      rw [hi, hAg (N - t - 1) (by omega)]
      by_cases h2 : 2 ≤ N - t
      · simp only [h2, ↓reduceIte]
        have hpred : N - t - 1 = (N - t - 2) + 1 := by omega
        rw [hpred]
        show xor _ (_ || (orb c X t).testBit (N - t - 2)) = _
        rw [hAg (N - t - 2) (by omega)]
      · simp only [h2, ↓reduceIte]
        have hz : N - t - 1 = 0 := by omega
        rw [hz]
        rfl
    | succ j =>
      cases j with
      | zero =>
        have hi : N - (t + 1) + 1 = N - t + 0 := by omega
        rw [hi, ih' 0 (by omega)]
        have hpred : N - t + 0 = (N - t - 1) + 1 := by omega
        rw [hpred]
        show xor _ (_ || (orb c X t).testBit (N - t - 1)) = _
        rw [hAg (N - t - 1) (by omega)]
        rfl
      | succ k =>
        have hi : N - (t + 1) + (k + 2) = N - t + (k + 1) := by omega
        have hpred : N - t + (k + 1) = (N - t + k) + 1 := by omega
        rw [hi, ih' (k + 1) (by omega), hpred]
        show xor _ (_ || (orb c X t).testBit (N - t + k)) = _
        rw [ih' k (by omega)]
        rfl

/-- Universal diagonal causal-cone theorem for truncations `trunc x N`: for all `t ≤ N` and
`j < J`, bit `N - t + j` of `orb c (trunc x N) t` equals bit `j` of `diagRun c x N J t`. -/
theorem orb_trunc_diag_eq (c x : Nat → Bool) (N J t : Nat) (ht : t ≤ N) (j : Nat) (hj : j < J) :
    (orb c (trunc x N) t).testBit (N - t + j) = (diagRun c x N J t).testBit j := by
  apply orb_diag_eq_of_init c x (trunc x N) N J 0
    (fun i hi => testBit_trunc x N i hi)
    (fun j _ => by
      rw [Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (trunc_lt x N) (Nat.pow_le_pow_right (by decide) (by omega))))
    t ht j hj

/-- At `t = N`, the `J`-bit remainder of `orb c X N` equals `diagRunFrom c x N J w₀ N`. -/
theorem orb_mod_two_pow_of_init (c x : Nat → Bool) (X N J w₀ : Nat)
    (hAgree : ∀ i, i < N → X.testBit i = x i)
    (hTail : ∀ j, j < J → X.testBit (N + j) = w₀.testBit j) :
    orb c X N % 2 ^ J = diagRunFrom c x N J w₀ N := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < J
  · simp only [hj, decide_true, Bool.true_and]
    have h := orb_diag_eq_of_init c x X N J w₀ hAgree hTail N (Nat.le_refl _) j hj
    simpa [Nat.sub_self] using h
  · simp only [hj, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (diagRunFrom_lt c x N J w₀ N) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Time-shift semiflow law for `orb`. -/
theorem orb_shift (c : Nat → Bool) (X N : Nat) :
    ∀ s, orb c X (N + s) = orb (fun u => c (N + u)) (orb c X N) s
  | 0 => rfl
  | s + 1 => by
    show L (c (N + s)) (orb c X (N + s)) = L (c (N + s)) (orb (fun u => c (N + u)) (orb c X N) s)
    rw [orb_shift c X N s]

/-- Finite-speed inward light cone for `orb`: agreement of `X` and `Y` on bits `< J` persists on
bits `i` with `i + s < J` after `s` steps. -/
theorem orb_mod_two_pow_step (c : Nat → Bool) (X Y J : Nat)
    (hXY : ∀ i, i < J → X.testBit i = Y.testBit i) :
    ∀ s i, i + s < J → (orb c X s).testBit i = (orb c Y s).testBit i := by
  intro s
  induction s with
  | zero => intro i hi; exact hXY i (by omega)
  | succ s ih =>
    intro i hi
    show (L (c s) (orb c X s)).testBit i = (L (c s) (orb c Y s)).testBit i
    rw [testBit_L, testBit_L]
    cases i with
    | zero =>
      rw [ih 1 (by omega), ih 0 (by omega)]; rfl
    | succ j =>
      show xor ((orb c X s).testBit (j + 2)) ((orb c X s).testBit (j + 1) || (orb c X s).testBit j) =
           xor ((orb c Y s).testBit (j + 2)) ((orb c Y s).testBit (j + 1) || (orb c Y s).testBit j)
      rw [ih (j + 2) (by omega), ih (j + 1) (by omega), ih j (by omega)]

/-- One `P`-step diagonal block map for a crystal of spatial period `P` and time period `Q`. -/
def crystalDiagBlockAux (c x : Nat → Bool) (P Q J : Nat) (phase : Nat) : Nat → Nat → Nat
  | 0, w => w % 2 ^ J
  | r + 1, w =>
    let t := (phase + r) % Q
    let b1 := orbF c x t (P - 1 - r)
    let b2 := if r + 1 < P then orbF c x t (P - 2 - r) else orbF c x t (P - 1)
    diagStep J (crystalDiagBlockAux c x P Q J phase r w) b1 b2

/-- One complete `P`-step diagonal block transition `(phase, w) ↦ ((phase + P) % Q, w')`. -/
def crystalDiagBlock (c x : Nat → Bool) (P Q J : Nat) (phase w : Nat) : Nat × Nat :=
  ((phase + P) % Q, crystalDiagBlockAux c x P Q J phase P w)

/-- General finite-state block transition theorem for space-time periodic crystals: for `N = P * k`
(`P ≥ 2`), each interior `P`-step diagonal block `m` (`m + 1 < k`) depends only on
`((P * m) % Q, w)` and is independent of `k`. -/
theorem crystal_diagBlock_periodic (c x : Nat → Bool) (P Q J : Nat)
    (hP : 2 ≤ P)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (k m w₀ : Nat) (hm : m + 1 < k) :
    diagRunFrom c x (P * k) J w₀ (P * (m + 1)) =
      (crystalDiagBlock c x P Q J ((P * m) % Q) (diagRunFrom c x (P * k) J w₀ (P * m))).2 := by
  have ht_mod : ∀ t i, orbF c x t i = orbF c x (t % Q) i := fun t i =>
    periodic_mod (f := fun u => orbF c x u i) (fun u => ht u i) t
  have hd_mod : ∀ t i, orbF c x t i = orbF c x t (i % P) := fun t i =>
    periodic_mod (f := fun j => orbF c x t j) (fun j => hd t j) i
  have haux : ∀ r, r ≤ P →
      diagRunFrom c x (P * k) J w₀ (P * m + r) =
        crystalDiagBlockAux c x P Q J ((P * m) % Q) r (diagRunFrom c x (P * k) J w₀ (P * m)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.add_zero, crystalDiagBlockAux]
      exact (Nat.mod_eq_of_lt (diagRunFrom_lt c x (P * k) J w₀ (P * m))).symm
    | succ r ih =>
      intro hr
      rw [show P * m + (r + 1) = (P * m + r) + 1 by omega]
      simp only [diagRunFrom, crystalDiagBlockAux]
      rw [ih (by omega)]
      have hge2 : 2 ≤ P * k - (P * m + r) := by
        have hkm : m + 2 ≤ k := hm
        have hmul : P * (m + 2) ≤ P * k := Nat.mul_le_mul_left P hkm
        rw [Nat.mul_add] at hmul
        omega
      simp only [hge2, ↓reduceIte]
      have ht_eq : (P * m + r) % Q = ((P * m) % Q + r) % Q := by
        have h1 : ((P * m) % Q + r) % Q = ((P * m) % Q % Q + r % Q) % Q := Nat.add_mod _ _ _
        rw [Nat.mod_mod] at h1
        rw [Nat.add_mod, h1]
      have hb1 : orbF c x (P * m + r) (P * k - (P * m + r) - 1) =
          orbF c x (((P * m) % Q + r) % Q) (P - 1 - r) := by
        rw [ht_mod, ht_eq, hd_mod]
        have hrem : (P * k - (P * m + r) - 1) % P = P - 1 - r := by
          have hsub : P * k - (P * m + r) - 1 = (P - 1 - r) + P * (k - m - 1) := by
            have : P * k = P * m + P + P * (k - m - 1) := by
              rw [show P * m + P + P * (k - m - 1) = P * (m + 1 + (k - m - 1)) by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]]
              congr 1; omega
            omega
          rw [hsub, Nat.mul_comm P, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hrem]
      have hb2 : orbF c x (P * m + r) (P * k - (P * m + r) - 2) =
          if r + 1 < P then orbF c x (((P * m) % Q + r) % Q) (P - 2 - r)
          else orbF c x (((P * m) % Q + r) % Q) (P - 1) := by
        rw [ht_mod, ht_eq, hd_mod]
        by_cases hr1 : r + 1 < P
        · simp only [hr1, ↓reduceIte]
          have hrem : (P * k - (P * m + r) - 2) % P = P - 2 - r := by
            have hsub : P * k - (P * m + r) - 2 = (P - 2 - r) + P * (k - m - 1) := by
              have : P * k = P * m + P + P * (k - m - 1) := by
                rw [show P * m + P + P * (k - m - 1) = P * (m + 1 + (k - m - 1)) by
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]]
                congr 1; omega
              omega
            rw [hsub, Nat.mul_comm P, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrem]
        · simp only [hr1, ↓reduceIte]
          have hreq : r = P - 1 := by omega
          have hrem : (P * k - (P * m + r) - 2) % P = P - 1 := by
            have hsub : P * k - (P * m + r) - 2 = (P - 1) + P * (k - m - 2) := by
              have : P * k = P * m + P + P + P * (k - m - 2) := by
                rw [show P * m + P + P + P * (k - m - 2) = P * (m + 1 + 1 + (k - m - 2)) by
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]]
                congr 1; omega
              omega
            rw [hsub, Nat.mul_comm P, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrem]
      rw [hb1, hb2]
  rw [Nat.mul_succ]
  exact haux P (Nat.le_refl _)

/-! ## Section 3: Step-by-step `GValid` horizon engine and exact survival of `row9` and `row14` -/

/-- Monotonicity of `GValid` in the horizon `H`. -/
private theorem gvalid_mono {c : Nat → Bool} {X H₁ H₂ : Nat} (h : H₁ ≤ H₂)
    (hv : GValid c X H₂) : GValid c X H₁ := by
  intro t ht
  obtain ⟨k1, k2, k3⟩ := hv t (by omega)
  exact ⟨k1, fun hd hc1 hlt => k2 hd hc1 (by omega), fun hd hc1 hlt => k3 hd hc1 (by omega)⟩

/-- The single incremental kick check required to extend `GValid c X H` to `GValid c X (H + 1)`
for `H ≥ 2`. -/
def stepKickOK (c1 c0 k2 k1 k0 : Bool) : Bool :=
  (!k0 || !c0) && (!k1 || c0 || k0) && (!k2 || !c1 || !k0)

/-- Exact one-step characterization of `GValid c X (H + 1)` for `H ≥ 2`. -/
private theorem gvalid_succ_iff (c : Nat → Bool) (X H : Nat) (hH : 2 ≤ H) :
    GValid c X (H + 1) ↔
      GValid c X H ∧
      stepKickOK (c (H - 1)) (c H) (kick c X (H - 2)) (kick c X (H - 1)) (kick c X H) = true := by
  constructor
  · intro hv
    refine ⟨gvalid_mono (by omega) hv, ?_⟩
    have h0 := (hv H (by omega)).1
    have h1 := (hv (H - 1) (by omega)).2.1
    have h2 := (hv (H - 2) (by omega)).2.2
    rw [show H - 1 + 1 = H by omega] at h1
    rw [show H - 2 + 1 = H - 1 by omega, show H - 2 + 2 = H by omega] at h2
    unfold stepKickOK
    cases hk0 : kick c X H <;> cases hc0 : c H <;> cases hk1 : kick c X (H - 1) <;>
      cases hk2 : kick c X (H - 2) <;> cases hc1 : c (H - 1) <;> simp_all
  · rintro ⟨hv, hok⟩ t ht
    by_cases hlt : t < H
    · obtain ⟨k1, k2, k3⟩ := hv t hlt
      refine ⟨k1, fun hd hc1 hlt1 => ?_, fun hd hc1 hlt2 => ?_⟩
      · by_cases h1 : t + 1 < H
        · exact k2 hd hc1 h1
        · have heq : t = H - 1 := by omega
          subst heq
          rw [show H - 1 + 1 = H by omega] at hc1 ⊢
          unfold stepKickOK at hok
          cases hk0 : kick c X H <;> simp_all
      · by_cases h2 : t + 2 < H
        · exact k3 hd hc1 h2
        · have heq : t = H - 2 := by omega
          subst heq
          rw [show H - 2 + 1 = H - 1 by omega] at hc1
          rw [show H - 2 + 2 = H by omega]
          unfold stepKickOK at hok
          cases hk0 : kick c X H <;> simp_all
    · have heq : t = H := by omega
      subst heq
      refine ⟨fun hd => ?_, fun _ _ h => by omega, fun _ _ h => by omega⟩
      unfold stepKickOK at hok
      cases hc0 : c t <;> simp_all

/-- Bit-packed single-step `L` update truncated to `mask = 2 ^ J - 1`. -/
def bitAt (x i : Nat) : Nat := (x >>> i) &&& 1

private theorem bitAt_eq_toNat (x i : Nat) : bitAt x i = (x.testBit i).toNat := by
  unfold bitAt Nat.testBit
  have h : (x >>> i) &&& 1 = (x >>> i) % 2 := Nat.and_one_is_mod _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem xor_bit_eq (a b : Bool) : a.toNat ^^^ b.toNat = (xor a b).toNat := by
  cases a <;> cases b <;> rfl

/-- Fast bit-packed post-cutoff `GValid` extension counter. Given `cw` holding bits `c H, c (H+1), …`,
`cur` holding the low `fuel` bits of `orb c X H`, and the previous two kicks `k2, k1` and center
bit `c1`, counts how many consecutive steps (`< fuel`) satisfy `stepKickOK`. -/
def findExtraFast (mask : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, _, e => e
  | fuel + 1, cw, cur, k2, k1, c1, e =>
    let c0 := cw &&& 1
    let cNext := (cw >>> 1) &&& 1
    let k0 := (cur &&& 1) ^^^ c0 ^^^ cNext
    let ok1 := k0 == 0 || c0 == 0
    let ok2 := k1 == 0 || c0 == 1 || k0 == 1
    let ok3 := k2 == 0 || c1 == 0 || k0 == 0
    if ok1 && ok2 && ok3 then
      let cur' := ((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| c0))) &&& mask
      findExtraFast mask fuel (cw >>> 1) cur' k1 k0 c0 (e + 1)
    else e

private theorem findExtraFast_ge (mask : Nat) :
    ∀ fuel cw cur k2 k1 c1 acc, acc ≤ findExtraFast mask fuel cw cur k2 k1 c1 acc
  | 0, _, _, _, _, _, _ => Nat.le_refl _
  | fuel + 1, cw, cur, k2, k1, c1, acc => by
    unfold findExtraFast
    dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ acc) (findExtraFast_ge mask fuel _ _ _ _ _ (acc + 1))
    · exact Nat.le_refl _

private theorem testBit_and_pow_sub_one (x J i : Nat) :
    (x &&& (2 ^ J - 1)).testBit i = (decide (i < J) && x.testBit i) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem fast_L_testBit (cur : Nat) (b : Bool) (J i : Nat) (hi : i < J) :
    ((((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| b.toNat))) &&& (2 ^ J - 1))).testBit i =
      (L b cur).testBit i := by
  rw [testBit_and_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
  rw [testBit_L, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.add_comm 1 i]
  cases i with
  | zero => cases b <;> simp [rn]
  | succ j =>
    have hb : b.toNat.testBit (j + 1) = false := by
      cases b
      · exact Nat.zero_testBit _
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hb, rn]

/-- Soundness of `findExtraFast`: whenever it terminates before exhausting `fuel` (i.e. returns
`e < acc + fuel`), `GValid c X (H + (e - acc))` holds and `GValid c X (H + (e - acc) + 1)` fails. -/
private theorem findExtraFast_sound (c : Nat → Bool) (X J : Nat) :
    ∀ fuel H cw cur k2 k1 c1 acc e,
      2 ≤ H →
      fuel ≤ J →
      GValid c X H →
      (∀ i, i < fuel → cur.testBit i = (orb c X H).testBit i) →
      (∀ i, i < fuel + 1 → cw.testBit i = c (H + i)) →
      k2 = (kick c X (H - 2)).toNat →
      k1 = (kick c X (H - 1)).toNat →
      c1 = (c (H - 1)).toNat →
      findExtraFast (2 ^ J - 1) fuel cw cur k2 k1 c1 acc = e →
      e < acc + fuel →
      GValid c X (H + (e - acc)) ∧ ¬ GValid c X (H + (e - acc) + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro H cw cur k2 k1 c1 acc e _ _ _ _ _ _ _ _ he hlt
    unfold findExtraFast at he
    omega
  | succ fuel ih =>
    intro H cw cur k2 k1 c1 acc e hH hJ hv hcur hcw hk2 hk1 hc1 he hlt
    have hc0 : (cw &&& 1) = (c H).toNat := by
      have h0 : cw &&& 1 = bitAt cw 0 := by simp [bitAt]
      rw [h0, bitAt_eq_toNat, hcw 0 (by omega), Nat.add_zero]
    have hcNext : ((cw >>> 1) &&& 1) = (c (H + 1)).toNat := by
      change bitAt cw 1 = (c (H + 1)).toNat
      rw [bitAt_eq_toNat, hcw 1 (by omega)]
    have htr0 : (cur &&& 1) = (tr c X H).toNat := by
      have h0 : cur &&& 1 = bitAt cur 0 := by simp [bitAt]
      rw [h0, bitAt_eq_toNat, hcur 0 (by omega)]; rfl
    have hk0 : ((cur &&& 1) ^^^ (cw &&& 1) ^^^ ((cw >>> 1) &&& 1)) = (kick c X H).toNat := by
      rw [htr0, hc0, hcNext, xor_bit_eq, xor_bit_eq]
      rfl
    have hok_eq :
        (((kick c X H).toNat == 0 || (c H).toNat == 0) &&
         ((kick c X (H - 1)).toNat == 0 || (c H).toNat == 1 || (kick c X H).toNat == 1) &&
         ((kick c X (H - 2)).toNat == 0 || (c (H - 1)).toNat == 0 || (kick c X H).toNat == 0)) =
        stepKickOK (c (H - 1)) (c H) (kick c X (H - 2)) (kick c X (H - 1)) (kick c X H) := by
      unfold stepKickOK
      cases c (H - 1) <;> cases c H <;> cases kick c X (H - 2) <;>
        cases kick c X (H - 1) <;> cases kick c X H <;> rfl
    have hstep_def : findExtraFast (2 ^ J - 1) (fuel + 1) cw cur k2 k1 c1 acc =
        if stepKickOK (c (H - 1)) (c H) (kick c X (H - 2)) (kick c X (H - 1)) (kick c X H) then
          findExtraFast (2 ^ J - 1) fuel (cw >>> 1)
            (((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| (c H).toNat))) &&& (2 ^ J - 1))
            (kick c X (H - 1)).toNat (kick c X H).toNat (c H).toNat (acc + 1)
        else acc := by
      have hunf : findExtraFast (2 ^ J - 1) (fuel + 1) cw cur k2 k1 c1 acc =
          let c0 := cw &&& 1
          let cNext := (cw >>> 1) &&& 1
          let k0 := (cur &&& 1) ^^^ c0 ^^^ cNext
          let ok1 := k0 == 0 || c0 == 0
          let ok2 := k1 == 0 || c0 == 1 || k0 == 1
          let ok3 := k2 == 0 || c1 == 0 || k0 == 0
          if ok1 && ok2 && ok3 then
            let cur' := ((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| c0))) &&& (2 ^ J - 1)
            findExtraFast (2 ^ J - 1) fuel (cw >>> 1) cur' k1 k0 c0 (acc + 1)
          else acc := rfl
      rw [hunf]
      dsimp only
      rw [hk0, hc0, hk1, hk2, hc1, hok_eq]
    cases hok : stepKickOK (c (H - 1)) (c H) (kick c X (H - 2)) (kick c X (H - 1)) (kick c X H)
    · have hres : e = acc := by rw [← he, hstep_def, hok]; rfl
      rw [hres, Nat.sub_self, Nat.add_zero]
      refine ⟨hv, fun hv1 => ?_⟩
      have h2 := (gvalid_succ_iff c X H hH).mp hv1
      rw [hok] at h2
      cases h2.2
    · have hres : findExtraFast (2 ^ J - 1) fuel (cw >>> 1)
          (((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| (c H).toNat))) &&& (2 ^ J - 1))
          (kick c X (H - 1)).toNat (kick c X H).toNat (c H).toNat (acc + 1) = e := by
        rw [← he, hstep_def, hok]; rfl
      have hv1 : GValid c X (H + 1) := (gvalid_succ_iff c X H hH).mpr ⟨hv, hok⟩
      have hcur' : ∀ i, i < fuel →
          ((((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| (c H).toNat))) &&& (2 ^ J - 1))).testBit i =
            (orb c X (H + 1)).testBit i := by
        intro i hi
        rw [fast_L_testBit cur (c H) J i (by omega)]
        show (L (c H) cur).testBit i = (L (c H) (orb c X H)).testBit i
        rw [testBit_L, testBit_L]
        cases i with
        | zero => rw [hcur 1 (by omega), hcur 0 (by omega)]; rfl
        | succ j =>
          show xor (cur.testBit (j + 2)) (cur.testBit (j + 1) || cur.testBit j) =
               xor ((orb c X H).testBit (j + 2)) ((orb c X H).testBit (j + 1) || (orb c X H).testBit j)
          rw [hcur (j + 2) (by omega), hcur (j + 1) (by omega), hcur j (by omega)]
      have hcw' : ∀ i, i < fuel + 1 → (cw >>> 1).testBit i = c (H + 1 + i) := by
        intro i hi
        rw [Nat.testBit_shiftRight, hcw (1 + i) (by omega)]
        congr 1; omega
      have hge : acc + 1 ≤ e := by
        rw [← hres]
        exact findExtraFast_ge (2 ^ J - 1) fuel _ _ _ _ _ (acc + 1)
      have hrec := ih (H + 1) (cw >>> 1)
        (((cur >>> 1) ^^^ (cur ||| ((cur <<< 1) ||| (c H).toNat))) &&& (2 ^ J - 1))
        (kick c X (H - 1)).toNat (kick c X H).toNat (c H).toNat (acc + 1) e
        (by omega) (by omega) hv1 hcur' hcw'
        (by simp) (by simp) (by simp) hres (by omega)
      have hidx : H + (e - acc) = (H + 1) + (e - (acc + 1)) := by omega
      rw [hidx]
      exact hrec

/-! ### Step-function truncation identities -/

/-- Truncating `row9` to `n` bits equals truncating it to `9 * ((n + 1) / 9)` bits. -/
theorem trunc_row9_eq_mul (n : Nat) : trunc row9 n = trunc row9 (9 * ((n + 1) / 9)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold trunc
  rw [testBit_enc, testBit_enc]
  unfold row9
  by_cases h : i % 9 = 7
  · simp only [h, beq_self_eq_true, Bool.and_true]
    have hiff : i < n ↔ i < 9 * ((n + 1) / 9) := by omega
    by_cases hlt : i < n
    · simp [hlt, hiff.mp hlt]
    · simp [hlt, mt hiff.mpr hlt]
  · have hf : (i % 9 == 7) = false := beq_false_of_ne h
    simp [hf]

/-- Truncating `row14` to `n` bits equals truncating it to `14 * (n / 14)` bits. -/
theorem trunc_row14_eq_mul (n : Nat) : trunc row14 n = trunc row14 (14 * (n / 14)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold trunc
  rw [testBit_enc, testBit_enc]
  unfold row14
  by_cases h : i % 14 = 13
  · simp only [h, beq_self_eq_true, Bool.and_true]
    have hiff : i < n ↔ i < 14 * (n / 14) := by omega
    by_cases hlt : i < n
    · simp [hlt, hiff.mp hlt]
    · simp [hlt, mt hiff.mpr hlt]
  · have hf : (i % 14 == 13) = false := beq_false_of_ne h
    simp [hf]

/-! ### Exact survival horizon for `row14` beside `c14` (period `1428`, block period `1632`) -/

def col14_0 : Nat := W14
def col14_1 : Nat := S14
def col14_2 : Nat := 7360332780952894793898291182254042160279300558913183538196915549035396402592632953783775527280717711282047372579405332998315473001794878127743610869182749251495138850401352891721393509645852895060368272609822522964200336223078583098203825277238085741838589899149518575240661090267010492330022787300975991138668203750532182931283962714894710693749059727398229097486558939850088660996129278214076546684117165659592542091025346496748
def col14_3 : Nat := 3754351379779785974448631163818724484151895760170827373540488548162188770853036668984788129549614801901585975287403943386284138524987258303946195619194551384891534724328238388417262091471923261525104516330676732646681283622645174240206928141145337560766945237052162689998012932032119566463454462251821115838725226402433590001835664474945249035938579110386018559661428211982863836939532870133166355319097999751489603568383393958552
def col14_4 : Nat := 5491360518666504554389701485702216731633924998627378683846178459457154710222334686115444523540674763925153967318124842068596056820147766081473806267150194036066978648259012473549327863439539669368056770755883914315714503336691202155250933992980833924638654845236845269908810040539454567180296422140673863882470721230487992916642945476631881014075500148951523877339122933794110653738681431997706445123463368709963299237576430440368
def col14_5 : Nat := 6608319778638988497873860129404325913652092864483759644301503920840486650796436311835964043932287224107361057451764188063691343767390303115541756085282135954403774330173271004002921458282876766503363786869783172488121807573224404074405860212382709509387226343054019335350300284799254938869438933831336528993142024850488567625066261624579013773527544643874876259078015730117857237342855448791828380368840695445719817837234720024672
def col14_6 : Nat := 4124293936282609784005417711533108930914121611280032111832181960045807698321189955603807567810576303133669911451799746143393095321263859192142051979486001512863751486290939139442379828631883363947172063077974440435308418432692714222702506123107016508098578308483238600989662761209250484861710283410724268825822691802207716807020576880977328346992684596642365429801274091245016068870924079758536533684676212123500261744501578038208
def col14_7 : Nat := 4901924075948343490817540424498644429198503917914137464112865246772064395715408039953842389387482725463950360235654541142193787606543223099905071942839415481883396853339192291370531766644256369400304420148619361263080217126068334188507851670601011595396225543098374242939576828029804566506496471122576906644792649286144651451861555334433613558846710965007513817410546250174472516284721783319806098018632954272806754337562140820992
def col14_8 : Nat := 7269359344208572851654449003554917753462732710763959102431297071145145021427694246909490079642833634964303736928304490607894936130282720942226327014467127397226106870816778583398840283463370950889150040419326195882259251502868086258624883023619711337834967089570984630200018669458296137434451879572421077211665892238630414277998737252122752006396174388953663411390817168249674979679519223792381516140699470179104244003697276148928
def col14_9 : Nat := 3937964528280980370975562331655468254919745719538685745854251842568104283089639299912327136447109690350470784911436892677570156498164363218356276499311819552249284658741617551832396441468974598787109338317077247778552849778511485737389391935143388965317974483957617620326998617247754944420953531150039858247352881112232210698598285334452191270020456848974205775141090416751041679697846257965391618148731962982331284008568534904992
def col14_10 : Nat := 5465619403903986512092413449035982234019035954063571741759997929098398775465610286165082229474810014887611173552340427395898840240161606320088008573008269722210261917588621882292689036017043549381900557875991671168170674399812862025002255078007084486623961157826845591540789338050659303305387564388567532432210437971166124992808560236977771536911568215773106553095610618214449535813368107787312435387521527149940377917465986901168
def col14_11 : Nat := 6550865398708051602440445800018220558923127718630274222939290420172804177498710906118047959819047401626608985567473366631811519664379084906739534656545491724412780176716568772252888543634741086743837594156127966571530418700579762555761168914476663641234465484308651690211489602799147272266808914850454413160290906159553850290874398121303162469268439343939836505205834888177987651413927565137457638474720920083567361348370766292712
def col14_12 : Nat := 4092583822141895738458102562678304808097041903249117173628219897715555652605167546280718702306870255489292366272544850173147846393324247966394038571559050767418078115846159990498660610395899217859299127973960633699175041632776487031067502868281600451465640020812835203690546998481218627883883648866769257638621506088501648796594732638874636021726718818375399727792990073048678838587733393400241631331878296967590208337739413886348
def col14_13 : Nat := 4969505325163812650377380287978449029454057957070041668613497447315070979073440063971086343496553489558768080604981298635726534334219473771842530208495843324380812653721804920070624253387784563598342299550305634260855921212292694457926843087439239431292062542061202350866408863101848500072778083338933759152048712344286056950173388067742795226066026199733955162699054971373081963097734031851706123917581492566047048727289843662122
def P14_lit : Nat := 54070825460127848893619285483472991785793634638751319082041563477117322544990695079667336825449842536484724878194772820641375155151357624899205331976349911615275084691558917363003734601923979591153640180523467414870239697591685543506586060418052101233481437429217087584797096189953066168634484761998698182580655575452322168246256479065162287001976258760196629229235948718135365437265749976885018002719905582237630549521669855466924599070753517782273776508446321296340670208023680139364791201448154254951973966658001892272930927802665154111670849909339195893480300050337328844150175626355687820378188019125462072703631832912467856905184543398474857847460265069896834082039014267320033288380185834074882304599402552728956283200305418841977622422745969137739897096677259728517881328085479127807144897679296988750714565241946025287576473360047500889222409520309051

private def col14 : Nat → Nat
  | 0 => col14_0
  | 1 => col14_1
  | 2 => col14_2
  | 3 => col14_3
  | 4 => col14_4
  | 5 => col14_5
  | 6 => col14_6
  | 7 => col14_7
  | 8 => col14_8
  | 9 => col14_9
  | 10 => col14_10
  | 11 => col14_11
  | 12 => col14_12
  | _ => col14_13

private theorem testBit_or_shiftLeft_period (W Q t : Nat)
    (hW : W >>> Q = 0) (ht : t < 2 * Q) :
    (W ||| (W <<< Q)).testBit t = W.testBit (t % Q) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : t < Q
  · have hge : ¬ Q ≤ t := by omega
    simp [hge, Nat.mod_eq_of_lt hlt]
  · have hge : Q ≤ t := by omega
    have h0 : W.testBit t = false := by
      have hdiv : W / 2 ^ Q = 0 := by rwa [← Nat.shiftRight_eq_div_pow]
      have hWlt : W < 2 ^ Q := by
        exact Nat.lt_of_not_le fun hc => by
          have hpos : 0 < W / 2 ^ Q := Nat.div_pos hc (Nat.pow_pos (by decide))
          omega
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hWlt (Nat.pow_le_pow_right (by decide) hge))
    have hmod : t % Q = t - Q := by
      have hsplit : t = (t - Q) + Q := by omega
      calc t % Q = ((t - Q) + Q) % Q := by rw [← hsplit]
        _ = (t - Q) % Q := Nat.add_mod_right _ _
        _ = t - Q := Nat.mod_eq_of_lt (by omega)
    simp [hge, h0, hmod]

private theorem P14_lit_eq : P14_lit = (W14 ||| (W14 <<< 1428)) := by decide +kernel
private theorem W14_hi : W14 >>> 1428 = 0 := by decide +kernel
private theorem S14_hi : S14 >>> 1428 = 0 := by decide +kernel

private theorem hP14_bits (t : Nat) (ht : t < 2856) :
    (W14 ||| (W14 <<< 1428)).testBit t = c14 t :=
  testBit_or_shiftLeft_period W14 1428 t W14_hi ht

private theorem hB14_bits (t : Nat) (ht : t < 2856) :
    (S14 ||| (S14 <<< 1428)).testBit t = s14 t :=
  testBit_or_shiftLeft_period S14 1428 t S14_hi ht

private theorem P14_lit_testBit (t : Nat) (ht : t < 1455) : P14_lit.testBit t = c14 t := by
  rw [P14_lit_eq]
  exact hP14_bits t (by omega)

private theorem u_c14_depth_periodic : ∀ d t, u c14 s14 (d + 14) t = u c14 s14 d t :=
  crystal c14 s14 14 1428 1444 (W14 ||| (W14 <<< 1428)) (S14 ||| (S14 <<< 1428)) (by decide)
    (by decide) c14_period (fun t => by unfold s14; rw [Nat.add_mod_right])
    (fun t ht => hP14_bits t (by omega)) (fun t ht => hB14_bits t (by omega))
    (by decide +kernel) (by decide +kernel)

private theorem u_c14_time_periodic (d t : Nat) : u c14 s14 d (t + 1428) = u c14 s14 d t :=
  (u_time_periodic c14 s14 1428 c14_period (fun t => by unfold s14; rw [Nat.add_mod_right]) d).1 t

private theorem col14_mod_eq :
    ∀ d, d < 14 → col14 d % 2 ^ 1428 = (cols (W14 ||| (W14 <<< 1428)) (S14 ||| (S14 <<< 1428)) d).1 % 2 ^ 1428 := by
  decide +kernel

private theorem col14_testBit (d : Nat) (hd : d < 14) (t : Nat) :
    (col14 d).testBit (t % 1428) = u c14 s14 d t := by
  have hcs := (cols_spec c14 s14 1444 _ _
    (fun τ hτ => hP14_bits τ (by omega)) (fun τ hτ => hB14_bits τ (by omega)) d).1 (t % 1428) (by omega)
  rw [testBit_of_mod_eq (col14_mod_eq d hd) (Nat.mod_lt _ (by decide)), hcs]
  exact (periodic_mod (f := fun τ => u c14 s14 d τ) (u_c14_time_periodic d) t).symm

private theorem orbF_row14_eq_u (t i : Nat) :
    orbF c14 row14 t i = u c14 s14 ((i + 1) % 14) t := by
  have hrow : (fun j => u c14 s14 (j + 1) 0) = row14 := funext row14_sideways
  rw [← hrow, orbF_sideways]
  exact periodic_mod (f := fun d => u c14 s14 d t) (fun d => u_c14_depth_periodic d t) (i + 1)

/-- Bit-packed 24-bit diagonal step for `row14`. -/
def diagStep24N (w b1 b2 : Nat) : Nat :=
  (w ^^^ (((w <<< 1) ||| b1) ||| ((w <<< 2) ||| (b1 <<< 1) ||| b2))) &&& 16777215

private theorem diagStep24N_eq (w : Nat) (b1 b2 : Bool) :
    diagStep24N w b1.toNat b2.toNat = diagStep 24 w b1 b2 := by
  unfold diagStep24N diagStep
  rw [show (16777215 : Nat) = 2 ^ 24 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- One 14-step diagonal block transition for `row14` at width `24`. -/
def block14Step (p w : Nat) : Nat × Nat :=
  let w := diagStep24N w (bitAt col14_0 p) (bitAt col14_13 p)
  let w := diagStep24N w (bitAt col14_13 (p + 1)) (bitAt col14_12 (p + 1))
  let w := diagStep24N w (bitAt col14_12 (p + 2)) (bitAt col14_11 (p + 2))
  let w := diagStep24N w (bitAt col14_11 (p + 3)) (bitAt col14_10 (p + 3))
  let w := diagStep24N w (bitAt col14_10 (p + 4)) (bitAt col14_9 (p + 4))
  let w := diagStep24N w (bitAt col14_9 (p + 5)) (bitAt col14_8 (p + 5))
  let w := diagStep24N w (bitAt col14_8 (p + 6)) (bitAt col14_7 (p + 6))
  let w := diagStep24N w (bitAt col14_7 (p + 7)) (bitAt col14_6 (p + 7))
  let w := diagStep24N w (bitAt col14_6 (p + 8)) (bitAt col14_5 (p + 8))
  let w := diagStep24N w (bitAt col14_5 (p + 9)) (bitAt col14_4 (p + 9))
  let w := diagStep24N w (bitAt col14_4 (p + 10)) (bitAt col14_3 (p + 10))
  let w := diagStep24N w (bitAt col14_3 (p + 11)) (bitAt col14_2 (p + 11))
  let w := diagStep24N w (bitAt col14_2 (p + 12)) (bitAt col14_1 (p + 12))
  let w := diagStep24N w (bitAt col14_1 (p + 13)) (bitAt col14_0 (p + 13))
  let p' := p + 14
  (if p' == 1428 then 0 else p', w)

/-- Iterating `block14Step` for `n` blocks. -/
def iterBlock14 : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | n + 1, st => iterBlock14 n (block14Step st.1 st.2)

/-- Exact post-`14 * k` survival extension computed from the `24`-bit diagonal state `(p, w)` at
time `14 * k`. -/
def extra14FromState (p w : Nat) : Nat :=
  let t2 := if p == 0 then 1426 else p - 2
  let t1 := if p == 0 then 1427 else p - 1
  let c2 := bitAt W14 t2
  let c1 := bitAt W14 t1
  let cw := (P14_lit >>> p) &&& 33554431
  let c0 := cw &&& 1
  let k2 := bitAt S14 t2 ^^^ c2 ^^^ c1
  let k1 := bitAt S14 t1 ^^^ c1 ^^^ c0
  findExtraFast 16777215 24 cw w k2 k1 c1 0

/-- Exact post-`14 * k` survival extension as a `1632`-periodic function of `r = k - 1`. -/
def extra14 (r : Nat) : Nat :=
  let st := iterBlock14 (r % 1632 + 1) (0, 0)
  extra14FromState st.1 st.2

/-- Exact periodic computable `GValid` survival horizon of `trunc row14 n` beside `c14`. -/
def survival14 (n : Nat) : Nat :=
  if n < 14 then 13
  else 14 * (n / 14) + extra14 ((n / 14 - 1) % 1632)

private def checkAll14Loop : Nat → Nat → Nat → Nat → Bool
  | 0, _, p, w => p == 0 && w == 0
  | n + 1, idx, p, w =>
    let st := block14Step p w
    let e := extra14FromState st.1 st.2
    let okBounds := 13 ≤ e && e ≤ 23
    let okMin := idx != 0 || e == 13
    let okMax := idx != 700 || e == 23
    if okBounds && okMin && okMax then
      checkAll14Loop n (idx + 1) st.1 st.2
    else false

private theorem checkAll14_ok : checkAll14Loop 1632 0 0 0 = true := by decide +kernel

private theorem checkAll14Loop_spec :
    ∀ n idx p w, checkAll14Loop n idx p w = true →
      iterBlock14 n (p, w) = (0, 0) ∧
      ∀ j, j < n →
        let st := iterBlock14 (j + 1) (p, w)
        let e := extra14FromState st.1 st.2
        13 ≤ e ∧ e ≤ 23 ∧ (idx + j = 0 → e = 13) ∧ (idx + j = 700 → e = 23) := by
  intro n
  induction n with
  | zero =>
    intro idx p w h
    simp only [checkAll14Loop, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨by simp [iterBlock14, h.1, h.2], fun j hj => by omega⟩
  | succ n ih =>
    intro idx p w h
    unfold checkAll14Loop at h
    dsimp only at h
    split at h
    · next hcond =>
      have ⟨hEnd, hRest⟩ := ih (idx + 1) (block14Step p w).1 (block14Step p w).2 h
      refine ⟨hEnd, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [iterBlock14, Nat.add_zero]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq] at hcond
        refine ⟨hcond.1.1.1, hcond.1.1.2, fun h0 => ?_, fun h700 => ?_⟩
        · rcases hcond.1.2 with hne | heq
          · exact absurd h0 hne
          · exact heq
        · rcases hcond.2 with hne | heq
          · exact absurd h700 hne
          · exact heq
      | succ j =>
        have hr := hRest j (by omega)
        simpa [iterBlock14, show idx + 1 + j = idx + (j + 1) by omega] using hr
    · cases h

private theorem iterBlock14_period_base : iterBlock14 1632 (0, 0) = (0, 0) :=
  (checkAll14Loop_spec 1632 0 0 0 checkAll14_ok).1

private theorem iterBlock14_add (a b : Nat) (st : Nat × Nat) :
    iterBlock14 (a + b) st = iterBlock14 b (iterBlock14 a st) := by
  induction a generalizing st with
  | zero => simp [iterBlock14]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ih (block14Step st.1 st.2)

private theorem iterBlock14_mod (k : Nat) :
    iterBlock14 k (0, 0) = iterBlock14 (k % 1632) (0, 0) := by
  have hmul : ∀ q, iterBlock14 (1632 * q) (0, 0) = (0, 0) := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, iterBlock14_add, ih, iterBlock14_period_base]
  conv => lhs; rw [← Nat.div_add_mod k 1632]
  rw [iterBlock14_add, hmul]

private theorem iterBlock14_succ_mod (k : Nat) (hk : 1 ≤ k) :
    iterBlock14 k (0, 0) = iterBlock14 ((k - 1) % 1632 + 1) (0, 0) := by
  have h1 : k = (k - 1) + 1 := by omega
  rw [iterBlock14_mod k]
  by_cases hlast : (k - 1) % 1632 = 1631
  · have hkm : k % 1632 = 0 := by omega
    rw [hkm, hlast, iterBlock14_period_base]; rfl
  · have hkm : k % 1632 = (k - 1) % 1632 + 1 := by omega
    rw [hkm]

private theorem extra14_props (r : Nat) :
    13 ≤ extra14 r ∧ extra14 r ≤ 23 := by
  have h := (checkAll14Loop_spec 1632 0 0 0 checkAll14_ok).2 (r % 1632) (Nat.mod_lt _ (by decide))
  exact ⟨h.1, h.2.1⟩

private theorem extra14_zero : extra14 0 = 13 :=
  ((checkAll14Loop_spec 1632 0 0 0 checkAll14_ok).2 0 (by decide)).2.2.1 rfl

private theorem extra14_700 : extra14 700 = 23 :=
  ((checkAll14Loop_spec 1632 0 0 0 checkAll14_ok).2 700 (by decide)).2.2.2 rfl

private theorem diagRun_c14_step (k m r : Nat) (hm : m < k) (hr : r < 14) :
    diagRun c14 row14 (14 * k) 24 (14 * m + r + 1) =
      diagStep24N (diagRun c14 row14 (14 * k) 24 (14 * m + r))
        (bitAt (col14 ((14 - r) % 14)) ((14 * m) % 1428 + r))
        (bitAt (col14 ((13 - r) % 14)) ((14 * m) % 1428 + r)) := by
  unfold diagRun
  simp only [diagRunFrom]
  rw [bitAt_eq_toNat, bitAt_eq_toNat, diagStep24N_eq]
  have hp_lt : (14 * m) % 1428 + r < 1428 := by
    have hdiv : 14 ∣ (14 * m) % 1428 := by
      have : (14 * m) % 1428 = 14 * (m % 102) := by omega
      omega
    omega
  have ht_mod : (14 * m + r) % 1428 = (14 * m) % 1428 + r := by
    have h1 : ((14 * m) % 1428 + r) % 1428 = ((14 * m) % 1428 % 1428 + r % 1428) % 1428 :=
      Nat.add_mod _ _ _
    rw [Nat.mod_mod] at h1
    rw [Nat.add_mod, ← h1, Nat.mod_eq_of_lt hp_lt]
  have hb1 : orbF c14 row14 (14 * m + r) (14 * k - (14 * m + r) - 1) =
      (col14 ((14 - r) % 14)).testBit ((14 * m) % 1428 + r) := by
    rw [← ht_mod, col14_testBit _ (Nat.mod_lt _ (by decide)), orbF_row14_eq_u]
    congr 1
    have hsub : 14 * k - (14 * m + r) - 1 + 1 = (14 - r) + 14 * (k - m - 1) := by omega
    rw [hsub, Nat.mul_comm 14, Nat.add_mul_mod_self_right]
  have hb2 : (if 2 ≤ 14 * k - (14 * m + r) then
      orbF c14 row14 (14 * m + r) (14 * k - (14 * m + r) - 2) else c14 (14 * m + r)) =
      (col14 ((13 - r) % 14)).testBit ((14 * m) % 1428 + r) := by
    rw [← ht_mod, col14_testBit _ (Nat.mod_lt _ (by decide))]
    by_cases h2 : 2 ≤ 14 * k - (14 * m + r)
    · simp only [h2, ↓reduceIte]
      rw [orbF_row14_eq_u]
      congr 1
      have hsub : 14 * k - (14 * m + r) - 2 + 1 = (13 - r) + 14 * (k - m - 1) := by omega
      rw [hsub, Nat.mul_comm 14, Nat.add_mul_mod_self_right]
    · simp only [h2, ↓reduceIte]
      have hr13 : r = 13 := by omega
      subst hr13
      rfl
  rw [hb1, hb2]

private theorem diagRun_c14_iter (k : Nat) :
    ∀ m, m ≤ k →
      ((14 * m) % 1428, diagRun c14 row14 (14 * k) 24 (14 * m)) = iterBlock14 m (0, 0) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    rw [show iterBlock14 (m + 1) (0, 0) =
        block14Step (iterBlock14 m (0, 0)).1 (iterBlock14 m (0, 0)).2 by
      rw [show m + 1 = m + 1 from rfl, iterBlock14_add]; rfl]
    rw [← hprev]
    have h14 : 14 * (m + 1) = 14 * m + 13 + 1 := by omega
    rw [h14]
    rw [diagRun_c14_step k m 13 (by omega) (by decide)]
    rw [diagRun_c14_step k m 12 (by omega) (by decide)]
    rw [diagRun_c14_step k m 11 (by omega) (by decide)]
    rw [diagRun_c14_step k m 10 (by omega) (by decide)]
    rw [diagRun_c14_step k m 9 (by omega) (by decide)]
    rw [diagRun_c14_step k m 8 (by omega) (by decide)]
    rw [diagRun_c14_step k m 7 (by omega) (by decide)]
    rw [diagRun_c14_step k m 6 (by omega) (by decide)]
    rw [diagRun_c14_step k m 5 (by omega) (by decide)]
    rw [diagRun_c14_step k m 4 (by omega) (by decide)]
    rw [diagRun_c14_step k m 3 (by omega) (by decide)]
    rw [diagRun_c14_step k m 2 (by omega) (by decide)]
    rw [diagRun_c14_step k m 1 (by omega) (by decide)]
    rw [diagRun_c14_step k m 0 (by omega) (by decide)]
    unfold block14Step
    have hphase : (14 * (m + 1)) % 1428 =
        if (14 * m) % 1428 + 14 == 1428 then 0 else (14 * m) % 1428 + 14 := by
      have hm102 : (14 * m) % 1428 = 14 * (m % 102) := by omega
      have hsucc : (14 * (m + 1)) % 1428 = 14 * ((m + 1) % 102) := by omega
      rw [hm102, hsucc]
      by_cases h101 : m % 102 = 101
      · simp [h101, show (m + 1) % 102 = 0 by omega]
      · have hne : (14 * (m % 102) + 14 == 1428) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hsucc' : (m + 1) % 102 = m % 102 + 1 := by omega
        omega
    rw [← h14, hphase]
    rfl

private theorem gvalid_zero_c14 : GValid c14 0 13 ∧ ¬ GValid c14 0 14 := by
  constructor
  · intro t ht; revert t; decide +kernel
  · intro hv
    have h := (hv 13 (by decide)).1
    have hk : kick c14 0 13 = true := by decide
    have hc : c14 13 = true := by decide
    rw [h hk] at hc
    cases hc

private theorem trunc_row14_mul_exact (k : Nat) (hk : 1 ≤ k) :
    let X := trunc row14 (14 * k)
    let e := extra14 ((k - 1) % 1632)
    GValid c14 X (14 * k + e) ∧ ¬ GValid c14 X (14 * k + e + 1) := by
  intro X e
  have hst := diagRun_c14_iter k k (Nat.le_refl _)
  have hmod : orb c14 X (14 * k) % 2 ^ 24 = diagRun c14 row14 (14 * k) 24 (14 * k) :=
    orb_mod_two_pow_of_init c14 row14 X (14 * k) 24 0
      (fun i hi => testBit_trunc row14 (14 * k) i hi)
      (fun j _ => by
        rw [Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (trunc_lt row14 (14 * k)) (Nat.pow_le_pow_right (by decide) (by omega))))
  have hst_mod : ((14 * k) % 1428, orb c14 X (14 * k) % 2 ^ 24) =
      iterBlock14 ((k - 1) % 1632 + 1) (0, 0) := by
    rw [hmod, hst, iterBlock14_succ_mod k hk]
  have hp : (iterBlock14 ((k - 1) % 1632 + 1) (0, 0)).1 = (14 * k) % 1428 :=
    congrArg Prod.fst hst_mod.symm
  have hw : (iterBlock14 ((k - 1) % 1632 + 1) (0, 0)).2 = orb c14 X (14 * k) % 2 ^ 24 :=
    congrArg Prod.snd hst_mod.symm
  have he_def : e = extra14FromState ((14 * k) % 1428) (orb c14 X (14 * k) % 2 ^ 24) := by
    dsimp only [e, extra14]
    rw [Nat.mod_mod, hp, hw]
  have he_lt : e < 24 := by
    have := (extra14_props ((k - 1) % 1632)).2
    omega
  let p := (14 * k) % 1428
  let w := orb c14 X (14 * k) % 2 ^ 24
  have ht2 : (if p == 0 then 1426 else p - 2) = (14 * k - 2) % 1428 := by
    have hp_div : 14 ∣ p := by omega
    by_cases hp0 : p = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte]; omega
    · have hp14 : 14 ≤ p := by omega
      simp only [beq_iff_eq, hp0, ↓reduceIte]; omega
  have ht1 : (if p == 0 then 1427 else p - 1) = (14 * k - 1) % 1428 := by
    have hp_div : 14 ∣ p := by omega
    by_cases hp0 : p = 0
    · simp only [hp0, beq_self_eq_true, ↓reduceIte]; omega
    · have hp14 : 14 ≤ p := by omega
      simp only [beq_iff_eq, hp0, ↓reduceIte]; omega
  have htr_agree : ∀ t, t < 14 * k → tr c14 X t = s14 t := by
    intro t ht
    unfold tr
    rw [orb_agree c14 X row14 t (14 * k) (fun i hi => testBit_trunc row14 (14 * k) i hi) 0 (by omega)]
    rw [orbF_row14_eq_u]
    rfl
  have hcw_spec : ∀ i, i < 25 → ((P14_lit >>> p) &&& 33554431).testBit i = c14 (14 * k + i) := by
    intro i hi
    rw [show (33554431 : Nat) = 2 ^ 25 - 1 by rfl, testBit_and_pow_sub_one]
    simp only [hi, decide_true, Bool.true_and]
    rw [Nat.testBit_shiftRight, P14_lit_testBit (p + i) (by omega)]
    unfold c14
    have hmod_eq : (p + i) % 1428 = (14 * k + i) % 1428 := by
      dsimp only [p]; rw [Nat.add_mod ((14 * k) % 1428), Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]
  have hc0_eq : (((P14_lit >>> p) &&& 33554431) &&& 1) = (c14 (14 * k)).toNat := by
    simpa [bitAt] using (bitAt_eq_toNat _ 0).trans (by rw [hcw_spec 0 (by decide), Nat.add_zero])
  have hc2_eq : bitAt W14 (if p == 0 then 1426 else p - 2) = (c14 (14 * k - 2)).toNat := by
    rw [bitAt_eq_toNat, ht2]; rfl
  have hc1_eq : bitAt W14 (if p == 0 then 1427 else p - 1) = (c14 (14 * k - 1)).toNat := by
    rw [bitAt_eq_toNat, ht1]; rfl
  have hs2_eq : bitAt S14 (if p == 0 then 1426 else p - 2) = (tr c14 X (14 * k - 2)).toNat := by
    rw [bitAt_eq_toNat, ht2, htr_agree (14 * k - 2) (by omega)]; rfl
  have hs1_eq : bitAt S14 (if p == 0 then 1427 else p - 1) = (tr c14 X (14 * k - 1)).toNat := by
    rw [bitAt_eq_toNat, ht1, htr_agree (14 * k - 1) (by omega)]; rfl
  have hk2_eq :
      (bitAt S14 (if p == 0 then 1426 else p - 2) ^^^
       bitAt W14 (if p == 0 then 1426 else p - 2) ^^^
       bitAt W14 (if p == 0 then 1427 else p - 1)) = (kick c14 X (14 * k - 2)).toNat := by
    rw [hs2_eq, hc2_eq, hc1_eq, xor_bit_eq, xor_bit_eq]
    unfold kick
    rw [show 14 * k - 2 + 1 = 14 * k - 1 by omega]
  have hk1_eq :
      (bitAt S14 (if p == 0 then 1427 else p - 1) ^^^
       bitAt W14 (if p == 0 then 1427 else p - 1) ^^^
       (((P14_lit >>> p) &&& 33554431) &&& 1)) = (kick c14 X (14 * k - 1)).toNat := by
    rw [hs1_eq, hc1_eq, hc0_eq, xor_bit_eq, xor_bit_eq]
    unfold kick
    rw [show 14 * k - 1 + 1 = 14 * k by omega]
  have hcur_spec : ∀ i, i < 24 → w.testBit i = (orb c14 X (14 * k)).testBit i := by
    intro i hi
    dsimp only [w]
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  have he_eq : findExtraFast (2 ^ 24 - 1) 24 ((P14_lit >>> p) &&& 33554431) w
      (bitAt S14 (if p == 0 then 1426 else p - 2) ^^^
        bitAt W14 (if p == 0 then 1426 else p - 2) ^^^
        bitAt W14 (if p == 0 then 1427 else p - 1))
      (bitAt S14 (if p == 0 then 1427 else p - 1) ^^^
        bitAt W14 (if p == 0 then 1427 else p - 1) ^^^
        (((P14_lit >>> p) &&& 33554431) &&& 1))
      (bitAt W14 (if p == 0 then 1427 else p - 1)) 0 = e := by
    rw [show (2 ^ 24 - 1 : Nat) = 16777215 by rfl]
    exact he_def.symm
  have hsound := findExtraFast_sound c14 X 24 24 (14 * k)
    ((P14_lit >>> p) &&& 33554431) w
    (bitAt S14 (if p == 0 then 1426 else p - 2) ^^^
      bitAt W14 (if p == 0 then 1426 else p - 2) ^^^
      bitAt W14 (if p == 0 then 1427 else p - 1))
    (bitAt S14 (if p == 0 then 1427 else p - 1) ^^^
      bitAt W14 (if p == 0 then 1427 else p - 1) ^^^
      (((P14_lit >>> p) &&& 33554431) &&& 1))
    (bitAt W14 (if p == 0 then 1427 else p - 1))
    0 e (by omega) (Nat.le_refl _) (trunc_valid_c14 (14 * k))
    hcur_spec hcw_spec hk2_eq hk1_eq hc1_eq he_eq (by omega)
  simpa [Nat.sub_zero] using hsound

/-- Exact `GValid` survival of `trunc row14 n` up to `survival14 n`. -/
theorem trunc_row14_gvalid_exact (n : Nat) : GValid c14 (trunc row14 n) (survival14 n) := by
  rw [trunc_row14_eq_mul n]
  unfold survival14
  by_cases h : n < 14
  · simp only [h, ↓reduceIte, show n / 14 = 0 by omega, Nat.mul_zero]
    exact gvalid_zero_c14.1
  · simp only [h, ↓reduceIte]
    exact (trunc_row14_mul_exact (n / 14) (by omega)).1

/-- Exact failure of `trunc row14 n` at `survival14 n + 1`. -/
theorem trunc_row14_not_gvalid_succ (n : Nat) : ¬ GValid c14 (trunc row14 n) (survival14 n + 1) := by
  rw [trunc_row14_eq_mul n]
  unfold survival14
  by_cases h : n < 14
  · simp only [h, ↓reduceIte, show n / 14 = 0 by omega, Nat.mul_zero]
    exact gvalid_zero_c14.2
  · simp only [h, ↓reduceIte]
    exact (trunc_row14_mul_exact (n / 14) (by omega)).2

/-- Uniform sharp envelope for `survival14 n`: `n ≤ survival14 n ≤ n + 23` for every `n : Nat`. -/
theorem survival14_bounds (n : Nat) : n ≤ survival14 n ∧ survival14 n ≤ n + 23 := by
  unfold survival14
  by_cases h : n < 14
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have ⟨hlo, hhi⟩ := extra14_props ((n / 14 - 1) % 1632)
    omega

/-- The lower bound `survival14 n = n` is attained infinitely often. -/
theorem survival14_eq_self_infinitely_often : ∀ m, ∃ n ≥ m, survival14 n = n := by
  intro m
  let q := m / (14 * 1632) + 1
  let k := 1632 * q + 1
  let n := 14 * k + 13
  refine ⟨n, by omega, ?_⟩
  unfold survival14
  have hge : ¬ n < 14 := by omega
  have hdiv : n / 14 = k := by omega
  have hmod : (k - 1) % 1632 = 0 := by omega
  simp only [hge, ↓reduceIte, hdiv, hmod, extra14_zero]
  rfl

/-- The upper bound `survival14 n = n + 23` is attained infinitely often. -/
theorem survival14_eq_add_23_infinitely_often : ∀ m, ∃ n ≥ m, survival14 n = n + 23 := by
  intro m
  let q := m / (14 * 1632) + 1
  let k := 1632 * q + 701
  let n := 14 * k
  refine ⟨n, by omega, ?_⟩
  unfold survival14
  have hge : ¬ n < 14 := by omega
  have hdiv : n / 14 = k := by omega
  have hmod : (k - 1) % 1632 = 700 := by omega
  simp only [hge, ↓reduceIte, hdiv, hmod, extra14_700]
  rfl

/-- No truncation `trunc row14 n` survives `n + 24` steps beside `c14`. -/
theorem trunc_row14_not_gvalid_add_24 (n : Nat) : ¬ GValid c14 (trunc row14 n) (n + 24) := by
  intro hv
  have hle : survival14 n + 1 ≤ n + 24 := by
    have := (survival14_bounds n).2; omega
  exact trunc_row14_not_gvalid_succ n (gvalid_mono hle hv)

/-! ### Exact survival horizon for `row9` beside `c9` (period `72`, block period `32`) -/

def col9_0 : Nat := W9s
def col9_1 : Nat := S9s
def col9_2 : Nat := 2765326447667341346476
def col9_3 : Nat := 2897927721377761891816
def col9_4 : Nat := 3900673127351428095256
def col9_5 : Nat := 3371623403556942959476
def col9_6 : Nat := 3183642037114243430086
def col9_7 : Nat := 4290964655262247857301
def col9_8 : Nat := 457958862172745754781
def P9s_lit : Nat := 10167220642122533076498635743908372970019027

private def col9 : Nat → Nat
  | 0 => col9_0
  | 1 => col9_1
  | 2 => col9_2
  | 3 => col9_3
  | 4 => col9_4
  | 5 => col9_5
  | 6 => col9_6
  | 7 => col9_7
  | _ => col9_8

private theorem P9s_lit_testBit (t : Nat) (ht : t < 90) : P9s_lit.testBit t = c9s t := by
  revert t; decide +kernel

private theorem c9s_period (t : Nat) : c9s (t + 72) = c9s t := by
  unfold c9s; rw [Nat.add_mod_right]

private theorem s9s_period (t : Nat) : s9s (t + 72) = s9s t := by
  unfold s9s; rw [Nat.add_mod_right]

private theorem u_c9s_depth_periodic : ∀ d t, u c9s s9s (d + 9) t = u c9s s9s d t := by
  have hP : ∀ t, t < 82 → (W9s ||| (W9s <<< 72)).testBit t = c9s t := by
    intro t ht; revert t; decide +kernel
  have hB : ∀ t, t < 82 → (S9s ||| (S9s <<< 72)).testBit t = s9s t := by
    intro t ht; revert t; decide +kernel
  exact crystal c9s s9s 9 72 82 _ _ (by decide) (by decide)
    c9s_period s9s_period hP hB (by decide +kernel) (by decide +kernel)

private theorem u_c9s_time_periodic (d t : Nat) : u c9s s9s d (t + 72) = u c9s s9s d t :=
  (u_time_periodic c9s s9s 72 c9s_period s9s_period d).1 t

private theorem col9_eq_cols :
    ∀ d, d < 9 → col9 d = (cols (W9s ||| (W9s <<< 72)) (S9s ||| (S9s <<< 72)) d).1 % 2 ^ 72 := by
  decide +kernel

private theorem col9_testBit (d : Nat) (hd : d < 9) (t : Nat) :
    (col9 d).testBit (t % 72) = u c9s s9s d t := by
  have hP : ∀ t, t < 82 → (W9s ||| (W9s <<< 72)).testBit t = c9s t := by
    intro t ht; revert t; decide +kernel
  have hB : ∀ t, t < 82 → (S9s ||| (S9s <<< 72)).testBit t = s9s t := by
    intro t ht; revert t; decide +kernel
  have hcs := (cols_spec c9s s9s 82 _ _ hP hB d).1 (t % 72) (by omega)
  rw [col9_eq_cols d hd, Nat.testBit_mod_two_pow]
  have hlt : t % 72 < 72 := Nat.mod_lt _ (by decide)
  simp only [hlt, decide_true, Bool.true_and]
  rw [hcs]
  exact (periodic_mod (f := fun τ => u c9s s9s d τ) (u_c9s_time_periodic d) t).symm

private theorem orbF_row9s_eq_u (t i : Nat) :
    orbF c9s row9s t i = u c9s s9s ((i + 1) % 9) t := by
  have hrow : (fun j => u c9s s9s (j + 1) 0) = row9s := funext row9s_sideways
  rw [← hrow, orbF_sideways]
  exact periodic_mod (f := fun d => u c9s s9s d t) (fun d => u_c9s_depth_periodic d t) (i + 1)

/-- Bit-packed 12-bit diagonal step for `row9`. -/
def diagStep12N (w b1 b2 : Nat) : Nat :=
  (w ^^^ (((w <<< 1) ||| b1) ||| ((w <<< 2) ||| (b1 <<< 1) ||| b2))) &&& 4095

private theorem diagStep12N_eq (w : Nat) (b1 b2 : Bool) :
    diagStep12N w b1.toNat b2.toNat = diagStep 12 w b1 b2 := by
  unfold diagStep12N diagStep
  rw [show (4095 : Nat) = 2 ^ 12 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- One 9-step diagonal block transition for `row9s` at width `12`. -/
def block9Step (p w : Nat) : Nat × Nat :=
  let w := diagStep12N w (bitAt col9_8 p) (bitAt col9_7 p)
  let w := diagStep12N w (bitAt col9_7 (p + 1)) (bitAt col9_6 (p + 1))
  let w := diagStep12N w (bitAt col9_6 (p + 2)) (bitAt col9_5 (p + 2))
  let w := diagStep12N w (bitAt col9_5 (p + 3)) (bitAt col9_4 (p + 3))
  let w := diagStep12N w (bitAt col9_4 (p + 4)) (bitAt col9_3 (p + 4))
  let w := diagStep12N w (bitAt col9_3 (p + 5)) (bitAt col9_2 (p + 5))
  let w := diagStep12N w (bitAt col9_2 (p + 6)) (bitAt col9_1 (p + 6))
  let w := diagStep12N w (bitAt col9_1 (p + 7)) (bitAt col9_0 (p + 7))
  let w := diagStep12N w (bitAt col9_0 (p + 8)) (bitAt col9_8 (p + 8))
  let p' := p + 9
  (if p' == 72 then 0 else p', w)

/-- Final 8-step diagonal transition completing `9 * k - 1 = 9 * (k - 1) + 8` steps. -/
def final8Step (p w : Nat) : Nat × Nat :=
  let w := diagStep12N w (bitAt col9_8 p) (bitAt col9_7 p)
  let w := diagStep12N w (bitAt col9_7 (p + 1)) (bitAt col9_6 (p + 1))
  let w := diagStep12N w (bitAt col9_6 (p + 2)) (bitAt col9_5 (p + 2))
  let w := diagStep12N w (bitAt col9_5 (p + 3)) (bitAt col9_4 (p + 3))
  let w := diagStep12N w (bitAt col9_4 (p + 4)) (bitAt col9_3 (p + 4))
  let w := diagStep12N w (bitAt col9_3 (p + 5)) (bitAt col9_2 (p + 5))
  let w := diagStep12N w (bitAt col9_2 (p + 6)) (bitAt col9_1 (p + 6))
  let w := diagStep12N w (bitAt col9_1 (p + 7)) (bitAt col9_0 (p + 7))
  (p + 8, w)

/-- Iterating `block9Step` for `n` blocks. -/
def iterBlock9 : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | n + 1, st => iterBlock9 n (block9Step st.1 st.2)

/-- Exact post-`9 * k` survival extension computed from the `12`-bit state `(p, w)` at `t' = 9*k - 1`
(corresponding to time `t = 9 * k` beside `c9`, since `c9 (t' + 1) = c9s t'`). -/
def extra9FromState (p w : Nat) : Nat :=
  let t2 := p - 2
  let t1 := p - 1
  let c2 := bitAt W9s t2
  let c1 := bitAt W9s t1
  let cw := (P9s_lit >>> p) &&& 8191
  let c0 := cw &&& 1
  let k2 := bitAt S9s t2 ^^^ c2 ^^^ c1
  let k1 := bitAt S9s t1 ^^^ c1 ^^^ c0
  findExtraFast 4095 12 cw w k2 k1 c1 0

/-- Exact post-`9 * k` survival extension as a `32`-periodic function of `r = k - 1`. -/
def extra9 (r : Nat) : Nat :=
  let st := iterBlock9 (r % 32) (0, 1)
  let st' := final8Step st.1 st.2
  extra9FromState st'.1 st'.2

/-- Exact periodic computable `GValid` survival horizon of `trunc row9 n` beside `c9`. -/
def survival9 (n : Nat) : Nat :=
  if n < 8 then 7
  else 9 * ((n + 1) / 9) + extra9 (((n + 1) / 9 - 1) % 32)

private def checkAll9Loop : Nat → Nat → Nat → Nat → Bool
  | 0, _, p, w => p == 0 && w == 1
  | n + 1, idx, p, w =>
    let st' := final8Step p w
    let e := extra9FromState st'.1 st'.2
    let okBounds := 7 ≤ e && e ≤ 11
    let okMin := idx != 0 || e == 7
    let okMax := idx != 4 || e == 11
    if okBounds && okMin && okMax then
      let st := block9Step p w
      checkAll9Loop n (idx + 1) st.1 st.2
    else false

private theorem checkAll9_ok : checkAll9Loop 32 0 0 1 = true := by decide +kernel

private theorem checkAll9Loop_spec :
    ∀ n idx p w, checkAll9Loop n idx p w = true →
      iterBlock9 n (p, w) = (0, 1) ∧
      ∀ j, j < n →
        let st := iterBlock9 j (p, w)
        let st' := final8Step st.1 st.2
        let e := extra9FromState st'.1 st'.2
        7 ≤ e ∧ e ≤ 11 ∧ (idx + j = 0 → e = 7) ∧ (idx + j = 4 → e = 11) := by
  intro n
  induction n with
  | zero =>
    intro idx p w h
    simp only [checkAll9Loop, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨by simp [iterBlock9, h.1, h.2], fun j hj => by omega⟩
  | succ n ih =>
    intro idx p w h
    unfold checkAll9Loop at h
    dsimp only at h
    split at h
    · next hcond =>
      have ⟨hEnd, hRest⟩ := ih (idx + 1) (block9Step p w).1 (block9Step p w).2 h
      refine ⟨hEnd, fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [iterBlock9, Nat.add_zero]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
          beq_iff_eq] at hcond
        refine ⟨hcond.1.1.1, hcond.1.1.2, fun h0 => ?_, fun h4 => ?_⟩
        · rcases hcond.1.2 with hne | heq
          · exact absurd h0 hne
          · exact heq
        · rcases hcond.2 with hne | heq
          · exact absurd h4 hne
          · exact heq
      | succ j =>
        have hr := hRest j (by omega)
        simpa [iterBlock9, show idx + 1 + j = idx + (j + 1) by omega] using hr
    · cases h

private theorem iterBlock9_period_base : iterBlock9 32 (0, 1) = (0, 1) :=
  (checkAll9Loop_spec 32 0 0 1 checkAll9_ok).1

private theorem iterBlock9_add (a b : Nat) (st : Nat × Nat) :
    iterBlock9 (a + b) st = iterBlock9 b (iterBlock9 a st) := by
  induction a generalizing st with
  | zero => simp [iterBlock9]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ih (block9Step st.1 st.2)

private theorem iterBlock9_mod (m : Nat) :
    iterBlock9 m (0, 1) = iterBlock9 (m % 32) (0, 1) := by
  have hmul : ∀ q, iterBlock9 (32 * q) (0, 1) = (0, 1) := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [Nat.mul_succ, iterBlock9_add, ih, iterBlock9_period_base]
  conv => lhs; rw [← Nat.div_add_mod m 32]
  rw [iterBlock9_add, hmul]

private theorem extra9_props (r : Nat) :
    7 ≤ extra9 r ∧ extra9 r ≤ 11 := by
  have h := (checkAll9Loop_spec 32 0 0 1 checkAll9_ok).2 (r % 32) (Nat.mod_lt _ (by decide))
  exact ⟨h.1, h.2.1⟩

private theorem extra9_zero : extra9 0 = 7 :=
  ((checkAll9Loop_spec 32 0 0 1 checkAll9_ok).2 0 (by decide)).2.2.1 rfl

private theorem extra9_four : extra9 4 = 11 :=
  ((checkAll9Loop_spec 32 0 0 1 checkAll9_ok).2 4 (by decide)).2.2.2 rfl

private theorem orb_row9_one_agree (k : Nat) (hk : 1 ≤ k) :
    ∀ i, i < 9 * k - 1 → (orb c9 (trunc row9 (9 * k)) 1).testBit i = row9s i := by
  intro i hi
  rw [orb_agree c9 (trunc row9 (9 * k)) row9 1 (9 * k)
    (fun j hj => testBit_trunc row9 (9 * k) j hj) i (by omega)]
  rw [orbF_row9 0]
  rfl

private theorem orb_row9_one_tail (k : Nat) (hk : 1 ≤ k) :
    ∀ j, (orb c9 (trunc row9 (9 * k)) 1).testBit (9 * k - 1 + j) = (1 : Nat).testBit j := by
  intro j
  let X := trunc row9 (9 * k)
  have hX_ge : ∀ m, 9 * k ≤ m → X.testBit m = false := fun m hm =>
    Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (trunc_lt row9 (9 * k)) (Nat.pow_le_pow_right (by decide) hm))
  show (L (c9 0) X).testBit (9 * k - 1 + j) = (1 : Nat).testBit j
  rw [testBit_L]
  cases j with
  | zero =>
    have hi : 9 * k - 1 + 0 = (9 * k - 2) + 1 := by omega
    rw [hi]
    show xor (X.testBit (9 * k - 2 + 1 + 1))
        (X.testBit (9 * k - 2 + 1) || X.testBit (9 * k - 2)) = true
    rw [show 9 * k - 2 + 1 + 1 = 9 * k by omega, hX_ge (9 * k) (Nat.le_refl _)]
    rw [show 9 * k - 2 + 1 = 9 * k - 1 by omega, testBit_trunc row9 (9 * k) (9 * k - 1) (by omega)]
    rw [testBit_trunc row9 (9 * k) (9 * k - 2) (by omega)]
    unfold row9
    have hm1 : (9 * k - 1) % 9 = 8 := by omega
    have hm2 : (9 * k - 2) % 9 = 7 := by omega
    simp [hm1, hm2]
  | succ j =>
    have h1j : (1 : Nat).testBit (j + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1j]
    have hi : 9 * k - 1 + (j + 1) = (9 * k - 1 + j) + 1 := by omega
    rw [hi]
    show xor (X.testBit (9 * k - 1 + j + 1 + 1))
        (X.testBit (9 * k - 1 + j + 1) || X.testBit (9 * k - 1 + j)) = false
    rw [hX_ge (9 * k - 1 + j + 1 + 1) (by omega), hX_ge (9 * k - 1 + j + 1) (by omega)]
    cases j with
    | zero =>
      rw [Nat.add_zero, testBit_trunc row9 (9 * k) (9 * k - 1) (by omega)]
      unfold row9
      have hm1 : (9 * k - 1) % 9 = 8 := by omega
      simp [hm1]
    | succ j' =>
      rw [hX_ge (9 * k - 1 + (j' + 1)) (by omega)]
      rfl

private theorem diagRun_c9s_step (k m r : Nat) (hk : 1 ≤ k)
    (hmr : 9 * m + r < 9 * k - 1) (hr : r < 9) :
    diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * m + r + 1) =
      diagStep12N (diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * m + r))
        (bitAt (col9 ((8 - r) % 9)) ((9 * m) % 72 + r))
        (bitAt (col9 ((16 - r) % 9)) ((9 * m) % 72 + r)) := by
  simp only [diagRunFrom]
  rw [bitAt_eq_toNat, bitAt_eq_toNat, diagStep12N_eq]
  have hp_lt : (9 * m) % 72 + r < 72 := by
    have : (9 * m) % 72 = 9 * (m % 8) := by omega
    omega
  have ht_mod : (9 * m + r) % 72 = (9 * m) % 72 + r := by
    have h1 : ((9 * m) % 72 + r) % 72 = ((9 * m) % 72 % 72 + r % 72) % 72 := Nat.add_mod _ _ _
    rw [Nat.mod_mod] at h1
    rw [Nat.add_mod, ← h1, Nat.mod_eq_of_lt hp_lt]
  have hb1 : orbF c9s row9s (9 * m + r) (9 * k - 1 - (9 * m + r) - 1) =
      (col9 ((8 - r) % 9)).testBit ((9 * m) % 72 + r) := by
    rw [← ht_mod, col9_testBit _ (Nat.mod_lt _ (by decide)), orbF_row9s_eq_u]
    congr 1
    have hsub : 9 * k - 1 - (9 * m + r) - 1 + 1 = (8 - r) + 9 * (k - m - 1) := by omega
    rw [hsub, Nat.mul_comm 9, Nat.add_mul_mod_self_right]
  have hb2 : (if 2 ≤ 9 * k - 1 - (9 * m + r) then
      orbF c9s row9s (9 * m + r) (9 * k - 1 - (9 * m + r) - 2) else c9s (9 * m + r)) =
      (col9 ((16 - r) % 9)).testBit ((9 * m) % 72 + r) := by
    rw [← ht_mod, col9_testBit _ (Nat.mod_lt _ (by decide))]
    by_cases h2 : 2 ≤ 9 * k - 1 - (9 * m + r)
    · simp only [h2, ↓reduceIte]
      rw [orbF_row9s_eq_u]
      congr 1
      by_cases hr8 : r = 8
      · subst hr8
        have hsub : 9 * k - 1 - (9 * m + 8) - 2 + 1 = 8 + 9 * (k - m - 2) := by omega
        rw [hsub, Nat.mul_comm 9, Nat.add_mul_mod_self_right]
      · have hsub : 9 * k - 1 - (9 * m + r) - 2 + 1 = (7 - r) + 9 * (k - m - 1) := by omega
        rw [hsub, Nat.mul_comm 9, Nat.add_mul_mod_self_right]
        omega
    · simp only [h2, ↓reduceIte]
      have hr7 : r = 7 := by omega
      subst hr7
      rfl
  rw [hb1, hb2]

private theorem diagRun_c9s_iter (k : Nat) (hk : 1 ≤ k) :
    ∀ m, m ≤ k - 1 →
      ((9 * m) % 72, diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * m)) = iterBlock9 m (0, 1) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    rw [show iterBlock9 (m + 1) (0, 1) =
        block9Step (iterBlock9 m (0, 1)).1 (iterBlock9 m (0, 1)).2 by
      rw [iterBlock9_add]; rfl]
    rw [← hprev]
    have h9 : 9 * (m + 1) = 9 * m + 8 + 1 := by omega
    rw [h9]
    rw [diagRun_c9s_step k m 8 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 7 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 6 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 5 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 4 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 3 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 2 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 1 hk (by omega) (by decide)]
    rw [diagRun_c9s_step k m 0 hk (by omega) (by decide)]
    unfold block9Step
    have hphase : (9 * (m + 1)) % 72 =
        if (9 * m) % 72 + 9 == 72 then 0 else (9 * m) % 72 + 9 := by
      have hm8 : (9 * m) % 72 = 9 * (m % 8) := by omega
      have hsucc : (9 * (m + 1)) % 72 = 9 * ((m + 1) % 8) := by omega
      rw [hm8, hsucc]
      by_cases h7 : m % 8 = 7
      · simp [h7, show (m + 1) % 8 = 0 by omega]
      · have hne : (9 * (m % 8) + 9 == 72) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hsucc' : (m + 1) % 8 = m % 8 + 1 := by omega
        omega
    rw [← h9, hphase]
    rfl

private theorem diagRun_c9s_final (k : Nat) (hk : 1 ≤ k) :
    ((9 * k - 1) % 72, diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * k - 1)) =
      final8Step (iterBlock9 (k - 1) (0, 1)).1 (iterBlock9 (k - 1) (0, 1)).2 := by
  have hprev := diagRun_c9s_iter k hk (k - 1) (Nat.le_refl _)
  rw [← hprev]
  have h8 : 9 * k - 1 = 9 * (k - 1) + 7 + 1 := by omega
  have hrun : diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * k - 1) =
      diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * (k - 1) + 7 + 1) := by rw [h8]
  rw [hrun]
  rw [diagRun_c9s_step k (k - 1) 7 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 6 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 5 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 4 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 3 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 2 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 1 hk (by omega) (by decide)]
  rw [diagRun_c9s_step k (k - 1) 0 hk (by omega) (by decide)]
  unfold final8Step
  have hphase : (9 * k - 1) % 72 = (9 * (k - 1)) % 72 + 8 := by
    have hm8 : (9 * (k - 1)) % 72 = 9 * ((k - 1) % 8) := by omega
    omega
  rw [hphase]
  rfl

private theorem gvalid_zero_c9 : GValid c9 0 7 ∧ ¬ GValid c9 0 8 := by
  constructor
  · intro t ht; revert t; decide +kernel
  · intro hv
    have h := (hv 7 (by decide)).1
    have hk : kick c9 0 7 = true := by decide
    have hc : c9 7 = true := by decide
    rw [h hk] at hc
    cases hc

private theorem trunc_row9_mul_exact (k : Nat) (hk : 1 ≤ k) :
    let X := trunc row9 (9 * k)
    let e := extra9 ((k - 1) % 32)
    GValid c9 X (9 * k + e) ∧ ¬ GValid c9 X (9 * k + e + 1) := by
  intro X e
  have hshift1 : orb c9 X (9 * k) = orb c9s (orb c9 X 1) (9 * k - 1) := by
    have h := orb_shift c9 X 1 (9 * k - 1)
    rw [show 1 + (9 * k - 1) = 9 * k by omega] at h
    have hc : (fun u => c9 (1 + u)) = c9s := funext fun u => by
      rw [Nat.add_comm 1 u]; exact (c9s_eq u).symm
    rw [hc] at h
    exact h
  have hmod : orb c9 X (9 * k) % 2 ^ 12 = diagRunFrom c9s row9s (9 * k - 1) 12 1 (9 * k - 1) := by
    rw [hshift1]
    exact orb_mod_two_pow_of_init c9s row9s (orb c9 X 1) (9 * k - 1) 12 1
      (orb_row9_one_agree k hk)
      (fun j _ => orb_row9_one_tail k hk j)
  have hst := diagRun_c9s_final k hk
  rw [← hmod, iterBlock9_mod (k - 1)] at hst
  have hp : (final8Step (iterBlock9 ((k - 1) % 32) (0, 1)).1
      (iterBlock9 ((k - 1) % 32) (0, 1)).2).1 = (9 * k - 1) % 72 :=
    congrArg Prod.fst hst.symm
  have hw : (final8Step (iterBlock9 ((k - 1) % 32) (0, 1)).1
      (iterBlock9 ((k - 1) % 32) (0, 1)).2).2 = orb c9 X (9 * k) % 2 ^ 12 :=
    congrArg Prod.snd hst.symm
  have he_def : e = extra9FromState ((9 * k - 1) % 72) (orb c9 X (9 * k) % 2 ^ 12) := by
    dsimp only [e, extra9]
    rw [Nat.mod_mod, hp, hw]
  have he_lt : e < 12 := by
    have := (extra9_props ((k - 1) % 32)).2
    omega
  let p := (9 * k - 1) % 72
  let w := orb c9 X (9 * k) % 2 ^ 12
  have hp_ge8 : 8 ≤ p := by
    have : (9 * k - 1) % 72 = 9 * ((k - 1) % 8) + 8 := by omega
    omega
  have ht2 : p - 2 = (9 * k - 3) % 72 := by
    have : (9 * k - 1) % 72 = 9 * ((k - 1) % 8) + 8 := by omega
    omega
  have ht1 : p - 1 = (9 * k - 2) % 72 := by
    have : (9 * k - 1) % 72 = 9 * ((k - 1) % 8) + 8 := by omega
    omega
  have htr_agree : ∀ t, 1 ≤ t → t < 9 * k → tr c9 X t = s9s (t - 1) := by
    intro t ht1' htk
    unfold tr
    rw [orb_agree c9 X row9 t (9 * k) (fun i hi => testBit_trunc row9 (9 * k) i hi) 0 (by omega)]
    rw [show t = (t - 1) + 1 by omega, orbF_row9 (t - 1), orbF_row9s_eq_u]
    rfl
  have hcw_spec : ∀ i, i < 13 → ((P9s_lit >>> p) &&& 8191).testBit i = c9 (9 * k + i) := by
    intro i hi
    rw [show (8191 : Nat) = 2 ^ 13 - 1 by rfl, testBit_and_pow_sub_one]
    simp only [hi, decide_true, Bool.true_and]
    rw [Nat.testBit_shiftRight, P9s_lit_testBit (p + i) (by omega)]
    rw [show 9 * k + i = (9 * k - 1 + i) + 1 by omega, ← c9s_eq]
    unfold c9s
    have hmod_eq : (p + i) % 72 = (9 * k - 1 + i) % 72 := by
      dsimp only [p]; rw [Nat.add_mod ((9 * k - 1) % 72), Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_eq]
  have hc0_eq : (((P9s_lit >>> p) &&& 8191) &&& 1) = (c9 (9 * k)).toNat := by
    simpa [bitAt] using (bitAt_eq_toNat _ 0).trans (by rw [hcw_spec 0 (by decide), Nat.add_zero])
  have hc2_eq : bitAt W9s (p - 2) = (c9 (9 * k - 2)).toNat := by
    rw [bitAt_eq_toNat, ht2]
    show (c9s (9 * k - 3)).toNat = (c9 (9 * k - 2)).toNat
    rw [c9s_eq, show 9 * k - 3 + 1 = 9 * k - 2 by omega]
  have hc1_eq : bitAt W9s (p - 1) = (c9 (9 * k - 1)).toNat := by
    rw [bitAt_eq_toNat, ht1]
    show (c9s (9 * k - 2)).toNat = (c9 (9 * k - 1)).toNat
    rw [c9s_eq, show 9 * k - 2 + 1 = 9 * k - 1 by omega]
  have hs2_eq : bitAt S9s (p - 2) = (tr c9 X (9 * k - 2)).toNat := by
    rw [bitAt_eq_toNat, ht2, htr_agree (9 * k - 2) (by omega) (by omega)]
    show (s9s (9 * k - 3)).toNat = (s9s (9 * k - 2 - 1)).toNat
    rw [show 9 * k - 2 - 1 = 9 * k - 3 by omega]
  have hs1_eq : bitAt S9s (p - 1) = (tr c9 X (9 * k - 1)).toNat := by
    rw [bitAt_eq_toNat, ht1, htr_agree (9 * k - 1) (by omega) (by omega)]
    show (s9s (9 * k - 2)).toNat = (s9s (9 * k - 1 - 1)).toNat
    rw [show 9 * k - 1 - 1 = 9 * k - 2 by omega]
  have hk2_eq :
      (bitAt S9s (p - 2) ^^^ bitAt W9s (p - 2) ^^^ bitAt W9s (p - 1)) =
        (kick c9 X (9 * k - 2)).toNat := by
    rw [hs2_eq, hc2_eq, hc1_eq, xor_bit_eq, xor_bit_eq]
    unfold kick
    rw [show 9 * k - 2 + 1 = 9 * k - 1 by omega]
  have hk1_eq :
      (bitAt S9s (p - 1) ^^^ bitAt W9s (p - 1) ^^^ (((P9s_lit >>> p) &&& 8191) &&& 1)) =
        (kick c9 X (9 * k - 1)).toNat := by
    rw [hs1_eq, hc1_eq, hc0_eq, xor_bit_eq, xor_bit_eq]
    unfold kick
    rw [show 9 * k - 1 + 1 = 9 * k by omega]
  have hcur_spec : ∀ i, i < 12 → w.testBit i = (orb c9 X (9 * k)).testBit i := by
    intro i hi
    dsimp only [w]
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  have he_eq : findExtraFast (2 ^ 12 - 1) 12 ((P9s_lit >>> p) &&& 8191) w
      (bitAt S9s (p - 2) ^^^ bitAt W9s (p - 2) ^^^ bitAt W9s (p - 1))
      (bitAt S9s (p - 1) ^^^ bitAt W9s (p - 1) ^^^ (((P9s_lit >>> p) &&& 8191) &&& 1))
      (bitAt W9s (p - 1)) 0 = e := by
    rw [show (2 ^ 12 - 1 : Nat) = 4095 by rfl]
    exact he_def.symm
  have hsound := findExtraFast_sound c9 X 12 12 (9 * k)
    ((P9s_lit >>> p) &&& 8191) w
    (bitAt S9s (p - 2) ^^^ bitAt W9s (p - 2) ^^^ bitAt W9s (p - 1))
    (bitAt S9s (p - 1) ^^^ bitAt W9s (p - 1) ^^^ (((P9s_lit >>> p) &&& 8191) &&& 1))
    (bitAt W9s (p - 1))
    0 e (by omega) (Nat.le_refl _) (trunc_valid_c9 (9 * k))
    hcur_spec hcw_spec hk2_eq hk1_eq hc1_eq he_eq (by omega)
  simpa [Nat.sub_zero] using hsound

/-- Exact `GValid` survival of `trunc row9 n` up to `survival9 n`. -/
theorem trunc_row9_gvalid_exact (n : Nat) : GValid c9 (trunc row9 n) (survival9 n) := by
  rw [trunc_row9_eq_mul n]
  unfold survival9
  by_cases h : n < 8
  · simp only [h, ↓reduceIte, show (n + 1) / 9 = 0 by omega, Nat.mul_zero]
    exact gvalid_zero_c9.1
  · simp only [h, ↓reduceIte]
    exact (trunc_row9_mul_exact ((n + 1) / 9) (by omega)).1

/-- Exact failure of `trunc row9 n` at `survival9 n + 1`. -/
theorem trunc_row9_not_gvalid_succ (n : Nat) : ¬ GValid c9 (trunc row9 n) (survival9 n + 1) := by
  rw [trunc_row9_eq_mul n]
  unfold survival9
  by_cases h : n < 8
  · simp only [h, ↓reduceIte, show (n + 1) / 9 = 0 by omega, Nat.mul_zero]
    exact gvalid_zero_c9.2
  · simp only [h, ↓reduceIte]
    exact (trunc_row9_mul_exact ((n + 1) / 9) (by omega)).2

/-- Uniform sharp envelope for `survival9 n`: `n ≤ survival9 n ≤ n + 12` for every `n : Nat`. -/
theorem survival9_bounds (n : Nat) : n ≤ survival9 n ∧ survival9 n ≤ n + 12 := by
  unfold survival9
  by_cases h : n < 8
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]
    have ⟨hlo, hhi⟩ := extra9_props (((n + 1) / 9 - 1) % 32)
    omega

/-- The lower bound `survival9 n = n` is attained infinitely often. -/
theorem survival9_eq_self_infinitely_often : ∀ m, ∃ n ≥ m, survival9 n = n := by
  intro m
  let q := m / (9 * 32) + 1
  let k := 32 * q + 1
  let n := 9 * k + 7
  refine ⟨n, by omega, ?_⟩
  unfold survival9
  have hge : ¬ n < 8 := by omega
  have hdiv : (n + 1) / 9 = k := by omega
  have hmod : (k - 1) % 32 = 0 := by omega
  simp only [hge, ↓reduceIte, hdiv, hmod, extra9_zero]
  rfl

/-- The upper bound `survival9 n = n + 12` is attained infinitely often. -/
theorem survival9_eq_add_12_infinitely_often : ∀ m, ∃ n ≥ m, survival9 n = n + 12 := by
  intro m
  let q := m / (9 * 32) + 1
  let k := 32 * q + 5
  let n := 9 * k - 1
  refine ⟨n, by omega, ?_⟩
  unfold survival9
  have hge : ¬ n < 8 := by omega
  have hdiv : (n + 1) / 9 = k := by omega
  have hmod : (k - 1) % 32 = 4 := by omega
  simp only [hge, ↓reduceIte, hdiv, hmod, extra9_four]
  omega

/-- No truncation `trunc row9 n` survives `n + 13` steps beside `c9`. -/
theorem trunc_row9_not_gvalid_add_13 (n : Nat) : ¬ GValid c9 (trunc row9 n) (n + 13) := by
  intro hv
  have hle : survival9 n + 1 ≤ n + 13 := by
    have := (survival9_bounds n).2; omega
  exact trunc_row9_not_gvalid_succ n (gvalid_mono hle hv)

end Rule30CrystalTruncationAndPatternFloors
end Ruliology.CellularAutomata
