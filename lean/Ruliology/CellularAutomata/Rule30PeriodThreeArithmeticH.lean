module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30EtherThreeLeft

/-!
# Period-3 `011` Western Arithmetic: Carry-Cluster Identities, Dual Rational Towers,
# Forgetting Involution, and Unrestricted-Width Finite-Support Exclusions for `H = G_0 ∘ G_1 ∘ G_0`

Under hypothetical eventual `011` center periodicity (`Rule30EtherThreeLeft`), the effective left
boundary is `010` (`b = 1` at `t % 3 = 1`, `b = 0` at `t % 3 ∈ {0, 2}`) and the required
column-`-1` trace is `*01`. In near-center-first integer packing (matching
`Rule30EtherThree.ofNatLeft` and `Rule30EtherThree.iter010`), define

  `G0 x = (x >>> 1) ^^^ (x ||| (x <<< 1))`
  `G1 x = (x >>> 1) ^^^ (x ||| (x <<< 1) ||| 1)`
  `H  x = G0 (G1 (G0 x))`.

Main results (all partial; `C3w0 w011`, period-3 exclusion, and Problem 1 remain open):
1. **Canonical bridge to `Rule30EtherThreeLeft` and `Rule30DrivenLeft`:** `step010_eq_canon`,
   `iter010_eq_canon`, `L_ofNatLeft_eq_iter010_bit0`, `survivesTo_iff_fitsBit011`,
   `survivesTo_iff_L_ofNatLeft`, and `q0Bit_eq_etherLeft` identify our packed arithmetic dynamics
   and `q_0 = -424/1365` directly with the kit's `Rule30EtherThree.iter010`, `ofNatLeft`,
   `fitsBit011`, and `etherLeft`.
2. **Exact 1-cycle admissibility and carry-cluster arithmetic:** `one_cycle_ok_iff_mod8`,
   `G1_eq_G0_add_one_of_mod4`, `H_carry_cluster_identity`, `H_carry_cluster_identity_div8`, and
   `H_bounds` (`+3` bit-length growth and mantissa trapping `H^k(x) / 2^(W+3k+1) ∈ [3/4, 1)`).
3. **Exact 9-branch integer collision / forgetting involution:** arithmetic integer-offset form
   of `Rule30FirstBitForgetting` (`H_forgetting_branch1` .. `H_forgetting_branch9`), showing
   `H (k * 2^M + r1) = H (k * 2^M + r2)` identically across 9 disjoint dyadic cylinders.
4. **Dual rational fixed points and `11/12` odd-part defect transducer:** exact fixed-point laws
   for `q_0 = -424/1365` (`etherLeft`) and `q_1 = -53/1365 = q_0 / 8` (`H_q0Mod`, `H_q1Mod`),
   unconditional valuation drop (`H_val_drop`, `iterH_val_drop`), and the `11/12` transducer death
   laws (`q0_val_mod3_death`, `q1_val_mod3_death`, `q0_transducer_death`, `q1_transducer_death`).
5. **Unrestricted-width finite-support exclusions:**
   - `no_finite_eventually_periodic_free_stream`: arithmetic formulation of the eventually-periodic
     free-stream exclusion for finite `x : Nat` (cf. `Rule30DrivenEdgeRepetition` / `Rule30DrivenLeft`).
   - `truncated_q0_all_widths_death`: for every width `W`, `q0Mod W` fails by tick `W + q0Offset (W % 12)`
     (sharpened to exact equality in `Rule30PeriodThreeCoupledArithmetic.truncated_q0_exact_first_fail`).
   - `no_finite_survivor_popcount_le_12`: no finite `x : Nat` of arbitrary width with `popcount x ≤ 12`
     survives `*01` to tick `51`.

Contributed by bair82 with Gemini and ChatGPT.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeArithmeticH

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30DrivenLeft


/-! ## Section 1: Core Definitions (`G0`, `G1`, `H`, `step010`, `SurvivesTo`) -/

def G0 (x : Nat) : Nat := (x >>> 1) ^^^ (x ||| (x <<< 1))
def G1 (x : Nat) : Nat := (x >>> 1) ^^^ (x ||| (x <<< 1) ||| 1)
def H  (x : Nat) : Nat := G0 (G1 (G0 x))

def iterH : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterH k (H x)

def step010 (t x : Nat) : Nat :=
  if t % 3 = 1 then G1 x else G0 x

def iter010 : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => step010 t (iter010 t x)

/-- Tick `t` satisfies the `*01` column-`-1` trace constraint. -/
def tickOk (t v : Nat) : Prop :=
  (t % 3 = 1 → v.testBit 0 = false) ∧ (t % 3 = 2 → v.testBit 0 = true)

/-- `x` satisfies `*01` at all ticks `t < N`. -/
def SurvivesTo (x N : Nat) : Prop :=
  ∀ t, t < N → tickOk t (iter010 t x)

/-- `x` satisfies `*01` for all ticks `t : Nat`. -/
def SurvivesForever (x : Nat) : Prop :=
  ∀ t, tickOk t (iter010 t x)

theorem iterH_succ_right (k x : Nat) : iterH (k + 1) x = H (iterH k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (H x)

theorem iterH_add (a b x : Nat) : iterH (a + b) x = iterH b (iterH a x) := by
  induction a generalizing x with
  | zero => simp [iterH]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (H x)

theorem iter010_add_three (t x : Nat) (ht : t % 3 = 0) :
    iter010 (t + 3) x = H (iter010 t x) := by
  have h1 : (t + 1) % 3 = 1 := by omega
  have h2 : (t + 2) % 3 = 2 := by omega
  simp only [iter010, step010, ht, h1, h2, H]
  rfl

theorem iter010_three_mul (k x : Nat) : iter010 (3 * k) x = iterH k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmul : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [hmul, iter010_add_three (3 * k) x (by omega), ih, iterH_succ_right]

theorem iter010_three_mul_add_one (k x : Nat) :
    iter010 (3 * k + 1) x = G0 (iterH k x) := by
  simp only [iter010, step010, iter010_three_mul]
  have h0 : (3 * k) % 3 = 0 := by omega
  simp [h0]

theorem iter010_three_mul_add_two (k x : Nat) :
    iter010 (3 * k + 2) x = G1 (G0 (iterH k x)) := by
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  change step010 (3 * k + 1) (iter010 (3 * k + 1) x) = _
  rw [iter010_three_mul_add_one]
  simp [step010, h1]

theorem iter010_shift_three_mul (k t x : Nat) :
    iter010 (3 * k + t) x = iter010 t (iterH k x) := by
  induction t with
  | zero => exact iter010_three_mul k x
  | succ t ih =>
    have hmod : (3 * k + t) % 3 = t % 3 := by omega
    change step010 (3 * k + t) (iter010 (3 * k + t) x) = step010 t (iter010 t (iterH k x))
    rw [ih]
    simp [step010, hmod]

theorem survivesTo_shift_H {x k N : Nat} (h : SurvivesTo x (3 * k + N)) :
    SurvivesTo (iterH k x) N := by
  intro t ht
  have h0 := h (3 * k + t) (by omega)
  rw [iter010_shift_three_mul] at h0
  have hmod : (3 * k + t) % 3 = t % 3 := by omega
  simpa [tickOk, hmod] using h0

theorem survivesTo_mono {x M N : Nat} (h : SurvivesTo x M) (hNM : N ≤ M) :
    SurvivesTo x N := fun t ht => h t (by omega)

theorem survivesForever_shift_H {x k : Nat} (h : SurvivesForever x) :
    SurvivesForever (iterH k x) := by
  intro t
  have h0 := h (3 * k + t)
  rw [iter010_shift_three_mul] at h0
  have hmod : (3 * k + t) % 3 = t % 3 := by omega
  simpa [tickOk, hmod] using h0

theorem survivesForever_to {x : Nat} (h : SurvivesForever x) (N : Nat) :
    SurvivesTo x N := fun t _ => h t

/-! ## Section 2: Bitwise Semantics, Locality, and Exact 1-Cycle Admissibility -/

theorem testBit_eq_false_of_lt' {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

theorem testBit_G0 (x j : Nat) :
    (G0 x).testBit j =
      xor (x.testBit (j + 1)) (x.testBit j || (if j = 0 then false else x.testBit (j - 1))) := by
  simp only [G0, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases j with
  | zero => simp
  | succ j =>
    have h1 : 1 + (j + 1) = j + 2 := by omega
    have h2 : j + 1 ≥ 1 := by omega
    simp [h1, h2]

theorem testBit_G1 (x j : Nat) :
    (G1 x).testBit j =
      xor (x.testBit (j + 1))
          (x.testBit j || (if j = 0 then true else x.testBit (j - 1))) := by
  simp only [G1, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  cases j with
  | zero => simp
  | succ j =>
    have h1 : 1 + (j + 1) = j + 2 := by omega
    have h2 : j + 1 ≥ 1 := by omega
    have hone : (1 : Nat).testBit (j + 1) = false :=
      testBit_eq_false_of_lt' (by
        have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    simp [h1, h2, hone]

theorem testBit_G0_zero (x : Nat) :
    (G0 x).testBit 0 = xor (x.testBit 1) (x.testBit 0) := by
  have h := testBit_G0 x 0
  simpa only [↓reduceIte, Bool.or_false] using h

theorem testBit_G1_zero (x : Nat) :
    (G1 x).testBit 0 = !(x.testBit 1) := by
  have h := testBit_G1 x 0
  simpa only [↓reduceIte, Bool.or_true, Bool.xor_true] using h

theorem testBit_G1_succ (x j : Nat) :
    (G1 x).testBit (j + 1) = (G0 x).testBit (j + 1) := by
  simp [testBit_G0, testBit_G1]

theorem testBit_G0_succ (x j : Nat) :
    (G0 x).testBit (j + 1) = xor (x.testBit (j + 2)) (x.testBit (j + 1) || x.testBit j) := by
  have h := testBit_G0 x (j + 1)
  simpa only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] using h

/-- Pure 3-input local Rule-30 bit operator. -/
def r30 (a b c : Bool) : Bool := xor c (b || a)

/-- Pure 7-input local `H` bit operator valid at all bit indices `j ≥ 3`. -/
def HLocal (b0 b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  let g0_1 := r30 b0 b1 b2
  let g0_2 := r30 b1 b2 b3
  let g0_3 := r30 b2 b3 b4
  let g0_4 := r30 b3 b4 b5
  let g0_5 := r30 b4 b5 b6
  let g1_2 := r30 g0_1 g0_2 g0_3
  let g1_3 := r30 g0_2 g0_3 g0_4
  let g1_4 := r30 g0_3 g0_4 g0_5
  r30 g1_2 g1_3 g1_4

theorem testBit_H_ge3 (x j : Nat) (hj : 3 ≤ j) :
    (H x).testBit j =
      HLocal (x.testBit (j - 3)) (x.testBit (j - 2)) (x.testBit (j - 1))
             (x.testBit j) (x.testBit (j + 1)) (x.testBit (j + 2)) (x.testBit (j + 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  unfold H HLocal r30
  simp only [show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
             show k + 3 - 1 = k + 2 by omega]
  rw [testBit_G0_succ (G1 (G0 x)) (k + 2)]
  rw [testBit_G1_succ (G0 x) (k + 3), testBit_G1_succ (G0 x) (k + 2), testBit_G1_succ (G0 x) (k + 1)]
  rw [testBit_G0_succ (G0 x) (k + 3), testBit_G0_succ (G0 x) (k + 2), testBit_G0_succ (G0 x) (k + 1)]
  rw [testBit_G0_succ x (k + 4), testBit_G0_succ x (k + 3), testBit_G0_succ x (k + 2),
      testBit_G0_succ x (k + 1), testBit_G0_succ x k]

theorem testBit_eq_of_mod_pow_eq {x y m j : Nat} (h : x % 2 ^ m = y % 2 ^ m) (hj : j < m) :
    x.testBit j = y.testBit j := by
  have hx := Nat.testBit_mod_two_pow x m j
  have hy := Nat.testBit_mod_two_pow y m j
  simp only [decide_eq_true hj, Bool.true_and] at hx hy
  rw [← hx, ← hy, h]

theorem mod_pow_eq_of_testBit {x y m : Nat} (h : ∀ j, j < m → x.testBit j = y.testBit j) :
    x % 2 ^ m = y % 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < m
  · simp [hj, h j hj]
  · simp [hj]

theorem G0_mod_congr {x y m : Nat} (h : x % 2 ^ (m + 1) = y % 2 ^ (m + 1)) :
    G0 x % 2 ^ m = G0 y % 2 ^ m := by
  apply mod_pow_eq_of_testBit
  intro j hj
  rw [testBit_G0, testBit_G0]
  have h1 := testBit_eq_of_mod_pow_eq h (show j + 1 < m + 1 by omega)
  have h0 := testBit_eq_of_mod_pow_eq h (show j < m + 1 by omega)
  cases j with
  | zero => simp [h1, h0]
  | succ j =>
    have hm := testBit_eq_of_mod_pow_eq h (show j < m + 1 by omega)
    simp [h1, h0, hm]

theorem G1_mod_congr {x y m : Nat} (h : x % 2 ^ (m + 1) = y % 2 ^ (m + 1)) :
    G1 x % 2 ^ m = G1 y % 2 ^ m := by
  apply mod_pow_eq_of_testBit
  intro j hj
  rw [testBit_G1, testBit_G1]
  have h1 := testBit_eq_of_mod_pow_eq h (show j + 1 < m + 1 by omega)
  have h0 := testBit_eq_of_mod_pow_eq h (show j < m + 1 by omega)
  cases j with
  | zero => simp [h1]
  | succ j =>
    have hm := testBit_eq_of_mod_pow_eq h (show j < m + 1 by omega)
    simp [h1, h0, hm]

theorem H_mod_congr {x y m : Nat} (h : x % 2 ^ (m + 3) = y % 2 ^ (m + 3)) :
    H x % 2 ^ m = H y % 2 ^ m :=
  G0_mod_congr (G1_mod_congr (G0_mod_congr h))

theorem iterH_mod_congr {x y m : Nat} : ∀ k,
    x % 2 ^ (m + 3 * k) = y % 2 ^ (m + 3 * k) → iterH k x % 2 ^ m = iterH k y % 2 ^ m
  | 0, h => h
  | k + 1, h => by
    have hstep : H x % 2 ^ (m + 3 * k) = H y % 2 ^ (m + 3 * k) :=
      H_mod_congr (by simpa [Nat.mul_succ, Nat.add_assoc] using h)
    exact iterH_mod_congr k hstep

theorem step010_mod_congr {t x y m : Nat} (h : x % 2 ^ (m + 1) = y % 2 ^ (m + 1)) :
    step010 t x % 2 ^ m = step010 t y % 2 ^ m := by
  unfold step010
  split
  · exact G1_mod_congr h
  · exact G0_mod_congr h

theorem iter010_mod_congr {x y m : Nat} : ∀ t,
    x % 2 ^ (m + t) = y % 2 ^ (m + t) → iter010 t x % 2 ^ m = iter010 t y % 2 ^ m
  | 0, h => h
  | t + 1, h => by
    have hprev : iter010 t x % 2 ^ (m + 1) = iter010 t y % 2 ^ (m + 1) := by
      apply iter010_mod_congr t
      have heq : m + 1 + t = m + (t + 1) := by omega
      rw [heq]; exact h
    exact step010_mod_congr hprev

/-- Universal Finite-Support Gap-Killing Lemma: if `x` and `y` agree modulo `2^M` and `N ≤ M`,
then `x` and `y` have identical `*01` survival through tick `N - 1`. -/
theorem survivesTo_of_mod_eq {x y M N : Nat} (hxy : x % 2 ^ M = y % 2 ^ M) (hNM : N ≤ M) :
    SurvivesTo x N ↔ SurvivesTo y N := by
  have hbit : ∀ t, t < N → (iter010 t x).testBit 0 = (iter010 t y).testBit 0 := by
    intro t ht
    have hm : x % 2 ^ (1 + t) = y % 2 ^ (1 + t) := by
      apply mod_pow_eq_of_testBit
      intro j hj
      exact testBit_eq_of_mod_pow_eq hxy (by omega)
    have hit := iter010_mod_congr t hm
    exact testBit_eq_of_mod_pow_eq hit (by omega)
  constructor <;> intro hs t ht
  · rcases hs t ht with ⟨h1, h2⟩
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rw [← hbit t ht]; exact h1 hm
    · rw [← hbit t ht]; exact h2 hm
  · rcases hs t ht with ⟨h1, h2⟩
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rw [hbit t ht]; exact h1 hm
    · rw [hbit t ht]; exact h2 hm

/-- Exact 1-cycle admissibility: `x` satisfies one `*01` cycle iff `x % 8 = 0 ∨ x % 8 = 7`. -/
theorem one_cycle_ok_iff_mod8 (x : Nat) :
    ((G0 x).testBit 0 = false ∧ (G1 (G0 x)).testBit 0 = true) ↔ (x % 8 = 0 ∨ x % 8 = 7) := by
  have hx : x % 2 ^ 3 = (x % 8) % 2 ^ 3 := by simp
  have hg0 : (G0 x).testBit 0 = (G0 (x % 8)).testBit 0 := by
    have h1 : x % 2 ^ (1 + 1) = (x % 8) % 2 ^ (1 + 1) := by
      apply mod_pow_eq_of_testBit; intro j hj
      exact testBit_eq_of_mod_pow_eq hx (by omega)
    exact testBit_eq_of_mod_pow_eq (G0_mod_congr h1) (by omega)
  have hg1 : (G1 (G0 x)).testBit 0 = (G1 (G0 (x % 8))).testBit 0 :=
    testBit_eq_of_mod_pow_eq (G1_mod_congr (G0_mod_congr hx)) (by omega)
  rw [hg0, hg1]
  have hlt : x % 8 < 8 := Nat.mod_lt x (by omega)
  generalize x % 8 = r at hlt ⊢
  match r with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | r + 8 => omega

theorem G0_mod4_of_mod8 (x : Nat) (h : x % 8 = 0 ∨ x % 8 = 7) : G0 x % 4 = 0 := by
  have hx : x % 2 ^ 3 = (x % 8) % 2 ^ 3 := by simp
  have hmod : G0 x % 2 ^ 2 = G0 (x % 8) % 2 ^ 2 := G0_mod_congr hx
  change G0 x % 4 = 0
  rw [show (4 : Nat) = 2 ^ 2 by rfl, hmod]
  rcases h with h0 | h7
  · rw [h0]; decide
  · rw [h7]; decide

/-- On every multiple of `4`, `G1 y = G0 y + 1` holds identically as integers. -/
theorem G1_eq_G0_add_one_of_mod4 (y : Nat) (hy : y % 4 = 0) : G1 y = G0 y + 1 := by
  have hb0 : y.testBit 0 = false := by
    rw [Nat.testBit_zero]; exact decide_eq_false (by omega)
  have hb1 : y.testBit 1 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_false (by omega)
  have hg0_even : (G0 y).testBit 0 = false := by
    rw [testBit_G0_zero, hb0, hb1]; rfl
  have hg0_mod2 : G0 y % 2 = 0 := by
    have h := Nat.testBit_zero (G0 y)
    rw [hg0_even] at h
    have hne : ¬ (G0 y % 2 = 1) := of_decide_eq_false h.symm
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero =>
    rw [testBit_G1_zero, hb1, Nat.testBit_zero]
    exact (decide_eq_true (by omega)).symm
  | succ j =>
    rw [testBit_G1_succ]
    have hadd : (G0 y + 1).testBit (j + 1) = (G0 y).testBit (j + 1) := by
      have hd : (G0 y + 1) / 2 = G0 y / 2 := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, hd]
    exact hadd.symm

/-- On every `*01`-admissible state `x % 8 ∈ {0, 7}`, `H x = G0 (G0 (G0 x) + 1)`. -/
theorem H_eq_G0_G0_add_one (x : Nat) (h : x % 8 = 0 ∨ x % 8 = 7) :
    H x = G0 (G0 (G0 x) + 1) := by
  unfold H
  rw [G1_eq_G0_add_one_of_mod4 (G0 x) (G0_mod4_of_mod8 x h)]

/-! ## Section 3: Exact Carry-Cluster Arithmetic for `G0` and `H` -/

theorem eight_dvd_two_G0_add (x : Nat) : 8 ∣ (2 * G0 x + x + x % 2) := by
  have hmod : (2 * G0 x + x + x % 2) % 8 = 0 := by
    have hx4 : x % 2 ^ 4 = (x % 16) % 2 ^ 4 := by simp
    have hg0_mod4 : G0 x % 4 = G0 (x % 16) % 4 := by
      have h3 : x % 2 ^ 3 = (x % 16) % 2 ^ 3 := by
        apply mod_pow_eq_of_testBit; intro j hj
        exact testBit_eq_of_mod_pow_eq hx4 (by omega)
      exact G0_mod_congr h3
    have hcalc : (2 * G0 x + x + x % 2) % 8 =
        (2 * (G0 (x % 16) % 4) + (x % 16) % 8 + (x % 16) % 2) % 8 := by
      omega
    rw [hcalc]
    have hlt : x % 16 < 16 := Nat.mod_lt x (by omega)
    generalize x % 16 = r at hlt ⊢
    match r with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
    | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | 12 => decide | 13 => decide | 14 => decide | 15 => decide
    | r + 16 => omega
  exact Nat.dvd_of_mod_eq_zero hmod

/-- The carry-cluster integer `K(x)` satisfying `2 * G0 x + x + x % 2 = 8 * K(x)`. -/
def clusterCarry (x : Nat) : Nat := (2 * G0 x + x + x % 2) / 8

theorem G0_carry_identity (x : Nat) :
    2 * G0 x + x + x % 2 = 8 * clusterCarry x := by
  unfold clusterCarry
  have hd := eight_dvd_two_G0_add x
  omega

theorem G1_carry_identity_of_mod4 (y : Nat) (hy : y % 4 = 0) :
    2 * G1 y + y = 8 * clusterCarry y + 2 := by
  have h1 := G1_eq_G0_add_one_of_mod4 y hy
  have h0 := G0_carry_identity y
  have hy2 : y % 2 = 0 := by omega
  omega

/-- Exact 3-step carry-cluster identity for `H = G0 ∘ G1 ∘ G0` on every `*01`-admissible state. -/
theorem H_carry_cluster_identity (x : Nat) (h : x % 8 = 0 ∨ x % 8 = 7) :
    8 * H x + x + x % 2 + 8 + 16 * clusterCarry (G0 x) =
      8 * clusterCarry x + 32 * clusterCarry (G1 (G0 x)) := by
  have hy4 : G0 x % 4 = 0 := G0_mod4_of_mod8 x h
  have hz_odd : G1 (G0 x) % 2 = 1 := by
    have hok := (one_cycle_ok_iff_mod8 x).2 h
    have hb := Nat.testBit_zero (G1 (G0 x))
    rw [hok.2] at hb
    exact of_decide_eq_true hb.symm
  have e1 := G0_carry_identity x
  have e2 := G1_carry_identity_of_mod4 (G0 x) hy4
  have e3 := G0_carry_identity (G1 (G0 x))
  rw [hz_odd] at e3
  unfold H
  omega

/-- Reduced 3-step carry-cluster identity after dividing by `8`. -/
theorem H_carry_cluster_identity_div8 (x : Nat) (h : x % 8 = 0 ∨ x % 8 = 7) :
    H x + (x + x % 2) / 8 + 1 + 2 * clusterCarry (G0 x) =
      clusterCarry x + 4 * clusterCarry (G1 (G0 x)) := by
  have hid := H_carry_cluster_identity x h
  have h8 : (x + x % 2) % 8 = 0 := by omega
  omega

/-! ## Section 4: Exact Bit-Length Growth, Mantissa Trapping, and `zero_dies_at_5` -/

theorem G0_bounds {x W : Nat} (hlo : 2 ^ W ≤ x) (hhi : x < 2 ^ (W + 1)) :
    3 * 2 ^ W ≤ G0 x ∧ G0 x < 2 ^ (W + 2) := by
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  have hbitW : x.testBit W = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ]; omega
    have hd1 : 1 ≤ x / 2 ^ W := (Nat.le_div_iff_mul_le hpos).2 (by omega)
    have hd2 : x / 2 ^ W < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have hd : x / 2 ^ W = 1 := by omega
    simp [hd]
  have hbit_gt : ∀ j, W < j → x.testBit j = false := by
    intro j hj
    apply testBit_eq_false_of_lt'
    have hpow : 2 ^ (W + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hg_hi : ∀ j, W + 2 ≤ j → (G0 x).testBit j = false := by
    intro j hj
    rw [testBit_G0]
    have h1 := hbit_gt (j + 1) (by omega)
    have h0 := hbit_gt j (by omega)
    have hm : (if j = 0 then false else x.testBit (j - 1)) = false := by
      split
      · rfl
      · exact hbit_gt (j - 1) (by omega)
    simp [h1, h0, hm]
  have hlt : G0 x < 2 ^ (W + 2) := by
    have hmod : G0 x % 2 ^ (W + 2) = G0 x := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < W + 2
      · simp [hj]
      · simp [hj, hg_hi j (by omega)]
    rw [← hmod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hgW1 : (G0 x).testBit (W + 1) = true := by
    rw [testBit_G0_succ, hbit_gt (W + 2) (by omega), hbit_gt (W + 1) (by omega), hbitW]
    rfl
  have hgW : (G0 x).testBit W = true := by
    rw [testBit_G0, hbit_gt (W + 1) (by omega), hbitW]
    simp
  have hdiv : G0 x / 2 ^ W = 3 := by
    have hpow : 2 ^ (W + 2) = 4 * 2 ^ W := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hlt4 : G0 x / 2 ^ W < 4 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have hb0 : (G0 x / 2 ^ W) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hgW
      exact of_decide_eq_true hgW
    have hb1 : (G0 x / 2 ^ W) / 2 % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hgW1
      have hdiv2 : G0 x / 2 ^ (W + 1) = (G0 x / 2 ^ W) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv2] at hgW1
      exact of_decide_eq_true hgW1
    generalize G0 x / 2 ^ W = q at hlt4 hb0 hb1 ⊢
    omega
  constructor
  · have hmul := Nat.div_add_mod (G0 x) (2 ^ W)
    rw [hdiv] at hmul
    omega
  · exact hlt

theorem G1_bounds {x W : Nat} (hW : 1 ≤ W) (hlo : 2 ^ W ≤ x) (hhi : x < 2 ^ (W + 1)) :
    3 * 2 ^ W ≤ G1 x ∧ G1 x < 2 ^ (W + 2) := by
  have hg0 := G0_bounds hlo hhi
  have hdiv2 : G1 x / 2 = G0 x / 2 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [← Nat.testBit_succ, ← Nat.testBit_succ]
    exact testBit_G1_succ x j
  cases W with
  | zero => omega
  | succ W' =>
    have hpow : 2 ^ (W' + 1) = 2 * 2 ^ W' := by rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (W' + 1 + 2) = 2 * 2 ^ (W' + 2) := by
      rw [show W' + 1 + 2 = (W' + 2) + 1 by omega, Nat.pow_succ]; omega
    omega

/-- Exact `+3` bit-length growth and `[3/4, 1)` mantissa trapping for `H` on ALL positive integers. -/
theorem H_bounds {x W : Nat} (hlo : 2 ^ W ≤ x) (hhi : x < 2 ^ (W + 1)) :
    3 * 2 ^ (W + 2) ≤ H x ∧ H x < 2 ^ (W + 4) := by
  have h1 := G0_bounds hlo hhi
  have h1lo : 2 ^ (W + 1) ≤ G0 x := by
    have : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ]; omega
    omega
  have h2 := G1_bounds (W := W + 1) (by omega) h1lo h1.2
  have h2lo : 2 ^ (W + 2) ≤ G1 (G0 x) := by
    have : 2 ^ (W + 2) = 2 * 2 ^ (W + 1) := by rw [Nat.pow_succ]; omega
    omega
  exact G0_bounds h2lo h2.2

theorem H_strict_gt {x : Nat} (hx : 0 < x) : x < H x := by
  have hlo : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
  have hhi : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hb := H_bounds hlo hhi
  have hpow : 2 ^ (Nat.log2 x + 2) = 2 * 2 ^ (Nat.log2 x + 1) := by rw [Nat.pow_succ]; omega
  omega

theorem iterH_strict_gt {x p : Nat} (hx : 0 < x) (hp : 1 ≤ p) : x < iterH p x := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [iterH_succ_right]
    cases p with
    | zero => simpa [iterH] using H_strict_gt hx
    | succ p' =>
      have h1 := ih (by omega)
      have h2 := H_strict_gt (by omega : 0 < iterH (p' + 1) x)
      omega

theorem zero_dies_at_5 : ¬ SurvivesTo 0 6 := by
  intro h
  have h5 := (h 5 (by omega)).2 (by decide)
  have hev : (iter010 5 0).testBit 0 = false := by decide
  rw [hev] at h5
  exact Bool.noConfusion h5

/-! ## Section 5: Exact 9-Branch Unconditional Integer Collision Theorem for `H` -/

theorem H_testBit_eq_of_high_eq {x y B j : Nat}
    (hhi : ∀ i, B ≤ i → x.testBit i = y.testBit i) (hj : B + 3 ≤ j) :
    (H x).testBit j = (H y).testBit j := by
  rw [testBit_H_ge3 x j (by omega), testBit_H_ge3 y j (by omega)]
  rw [hhi (j - 3) (by omega), hhi (j - 2) (by omega), hhi (j - 1) (by omega),
      hhi j (by omega), hhi (j + 1) (by omega), hhi (j + 2) (by omega), hhi (j + 3) (by omega)]

theorem H_collision_cylinder_general {M r1 r2 B S : Nat}
    (hdiff : r1 / 2 ^ B = r2 / 2 ^ B)
    (hBM : B ≤ M)
    (hS : B + 6 ≤ M + S)
    (hcheck : ∀ q : Fin (2 ^ S),
      H (q.val * 2 ^ M + r1) % 2 ^ (B + 3) = H (q.val * 2 ^ M + r2) % 2 ^ (B + 3)) :
    ∀ k : Nat, H (k * 2 ^ M + r1) = H (k * 2 ^ M + r2) := by
  intro k
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < B + 3
  · have hmod_step : ∀ r, (k * 2 ^ M + r) % 2 ^ (B + 6) =
        ((k % 2 ^ S) * 2 ^ M + r) % 2 ^ (B + 6) := by
      intro r
      have hdvd : 2 ^ (B + 6) ∣ 2 ^ (M + S) := Nat.pow_dvd_pow 2 hS
      have hmul : k * 2 ^ M + r = (k / 2 ^ S) * 2 ^ (M + S) + ((k % 2 ^ S) * 2 ^ M + r) := by
        have hk : k = (k / 2 ^ S) * 2 ^ S + k % 2 ^ S := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod k (2 ^ S)).symm
        have hpow : 2 ^ (M + S) = 2 ^ S * 2 ^ M := by rw [Nat.pow_add, Nat.mul_comm]
        calc k * 2 ^ M + r
            = ((k / 2 ^ S) * 2 ^ S + k % 2 ^ S) * 2 ^ M + r := by rw [← hk]
          _ = (k / 2 ^ S) * (2 ^ S * 2 ^ M) + ((k % 2 ^ S) * 2 ^ M + r) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          _ = (k / 2 ^ S) * 2 ^ (M + S) + ((k % 2 ^ S) * 2 ^ M + r) := by rw [hpow]
      rw [hmul]
      rcases hdvd with ⟨c, hc⟩
      rw [hc, Nat.add_mod]
      have hz : ((k / 2 ^ S) * (2 ^ (B + 6) * c)) % 2 ^ (B + 6) = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k / 2 ^ S), Nat.mul_assoc, Nat.mul_mod_right]
      rw [hz, Nat.zero_add, Nat.mod_mod]
    have hmod1 : H (k * 2 ^ M + r1) % 2 ^ (B + 3) = H ((k % 2 ^ S) * 2 ^ M + r1) % 2 ^ (B + 3) :=
      H_mod_congr (hmod_step r1)
    have hmod2 : H (k * 2 ^ M + r2) % 2 ^ (B + 3) = H ((k % 2 ^ S) * 2 ^ M + r2) % 2 ^ (B + 3) :=
      H_mod_congr (hmod_step r2)
    have hchk := hcheck ⟨k % 2 ^ S, Nat.mod_lt k (Nat.two_pow_pos S)⟩
    have heq : H (k * 2 ^ M + r1) % 2 ^ (B + 3) = H (k * 2 ^ M + r2) % 2 ^ (B + 3) := by
      rw [hmod1, hmod2]; exact hchk
    exact testBit_eq_of_mod_pow_eq heq hj
  · apply H_testBit_eq_of_high_eq (B := B) _ (by omega)
    intro i hi
    have hdiv_eq : (k * 2 ^ M + r1) / 2 ^ B = (k * 2 ^ M + r2) / 2 ^ B := by
      have hpow : 2 ^ M = 2 ^ (M - B) * 2 ^ B := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hBM]
      rw [hpow, ← Nat.mul_assoc,
          Nat.add_comm (k * 2 ^ (M - B) * 2 ^ B) r1,
          Nat.add_comm (k * 2 ^ (M - B) * 2 ^ B) r2,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos B),
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos B), hdiff]
    have htb : ∀ n, n.testBit i = (n / 2 ^ B).testBit (i - B) := by
      intro n
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hi]
    rw [htb, htb, hdiv_eq]

/-- Exact 9-Branch Unconditional Integer Collision Theorem for `H` (arithmetic integer-offset form
of `Rule30FirstBitForgetting`). -/
theorem H_forgetting_branch1 (k : Nat) : H (k * 2 ^ 5 + 24) = H (k * 2 ^ 5 + 23) :=
  H_collision_cylinder_general (M := 5) (r1 := 24) (r2 := 23) (B := 4) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch2 (k : Nat) : H (k * 2 ^ 7 + 96) = H (k * 2 ^ 7 + 95) :=
  H_collision_cylinder_general (M := 7) (r1 := 96) (r2 := 95) (B := 6) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch3 (k : Nat) : H (k * 2 ^ 10 + 800) = H (k * 2 ^ 10 + 671) :=
  H_collision_cylinder_general (M := 10) (r1 := 800) (r2 := 671) (B := 9) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch4 (k : Nat) : H (k * 2 ^ 14 + 11552) = H (k * 2 ^ 14 + 12447) :=
  H_collision_cylinder_general (M := 14) (r1 := 11552) (r2 := 12447) (B := 13) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch5 (k : Nat) : H (k * 2 ^ 17 + 97568) = H (k * 2 ^ 17 + 98463) :=
  H_collision_cylinder_general (M := 17) (r1 := 97568) (r2 := 98463) (B := 16) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch6 (k : Nat) : H (k * 2 ^ 21 + 1375520) = H (k * 2 ^ 21 + 1638559) :=
  H_collision_cylinder_general (M := 21) (r1 := 1375520) (r2 := 1638559) (B := 20) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch7 (k : Nat) : H (k * 2 ^ 23 + 6356256) = H (k * 2 ^ 23 + 6095007) :=
  H_collision_cylinder_general (M := 23) (r1 := 6356256) (r2 := 6095007) (B := 22) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch8 (k : Nat) : H (k * 2 ^ 26 + 50396448) = H (k * 2 ^ 26 + 50135199) :=
  H_collision_cylinder_general (M := 26) (r1 := 50396448) (r2 := 50135199) (B := 25) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

theorem H_forgetting_branch9 (k : Nat) : H (k * 2 ^ 27 + 100728096) = H (k * 2 ^ 27 + 100466847) :=
  H_collision_cylinder_general (M := 27) (r1 := 100728096) (r2 := 100466847) (B := 26) (S := 5)
    (by decide) (by omega) (by omega) (by decide) k

/-! ## Section 6: Exact Unconditional Valuation Drop of `G0`, `G1`, `H` -/

theorem xor_ne_of_left_ne {a1 a2 b : Bool} (h : a1 ≠ a2) :
    xor a1 b ≠ xor a2 b := by
  cases a1 <;> cases a2 <;> cases b <;> simp_all

theorem G0_val_drop {x y k : Nat} (heq : x % 2 ^ (k + 1) = y % 2 ^ (k + 1))
    (hne : x.testBit (k + 1) ≠ y.testBit (k + 1)) :
    G0 x % 2 ^ k = G0 y % 2 ^ k ∧ (G0 x).testBit k ≠ (G0 y).testBit k := by
  refine ⟨G0_mod_congr heq, ?_⟩
  rw [testBit_G0, testBit_G0]
  have h0 := testBit_eq_of_mod_pow_eq heq (show k < k + 1 by omega)
  have hm : (if k = 0 then false else x.testBit (k - 1)) =
            (if k = 0 then false else y.testBit (k - 1)) := by
    split
    · rfl
    · exact testBit_eq_of_mod_pow_eq heq (by omega)
  rw [h0, hm]
  exact xor_ne_of_left_ne hne

theorem G1_val_drop {x y k : Nat} (heq : x % 2 ^ (k + 1) = y % 2 ^ (k + 1))
    (hne : x.testBit (k + 1) ≠ y.testBit (k + 1)) :
    G1 x % 2 ^ k = G1 y % 2 ^ k ∧ (G1 x).testBit k ≠ (G1 y).testBit k := by
  refine ⟨G1_mod_congr heq, ?_⟩
  rw [testBit_G1, testBit_G1]
  have h0 := testBit_eq_of_mod_pow_eq heq (show k < k + 1 by omega)
  have hm : (if k = 0 then true else x.testBit (k - 1)) =
            (if k = 0 then true else y.testBit (k - 1)) := by
    split
    · rfl
    · exact testBit_eq_of_mod_pow_eq heq (by omega)
  rw [h0, hm]
  exact xor_ne_of_left_ne hne

theorem H_val_drop {x y k : Nat} (heq : x % 2 ^ (k + 3) = y % 2 ^ (k + 3))
    (hne : x.testBit (k + 3) ≠ y.testBit (k + 3)) :
    H x % 2 ^ k = H y % 2 ^ k ∧ (H x).testBit k ≠ (H y).testBit k := by
  have h1 := G0_val_drop (k := k + 2) heq hne
  have h2 := G1_val_drop (k := k + 1) h1.1 h1.2
  exact G0_val_drop (k := k) h2.1 h2.2

theorem iterH_val_drop {x y k : Nat} : ∀ m,
    x % 2 ^ (k + 3 * m) = y % 2 ^ (k + 3 * m) →
    x.testBit (k + 3 * m) ≠ y.testBit (k + 3 * m) →
    iterH m x % 2 ^ k = iterH m y % 2 ^ k ∧ (iterH m x).testBit k ≠ (iterH m y).testBit k
  | 0, heq, hne => ⟨heq, hne⟩
  | m + 1, heq, hne => by
    have hstep := H_val_drop (k := k + 3 * m)
      (by simpa [Nat.mul_succ, Nat.add_assoc] using heq)
      (by simpa [Nat.mul_succ, Nat.add_assoc] using hne)
    exact iterH_val_drop m hstep.1 hstep.2

/-! ## Section 7: Dual Rational Fixed Points `q0 = -424/1365`, `q1 = -53/1365` & `11/12` Transducer -/

/-- Period-12 bit stream of `q0 = -424/1365` (`etherLeft`): `000111110010` (`0x4f8 = 1272`). -/
def q0Bit (j : Nat) : Bool := (1272 : Nat).testBit (j % 12)

/-- Period-12 bit stream of `q1 = -53/1365 = q0 / 8`: `111110010000` (`0x09f = 159`). -/
def q1Bit (j : Nat) : Bool := (159 : Nat).testBit (j % 12)

/-- Truncation `q0 mod 2^W = (-424/1365) mod 2^W`. -/
def q0Mod : Nat → Nat
  | 0 => 0
  | W + 1 => q0Mod W + (if q0Bit W then 2 ^ W else 0)

/-- Truncation `q1 mod 2^W = (-53/1365) mod 2^W`. -/
def q1Mod : Nat → Nat
  | 0 => 0
  | W + 1 => q1Mod W + (if q1Bit W then 2 ^ W else 0)

theorem q0Mod_lt (W : Nat) : q0Mod W < 2 ^ W := by
  induction W with
  | zero => decide
  | succ W ih =>
    unfold q0Mod
    rw [Nat.pow_succ]
    cases q0Bit W <;> simp <;> omega

theorem q1Mod_lt (W : Nat) : q1Mod W < 2 ^ W := by
  induction W with
  | zero => decide
  | succ W ih =>
    unfold q1Mod
    rw [Nat.pow_succ]
    cases q1Bit W <;> simp <;> omega

theorem add_two_pow_testBit {a W j : Nat} (hlt : a < 2 ^ W) :
    (a + 2 ^ W).testBit j = (a.testBit j || decide (j = W)) := by
  by_cases hj : j < W
  · have hmod : (a + 2 ^ W) % 2 ^ W = a % 2 ^ W := by simp
    have h1 := testBit_eq_of_mod_pow_eq hmod hj
    have hne : j ≠ W := by omega
    simp [h1, hne]
  · by_cases heq : j = W
    · subst heq
      have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
        rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      simp
    · have hgt : W < j := by omega
      have h2W : a + 2 ^ W < 2 ^ j := by
        have h1 : 2 ^ (W + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at h1
        omega
      rw [testBit_eq_false_of_lt' h2W, testBit_eq_false_of_lt' (by omega)]
      simp [heq]

theorem q0Mod_testBit (W j : Nat) :
    (q0Mod W).testBit j = (decide (j < W) && q0Bit j) := by
  induction W with
  | zero => simp [q0Mod]
  | succ W ih =>
    unfold q0Mod
    cases hb : q0Bit W with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hj : j < W
      · have hj' : j < W + 1 := by omega
        simp [hj, hj']
      · by_cases heq : j = W
        · subst heq; simp [hb]
        · have hj' : ¬ j < W + 1 := by omega
          simp [hj, hj']
    | true =>
      simp only [↓reduceIte, add_two_pow_testBit (q0Mod_lt W), ih]
      by_cases hj : j < W
      · have hj' : j < W + 1 := by omega
        have hne : j ≠ W := by omega
        simp [hj, hj', hne]
      · by_cases heq : j = W
        · subst heq; simp [hb]
        · have hj' : ¬ j < W + 1 := by omega
          have hne : j ≠ W := by omega
          simp [hj, hj', hne]

theorem q1Mod_testBit (W j : Nat) :
    (q1Mod W).testBit j = (decide (j < W) && q1Bit j) := by
  induction W with
  | zero => simp [q1Mod]
  | succ W ih =>
    unfold q1Mod
    cases hb : q1Bit W with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      by_cases hj : j < W
      · have hj' : j < W + 1 := by omega
        simp [hj, hj']
      · by_cases heq : j = W
        · subst heq; simp [hb]
        · have hj' : ¬ j < W + 1 := by omega
          simp [hj, hj']
    | true =>
      simp only [↓reduceIte, add_two_pow_testBit (q1Mod_lt W), ih]
      by_cases hj : j < W
      · have hj' : j < W + 1 := by omega
        have hne : j ≠ W := by omega
        simp [hj, hj', hne]
      · by_cases heq : j = W
        · subst heq; simp [hb]
        · have hj' : ¬ j < W + 1 := by omega
          have hne : j ≠ W := by omega
          simp [hj, hj', hne]

theorem q0Mod_add_12 (W : Nat) : q0Mod (W + 12) = 1272 + 2 ^ 12 * q0Mod W := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [q0Mod_testBit]
  have h1272 : 1272 < 2 ^ 12 := by decide
  by_cases hj : j < 12
  · have hmod : (1272 + 2 ^ 12 * q0Mod W) % 2 ^ 12 = 1272 % 2 ^ 12 := by simp
    rw [testBit_eq_of_mod_pow_eq hmod hj]
    have hjW : j < W + 12 := by omega
    simp only [decide_eq_true hjW, Bool.true_and, q0Bit, Nat.mod_eq_of_lt hj]
  · have hdiv : (1272 + 2 ^ 12 * q0Mod W) / 2 ^ 12 = q0Mod W := by
      rw [Nat.mul_comm (2 ^ 12), Nat.add_mul_div_right _ _ (Nat.two_pow_pos 12),
          Nat.div_eq_of_lt h1272, Nat.zero_add]
    have htb : (1272 + 2 ^ 12 * q0Mod W).testBit j = (q0Mod W).testBit (j - 12) := by
      conv => rhs; rw [← hdiv]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [htb, q0Mod_testBit]
    have hmod12 : (j - 12) % 12 = j % 12 := by omega
    have hlt_iff : (j < W + 12) ↔ (j - 12 < W) := by omega
    by_cases h1 : j - 12 < W
    · have h2 : j < W + 12 := hlt_iff.2 h1
      simp [h1, h2, q0Bit, hmod12]
    · have h2 : ¬ j < W + 12 := fun hh => h1 (hlt_iff.1 hh)
      simp [h1, h2]

theorem q1Mod_add_12 (W : Nat) : q1Mod (W + 12) = 159 + 2 ^ 12 * q1Mod W := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [q1Mod_testBit]
  have h159 : 159 < 2 ^ 12 := by decide
  by_cases hj : j < 12
  · have hmod : (159 + 2 ^ 12 * q1Mod W) % 2 ^ 12 = 159 % 2 ^ 12 := by simp
    rw [testBit_eq_of_mod_pow_eq hmod hj]
    have hjW : j < W + 12 := by omega
    simp only [decide_eq_true hjW, Bool.true_and, q1Bit, Nat.mod_eq_of_lt hj]
  · have hdiv : (159 + 2 ^ 12 * q1Mod W) / 2 ^ 12 = q1Mod W := by
      rw [Nat.mul_comm (2 ^ 12), Nat.add_mul_div_right _ _ (Nat.two_pow_pos 12),
          Nat.div_eq_of_lt h159, Nat.zero_add]
    have htb : (159 + 2 ^ 12 * q1Mod W).testBit j = (q1Mod W).testBit (j - 12) := by
      conv => rhs; rw [← hdiv]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [htb, q1Mod_testBit]
    have hmod12 : (j - 12) % 12 = j % 12 := by omega
    have hlt_iff : (j < W + 12) ↔ (j - 12 < W) := by omega
    by_cases h1 : j - 12 < W
    · have h2 : j < W + 12 := hlt_iff.2 h1
      simp [h1, h2, q1Bit, hmod12]
    · have h2 : ¬ j < W + 12 := fun hh => h1 (hlt_iff.1 hh)
      simp [h1, h2]

/-- Exact closed-form identity: `1365 * q0Mod (12 * k + r) + 424 = (1365 * q0Mod r + 424) * 2^(12*k)`. -/
theorem q0Mod_1365_exact (k r : Nat) :
    1365 * q0Mod (12 * k + r) + 424 = (1365 * q0Mod r + 424) * 2 ^ (12 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : 12 * (k + 1) + r = (12 * k + r) + 12 := by omega
    rw [heq, q0Mod_add_12]
    have hpow : 2 ^ (12 * (k + 1)) = 2 ^ 12 * 2 ^ (12 * k) := by
      rw [show 12 * (k + 1) = 12 + 12 * k by omega, Nat.pow_add]
    rw [hpow]
    have hbase : 1365 * 1272 + 424 = 424 * 2 ^ 12 := by decide
    calc 1365 * (1272 + 2 ^ 12 * q0Mod (12 * k + r)) + 424
        = (1365 * 1272 + 424) + 2 ^ 12 * (1365 * q0Mod (12 * k + r)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 1365 (2 ^ 12), Nat.mul_assoc]; omega
      _ = 424 * 2 ^ 12 + 2 ^ 12 * (1365 * q0Mod (12 * k + r)) := by rw [hbase]
      _ = 2 ^ 12 * (1365 * q0Mod (12 * k + r) + 424) := by
            rw [Nat.mul_add, Nat.mul_comm 424 (2 ^ 12), Nat.add_comm]
      _ = 2 ^ 12 * ((1365 * q0Mod r + 424) * 2 ^ (12 * k)) := by rw [ih]
      _ = (1365 * q0Mod r + 424) * (2 ^ 12 * 2 ^ (12 * k)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 12), Nat.mul_assoc]

/-- Exact closed-form identity: `1365 * q1Mod (12 * k + r) + 53 = (1365 * q1Mod r + 53) * 2^(12*k)`. -/
theorem q1Mod_1365_exact (k r : Nat) :
    1365 * q1Mod (12 * k + r) + 53 = (1365 * q1Mod r + 53) * 2 ^ (12 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : 12 * (k + 1) + r = (12 * k + r) + 12 := by omega
    rw [heq, q1Mod_add_12]
    have hpow : 2 ^ (12 * (k + 1)) = 2 ^ 12 * 2 ^ (12 * k) := by
      rw [show 12 * (k + 1) = 12 + 12 * k by omega, Nat.pow_add]
    rw [hpow]
    have hbase : 1365 * 159 + 53 = 53 * 2 ^ 12 := by decide
    calc 1365 * (159 + 2 ^ 12 * q1Mod (12 * k + r)) + 53
        = (1365 * 159 + 53) + 2 ^ 12 * (1365 * q1Mod (12 * k + r)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 1365 (2 ^ 12), Nat.mul_assoc]; omega
      _ = 53 * 2 ^ 12 + 2 ^ 12 * (1365 * q1Mod (12 * k + r)) := by rw [hbase]
      _ = 2 ^ 12 * (1365 * q1Mod (12 * k + r) + 53) := by
            rw [Nat.mul_add, Nat.mul_comm 53 (2 ^ 12), Nat.add_comm]
      _ = 2 ^ 12 * ((1365 * q1Mod r + 53) * 2 ^ (12 * k)) := by rw [ih]
      _ = (1365 * q1Mod r + 53) * (2 ^ 12 * 2 ^ (12 * k)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 12), Nat.mul_assoc]

theorem q0Mod_1365_dvd (W : Nat) : 2 ^ W ∣ (1365 * q0Mod W + 424) := by
  have hdecomp : W = 12 * (W / 12) + W % 12 := (Nat.div_add_mod W 12).symm
  conv => rhs; rw [hdecomp]
  rw [q0Mod_1365_exact]
  have hr : 2 ^ (W % 12) ∣ (1365 * q0Mod (W % 12) + 424) := by
    have hlt : W % 12 < 12 := Nat.mod_lt W (by omega)
    generalize W % 12 = r at hlt ⊢
    match r with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
    | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | r + 12 => omega
  rcases hr with ⟨c, hc⟩
  rw [hc, Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm, ← hdecomp]
  exact Nat.dvd_mul_right _ _

theorem q1Mod_1365_dvd (W : Nat) : 2 ^ W ∣ (1365 * q1Mod W + 53) := by
  have hdecomp : W = 12 * (W / 12) + W % 12 := (Nat.div_add_mod W 12).symm
  conv => rhs; rw [hdecomp]
  rw [q1Mod_1365_exact]
  have hr : 2 ^ (W % 12) ∣ (1365 * q1Mod (W % 12) + 53) := by
    have hlt : W % 12 < 12 := Nat.mod_lt W (by omega)
    generalize W % 12 = r at hlt ⊢
    match r with
    | 0 => decide | 1 => decide | 2 => decide | 3 => decide
    | 4 => decide | 5 => decide | 6 => decide | 7 => decide
    | 8 => decide | 9 => decide | 10 => decide | 11 => decide
    | r + 12 => omega
  rcases hr with ⟨c, hc⟩
  rw [hc, Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm, ← hdecomp]
  exact Nat.dvd_mul_right _ _

private theorem HLocal_q0Bit (j : Nat) (hj : 3 ≤ j) :
    HLocal (q0Bit (j - 3)) (q0Bit (j - 2)) (q0Bit (j - 1))
           (q0Bit j) (q0Bit (j + 1)) (q0Bit (j + 2)) (q0Bit (j + 3)) = q0Bit j := by
  unfold q0Bit
  have h1 : (j - 3) % 12 = (j % 12 + 9) % 12 := by omega
  have h2 : (j - 2) % 12 = (j % 12 + 10) % 12 := by omega
  have h3 : (j - 1) % 12 = (j % 12 + 11) % 12 := by omega
  have h4 : (j + 1) % 12 = (j % 12 + 1) % 12 := by omega
  have h5 : (j + 2) % 12 = (j % 12 + 2) % 12 := by omega
  have h6 : (j + 3) % 12 = (j % 12 + 3) % 12 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  have hlt : j % 12 < 12 := Nat.mod_lt j (by omega)
  generalize j % 12 = r at hlt ⊢
  match r with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | r + 12 => omega

private theorem HLocal_q1Bit (j : Nat) (hj : 3 ≤ j) :
    HLocal (q1Bit (j - 3)) (q1Bit (j - 2)) (q1Bit (j - 1))
           (q1Bit j) (q1Bit (j + 1)) (q1Bit (j + 2)) (q1Bit (j + 3)) = q1Bit j := by
  unfold q1Bit
  have h1 : (j - 3) % 12 = (j % 12 + 9) % 12 := by omega
  have h2 : (j - 2) % 12 = (j % 12 + 10) % 12 := by omega
  have h3 : (j - 1) % 12 = (j % 12 + 11) % 12 := by omega
  have h4 : (j + 1) % 12 = (j % 12 + 1) % 12 := by omega
  have h5 : (j + 2) % 12 = (j % 12 + 2) % 12 := by omega
  have h6 : (j + 3) % 12 = (j % 12 + 3) % 12 := by omega
  rw [h1, h2, h3, h4, h5, h6]
  have hlt : j % 12 < 12 := Nat.mod_lt j (by omega)
  generalize j % 12 = r at hlt ⊢
  match r with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | r + 12 => omega

/-- `q0 = -424/1365` is an exact 2-adic fixed point of `H`. -/
theorem H_q0Mod (m : Nat) : H (q0Mod (m + 3)) % 2 ^ m = q0Mod m := by
  have hlt := q0Mod_lt m
  rw [← Nat.mod_eq_of_lt hlt]
  apply mod_pow_eq_of_testBit
  intro j hj
  rw [q0Mod_testBit]
  simp only [decide_eq_true hj, Bool.true_and]
  by_cases hj3 : j < 3
  · have hmod : q0Mod (m + 3) % 2 ^ (j + 4) = q0Mod 6 % 2 ^ (j + 4) := by
      apply mod_pow_eq_of_testBit; intro i hi
      rw [q0Mod_testBit, q0Mod_testBit]
      have hi1 : i < m + 3 := by omega
      have hi2 : i < 6 := by omega
      simp [hi1, hi2]
    have hH : H (q0Mod (m + 3)) % 2 ^ (j + 1) = H (q0Mod 6) % 2 ^ (j + 1) :=
      H_mod_congr hmod
    rw [testBit_eq_of_mod_pow_eq hH (by omega)]
    match j with
    | 0 => decide | 1 => decide | 2 => decide | j + 3 => omega
  · rw [testBit_H_ge3 _ j (by omega)]
    repeat rw [q0Mod_testBit]
    simp only [decide_eq_true (show j - 3 < m + 3 by omega),
               decide_eq_true (show j - 2 < m + 3 by omega),
               decide_eq_true (show j - 1 < m + 3 by omega),
               decide_eq_true (show j < m + 3 by omega),
               decide_eq_true (show j + 1 < m + 3 by omega),
               decide_eq_true (show j + 2 < m + 3 by omega),
               decide_eq_true (show j + 3 < m + 3 by omega),
               Bool.true_and]
    exact HLocal_q0Bit j (by omega)

/-- `q1 = -53/1365` is an exact 2-adic fixed point of `H`. -/
theorem H_q1Mod (m : Nat) : H (q1Mod (m + 3)) % 2 ^ m = q1Mod m := by
  have hlt := q1Mod_lt m
  rw [← Nat.mod_eq_of_lt hlt]
  apply mod_pow_eq_of_testBit
  intro j hj
  rw [q1Mod_testBit]
  simp only [decide_eq_true hj, Bool.true_and]
  by_cases hj3 : j < 3
  · have hmod : q1Mod (m + 3) % 2 ^ (j + 4) = q1Mod 6 % 2 ^ (j + 4) := by
      apply mod_pow_eq_of_testBit; intro i hi
      rw [q1Mod_testBit, q1Mod_testBit]
      have hi1 : i < m + 3 := by omega
      have hi2 : i < 6 := by omega
      simp [hi1, hi2]
    have hH : H (q1Mod (m + 3)) % 2 ^ (j + 1) = H (q1Mod 6) % 2 ^ (j + 1) :=
      H_mod_congr hmod
    rw [testBit_eq_of_mod_pow_eq hH (by omega)]
    match j with
    | 0 => decide | 1 => decide | 2 => decide | j + 3 => omega
  · rw [testBit_H_ge3 _ j (by omega)]
    repeat rw [q1Mod_testBit]
    simp only [decide_eq_true (show j - 3 < m + 3 by omega),
               decide_eq_true (show j - 2 < m + 3 by omega),
               decide_eq_true (show j - 1 < m + 3 by omega),
               decide_eq_true (show j < m + 3 by omega),
               decide_eq_true (show j + 1 < m + 3 by omega),
               decide_eq_true (show j + 2 < m + 3 by omega),
               decide_eq_true (show j + 3 < m + 3 by omega),
               Bool.true_and]
    exact HLocal_q1Bit j (by omega)

theorem iterH_q0Mod (k m : Nat) : iterH k (q0Mod (m + 3 * k)) % 2 ^ m = q0Mod m := by
  induction k generalizing m with
  | zero => simp [iterH, Nat.mod_eq_of_lt (q0Mod_lt m)]
  | succ k ih =>
    have h1 : H (q0Mod (m + 3 * (k + 1))) % 2 ^ (m + 3 * k) = q0Mod (m + 3 * k) := by
      have heq : m + 3 * (k + 1) = (m + 3 * k) + 3 := by omega
      rw [heq]; exact H_q0Mod (m + 3 * k)
    have h2 : iterH k (H (q0Mod (m + 3 * (k + 1)))) % 2 ^ m =
              iterH k (q0Mod (m + 3 * k)) % 2 ^ m := by
      apply iterH_mod_congr k
      rw [h1, Nat.mod_eq_of_lt (q0Mod_lt _)]
    change iterH k (H (q0Mod (m + 3 * (k + 1)))) % 2 ^ m = q0Mod m
    rw [h2]
    exact ih m

theorem iterH_q1Mod (k m : Nat) : iterH k (q1Mod (m + 3 * k)) % 2 ^ m = q1Mod m := by
  induction k generalizing m with
  | zero => simp [iterH, Nat.mod_eq_of_lt (q1Mod_lt m)]
  | succ k ih =>
    have h1 : H (q1Mod (m + 3 * (k + 1))) % 2 ^ (m + 3 * k) = q1Mod (m + 3 * k) := by
      have heq : m + 3 * (k + 1) = (m + 3 * k) + 3 := by omega
      rw [heq]; exact H_q1Mod (m + 3 * k)
    have h2 : iterH k (H (q1Mod (m + 3 * (k + 1)))) % 2 ^ m =
              iterH k (q1Mod (m + 3 * k)) % 2 ^ m := by
      apply iterH_mod_congr k
      rw [h1, Nat.mod_eq_of_lt (q1Mod_lt _)]
    change iterH k (H (q1Mod (m + 3 * (k + 1)))) % 2 ^ m = q1Mod m
    rw [h2]
    exact ih m

/-- Helper: cancellation of additive constant modulo `M`. -/
theorem mod_eq_of_add_mod_eq {x y c M : Nat} (hM : 0 < M)
    (h : (x + c) % M = (y + c) % M) : x % M = y % M := by
  have h1 : (x % M + c % M) % M = (y % M + c % M) % M := by
    rw [← Nat.add_mod, ← Nat.add_mod]; exact h
  have hx := Nat.mod_lt x hM
  have hy := Nat.mod_lt y hM
  have hc := Nat.mod_lt c hM
  generalize x % M = xr at h1 hx ⊢
  generalize y % M = yr at h1 hy ⊢
  generalize c % M = cr at h1 hc ⊢
  by_cases hxr : xr + cr < M <;> by_cases hyr : yr + cr < M
  · rw [Nat.mod_eq_of_lt hxr, Nat.mod_eq_of_lt hyr] at h1; omega
  · have h2 : (yr + cr) % M = yr + cr - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hxr, h2] at h1; omega
  · have h2 : (xr + cr) % M = xr + cr - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt hyr] at h1; omega
  · have hx2 : (xr + cr) % M = xr + cr - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hy2 : (yr + cr) % M = yr + cr - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hx2, hy2] at h1; omega

/-- Helper: cancellation of odd factor `1365` modulo `2^k`. -/
theorem mod_pow_of_mul_1365 {a b k : Nat}
    (h : (1365 * a) % 2 ^ k = (1365 * b) % 2 ^ k) : a % 2 ^ k = b % 2 ^ k := by
  induction k generalizing a b with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hlow : a % 2 = b % 2 := by
      have h2 : (1365 * a) % 2 = (1365 * b) % 2 := by
        have ha : (1365 * a) % 2 = ((1365 * a) % (2 ^ k * 2)) % 2 := by
          rw [Nat.mul_comm (2 ^ k) 2, Nat.mod_mul_right_mod]
        have hb : (1365 * b) % 2 = ((1365 * b) % (2 ^ k * 2)) % 2 := by
          rw [Nat.mul_comm (2 ^ k) 2, Nat.mod_mul_right_mod]
        rw [ha, hb, ← Nat.pow_succ, h]
      omega
    have hdiv : (1365 * (a / 2)) % 2 ^ k = (1365 * (b / 2)) % 2 ^ k := by
      have ha : 1365 * a = 2 * (1365 * (a / 2)) + 1365 * (a % 2) := by omega
      have hb : 1365 * b = 2 * (1365 * (b / 2)) + 1365 * (a % 2) := by omega
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub : (2 * (1365 * (a / 2)) + 1365 * (a % 2)) % (2 * 2 ^ k) =
                  (2 * (1365 * (b / 2)) + 1365 * (a % 2)) % (2 * 2 ^ k) := by
        rw [← ha, ← hb, ← hpow]; exact h
      have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0] at hsub
        simp only [Nat.mul_zero, Nat.add_zero] at hsub
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hsub
        omega
      · rw [h1] at hsub
        simp only [Nat.mul_one] at hsub
        have hm : ∀ z, (2 * z + 1365) % (2 * 2 ^ k) = 2 * ((z + 682) % 2 ^ k) + 1 := by
          intro z
          have hz : 2 * z + 1365 = 2 * (z + 682) + 1 := by omega
          rw [hz]
          have hlt := Nat.mod_lt (z + 682) (Nat.two_pow_pos k)
          have hd := Nat.div_add_mod (z + 682) (2 ^ k)
          have hq : 2 * (z + 682) + 1 =
              (2 * 2 ^ k) * ((z + 682) / 2 ^ k) + (2 * ((z + 682) % 2 ^ k) + 1) := by
            calc 2 * (z + 682) + 1
                = 2 * (2 ^ k * ((z + 682) / 2 ^ k) + (z + 682) % 2 ^ k) + 1 := by rw [hd]
              _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
          rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hm, hm] at hsub
        have heq682 : (1365 * (a / 2) + 682) % 2 ^ k = (1365 * (b / 2) + 682) % 2 ^ k := by omega
        exact mod_eq_of_add_mod_eq (Nat.two_pow_pos k) heq682
    have hih := ih hdiv
    apply mod_pow_eq_of_testBit; intro j hj
    cases j with
    | zero => rw [Nat.testBit_zero, Nat.testBit_zero, hlow]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      exact testBit_eq_of_mod_pow_eq hih (by omega)

/-- Translate `1365 * x + 424 = 2^v * u` (`u` odd) to exact bit-agreement with `q0Mod`. -/
theorem q0_val_bits {x v u : Nat} (heq : 1365 * x + 424 = 2 ^ v * u) (hu : u % 2 = 1) :
    x % 2 ^ v = q0Mod v ∧ x.testBit v ≠ (q0Mod (v + 1)).testBit v := by
  have hdvd : 2 ^ v ∣ (1365 * q0Mod v + 424) := q0Mod_1365_dvd v
  have hdvd1 : 2 ^ (v + 1) ∣ (1365 * q0Mod (v + 1) + 424) := q0Mod_1365_dvd (v + 1)
  have hmod_eq : (1365 * x + 424) % 2 ^ v = (1365 * q0Mod v + 424) % 2 ^ v := by
    rw [heq, Nat.mul_mod_right, Nat.mod_eq_zero_of_dvd hdvd]
  have hmul_eq : (1365 * x) % 2 ^ v = (1365 * q0Mod v) % 2 ^ v :=
    mod_eq_of_add_mod_eq (Nat.two_pow_pos v) hmod_eq
  have hxv : x % 2 ^ v = q0Mod v := by
    have h := mod_pow_of_mul_1365 hmul_eq
    rw [Nat.mod_eq_of_lt (q0Mod_lt v)] at h
    exact h
  refine ⟨hxv, ?_⟩
  intro hbit
  have hxv_mod : x % 2 ^ v = q0Mod v % 2 ^ v := by
    rw [Nat.mod_eq_of_lt (q0Mod_lt v)]; exact hxv
  have hxv1 : x % 2 ^ (v + 1) = q0Mod (v + 1) % 2 ^ (v + 1) := by
    apply mod_pow_eq_of_testBit; intro j hj
    by_cases hjv : j < v
    · have h1 := testBit_eq_of_mod_pow_eq hxv_mod hjv
      rw [h1, q0Mod_testBit, q0Mod_testBit]
      have hjv1 : j < v + 1 := by omega
      simp [hjv, hjv1]
    · have hej : j = v := by omega
      subst hej; exact hbit
  have h1365 : (1365 * x + 424) % 2 ^ (v + 1) = (1365 * q0Mod (v + 1) + 424) % 2 ^ (v + 1) := by
    rw [Nat.add_mod, Nat.mul_mod, hxv1, ← Nat.mul_mod, ← Nat.add_mod]
  rw [Nat.mod_eq_zero_of_dvd hdvd1, heq, Nat.pow_succ, Nat.mul_comm (2 ^ v) 2] at h1365
  have hpos := Nat.two_pow_pos v
  have hmul_mod : (2 ^ v * u) % (2 * 2 ^ v) = 2 ^ v * (u % 2) := by
    rw [Nat.mul_comm 2 (2 ^ v), Nat.mul_mod_mul_left]
  rw [hmul_mod, hu, Nat.mul_one] at h1365
  omega

/-- Translate `1365 * x + 53 = 2^v * u` (`u` odd) to exact bit-agreement with `q1Mod`. -/
theorem q1_val_bits {x v u : Nat} (heq : 1365 * x + 53 = 2 ^ v * u) (hu : u % 2 = 1) :
    x % 2 ^ v = q1Mod v ∧ x.testBit v ≠ (q1Mod (v + 1)).testBit v := by
  have hdvd : 2 ^ v ∣ (1365 * q1Mod v + 53) := q1Mod_1365_dvd v
  have hdvd1 : 2 ^ (v + 1) ∣ (1365 * q1Mod (v + 1) + 53) := q1Mod_1365_dvd (v + 1)
  have hmod_eq : (1365 * x + 53) % 2 ^ v = (1365 * q1Mod v + 53) % 2 ^ v := by
    rw [heq, Nat.mul_mod_right, Nat.mod_eq_zero_of_dvd hdvd]
  have hmul_eq : (1365 * x) % 2 ^ v = (1365 * q1Mod v) % 2 ^ v :=
    mod_eq_of_add_mod_eq (Nat.two_pow_pos v) hmod_eq
  have hxv : x % 2 ^ v = q1Mod v := by
    have h := mod_pow_of_mul_1365 hmul_eq
    rw [Nat.mod_eq_of_lt (q1Mod_lt v)] at h
    exact h
  refine ⟨hxv, ?_⟩
  intro hbit
  have hxv_mod : x % 2 ^ v = q1Mod v % 2 ^ v := by
    rw [Nat.mod_eq_of_lt (q1Mod_lt v)]; exact hxv
  have hxv1 : x % 2 ^ (v + 1) = q1Mod (v + 1) % 2 ^ (v + 1) := by
    apply mod_pow_eq_of_testBit; intro j hj
    by_cases hjv : j < v
    · have h1 := testBit_eq_of_mod_pow_eq hxv_mod hjv
      rw [h1, q1Mod_testBit, q1Mod_testBit]
      have hjv1 : j < v + 1 := by omega
      simp [hjv, hjv1]
    · have hej : j = v := by omega
      subst hej; exact hbit
  have h1365 : (1365 * x + 53) % 2 ^ (v + 1) = (1365 * q1Mod (v + 1) + 53) % 2 ^ (v + 1) := by
    rw [Nat.add_mod, Nat.mul_mod, hxv1, ← Nat.mul_mod, ← Nat.add_mod]
  rw [Nat.mod_eq_zero_of_dvd hdvd1, heq, Nat.pow_succ, Nat.mul_comm (2 ^ v) 2] at h1365
  have hpos := Nat.two_pow_pos v
  have hmul_mod : (2 ^ v * u) % (2 * 2 ^ v) = 2 ^ v * (u % 2) := by
    rw [Nat.mul_comm 2 (2 ^ v), Nat.mul_mod_mul_left]
  rw [hmul_mod, hu, Nat.mul_one] at h1365
  omega

/-- Exact valuation mod-3 exclusion around `q0 = -424/1365`:
if `1365 * x + 424 = 2^(3*m + r) * u` with `u` odd and `r ∈ {1, 2}`, then `x` dies at tick `3*m + r`. -/
theorem q0_val_mod3_death {x m r u : Nat} (hr : r = 1 ∨ r = 2) (hu : u % 2 = 1)
    (heq : 1365 * x + 424 = 2 ^ (3 * m + r) * u) :
    ¬ SurvivesTo x (3 * m + r + 1) := by
  have ⟨hmod, hne⟩ := q0_val_bits heq hu
  have hmod' : x % 2 ^ (r + 3 * m) = q0Mod (3 * m + r + 1) % 2 ^ (r + 3 * m) := by
    rw [Nat.add_comm r (3 * m), hmod, ← Nat.mod_eq_of_lt (q0Mod_lt (3 * m + r))]
    apply mod_pow_eq_of_testBit; intro j hj
    rw [q0Mod_testBit, q0Mod_testBit]
    have hj1 : j < 3 * m + r + 1 := by omega
    simp [hj, hj1]
  have hdrop := iterH_val_drop (x := x) (y := q0Mod (3 * m + r + 1)) (k := r) m hmod'
    (by simpa [Nat.add_comm r (3 * m)] using hne)
  have hq : iterH m (q0Mod (3 * m + r + 1)) % 2 ^ (r + 1) = q0Mod (r + 1) % 2 ^ (r + 1) := by
    rw [Nat.mod_eq_of_lt (q0Mod_lt (r + 1))]
    have heq' : 3 * m + r + 1 = (r + 1) + 3 * m := by omega
    rw [heq']; exact iterH_q0Mod m (r + 1)
  have hq_r : iterH m (q0Mod (3 * m + r + 1)) % 2 ^ r = q0Mod r % 2 ^ r := by
    apply mod_pow_eq_of_testBit; intro j hj
    rw [testBit_eq_of_mod_pow_eq hq (by omega), q0Mod_testBit, q0Mod_testBit]
    have hj1 : j < r + 1 := by omega
    simp [hj, hj1]
  have hq_bit : (iterH m (q0Mod (3 * m + r + 1))).testBit r = (q0Mod (r + 1)).testBit r :=
    testBit_eq_of_mod_pow_eq hq (by omega)
  intro hsurv
  have hs := survivesTo_shift_H (k := m) (N := r + 1) hsurv
  rcases hr with rfl | rfl
  · have hb0 : (iterH m x).testBit 0 = false := by
      have h0 := testBit_eq_of_mod_pow_eq hdrop.1 (j := 0) (by omega)
      rw [h0, testBit_eq_of_mod_pow_eq hq_r (j := 0) (by omega)]; decide
    have hb1 : (iterH m x).testBit 1 = true := by
      have h1 := hdrop.2
      rw [hq_bit] at h1
      have hq1 : (q0Mod 2).testBit 1 = false := by decide
      rw [hq1] at h1
      cases hh : (iterH m x).testBit 1 <;> simp_all
    have hfail := (hs 1 (by omega)).1 (by decide)
    change (G0 (iterH m x)).testBit 0 = false at hfail
    rw [testBit_G0_zero, hb0, hb1] at hfail
    exact Bool.noConfusion hfail
  · have hmod8 : iterH m x % 8 = 4 := by
      have hb0 : (iterH m x).testBit 0 = false := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 0) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 0) (by omega)]; decide
      have hb1 : (iterH m x).testBit 1 = false := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 1) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 1) (by omega)]; decide
      have hb2 : (iterH m x).testBit 2 = true := by
        have h2 := hdrop.2; rw [hq_bit] at h2
        have hq2 : (q0Mod 3).testBit 2 = false := by decide
        rw [hq2] at h2
        cases hh : (iterH m x).testBit 2 <;> simp_all
      have : iterH m x % 2 ^ 3 = 4 % 2 ^ 3 := by
        apply mod_pow_eq_of_testBit; intro j hj
        match j with
        | 0 => rw [hb0]; decide | 1 => rw [hb1]; decide | 2 => rw [hb2]; decide | j + 3 => omega
      simpa using this
    have h1 := (hs 1 (by omega)).1 (by decide)
    have h2 := (hs 2 (by omega)).2 (by decide)
    change (G0 (iterH m x)).testBit 0 = false at h1
    change (G1 (G0 (iterH m x))).testBit 0 = true at h2
    have hok := (one_cycle_ok_iff_mod8 (iterH m x)).1 ⟨h1, h2⟩
    omega

/-- Exact valuation mod-3 exclusion around `q1 = -53/1365`:
if `1365 * x + 53 = 2^(3*m + r) * u` with `u` odd and `r ∈ {1, 2}`, then `x` dies at tick `3*m + r`. -/
theorem q1_val_mod3_death {x m r u : Nat} (hr : r = 1 ∨ r = 2) (hu : u % 2 = 1)
    (heq : 1365 * x + 53 = 2 ^ (3 * m + r) * u) :
    ¬ SurvivesTo x (3 * m + r + 1) := by
  have ⟨hmod, hne⟩ := q1_val_bits heq hu
  have hmod' : x % 2 ^ (r + 3 * m) = q1Mod (3 * m + r + 1) % 2 ^ (r + 3 * m) := by
    rw [Nat.add_comm r (3 * m), hmod, ← Nat.mod_eq_of_lt (q1Mod_lt (3 * m + r))]
    apply mod_pow_eq_of_testBit; intro j hj
    rw [q1Mod_testBit, q1Mod_testBit]
    have hj1 : j < 3 * m + r + 1 := by omega
    simp [hj, hj1]
  have hdrop := iterH_val_drop (x := x) (y := q1Mod (3 * m + r + 1)) (k := r) m hmod'
    (by simpa [Nat.add_comm r (3 * m)] using hne)
  have hq : iterH m (q1Mod (3 * m + r + 1)) % 2 ^ (r + 1) = q1Mod (r + 1) % 2 ^ (r + 1) := by
    rw [Nat.mod_eq_of_lt (q1Mod_lt (r + 1))]
    have heq' : 3 * m + r + 1 = (r + 1) + 3 * m := by omega
    rw [heq']; exact iterH_q1Mod m (r + 1)
  have hq_r : iterH m (q1Mod (3 * m + r + 1)) % 2 ^ r = q1Mod r % 2 ^ r := by
    apply mod_pow_eq_of_testBit; intro j hj
    rw [testBit_eq_of_mod_pow_eq hq (by omega), q1Mod_testBit, q1Mod_testBit]
    have hj1 : j < r + 1 := by omega
    simp [hj, hj1]
  have hq_bit : (iterH m (q1Mod (3 * m + r + 1))).testBit r = (q1Mod (r + 1)).testBit r :=
    testBit_eq_of_mod_pow_eq hq (by omega)
  intro hsurv
  have hs := survivesTo_shift_H (k := m) (N := r + 1) hsurv
  rcases hr with rfl | rfl
  · have hb0 : (iterH m x).testBit 0 = true := by
      rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 0) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 0) (by omega)]; decide
    have hb1 : (iterH m x).testBit 1 = false := by
      have h1 := hdrop.2; rw [hq_bit] at h1
      have hq1 : (q1Mod 2).testBit 1 = true := by decide
      rw [hq1] at h1
      cases hh : (iterH m x).testBit 1 <;> simp_all
    have hfail := (hs 1 (by omega)).1 (by decide)
    change (G0 (iterH m x)).testBit 0 = false at hfail
    rw [testBit_G0_zero, hb0, hb1] at hfail
    exact Bool.noConfusion hfail
  · have hmod8 : iterH m x % 8 = 3 := by
      have hb0 : (iterH m x).testBit 0 = true := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 0) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 0) (by omega)]; decide
      have hb1 : (iterH m x).testBit 1 = true := by
        rw [testBit_eq_of_mod_pow_eq hdrop.1 (j := 1) (by omega), testBit_eq_of_mod_pow_eq hq_r (j := 1) (by omega)]; decide
      have hb2 : (iterH m x).testBit 2 = false := by
        have h2 := hdrop.2; rw [hq_bit] at h2
        have hq2 : (q1Mod 3).testBit 2 = true := by decide
        rw [hq2] at h2
        cases hh : (iterH m x).testBit 2 <;> simp_all
      have : iterH m x % 2 ^ 3 = 3 % 2 ^ 3 := by
        apply mod_pow_eq_of_testBit; intro j hj
        match j with
        | 0 => rw [hb0]; decide | 1 => rw [hb1]; decide | 2 => rw [hb2]; decide | j + 3 => omega
      simpa using this
    have h1 := (hs 1 (by omega)).1 (by decide)
    have h2 := (hs 2 (by omega)).2 (by decide)
    change (G0 (iterH m x)).testBit 0 = false at h1
    change (G1 (G0 (iterH m x))).testBit 0 = true at h2
    have hok := (one_cycle_ok_iff_mod8 (iterH m x)).1 ⟨h1, h2⟩
    omega

/-! ### Exact `11/12` Odd-Part Defect Transducer around `q0` and `q1` -/

/-- The unique odd residue `u % 8` that survives tick `3*m + 2` when `1365 * x + 424 = 2^(3*m) * u`. -/
def q0SurvivingU8 : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | _ => 7

/-- The unique odd residue `u % 8` that survives tick `3*m + 2` when `1365 * x + 53 = 2^(3*m) * u`. -/
def q1SurvivingU8 : Nat → Nat
  | 0 => 5
  | 1 => 7
  | 2 => 3
  | _ => 7

/-- One-step odd-part shift of `H` around `q0`: `(m % 4, u % 8) ↦ u' % 8`. -/
def q0StepU8 (m4 u8 : Nat) : Nat :=
  (u8 + match m4 with | 0 => 2 | 1 => 6 | 2 => 4 | _ => 4) % 8

/-- One-step odd-part shift of `H` around `q1`: `(m % 4, u % 8) ↦ u' % 8`. -/
def q1StepU8 (m4 u8 : Nat) : Nat :=
  (u8 + match m4 with | 0 => 6 | 1 => 4 | 2 => 4 | _ => 2) % 8

/-- Local 3-bit defect transition for `H` on a 3-bit block `d < 8` sitting at bit `3*m + 3` above `q0`:
computes the resulting 3-bit block `(H x >>> (3*m)) % 8` as a pure function of `(m % 4, d)`. -/
def q0BlockStep (m4 d : Nat) : Nat :=
  let base := 3 * m4 + 12 -- ≥ 12, so base - 3 ≥ 9 ≥ 0 and periodic mod 12!
  let bitOf (i : Nat) : Bool :=
    if i < base + 3 then q0Bit i else d.testBit (i - (base + 3))
  let o0 := HLocal (bitOf (base - 3)) (bitOf (base - 2)) (bitOf (base - 1))
                   (bitOf base) (bitOf (base + 1)) (bitOf (base + 2)) (bitOf (base + 3))
  let o1 := HLocal (bitOf (base - 2)) (bitOf (base - 1)) (bitOf base)
                   (bitOf (base + 1)) (bitOf (base + 2)) (bitOf (base + 3)) (bitOf (base + 4))
  let o2 := HLocal (bitOf (base - 1)) (bitOf base) (bitOf (base + 1))
                   (bitOf (base + 2)) (bitOf (base + 3)) (bitOf (base + 4)) (bitOf (base + 5))
  (if o0 then 1 else 0) + (if o1 then 2 else 0) + (if o2 then 4 else 0)

def q1BlockStep (m4 d : Nat) : Nat :=
  let base := 3 * m4 + 12
  let bitOf (i : Nat) : Bool :=
    if i < base + 3 then q1Bit i else d.testBit (i - (base + 3))
  let o0 := HLocal (bitOf (base - 3)) (bitOf (base - 2)) (bitOf (base - 1))
                   (bitOf base) (bitOf (base + 1)) (bitOf (base + 2)) (bitOf (base + 3))
  let o1 := HLocal (bitOf (base - 2)) (bitOf (base - 1)) (bitOf base)
                   (bitOf (base + 1)) (bitOf (base + 2)) (bitOf (base + 3)) (bitOf (base + 4))
  let o2 := HLocal (bitOf (base - 1)) (bitOf base) (bitOf (base + 1))
                   (bitOf (base + 2)) (bitOf (base + 3)) (bitOf (base + 4)) (bitOf (base + 5))
  (if o0 then 1 else 0) + (if o1 then 2 else 0) + (if o2 then 4 else 0)

/-- Constant offset `c0(m4) = ((1365 * q0Mod (3*m4) + 424) / 2^(3*m4)) % 8`. -/
def q0BaseOff (m4 : Nat) : Nat := ((1365 * q0Mod (3 * m4) + 424) / 2 ^ (3 * m4)) % 8

/-- Constant offset `c1(m4) = ((1365 * q1Mod (3*m4) + 53) / 2^(3*m4)) % 8`. -/
def q1BaseOff (m4 : Nat) : Nat := ((1365 * q1Mod (3 * m4) + 53) / 2 ^ (3 * m4)) % 8

/-- Relating `u % 8` to the 3-bit block `d = (x / 2^(3*m)) % 8` above `q0Mod (3*m)`. -/
private theorem q0_u8_from_block {x m u : Nat}
    (heq : 1365 * x + 424 = 2 ^ (3 * m) * u) (hmod : x % 2 ^ (3 * m) = q0Mod (3 * m)) :
    u % 8 = (q0BaseOff (m % 4) + 5 * ((x / 2 ^ (3 * m)) % 8)) % 8 := by
  have hx : x = q0Mod (3 * m) + 2 ^ (3 * m) * (x / 2 ^ (3 * m)) := by
    have := Nat.div_add_mod x (2 ^ (3 * m))
    omega
  have h1365 : 1365 * q0Mod (3 * m) + 424 =
      (1365 * q0Mod (3 * (m % 4)) + 424) * 2 ^ (12 * (m / 4)) := by
    have hm : 3 * m = 12 * (m / 4) + 3 * (m % 4) := by omega
    rw [hm]; exact q0Mod_1365_exact (m / 4) (3 * (m % 4))
  have hdvd : 2 ^ (3 * (m % 4)) ∣ (1365 * q0Mod (3 * (m % 4)) + 424) :=
    q0Mod_1365_dvd (3 * (m % 4))
  rcases hdvd with ⟨c, hc⟩
  have hpow : 2 ^ (3 * m) = 2 ^ (3 * (m % 4)) * 2 ^ (12 * (m / 4)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hq_val : 1365 * q0Mod (3 * m) + 424 = 2 ^ (3 * m) * c := by
    rw [h1365, hc, hpow]
    rw [Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc]
  have hu_eq : u = c + 1365 * (x / 2 ^ (3 * m)) := by
    let qx := x / 2 ^ (3 * m)
    have hmul : 2 ^ (3 * m) * u = 2 ^ (3 * m) * (c + 1365 * qx) := by
      calc 2 ^ (3 * m) * u
          = 1365 * x + 424 := heq.symm
        _ = 1365 * (q0Mod (3 * m) + 2 ^ (3 * m) * qx) + 424 := by rw [hx]
        _ = (1365 * q0Mod (3 * m) + 424) + 2 ^ (3 * m) * (1365 * qx) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 1365 (2 ^ (3 * m)), Nat.mul_assoc]; omega
        _ = 2 ^ (3 * m) * c + 2 ^ (3 * m) * (1365 * qx) := by rw [hq_val]
        _ = 2 ^ (3 * m) * (c + 1365 * qx) := (Nat.mul_add _ _ _).symm
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (3 * m)) hmul
  have hc_mod : c % 8 = q0BaseOff (m % 4) := by
    unfold q0BaseOff
    rw [hc, Nat.mul_div_cancel_left c (Nat.two_pow_pos _)]
  rw [hu_eq]
  omega

private theorem q1_u8_from_block {x m u : Nat}
    (heq : 1365 * x + 53 = 2 ^ (3 * m) * u) (hmod : x % 2 ^ (3 * m) = q1Mod (3 * m)) :
    u % 8 = (q1BaseOff (m % 4) + 5 * ((x / 2 ^ (3 * m)) % 8)) % 8 := by
  have hx : x = q1Mod (3 * m) + 2 ^ (3 * m) * (x / 2 ^ (3 * m)) := by
    have := Nat.div_add_mod x (2 ^ (3 * m))
    omega
  have h1365 : 1365 * q1Mod (3 * m) + 53 =
      (1365 * q1Mod (3 * (m % 4)) + 53) * 2 ^ (12 * (m / 4)) := by
    have hm : 3 * m = 12 * (m / 4) + 3 * (m % 4) := by omega
    rw [hm]; exact q1Mod_1365_exact (m / 4) (3 * (m % 4))
  have hdvd : 2 ^ (3 * (m % 4)) ∣ (1365 * q1Mod (3 * (m % 4)) + 53) :=
    q1Mod_1365_dvd (3 * (m % 4))
  rcases hdvd with ⟨c, hc⟩
  have hpow : 2 ^ (3 * m) = 2 ^ (3 * (m % 4)) * 2 ^ (12 * (m / 4)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hq_val : 1365 * q1Mod (3 * m) + 53 = 2 ^ (3 * m) * c := by
    rw [h1365, hc, hpow]
    rw [Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc]
  have hu_eq : u = c + 1365 * (x / 2 ^ (3 * m)) := by
    let qx := x / 2 ^ (3 * m)
    have hmul : 2 ^ (3 * m) * u = 2 ^ (3 * m) * (c + 1365 * qx) := by
      calc 2 ^ (3 * m) * u
          = 1365 * x + 53 := heq.symm
        _ = 1365 * (q1Mod (3 * m) + 2 ^ (3 * m) * qx) + 53 := by rw [hx]
        _ = (1365 * q1Mod (3 * m) + 53) + 2 ^ (3 * m) * (1365 * qx) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 1365 (2 ^ (3 * m)), Nat.mul_assoc]; omega
        _ = 2 ^ (3 * m) * c + 2 ^ (3 * m) * (1365 * qx) := by rw [hq_val]
        _ = 2 ^ (3 * m) * (c + 1365 * qx) := (Nat.mul_add _ _ _).symm
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (3 * m)) hmul
  have hc_mod : c % 8 = q1BaseOff (m % 4) := by
    unfold q1BaseOff
    rw [hc, Nat.mul_div_cancel_left c (Nat.two_pow_pos _)]
  rw [hu_eq]
  omega

/-- Pure-kernel 32-case verification of the 1-step odd-part law for `q0` (for `m ≥ 1`). -/
private theorem q0BlockStep_matches_u8 :
    ∀ m4 : Fin 4, ∀ d : Fin 8,
      let u_in := (q0BaseOff ((m4.val + 1) % 4) + 5 * d.val) % 8
      u_in % 2 = 1 →
      (q0BaseOff m4.val + 5 * q0BlockStep m4.val d.val) % 8 = q0StepU8 m4.val u_in := by
  decide

/-- Pure-kernel 32-case verification of the 1-step odd-part law for `q1` (for `m ≥ 1`). -/
private theorem q1BlockStep_matches_u8 :
    ∀ m4 : Fin 4, ∀ d : Fin 8,
      let u_in := (q1BaseOff ((m4.val + 1) % 4) + 5 * d.val) % 8
      u_in % 2 = 1 →
      (q1BaseOff m4.val + 5 * q1BlockStep m4.val d.val) % 8 = q1StepU8 m4.val u_in := by
  decide

/-- Pure-kernel 8-case verification of `m = 0` step (`H x % 8` from `x = q0Mod 3 + d * 8`). -/
private theorem q0_m0_step_matches_u8 :
    ∀ d : Fin 8,
      let u_in := (q0BaseOff 1 + 5 * d.val) % 8
      u_in % 2 = 1 →
      (1365 * (H (q0Mod 3 + 8 * d.val) % 8) + 424) % 8 = q0StepU8 0 u_in := by
  decide

private theorem q1_m0_step_matches_u8 :
    ∀ d : Fin 8,
      let u_in := (q1BaseOff 1 + 5 * d.val) % 8
      u_in % 2 = 1 →
      (1365 * (H (q1Mod 3 + 8 * d.val) % 8) + 53) % 8 = q1StepU8 0 u_in := by
  decide

/-- Exact 1-step odd-part transducer law for `H` around `q0 = -424/1365`. -/
theorem q0_H_step_u8 {x m u : Nat} (hu : u % 2 = 1)
    (heq : 1365 * x + 424 = 2 ^ (3 * (m + 1)) * u) :
    ∃ u', 1365 * H x + 424 = 2 ^ (3 * m) * u' ∧ u' % 8 = q0StepU8 (m % 4) (u % 8) := by
  have ⟨hmod_x, _⟩ := q0_val_bits heq hu
  have hmod_Hx : H x % 2 ^ (3 * m) = q0Mod (3 * m) := by
    have h1 := H_mod_congr (x := x) (y := q0Mod (3 * m + 3)) (m := 3 * m) (by
      rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod_x)
    rw [h1]; exact H_q0Mod (3 * m)
  have hdvd_Hx : 2 ^ (3 * m) ∣ (1365 * H x + 424) := by
    have hq := q0Mod_1365_dvd (3 * m)
    have hmod_Hx' : H x % 2 ^ (3 * m) = q0Mod (3 * m) % 2 ^ (3 * m) := by
      rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod_Hx
    have hm : (1365 * H x + 424) % 2 ^ (3 * m) = (1365 * q0Mod (3 * m) + 424) % 2 ^ (3 * m) := by
      rw [Nat.add_mod, Nat.mul_mod, hmod_Hx', ← Nat.mul_mod, ← Nat.add_mod]
    rw [Nat.mod_eq_zero_of_dvd hq] at hm
    exact Nat.dvd_of_mod_eq_zero hm
  rcases hdvd_Hx with ⟨u', hu'⟩
  refine ⟨u', hu', ?_⟩
  let d := (x / 2 ^ (3 * (m + 1))) % 8
  have hd_lt : d < 8 := Nat.mod_lt _ (by omega)
  have hu_in : u % 8 = (q0BaseOff ((m + 1) % 4) + 5 * d) % 8 :=
    q0_u8_from_block heq hmod_x
  have hu_in_odd : ((q0BaseOff ((m % 4 + 1) % 4) + 5 * d) % 8) % 2 = 1 := by
    have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rw [← hm4, ← hu_in]; omega
  cases m with
  | zero =>
    have hlow : x % 2 ^ 6 = (q0Mod 3 + 8 * d) % 2 ^ 6 := by
      have hx_eq : x % 2 ^ 6 = q0Mod 3 + 8 * d := by
        have h1 : x % 8 = q0Mod 3 := by simpa using hmod_x
        have h2 : d = (x / 8) % 8 := rfl
        omega
      rw [hx_eq, Nat.mod_eq_of_lt (by have := q0Mod_lt 3; omega)]
    have hHmod : H x % 8 = H (q0Mod 3 + 8 * d) % 8 := H_mod_congr (m := 3) hlow
    have hchk := q0_m0_step_matches_u8 ⟨d, hd_lt⟩ hu_in_odd
    have hu'eq : u' = 1365 * H x + 424 := by simpa using hu'.symm
    rw [hu'eq, hu_in]
    have hcalc : (1365 * H x + 424) % 8 = (1365 * (H x % 8) + 424) % 8 := by omega
    rw [hcalc, hHmod]
    exact hchk
  | succ m' =>
    have hblock : (H x / 2 ^ (3 * (m' + 1))) % 8 = q0BlockStep ((m' + 1) % 4) d := by
      have htb_Hx : ∀ r, r < 3 → ((H x / 2 ^ (3 * (m' + 1))) % 8).testBit r =
          (q0BlockStep ((m' + 1) % 4) d).testBit r := by
        intro r hr
        have hbit_lhs : ((H x / 2 ^ (3 * (m' + 1))) % 8).testBit r =
            (H x).testBit (3 * (m' + 1) + r) := by
          rw [testBit_eq_of_mod_pow_eq (Nat.mod_mod _ (2 ^ 3)) hr,
              Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
        rw [hbit_lhs, testBit_H_ge3 x (3 * (m' + 1) + r) (by omega)]
        have hmod_x' : x % 2 ^ (3 * (m' + 2)) = q0Mod (3 * (m' + 2)) % 2 ^ (3 * (m' + 2)) := by
          rw [Nat.mod_eq_of_lt (q0Mod_lt _)]; exact hmod_x
        have hxb : ∀ i, i < 3 * (m' + 2) + 3 →
            x.testBit i = if i < 3 * (m' + 2) then q0Bit i else d.testBit (i - 3 * (m' + 2)) := by
          intro i hi
          by_cases hil : i < 3 * (m' + 2)
          · simp only [hil, ↓reduceIte]
            rw [testBit_eq_of_mod_pow_eq hmod_x' hil, q0Mod_testBit]
            simp [hil]
          · simp only [hil, ↓reduceIte]
            have hlt3 : i - 3 * (m' + 2) < 3 := by omega
            have hd_bit : d.testBit (i - 3 * (m' + 2)) =
                (x / 2 ^ (3 * (m' + 2))).testBit (i - 3 * (m' + 2)) :=
              testBit_eq_of_mod_pow_eq (Nat.mod_mod _ (2 ^ 3)) hlt3
            rw [hd_bit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        let base := 3 * ((m' + 1) % 4) + 12
        have hmatch : ∀ delta : Nat, delta ≤ 6 →
            x.testBit (3 * (m' + 1) + r + delta - 3) =
            (if base + r + delta - 3 < base + 3 then q0Bit (base + r + delta - 3)
             else d.testBit (base + r + delta - 3 - (base + 3))) := by
          intro delta hdel
          have hi_lt : 3 * (m' + 1) + r + delta - 3 < 3 * (m' + 2) + 3 := by omega
          rw [hxb _ hi_lt]
          have hcond : (3 * (m' + 1) + r + delta - 3 < 3 * (m' + 2)) ↔
                       (base + r + delta - 3 < base + 3) := by dsimp only [base]; omega
          by_cases hc : 3 * (m' + 1) + r + delta - 3 < 3 * (m' + 2)
          · have hc2 : base + r + delta - 3 < base + 3 := hcond.1 hc
            simp only [hc, hc2, ↓reduceIte, q0Bit]
            congr 1; dsimp only [base]; omega
          · have hc2 : ¬ (base + r + delta - 3 < base + 3) := fun h => hc (hcond.2 h)
            simp only [hc, hc2, ↓reduceIte]
            congr 1; dsimp only [base]; omega
        have e0 := hmatch 0 (by omega)
        have e1 := hmatch 1 (by omega)
        have e2 := hmatch 2 (by omega)
        have e3 := hmatch 3 (by omega)
        have e4 := hmatch 4 (by omega)
        have e5 := hmatch 5 (by omega)
        have e6 := hmatch 6 (by omega)
        simp only [Nat.add_zero] at e0
        have s1 : 3 * (m' + 1) + r + 1 - 3 = 3 * (m' + 1) + r - 2 := by omega
        have s2 : 3 * (m' + 1) + r + 2 - 3 = 3 * (m' + 1) + r - 1 := by omega
        have s3 : 3 * (m' + 1) + r + 3 - 3 = 3 * (m' + 1) + r := by omega
        have s4 : 3 * (m' + 1) + r + 4 - 3 = 3 * (m' + 1) + r + 1 := by omega
        have s5 : 3 * (m' + 1) + r + 5 - 3 = 3 * (m' + 1) + r + 2 := by omega
        have s6 : 3 * (m' + 1) + r + 6 - 3 = 3 * (m' + 1) + r + 3 := by omega
        rw [s1] at e1; rw [s2] at e2; rw [s3] at e3; rw [s4] at e4; rw [s5] at e5; rw [s6] at e6
        rw [e0, e1, e2, e3, e4, e5, e6]
        -- Unfold `q0BlockStep` for `r = 0, 1, 2`
        unfold q0BlockStep
        match r with
        | 0 =>
          simp only [Nat.add_zero, show base + 1 - 3 = base - 2 by omega,
                     show base + 2 - 3 = base - 1 by omega, show base + 3 - 3 = base by omega,
                     show base + 4 - 3 = base + 1 by omega, show base + 5 - 3 = base + 2 by omega,
                     show base + 6 - 3 = base + 3 by omega]
          generalize HLocal _ _ _ _ _ _ _ = a0
          generalize HLocal _ _ _ _ _ _ _ = a1
          generalize HLocal _ _ _ _ _ _ _ = a2
          cases a0 <;> cases a1 <;> cases a2 <;> decide
        | 1 =>
          simp only [show base + 1 - 3 = base - 2 by omega,
                     show base + 1 + 1 - 3 = base - 1 by omega,
                     show base + 1 + 2 - 3 = base by omega,
                     show base + 1 + 3 - 3 = base + 1 by omega,
                     show base + 1 + 4 - 3 = base + 2 by omega,
                     show base + 1 + 5 - 3 = base + 3 by omega,
                     show base + 1 + 6 - 3 = base + 4 by omega]
          generalize HLocal _ _ _ _ _ _ _ = a0
          generalize HLocal _ _ _ _ _ _ _ = a1
          generalize HLocal _ _ _ _ _ _ _ = a2
          cases a0 <;> cases a1 <;> cases a2 <;> decide
        | 2 =>
          simp only [show base + 2 - 3 = base - 1 by omega,
                     show base + 2 + 1 - 3 = base by omega,
                     show base + 2 + 2 - 3 = base + 1 by omega,
                     show base + 2 + 3 - 3 = base + 2 by omega,
                     show base + 2 + 4 - 3 = base + 3 by omega,
                     show base + 2 + 5 - 3 = base + 4 by omega,
                     show base + 2 + 6 - 3 = base + 5 by omega]
          generalize HLocal _ _ _ _ _ _ _ = a0
          generalize HLocal _ _ _ _ _ _ _ = a1
          generalize HLocal _ _ _ _ _ _ _ = a2
          cases a0 <;> cases a1 <;> cases a2 <;> decide
        | r + 3 => omega
      have hlt_bs : q0BlockStep ((m' + 1) % 4) d < 8 := by
        have h3 : ∀ a b c : Bool,
            (if a = true then 1 else 0) + (if b = true then 2 else 0) + (if c = true then 4 else 0) < 8 := by
          decide
        exact h3 _ _ _
      have heq_mod : ((H x / 2 ^ (3 * (m' + 1))) % 8) % 2 ^ 3 =
                     q0BlockStep ((m' + 1) % 4) d % 2 ^ 3 :=
        mod_pow_eq_of_testBit htb_Hx
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt hlt_bs] at heq_mod
      exact heq_mod
    have hu'_from := q0_u8_from_block hu' hmod_Hx
    rw [hblock] at hu'_from
    rw [hu'_from]
    have hchk := q0BlockStep_matches_u8 ⟨(m' + 1) % 4, Nat.mod_lt _ (by omega)⟩ ⟨d, hd_lt⟩ hu_in_odd
    have hm4 : (m' + 1 + 1) % 4 = ((m' + 1) % 4 + 1) % 4 := by omega
    rw [hu_in, hm4]
    exact hchk

/-- Exact 1-step odd-part transducer law for `H` around `q1 = -53/1365`. -/
theorem q1_H_step_u8 {x m u : Nat} (hu : u % 2 = 1)
    (heq : 1365 * x + 53 = 2 ^ (3 * (m + 1)) * u) :
    ∃ u', 1365 * H x + 53 = 2 ^ (3 * m) * u' ∧ u' % 8 = q1StepU8 (m % 4) (u % 8) := by
  have ⟨hmod_x, _⟩ := q1_val_bits heq hu
  have hmod_Hx : H x % 2 ^ (3 * m) = q1Mod (3 * m) := by
    have h1 := H_mod_congr (x := x) (y := q1Mod (3 * m + 3)) (m := 3 * m) (by
      rw [Nat.mod_eq_of_lt (q1Mod_lt _)]; exact hmod_x)
    rw [h1]; exact H_q1Mod (3 * m)
  have hdvd_Hx : 2 ^ (3 * m) ∣ (1365 * H x + 53) := by
    have hq := q1Mod_1365_dvd (3 * m)
    have hmod_Hx' : H x % 2 ^ (3 * m) = q1Mod (3 * m) % 2 ^ (3 * m) := by
      rw [Nat.mod_eq_of_lt (q1Mod_lt _)]; exact hmod_Hx
    have hm : (1365 * H x + 53) % 2 ^ (3 * m) = (1365 * q1Mod (3 * m) + 53) % 2 ^ (3 * m) := by
      rw [Nat.add_mod, Nat.mul_mod, hmod_Hx', ← Nat.mul_mod, ← Nat.add_mod]
    rw [Nat.mod_eq_zero_of_dvd hq] at hm
    exact Nat.dvd_of_mod_eq_zero hm
  rcases hdvd_Hx with ⟨u', hu'⟩
  refine ⟨u', hu', ?_⟩
  let d := (x / 2 ^ (3 * (m + 1))) % 8
  have hd_lt : d < 8 := Nat.mod_lt _ (by omega)
  have hu_in : u % 8 = (q1BaseOff ((m + 1) % 4) + 5 * d) % 8 :=
    q1_u8_from_block heq hmod_x
  have hu_in_odd : ((q1BaseOff ((m % 4 + 1) % 4) + 5 * d) % 8) % 2 = 1 := by
    have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rw [← hm4, ← hu_in]; omega
  cases m with
  | zero =>
    have hlow : x % 2 ^ 6 = (q1Mod 3 + 8 * d) % 2 ^ 6 := by
      have hx_eq : x % 2 ^ 6 = q1Mod 3 + 8 * d := by
        have h1 : x % 8 = q1Mod 3 := by simpa using hmod_x
        have h2 : d = (x / 8) % 8 := rfl
        omega
      rw [hx_eq, Nat.mod_eq_of_lt (by have := q1Mod_lt 3; omega)]
    have hHmod : H x % 8 = H (q1Mod 3 + 8 * d) % 8 := H_mod_congr (m := 3) hlow
    have hchk := q1_m0_step_matches_u8 ⟨d, hd_lt⟩ hu_in_odd
    have hu'eq : u' = 1365 * H x + 53 := by simpa using hu'.symm
    rw [hu'eq, hu_in]
    have hcalc : (1365 * H x + 53) % 8 = (1365 * (H x % 8) + 53) % 8 := by omega
    rw [hcalc, hHmod]
    exact hchk
  | succ m' =>
    have hblock : (H x / 2 ^ (3 * (m' + 1))) % 8 = q1BlockStep ((m' + 1) % 4) d := by
      have htb_Hx : ∀ r, r < 3 → ((H x / 2 ^ (3 * (m' + 1))) % 8).testBit r =
          (q1BlockStep ((m' + 1) % 4) d).testBit r := by
        intro r hr
        have hbit_lhs : ((H x / 2 ^ (3 * (m' + 1))) % 8).testBit r =
            (H x).testBit (3 * (m' + 1) + r) := by
          rw [testBit_eq_of_mod_pow_eq (Nat.mod_mod _ (2 ^ 3)) hr,
              Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
        rw [hbit_lhs, testBit_H_ge3 x (3 * (m' + 1) + r) (by omega)]
        have hmod_x' : x % 2 ^ (3 * (m' + 2)) = q1Mod (3 * (m' + 2)) % 2 ^ (3 * (m' + 2)) := by
          rw [Nat.mod_eq_of_lt (q1Mod_lt _)]; exact hmod_x
        have hxb : ∀ i, i < 3 * (m' + 2) + 3 →
            x.testBit i = if i < 3 * (m' + 2) then q1Bit i else d.testBit (i - 3 * (m' + 2)) := by
          intro i hi
          by_cases hil : i < 3 * (m' + 2)
          · simp only [hil, ↓reduceIte]
            rw [testBit_eq_of_mod_pow_eq hmod_x' hil, q1Mod_testBit]
            simp [hil]
          · simp only [hil, ↓reduceIte]
            have hlt3 : i - 3 * (m' + 2) < 3 := by omega
            have hd_bit : d.testBit (i - 3 * (m' + 2)) =
                (x / 2 ^ (3 * (m' + 2))).testBit (i - 3 * (m' + 2)) :=
              testBit_eq_of_mod_pow_eq (Nat.mod_mod _ (2 ^ 3)) hlt3
            rw [hd_bit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        let base := 3 * ((m' + 1) % 4) + 12
        have hmatch : ∀ delta : Nat, delta ≤ 6 →
            x.testBit (3 * (m' + 1) + r + delta - 3) =
            (if base + r + delta - 3 < base + 3 then q1Bit (base + r + delta - 3)
             else d.testBit (base + r + delta - 3 - (base + 3))) := by
          intro delta hdel
          have hi_lt : 3 * (m' + 1) + r + delta - 3 < 3 * (m' + 2) + 3 := by omega
          rw [hxb _ hi_lt]
          have hcond : (3 * (m' + 1) + r + delta - 3 < 3 * (m' + 2)) ↔
                       (base + r + delta - 3 < base + 3) := by dsimp only [base]; omega
          by_cases hc : 3 * (m' + 1) + r + delta - 3 < 3 * (m' + 2)
          · have hc2 : base + r + delta - 3 < base + 3 := hcond.1 hc
            simp only [hc, hc2, ↓reduceIte, q1Bit]
            congr 1; dsimp only [base]; omega
          · have hc2 : ¬ (base + r + delta - 3 < base + 3) := fun h => hc (hcond.2 h)
            simp only [hc, hc2, ↓reduceIte]
            congr 1; dsimp only [base]; omega
        have e0 := hmatch 0 (by omega)
        have e1 := hmatch 1 (by omega)
        have e2 := hmatch 2 (by omega)
        have e3 := hmatch 3 (by omega)
        have e4 := hmatch 4 (by omega)
        have e5 := hmatch 5 (by omega)
        have e6 := hmatch 6 (by omega)
        simp only [Nat.add_zero] at e0
        have s1 : 3 * (m' + 1) + r + 1 - 3 = 3 * (m' + 1) + r - 2 := by omega
        have s2 : 3 * (m' + 1) + r + 2 - 3 = 3 * (m' + 1) + r - 1 := by omega
        have s3 : 3 * (m' + 1) + r + 3 - 3 = 3 * (m' + 1) + r := by omega
        have s4 : 3 * (m' + 1) + r + 4 - 3 = 3 * (m' + 1) + r + 1 := by omega
        have s5 : 3 * (m' + 1) + r + 5 - 3 = 3 * (m' + 1) + r + 2 := by omega
        have s6 : 3 * (m' + 1) + r + 6 - 3 = 3 * (m' + 1) + r + 3 := by omega
        rw [s1] at e1; rw [s2] at e2; rw [s3] at e3; rw [s4] at e4; rw [s5] at e5; rw [s6] at e6
        rw [e0, e1, e2, e3, e4, e5, e6]
        unfold q1BlockStep
        match r with
        | 0 =>
          simp only [Nat.add_zero, show base + 1 - 3 = base - 2 by omega,
                     show base + 2 - 3 = base - 1 by omega, show base + 3 - 3 = base by omega,
                     show base + 4 - 3 = base + 1 by omega, show base + 5 - 3 = base + 2 by omega,
                     show base + 6 - 3 = base + 3 by omega]
          generalize HLocal _ _ _ _ _ _ _ = a0
          generalize HLocal _ _ _ _ _ _ _ = a1
          generalize HLocal _ _ _ _ _ _ _ = a2
          cases a0 <;> cases a1 <;> cases a2 <;> decide
        | 1 =>
          simp only [show base + 1 - 3 = base - 2 by omega,
                     show base + 1 + 1 - 3 = base - 1 by omega,
                     show base + 1 + 2 - 3 = base by omega,
                     show base + 1 + 3 - 3 = base + 1 by omega,
                     show base + 1 + 4 - 3 = base + 2 by omega,
                     show base + 1 + 5 - 3 = base + 3 by omega,
                     show base + 1 + 6 - 3 = base + 4 by omega]
          generalize HLocal _ _ _ _ _ _ _ = a0
          generalize HLocal _ _ _ _ _ _ _ = a1
          generalize HLocal _ _ _ _ _ _ _ = a2
          cases a0 <;> cases a1 <;> cases a2 <;> decide
        | 2 =>
          simp only [show base + 2 - 3 = base - 1 by omega,
                     show base + 2 + 1 - 3 = base by omega,
                     show base + 2 + 2 - 3 = base + 1 by omega,
                     show base + 2 + 3 - 3 = base + 2 by omega,
                     show base + 2 + 4 - 3 = base + 3 by omega,
                     show base + 2 + 5 - 3 = base + 4 by omega,
                     show base + 2 + 6 - 3 = base + 5 by omega]
          generalize HLocal _ _ _ _ _ _ _ = a0
          generalize HLocal _ _ _ _ _ _ _ = a1
          generalize HLocal _ _ _ _ _ _ _ = a2
          cases a0 <;> cases a1 <;> cases a2 <;> decide
        | r + 3 => omega
      have hlt_bs : q1BlockStep ((m' + 1) % 4) d < 8 := by
        have h3 : ∀ a b c : Bool,
            (if a = true then 1 else 0) + (if b = true then 2 else 0) + (if c = true then 4 else 0) < 8 := by
          decide
        exact h3 _ _ _
      have heq_mod : ((H x / 2 ^ (3 * (m' + 1))) % 8) % 2 ^ 3 =
                     q1BlockStep ((m' + 1) % 4) d % 2 ^ 3 :=
        mod_pow_eq_of_testBit htb_Hx
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt hlt_bs] at heq_mod
      exact heq_mod
    have hu'_from := q1_u8_from_block hu' hmod_Hx
    rw [hblock] at hu'_from
    rw [hu'_from]
    have hchk := q1BlockStep_matches_u8 ⟨(m' + 1) % 4, Nat.mod_lt _ (by omega)⟩ ⟨d, hd_lt⟩ hu_in_odd
    have hm4 : (m' + 1 + 1) % 4 = ((m' + 1) % 4 + 1) % 4 := by omega
    rw [hu_in, hm4]
    exact hchk

/-- Exact `11/12` Odd-Part Defect Transducer Theorem around `q0 = -424/1365`:
if `1365 * x + 424 = 2^(3*m) * u` (`u` odd) and `u % 8 ≠ q0SurvivingU8 (m % 4)`,
then `x` dies by tick `3*m + 2` (i.e. `¬ SurvivesTo x (3 * m + 3)`). -/
theorem q0_transducer_death : ∀ m x u, u % 2 = 1 →
    1365 * x + 424 = 2 ^ (3 * m) * u →
    u % 8 ≠ q0SurvivingU8 (m % 4) →
    ¬ SurvivesTo x (3 * m + 3)
  | 0, x, u, hu, heq, hne => by
    intro hs
    have h1 := (hs 1 (by omega)).1 (by decide)
    have h2 := (hs 2 (by omega)).2 (by decide)
    change (G0 x).testBit 0 = false at h1
    change (G1 (G0 x)).testBit 0 = true at h2
    have h8 := (one_cycle_ok_iff_mod8 x).1 ⟨h1, h2⟩
    have hu_eq : u = 1365 * x + 424 := by simpa using heq.symm
    rw [hu_eq] at hu hne
    have hsurv0 : q0SurvivingU8 0 = 3 := rfl
    rw [hsurv0] at hne
    omega
  | m + 1, x, u, hu, heq, hne => by
    obtain ⟨u', hu', hstep⟩ := q0_H_step_u8 hu heq
    have hu'_odd : u' % 2 = 1 := by
      have hm4 : m % 4 < 4 := Nat.mod_lt m (by omega)
      unfold q0StepU8 at hstep
      generalize m % 4 = rm at hm4 hstep
      match rm with
      | 0 => simp only at hstep; omega
      | 1 => simp only at hstep; omega
      | 2 => simp only at hstep; omega
      | 3 => simp only at hstep; omega
      | rm + 4 => omega
    have hne' : u' % 8 ≠ q0SurvivingU8 (m % 4) := by
      rw [hstep]
      unfold q0StepU8 q0SurvivingU8
      have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
      rw [hm4] at hne
      have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
      generalize m % 4 = r at hlt hne ⊢
      match r with
      | 0 => unfold q0SurvivingU8 at hne; simp only at hne ⊢; omega
      | 1 => unfold q0SurvivingU8 at hne; simp only at hne ⊢; omega
      | 2 => unfold q0SurvivingU8 at hne; simp only at hne ⊢; omega
      | 3 => unfold q0SurvivingU8 at hne; simp only at hne ⊢; omega
      | r + 4 => omega
    intro hs
    have hs' : SurvivesTo (H x) (3 * m + 3) := by
      have hshift := survivesTo_shift_H (k := 1) (N := 3 * m + 3) (by
        have : 3 * 1 + (3 * m + 3) = 3 * (m + 1) + 3 := by omega
        rw [this]; exact hs)
      simpa [iterH] using hshift
    exact q0_transducer_death m (H x) u' hu'_odd hu' hne' hs'

/-- Exact `11/12` Odd-Part Defect Transducer Theorem around `q1 = -53/1365`:
if `1365 * x + 53 = 2^(3*m) * u` (`u` odd) and `u % 8 ≠ q1SurvivingU8 (m % 4)`,
then `x` dies by tick `3*m + 2` (i.e. `¬ SurvivesTo x (3 * m + 3)`). -/
theorem q1_transducer_death : ∀ m x u, u % 2 = 1 →
    1365 * x + 53 = 2 ^ (3 * m) * u →
    u % 8 ≠ q1SurvivingU8 (m % 4) →
    ¬ SurvivesTo x (3 * m + 3)
  | 0, x, u, hu, heq, hne => by
    intro hs
    have h1 := (hs 1 (by omega)).1 (by decide)
    have h2 := (hs 2 (by omega)).2 (by decide)
    change (G0 x).testBit 0 = false at h1
    change (G1 (G0 x)).testBit 0 = true at h2
    have h8 := (one_cycle_ok_iff_mod8 x).1 ⟨h1, h2⟩
    have hu_eq : u = 1365 * x + 53 := by simpa using heq.symm
    rw [hu_eq] at hu hne
    have hsurv0 : q1SurvivingU8 0 = 5 := rfl
    rw [hsurv0] at hne
    omega
  | m + 1, x, u, hu, heq, hne => by
    obtain ⟨u', hu', hstep⟩ := q1_H_step_u8 hu heq
    have hu'_odd : u' % 2 = 1 := by
      have hm4 : m % 4 < 4 := Nat.mod_lt m (by omega)
      unfold q1StepU8 at hstep
      generalize m % 4 = rm at hm4 hstep
      match rm with
      | 0 => simp only at hstep; omega
      | 1 => simp only at hstep; omega
      | 2 => simp only at hstep; omega
      | 3 => simp only at hstep; omega
      | rm + 4 => omega
    have hne' : u' % 8 ≠ q1SurvivingU8 (m % 4) := by
      rw [hstep]
      unfold q1StepU8 q1SurvivingU8
      have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
      rw [hm4] at hne
      have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
      generalize m % 4 = r at hlt hne ⊢
      match r with
      | 0 => unfold q1SurvivingU8 at hne; simp only at hne ⊢; omega
      | 1 => unfold q1SurvivingU8 at hne; simp only at hne ⊢; omega
      | 2 => unfold q1SurvivingU8 at hne; simp only at hne ⊢; omega
      | 3 => unfold q1SurvivingU8 at hne; simp only at hne ⊢; omega
      | r + 4 => omega
    intro hs
    have hs' : SurvivesTo (H x) (3 * m + 3) := by
      have hshift := survivesTo_shift_H (k := 1) (N := 3 * m + 3) (by
        have : 3 * 1 + (3 * m + 3) = 3 * (m + 1) + 3 := by omega
        rw [this]; exact hs)
      simpa [iterH] using hshift
    exact q1_transducer_death m (H x) u' hu'_odd hu' hne' hs'

/-! ## Section 8: Finite-Support Theorem A — All Eventually Periodic Free Streams Excluded -/

/-- Injectivity of the `*01` trace on surviving integers: two integers surviving forever with
identical free-bit streams `(iterH k a).testBit 0 = (iterH k b).testBit 0` are equal. -/
theorem eq_of_survivesForever_same_free {a b : Nat}
    (ha : SurvivesForever a) (hb : SurvivesForever b)
    (hfree : ∀ k, (iterH k a).testBit 0 = (iterH k b).testBit 0) : a = b := by
  have hmod : ∀ n, a % 2 ^ n = b % 2 ^ n := by
    intro n
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      -- Show `a.testBit n = b.testBit n`! If not, `iter010 n a` and `iter010 n b` differ at bit 0!
      have hbit : a.testBit n = b.testBit n := by
        by_cases hne : a.testBit n = b.testBit n
        · exact hne
        · -- Valuation drop along `iter010` for `n` steps gives bit-0 disagreement at tick `n`!
          have hdrop_iter : ∀ t k,
              a % 2 ^ (k + t) = b % 2 ^ (k + t) →
              a.testBit (k + t) ≠ b.testBit (k + t) →
              iter010 t a % 2 ^ k = iter010 t b % 2 ^ k ∧
              (iter010 t a).testBit k ≠ (iter010 t b).testBit k := by
            intro t
            induction t with
            | zero => intro k h1 h2; exact ⟨h1, h2⟩
            | succ t iht =>
              intro k h1 h2
              have hprev := iht (k + 1)
                (by simpa [Nat.add_assoc, Nat.add_comm 1 t] using h1)
                (by simpa [Nat.add_assoc, Nat.add_comm 1 t] using h2)
              change step010 t (iter010 t a) % 2 ^ k = step010 t (iter010 t b) % 2 ^ k ∧
                     (step010 t (iter010 t a)).testBit k ≠ (step010 t (iter010 t b)).testBit k
              unfold step010
              split
              · exact G1_val_drop hprev.1 hprev.2
              · exact G0_val_drop hprev.1 hprev.2
          have hd0 := (hdrop_iter n 0 (by simpa using ih) (by simpa using hne)).2
          have hsame : (iter010 n a).testBit 0 = (iter010 n b).testBit 0 := by
            have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have hn : n = 3 * (n / 3) := by omega
              rw [hn, iter010_three_mul, iter010_three_mul]
              exact hfree (n / 3)
            · rw [(ha n).1 h1, (hb n).1 h1]
            · rw [(ha n).2 h2, (hb n).2 h2]
          exact absurd hsame hd0
      apply mod_pow_eq_of_testBit; intro j hj
      by_cases hjn : j < n
      · exact testBit_eq_of_mod_pow_eq ih hjn
      · have heq : j = n := by omega
        subst heq; exact hbit
  apply Nat.eq_of_testBit_eq; intro j
  exact testBit_eq_of_mod_pow_eq (hmod (j + 1)) (by omega)

/-- **Finite-Support Theorem A (Unrestricted Width):**
NO finite `x : Nat` of ANY width can survive `*01` forever with an eventually periodic free stream
of ANY preperiod `r` and ANY period `p ≥ 1`. (Genuinely finite-support: every eventually periodic
free stream HAS an exact surviving 2-adic integer `Θ_011(u) ∈ ℤ_2 ∩ ℚ`!) -/
theorem no_finite_eventually_periodic_free_stream {x r p : Nat} (hp : 1 ≤ p)
    (hsurv : SurvivesForever x)
    (hper : ∀ k, (iterH (r + k + p) x).testBit 0 = (iterH (r + k) x).testBit 0) : False := by
  let y := iterH r x
  have hy_surv : SurvivesForever y := survivesForever_shift_H hsurv
  have hyp_surv : SurvivesForever (iterH p y) := survivesForever_shift_H hy_surv
  have hsame : ∀ k, (iterH k (iterH p y)).testBit 0 = (iterH k y).testBit 0 := by
    intro k
    have h1 : iterH k (iterH p y) = iterH (r + k + p) x := by
      simp only [y, ← iterH_add]
      congr 1; omega
    have h2 : iterH k y = iterH (r + k) x := by
      simp only [y, ← iterH_add]
    rw [h1, h2]
    exact hper k
  have hfix : iterH p y = y := eq_of_survivesForever_same_free hyp_surv hy_surv hsame
  cases hy0 : y with
  | zero =>
    rw [hy0] at hy_surv
    exact zero_dies_at_5 (survivesForever_to hy_surv 6)
  | succ y' =>
    rw [hy0] at hfix
    have hgt := iterH_strict_gt (x := y' + 1) (by omega) hp
    omega

/-! ## Section 9: Finite-Support Theorem B — All-Width Exact Period-12 Death Law for Truncated `etherLeft` (`q0`) -/

/-- Exact period-12 survival offset `δ(W % 12)` for truncated `q0 = -424/1365`. -/
def q0Offset : Nat → Nat
  | 0  => 5
  | 1  => 4
  | 2  => 3
  | 3  => 2
  | 4  => 0
  | 5  => 0
  | 6  => 1
  | 7  => 0
  | 8  => 2
  | 9  => 1
  | 10 => 0
  | _  => 6

/-- **Finite-Support Theorem B (All-Width Exact Death of Truncated `etherLeft`):**
For EVERY width `W : Nat` (including `W = 0`), the finite truncation `q0Mod W = (-424/1365) mod 2^W`
fails `*01` at or before tick `W + q0Offset (W % 12)`.
Genuinely finite-support: the 2-adic limit `q0 = -424/1365` survives forever! -/
theorem truncated_q0_all_widths_death (W : Nat) :
    ¬ SurvivesTo (q0Mod W) (W + q0Offset (W % 12) + 1) := by
  let k := W / 12
  have hdecomp : W = 12 * k + W % 12 := (Nat.div_add_mod W 12).symm
  have hr_lt : W % 12 < 12 := Nat.mod_lt W (by omega)
  have hex := q0Mod_1365_exact k (W % 12)
  rw [← hdecomp] at hex
  generalize W % 12 = r at hdecomp hr_lt hex ⊢
  match r with
  | 0 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      have hpow : 2 ^ (3 * (4 * k + 1)) = 2 ^ 3 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have hdie := q0_transducer_death (4 * k + 1) (q0Mod W) 53 (by decide) h1 (by
      have hm4 : (4 * k + 1) % 4 = 1 := by omega
      rw [hm4]; decide)
    have htick : 3 * (4 * k + 1) + 3 = W + q0Offset 0 + 1 := by change 3 * (4 * k + 1) + 3 = W + 5 + 1; omega
    rw [htick] at hdie; exact hdie
  | 1 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      have hpow : 2 ^ (3 * (4 * k + 1)) = 2 ^ 3 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have hdie := q0_transducer_death (4 * k + 1) (q0Mod W) 53 (by decide) h1 (by
      have hm4 : (4 * k + 1) % 4 = 1 := by omega
      rw [hm4]; decide)
    have htick : 3 * (4 * k + 1) + 3 = W + q0Offset 1 + 1 := by change 3 * (4 * k + 1) + 3 = W + 4 + 1; omega
    rw [htick] at hdie; exact hdie
  | 2 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      have hpow : 2 ^ (3 * (4 * k + 1)) = 2 ^ 3 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have hdie := q0_transducer_death (4 * k + 1) (q0Mod W) 53 (by decide) h1 (by
      have hm4 : (4 * k + 1) % 4 = 1 := by omega
      rw [hm4]; decide)
    have htick : 3 * (4 * k + 1) + 3 = W + q0Offset 2 + 1 := by change 3 * (4 * k + 1) + 3 = W + 3 + 1; omega
    rw [htick] at hdie; exact hdie
  | 3 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1)) * 53 := by
      rw [hex]; change (1365 * 0 + 424) * 2 ^ (12 * k) = _
      have hpow : 2 ^ (3 * (4 * k + 1)) = 2 ^ 3 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 1) = 3 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_comm (2 ^ 3), Nat.mul_assoc]; simp [Nat.mul_comm]
    have hdie := q0_transducer_death (4 * k + 1) (q0Mod W) 53 (by decide) h1 (by
      have hm4 : (4 * k + 1) % 4 = 1 := by omega
      rw [hm4]; decide)
    have htick : 3 * (4 * k + 1) + 3 = W + q0Offset 3 + 1 := by change 3 * (4 * k + 1) + 3 = W + 2 + 1; omega
    rw [htick] at hdie; exact hdie
  | 4 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1) + 1) * 709 := by
      rw [hex]
      have hval : 1365 * q0Mod 4 + 424 = 2 ^ 4 * 709 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 1) + 1) = 2 ^ 4 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 1) + 1 = 4 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 709, ← Nat.mul_assoc]
    have hdie := q0_val_mod3_death (m := 4 * k + 1) (r := 1) (u := 709) (Or.inl rfl) (by decide) h1
    have htick : 3 * (4 * k + 1) + 1 + 1 = W + q0Offset 4 + 1 := by change 3 * (4 * k + 1) + 1 + 1 = W + 0 + 1; omega
    rw [htick] at hdie; exact hdie
  | 5 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 1) + 2) * 1037 := by
      rw [hex]
      have hval : 1365 * q0Mod 5 + 424 = 2 ^ 5 * 1037 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 1) + 2) = 2 ^ 5 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 1) + 2 = 5 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 1037, ← Nat.mul_assoc]
    have hdie := q0_val_mod3_death (m := 4 * k + 1) (r := 2) (u := 1037) (Or.inr rfl) (by decide) h1
    have htick : 3 * (4 * k + 1) + 2 + 1 = W + q0Offset 5 + 1 := by change 3 * (4 * k + 1) + 2 + 1 = W + 0 + 1; omega
    rw [htick] at hdie; exact hdie
  | 6 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 2)) * 1201 := by
      rw [hex]
      have hval : 1365 * q0Mod 6 + 424 = 2 ^ 6 * 1201 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 2)) = 2 ^ 6 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 2) = 6 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 1201, ← Nat.mul_assoc]
    have hiter : ∀ m x u, u % 2 = 1 → 1365 * x + 424 = 2 ^ (3 * m) * u →
        ∃ u0, 1365 * iterH m x + 424 = u0 ∧
          u0 % 8 = (u + match m % 4 with | 0 => 0 | 1 => 2 | 2 => 0 | _ => 4) % 8 := by
      intro m
      induction m with
      | zero =>
        intro x u _ heq
        exact ⟨u, by simpa [iterH] using heq, by simp⟩
      | succ m ihm =>
        intro x u hu heq
        obtain ⟨u', hu', hstep⟩ := q0_H_step_u8 hu heq
        have hu'_odd : u' % 2 = 1 := by
          have hm4 : m % 4 < 4 := Nat.mod_lt m (by omega)
          unfold q0StepU8 at hstep
          generalize m % 4 = rm at hm4 hstep
          match rm with
          | 0 => simp only at hstep; omega
          | 1 => simp only at hstep; omega
          | 2 => simp only at hstep; omega
          | 3 => simp only at hstep; omega
          | rm + 4 => omega
        obtain ⟨u0, hu0, hmod0⟩ := ihm (H x) u' hu'_odd hu'
        refine ⟨u0, hu0, ?_⟩
        rw [hmod0, Nat.add_mod, hstep]
        unfold q0StepU8
        have hm4 : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
        rw [hm4]
        have hlt : m % 4 < 4 := Nat.mod_lt m (by omega)
        generalize m % 4 = rm at hlt ⊢
        match rm with
        | 0 => simp only; omega
        | 1 => simp only; omega
        | 2 => simp only; omega
        | 3 => simp only; omega
        | rm + 4 => omega
    obtain ⟨u0, hu0, hmod0⟩ := hiter (4 * k + 2) (q0Mod W) 1201 (by decide) h1
    have hu0_mod8 : u0 % 8 = 1 := by
      have hm4 : (4 * k + 2) % 4 = 2 := by omega
      rw [hm4] at hmod0; simp only at hmod0; omega
    intro hs
    have hs1 := survivesTo_shift_H (k := 4 * k + 2) (N := 2) (by
      have htick : 3 * (4 * k + 2) + 2 = W + q0Offset 6 + 1 := by change 3 * (4 * k + 2) + 2 = W + 1 + 1; omega
      rw [htick]; exact hs)
    have hfail := (hs1 1 (by omega)).1 (by decide)
    change (G0 (iterH (4 * k + 2) (q0Mod W))).testBit 0 = false at hfail
    have hx8 : iterH (4 * k + 2) (q0Mod W) % 8 = 5 := by omega
    have hg0 : (G0 (iterH (4 * k + 2) (q0Mod W))).testBit 0 = true := by
      have hmod4 : iterH (4 * k + 2) (q0Mod W) % 2 ^ 2 = 5 % 2 ^ 2 := by omega
      have hG := G0_mod_congr hmod4
      have h0 := testBit_eq_of_mod_pow_eq hG (j := 0) (by omega)
      rw [h0]; decide
    rw [hg0] at hfail; exact Bool.noConfusion hfail
  | 7 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 2) + 1) * 1283 := by
      rw [hex]
      have hval : 1365 * q0Mod 7 + 424 = 2 ^ 7 * 1283 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 2) + 1) = 2 ^ 7 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 2) + 1 = 7 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 1283, ← Nat.mul_assoc]
    have hdie := q0_val_mod3_death (m := 4 * k + 2) (r := 1) (u := 1283) (Or.inl rfl) (by decide) h1
    have htick : 3 * (4 * k + 2) + 1 + 1 = W + q0Offset 7 + 1 := by change 3 * (4 * k + 2) + 1 + 1 = W + 0 + 1; omega
    rw [htick] at hdie; exact hdie
  | 8 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 3) + 1) * 331 := by
      rw [hex]
      have hval : 1365 * q0Mod 8 + 424 = 2 ^ 10 * 331 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 3) + 1) = 2 ^ 10 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 3) + 1 = 10 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 331, ← Nat.mul_assoc]
    have hdie := q0_val_mod3_death (m := 4 * k + 3) (r := 1) (u := 331) (Or.inl rfl) (by decide) h1
    have htick : 3 * (4 * k + 3) + 1 + 1 = W + q0Offset 8 + 1 := by change 3 * (4 * k + 3) + 1 + 1 = W + 2 + 1; omega
    rw [htick] at hdie; exact hdie
  | 9 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 3) + 1) * 331 := by
      rw [hex]
      have hval : 1365 * q0Mod 9 + 424 = 2 ^ 10 * 331 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 3) + 1) = 2 ^ 10 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 3) + 1 = 10 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 331, ← Nat.mul_assoc]
    have hdie := q0_val_mod3_death (m := 4 * k + 3) (r := 1) (u := 331) (Or.inl rfl) (by decide) h1
    have htick : 3 * (4 * k + 3) + 1 + 1 = W + q0Offset 9 + 1 := by change 3 * (4 * k + 3) + 1 + 1 = W + 1 + 1; omega
    rw [htick] at hdie; exact hdie
  | 10 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 3) + 1) * 331 := by
      rw [hex]
      have hval : 1365 * q0Mod 10 + 424 = 2 ^ 10 * 331 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 3) + 1) = 2 ^ 10 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 3) + 1 = 10 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 331, ← Nat.mul_assoc]
    have hdie := q0_val_mod3_death (m := 4 * k + 3) (r := 1) (u := 331) (Or.inl rfl) (by decide) h1
    have htick : 3 * (4 * k + 3) + 1 + 1 = W + q0Offset 10 + 1 := by change 3 * (4 * k + 3) + 1 + 1 = W + 0 + 1; omega
    rw [htick] at hdie; exact hdie
  | 11 =>
    have h1 : 1365 * q0Mod W + 424 = 2 ^ (3 * (4 * k + 5)) * 53 := by
      rw [hex]
      have hval : 1365 * q0Mod 11 + 424 = 2 ^ 15 * 53 := by decide
      rw [hval]
      have hpow : 2 ^ (3 * (4 * k + 5)) = 2 ^ 15 * 2 ^ (12 * k) := by
        rw [show 3 * (4 * k + 5) = 15 + 12 * k by omega, Nat.pow_add]
      rw [hpow, Nat.mul_assoc, Nat.mul_comm 53, ← Nat.mul_assoc]
    have hdie := q0_transducer_death (4 * k + 5) (q0Mod W) 53 (by decide) h1 (by
      have hm4 : (4 * k + 5) % 4 = 1 := by omega
      rw [hm4]; decide)
    have htick : 3 * (4 * k + 5) + 3 = W + q0Offset 11 + 1 := by change 3 * (4 * k + 5) + 3 = W + 6 + 1; omega
    rw [htick] at hdie; exact hdie
  | r + 12 => omega

/-! ## Section 10: Finite-Support Theorem C — Unrestricted-Width Bounded-Hamming-Weight Exclusion (`popcount ≤ 12`) -/

/-- Exact binary Hamming weight (`popcount`) of a natural number. -/
def popcount (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n

theorem popcount_zero : popcount 0 = 0 := by
  unfold popcount; simp

theorem popcount_eq (n : Nat) (hn : n ≠ 0) : popcount n = n % 2 + popcount (n / 2) := by
  conv => lhs; unfold popcount
  simp [hn]

theorem popcount_div2_le (n : Nat) : popcount (n / 2) ≤ popcount n := by
  by_cases hn : n = 0
  · subst hn; simp [popcount_zero]
  · rw [popcount_eq n hn]; omega

theorem popcount_shiftRight_mono {x a b : Nat} (hab : a ≤ b) :
    popcount (x >>> b) ≤ popcount (x >>> a) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hstep : x >>> (a + (d + 1)) = (x >>> (a + d)) / 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          show a + (d + 1) = (a + d) + 1 by omega, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hstep]
    exact Nat.le_trans (popcount_div2_le _) (ih (by omega))

theorem popcount_shiftRight_succ_lt {x b : Nat} (hb : x.testBit b = true) :
    popcount (x >>> (b + 1)) + 1 ≤ popcount (x >>> b) := by
  have hodd : (x >>> b) % 2 = 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    exact of_decide_eq_true hb
  have hne : x >>> b ≠ 0 := by omega
  have hdiv : x >>> (b + 1) = (x >>> b) / 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [popcount_eq (x >>> b) hne, hodd, hdiv]
  omega

/-- Compute the earliest failing tick `< fuel` of `x` under `*01`, or return `fuel` if `x` survives to `fuel`. -/
def firstFailAux : Nat → Nat → Nat → Nat
  | 0, _, t => t
  | fuel + 1, cur, t =>
    if (t % 3 == 1 && cur.testBit 0) || (t % 3 == 2 && !cur.testBit 0) then t
    else firstFailAux fuel (step010 t cur) (t + 1)

private theorem firstFailAux_sound : ∀ fuel x t,
    firstFailAux fuel (iter010 t x) t < t + fuel →
    ¬ SurvivesTo x (firstFailAux fuel (iter010 t x) t + 1)
  | 0, x, t, hlt => by simp [firstFailAux] at hlt
  | fuel + 1, x, t, hlt => by
    unfold firstFailAux at hlt ⊢
    cases hfail : ((t % 3 == 1 && (iter010 t x).testBit 0) ||
                   (t % 3 == 2 && !(iter010 t x).testBit 0)) with
    | true =>
      simp only [hfail, ite_true] at hlt ⊢
      intro hs
      have hok := hs t (by omega)
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hfail
      rcases hfail with ⟨h1, hb⟩ | ⟨h2, hb⟩
      · have := hok.1 h1; rw [hb] at this; exact Bool.noConfusion this
      · have := hok.2 h2; rw [hb] at this; exact Bool.noConfusion this
    | false =>
      simp only [hfail, Bool.false_eq_true, ite_false] at hlt ⊢
      have hstep : step010 t (iter010 t x) = iter010 (t + 1) x := rfl
      rw [hstep] at hlt ⊢
      exact firstFailAux_sound fuel x (t + 1) (by omega)

theorem firstFail_sound {x fuel : Nat} (hlt : firstFailAux fuel x 0 < fuel) :
    ¬ SurvivesTo x (firstFailAux fuel x 0 + 1) :=
  firstFailAux_sound fuel x 0 (by simpa [iter010] using hlt)

/-- Structurally recursive range conjunction helper (pure-kernel reducible). -/
def checkRange (f : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => f start && checkRange f (start + 1) len

private theorem checkRange_mem {f : Nat → Bool} {start len b : Nat}
    (h : checkRange f start len = true) (hlo : start ≤ b) (hhi : b < start + len) :
    f b = true := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    unfold checkRange at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    by_cases heq : b = start
    · subst heq; exact h1
    · exact ih h2 (by omega) (by omega)

/-- Pure-kernel structurally-recursive verifier for the unrestricted-width Hamming-weight tree (`T_die ≤ 50`). -/
def checkPopTree : Nat → Nat → Nat → Bool
  | 0, y, _ => decide (firstFailAux 51 y 0 < 51)
  | rem' + 1, y, nextB =>
    let td := firstFailAux 51 y 0
    if td < 51 then
      if nextB ≤ td then
        checkRange (fun b => checkPopTree rem' (y + 2 ^ b) (b + 1)) nextB (td + 1 - nextB)
      else true
    else false

/-- Existence of a smallest set bit of `x` in `[lo, lo + len)` if any bit in that range is set. -/
private theorem exists_least_setBit (x lo : Nat) : ∀ len,
    (∃ b, lo ≤ b ∧ b < lo + len ∧ x.testBit b = true) ∨
    (∀ b, lo ≤ b → b < lo + len → x.testBit b = false)
  | 0 => Or.inr (fun _ _ h => by omega)
  | len + 1 => by
    cases hb : x.testBit lo with
    | true => exact Or.inl ⟨lo, Nat.le_refl _, by omega, hb⟩
    | false =>
      rcases exists_least_setBit x (lo + 1) len with ⟨b, h1, h2, h3⟩ | hall
      · exact Or.inl ⟨b, by omega, by omega, h3⟩
      · refine Or.inr (fun b h1 h2 => ?_)
        by_cases heq : b = lo
        · subst heq; exact hb
        · exact hall b (by omega) (by omega)

private theorem least_setBit_in_range (x lo : Nat) : ∀ len,
    (∃ b, lo ≤ b ∧ b < lo + len ∧ x.testBit b = true) →
    ∃ b, lo ≤ b ∧ b < lo + len ∧ x.testBit b = true ∧ (∀ j, lo ≤ j → j < b → x.testBit j = false)
  | 0, ⟨_, _, h, _⟩ => by omega
  | len + 1, hex => by
    cases hb : x.testBit lo with
    | true => exact ⟨lo, Nat.le_refl _, by omega, hb, fun _ h1 h2 => by omega⟩
    | false =>
      have hex' : ∃ b, lo + 1 ≤ b ∧ b < (lo + 1) + len ∧ x.testBit b = true := by
        rcases hex with ⟨b, h1, h2, h3⟩
        by_cases heq : b = lo
        · subst heq; rw [hb] at h3; exact Bool.noConfusion h3
        · exact ⟨b, by omega, by omega, h3⟩
      rcases least_setBit_in_range x (lo + 1) len hex' with ⟨b, h1, h2, h3, h4⟩
      refine ⟨b, by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases heq : j = lo
      · subst heq; exact hb
      · exact h4 j (by omega) hj2

/-- Soundness of `checkPopTree`: for ALL `x : Nat` of ARBITRARY WIDTH, if `x` extends `y` above
`nextB` with at most `rem` remaining `1`-bits and `checkPopTree rem y nextB = true`, then
`¬ SurvivesTo x 51`. -/
theorem checkPopTree_sound : ∀ rem y nextB x,
    checkPopTree rem y nextB = true →
    y < 2 ^ nextB →
    x % 2 ^ nextB = y →
    popcount (x >>> nextB) ≤ rem →
    ¬ SurvivesTo x 51
  | 0, y, nextB, x, hchk, hylt, hxmod, hpop => by
    unfold checkPopTree at hchk
    have htd : firstFailAux 51 y 0 < 51 := of_decide_eq_true hchk
    have hy_dies : ¬ SurvivesTo y (firstFailAux 51 y 0 + 1) := firstFail_sound htd
    -- `popcount (x >>> nextB) = 0`, so `x >>> nextB = 0`, hence `x = y`!
    have hhigh0 : x >>> nextB = 0 := by
      by_cases hz : x >>> nextB = 0
      · exact hz
      · -- impossible: popcount of nonzero number is ≥ 1!
        have hgt : ∀ n, n ≠ 0 → 1 ≤ popcount n := by
          intro n
          induction n using Nat.strongRecOn with
          | ind n ih =>
            intro hn
            rw [popcount_eq n hn]
            by_cases hm : n % 2 = 1
            · omega
            · have hd : n / 2 ≠ 0 := by omega
              have hle := ih (n / 2) (by omega) hd
              omega
        have := hgt (x >>> nextB) hz
        omega
    have hxy : x = y := by
      have hdiv : x / 2 ^ nextB = 0 := by rw [← Nat.shiftRight_eq_div_pow]; exact hhigh0
      have hd := Nat.div_add_mod x (2 ^ nextB)
      rw [hdiv, hxmod] at hd
      omega
    rw [hxy]
    intro hsurv
    exact hy_dies (survivesTo_mono hsurv (by omega))
  | rem' + 1, y, nextB, x, hchk, hylt, hxmod, hpop => by
    unfold checkPopTree at hchk
    let td := firstFailAux 51 y 0
    change (if td < 51 then
      if nextB ≤ td then checkRange (fun b => checkPopTree rem' (y + 2 ^ b) (b + 1)) nextB (td + 1 - nextB)
      else true
    else false) = true at hchk
    by_cases htd : td < 51
    · simp only [htd, ite_true] at hchk
      have hy_dies : ¬ SurvivesTo y (td + 1) := firstFail_sound htd
      by_cases hle : nextB ≤ td
      · simp only [hle, ite_true] at hchk
        rcases exists_least_setBit x nextB (td + 1 - nextB) with hex | hzero
        · rcases least_setBit_in_range x nextB (td + 1 - nextB) hex with ⟨b, hb_lo, hb_hi, hb_set, hb_min⟩
          have hsub : checkPopTree rem' (y + 2 ^ b) (b + 1) = true :=
            checkRange_mem (f := fun b => checkPopTree rem' (y + 2 ^ b) (b + 1)) hchk hb_lo hb_hi
          have hy_lt_b : y < 2 ^ b :=
            Nat.lt_of_lt_of_le hylt (Nat.pow_le_pow_right (by omega) hb_lo)
          have hy2_lt : y + 2 ^ b < 2 ^ (b + 1) := by
            rw [Nat.pow_succ]; omega
          have hxmod' : x % 2 ^ nextB = y % 2 ^ nextB := by
            rw [Nat.mod_eq_of_lt hylt]; exact hxmod
          have hxmod2 : x % 2 ^ (b + 1) = y + 2 ^ b := by
            have hsame : x % 2 ^ (b + 1) = (y + 2 ^ b) % 2 ^ (b + 1) := by
              apply mod_pow_eq_of_testBit; intro j hj
              rw [add_two_pow_testBit hy_lt_b]
              by_cases hj1 : j < nextB
              · have hne : j ≠ b := by omega
                have h1 := testBit_eq_of_mod_pow_eq hxmod' hj1
                simp [h1, hne]
              · by_cases hj2 : j < b
                · have hne : j ≠ b := by omega
                  have hyj : y.testBit j = false :=
                    testBit_eq_false_of_lt' (Nat.lt_of_lt_of_le hylt (Nat.pow_le_pow_right (by omega) (by omega)))
                  rw [hb_min j (by omega) hj2, hyj]
                  simp [hne]
                · have heq : j = b := by omega
                  subst heq; simp [hb_set]
            rw [Nat.mod_eq_of_lt hy2_lt] at hsame
            exact hsame
          have hpop2 : popcount (x >>> (b + 1)) ≤ rem' := by
            have h1 := popcount_shiftRight_succ_lt hb_set
            have h2 := popcount_shiftRight_mono (x := x) hb_lo
            omega
          exact checkPopTree_sound rem' (y + 2 ^ b) (b + 1) x hsub hy2_lt hxmod2 hpop2
        · have hxmod' : x % 2 ^ nextB = y % 2 ^ nextB := by
            rw [Nat.mod_eq_of_lt hylt]; exact hxmod
          have hx_eq_y : x % 2 ^ (td + 1) = y % 2 ^ (td + 1) := by
            apply mod_pow_eq_of_testBit; intro j hj
            by_cases hj1 : j < nextB
            · exact testBit_eq_of_mod_pow_eq hxmod' hj1
            · rw [hzero j (by omega) (by omega)]
              symm
              exact testBit_eq_false_of_lt'
                (Nat.lt_of_lt_of_le hylt (Nat.pow_le_pow_right (by omega) (by omega)))
          intro hsurv
          have hsurv_td : SurvivesTo x (td + 1) := survivesTo_mono hsurv (by omega)
          exact hy_dies ((survivesTo_of_mod_eq hx_eq_y (Nat.le_refl _)).1 hsurv_td)
      · have hxmod' : x % 2 ^ nextB = y % 2 ^ nextB := by
          rw [Nat.mod_eq_of_lt hylt]; exact hxmod
        have hx_eq_y : x % 2 ^ (td + 1) = y % 2 ^ (td + 1) := by
          apply mod_pow_eq_of_testBit; intro j hj
          exact testBit_eq_of_mod_pow_eq hxmod' (by omega)
        intro hsurv
        have hsurv_td : SurvivesTo x (td + 1) := survivesTo_mono hsurv (by omega)
        exact hy_dies ((survivesTo_of_mod_eq hx_eq_y (Nat.le_refl _)).1 hsurv_td)
    · simp only [htd, ite_false] at hchk
      exact Bool.noConfusion hchk

/-- Pure-kernel verification of the entire unrestricted-width Hamming-weight-12 tree (1,720 nodes). -/
theorem checkPopTree_12_ok : checkPopTree 12 0 0 = true := by decide

/-- **Finite-Support Theorem C (Unrestricted-Width Bounded-Hamming-Weight Exclusion):**
For EVERY finite `x : Nat` of ARBITRARY WIDTH (`W = 10^100` included), if `popcount x ≤ 12`,
then `x` fails `*01` by tick `50` (`¬ SurvivesTo x 51`), and hence cannot survive forever.
Genuinely finite-support: every extendable finite prefix of Hamming weight `≤ 12` extends to
uncountably many infinite surviving 2-adic integers in `Θ_011({0,1}^ℕ) ⊂ ℤ_2`! -/
theorem no_finite_survivor_popcount_le_12 {x : Nat} (hpop : popcount x ≤ 12) :
    ¬ SurvivesTo x 51 :=
  checkPopTree_sound 12 0 0 x checkPopTree_12_ok (by decide) (by simp [Nat.mod_one]) (by simpa using hpop)

theorem no_finite_forever_popcount_le_12 {x : Nat} (hpop : popcount x ≤ 12) :
    ¬ SurvivesForever x :=
  fun h => no_finite_survivor_popcount_le_12 hpop (survivesForever_to h 51)


/-! ## Section 11: Canonical Bridge to `Rule30EtherThreeLeft` and `Rule30DrivenLeft` -/

theorem step010_eq_canon (t x : Nat) :
    step010 t x = Rule30EtherThree.step010 t x := by
  unfold step010 Rule30EtherThree.step010 G0 G1
  by_cases h : t % 3 = 1
  · simp only [h, ite_true]
    apply Nat.eq_of_testBit_eq; intro j
    simp [Nat.testBit_xor, Nat.testBit_or, Bool.or_assoc]
  · simp only [h, ite_false]
    apply Nat.eq_of_testBit_eq; intro j
    simp [Nat.testBit_xor, Nat.testBit_or]

theorem iter010_eq_canon (t x : Nat) :
    iter010 t x = Rule30EtherThree.iter010 t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold iter010 Rule30EtherThree.iter010
    rw [ih, step010_eq_canon]

theorem L_ofNatLeft_eq_iter010_bit0 (x t : Nat) :
    L Rule30EtherThree.eff011 (Rule30EtherThree.ofNatLeft x) t (-1) = (iter010 t x).testBit 0 := by
  have h := Rule30EtherThree.L_ofNatLeft_eq_iter010 x t 1 (by omega)
  simpa [iter010_eq_canon] using h

theorem survivesTo_iff_fitsBit011 (x N : Nat) :
    SurvivesTo x N ↔ ∀ t, t < N → Rule30EtherThree.fitsBit011 t x = true := by
  constructor
  · intro h t ht
    unfold Rule30EtherThree.fitsBit011
    rw [Rule30EtherThree.fits3_011, ← iter010_eq_canon]
    have htOk := h t ht
    by_cases h1 : t % 3 = 1
    · simp only [h1, ite_true, htOk.1 h1]; rfl
    · by_cases h2 : t % 3 = 2
      · simp only [h2, ite_true, htOk.2 h2]; rfl
      · simp only [h1, h2, ite_false]
  · intro h t ht
    have hf := h t ht
    unfold Rule30EtherThree.fitsBit011 at hf
    rw [Rule30EtherThree.fits3_011, ← iter010_eq_canon] at hf
    constructor
    · intro h1
      simp only [h1, ite_true] at hf
      exact beq_iff_eq.1 hf
    · intro h2
      simp only [h2, ite_true] at hf
      exact beq_iff_eq.1 hf

theorem survivesTo_iff_L_ofNatLeft (x N : Nat) :
    SurvivesTo x N ↔
      ∀ t, t < N →
        Rule30EtherThree.fits3 (Rule30EtherThree.colPattern3 Rule30EtherThree.w011) (t % 3)
          (L Rule30EtherThree.eff011 (Rule30EtherThree.ofNatLeft x) t (-1)) = true := by
  rw [survivesTo_iff_fitsBit011]
  constructor <;> intro h t ht
  · have := h t ht
    unfold Rule30EtherThree.fitsBit011 at this
    rwa [L_ofNatLeft_eq_iter010_bit0, iter010_eq_canon]
  · unfold Rule30EtherThree.fitsBit011
    have := h t ht
    rwa [L_ofNatLeft_eq_iter010_bit0, iter010_eq_canon] at this

/-- Our rational fixed point `q_0 = -424/1365` coincides bit-for-bit with upstream `etherLeft`. -/
theorem q0Bit_eq_etherLeft (j : Nat) :
    q0Bit j = Rule30EtherThree.etherLeft (-((j + 1 : Nat) : Int)) := by
  unfold q0Bit Rule30EtherThree.etherLeft
  have hmod : (((-((j + 1 : Nat) : Int) + 2) % 12).toNat) = (13 - j % 12) % 12 := by omega
  rw [hmod]
  have hlt : j % 12 < 12 := Nat.mod_lt j (by omega)
  generalize j % 12 = r at hlt ⊢
  match r with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | 8 => decide | 9 => decide | 10 => decide | 11 => decide
  | r + 12 => omega

end Ruliology.CellularAutomata.Rule30PeriodThreeArithmeticH
