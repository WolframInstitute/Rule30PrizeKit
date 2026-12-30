module

public import Ruliology.CellularAutomata.Rule30SidewaysPairCeilings

/-!
# Rule 30: linear-in-period disagreement deadlines for periodic left-half drivers and targets

Proves a universal disagreement deadline linear in the common period `q` on the sideways pair
automaton `Rule30SidewaysPairCeilings.iterPairStep q` for every `q > 0`, every `q`-periodic
boundary driver `c`, and every `q`-periodic column-`-1` target `τ` not both identically white,
without finite orbit scans or stored tables. Direct enumeration of `perStep q` for `q = 1..11`
gives longest white runs `1, 2, 4, 6, 7, 8, 9, 11, 13, 15, 16` (attaining `linearPeriodBound q - 1`
for `q ≤ 4` and growing at roughly `1.5 * q` for `5 ≤ q ≤ 11`).

Define `linearPeriodBound q := if q ≤ 1 then 2 else 2 * q - 1`.

1. Backward `(0, 0)` rigidity, rotational equivariance, and triangular phase erosion of the `q`-bit
   sideways pair-automaton (`Rule30PeriodTwoQuintupleExclusions.perStep` and
   `Rule30SidewaysPairCeilings.iterPairStep`):
   * `perStep_eq_zero_iff` and `iterPairStep_eq_zero_iff`: `(0, 0)` has no other preimage under any
     iterate of `perStep q`.
   * `perStep_rotR` and `iterPairStep_rotR`: `perStep q` commutes with `rotR q` on `[0, 2 ^ q)`.
   * `iterPairStep_eq_zero_of_white_run`: by induction on the bit phase `j < q`, any state pair
     `(a, b) ∈ [0, 2 ^ q) ^ 2` whose `iterPairStep q r` second coordinate has bit `0` equal to
     `false` for all `r < linearPeriodBound q` satisfies `(a, b) = (0, 0)`.
   * `iterPairStep_exists_black_lt_linearPeriodBound` and `iterPairStep_exists_black_in_window`:
     every nonzero `(a, b) ∈ [0, 2 ^ q) ^ 2`, every phase `φ < q`, and every depth `W : Nat`
     contains a `true` bit at phase `φ` within `linearPeriodBound q` steps.
2. Universal linear-in-`q` bounded-support disagreement deadlines:
   * `periodic_target_disagreement_lt_add_linearPeriodBound`: for every `0 < q`, `q`-periodic
     `(c, τ)` not both white, every phase `φ`, every support bound `W`, and every `s : Int → Bool`
     vanishing below `-W`, there exists `t < W + linearPeriodBound q` with
     `Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ)`.
   * Clean `W + 2 * q` corollary (`periodic_target_disagreement_lt_add_two_mul`), natural-seed
     corollary (`periodic_target_nat_seed_disagreement_lt_add_linearPeriodBound`), and
     zero-boundary corollary (`periodic_target_zrow_disagreement_lt_add_linearPeriodBound`).
3. Universal bilinear bounded-Hamming-weight deadlines for arbitrary left-half support:
   * `popcount_seedOfSeq_ge_blocks`: every block of `linearPeriodBound q` consecutive bits of
     `seedOfSeq` contains at least one `true` bit, so
     `m ≤ popcount (seedOfSeq c (linearPeriodBound q * m) (fun t => τ (t + φ)))`.
   * `periodic_target_disagreement_of_left_weight_le_linear` (and `2 * q * (B + 1)` corollary,
     natural-seed `popcount X ≤ B` corollary, and zero-boundary bounded-weight row corollary): any
     left-half configuration with `HasAtMostBlack B s` disagrees with `τ (t + φ)` before tick
     `linearPeriodBound q * (B + 1)`.
4. Linear lower bound for all `q ≥ 1`, Garden-of-Eden tightening at `q = 2`, and exact sharpness:
   * `exists_periodic_driver_disagreement_at_q`: for every `0 < q`, `pulseDriver q` with all-white
     target and start agrees on `t < q` and first disagrees at `t = q` (attaining `0 + 2` at
     `q = 2, W = 0`).
   * `periodic_target_disagreement_q2_of_pos_W`: at `q = 2`, the three states `(1, 2)`, `(2, 0)`,
     `(3, 2)` with white-run length `2` are Garden-of-Eden states of `perStep 2`, tightening every
     `W ≥ 1` to `t < W + 2` (i.e., `t ≤ W + 1`).
   * Exact all-`W` sharpness via explicit cycles of `perStep q`: `tightness_q1_all_W` (`W + 1`),
     `tightness_q2_all_W` (`W + 1` via the `2`-cycle `(3, 0) ↔ (0, 3)`, matching
     `periodic_target_disagreement_q2_of_pos_W` for all `W ≥ 1`), `tightness_q3_all_W` (`W + 4`),
     and `tightness_q4_all_W` (`W + 6`).
   * Exact sharpness of the bilinear weight bound `linearPeriodBound q * (B + 1) - 1` for every
     `B : Nat` at `q = 1` (`2 * (B + 1) - 1`, `weight_tightness_q1_all_B`) and `q = 4`
     (`7 * (B + 1) - 1`, `weight_tightness_q4_all_B`).

The bounded-support and bounded-Hamming-weight bridge theorems in Sections 2 and 3 are factored
through `M`-parametric `*_of_ceiling` theorems taking an arbitrary white-run ceiling `M` on
`iterPairStep q`.

No link to `fits3`, `GapOK`, or a right half; aperiodic gate streams are not addressed. Core Lean
only. `Q01`, `Q01Gap`, `Left001`, `Left011`, and the Rule 30 Prize problems remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysLinearPeriodBounds

open Rule30ZeroBoundary Rule30PeriodTwoLadder Rule30DrivenLeftWeightEscape
open Rule30Popcount (popcount popcount_zero popcount_step)
open Rule30PeriodTwoQuintupleExclusions (rotR perStep)
open Rule30SidewaysPairCeilings (iterPairStep iterPairStep_add iterPairStep_succ
  iterPairStep_snd_testBit_eq_seedOfSeq rotR_lt testBit_rotR iterPairStep_lt periodic_mod)

/-- Universal linear-in-`q` white-run bound: `2` for `q ≤ 1` and `2 * q - 1` for `q ≥ 2`
(corresponding to latest first disagreement offsets `1, 2, 4, 6` at `q = 1, 2, 3, 4`). -/
def linearPeriodBound (q : Nat) : Nat :=
  if q ≤ 1 then 2 else 2 * q - 1

private theorem linearPeriodBound_le_two_mul {q : Nat} (hq : 0 < q) :
    linearPeriodBound q ≤ 2 * q := by
  unfold linearPeriodBound
  split <;> omega

/-! ### Section 1: Backward `(0, 0)` rigidity, rotational equivariance, and triangular phase erosion -/

private theorem rotR_zero (q : Nat) : rotR q 0 = 0 := by
  unfold rotR
  simp

/-- Backward `(0, 0)` rigidity for one step of `perStep q`: `(0, 0)` has no other preimage. -/
theorem perStep_eq_zero_iff (q a b : Nat) :
    perStep q (a, b) = (0, 0) ↔ (a, b) = (0, 0) := by
  constructor
  · intro h
    unfold perStep at h
    injection h with hb ha
    subst hb
    rw [rotR_zero] at ha
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have hbit : (0 ^^^ (0 ||| a)).testBit j = (0 : Nat).testBit j := congrArg (·.testBit j) ha
      simpa [Nat.testBit_xor, Nat.testBit_or] using hbit
    subst ha0
    rfl
  · intro h
    injection h with ha hb
    subst ha; subst hb
    unfold perStep
    rw [rotR_zero]
    rfl

/-- Backward `(0, 0)` rigidity for every iterate `iterPairStep q n`. -/
theorem iterPairStep_eq_zero_iff (q : Nat) :
    ∀ (n a b : Nat), iterPairStep q n (a, b) = (0, 0) ↔ (a, b) = (0, 0)
  | 0, _, _ => Iff.rfl
  | n + 1, a, b => by
    unfold iterPairStep
    have hstep := iterPairStep_eq_zero_iff q n (perStep q (a, b)).1 (perStep q (a, b)).2
    exact hstep.trans (perStep_eq_zero_iff q a b)

/-- Rotational equivariance of `perStep q` on `[0, 2 ^ q) ^ 2`. -/
theorem perStep_rotR {q a b : Nat} (hq : 0 < q) (ha : a < 2 ^ q) (hb : b < 2 ^ q) :
    perStep q (rotR q a, rotR q b) =
      (rotR q (perStep q (a, b)).1, rotR q (perStep q (a, b)).2) := by
  unfold perStep
  congr 1
  have hltL : rotR q (rotR q b) ^^^ (rotR q b ||| rotR q a) < 2 ^ q :=
    Nat.xor_lt_two_pow (rotR_lt hq (rotR_lt hq hb))
      (Nat.or_lt_two_pow (rotR_lt hq hb) (rotR_lt hq ha))
  have hltR : rotR q (rotR q b ^^^ (b ||| a)) < 2 ^ q :=
    rotR_lt hq (Nat.xor_lt_two_pow (rotR_lt hq hb) (Nat.or_lt_two_pow hb ha))
  apply Nat.eq_of_testBit_eq
  intro φ
  change (rotR q (rotR q b) ^^^ (rotR q b ||| rotR q a)).testBit φ =
    (rotR q (rotR q b ^^^ (b ||| a))).testBit φ
  by_cases hφ : φ < q
  · rw [Nat.testBit_xor, Nat.testBit_or,
      testBit_rotR hq (rotR_lt hq hb) hφ,
      testBit_rotR hq hb hφ,
      testBit_rotR hq ha hφ,
      testBit_rotR hq (Nat.xor_lt_two_pow (rotR_lt hq hb) (Nat.or_lt_two_pow hb ha)) hφ,
      Nat.testBit_xor, Nat.testBit_or]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltL (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : q ≤ φ))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltR (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : q ≤ φ)))]

/-- Rotational equivariance of every iterate `iterPairStep q r` on `[0, 2 ^ q) ^ 2`. -/
theorem iterPairStep_rotR {q : Nat} (hq : 0 < q) :
    ∀ (r a b : Nat), a < 2 ^ q → b < 2 ^ q →
      iterPairStep q r (rotR q a, rotR q b) =
        (rotR q (iterPairStep q r (a, b)).1, rotR q (iterPairStep q r (a, b)).2)
  | 0, _, _, _, _ => rfl
  | r + 1, a, b, ha, hb => by
    rw [iterPairStep_succ, iterPairStep_succ, iterPairStep_rotR hq r a b ha hb]
    have hlt := iterPairStep_lt hq r (st := (a, b)) ha hb
    exact perStep_rotR hq hlt.1 hlt.2

private def iterRotR (q : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterRotR q k (rotR q x)

private theorem iterRotR_lt {q : Nat} (hq : 0 < q) :
    ∀ (k x : Nat), x < 2 ^ q → iterRotR q k x < 2 ^ q
  | 0, _, hx => hx
  | k + 1, x, hx => iterRotR_lt hq k (rotR q x) (rotR_lt hq hx)

private theorem testBit_iterRotR {q : Nat} (hq : 0 < q) :
    ∀ (k x φ : Nat), x < 2 ^ q → φ < q →
      (iterRotR q k x).testBit φ = x.testBit ((φ + k) % q)
  | 0, x, φ, _, hφ => by simp [iterRotR, Nat.mod_eq_of_lt hφ]
  | k + 1, x, φ, hx, hφ => by
    unfold iterRotR
    rw [testBit_iterRotR hq k (rotR q x) φ (rotR_lt hq hx) hφ,
      testBit_rotR hq hx (Nat.mod_lt _ hq)]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod,
      show φ + k + 1 = φ + (k + 1) by omega]

private theorem rotR_eq_zero_iff {q x : Nat} (hq : 0 < q) (hx : x < 2 ^ q) :
    rotR q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < q
    · let φ := if j = 0 then q - 1 else j - 1
      have hφ : φ < q := by dsimp only [φ]; split <;> omega
      have hmod : (φ + 1) % q = j := by
        dsimp only [φ]
        split
        · rename_i hj0
          subst hj0
          rw [show q - 1 + 1 = q by omega, Nat.mod_self]
        · rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj]
      have hbit : (rotR q x).testBit φ = (0 : Nat).testBit φ := congrArg (·.testBit φ) h
      rw [testBit_rotR hq hx hφ, hmod] at hbit
      simpa using hbit
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  · intro h; subst h; exact rotR_zero q

private theorem iterRotR_eq_zero_iff {q : Nat} (hq : 0 < q) :
    ∀ (k x : Nat), x < 2 ^ q → (iterRotR q k x = 0 ↔ x = 0)
  | 0, _, _ => Iff.rfl
  | k + 1, x, hx =>
    (iterRotR_eq_zero_iff hq k (rotR q x) (rotR_lt hq hx)).trans (rotR_eq_zero_iff hq hx)

private theorem iterPairStep_iterRotR {q : Nat} (hq : 0 < q) :
    ∀ (k r a b : Nat), a < 2 ^ q → b < 2 ^ q →
      iterPairStep q r (iterRotR q k a, iterRotR q k b) =
        (iterRotR q k (iterPairStep q r (a, b)).1, iterRotR q k (iterPairStep q r (a, b)).2)
  | 0, _, _, _, _, _ => rfl
  | k + 1, r, a, b, ha, hb => by
    unfold iterRotR
    rw [iterPairStep_iterRotR hq k r (rotR q a) (rotR q b) (rotR_lt hq ha) (rotR_lt hq hb),
      iterPairStep_rotR hq r a b ha hb]

/-- Triangular phase erosion: if `(a, b) ∈ [0, 2 ^ q) ^ 2` has bit `0` of
`(iterPairStep q r (a, b)).2` equal to `false` for all `r < linearPeriodBound q`, then
`(a, b) = (0, 0)`. -/
theorem iterPairStep_eq_zero_of_white_run
    {q a b : Nat} (hq : 0 < q) (ha : a < 2 ^ q) (hb : b < 2 ^ q)
    (hwhite : ∀ r, r < linearPeriodBound q → ((iterPairStep q r (a, b)).2).testBit 0 = false) :
    (a, b) = (0, 0) := by
  by_cases hq1 : q = 1
  · subst hq1
    have h0 : b.testBit 0 = false := hwhite 0 (by decide)
    have hb0 : b = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero => simpa using h0
      | succ j =>
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp
    subst hb0
    have h1 : ((iterPairStep 1 1 (a, 0)).2).testBit 0 = false := hwhite 1 (by decide)
    have hstep1 : (iterPairStep 1 1 (a, 0)).2 = a := by
      change rotR 1 0 ^^^ (0 ||| a) = a
      rw [rotR_zero]
      apply Nat.eq_of_testBit_eq
      intro j
      simp
    rw [hstep1] at h1
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      cases j with
      | zero => simpa using h1
      | succ j =>
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp
    subst ha0
    rfl
  · have hq2 : 2 ≤ q := by omega
    have hbound : linearPeriodBound q = 2 * q - 1 := by
      unfold linearPeriodBound
      have hnot : ¬ q ≤ 1 := by omega
      simp [hnot]
    let u : Nat → Nat
      | 0 => a
      | r + 1 => (iterPairStep q r (a, b)).2
    have hu_pair : ∀ r, iterPairStep q r (a, b) = (u r, u (r + 1)) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [iterPairStep_succ]
        have h1 : (perStep q (iterPairStep q r (a, b))).1 = u (r + 1) := by
          rw [ih]; rfl
        have h2 : (perStep q (iterPairStep q r (a, b))).2 = u (r + 2) := by
          change (perStep q (iterPairStep q r (a, b))).2 = (iterPairStep q (r + 1) (a, b)).2
          rw [iterPairStep_succ]
        exact Prod.ext h1 h2
    have hu_lt : ∀ k, u k < 2 ^ q := by
      intro k
      cases k with
      | zero => exact ha
      | succ r => exact (iterPairStep_lt hq r ha hb).2
    have hu_step : ∀ r, u (r + 2) = rotR q (u (r + 1)) ^^^ (u (r + 1) ||| u r) := by
      intro r
      have h := congrArg Prod.snd (hu_pair (r + 1))
      rw [iterPairStep_succ, hu_pair r] at h
      exact h.symm
    have htri : ∀ j, j < q → ∀ k, j + 1 ≤ k → k ≤ (2 * q - 1) - j → (u k).testBit j = false := by
      intro j
      induction j with
      | zero =>
        intro _ k hk1 hk2
        have hkpos : k = (k - 1) + 1 := by omega
        rw [hkpos]
        exact hwhite (k - 1) (by rw [hbound]; omega)
      | succ j ih =>
        intro hj k hk1 hk2
        have hstep := hu_step (k - 1)
        have hk1_eq : (k - 1) + 1 = k := by omega
        have hk2_eq : (k - 1) + 2 = k + 1 := by omega
        rw [hk1_eq, hk2_eq] at hstep
        have hbit := congrArg (·.testBit j) hstep
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_rotR hq (hu_lt k) (by omega),
          Nat.mod_eq_of_lt hj] at hbit
        have hkp1 : (u (k + 1)).testBit j = false := ih (by omega) (k + 1) (by omega) (by omega)
        have hk0 : (u k).testBit j = false := ih (by omega) k (by omega) (by omega)
        have hkm1 : (u (k - 1)).testBit j = false := ih (by omega) (k - 1) (by omega) (by omega)
        rw [hkp1, hk0, hkm1] at hbit
        simpa using hbit.symm
    have hu_q : u q = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < q
      · simpa using htri j hj q (by omega) (by omega)
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hu_lt q) (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp
    have hu_qm1 : u (q - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < q - 1
      · simpa using htri j (by omega) (q - 1) (by omega) (by omega)
      · by_cases hjeq : j = q - 1
        · subst hjeq
          have hstep := hu_step (q - 2)
          have h1 : (q - 2) + 1 = q - 1 := by omega
          have h2 : (q - 2) + 2 = q := by omega
          rw [h1, h2, hu_q] at hstep
          have hbit := congrArg (·.testBit (q - 1)) hstep
          rw [Nat.testBit_xor, Nat.testBit_or, testBit_rotR hq (hu_lt (q - 1)) (by omega),
            show q - 1 + 1 = q by omega, Nat.mod_self] at hbit
          have h0bit : (u (q - 1)).testBit 0 = false := htri 0 hq (q - 1) (by omega) (by omega)
          rw [h0bit] at hbit
          simp only [Nat.zero_testBit, Bool.false_xor] at hbit
          cases hcur : (u (q - 1)).testBit (q - 1) with
          | false => simp
          | true =>
            rw [hcur, Bool.true_or] at hbit
            cases hbit
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hu_lt (q - 1)) (Nat.pow_le_pow_right (by omega) (by omega)))]
          simp
    have hzero_at : iterPairStep q (q - 1) (a, b) = (0, 0) := by
      rw [hu_pair (q - 1), show q - 1 + 1 = q by omega, hu_qm1, hu_q]
    exact (iterPairStep_eq_zero_iff q (q - 1) a b).mp hzero_at

private theorem exists_true_lt_of_not_all_false (p : Nat → Bool) :
    ∀ N, (¬ ∀ r, r < N → p r = false) → ∃ r, r < N ∧ p r = true
  | 0, h => absurd (fun r hr => absurd hr (Nat.not_lt_zero _)) h
  | N + 1, h => by
    cases hN : p N with
    | true => exact ⟨N, Nat.lt_succ_self N, hN⟩
    | false =>
      have hprev : ¬ ∀ r, r < N → p r = false := by
        intro hall
        apply h
        intro r hr
        by_cases hrN : r < N
        · exact hall r hrN
        · have heq : r = N := by omega
          subst heq; exact hN
      obtain ⟨r, hr, hpr⟩ := exists_true_lt_of_not_all_false p N hprev
      exact ⟨r, by omega, hpr⟩

/-- All-phase white-run ceiling: every nonzero `(a, b) ∈ [0, 2 ^ q) ^ 2` and every phase `φ < q`
produces a `true` bit at phase `φ` before step `linearPeriodBound q`. -/
theorem iterPairStep_exists_black_lt_linearPeriodBound
    {q a b φ : Nat} (hq : 0 < q) (ha : a < 2 ^ q) (hb : b < 2 ^ q)
    (hne : (a, b) ≠ (0, 0)) (hφ : φ < q) :
    ∃ r, r < linearPeriodBound q ∧ ((iterPairStep q r (a, b)).2).testBit φ = true := by
  apply exists_true_lt_of_not_all_false
  intro hall
  have hrot_white : ∀ r, r < linearPeriodBound q →
      ((iterPairStep q r (iterRotR q φ a, iterRotR q φ b)).2).testBit 0 = false := by
    intro r hr
    rw [iterPairStep_iterRotR hq φ r a b ha hb,
      testBit_iterRotR hq φ _ 0 (iterPairStep_lt hq r ha hb).2 hq,
      Nat.zero_add, Nat.mod_eq_of_lt hφ]
    exact hall r hr
  have hrot_zero := iterPairStep_eq_zero_of_white_run hq
    (iterRotR_lt hq φ a ha) (iterRotR_lt hq φ b hb) hrot_white
  injection hrot_zero with ha' hb'
  have ha0 := (iterRotR_eq_zero_iff hq φ a ha).mp ha'
  have hb0 := (iterRotR_eq_zero_iff hq φ b hb).mp hb'
  exact hne (Prod.ext ha0 hb0)

/-- Depth-shifted all-phase white-run ceiling: from any depth `W : Nat`, every nonzero
`(a, b) ∈ [0, 2 ^ q) ^ 2` and every phase `φ < q` produces a `true` bit in
`[W, W + linearPeriodBound q)`. -/
theorem iterPairStep_exists_black_in_window
    {q a b φ : Nat} (hq : 0 < q) (ha : a < 2 ^ q) (hb : b < 2 ^ q)
    (hne : (a, b) ≠ (0, 0)) (hφ : φ < q) (W : Nat) :
    ∃ r, r < linearPeriodBound q ∧ ((iterPairStep q (W + r) (a, b)).2).testBit φ = true := by
  have hlt := iterPairStep_lt hq W (st := (a, b)) ha hb
  have hneW : iterPairStep q W (a, b) ≠ (0, 0) := by
    intro hz
    exact hne ((iterPairStep_eq_zero_iff q W a b).mp hz)
  obtain ⟨r, hr, htrue⟩ := iterPairStep_exists_black_lt_linearPeriodBound hq hlt.1 hlt.2 hneW hφ
  exact ⟨r, hr, by rwa [iterPairStep_add]⟩

/-! ### Section 2: Universal linear-in-`q` bounded-support disagreement deadlines -/

/-- Encoding a `q`-periodic pair `(c, τ)` not both identically white at any phase shift `φ`
produces a nonzero pair in `[0, 2 ^ q) ^ 2`. -/
private theorem enc_pair_ne_zero_of_exists_true
    {q : Nat} (hq : 0 < q) {c τ : Nat → Bool}
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true)) (φ : Nat) :
    (enc c q, enc (fun t => τ (t + φ % q)) q) ≠ (0, 0) := by
  intro hzero
  injection hzero with hc0 hτ0
  rcases hne with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmodlt : t % q < q := Nat.mod_lt t hq
    have hbit : (enc c q).testBit (t % q) = (0 : Nat).testBit (t % q) :=
      congrArg (·.testBit (t % q)) hc0
    rw [testBit_enc, ← periodic_mod hq hc t, ht] at hbit
    simp [hmodlt] at hbit
  · let φ₀ := φ % q
    have hφ₀ : φ₀ < q := Nat.mod_lt φ hq
    let u := (t % q + (q - φ₀)) % q
    have hu : u < q := Nat.mod_lt _ hq
    have hmod_eq : (u + φ₀) % q = t % q := by
      dsimp only [u]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q), ← Nat.add_mod,
        show t % q + (q - φ₀) + φ₀ = t % q + q by omega, Nat.add_mod_right,
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
    have hbit : (enc (fun s => τ (s + φ₀)) q).testBit u = (0 : Nat).testBit u :=
      congrArg (·.testBit u) hτ0
    rw [testBit_enc] at hbit
    have hτu : τ (u + φ₀) = true := by
      rw [periodic_mod hq hτ (u + φ₀), hmod_eq, ← periodic_mod hq hτ t, ht]
    simp [hu, hτu] at hbit

/-- Every length-`M` block `[W, W + M)` of `seedOfSeq c N (fun t => τ (t + φ))` contains at least
one `true` bit whenever `iterPairStep q` satisfies a white-run ceiling `M`. -/
theorem seedOfSeq_exists_black_in_block_of_ceiling
    {q M : Nat} (hq : 0 < q)
    (hceil : ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
      (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) → (a, b) = (0, 0))
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W N : Nat) (hN : W + M ≤ N) :
    ∃ r, r < M ∧ (seedOfSeq c N (fun t => τ (t + φ))).testBit (W + r) = true := by
  let φ₀ := φ % q
  let τφ : Nat → Bool := fun t => τ (t + φ₀)
  have hτφ_per : ∀ t, τφ (t + q) = τφ t := by
    intro t
    dsimp only [τφ]
    rw [show t + q + φ₀ = (t + φ₀) + q by omega, hτ]
  have hτ_shift : ∀ t, τ (t + φ) = τφ t := by
    intro t
    dsimp only [τφ, φ₀]
    rw [periodic_mod hq hτ (t + φ), periodic_mod hq hτ (t + φ % q)]
    congr 1
    rw [Nat.add_mod t φ q, Nat.add_mod t (φ % q) q, Nat.mod_mod_of_dvd _ (Nat.dvd_refl q)]
  have hne_pair : (enc c q, enc τφ q) ≠ (0, 0) :=
    enc_pair_ne_zero_of_exists_true hq hc hτ hne φ
  have hseed_eq : seedOfSeq c N (fun t => τ (t + φ)) = seedOfSeq c N τφ := by
    have hfun : (fun t => τ (t + φ)) = τφ := funext hτ_shift
    rw [hfun]
  apply exists_true_lt_of_not_all_false
  intro hall
  let stW := iterPairStep q W (enc c q, enc τφ q)
  have hltW := iterPairStep_lt hq W (st := (enc c q, enc τφ q)) (enc_lt c q) (enc_lt τφ q)
  have hwhiteW : ∀ r, r < M → ((iterPairStep q r stW).2).testBit 0 = false := by
    intro r hr
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τφ hc hτφ_per (W + r) 0 N hq
      (by omega)
    change ((iterPairStep q (W + r) (enc c q, enc τφ q)).2).testBit 0 =
      (seedOfSeq c N τφ).testBit (W + r) at hconj
    rw [show iterPairStep q r stW = iterPairStep q (W + r) (enc c q, enc τφ q) by
      dsimp only [stW]; rw [iterPairStep_add], hconj, ← hseed_eq]
    exact hall r hr
  have hzW : stW = (0, 0) := hceil stW.1 stW.2 hltW.1 hltW.2 hwhiteW
  exact hne_pair ((iterPairStep_eq_zero_iff q W (enc c q) (enc τφ q)).mp hzW)

/-- Bounded-support disagreement deadline parameterized by any white-run ceiling `M` on
`iterPairStep q`. -/
theorem periodic_target_disagreement_lt_add_of_ceiling
    {q M : Nat} (hq : 0 < q)
    (hceil : ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
      (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) → (a, b) = (0, 0))
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + M ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  let H := W + M
  let p : Nat → Bool := fun t => decide (Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ))
  suffices hex : ∃ t, t < H ∧ p t = true by
    obtain ⟨t, ht, hpt⟩ := hex
    exact ⟨t, ht, of_decide_eq_true hpt⟩
  apply exists_true_lt_of_not_all_false
  intro hall
  have hmatch : ∀ t, t < H → Rule30DrivenLeft.L c s t (-1) = τ (t + φ) := by
    intro t ht
    have hpt := hall t ht
    dsimp only [p] at hpt
    exact Classical.byContradiction fun hne_t => by simp [hne_t] at hpt
  let X := enc (fun i => s (-1 - (i : Int))) W
  have hX : X < 2 ^ W := enc_lt _ W
  have htr_match : ∀ t, t < H → tr c X t = τ (t + φ) := by
    intro t ht
    rw [tr_eq_L_col_m1]
    have hcone := Rule30DrivenLeft.light_cone (c := c) (k := t)
      (fun p _ hp => startOf_enc_eq hs p hp) t (Nat.le_refl t) (-1) (by omega) (by omega)
    rw [hcone]
    exact hmatch t ht
  have hX_lt_H : X < 2 ^ H :=
    Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (Nat.le_add_right W _))
  have hseed : seedOfSeq c H (fun t => τ (t + φ)) = X := by
    have hmod := seedOfSeq_eq_mod c H X (fun t => τ (t + φ)) htr_match
    rw [Nat.mod_eq_of_lt hX_lt_H] at hmod
    exact hmod
  obtain ⟨r, _, hbit⟩ :=
    seedOfSeq_exists_black_in_block_of_ceiling hq hceil c τ hc hτ hne φ W H (Nat.le_refl H)
  rw [hseed] at hbit
  have hfalse : X.testBit (W + r) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hfalse] at hbit
  cases hbit

/-- Natural-number seed bounded-support disagreement deadline parameterized by any white-run
ceiling `M` on `iterPairStep q`. -/
theorem periodic_target_nat_seed_disagreement_lt_add_of_ceiling
    {q M : Nat} (hq : 0 < q)
    (hceil : ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
      (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) → (a, b) = (0, 0))
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W X : Nat) (hX : X < 2 ^ W) :
    ∃ t, t < W + M ∧ tr c X t ≠ τ (t + φ) := by
  have hs : ∀ p : Int, p < -(W : Int) → startOf X p = false := by
    intro p hp
    have hp0 : p < 0 := by omega
    simp only [startOf, ite_eq_left hp0]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_lt_add_of_ceiling hq hceil c τ hc hτ hne φ W (startOf X) hs
  exact ⟨t, ht, by rwa [tr_eq_L_col_m1]⟩

/-- Zero-boundary bounded-support disagreement deadline parameterized by any white-run ceiling `M`
on `iterPairStep q`. -/
theorem periodic_target_zrow_disagreement_lt_add_of_ceiling
    {q M : Nat} (hq : 0 < q)
    (hceil : ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
      (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) → (a, b) = (0, 0))
    (τ : Nat → Bool) (hτ : ∀ t, τ (t + q) = τ t) (hne : ∃ t, τ t = true)
    (φ W : Nat) (L₀ : Nat → Bool) (hL₀ : ∀ i, W < i → L₀ i = false) :
    ∃ t, t < W + M ∧ Rule30ZeroBoundary.zrow L₀ t 1 ≠ τ (t + φ) := by
  let s : Int → Bool := fun p => if p < 0 then L₀ (-p).toNat else false
  have hs : ∀ p : Int, p < -(W : Int) → s p = false := by
    intro p hp
    dsimp only [s]
    rw [ite_eq_left (by omega)]
    exact hL₀ (-p).toNat (by omega)
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_lt_add_of_ceiling hq hceil (fun _ => false) τ
      (fun _ => rfl) hτ (Or.inr hne) φ W s hs
  have hz := L_eq_zrow s t 1 (Nat.le_refl 1)
  rw [show -((1 : Nat) : Int) = -1 by rfl] at hz
  have hcongr : Rule30ZeroBoundary.zrow (fun j => s (-(j : Int))) t 1 =
      Rule30ZeroBoundary.zrow L₀ t 1 := by
    apply zrow_congr
    intro j hj
    dsimp only [s]
    rw [ite_eq_left (by omega), show (- -(j : Int)).toNat = j by omega]
  exact ⟨t, ht, by rwa [hz, hcongr] at hne_t⟩

/-- Universal linear-in-`q` disagreement deadline for every `q`-periodic driver `c` and `q`-periodic
target `τ` not both identically white: for every phase `φ`, every support bound `W`, and every
left-half configuration `s` vanishing below `-W`, column `-1` disagrees with `τ (t + φ)` before
tick `W + linearPeriodBound q`. -/
theorem periodic_target_disagreement_lt_add_linearPeriodBound
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + linearPeriodBound q ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) :=
  periodic_target_disagreement_lt_add_of_ceiling hq
    (fun _ _ ha hb hw => iterPairStep_eq_zero_of_white_run hq ha hb hw)
    c τ hc hτ hne φ W s hs

/-- Clean `W + 2 * q` disagreement deadline for all `0 < q`. -/
theorem periodic_target_disagreement_lt_add_two_mul
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + 2 * q ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_lt_add_linearPeriodBound q hq c τ hc hτ hne φ W s hs
  have hle := linearPeriodBound_le_two_mul hq
  exact ⟨t, by omega, hne_t⟩

/-- Natural-number seed corollary: for every `X < 2 ^ W`, `tr c X` disagrees with `τ (t + φ)`
before tick `W + linearPeriodBound q`. -/
theorem periodic_target_nat_seed_disagreement_lt_add_linearPeriodBound
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W X : Nat) (hX : X < 2 ^ W) :
    ∃ t, t < W + linearPeriodBound q ∧ tr c X t ≠ τ (t + φ) :=
  periodic_target_nat_seed_disagreement_lt_add_of_ceiling hq
    (fun _ _ ha hb hw => iterPairStep_eq_zero_of_white_run hq ha hb hw)
    c τ hc hτ hne φ W X hX

/-- Zero-boundary corollary: for every `q`-periodic target `τ` with at least one black tick and
every `L₀ : Nat → Bool` vanishing beyond column `W`, column `1` of `Rule30ZeroBoundary.zrow L₀`
disagrees with `τ (t + φ)` before tick `W + linearPeriodBound q`. -/
theorem periodic_target_zrow_disagreement_lt_add_linearPeriodBound
    (q : Nat) (hq : 0 < q) (τ : Nat → Bool)
    (hτ : ∀ t, τ (t + q) = τ t) (hne : ∃ t, τ t = true)
    (φ W : Nat) (L₀ : Nat → Bool) (hL₀ : ∀ i, W < i → L₀ i = false) :
    ∃ t, t < W + linearPeriodBound q ∧ Rule30ZeroBoundary.zrow L₀ t 1 ≠ τ (t + φ) :=
  periodic_target_zrow_disagreement_lt_add_of_ceiling hq
    (fun _ _ ha hb hw => iterPairStep_eq_zero_of_white_run hq ha hb hw)
    τ hτ hne φ W L₀ hL₀

/-! ### Section 3: Universal bilinear bounded-Hamming-weight deadlines -/

private theorem popcount_pos_of_ne_zero : ∀ n, n ≠ 0 → 0 < popcount n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [popcount_step hn]
    by_cases hmod : n % 2 = 0
    · have hdiv : n / 2 ≠ 0 := by omega
      have hpos := ih (n / 2) (by omega) hdiv
      omega
    · omega

private theorem popcount_div_two_pow_add_mod : ∀ (k X : Nat),
    popcount X = popcount (X % 2 ^ k) + popcount (X / 2 ^ k)
  | 0, X => by simp [Nat.mod_one, popcount_zero]
  | k + 1, X => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : X / 2 ^ (k + 1) = (X / 2) / 2 ^ k := by
      rw [hpow, Nat.div_div_eq_div_mul]
    have h1 := Nat.div_add_mod X (2 ^ (k + 1))
    have h2 := Nat.div_add_mod (X / 2) (2 ^ k)
    have h3 := Nat.div_add_mod X 2
    have hmod : X % 2 ^ (k + 1) = 2 * ((X / 2) % 2 ^ k) + X % 2 := by
      have hmul : 2 ^ (k + 1) * (X / 2 ^ (k + 1)) = 2 * (2 ^ k * ((X / 2) / 2 ^ k)) := by
        rw [hdiv, hpow, Nat.mul_assoc]
      omega
    rw [hdiv, hmod, popcount_two_mul_add _ _ (Nat.mod_lt X (by decide)),
      popcount_eq_mod_add_div X, popcount_div_two_pow_add_mod k (X / 2)]
    omega

/-- Block-wise Hamming-weight growth of reconstructed periodic inverse seeds parameterized by any
white-run ceiling `M` on `iterPairStep q`. -/
theorem popcount_seedOfSeq_ge_blocks_of_ceiling
    {q M : Nat} (hq : 0 < q)
    (hceil : ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
      (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) → (a, b) = (0, 0))
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ : Nat) :
    ∀ m : Nat, m ≤ popcount (seedOfSeq c (M * m) (fun t => τ (t + φ)))
  | 0 => Nat.zero_le _
  | m + 1 => by
    let W := M * m
    have hmul : M * (m + 1) = W + M := Nat.mul_succ M m
    rw [hmul]
    let X := seedOfSeq c (W + M) (fun t => τ (t + φ))
    have hsplit := popcount_div_two_pow_add_mod W X
    have hpre : X % 2 ^ W = seedOfSeq c W (fun t => τ (t + φ)) :=
      seedOfSeq_prefix_consistent c W M (fun t => τ (t + φ))
    obtain ⟨r, _, hbit⟩ :=
      seedOfSeq_exists_black_in_block_of_ceiling hq hceil c τ hc hτ hne φ W (W + M) (Nat.le_refl _)
    have hdiv_bit : (X / 2 ^ W).testBit r = true := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      exact hbit
    have hdiv_ne : X / 2 ^ W ≠ 0 := by
      intro hz
      rw [hz] at hdiv_bit
      simp at hdiv_bit
    have hdiv_pos : 0 < popcount (X / 2 ^ W) := popcount_pos_of_ne_zero _ hdiv_ne
    have hih : m ≤ popcount (seedOfSeq c W (fun t => τ (t + φ))) :=
      popcount_seedOfSeq_ge_blocks_of_ceiling hq hceil c τ hc hτ hne φ m
    rw [hpre] at hsplit
    change m + 1 ≤ popcount X
    omega

/-- Arbitrary-support bounded-Hamming-weight disagreement deadline parameterized by any white-run
ceiling `M` on `iterPairStep q`. -/
theorem periodic_target_disagreement_of_left_weight_le_of_ceiling
    {q M : Nat} (hq : 0 < q)
    (hceil : ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
      (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) → (a, b) = (0, 0))
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ B : Nat) (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < M * (B + 1) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  let H := M * (B + 1)
  let p : Nat → Bool := fun t => decide (Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ))
  suffices hex : ∃ t, t < H ∧ p t = true by
    obtain ⟨t, ht, hpt⟩ := hex
    exact ⟨t, ht, of_decide_eq_true hpt⟩
  apply exists_true_lt_of_not_all_false
  intro hall
  have hmatch : ∀ t, t < H → Rule30DrivenLeft.L c s t (-1) = τ (t + φ) := by
    intro t ht
    have hpt := hall t ht
    dsimp only [p] at hpt
    exact Classical.byContradiction fun hne_t => by simp [hne_t] at hpt
  let X := enc (fun i => s (-1 - (i : Int))) H
  have htr_match : ∀ t, t < H → tr c X t = τ (t + φ) := by
    intro t ht
    rw [← L_col_m1_eq_tr_enc c s ht]
    exact hmatch t ht
  have hseed : seedOfSeq c H (fun t => τ (t + φ)) = X := by
    have hmod := seedOfSeq_eq_mod c H X (fun t => τ (t + φ)) htr_match
    rw [Nat.mod_eq_of_lt (enc_lt _ H)] at hmod
    exact hmod
  have hge := popcount_seedOfSeq_ge_blocks_of_ceiling hq hceil c τ hc hτ hne φ (B + 1)
  have hle : popcount X ≤ B := popcount_enc_le hs H
  rw [hseed] at hge
  omega

/-- Block-wise Hamming-weight growth of reconstructed periodic inverse seeds: every block of
`linearPeriodBound q` bits adds at least `1` to `popcount`. -/
theorem popcount_seedOfSeq_ge_blocks
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ : Nat) :
    ∀ m : Nat, m ≤ popcount (seedOfSeq c (linearPeriodBound q * m) (fun t => τ (t + φ))) :=
  popcount_seedOfSeq_ge_blocks_of_ceiling hq
    (fun _ _ ha hb hw => iterPairStep_eq_zero_of_white_run hq ha hb hw) c τ hc hτ hne φ

/-- Universal bilinear bounded-Hamming-weight disagreement deadline: for every `0 < q`,
`q`-periodic `(c, τ)` not both white, every phase `φ`, every weight budget `B`, and every
left-half configuration `s` with `HasAtMostBlack B s` (of arbitrarily wide support), column `-1`
disagrees with `τ (t + φ)` before tick `linearPeriodBound q * (B + 1)`. -/
theorem periodic_target_disagreement_of_left_weight_le_linear
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ B : Nat) (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < linearPeriodBound q * (B + 1) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) :=
  periodic_target_disagreement_of_left_weight_le_of_ceiling hq
    (fun _ _ ha hb hw => iterPairStep_eq_zero_of_white_run hq ha hb hw)
    c τ hc hτ hne φ B s hs

/-- Clean `2 * q * (B + 1)` bounded-Hamming-weight disagreement deadline for all `0 < q`. -/
theorem periodic_target_disagreement_of_left_weight_le_two_mul
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ B : Nat) (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < 2 * q * (B + 1) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_of_left_weight_le_linear q hq c τ hc hτ hne φ B s hs
  have hmul : linearPeriodBound q * (B + 1) ≤ 2 * q * (B + 1) :=
    Nat.mul_le_mul_right (B + 1) (linearPeriodBound_le_two_mul hq)
  exact ⟨t, Nat.lt_of_lt_of_le ht hmul, hne_t⟩

/-- Natural-number seed corollary: every seed `X : Nat` with `popcount X ≤ B` (of arbitrary bit
length) disagrees with `τ (t + φ)` before tick `linearPeriodBound q * (B + 1)`. -/
theorem periodic_target_nat_seed_disagreement_of_popcount_le_linear
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ B X : Nat) (hX : popcount X ≤ B) :
    ∃ t, t < linearPeriodBound q * (B + 1) ∧ tr c X t ≠ τ (t + φ) := by
  let H := linearPeriodBound q * (B + 1)
  let p : Nat → Bool := fun t => decide (tr c X t ≠ τ (t + φ))
  suffices hex : ∃ t, t < H ∧ p t = true by
    obtain ⟨t, ht, hpt⟩ := hex
    exact ⟨t, ht, of_decide_eq_true hpt⟩
  apply exists_true_lt_of_not_all_false
  intro hall
  have hmatch : ∀ t, t < H → tr c X t = τ (t + φ) := by
    intro t ht
    have hpt := hall t ht
    dsimp only [p] at hpt
    exact Classical.byContradiction fun hne_t => by simp [hne_t] at hpt
  have hseed := seedOfSeq_eq_mod c H X (fun t => τ (t + φ)) hmatch
  have hge := popcount_seedOfSeq_ge_blocks q hq c τ hc hτ hne φ (B + 1)
  have hsplit := popcount_div_two_pow_add_mod H X
  rw [hseed] at hge
  omega

private theorem nodup_map_sub_one :
    ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, 1 ≤ x) → (l.map (· - 1)).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hge => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_sub_one as hnd' (fun x hx => hge x (List.mem_cons_of_mem a hx))⟩
    intro hmem
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
    have ha1 := hge a List.mem_cons_self
    have hb1 := hge b (List.mem_cons_of_mem a hb)
    have hab : b = a := by omega
    subst hab
    exact hna hb

/-- Zero-boundary corollary: every row `L₀ : Nat → Bool` with at most `B` black cells on positive
columns `i ≥ 1` (of arbitrary support width) disagrees with `τ (t + φ)` at column `1` before tick
`linearPeriodBound q * (B + 1)`. -/
theorem periodic_target_zrow_disagreement_of_row_weight_le_linear
    (q : Nat) (hq : 0 < q) (τ : Nat → Bool)
    (hτ : ∀ t, τ (t + q) = τ t) (hne : ∃ t, τ t = true)
    (φ B : Nat) (L₀ : Nat → Bool)
    (hL₀ : ∃ pts : List Nat, pts.Nodup ∧ pts.length ≤ B ∧
      ∀ i, 1 ≤ i → L₀ i = true → i ∈ pts) :
    ∃ t, t < linearPeriodBound q * (B + 1) ∧ Rule30ZeroBoundary.zrow L₀ t 1 ≠ τ (t + φ) := by
  obtain ⟨pts, hnd, hlen, hpts⟩ := hL₀
  let s : Int → Bool := fun p => if p < 0 then L₀ (-p).toNat else false
  let posPts := pts.filter (fun i => decide (1 ≤ i))
  have hpos_nd : posPts.Nodup := hnd.filter _
  have hpos_ge : ∀ x ∈ posPts, 1 ≤ x := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hs : HasAtMostBlack B s := by
    refine ⟨posPts.map (· - 1), nodup_map_sub_one posPts hpos_nd hpos_ge, ?_, ?_⟩
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) hlen
    · intro k hk
      dsimp only [s] at hk
      rw [ite_eq_left (by omega : (-1 - (k : Int)) < 0),
        show (-(-1 - (k : Int))).toNat = k + 1 by omega] at hk
      have hmem : k + 1 ∈ posPts :=
        List.mem_filter.mpr ⟨hpts (k + 1) (by omega) hk, decide_eq_true (by omega)⟩
      exact List.mem_map.mpr ⟨k + 1, hmem, by omega⟩
  obtain ⟨t, ht, hne_t⟩ :=
    periodic_target_disagreement_of_left_weight_le_linear q hq (fun _ => false) τ
      (fun _ => rfl) hτ (Or.inr hne) φ B s hs
  have hz := L_eq_zrow s t 1 (Nat.le_refl 1)
  rw [show -((1 : Nat) : Int) = -1 by rfl] at hz
  have hcongr : Rule30ZeroBoundary.zrow (fun j => s (-(j : Int))) t 1 =
      Rule30ZeroBoundary.zrow L₀ t 1 := by
    apply zrow_congr
    intro j hj
    dsimp only [s]
    rw [ite_eq_left (by omega), show (- -(j : Int)).toNat = j by omega]
  exact ⟨t, ht, by rwa [hz, hcongr] at hne_t⟩

/-! ### Section 4: All-`q` linear lower bound and exact sharpness at `q = 1, 2, 3, 4` -/

/-- Period-`q` pulse driver that is black at ticks `t ≡ q - 1 (mod q)` and white otherwise. -/
def pulseDriver (q t : Nat) : Bool :=
  decide (t % q = q - 1)

/-- All-`q` linear lower bound: for every `0 < q`, `pulseDriver q` with all-white target and
all-white left start (`W = 0`) agrees on column `-1` for all `t < q` and first disagrees at
`t = q`. -/
theorem exists_periodic_driver_disagreement_at_q (q : Nat) (hq : 0 < q) :
    (∀ t, pulseDriver q (t + q) = pulseDriver q t) ∧
    (∃ t, pulseDriver q t = true) ∧
    (∀ t, t < q → Rule30DrivenLeft.L (pulseDriver q) (fun _ => false) t (-1) = false) ∧
    Rule30DrivenLeft.L (pulseDriver q) (fun _ => false) q (-1) = true := by
  have hper : ∀ t, pulseDriver q (t + q) = pulseDriver q t := by
    intro t
    simp [pulseDriver, Nat.add_mod_right]
  have hne : ∃ t, pulseDriver q t = true :=
    ⟨q - 1, by simp [pulseDriver, Nat.mod_eq_of_lt (by omega : q - 1 < q)]⟩
  have hrow : ∀ t, t < q → ∀ p : Int, p < 0 →
      Rule30DrivenLeft.L (pulseDriver q) (fun _ => false) t p = false := by
    intro t
    induction t with
    | zero =>
      intro _ p hp
      rw [Rule30DrivenLeft.L_zero hp]
    | succ t ih =>
      intro ht p hp
      rw [Rule30DrivenLeft.L_succ hp, ih (by omega) (p - 1) (by omega), ih (by omega) p hp]
      by_cases hp1 : p + 1 < 0
      · rw [ih (by omega) (p + 1) hp1]; rfl
      · have heq0 : p + 1 = 0 := by omega
        rw [heq0, Rule30DrivenLeft.L_col0]
        have hfalse : pulseDriver q t = false := by
          simp only [pulseDriver, decide_eq_false_iff_not]
          rw [Nat.mod_eq_of_lt (by omega : t < q)]
          omega
        rw [hfalse]; rfl
  refine ⟨hper, hne, fun t ht => hrow t ht (-1) (by omega), ?_⟩
  rw [show Rule30DrivenLeft.L (pulseDriver q) (fun _ => false) q (-1) =
      Rule30DrivenLeft.L (pulseDriver q) (fun _ => false) ((q - 1) + 1) (-1) by congr 1; omega]
  rw [Rule30DrivenLeft.L_succ (by omega : (-1 : Int) < 0),
    hrow (q - 1) (by omega) (-1 - 1) (by omega),
    hrow (q - 1) (by omega) (-1) (by omega),
    show (-1 : Int) + 1 = 0 by omega, Rule30DrivenLeft.L_col0]
  have htrue : pulseDriver q (q - 1) = true := by
    simp [pulseDriver, Nat.mod_eq_of_lt (by omega : q - 1 < q)]
  rw [htrue]; rfl

private theorem iterPairStep_mul_cycle {q L : Nat} {st : Nat × Nat}
    (hcyc : iterPairStep q L st = st) :
    ∀ m, iterPairStep q (m * L) st = st
  | 0 => by simp [iterPairStep]
  | m + 1 => by
    rw [Nat.succ_mul, iterPairStep_add, iterPairStep_mul_cycle hcyc m, hcyc]

/-- Encoding the `q`-periodic bit-stream `fun t => x.testBit (t % q)` recovers `x` whenever
`x < 2 ^ q`. -/
theorem enc_testBit_mod {q x : Nat} (hx : x < 2 ^ q) :
    enc (fun t => x.testBit (t % q)) q = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_enc]
  by_cases hj : j < q
  · simp [hj, Nat.mod_eq_of_lt hj]
  · simp [hj, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : q ≤ j)))]

/-- Every nonzero pair `(a, b) ∈ [0, 2 ^ q) ^ 2` has at least one `true` bit in its `q`-periodic
driver/target bit-streams. -/
theorem exists_testBit_mod_true_of_ne_zero {q a b : Nat}
    (ha : a < 2 ^ q) (hb : b < 2 ^ q) (hne : (a, b) ≠ (0, 0)) :
    (∃ t, a.testBit (t % q) = true) ∨ (∃ t, b.testBit (t % q) = true) := by
  by_cases h1 : a = 0
  · right
    have h2 : b ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
    have hex : ∃ j, j < q ∧ b.testBit j = true := by
      apply exists_true_lt_of_not_all_false
      intro hall
      apply h2
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < q
      · simpa using hall j hj
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : q ≤ j)))]
        simp
    obtain ⟨j, hj, hbit⟩ := hex
    exact ⟨j, by simp [Nat.mod_eq_of_lt hj, hbit]⟩
  · left
    have hex : ∃ j, j < q ∧ a.testBit j = true := by
      apply exists_true_lt_of_not_all_false
      intro hall
      apply h1
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < q
      · simpa using hall j hj
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : q ≤ j)))]
        simp
    obtain ⟨j, hj, hbit⟩ := hex
    exact ⟨j, by simp [Nat.mod_eq_of_lt hj, hbit]⟩

private theorem exists_all_W_tight_of_cycle
    {q L z a b : Nat} (hq : 0 < q) (hL : 0 < L)
    (ha : a < 2 ^ q) (hb : b < 2 ^ q) (hne : (a, b) ≠ (0, 0))
    (hcyc : iterPairStep q L (a, b) = (a, b))
    (hzero : ∀ j, j < z → ((iterPairStep q j (a, b)).2).testBit 0 = false)
    (hone : ((iterPairStep q z (a, b)).2).testBit 0 = true)
    (W : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + q) = c t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ p : Int, p < -(W : Int) → s p = false) ∧
      (∀ t, t < W + z → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (W + z) (-1) ≠ τ (W + z) := by
  let shift := (L - W % L) % L
  let st₀ := iterPairStep q shift (a, b)
  have hst₀_lt := iterPairStep_lt hq shift (st := (a, b)) ha hb
  have hmul_eq : shift + W = ((shift + W) / L) * L := by
    have hrem : (shift + W) % L = 0 := by
      dsimp only [shift]
      have hWmod : W % L < L := Nat.mod_lt W hL
      have hWle : W % L ≤ W := Nat.mod_le W L
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl L), ← Nat.add_mod,
        show L - W % L + W = L + (W - W % L) by omega]
      have hdiv : L ∣ (W - W % L) := by
        refine ⟨W / L, ?_⟩
        have hdm := Nat.div_add_mod W L
        omega
      obtain ⟨k, hk⟩ := hdiv
      rw [hk, show L + L * k = L * (k + 1) by rw [Nat.mul_succ]; omega,
        Nat.mul_mod_right]
    have hdm := Nat.div_add_mod (shift + W) L
    rw [hrem, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm.symm
  have hreach : iterPairStep q W st₀ = (a, b) := by
    dsimp only [st₀]
    rw [← iterPairStep_add, hmul_eq, iterPairStep_mul_cycle hcyc]
  have hst₀_ne : st₀ ≠ (0, 0) := by
    intro hz
    rw [hz] at hreach
    exact hne (((iterPairStep_eq_zero_iff q W 0 0).mpr rfl).symm.trans hreach).symm
  let c : Nat → Bool := fun t => st₀.1.testBit (t % q)
  let τ : Nat → Bool := fun t => st₀.2.testBit (t % q)
  have hc_per : ∀ t, c (t + q) = c t := fun t => by simp [c, Nat.add_mod_right]
  have hτ_per : ∀ t, τ (t + q) = τ t := fun t => by simp [τ, Nat.add_mod_right]
  have henc_c : enc c q = st₀.1 := enc_testBit_mod hst₀_lt.1
  have henc_τ : enc τ q = st₀.2 := enc_testBit_mod hst₀_lt.2
  have hne_ct : (∃ t, c t = true) ∨ (∃ t, τ t = true) :=
    exists_testBit_mod_true_of_ne_zero hst₀_lt.1 hst₀_lt.2 hst₀_ne
  let sW := seedOfSeq c W τ
  let s := startOf sW
  have hs : ∀ p : Int, p < -(W : Int) → s p = false := by
    intro p hp
    have hp0 : p < 0 := by omega
    simp only [s, startOf, ite_eq_left hp0]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (seedOfSeq_lt c W τ) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hzero_seed : ∀ j, j < z → (seedOfSeq c (W + (z + 1)) τ).testBit (W + j) = false := by
    intro j hj
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per
      (W + j) 0 (W + (z + 1)) hq (by omega)
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ, iterPairStep_add, hreach]
    exact hzero j hj
  have hone_seed : (seedOfSeq c (W + (z + 1)) τ).testBit (W + z) = true := by
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per
      (W + z) 0 (W + (z + 1)) hq (by omega)
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ, iterPairStep_add, hreach]
    exact hone
  obtain ⟨hmatch, hflip⟩ :=
    seedOfSeq_first_disagreement c W (z + 1) z τ (Nat.lt_succ_self z) hzero_seed hone_seed
  refine ⟨c, τ, s, hc_per, hτ_per, hne_ct, hs, ?_, ?_⟩
  · intro t ht
    rw [← tr_eq_L_col_m1]
    exact hmatch t ht
  · rw [← tr_eq_L_col_m1, hflip]
    cases τ (W + z) <;> decide

private theorem exists_all_B_weight_tight_of_cycle
    {q L a b : Nat} (hq : 0 < q) (hL : 0 < L)
    (ha : a < 2 ^ q) (hb : b < 2 ^ q) (hne : (a, b) ≠ (0, 0))
    (hcyc : iterPairStep q L (a, b) = (a, b))
    (hzero : ∀ j, j < L - 1 → ((iterPairStep q j (a, b)).2).testBit 0 = false)
    (hone : ((iterPairStep q (L - 1) (a, b)).2).testBit 0 = true)
    (B : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + q) = c t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      HasAtMostBlack B s ∧
      (∀ t, t < L * (B + 1) - 1 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (L * (B + 1) - 1) (-1) ≠ τ (L * (B + 1) - 1) := by
  let c : Nat → Bool := fun t => a.testBit (t % q)
  let τ : Nat → Bool := fun t => b.testBit (t % q)
  have hc_per : ∀ t, c (t + q) = c t := fun t => by simp [c, Nat.add_mod_right]
  have hτ_per : ∀ t, τ (t + q) = τ t := fun t => by simp [τ, Nat.add_mod_right]
  have henc_c : enc c q = a := enc_testBit_mod ha
  have henc_τ : enc τ q = b := enc_testBit_mod hb
  have hne_ct : (∃ t, c t = true) ∨ (∃ t, τ t = true) :=
    exists_testBit_mod_true_of_ne_zero ha hb hne
  let W := L * B
  let sW := seedOfSeq c W τ
  let s := startOf sW
  have hstep_mod : ∀ k, iterPairStep q k (a, b) = iterPairStep q (k % L) (a, b) := by
    intro k
    have hdm : k = (k / L) * L + k % L := by
      have h := Nat.div_add_mod k L
      rw [Nat.mul_comm] at h
      exact h.symm
    conv => lhs; rw [hdm]
    rw [iterPairStep_add, iterPairStep_mul_cycle hcyc]
  have hpts_nd : ((List.range B).map (fun m => m * L + (L - 1))).Nodup := by
    have hinj : ∀ m₁ m₂ : Nat, m₁ * L + (L - 1) = m₂ * L + (L - 1) → m₁ = m₂ := by
      intro m₁ m₂ heq
      have hmul : m₁ * L = m₂ * L := by omega
      exact Nat.eq_of_mul_eq_mul_right hL hmul
    have hmap : ∀ (l : List Nat), l.Nodup → (l.map (fun m => m * L + (L - 1))).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs⟩
        intro hmem
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hmem
        exact hx (hinj y x hyx ▸ hy)
    exact hmap _ List.nodup_range
  have hs_wt : HasAtMostBlack B s := by
    refine ⟨(List.range B).map (fun m => m * L + (L - 1)), hpts_nd, by simp, ?_⟩
    intro k hk
    dsimp only [s, startOf] at hk
    rw [ite_eq_left (by omega : (-1 - (k : Int)) < 0),
      show (-1 - (-1 - (k : Int))).toNat = k by omega] at hk
    have hkW : k < W := by
      by_cases hlt : k < W
      · exact hlt
      · have hfalse := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (seedOfSeq_lt c W τ) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : W ≤ k)))
        rw [hfalse] at hk
        cases hk
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per k 0 W hq hkW
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ, hstep_mod k] at hk
    have hrem_eq : k % L = L - 1 := by
      have hrem_lt : k % L < L := Nat.mod_lt k hL
      by_cases hlt : k % L < L - 1
      · rw [hzero (k % L) hlt] at hk; cases hk
      · omega
    have hdiv_lt : k / L < B := by
      have hdm := Nat.div_add_mod k L
      have hlt_mul : L * (k / L) < L * B := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    refine List.mem_map.mpr ⟨k / L, List.mem_range.mpr hdiv_lt, ?_⟩
    have hdm := Nat.div_add_mod k L
    rw [Nat.mul_comm] at hdm
    omega
  have hzero_seed : ∀ j, j < L - 1 → (seedOfSeq c (W + L) τ).testBit (W + j) = false := by
    intro j hj
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per
      (W + j) 0 (W + L) hq (by omega)
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ, iterPairStep_add,
      show W = B * L by exact Nat.mul_comm L B, iterPairStep_mul_cycle hcyc]
    exact hzero j hj
  have hone_seed : (seedOfSeq c (W + L) τ).testBit (W + (L - 1)) = true := by
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per
      (W + (L - 1)) 0 (W + L) hq (by omega)
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ, iterPairStep_add,
      show W = B * L by exact Nat.mul_comm L B, iterPairStep_mul_cycle hcyc]
    exact hone
  obtain ⟨hmatch, hflip⟩ :=
    seedOfSeq_first_disagreement c W L (L - 1) τ (by omega) hzero_seed hone_seed
  have htarget : W + (L - 1) = L * (B + 1) - 1 := by
    rw [Nat.mul_succ]
    omega
  rw [htarget] at hmatch hflip
  refine ⟨c, τ, s, hc_per, hτ_per, hne_ct, hs_wt, ?_, ?_⟩
  · intro t ht
    rw [← tr_eq_L_col_m1]
    exact hmatch t ht
  · rw [← tr_eq_L_col_m1, hflip]
    cases τ (L * (B + 1) - 1) <;> decide

/-- Exact sharpness at `q = 1` for every support bound `W : Nat`:
`W + linearPeriodBound 1 - 1 = W + 1` is attained via the 2-cycle `(1, 0) ↔ (0, 1)`. -/
theorem tightness_q1_all_W (W : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + 1) = c t) ∧
      (∀ t, τ (t + 1) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ p : Int, p < -(W : Int) → s p = false) ∧
      (∀ t, t < W + 1 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (W + 1) (-1) ≠ τ (W + 1) :=
  exists_all_W_tight_of_cycle (q := 1) (L := 2) (z := 1) (a := 1) (b := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rfl) rfl W

private theorem perStep_two_image_eq_zero_of_two_white {a b : Nat}
    (ha : a < 4) (hb : b < 4)
    (h0 : ((perStep 2 (a, b)).2).testBit 0 = false)
    (h1 : ((perStep 2 (perStep 2 (a, b))).2).testBit 0 = false) :
    perStep 2 (a, b) = (0, 0) := by
  match a, b with
  | 0, 0 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp [perStep, rotR] at h0 h1
  | _ + 4, _ | _, _ + 4 => omega

/-- Garden-of-Eden sharpening at `q = 2` for every `W ≥ 1`: the three states `(1, 2)`, `(2, 0)`,
`(3, 2)` of `perStep 2` with white-run length `2` have no preimage under `perStep 2`, so every
`2`-periodic `(c, τ)` not both white and every `s` vanishing below `-W` (`W ≥ 1`) disagree before
tick `W + 2` (i.e., by tick `W + 1`). -/
theorem periodic_target_disagreement_q2_of_pos_W
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + 2) = c t) (hτ : ∀ t, τ (t + 2) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (hW : 1 ≤ W)
    (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + 2 ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) := by
  let H := W + 2
  let p : Nat → Bool := fun t => decide (Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ))
  suffices hex : ∃ t, t < H ∧ p t = true by
    obtain ⟨t, ht, hpt⟩ := hex
    exact ⟨t, ht, of_decide_eq_true hpt⟩
  apply exists_true_lt_of_not_all_false
  intro hall
  have hmatch : ∀ t, t < H → Rule30DrivenLeft.L c s t (-1) = τ (t + φ) := by
    intro t ht
    have hpt := hall t ht
    dsimp only [p] at hpt
    exact Classical.byContradiction fun hne_t => by simp [hne_t] at hpt
  let φ₀ := φ % 2
  let τφ : Nat → Bool := fun t => τ (t + φ₀)
  have hτφ_per : ∀ t, τφ (t + 2) = τφ t := by
    intro t
    dsimp only [τφ]
    rw [show t + 2 + φ₀ = (t + φ₀) + 2 by omega, hτ]
  have hτ_shift : ∀ t, τ (t + φ) = τφ t := by
    intro t
    dsimp only [τφ, φ₀]
    rw [periodic_mod (by decide : 0 < 2) hτ (t + φ),
      periodic_mod (by decide : 0 < 2) hτ (t + φ % 2)]
    congr 1
    rw [Nat.add_mod t φ 2, Nat.add_mod t (φ % 2) 2, Nat.mod_mod_of_dvd _ (Nat.dvd_refl 2)]
  let X := enc (fun i => s (-1 - (i : Int))) W
  have hX : X < 2 ^ W := enc_lt _ W
  have htr_match : ∀ t, t < H → tr c X t = τφ t := by
    intro t ht
    rw [tr_eq_L_col_m1]
    have hcone := Rule30DrivenLeft.light_cone (c := c) (k := t)
      (fun p _ hp => startOf_enc_eq hs p hp) t (Nat.le_refl t) (-1) (by omega) (by omega)
    rw [hcone, ← hτ_shift]
    exact hmatch t ht
  have hX_lt_H : X < 2 ^ H :=
    Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : W ≤ H))
  have hseed : seedOfSeq c H τφ = X := by
    have hmod := seedOfSeq_eq_mod c H X τφ htr_match
    rw [Nat.mod_eq_of_lt hX_lt_H] at hmod
    exact hmod
  have hbitW : ((iterPairStep 2 W (enc c 2, enc τφ 2)).2).testBit 0 = false := by
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq 2 (by decide) c τφ hc hτφ_per
      W 0 H (by decide) (by omega)
    change ((iterPairStep 2 W (enc c 2, enc τφ 2)).2).testBit 0 = (seedOfSeq c H τφ).testBit W at hconj
    rw [hconj, hseed]
    exact Nat.testBit_lt_two_pow hX
  have hbitW1 : ((iterPairStep 2 (W + 1) (enc c 2, enc τφ 2)).2).testBit 0 = false := by
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq 2 (by decide) c τφ hc hτφ_per
      (W + 1) 0 H (by decide) (by omega)
    change ((iterPairStep 2 (W + 1) (enc c 2, enc τφ 2)).2).testBit 0 =
      (seedOfSeq c H τφ).testBit (W + 1) at hconj
    rw [hconj, hseed]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : W ≤ W + 1)))
  let stPrev := iterPairStep 2 (W - 1) (enc c 2, enc τφ 2)
  have hprev_lt := iterPairStep_lt (by decide : 0 < 2) (W - 1) (st := (enc c 2, enc τφ 2))
    (enc_lt c 2) (enc_lt τφ 2)
  have hstepW : iterPairStep 2 W (enc c 2, enc τφ 2) = perStep 2 (stPrev.1, stPrev.2) := by
    have hWeq : W = (W - 1) + 1 := by omega
    conv => lhs; rw [hWeq]
    rw [iterPairStep_succ]
  have hstepW1 : iterPairStep 2 (W + 1) (enc c 2, enc τφ 2) =
      perStep 2 (perStep 2 (stPrev.1, stPrev.2)) := by
    rw [iterPairStep_succ, hstepW]
  rw [hstepW] at hbitW
  rw [hstepW1] at hbitW1
  have hzeroW : iterPairStep 2 W (enc c 2, enc τφ 2) = (0, 0) := by
    rw [hstepW]
    exact perStep_two_image_eq_zero_of_two_white hprev_lt.1 hprev_lt.2 hbitW hbitW1
  exact enc_pair_ne_zero_of_exists_true (by decide : 0 < 2) hc hτ hne φ
    ((iterPairStep_eq_zero_iff 2 W (enc c 2) (enc τφ 2)).mp hzeroW)

/-- Exact sharpness at `q = 2` for every support bound `W : Nat`:
`W + 1` is attained via the unique nonzero 2-cycle `(3, 0) ↔ (0, 3)` of `perStep 2`, matching
`periodic_target_disagreement_q2_of_pos_W` for all `W ≥ 1`. -/
theorem tightness_q2_all_W (W : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + 2) = c t) ∧
      (∀ t, τ (t + 2) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ p : Int, p < -(W : Int) → s p = false) ∧
      (∀ t, t < W + 1 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (W + 1) (-1) ≠ τ (W + 1) :=
  exists_all_W_tight_of_cycle (q := 2) (L := 2) (z := 1) (a := 3) (b := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rfl) rfl W

/-- Exact sharpness at `q = 3` for every support bound `W : Nat`:
`W + linearPeriodBound 3 - 1 = W + 4` is attained via the 12-cycle of `(3, 6)`. -/
theorem tightness_q3_all_W (W : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + 3) = c t) ∧
      (∀ t, τ (t + 3) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ p : Int, p < -(W : Int) → s p = false) ∧
      (∀ t, t < W + 4 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (W + 4) (-1) ≠ τ (W + 4) :=
  exists_all_W_tight_of_cycle (q := 3) (L := 12) (z := 4) (a := 3) (b := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun j hj => by
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | _ + 4 => omega)
    rfl W

/-- Exact sharpness at `q = 4` for every support bound `W : Nat`:
`W + linearPeriodBound 4 - 1 = W + 6` is attained via the 7-cycle of `(11, 6)`. -/
theorem tightness_q4_all_W (W : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + 4) = c t) ∧
      (∀ t, τ (t + 4) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ p : Int, p < -(W : Int) → s p = false) ∧
      (∀ t, t < W + 6 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (W + 6) (-1) ≠ τ (W + 6) :=
  exists_all_W_tight_of_cycle (q := 4) (L := 7) (z := 6) (a := 11) (b := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun j hj => by
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | _ + 6 => omega)
    rfl W

/-- Exact sharpness of the bilinear bounded-weight bound at `q = 1` for every `B : Nat`:
`linearPeriodBound 1 * (B + 1) - 1 = 2 * (B + 1) - 1` is attained via the 2-cycle `(1, 0) ↔ (0, 1)`. -/
theorem weight_tightness_q1_all_B (B : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + 1) = c t) ∧
      (∀ t, τ (t + 1) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      HasAtMostBlack B s ∧
      (∀ t, t < 2 * (B + 1) - 1 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (2 * (B + 1) - 1) (-1) ≠ τ (2 * (B + 1) - 1) :=
  exists_all_B_weight_tight_of_cycle (q := 1) (L := 2) (a := 1) (b := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rfl) rfl B

/-- Exact sharpness of the bilinear bounded-weight bound at `q = 4` for every `B : Nat`:
`linearPeriodBound 4 * (B + 1) - 1 = 7 * (B + 1) - 1` is attained via the 7-cycle of `(11, 6)`. -/
theorem weight_tightness_q4_all_B (B : Nat) :
    ∃ (c τ : Nat → Bool) (s : Int → Bool),
      (∀ t, c (t + 4) = c t) ∧
      (∀ t, τ (t + 4) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      HasAtMostBlack B s ∧
      (∀ t, t < 7 * (B + 1) - 1 → Rule30DrivenLeft.L c s t (-1) = τ t) ∧
      Rule30DrivenLeft.L c s (7 * (B + 1) - 1) (-1) ≠ τ (7 * (B + 1) - 1) :=
  exists_all_B_weight_tight_of_cycle (q := 4) (L := 7) (a := 11) (b := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun j hj => by
      match j with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | 5 => rfl
      | _ + 6 => omega)
    rfl B

end Rule30SidewaysLinearPeriodBounds
end Ruliology.CellularAutomata
