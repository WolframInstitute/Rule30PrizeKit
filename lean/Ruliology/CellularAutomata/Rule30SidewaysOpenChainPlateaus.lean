module

public import Ruliology.CellularAutomata.Rule30SidewaysLinearPeriodBounds

/-!
# Rule 30: open-chain reduction, top-quotient lifting, and sub-`2q` period plateaus

Builds on `Rule30SidewaysLinearPeriodBounds` to formalize the structural mechanisms governing
longest nonzero open-chain white runs `maxZ(q)` on the `q`-bit sideways pair automaton
`Rule30SidewaysPairCeilings.iterPairStep q` beyond `q = 4`. Meet-in-the-middle enumeration through
`q = 22` gives `[1, 2, 4, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28]`
(computed, not proved in this module), which attains `q + 5` for each `q ∈ [10, 18]` and `q + 6`
for each `q ∈ [19, 22]` (computed, not proved in this module). This module proves:
`OpenWhiteCeiling 5 8` and `OpenWhiteCeiling q (2 * q - 2)` for every `q ≥ 5`;
`OpenWhiteCeiling 14 20` and `OpenWhiteCeiling q (2 * q - 8)` for every `q ≥ 14`;
`¬ OpenWhiteCeiling q (q + 5)` for every `q ≥ 10`; `¬ OpenWhiteCeiling q (q + 6)` for every
`q ≥ 19`; and exact `OpenWhiteCeiling 14 20 ∧ ¬ OpenWhiteCeiling 14 19` at `q = 14`.

1. `q`-independent open-chain reduction and universal surplus monotonicity (`∀ q ≥ 1`):
   * `openPairStep (p : Nat × Nat) := (p.2, (p.2 >>> 1) ^^^ (p.2 ||| p.1))` and `iterOpenPairStep`.
   * `perStep_eq_openPairStep_of_even`, `iterPairStep_eq_iterOpenPairStep_of_white_window`,
     `iterOpenPairStep_eq_iterPairStep_of_white_window`, and `openWhiteCeiling_iff_iterPairStep`:
     while bit `0` of `.2` stays `false`, `perStep q` has no wrap-around bit and coincides with
     `openPairStep`, so the periodic ceiling is equivalent to `OpenWhiteCeiling q M`.
   * `openPairStep_eq_zero_iff` and `iterOpenPairStep_eq_zero_iff`: backward `(0, 0)` rigidity on
     all of `Nat × Nat`, derived from `perStep_eq_openPairStep_of_even` and
     `Rule30SidewaysLinearPeriodBounds.perStep_eq_zero_iff`.
   * `openPairStep_shiftLeft_one`, `iterOpenPairStep_shiftLeft_white_run`,
     `openWhiteCeiling_of_succ`, and `openWhiteCeiling_of_add`: shifting any pair left by `k` bits
     delays its first black bit `0` by `k` steps, so the surplus `maxZ(q) - q` is monotonically
     non-decreasing in `q`.
2. Autonomous top-`s` quotient and universal sub-`2q` lift:
   * `openPairStep_shiftRight` and `iterOpenPairStep_shiftRight`: right shift `>>> s` commutes
     with `openPairStep` and `iterOpenPairStep` with no side conditions.
   * `openWhiteCeiling_lift`: for every `s ≤ q`, any base ceiling `OpenWhiteCeiling s M` lifts
     via triangular phase erosion, right-shift equivariance, backward `(0, 0)` rigidity, and
     `Rule30SidewaysLinearPeriodBounds.iterPairStep_eq_zero_of_white_run` to
     `OpenWhiteCeiling q (2 * (q - s) + M)`.
3. Triangular-cone layer checker, `q = 5` and `q = 14` kernel checks, and universal deadline bridge:
   * `checkOpenChainCeiling` evolves bit columns top-down from bit `q - 1` to bit `0`, pruning at
     every layer against the triangular zero cone `[j + 1, L - j]` and deduplicating column states
     of nonzero prefixes via `List.insert`; `openWhiteCeiling_of_checkOpenChainCeiling` proves
     soundness for all `q, L : Nat`.
   * Two `decide +kernel` checks (`openWhiteCeiling_five_eight` at `(5, 8)` and
     `openWhiteCeiling_fourteen_twenty` at `(14, 20)`) lift via `openWhiteCeiling_lift` to
     `OpenWhiteCeiling q (2 * q - 2)` for every `q ≥ 5` (`openWhiteCeiling_ge_five`) and
     `OpenWhiteCeiling q (2 * q - 8)` for every `q ≥ 14` (`openWhiteCeiling_ge_fourteen`).
   * Five general `OpenWhiteCeiling` deadline bridge theorems
     (`periodic_target_disagreement_lt_add_of_openWhiteCeiling` through
     `periodic_target_disagreement_of_left_weight_le_of_openWhiteCeiling`, factored through
     `Rule30SidewaysLinearPeriodBounds`), plus one concrete instantiation
     `periodic_target_disagreement_lt_add_sub_eight` (`t < W + (2 * q - 8)` for every `q ≥ 14`).
4. General open-witness lower-bound lift, plateau lower bounds, and sharpness at `q = 14`:
   * `exists_periodic_driver_disagreement_of_open_witness`: any nonzero pair at period `q₀` with an
     open-chain white run of length `L` yields `(q₀ + k)`-periodic `(c, τ)` agreeing on `t < L + k`
     and first disagreeing at `t = L + k` for every `k : Nat`.
   * Left-shifting `(9, 838)` (`16` open-chain step/bit `rfl` checks at `q = 10`) yields
     `¬ OpenWhiteCeiling q (q + 5)` and an explicit `q`-periodic witness agreeing on `t < q + 5`
     and first disagreeing at `t = q + 5` for every `q ≥ 10` (`not_openWhiteCeiling_add_five`,
     `exists_periodic_driver_disagreement_at_add_five`), establishing exact sharpness at `q = 14`
     (`openWhiteCeiling_fourteen_sharp`: `OpenWhiteCeiling 14 20 ∧ ¬ OpenWhiteCeiling 14 19`).
   * Left-shifting `(263177, 219974)` (`26` open-chain step/bit `rfl` checks at `q = 19`) yields
     `¬ OpenWhiteCeiling q (q + 6)` and first disagreement at `t = q + 6` for every `q ≥ 19`
     (`not_openWhiteCeiling_add_six`, `exists_periodic_driver_disagreement_at_add_six`).

No link to `fits3`, `GapOK`, or a right half; aperiodic gate streams are not addressed. Core Lean
only; only `openWhiteCeiling_five_eight` and `openWhiteCeiling_fourteen_twenty` use
`decide +kernel`. `Q01`, `Q01Gap`, `Left001`, `Left011`, and the Rule 30 Prize problems remain
open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysOpenChainPlateaus

open Rule30PeriodTwoLadder Rule30DrivenLeftWeightEscape
open Rule30Popcount (popcount)
open Rule30PeriodTwoQuintupleExclusions (rotR perStep)
open Rule30SidewaysPairCeilings (iterPairStep iterPairStep_succ
  iterPairStep_snd_testBit_eq_seedOfSeq)
open Rule30SidewaysLinearPeriodBounds (linearPeriodBound perStep_eq_zero_iff
  iterPairStep_eq_zero_of_white_run
  periodic_target_disagreement_lt_add_of_ceiling
  periodic_target_nat_seed_disagreement_lt_add_of_ceiling
  periodic_target_zrow_disagreement_lt_add_of_ceiling
  popcount_seedOfSeq_ge_blocks_of_ceiling
  periodic_target_disagreement_of_left_weight_le_of_ceiling
  enc_testBit_mod exists_testBit_mod_true_of_ne_zero)

/-! ### Section 1: `q`-independent open-chain reduction and universal surplus monotonicity -/

/-- `q`-independent open-chain pair step (the non-wrapping limit of `perStep q` when bit `0` of
the second coordinate is `false`). -/
def openPairStep (p : Nat × Nat) : Nat × Nat :=
  (p.2, (p.2 >>> 1) ^^^ (p.2 ||| p.1))

/-- Tail-recursive `r`-step iterate of `openPairStep`. -/
def iterOpenPairStep : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | r + 1, p => iterOpenPairStep r (openPairStep p)

/-- One-step unfolding of `iterOpenPairStep` on the outer step. -/
theorem iterOpenPairStep_succ :
    ∀ (r : Nat) (p : Nat × Nat), iterOpenPairStep (r + 1) p = openPairStep (iterOpenPairStep r p)
  | 0, _ => rfl
  | r + 1, p => iterOpenPairStep_succ r (openPairStep p)

/-- Semigroup addition law for `iterOpenPairStep`. -/
theorem iterOpenPairStep_add :
    ∀ (m n : Nat) (p : Nat × Nat),
      iterOpenPairStep (m + n) p = iterOpenPairStep n (iterOpenPairStep m p)
  | 0, _, _ => by simp [iterOpenPairStep]
  | m + 1, n, p => by
    rw [Nat.succ_add, iterOpenPairStep, iterOpenPairStep, iterOpenPairStep_add m n (openPairStep p)]

/-- `openPairStep` preserves the `q`-bit bound `[0, 2 ^ q) ^ 2`. -/
theorem openPairStep_lt_two_pow {q : Nat} {p : Nat × Nat}
    (h1 : p.1 < 2 ^ q) (h2 : p.2 < 2 ^ q) :
    (openPairStep p).1 < 2 ^ q ∧ (openPairStep p).2 < 2 ^ q := by
  refine ⟨h2, ?_⟩
  have hshift : p.2 >>> 1 < 2 ^ q := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  exact Nat.xor_lt_two_pow hshift (Nat.or_lt_two_pow h2 h1)

/-- Every iterate `iterOpenPairStep r` preserves the `q`-bit bound `[0, 2 ^ q) ^ 2`. -/
theorem iterOpenPairStep_lt_two_pow {q : Nat} :
    ∀ (r : Nat) {p : Nat × Nat}, p.1 < 2 ^ q → p.2 < 2 ^ q →
      (iterOpenPairStep r p).1 < 2 ^ q ∧ (iterOpenPairStep r p).2 < 2 ^ q
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | r + 1, p, h1, h2 => by
    obtain ⟨h1', h2'⟩ := openPairStep_lt_two_pow h1 h2
    exact iterOpenPairStep_lt_two_pow r h1' h2'

/-- Whenever bit `0` of `p.2` is `false`, `perStep q p` has no wrap-around bit and coincides
identically with `openPairStep p`. -/
theorem perStep_eq_openPairStep_of_even (q : Nat) {p : Nat × Nat} (h0 : p.2.testBit 0 = false) :
    perStep q p = openPairStep p := by
  unfold perStep openPairStep rotR
  simp [h0]

/-- Backward `(0, 0)` rigidity for `openPairStep` on all of `Nat × Nat`, derived from
`perStep_eq_openPairStep_of_even` and `Rule30SidewaysLinearPeriodBounds.perStep_eq_zero_iff`. -/
theorem openPairStep_eq_zero_iff (p : Nat × Nat) :
    openPairStep p = (0, 0) ↔ p = (0, 0) := by
  constructor
  · intro h
    have hb : p.2 = 0 := congrArg Prod.fst h
    have hb0 : p.2.testBit 0 = false := by rw [hb]; rfl
    rw [← perStep_eq_openPairStep_of_even 1 hb0] at h
    exact (perStep_eq_zero_iff 1 p.1 p.2).mp h
  · intro h
    rw [h]
    rfl

/-- Backward `(0, 0)` rigidity for every iterate `iterOpenPairStep n` on all of `Nat × Nat`. -/
theorem iterOpenPairStep_eq_zero_iff :
    ∀ (n : Nat) (p : Nat × Nat), iterOpenPairStep n p = (0, 0) ↔ p = (0, 0)
  | 0, _ => Iff.rfl
  | n + 1, p =>
    (iterOpenPairStep_eq_zero_iff n (openPairStep p)).trans (openPairStep_eq_zero_iff p)

/-- Along any white window of `iterPairStep q`, the periodic orbit agrees identically with
`iterOpenPairStep`. -/
theorem iterPairStep_eq_iterOpenPairStep_of_white_window (q L : Nat) (p : Nat × Nat)
    (hwhite : ∀ j, j < L → ((iterPairStep q j p).2).testBit 0 = false) :
    ∀ r, r ≤ L → iterPairStep q r p = iterOpenPairStep r p
  | 0, _ => rfl
  | r + 1, hr => by
    rw [iterPairStep_succ, iterOpenPairStep_succ,
      perStep_eq_openPairStep_of_even q (hwhite r (by omega)),
      iterPairStep_eq_iterOpenPairStep_of_white_window q L p hwhite r (by omega)]

/-- Conversely, along any white window of `iterOpenPairStep`, the open-chain orbit agrees
identically with `iterPairStep q` for every period `q`. -/
theorem iterOpenPairStep_eq_iterPairStep_of_white_window (q L : Nat) (p : Nat × Nat)
    (hwhite : ∀ j, j < L → ((iterOpenPairStep j p).2).testBit 0 = false) :
    ∀ r, r ≤ L → iterOpenPairStep r p = iterPairStep q r p
  | 0, _ => rfl
  | r + 1, hr => by
    rw [iterOpenPairStep_succ, iterPairStep_succ,
      ← iterOpenPairStep_eq_iterPairStep_of_white_window q L p hwhite r (by omega),
      perStep_eq_openPairStep_of_even q (hwhite r (by omega))]

/-- `OpenWhiteCeiling q M` asserts that every pair `(a, b) ∈ [0, 2 ^ q) ^ 2` whose open-chain
second coordinate stays even for all `r < M` must be `(0, 0)`. -/
def OpenWhiteCeiling (q M : Nat) : Prop :=
  ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
    (∀ r, r < M → ((iterOpenPairStep r (a, b)).2).testBit 0 = false) →
    (a, b) = (0, 0)

/-- Exact equivalence between `OpenWhiteCeiling q M` and the corresponding white-run ceiling on the
periodic pair automaton `iterPairStep q`. -/
theorem openWhiteCeiling_iff_iterPairStep (q M : Nat) :
    OpenWhiteCeiling q M ↔
      ∀ a b : Nat, a < 2 ^ q → b < 2 ^ q →
        (∀ r, r < M → ((iterPairStep q r (a, b)).2).testBit 0 = false) →
        (a, b) = (0, 0) := by
  constructor
  · intro hceil a b ha hb hwhite
    apply hceil a b ha hb
    intro r hr
    rw [← iterPairStep_eq_iterOpenPairStep_of_white_window q M (a, b) hwhite r (by omega)]
    exact hwhite r hr
  · intro hceil a b ha hb hwhite
    apply hceil a b ha hb
    intro r hr
    rw [← iterOpenPairStep_eq_iterPairStep_of_white_window q M (a, b) hwhite r (by omega)]
    exact hwhite r hr

/-- Left-shifting both coordinates by `1` bit exposes `p.2.testBit 0` at bit `0` of the next
open-chain state. -/
theorem openPairStep_shiftLeft_one_testBit_zero (p : Nat × Nat) :
    ((openPairStep (p.1 <<< 1, p.2 <<< 1)).2).testBit 0 = p.2.testBit 0 := by
  unfold openPairStep
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  simp

/-- When `p.2.testBit 0 = false`, `openPairStep` commutes identically with shifting left by `1`. -/
theorem openPairStep_shiftLeft_one {p : Nat × Nat} (h0 : p.2.testBit 0 = false) :
    openPairStep (p.1 <<< 1, p.2 <<< 1) = ((openPairStep p).1 <<< 1, (openPairStep p).2 <<< 1) := by
  apply Prod.ext
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    cases j with
    | zero =>
      rw [openPairStep_shiftLeft_one_testBit_zero, h0]
      simp
    | succ j =>
      unfold openPairStep
      simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      have hge : 1 ≤ j + 1 := by omega
      simp [hge, show 1 + (j + 1) - 1 = 1 + j by omega, show j + 1 - 1 = j by omega]

private theorem iterOpenPairStep_shiftLeft_one_of_white (L : Nat) (p : Nat × Nat)
    (hwhite : ∀ j, j < L → ((iterOpenPairStep j p).2).testBit 0 = false) :
    ∀ r, r ≤ L →
      iterOpenPairStep r (p.1 <<< 1, p.2 <<< 1) =
        ((iterOpenPairStep r p).1 <<< 1, (iterOpenPairStep r p).2 <<< 1)
  | 0, _ => rfl
  | r + 1, hr => by
    rw [iterOpenPairStep_succ, iterOpenPairStep_succ,
      iterOpenPairStep_shiftLeft_one_of_white L p hwhite r (by omega),
      openPairStep_shiftLeft_one (hwhite r (by omega))]

/-- Left-shift packet theorem: shifting any pair `(u, v)` left by `k` bits shifts its exact
first-black step from `L` to `L + k`. -/
theorem iterOpenPairStep_shiftLeft_white_run :
    ∀ (k L : Nat) (p : Nat × Nat),
      (∀ r, r < L → ((iterOpenPairStep r p).2).testBit 0 = false) →
      ((iterOpenPairStep L p).2).testBit 0 = true →
      (∀ r, r < L + k → ((iterOpenPairStep r (p.1 <<< k, p.2 <<< k)).2).testBit 0 = false) ∧
      ((iterOpenPairStep (L + k) (p.1 <<< k, p.2 <<< k)).2).testBit 0 = true
  | 0, L, p, hwhite, hblack => ⟨hwhite, hblack⟩
  | k + 1, L, p, hwhite, hblack => by
    obtain ⟨hwk, hbk⟩ := iterOpenPairStep_shiftLeft_white_run k L p hwhite hblack
    let pk := (p.1 <<< k, p.2 <<< k)
    have hshift : (p.1 <<< (k + 1), p.2 <<< (k + 1)) = (pk.1 <<< 1, pk.2 <<< 1) := by
      apply Prod.ext <;> simp [pk, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_assoc]
    rw [hshift, show L + (k + 1) = (L + k) + 1 by omega]
    constructor
    · intro r hr
      rw [iterOpenPairStep_shiftLeft_one_of_white (L + k) pk hwk r (by omega)]
      simp
    · rw [iterOpenPairStep_succ,
        iterOpenPairStep_shiftLeft_one_of_white (L + k) pk hwk (L + k) (Nat.le_refl _),
        openPairStep_shiftLeft_one_testBit_zero]
      exact hbk

/-- One-step universal surplus monotonicity: any ceiling at `(q + 1, M + 1)` implies the shifted
ceiling at `(q, M)`. -/
theorem openWhiteCeiling_of_succ {q M : Nat} (h : OpenWhiteCeiling (q + 1) (M + 1)) :
    OpenWhiteCeiling q M := by
  intro a b ha hb hwhite
  have ha1 : a <<< 1 < 2 ^ (q + 1) := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    omega
  have hb1 : b <<< 1 < 2 ^ (q + 1) := by
    rw [Nat.shiftLeft_eq, Nat.pow_succ]
    omega
  have hwhite1 : ∀ r, r < M + 1 → ((iterOpenPairStep r (a <<< 1, b <<< 1)).2).testBit 0 = false := by
    intro r hr
    rw [iterOpenPairStep_shiftLeft_one_of_white M (a, b) hwhite r (by omega)]
    simp
  have hz := h (a <<< 1) (b <<< 1) ha1 hb1 hwhite1
  injection hz with ha0 hb0
  have ha' : a = 0 := by rw [Nat.shiftLeft_eq] at ha0; omega
  have hb' : b = 0 := by rw [Nat.shiftLeft_eq] at hb0; omega
  exact Prod.ext ha' hb'

/-- Multi-step universal surplus monotonicity: `maxZ(q) - q` is monotonically non-decreasing in `q`
for all `q : Nat`. -/
theorem openWhiteCeiling_of_add {q M : Nat} :
    ∀ k, OpenWhiteCeiling (q + k) (M + k) → OpenWhiteCeiling q M
  | 0, h => h
  | k + 1, h => openWhiteCeiling_of_add k (openWhiteCeiling_of_succ h)

/-! ### Section 2: Autonomous top-`s` quotient and universal sub-`2q` lift -/

/-- Right shift commutes identically with `openPairStep` for every shift `s : Nat` and pair `p`,
with no upper-bound side conditions. -/
theorem openPairStep_shiftRight (s : Nat) (p : Nat × Nat) :
    openPairStep (p.1 >>> s, p.2 >>> s) =
      ((openPairStep p).1 >>> s, (openPairStep p).2 >>> s) := by
  apply Prod.ext
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    unfold openPairStep
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
    rw [show s + (1 + j) = 1 + (s + j) by omega]

/-- Right shift commutes identically with every iterate `iterOpenPairStep r`. -/
theorem iterOpenPairStep_shiftRight (s : Nat) :
    ∀ (r : Nat) (p : Nat × Nat),
      iterOpenPairStep r (p.1 >>> s, p.2 >>> s) =
        ((iterOpenPairStep r p).1 >>> s, (iterOpenPairStep r p).2 >>> s)
  | 0, _ => rfl
  | r + 1, p => by
    rw [iterOpenPairStep_succ, iterOpenPairStep_succ,
      iterOpenPairStep_shiftRight s r p, openPairStep_shiftRight s]

/-- Sequence view of `iterOpenPairStep`: `openSeq a b 0 = a` and
`openSeq a b (r + 1) = (iterOpenPairStep r (a, b)).2`. -/
def openSeq (a b : Nat) : Nat → Nat
  | 0 => a
  | r + 1 => (iterOpenPairStep r (a, b)).2

/-- Pair-state view of `openSeq`: `iterOpenPairStep r (a, b) = (openSeq a b r, openSeq a b (r + 1))`. -/
theorem iterOpenPairStep_eq_openSeq (a b : Nat) :
    ∀ r, iterOpenPairStep r (a, b) = (openSeq a b r, openSeq a b (r + 1))
  | 0 => rfl
  | r + 1 => by
    rw [iterOpenPairStep_succ]
    apply Prod.ext
    · rw [iterOpenPairStep_eq_openSeq a b r]; rfl
    · change (openPairStep (iterOpenPairStep r (a, b))).2 = (iterOpenPairStep (r + 1) (a, b)).2
      rw [iterOpenPairStep_succ]

/-- Second-order open-chain recurrence for `openSeq`. -/
theorem openSeq_step (a b r : Nat) :
    openSeq a b (r + 2) = (openSeq a b (r + 1) >>> 1) ^^^ (openSeq a b (r + 1) ||| openSeq a b r) := by
  have h := congrArg Prod.snd (iterOpenPairStep_eq_openSeq a b (r + 1))
  rw [iterOpenPairStep_succ, iterOpenPairStep_eq_openSeq a b r] at h
  exact h.symm

/-- Open-chain triangular phase erosion: if bit `0` of `openSeq a b k` is `false` for all
`1 ≤ k ≤ L`, then bit `j` of `openSeq a b k` is `false` throughout the triangular cone
`j + 1 ≤ k ≤ L - j`. -/
theorem openSeq_triangular_erosion {a b L : Nat}
    (hwhite : ∀ r, r < L → ((iterOpenPairStep r (a, b)).2).testBit 0 = false) :
    ∀ j k, j + 1 ≤ k → k ≤ L - j → (openSeq a b k).testBit j = false
  | 0, k, hk1, hk2 => by
    have hkpos : k = (k - 1) + 1 := by omega
    rw [hkpos]
    exact hwhite (k - 1) (by omega)
  | j + 1, k, hk1, hk2 => by
    have hstep := openSeq_step a b (k - 1)
    have h1 : (k - 1) + 1 = k := by omega
    have h2 : (k - 1) + 2 = k + 1 := by omega
    rw [h1, h2] at hstep
    have hbit := congrArg (·.testBit j) hstep
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
      show 1 + j = j + 1 by omega] at hbit
    have hkp1 := openSeq_triangular_erosion hwhite j (k + 1) (by omega) (by omega)
    have hk0 := openSeq_triangular_erosion hwhite j k (by omega) (by omega)
    have hkm1 := openSeq_triangular_erosion hwhite j (k - 1) (by omega) (by omega)
    rw [hkp1, hk0, hkm1] at hbit
    simpa using hbit.symm

/-- Universal sub-`2q` top-quotient lift: any open-chain ceiling `OpenWhiteCeiling s M` lifts
unconditionally to `OpenWhiteCeiling q (2 * (q - s) + M)` for every `q ≥ s`. -/
theorem openWhiteCeiling_lift {s M q : Nat} (hsq : s ≤ q) (hceil : OpenWhiteCeiling s M) :
    OpenWhiteCeiling q (2 * (q - s) + M) := by
  let d := q - s
  by_cases hd0 : d = 0
  · have hqs : q = s := by omega
    subst hqs
    simpa [d] using hceil
  · have hd : 0 < d := by omega
    intro a b ha hb hwhite
    have htri := openSeq_triangular_erosion hwhite
    have hd_lt := iterOpenPairStep_lt_two_pow d (p := (a, b)) ha hb
    have hq_eq : q = d + s := by omega
    have ha'_lt : (iterOpenPairStep d (a, b)).1 >>> d < 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow]
      have hmul : 2 ^ q = 2 ^ d * 2 ^ s := by rw [hq_eq, Nat.pow_add]
      have h1 := hd_lt.1
      rw [hmul] at h1
      exact Nat.div_lt_of_lt_mul h1
    have hb'_lt : (iterOpenPairStep d (a, b)).2 >>> d < 2 ^ s := by
      rw [Nat.shiftRight_eq_div_pow]
      have hmul : 2 ^ q = 2 ^ d * 2 ^ s := by rw [hq_eq, Nat.pow_add]
      have h2 := hd_lt.2
      rw [hmul] at h2
      exact Nat.div_lt_of_lt_mul h2
    have htop_white : ∀ m, m < M →
        ((iterOpenPairStep m ((iterOpenPairStep d (a, b)).1 >>> d,
          (iterOpenPairStep d (a, b)).2 >>> d)).2).testBit 0 = false := by
      intro m hm
      rw [iterOpenPairStep_shiftRight d m (iterOpenPairStep d (a, b)),
        ← iterOpenPairStep_add d m (a, b), Nat.testBit_shiftRight, Nat.add_zero]
      change (openSeq a b (d + m + 1)).testBit d = false
      exact htri d (d + m + 1) (by omega) (by omega)
    have htop_zero_at_d :
        ((iterOpenPairStep d (a, b)).1 >>> d, (iterOpenPairStep d (a, b)).2 >>> d) = (0, 0) :=
      hceil _ _ ha'_lt hb'_lt htop_white
    rw [← iterOpenPairStep_shiftRight d d (a, b)] at htop_zero_at_d
    have htop_zero : (a >>> d, b >>> d) = (0, 0) :=
      (iterOpenPairStep_eq_zero_iff d (a >>> d, b >>> d)).mp htop_zero_at_d
    injection htop_zero with ha_shr hb_shr
    have ha_d : a < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow] at ha_shr
      have hdiv := Nat.div_add_mod a (2 ^ d)
      have hmod := Nat.mod_lt a (Nat.two_pow_pos d)
      rw [ha_shr, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    have hb_d : b < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow] at hb_shr
      have hdiv := Nat.div_add_mod b (2 ^ d)
      have hmod := Nat.mod_lt b (Nat.two_pow_pos d)
      rw [hb_shr, Nat.mul_zero, Nat.zero_add] at hdiv
      omega
    have hlin_le : linearPeriodBound d ≤ 2 * d + M := by
      unfold linearPeriodBound
      split <;> omega
    have hwhite_d : ∀ r, r < linearPeriodBound d →
        ((iterPairStep d r (a, b)).2).testBit 0 = false := by
      intro r hr
      have hw : ∀ j, j < linearPeriodBound d →
          ((iterOpenPairStep j (a, b)).2).testBit 0 = false :=
        fun j hj => hwhite j (by omega)
      rw [← iterOpenPairStep_eq_iterPairStep_of_white_window d (linearPeriodBound d) (a, b)
        hw r (by omega)]
      exact hw r hr
    exact iterPairStep_eq_zero_of_white_run hd ha_d hb_d hwhite_d

/-! ### Section 3: Triangular-cone layer checker, `q = 5` and `q = 14` checks, and deadline bridge -/

/-- Kernel-friendly column evolution using `div`, `mod`, `add`, and `mul`. Maintains
`aboveRem = aboveShift / 2 ^ (k - 2)` and `bitPow = 2 ^ (k - 1)`, checking the triangular zero
cone `[loZero, hiZero]` at each step `k`. -/
def evolveColLoop (loZero hiZero : Nat) :
    Nat → Nat → Nat → Nat → Bool → Bool → Nat → Option Nat
  | _, 0, _, _, _, _, acc => some acc
  | k, r + 1, aboveRem, bitPow, gPrev2, gPrev1, acc =>
    let gk := xor (aboveRem % 2 == 1) (gPrev1 || gPrev2)
    if loZero ≤ k && k ≤ hiZero && gk then none
    else
      let acc' := if gk then acc + bitPow else acc
      evolveColLoop loZero hiZero (k + 1) r (aboveRem / 2) (bitPow * 2) gPrev1 gk acc'

/-- Evolves column `j` from shifted parent column `aboveShift` (encoding bits `1 .. maxK - 1` of
column `j + 1`) and initial bits `(b0, b1)`, returning `some` shifted bits `1 .. maxK` of column
`j` iff the triangular zero cone `[loZero, hiZero]` holds. -/
def evolveColShift (aboveShift loZero hiZero maxK : Nat) (b0 b1 : Bool) : Option Nat :=
  if loZero ≤ 1 && 1 ≤ hiZero && b1 then none
  else if maxK = 0 then some 0
  else
    let initAcc := if b1 then 1 else 0
    if maxK = 1 then some initAcc
    else evolveColLoop loZero hiZero 2 (maxK - 1) aboveShift 2 b0 b1 initAcc

/-- Inserts the evolved column for one `(b0, b1)` branch into the deduplicated accumulator list
using core `List.insert` when the triangular zero cone holds. -/
def pushBranch (aboveShift loZero hiZero maxK : Nat) (b0 b1 : Bool) (acc : List Nat) : List Nat :=
  match evolveColShift aboveShift loZero hiZero maxK b0 b1 with
  | none => acc
  | some col => acc.insert col

/-- Propagates all four `(b0, b1)` branches for each column state of a nonzero prefix in the
previous layer. -/
def stepLayerList (loZero hiZero maxK : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | col :: rest, acc =>
    let acc1 := pushBranch col loZero hiZero maxK false false acc
    let acc2 := pushBranch col loZero hiZero maxK false true acc1
    let acc3 := pushBranch col loZero hiZero maxK true false acc2
    let acc4 := pushBranch col loZero hiZero maxK true true acc3
    stepLayerList loZero hiZero maxK rest acc4

/-- Top-down deduplicated propagation of column states of nonzero prefixes from layer `rem - 1`
down to `0`. The unique all-zero prefix state `aboveShift = 0` seeds its three nonzero branches
`(false, true)`, `(true, false)`, and `(true, true)` at every layer `j`. -/
def runOpenChainLayers (L : Nat) : Nat → List Nat → List Nat
  | 0, nzStates => nzStates
  | j + 1, nzStates =>
    let loZero := j + 1
    let hiZero := L - j
    let maxK := L - j
    let acc0 := stepLayerList loZero hiZero maxK nzStates []
    let acc1 := pushBranch 0 loZero hiZero maxK false true acc0
    let acc2 := pushBranch 0 loZero hiZero maxK true false acc1
    let acc3 := pushBranch 0 loZero hiZero maxK true true acc2
    runOpenChainLayers L j acc3

/-- Executable triangular-cone open-chain ceiling checker for `(q, L)`. -/
def checkOpenChainCeiling (q L : Nat) : Bool :=
  (runOpenChainLayers L q []).isEmpty

private def colShiftEnc (a b j M : Nat) : Nat :=
  enc (fun i => (openSeq a b (i + 1)).testBit j) M

private theorem evolveColLoop_sound {a b j loZero hiZero maxK : Nat}
    (hcone : ∀ k, loZero ≤ k → k ≤ hiZero → (openSeq a b k).testBit j = false) :
    ∀ (rem k : Nat), 2 ≤ k → k + rem = maxK + 1 →
      evolveColLoop loZero hiZero k rem
        (colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2))
        (2 ^ (k - 1))
        ((openSeq a b (k - 2)).testBit j)
        ((openSeq a b (k - 1)).testBit j)
        (colShiftEnc a b j (k - 1)) =
      some (colShiftEnc a b j maxK)
  | 0, k, hk2, hsum => by
    have hk : k - 1 = maxK := by omega
    rw [evolveColLoop, hk]
  | rem + 1, k, hk2, hsum => by
    unfold evolveColLoop
    have hk_le : k ≤ maxK := by omega
    have hbit_above :
        ((colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2)) % 2 == 1) =
        (openSeq a b (k - 1)).testBit (j + 1) := by
      have htb : (colShiftEnc a b (j + 1) (maxK - 1)).testBit (k - 2) =
          decide ((colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2)) % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      have hbeq : ((colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2)) % 2 == 1) =
          (colShiftEnc a b (j + 1) (maxK - 1)).testBit (k - 2) := by
        rw [htb]
        cases h : (colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2)) % 2 == 1 <;> simp_all
      rw [hbeq, colShiftEnc, testBit_enc]
      have hlt : k - 2 < maxK - 1 := by omega
      simp [hlt, show k - 2 + 1 = k - 1 by omega]
    have hgk_eq :
        xor ((colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2)) % 2 == 1)
          ((openSeq a b (k - 1)).testBit j || (openSeq a b (k - 2)).testBit j) =
        (openSeq a b k).testBit j := by
      rw [hbit_above]
      have hstep := openSeq_step a b (k - 2)
      rw [show (k - 2) + 1 = k - 1 by omega, show (k - 2) + 2 = k by omega] at hstep
      have hbit := congrArg (·.testBit j) hstep
      simpa [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
        show 1 + j = j + 1 by omega] using hbit.symm
    have hnot_prune :
        (decide (loZero ≤ k) && decide (k ≤ hiZero) && (openSeq a b k).testBit j) = false := by
      by_cases h1 : loZero ≤ k
      · by_cases h2 : k ≤ hiZero
        · simp [h1, h2, hcone k h1 h2]
        · simp [h1, h2]
      · simp [h1]
    have hdiv_step :
        (colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k - 2)) / 2 =
        colShiftEnc a b (j + 1) (maxK - 1) / 2 ^ (k + 1 - 2) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2; omega
    have hpow_step : 2 ^ (k - 1) * 2 = 2 ^ (k + 1 - 1) := by
      rw [← Nat.pow_succ]
      congr 1; omega
    have hacc_step :
        (if (openSeq a b k).testBit j then colShiftEnc a b j (k - 1) + 2 ^ (k - 1)
          else colShiftEnc a b j (k - 1)) =
        colShiftEnc a b j (k + 1 - 1) := by
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1, colShiftEnc, colShiftEnc, enc, show (k - 1) + 1 = k by omega]
      cases (openSeq a b k).testBit j <;> simp [Nat.add_comm]
    dsimp only
    rw [hgk_eq, hnot_prune]
    simp only [Bool.false_eq_true, ↓reduceIte, hdiv_step, hpow_step, hacc_step]
    have hprev2 : k + 1 - 2 = k - 1 := by omega
    have hprev1 : k + 1 - 1 = k := by omega
    have ih := evolveColLoop_sound (maxK := maxK) hcone rem (k + 1) (by omega) (by omega)
    simpa [hprev2, hprev1] using ih

private theorem evolveColShift_sound {a b j loZero hiZero maxK : Nat}
    (hcone : ∀ k, loZero ≤ k → k ≤ hiZero → (openSeq a b k).testBit j = false) :
    evolveColShift (colShiftEnc a b (j + 1) (maxK - 1)) loZero hiZero maxK
      ((openSeq a b 0).testBit j) ((openSeq a b 1).testBit j) =
    some (colShiftEnc a b j maxK) := by
  unfold evolveColShift
  have hnot1 : (decide (loZero ≤ 1) && decide (1 ≤ hiZero) && (openSeq a b 1).testBit j) = false := by
    by_cases h1 : loZero ≤ 1
    · by_cases h2 : 1 ≤ hiZero
      · simp [h1, h2, hcone 1 h1 h2]
      · simp [h1, h2]
    · simp [h1]
  rw [hnot1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hm0 : maxK = 0
  · subst hm0; rfl
  · simp only [hm0, ↓reduceIte]
    have hinit : (if (openSeq a b 1).testBit j = true then 1 else 0) = colShiftEnc a b j 1 := by
      unfold colShiftEnc
      cases h : (openSeq a b 1).testBit j <;> simp [enc, h]
    by_cases hm1 : maxK = 1
    · subst hm1
      simp only [↓reduceIte, hinit]
    · simp only [hm1, ↓reduceIte, hinit]
      have hloop := evolveColLoop_sound (maxK := maxK) hcone (maxK - 1) 2 (Nat.le_refl 2) (by omega)
      simpa using hloop

private theorem mem_pushBranch_of_mem {above lo hi maxK : Nat} {b0 b1 : Bool}
    {acc : List Nat} {y : Nat} (hy : y ∈ acc) :
    y ∈ pushBranch above lo hi maxK b0 b1 acc := by
  unfold pushBranch
  cases evolveColShift above lo hi maxK b0 b1 with
  | none => exact hy
  | some col => exact List.mem_insert_of_mem hy

private theorem mem_pushBranch_self {above lo hi maxK col : Nat} {b0 b1 : Bool} {acc : List Nat}
    (heq : evolveColShift above lo hi maxK b0 b1 = some col) :
    col ∈ pushBranch above lo hi maxK b0 b1 acc := by
  unfold pushBranch
  rw [heq]
  exact List.mem_insert_self

private theorem mem_stepLayerList_of_mem_acc {lo hi maxK : Nat} :
    ∀ (xs acc : List Nat) {y : Nat}, y ∈ acc → y ∈ stepLayerList lo hi maxK xs acc
  | [], _, _, hy => hy
  | _ :: rest, _, _, hy =>
    mem_stepLayerList_of_mem_acc rest _
      (mem_pushBranch_of_mem (mem_pushBranch_of_mem (mem_pushBranch_of_mem
        (mem_pushBranch_of_mem hy))))

private theorem mem_stepLayerList_of_mem {lo hi maxK above col : Nat} {b0 b1 : Bool} :
    ∀ (xs acc : List Nat), above ∈ xs →
      evolveColShift above lo hi maxK b0 b1 = some col →
      col ∈ stepLayerList lo hi maxK xs acc
  | [], _, hmem, _ => by simp at hmem
  | x :: rest, acc, hmem, heq => by
    unfold stepLayerList
    rcases List.mem_cons.mp hmem with rfl | hrest
    · apply mem_stepLayerList_of_mem_acc rest
      cases b0 <;> cases b1
      · exact mem_pushBranch_of_mem (mem_pushBranch_of_mem (mem_pushBranch_of_mem
          (mem_pushBranch_self heq)))
      · exact mem_pushBranch_of_mem (mem_pushBranch_of_mem (mem_pushBranch_self heq))
      · exact mem_pushBranch_of_mem (mem_pushBranch_self heq)
      · exact mem_pushBranch_self heq
    · exact mem_stepLayerList_of_mem rest _ hrest heq

private def HasNonzeroAbove (a b rem : Nat) : Prop :=
  ∃ m, rem ≤ m ∧ (a.testBit m = true ∨ b.testBit m = true)

private theorem runOpenChainLayers_sound {a b L : Nat}
    (htri : ∀ j k, j + 1 ≤ k → k ≤ L - j → (openSeq a b k).testBit j = false) :
    ∀ (rem : Nat) (nzStates : List Nat),
      (HasNonzeroAbove a b rem → colShiftEnc a b rem (L - rem) ∈ nzStates) →
      HasNonzeroAbove a b 0 →
      ∃ col, col ∈ runOpenChainLayers L rem nzStates
  | 0, nzStates, hinv, h0 => ⟨colShiftEnc a b 0 (L - 0), hinv h0⟩
  | j + 1, nzStates, hinv, h0 => by
    unfold runOpenChainLayers
    apply runOpenChainLayers_sound htri j
    · intro hj
      have hev := evolveColShift_sound (a := a) (b := b) (j := j) (loZero := j + 1)
        (hiZero := L - j) (maxK := L - j) (fun k hk1 hk2 => htri j k hk1 hk2)
      have hsub : L - j - 1 = L - (j + 1) := by omega
      rw [hsub] at hev
      by_cases hjp1 : HasNonzeroAbove a b (j + 1)
      · have hmem0 : colShiftEnc a b j (L - j) ∈
            stepLayerList (j + 1) (L - j) (L - j) nzStates [] :=
          mem_stepLayerList_of_mem nzStates [] (hinv hjp1) hev
        exact mem_pushBranch_of_mem (mem_pushBranch_of_mem (mem_pushBranch_of_mem hmem0))
      · have hlt_pair : a < 2 ^ (j + 1) ∧ b < 2 ^ (j + 1) := by
          have hall : ∀ m, j + 1 ≤ m → a.testBit m = false ∧ b.testBit m = false := by
            intro m hm
            constructor
            · cases h : a.testBit m with
              | false => rfl
              | true => exact absurd ⟨m, hm, Or.inl h⟩ hjp1
            · cases h : b.testBit m with
              | false => rfl
              | true => exact absurd ⟨m, hm, Or.inr h⟩ hjp1
          constructor
          · have hmod : a % 2 ^ (j + 1) = a := by
              apply Nat.eq_of_testBit_eq
              intro m
              rw [Nat.testBit_mod_two_pow]
              by_cases hm : m < j + 1
              · simp [hm]
              · simp [hm, (hall m (by omega)).1]
            rw [← hmod]
            exact Nat.mod_lt a (Nat.two_pow_pos _)
          · have hmod : b % 2 ^ (j + 1) = b := by
              apply Nat.eq_of_testBit_eq
              intro m
              rw [Nat.testBit_mod_two_pow]
              by_cases hm : m < j + 1
              · simp [hm]
              · simp [hm, (hall m (by omega)).2]
            rw [← hmod]
            exact Nat.mod_lt b (Nat.two_pow_pos _)
        have hcol0 : colShiftEnc a b (j + 1) (L - (j + 1)) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [colShiftEnc, testBit_enc, Nat.zero_testBit]
          by_cases hi : i < L - (j + 1)
          · have hseq_lt : openSeq a b (i + 1) < 2 ^ (j + 1) :=
              (iterOpenPairStep_lt_two_pow i hlt_pair.1 hlt_pair.2).2
            simp [hi, Nat.testBit_lt_two_pow hseq_lt]
          · simp [hi]
        rw [hcol0] at hev
        have hbit_j : a.testBit j = true ∨ b.testBit j = true := by
          obtain ⟨m, hm, htb⟩ := hj
          by_cases hmj : m = j
          · subst hmj; exact htb
          · exact absurd ⟨m, by omega, htb⟩ hjp1
        change evolveColShift 0 (j + 1) (L - j) (L - j) (a.testBit j) (b.testBit j) =
          some (colShiftEnc a b j (L - j)) at hev
        cases ha_j : a.testBit j <;> cases hb_j : b.testBit j
        · rw [ha_j, hb_j] at hbit_j
          rcases hbit_j with h | h <;> cases h
        · rw [ha_j, hb_j] at hev
          exact mem_pushBranch_of_mem (mem_pushBranch_of_mem (mem_pushBranch_self hev))
        · rw [ha_j, hb_j] at hev
          exact mem_pushBranch_of_mem (mem_pushBranch_self hev)
        · rw [ha_j, hb_j] at hev
          exact mem_pushBranch_self hev
    · exact h0

/-- Soundness of the executable top-down triangular-cone checker `checkOpenChainCeiling`. -/
theorem openWhiteCeiling_of_checkOpenChainCeiling {q L : Nat}
    (h : checkOpenChainCeiling q L = true) : OpenWhiteCeiling q L := by
  intro a b ha hb hwhite
  apply Classical.byContradiction
  intro hne
  have h0 : HasNonzeroAbove a b 0 := by
    apply Classical.byContradiction
    intro hno
    apply hne
    have hall : ∀ m, a.testBit m = false ∧ b.testBit m = false := by
      intro m
      constructor
      · cases hm : a.testBit m with
        | false => rfl
        | true => exact absurd ⟨m, Nat.zero_le m, Or.inl hm⟩ hno
      · cases hm : b.testBit m with
        | false => rfl
        | true => exact absurd ⟨m, Nat.zero_le m, Or.inr hm⟩ hno
    apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro m
    · simpa using (hall m).1
    · simpa using (hall m).2
  have hinv_q : HasNonzeroAbove a b q → colShiftEnc a b q (L - q) ∈ ([] : List Nat) := by
    intro ⟨m, hm, htb⟩
    rcases htb with h1 | h2
    · have hf := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hm))
      rw [hf] at h1; cases h1
    · have hf := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hm))
      rw [hf] at h2; cases h2
  obtain ⟨col, hmem⟩ :=
    runOpenChainLayers_sound (openSeq_triangular_erosion hwhite) q [] hinv_q h0
  unfold checkOpenChainCeiling at h
  cases hres : runOpenChainLayers L q [] with
  | nil => rw [hres] at hmem; simp at hmem
  | cons _ _ => rw [hres] at h; simp at h

/-- Kernel check at `q = 5`: every nonzero `(a, b) ∈ [0, 2 ^ 5) ^ 2` hits a black bit `0` before
step `8` (`maxZ(5) ≤ 7`). -/
theorem openWhiteCeiling_five_eight : OpenWhiteCeiling 5 8 :=
  openWhiteCeiling_of_checkOpenChainCeiling (by decide +kernel)

/-- Universal `q ≥ 5` open-chain ceiling `OpenWhiteCeiling q (2 * q - 2)` (in place of
`linearPeriodBound q = 2 * q - 1`). -/
theorem openWhiteCeiling_ge_five {q : Nat} (hq : 5 ≤ q) :
    OpenWhiteCeiling q (2 * q - 2) := by
  have h := openWhiteCeiling_lift hq openWhiteCeiling_five_eight
  rwa [show 2 * (q - 5) + 8 = 2 * q - 2 by omega] at h

/-- Kernel check at `q = 14`: every nonzero `(a, b) ∈ [0, 2 ^ 14) ^ 2` hits a black bit `0` before
step `20` (`maxZ(14) ≤ 19`). -/
theorem openWhiteCeiling_fourteen_twenty : OpenWhiteCeiling 14 20 :=
  openWhiteCeiling_of_checkOpenChainCeiling (by decide +kernel)

/-- Universal `q ≥ 14` open-chain white-run ceiling `OpenWhiteCeiling q (2 * q - 8)` (giving
`W + (2 * q - 8)` in place of `W + (2 * q - 1)` for every `q ≥ 14`). -/
theorem openWhiteCeiling_ge_fourteen {q : Nat} (hq : 14 ≤ q) :
    OpenWhiteCeiling q (2 * q - 8) := by
  have h := openWhiteCeiling_lift hq openWhiteCeiling_fourteen_twenty
  rwa [show 2 * (q - 14) + 20 = 2 * q - 8 by omega] at h

/-! ### Universal deadline bridge from any `OpenWhiteCeiling q M` -/

/-- Universal bounded-support disagreement deadline from any `OpenWhiteCeiling q M`: every
left-half configuration `s` vanishing below `-W` disagrees with `τ (t + φ)` before `W + M`. -/
theorem periodic_target_disagreement_lt_add_of_openWhiteCeiling
    {q M : Nat} (hq : 0 < q) (hceil : OpenWhiteCeiling q M)
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + M ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) :=
  periodic_target_disagreement_lt_add_of_ceiling hq
    ((openWhiteCeiling_iff_iterPairStep q M).mp hceil) c τ hc hτ hne φ W s hs

/-- Natural-number seed bounded-support disagreement deadline from any `OpenWhiteCeiling q M`. -/
theorem periodic_target_nat_seed_disagreement_lt_add_of_openWhiteCeiling
    {q M : Nat} (hq : 0 < q) (hceil : OpenWhiteCeiling q M)
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W X : Nat) (hX : X < 2 ^ W) :
    ∃ t, t < W + M ∧ tr c X t ≠ τ (t + φ) :=
  periodic_target_nat_seed_disagreement_lt_add_of_ceiling hq
    ((openWhiteCeiling_iff_iterPairStep q M).mp hceil) c τ hc hτ hne φ W X hX

/-- Zero-boundary bounded-support disagreement deadline from any `OpenWhiteCeiling q M`. -/
theorem periodic_target_zrow_disagreement_lt_add_of_openWhiteCeiling
    {q M : Nat} (hq : 0 < q) (hceil : OpenWhiteCeiling q M)
    (τ : Nat → Bool) (hτ : ∀ t, τ (t + q) = τ t) (hne : ∃ t, τ t = true)
    (φ W : Nat) (L₀ : Nat → Bool) (hL₀ : ∀ i, W < i → L₀ i = false) :
    ∃ t, t < W + M ∧ Rule30ZeroBoundary.zrow L₀ t 1 ≠ τ (t + φ) :=
  periodic_target_zrow_disagreement_lt_add_of_ceiling hq
    ((openWhiteCeiling_iff_iterPairStep q M).mp hceil) τ hτ hne φ W L₀ hL₀

/-- Block-wise Hamming-weight growth from any `OpenWhiteCeiling q M`: every length-`M` block of
`seedOfSeq` contributes at least `1` to `popcount`. -/
theorem popcount_seedOfSeq_ge_blocks_of_openWhiteCeiling
    {q M : Nat} (hq : 0 < q) (hceil : OpenWhiteCeiling q M)
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ : Nat) :
    ∀ m : Nat, m ≤ popcount (seedOfSeq c (M * m) (fun t => τ (t + φ))) :=
  popcount_seedOfSeq_ge_blocks_of_ceiling hq
    ((openWhiteCeiling_iff_iterPairStep q M).mp hceil) c τ hc hτ hne φ

/-- Arbitrary-support bounded-Hamming-weight disagreement deadline from any `OpenWhiteCeiling q M`:
every configuration with `HasAtMostBlack B s` disagrees before tick `M * (B + 1)`. -/
theorem periodic_target_disagreement_of_left_weight_le_of_openWhiteCeiling
    {q M : Nat} (hq : 0 < q) (hceil : OpenWhiteCeiling q M)
    (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ B : Nat) (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < M * (B + 1) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) :=
  periodic_target_disagreement_of_left_weight_le_of_ceiling hq
    ((openWhiteCeiling_iff_iterPairStep q M).mp hceil) c τ hc hτ hne φ B s hs

/-- Example concrete `q ≥ 14` bounded-support deadline: `t < W + (2 * q - 8)`. -/
theorem periodic_target_disagreement_lt_add_sub_eight
    (q : Nat) (hq : 14 ≤ q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hne : (∃ t, c t = true) ∨ (∃ t, τ t = true))
    (φ W : Nat) (s : Int → Bool) (hs : ∀ p : Int, p < -(W : Int) → s p = false) :
    ∃ t, t < W + (2 * q - 8) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ (t + φ) :=
  periodic_target_disagreement_lt_add_of_openWhiteCeiling (by omega)
    (openWhiteCeiling_ge_fourteen hq) c τ hc hτ hne φ W s hs

/-! ### Section 4: General open-witness lower-bound lift and plateau lower bounds -/

/-- General open-witness lower-bound lift: any nonzero pair `(a₀, b₀) ∈ [0, 2 ^ q₀) ^ 2` whose
open-chain orbit stays even at bit `0` for all `r < L` and hits bit `0` equal to `true` at step `L`
yields, for every shift `k : Nat`, a `(q₀ + k)`-periodic driver/target pair `(c, τ)` not both
identically white whose all-white left start agrees on column `-1` for all `t < L + k` and first
disagrees at `t = L + k`. -/
theorem exists_periodic_driver_disagreement_of_open_witness
    {q₀ L a₀ b₀ : Nat} (hq₀ : 0 < q₀)
    (ha₀ : a₀ < 2 ^ q₀) (hb₀ : b₀ < 2 ^ q₀) (hne₀ : (a₀, b₀) ≠ (0, 0))
    (hwhite₀ : ∀ r, r < L → ((iterOpenPairStep r (a₀, b₀)).2).testBit 0 = false)
    (hblack₀ : ((iterOpenPairStep L (a₀, b₀)).2).testBit 0 = true)
    (k : Nat) :
    ∃ (c τ : Nat → Bool),
      (∀ t, c (t + (q₀ + k)) = c t) ∧
      (∀ t, τ (t + (q₀ + k)) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ t, t < L + k → Rule30DrivenLeft.L c (fun _ => false) t (-1) = τ t) ∧
      Rule30DrivenLeft.L c (fun _ => false) (L + k) (-1) ≠ τ (L + k) := by
  let q := q₀ + k
  have hq : 0 < q := by omega
  let a := a₀ <<< k
  let b := b₀ <<< k
  have ha : a < 2 ^ q := by
    dsimp only [a, q]
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right ha₀ (Nat.two_pow_pos k)
  have hb : b < 2 ^ q := by
    dsimp only [b, q]
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hb₀ (Nat.two_pow_pos k)
  have hne : (a, b) ≠ (0, 0) := by
    intro hz
    injection hz with ha0 hb0
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have ha0' : a₀ = 0 := by
      dsimp only [a] at ha0; rw [Nat.shiftLeft_eq] at ha0
      rcases Nat.mul_eq_zero.mp ha0 with h | h
      · exact h
      · omega
    have hb0' : b₀ = 0 := by
      dsimp only [b] at hb0; rw [Nat.shiftLeft_eq] at hb0
      rcases Nat.mul_eq_zero.mp hb0 with h | h
      · exact h
      · omega
    exact hne₀ (Prod.ext ha0' hb0')
  obtain ⟨hwhite_open, hblack_open⟩ :=
    iterOpenPairStep_shiftLeft_white_run k L (a₀, b₀) hwhite₀ hblack₀
  let c : Nat → Bool := fun t => a.testBit (t % q)
  let τ : Nat → Bool := fun t => b.testBit (t % q)
  have hc_per : ∀ t, c (t + q) = c t := fun t => by simp [c, Nat.add_mod_right]
  have hτ_per : ∀ t, τ (t + q) = τ t := fun t => by simp [τ, Nat.add_mod_right]
  have henc_c : enc c q = a := enc_testBit_mod ha
  have henc_τ : enc τ q = b := enc_testBit_mod hb
  have hne_ct : (∃ t, c t = true) ∨ (∃ t, τ t = true) :=
    exists_testBit_mod_true_of_ne_zero ha hb hne
  have hzero_seed : ∀ j, j < L + k → (seedOfSeq c (L + k + 1) τ).testBit j = false := by
    intro j hj
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per
      j 0 (L + k + 1) hq (by omega)
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ,
      ← iterOpenPairStep_eq_iterPairStep_of_white_window q (L + k) (a, b) hwhite_open j (by omega)]
    exact hwhite_open j hj
  have hone_seed : (seedOfSeq c (L + k + 1) τ).testBit (L + k) = true := by
    have hconj := iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc_per hτ_per
      (L + k) 0 (L + k + 1) hq (by omega)
    simp only [Nat.add_zero] at hconj
    rw [← hconj, henc_c, henc_τ,
      ← iterOpenPairStep_eq_iterPairStep_of_white_window q (L + k) (a, b) hwhite_open
        (L + k) (Nat.le_refl _)]
    exact hblack_open
  obtain ⟨hmatch, hflip⟩ :=
    seedOfSeq_first_disagreement c 0 (L + k + 1) (L + k) τ (Nat.lt_succ_self _)
      (by simpa using hzero_seed) (by simpa using hone_seed)
  have hstart0 : startOf (seedOfSeq c 0 τ) = (fun _ => false) := by
    funext p
    unfold startOf seedOfSeq
    split <;> simp
  refine ⟨c, τ, hc_per, hτ_per, hne_ct, ?_, ?_⟩
  · intro t ht
    have hm := hmatch t (by omega)
    rw [tr_eq_L_col_m1, hstart0] at hm
    exact hm
  · rw [Nat.zero_add, tr_eq_L_col_m1, hstart0] at hflip
    rw [hflip]
    cases τ (L + k) <;> decide

private theorem witness_q10_white :
    ∀ r, r < 15 → ((iterOpenPairStep r (9, 838)).2).testBit 0 = false := by
  intro r hr
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl
  | _ + 15 => omega

private theorem witness_q10_black :
    ((iterOpenPairStep 15 (9, 838)).2).testBit 0 = true := rfl

/-- Universal `q + 5` plateau lower bound on `OpenWhiteCeiling` for every `q ≥ 10` (from the
left-shifted `(9, 838)` packet). -/
theorem not_openWhiteCeiling_add_five {q : Nat} (hq : 10 ≤ q) :
    ¬ OpenWhiteCeiling q (q + 5) := by
  intro hceil
  have h10 : OpenWhiteCeiling 10 15 := by
    have h := openWhiteCeiling_of_add (q := 10) (M := 15) (q - 10)
    rw [show 10 + (q - 10) = q by omega, show 15 + (q - 10) = q + 5 by omega] at h
    exact h hceil
  have hz := h10 9 838 (by decide) (by decide) witness_q10_white
  cases hz

/-- Universal `q + 5` first-disagreement witness for every `q ≥ 10`: there exist `q`-periodic
`(c, τ)` not both white whose all-white start agrees on column `-1` for all `t < q + 5` and first
disagrees at `t = q + 5`. -/
theorem exists_periodic_driver_disagreement_at_add_five {q : Nat} (hq : 10 ≤ q) :
    ∃ (c τ : Nat → Bool),
      (∀ t, c (t + q) = c t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ t, t < q + 5 → Rule30DrivenLeft.L c (fun _ => false) t (-1) = τ t) ∧
      Rule30DrivenLeft.L c (fun _ => false) (q + 5) (-1) ≠ τ (q + 5) := by
  have h := exists_periodic_driver_disagreement_of_open_witness (q₀ := 10) (L := 15)
    (a₀ := 9) (b₀ := 838) (by decide) (by decide) (by decide) (by decide)
    witness_q10_white witness_q10_black (q - 10)
  simpa [show 10 + (q - 10) = q by omega, show 15 + (q - 10) = q + 5 by omega] using h

private theorem witness_q19_white :
    ∀ r, r < 25 → ((iterOpenPairStep r (263177, 219974)).2).testBit 0 = false := by
  intro r hr
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | _ + 25 => omega

private theorem witness_q19_black :
    ((iterOpenPairStep 25 (263177, 219974)).2).testBit 0 = true := rfl

/-- Universal `q + 6` plateau lower bound on `OpenWhiteCeiling` for every `q ≥ 19` (from the
left-shifted `(263177, 219974)` packet). -/
theorem not_openWhiteCeiling_add_six {q : Nat} (hq : 19 ≤ q) :
    ¬ OpenWhiteCeiling q (q + 6) := by
  intro hceil
  have h19 : OpenWhiteCeiling 19 25 := by
    have h := openWhiteCeiling_of_add (q := 19) (M := 25) (q - 19)
    rw [show 19 + (q - 19) = q by omega, show 25 + (q - 19) = q + 6 by omega] at h
    exact h hceil
  have hz := h19 263177 219974 (by decide) (by decide) witness_q19_white
  cases hz

/-- Universal `q + 6` first-disagreement witness for every `q ≥ 19`: agrees on `t < q + 6` and
first disagrees at `t = q + 6`. -/
theorem exists_periodic_driver_disagreement_at_add_six {q : Nat} (hq : 19 ≤ q) :
    ∃ (c τ : Nat → Bool),
      (∀ t, c (t + q) = c t) ∧
      (∀ t, τ (t + q) = τ t) ∧
      ((∃ t, c t = true) ∨ (∃ t, τ t = true)) ∧
      (∀ t, t < q + 6 → Rule30DrivenLeft.L c (fun _ => false) t (-1) = τ t) ∧
      Rule30DrivenLeft.L c (fun _ => false) (q + 6) (-1) ≠ τ (q + 6) := by
  have h := exists_periodic_driver_disagreement_of_open_witness (q₀ := 19) (L := 25)
    (a₀ := 263177) (b₀ := 219974) (by decide) (by decide) (by decide) (by decide)
    witness_q19_white witness_q19_black (q - 19)
  simpa [show 19 + (q - 19) = q by omega, show 25 + (q - 19) = q + 6 by omega] using h

/-- Exact sharpness at `q = 14`: `maxZ(14) = 19` (`OpenWhiteCeiling 14 20 ∧ ¬ OpenWhiteCeiling 14 19`). -/
theorem openWhiteCeiling_fourteen_sharp :
    OpenWhiteCeiling 14 20 ∧ ¬ OpenWhiteCeiling 14 19 :=
  ⟨openWhiteCeiling_fourteen_twenty, not_openWhiteCeiling_add_five (q := 14) (by decide)⟩

end Rule30SidewaysOpenChainPlateaus
end Ruliology.CellularAutomata
