module

public import Ruliology.CellularAutomata.Rule30SidewaysLinearPeriodBounds

/-!
# Rule 30: open-chain reduction, top-quotient lifting, and deadline bridges

Builds on `Rule30SidewaysLinearPeriodBounds` to formalize the structural mechanisms governing
longest nonzero open-chain white runs on the `q`-bit sideways pair automaton
`Rule30SidewaysPairCeilings.iterPairStep q`. Concrete open-chain ceilings and lower bounds through
`q = 39` are proved in `Rule30SidewaysLeftFrontDuality`.

1. `q`-independent open-chain reduction and universal surplus monotonicity (`∀ q ≥ 1`):
   * `openPairStep (p : Nat × Nat) := (p.2, (p.2 >>> 1) ^^^ (p.2 ||| p.1))` and `iterOpenPairStep`.
   * `perStep_eq_openPairStep_of_even`, `iterPairStep_eq_iterOpenPairStep_of_white_window`,
     `iterOpenPairStep_eq_iterPairStep_of_white_window`, and `openWhiteCeiling_iff_iterPairStep`:
     while bit `0` of `.2` stays `false`, `perStep q` has no wrap-around bit and coincides with
     `openPairStep`, so the periodic ceiling is equivalent to `OpenWhiteCeiling q M`.
   * `openPairStep_eq_zero_iff` and `iterOpenPairStep_eq_zero_iff`: backward `(0, 0)` rigidity on
     all of `Nat × Nat`, derived from `perStep_eq_openPairStep_of_even` and
     `Rule30SidewaysLinearPeriodBounds.perStep_eq_zero_iff`.
   * `openPairStep_shiftLeft_one`, `iterOpenPairStep_shiftLeft_one_of_white`,
     `iterOpenPairStep_shiftLeft_white_run`, `openWhiteCeiling_of_succ`, and
     `openWhiteCeiling_of_add`: shifting any pair left by `k` bits delays its first black bit `0`
     by `k` steps, so the surplus `maxZ(q) - q` is monotonically non-decreasing in `q`.
2. Autonomous top-`s` quotient and universal sub-`2q` lift:
   * `openPairStep_shiftRight` and `iterOpenPairStep_shiftRight`: right shift `>>> s` commutes
     with `openPairStep` and `iterOpenPairStep` with no side conditions.
   * `openWhiteCeiling_lift`: for every `s ≤ q`, any base ceiling `OpenWhiteCeiling s M` lifts
     via triangular phase erosion, right-shift equivariance, backward `(0, 0)` rigidity, and
     `Rule30SidewaysLinearPeriodBounds.iterPairStep_eq_zero_of_white_run` to
     `OpenWhiteCeiling q (2 * (q - s) + M)`.
3. Universal deadline bridges and open-witness lower-bound lift:
   * Five general `OpenWhiteCeiling` deadline bridge theorems
     (`periodic_target_disagreement_lt_add_of_openWhiteCeiling` through
     `periodic_target_disagreement_of_left_weight_le_of_openWhiteCeiling`, factored through
     `Rule30SidewaysLinearPeriodBounds`).
   * `exists_periodic_driver_disagreement_of_open_witness`: any nonzero pair at period `q₀` with an
     open-chain white run of length `L` yields `(q₀ + k)`-periodic `(c, τ)` agreeing on `t < L + k`
     and first disagreeing at `t = L + k` for every `k : Nat`.

No link to `fits3`, `GapOK`, or a right half; aperiodic gate streams are not addressed. Core Lean
only. `Q01`, `Q01Gap`, `Left001`, `Left011`, and the Rule 30 Prize problems remain open.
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

/-- Along any white window of `iterOpenPairStep`, left-shifting by `1` commutes with iteration. -/
theorem iterOpenPairStep_shiftLeft_one_of_white (L : Nat) (p : Nat × Nat)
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

/-! ### Section 3: Universal deadline bridges and open-witness lower-bound lift -/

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

end Rule30SidewaysOpenChainPlateaus
end Ruliology.CellularAutomata
