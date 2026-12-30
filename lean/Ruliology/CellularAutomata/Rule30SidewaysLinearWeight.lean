module

public import Ruliology.CellularAutomata.Rule30SidewaysLinearPeriodBounds
public import Ruliology.CellularAutomata.Rule30PeriodThreeCoupledEntry

/-!
# Rule 30: linear popcount envelopes, periodic orbit weight floors, and trap bridges

This module builds on `Rule30SidewaysLinearPeriodBounds` (`linearPeriodBound`,
`periodic_target_disagreement_of_left_weight_le_linear`),
`Rule30SidewaysPairCeilings` (`iterPairStep_add`, `drv011`, `target011OfGate`), `Rule30Popcount`,
`Rule30PeriodTwoLadder`, and `Rule30PeriodThreeCoupledEntry` to prove:

1. Bounded-overhang popcount lower bounds and contrapositives (`∀ c τ`, periodic or aperiodic):
   * `popcount_ge_of_block_hits`, `popcount_ge_of_bounded_overhang`,
     `no_popcount_le_match_of_bounded_overhang`, `no_hasAtMostBlack_match_of_bounded_overhang`, and
     `exists_overhang_of_popcount_lt`, plus `popcount_ge_div_of_pairOrbitMask_ceiling` connecting
     `Rule30SidewaysPairCeilings` zero-run ceilings to linear popcount floors.

2. Periodic pair-orbit linear weight-floor theorems and unbounded-budget (`∀ B : Nat`) breakdown
   lemmas:
   * `popcount_seedOfSeq_succ_eq_pairStep` and `popcount_seedOfSeq_eq_orbitBitSum` relate `popcount`
     of `seedOfSeq` to bit accumulation along `iterPairStep q`.
   * `pairOrbit_weightFloor_of_cycle` lifts three plain single-phase facts (orbit closure at
     `(pre, pre + per)`, cycle weight `≥ w`, and prefix floor `w * H ≤ per * orbitBitSum + S` for
     `H ≤ pre + per`) to `w * H ≤ per * popcount (seedOfSeq c_φ H τ_φ) + S` for every `H : Nat`.
   * `pairOrbit_weightFloor_of_cycleWeight` derives the same bound with intercept `S = w * (pre + per)`
     from orbit closure and cycle weight alone, requiring no prefix check.
   * `no_popcount_le_match_of_weightFloor`, `no_hasAtMostBlack_match_of_weightFloor` and
     `no_zrow_hasAtMostBlackRow_match_of_weightFloor` yield arbitrary-span breakdown before tick
     `(per * B + S) / w + 1`.

3. Coupled two-sided Rule 30 right-trap entry bridges and the `targetP2Gap4` worked example:
   * `evol_left_eq_L_effective` generalizes `Rule30DrivenLeft.cell_eq_L_effective` from `cell` to
     arbitrary two-sided evolutions `Rule30Realization.evol x`.
   * Using `Rule30SidewaysLinearPeriodBounds.periodic_target_disagreement_of_left_weight_le_linear`
     at `q = 3` (`linearPeriodBound 3 = 5`),
     `bounded_left_weight_enters_trap001` (`N = 16 + (5 * (B + 1) + 2) / 3`) and
     `bounded_left_weight_enters_trap011` (`N = 102 + (5 * (B + 1) + 2) / 3`) replace support
     width `W` by Hamming weight `B` with no support assumption on `{p > 0}`, giving an earlier
     entry tick than `Rule30PeriodThreeCoupled001.coupled_enters_001` (`W + 65`) and
     `Rule30PeriodThreeCoupledEntry.coupled_enters_011` (`W + 461`) when `5 * (B + 1)` is smaller
     than `W`.
   * Worked example (plain `decide`): `targetP2Gap4` (`q = 8`, `pre = 9`, `per = 7`, cycle weights
     `3, 3, 6, 1, 3, 3, 6, 1`), sharpening the universal `t < linearPeriodBound 8 * (B + 1)`
     (`15 * (B + 1)`) bound to `t < 7 * B + 2` across all `8` phases
     (`p2_gap4_no_hasAtMostBlack_match`), with phase `2` slope `6/7`
     (`p2_gap4_phase2_no_hasAtMostBlackRow_match`) contrasted against the infinite phase-`3`
     sharpness family `p2_gap4_phase3_low_weight_witness`
     (`popcount (seedOfSeq (fun _ => false) (9 + 7 * m) (fun t => targetP2Gap4 (t + 3))) = m + 4`),
     and aligned even-phase coupling (`evenPhaseWeightFloor_no_twoSided_oddGate`,
     `p2_gap4_evenPhase_weight_floor`, `bounded_left_weight_no_period2_gap4_gate`) sharpening the
     even-phase gap-4 right gate to `(7 * B + 1) / 3 + 1` ticks.

Core Lean (`0` `decide +kernel`). Plain `decide` is used for the six `targetP2Gap4` orbit, cycle,
and prefix facts, the bit-`0` checks of the three ether codes `9278`, `12831`, and `142378952`
(`ether_001_col1_values`, `ether_011_col1_white`), and small finite arithmetic/boolean side
conditions. Unconditional entry into `Rule30GateTrap.trap` for arbitrary period-2 right halves
(`Rule30PeriodTwoWidth13.RD`), as well as `Q01`, `Q01Gap`, `Left001`, `Left011`, eventual
periodicity, and Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata
namespace Rule30SidewaysLinearWeight

open Rule30DrivenLeft Rule30ZeroBoundary Rule30Realization
open Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables Rule30PeriodThreeCoupledEntry
open Rule30PeriodTwoCoupled Rule30DrivenLeftWeightEscape Rule30SidewaysPairCeilings Rule30SidewaysLinearPeriodBounds
open Rule30Popcount (popcount popcount_zero)
open Rule30PeriodTwoLadder (tr enc startOf)

/-! ### Shared helpers reusing `Rule30Popcount`, `Rule30PeriodTwoLadder`, and `Rule30SidewaysPairCeilings` -/

/-- A zero-boundary left row `L : Nat → Bool` has at most `B` black cells on `1 ≤ k`. -/
def HasAtMostBlackRow (B : Nat) (L : Nat → Bool) : Prop :=
  HasAtMostBlack B (fun p => if p < 0 then L (-p).toNat else false)

/-- Periodic column-`-1` target for period-3 `001` driving with repeating gate word `gate`. -/
private def target001OfGate (gate : List Bool) (t : Nat) : Bool :=
  match t % 3 with
  | 0 => false
  | 1 => !(gate.getD ((t / 3) % gate.length) false)
  | _ => true

/-- Periodic column-`-1` target for period-2 `Q01` (`(1, *)` skeleton) with odd-tick column-`-1`
bit word `oddBits`. -/
def targetP2OfOddBits (oddBits : List Bool) (t : Nat) : Bool :=
  if t % 2 == 0 then true
  else oddBits.getD ((t / 2) % oddBits.length) false

private theorem target001OfGate_periodic (gate : List Bool) (t : Nat) :
    target001OfGate gate (t + 3 * gate.length) = target001OfGate gate t := by
  unfold target001OfGate
  have hmod : (t + 3 * gate.length) % 3 = t % 3 := by omega
  have hdiv : (t + 3 * gate.length) / 3 = t / 3 + gate.length := by omega
  rw [hmod, hdiv, Nat.add_mod_right]

/-- `targetP2OfOddBits oddBits` is periodic with period `2 * oddBits.length`. -/
theorem targetP2OfOddBits_periodic (oddBits : List Bool) (t : Nat) :
    targetP2OfOddBits oddBits (t + 2 * oddBits.length) = targetP2OfOddBits oddBits t := by
  unfold targetP2OfOddBits
  have hmod : (t + 2 * oddBits.length) % 2 = t % 2 := by omega
  have hdiv : (t + 2 * oddBits.length) / 2 = t / 2 + oddBits.length := by omega
  rw [hmod, hdiv, Nat.add_mod_right]

/-! ### Section 1: Bounded-overhang popcount lower bound and contrapositive (`∀ c τ`) -/

/-- Truncating at a larger power of two never decreases `popcount`. -/
theorem popcount_mod_two_pow_mono (Y : Nat) :
    ∀ {A B : Nat}, A ≤ B → popcount (Y % 2 ^ A) ≤ popcount (Y % 2 ^ B) := by
  intro A B hAB
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show A + (d + 1) = (A + d) + 1 by omega, popcount_mod_two_pow_succ]
    omega

/-- A set bit at index `A + r` (`r < L`) increases `popcount (Y % 2 ^ ·)` by at least `1` across
the block `[A, A + L)`. -/
theorem popcount_mod_add_ge_of_exists_true (Y A L : Nat)
    (hex : ∃ r, r < L ∧ Y.testBit (A + r) = true) :
    popcount (Y % 2 ^ A) + 1 ≤ popcount (Y % 2 ^ (A + L)) := by
  obtain ⟨r, hr, hbit⟩ := hex
  have h1 : popcount (Y % 2 ^ A) ≤ popcount (Y % 2 ^ (A + r)) :=
    popcount_mod_two_pow_mono Y (by omega)
  have h2 : popcount (Y % 2 ^ (A + r + 1)) = popcount (Y % 2 ^ (A + r)) + 1 := by
    rw [popcount_mod_two_pow_succ, hbit]
    simp
  have h3 : popcount (Y % 2 ^ (A + r + 1)) ≤ popcount (Y % 2 ^ (A + L)) :=
    popcount_mod_two_pow_mono Y (by omega)
  omega

/-- Disjoint block-hit lower bound on `popcount`: if `Y` has at least one set bit in each of `m`
disjoint blocks `[W₀ + i * L, W₀ + (i + 1) * L)` (`0 ≤ i < m`), then
`m ≤ popcount (Y % 2 ^ (W₀ + m * L))` and `m ≤ popcount Y`. -/
theorem popcount_ge_of_block_hits (W₀ L : Nat) :
    ∀ (m Y : Nat),
      (∀ i, i < m → ∃ r, r < L ∧ Y.testBit (W₀ + i * L + r) = true) →
      m ≤ popcount (Y % 2 ^ (W₀ + m * L)) ∧ m ≤ popcount Y
  | 0, Y, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | m + 1, Y, h => by
    have ih := popcount_ge_of_block_hits W₀ L m Y (fun i hi => h i (by omega))
    have hstep := popcount_mod_add_ge_of_exists_true Y (W₀ + m * L) L (h m (by omega))
    have heq : W₀ + (m + 1) * L = W₀ + m * L + L := by
      rw [Nat.succ_mul]
      omega
    rw [heq]
    have hle1 : m + 1 ≤ popcount (Y % 2 ^ (W₀ + m * L + L)) := by omega
    exact ⟨hle1, Nat.le_trans hle1 (popcount_mod_two_pow_le _ Y)⟩

/-- If `seedOfSeq c H τ` has all bits `W, ..., W + R` equal to `false` (`W + R < H`), then the
`W`-bit prefix seed `seedOfSeq c W τ` reproduces `τ` across all ticks `t ≤ W + R`. -/
theorem prefix_seed_matches_of_zero_window (c : Nat → Bool) (τ : Nat → Bool)
    {W R H : Nat} (hH : W + R < H)
    (hzero : ∀ r, r ≤ R → (seedOfSeq c H τ).testBit (W + r) = false) :
    ∀ t, t ≤ W + R → tr c (seedOfSeq c W τ) t = τ t := by
  intro t ht
  have hpre : seedOfSeq c W τ = seedOfSeq c H τ % 2 ^ W := by
    have h := seedOfSeq_prefix_consistent c W (H - W) τ
    rw [show W + (H - W) = H by omega] at h
    exact h.symm
  have hcongr : tr c (seedOfSeq c W τ) t = tr c (seedOfSeq c H τ) t := by
    apply tr_congr
    intro j hj
    by_cases hjW : j < W
    · rw [hpre, Nat.testBit_mod_two_pow]
      simp [hjW]
    · have hlt : seedOfSeq c W τ < 2 ^ j :=
        Nat.lt_of_lt_of_le (seedOfSeq_lt c W τ) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hlt]
      have hz := hzero (j - W) (by omega)
      rw [show W + (j - W) = j by omega] at hz
      exact hz.symm
  rw [hcongr]
  exact tr_seedOfSeq c H τ t (by omega)

/-- Universal overhang-to-popcount lower bound: if every prefix seed `seedOfSeq c W τ` with
`W₀ ≤ W` and `W + R < W₀ + m * (R + 1)` disagrees with `τ` within `R` extra ticks, then every
horizon `H ≥ W₀ + m * (R + 1)` has `m ≤ popcount (seedOfSeq c H τ)`. -/
theorem popcount_ge_of_bounded_overhang (c τ : Nat → Bool) (W₀ R m : Nat)
    (hbd : ∀ W, W₀ ≤ W → W + R < W₀ + m * (R + 1) →
      ∃ r, r ≤ R ∧ tr c (seedOfSeq c W τ) (W + r) ≠ τ (W + r))
    {H : Nat} (hH : W₀ + m * (R + 1) ≤ H) :
    m ≤ popcount (seedOfSeq c H τ) := by
  have hblocks : ∀ i, i < m →
      ∃ r, r < R + 1 ∧ (seedOfSeq c H τ).testBit (W₀ + i * (R + 1) + r) = true := by
    intro i hi
    have hlt_end : W₀ + i * (R + 1) + R < W₀ + m * (R + 1) := by
      have hmul : (i + 1) * (R + 1) ≤ m * (R + 1) := Nat.mul_le_mul_right (R + 1) (by omega)
      rw [Nat.succ_mul] at hmul
      omega
    obtain ⟨r0, hr0, hne⟩ := hbd (W₀ + i * (R + 1)) (by omega) hlt_end
    by_cases hex : ∃ r, r ≤ R ∧ (seedOfSeq c H τ).testBit (W₀ + i * (R + 1) + r) = true
    · obtain ⟨r, hr, htrue⟩ := hex
      exact ⟨r, by omega, htrue⟩
    · exfalso
      have hzero : ∀ r, r ≤ R → (seedOfSeq c H τ).testBit (W₀ + i * (R + 1) + r) = false := by
        intro r hr
        cases hb : (seedOfSeq c H τ).testBit (W₀ + i * (R + 1) + r) with
        | false => rfl
        | true => exact False.elim (hex ⟨r, hr, hb⟩)
      have hmatch := prefix_seed_matches_of_zero_window c τ (W := W₀ + i * (R + 1)) (R := R)
        (H := H) (by omega) hzero (W₀ + i * (R + 1) + r0) (by omega)
      exact hne hmatch
  exact (popcount_ge_of_block_hits W₀ (R + 1) m (seedOfSeq c H τ) hblocks).2

/-- Arbitrary-span bounded-weight exclusion from bounded prefix overhang (`tr` form). -/
theorem no_popcount_le_match_of_bounded_overhang (c τ : Nat → Bool) (W₀ R B : Nat)
    (hbd : ∀ W, W₀ ≤ W → W + R < W₀ + (B + 1) * (R + 1) →
      ∃ r, r ≤ R ∧ tr c (seedOfSeq c W τ) (W + r) ≠ τ (W + r))
    (Y : Nat) (hY : popcount Y ≤ B) :
    ¬ ∀ t, t < W₀ + (B + 1) * (R + 1) → tr c Y t = τ t := by
  intro hall
  let H := W₀ + (B + 1) * (R + 1)
  have hge := popcount_ge_of_bounded_overhang c τ W₀ R (B + 1) hbd (Nat.le_refl H)
  have heq := seedOfSeq_eq_mod c H Y τ hall
  have hle := popcount_mod_two_pow_le H Y
  rw [heq] at hge
  omega

/-- Arbitrary-span bounded-weight exclusion from bounded prefix overhang (`Rule30DrivenLeft.L` form). -/
theorem no_hasAtMostBlack_match_of_bounded_overhang (c τ : Nat → Bool) (W₀ R B : Nat)
    (hbd : ∀ W, W₀ ≤ W → W + R < W₀ + (B + 1) * (R + 1) →
      ∃ r, r ≤ R ∧ tr c (seedOfSeq c W τ) (W + r) ≠ τ (W + r))
    (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < W₀ + (B + 1) * (R + 1) ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ t := by
  let H := W₀ + (B + 1) * (R + 1)
  apply Classical.byContradiction
  intro hno
  have hall : ∀ t, t < H → tr c (enc (fun i => s (-1 - (i : Int))) H) t = τ t := by
    intro t ht
    rw [← L_col_m1_eq_tr_enc c s ht]
    exact Classical.byContradiction fun hne => hno ⟨t, ht, hne⟩
  exact no_popcount_le_match_of_bounded_overhang c τ W₀ R B hbd
    (enc (fun i => s (-1 - (i : Int))) H) (popcount_enc_le hs H) hall

/-- Contrapositive overhang-density dichotomy: if `popcount (seedOfSeq c (W₀ + m * (R + 1)) τ) < m`,
then some `W`-bit prefix seed with `W₀ ≤ W` and `W + R < W₀ + m * (R + 1)` matches `τ` across at
least `W + R + 1` ticks in both `tr` and `Rule30DrivenLeft.L`. -/
theorem exists_overhang_of_popcount_lt (c τ : Nat → Bool) (W₀ R m : Nat)
    (hlt : popcount (seedOfSeq c (W₀ + m * (R + 1)) τ) < m) :
    ∃ W, W₀ ≤ W ∧ W + R < W₀ + m * (R + 1) ∧
      (∀ t, t ≤ W + R → tr c (seedOfSeq c W τ) t = τ t) ∧
      (∀ t, t ≤ W + R →
        Rule30DrivenLeft.L c (startOf (seedOfSeq c W τ)) t (-1) = τ t) := by
  apply Classical.byContradiction
  intro hno
  have hbd : ∀ W, W₀ ≤ W → W + R < W₀ + m * (R + 1) →
      ∃ r, r ≤ R ∧ tr c (seedOfSeq c W τ) (W + r) ≠ τ (W + r) := by
    intro W hW1 hW2
    apply Classical.byContradiction
    intro hno_r
    apply hno
    refine ⟨W, hW1, hW2, ?_, ?_⟩
    · intro t ht
      by_cases htW : t < W
      · exact tr_seedOfSeq c W τ t htW
      · apply Classical.byContradiction
        intro hne
        apply hno_r
        refine ⟨t - W, by omega, ?_⟩
        rwa [show W + (t - W) = t by omega]
    · intro t ht
      rw [← tr_eq_L_col_m1]
      by_cases htW : t < W
      · exact tr_seedOfSeq c W τ t htW
      · apply Classical.byContradiction
        intro hne
        apply hno_r
        refine ⟨t - W, by omega, ?_⟩
        rwa [show W + (t - W) = t by omega]
  have hge := popcount_ge_of_bounded_overhang c τ W₀ R m hbd (Nat.le_refl _)
  omega

/-- Corollary connecting `Rule30SidewaysPairCeilings`: any `maxZ` pair-orbit zero-run ceiling
yields a linear popcount lower bound `H / (maxZ + 1) ≤ popcount (seedOfSeq c_φ H τ_φ)`. -/
theorem popcount_ge_div_of_pairOrbitMask_ceiling
    (q phaseMask pre per maxZ : Nat) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hchk : checkPairOrbitMaskCeiling q phaseMask (enc c q) (enc τ q) pre per maxZ = true)
    (φ : Nat) (hφ : φ < q) (hφm : phaseMask.testBit φ = true) (H : Nat) :
    H / (maxZ + 1) ≤ popcount (seedOfSeq (fun t => c (t + φ)) H (fun t => τ (t + φ))) := by
  let m := H / (maxZ + 1)
  have hm_le : 0 + m * (maxZ + 1) ≤ H := by
    have hdm := Nat.div_add_mod H (maxZ + 1)
    have hcomm : m * (maxZ + 1) = (maxZ + 1) * m := Nat.mul_comm _ _
    dsimp only [m] at hcomm ⊢
    omega
  apply popcount_ge_of_bounded_overhang (fun t => c (t + φ)) (fun t => τ (t + φ)) 0 maxZ m _ hm_le
  intro W _ _
  obtain ⟨r, hr, _, hflip, _, _⟩ :=
    all_horizon_first_disagreement_of_pairOrbitMask_ceiling q phaseMask pre per maxZ c τ hc hτ
      hchk φ hφ hφm W
  refine ⟨r, hr, ?_⟩
  rw [hflip]
  cases h : τ (W + r + φ) <;> simp [h]

/-! ### Section 2: Periodic pair-orbit linear weight floors -/

/-- Accumulate `true` bits at phase `φ` along `n` steps of `iterPairStep q` starting from `st`. -/
def orbitBitSum (q φ : Nat) (st : Nat × Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    orbitBitSum q φ st n + (if ((iterPairStep q n st).2).testBit φ then 1 else 0)

private theorem orbitBitSum_succ (q φ : Nat) (st : Nat × Nat) (n : Nat) :
    orbitBitSum q φ st (n + 1) =
      orbitBitSum q φ st n + (if ((iterPairStep q n st).2).testBit φ then 1 else 0) := rfl

/-- Split `orbitBitSum` across a sum of step counts along `iterPairStep q`. -/
theorem orbitBitSum_add (q φ : Nat) (st : Nat × Nat) (m : Nat) :
    ∀ n, orbitBitSum q φ st (m + n) =
      orbitBitSum q φ st m + orbitBitSum q φ (iterPairStep q m st) n
  | 0 => by simp [orbitBitSum]
  | n + 1 => by
    rw [show m + (n + 1) = (m + n) + 1 by omega, orbitBitSum_succ,
      orbitBitSum_add q φ st m n, orbitBitSum_succ, iterPairStep_add]
    omega

/-- Once `iterPairStep q` closes at `(pre, pre + per)`, each additional `per` steps past `pre`
adds the same single-cycle bit count at phase `φ`. -/
theorem orbitBitSum_periodic_add
    (q φ pre per : Nat) (st₀ : Nat × Nat)
    (hcyc : iterPairStep q (pre + per) st₀ = iterPairStep q pre st₀) :
    ∀ d, orbitBitSum q φ st₀ (pre + d + per) =
      orbitBitSum q φ st₀ (pre + d) + orbitBitSum q φ (iterPairStep q pre st₀) per := by
  intro d
  induction d with
  | zero =>
    rw [Nat.add_zero, orbitBitSum_add]
  | succ d ih =>
    have hstep_cyc : iterPairStep q (pre + d + per) st₀ = iterPairStep q (pre + d) st₀ := by
      rw [show pre + d + per = (pre + per) + d by omega, iterPairStep_add, hcyc, ← iterPairStep_add]
    rw [show pre + (d + 1) + per = (pre + d + per) + 1 by omega,
      show pre + (d + 1) = (pre + d) + 1 by omega,
      orbitBitSum_succ, orbitBitSum_succ, ih, hstep_cyc]
    omega

/-- Exact one-step popcount accumulation for `seedOfSeq` along a `q`-periodic pair-automaton orbit. -/
theorem popcount_seedOfSeq_succ_eq_pairStep
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (φ k : Nat) (hφ : φ < q) :
    popcount (seedOfSeq (fun t => c (t + φ)) (k + 1) (fun t => τ (t + φ))) =
      popcount (seedOfSeq (fun t => c (t + φ)) k (fun t => τ (t + φ))) +
        (if ((iterPairStep q k (enc c q, enc τ q)).2).testBit φ then 1 else 0) := by
  let cφ := fun t => c (t + φ)
  let τφ := fun t => τ (t + φ)
  have hlt : seedOfSeq cφ (k + 1) τφ < 2 ^ (k + 1) := seedOfSeq_lt cφ (k + 1) τφ
  have hmod_top : seedOfSeq cφ (k + 1) τφ % 2 ^ (k + 1) = seedOfSeq cφ (k + 1) τφ :=
    Nat.mod_eq_of_lt hlt
  have hpre : seedOfSeq cφ (k + 1) τφ % 2 ^ k = seedOfSeq cφ k τφ :=
    seedOfSeq_prefix_consistent cφ k 1 τφ
  have hsucc := popcount_mod_two_pow_succ (seedOfSeq cφ (k + 1) τφ) k
  rw [hmod_top, hpre] at hsucc
  rw [hsucc, iterPairStep_snd_testBit_eq_seedOfSeq q hq c τ hc hτ k φ (k + 1) hφ (Nat.lt_succ_self k)]

/-- The Hamming weight of the `H`-step reconstructed seed `seedOfSeq c_φ H τ_φ` equals `orbitBitSum`
at phase `φ` along `iterPairStep q`. -/
theorem popcount_seedOfSeq_eq_orbitBitSum
    (q : Nat) (hq : 0 < q) (c τ : Nat → Bool)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (φ : Nat) (hφ : φ < q) :
    ∀ H, popcount (seedOfSeq (fun t => c (t + φ)) H (fun t => τ (t + φ))) =
      orbitBitSum q φ (enc c q, enc τ q) H
  | 0 => by simp [seedOfSeq, popcount_zero, orbitBitSum]
  | H + 1 => by
    rw [popcount_seedOfSeq_succ_eq_pairStep q hq c τ hc hτ φ H hφ,
      popcount_seedOfSeq_eq_orbitBitSum q hq c τ hc hτ φ hφ H]
    rfl

/-- General single-phase periodic orbit weight-floor theorem: if the `q`-bit sideways pair-automaton
orbit from `st₀ = (enc c q, enc τ q)` closes at `(pre, pre + per)`, one cycle has weight at least
`w` at phase `φ`, and the linear floor `w * H ≤ per * orbitBitSum q φ st₀ H + S` holds for all
`H ≤ pre + per`, then `w * H ≤ per * popcount (seedOfSeq c_φ H τ_φ) + S` holds for every `H`. -/
theorem pairOrbit_weightFloor_of_cycle
    (q φ pre per w S : Nat) (c τ : Nat → Bool)
    (hq : 0 < q) (hφ : φ < q) (hper : 0 < per)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hclose : iterPairStep q (pre + per) (enc c q, enc τ q) =
      iterPairStep q pre (enc c q, enc τ q))
    (hcycle : w ≤ orbitBitSum q φ (iterPairStep q pre (enc c q, enc τ q)) per)
    (hinit : ∀ H, H ≤ pre + per →
      w * H ≤ per * orbitBitSum q φ (enc c q, enc τ q) H + S)
    (H : Nat) :
    w * H ≤
      per * popcount (seedOfSeq (fun t => c (t + φ)) H (fun t => τ (t + φ))) + S := by
  rw [popcount_seedOfSeq_eq_orbitBitSum q hq c τ hc hτ φ hφ H]
  induction H using Nat.strongRecOn with
  | ind H ih =>
    by_cases hle : H ≤ pre + per
    · exact hinit H hle
    · have hprev := ih (H - per) (by omega)
      have hadd := orbitBitSum_periodic_add q φ pre per (enc c q, enc τ q) hclose
        (H - per - pre)
      rw [show pre + (H - per - pre) + per = H by omega,
        show pre + (H - per - pre) = H - per by omega] at hadd
      have hmul_wt :
          w * per ≤ per * orbitBitSum q φ (iterPairStep q pre (enc c q, enc τ q)) per := by
        rw [Nat.mul_comm w per]
        exact Nat.mul_le_mul_left per hcycle
      have hH_split : w * H = w * (H - per) + w * per := by
        rw [← Nat.mul_add, show H - per + per = H by omega]
      rw [hH_split, hadd, Nat.mul_add]
      omega

/-- Zero-search cycle-weight corollary: orbit closure and cycle weight `w` alone imply the linear
floor `w * H ≤ per * popcount (seedOfSeq c_φ H τ_φ) + w * (pre + per)` for every `H : Nat`. -/
theorem pairOrbit_weightFloor_of_cycleWeight
    (q φ pre per w : Nat) (c τ : Nat → Bool)
    (hq : 0 < q) (hφ : φ < q) (hper : 0 < per)
    (hc : ∀ t, c (t + q) = c t) (hτ : ∀ t, τ (t + q) = τ t)
    (hclose : iterPairStep q (pre + per) (enc c q, enc τ q) =
      iterPairStep q pre (enc c q, enc τ q))
    (hcycle : w ≤ orbitBitSum q φ (iterPairStep q pre (enc c q, enc τ q)) per)
    (H : Nat) :
    w * H ≤
      per * popcount (seedOfSeq (fun t => c (t + φ)) H (fun t => τ (t + φ))) +
        w * (pre + per) :=
  pairOrbit_weightFloor_of_cycle q φ pre per w (w * (pre + per)) c τ hq hφ hper hc hτ hclose
    hcycle (fun _ hH => Nat.le_trans (Nat.mul_le_mul_left w hH) (Nat.le_add_left _ _)) H

/-- Universal unbounded-budget (`∀ B : Nat`) arbitrary-span breakdown from any linear popcount floor
(`tr` modulo-truncation form). -/
theorem no_popcount_mod_le_match_of_weightFloor
    (c τ : Nat → Bool) (per minPerWt maxSlack : Nat)
    (hminPos : 0 < minPerWt)
    (hfloor : ∀ H : Nat, minPerWt * H ≤ per * popcount (seedOfSeq c H τ) + maxSlack)
    (B Y : Nat)
    (hY : popcount (Y % 2 ^ ((per * B + maxSlack) / minPerWt + 1)) ≤ B) :
    ¬ ∀ t, t < (per * B + maxSlack) / minPerWt + 1 → tr c Y t = τ t := by
  intro hall
  let H := (per * B + maxSlack) / minPerWt + 1
  have h1 := hfloor H
  have heq := seedOfSeq_eq_mod c H Y τ hall
  rw [heq] at h1
  have hmul : per * popcount (Y % 2 ^ H) ≤ per * B := Nat.mul_le_mul_left per hY
  have hdiv := Nat.div_add_mod (per * B + maxSlack) minPerWt
  have hmod : (per * B + maxSlack) % minPerWt < minPerWt := Nat.mod_lt _ hminPos
  have hlt : per * B + maxSlack < minPerWt * H := by
    dsimp only [H]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Universal unbounded-budget (`∀ B : Nat`) arbitrary-span breakdown from any linear popcount floor
(`tr` form). -/
theorem no_popcount_le_match_of_weightFloor
    (c τ : Nat → Bool) (per minPerWt maxSlack : Nat)
    (hminPos : 0 < minPerWt)
    (hfloor : ∀ H : Nat, minPerWt * H ≤ per * popcount (seedOfSeq c H τ) + maxSlack)
    (B Y : Nat) (hY : popcount Y ≤ B) :
    ∃ t, t < (per * B + maxSlack) / minPerWt + 1 ∧ tr c Y t ≠ τ t := by
  apply Classical.byContradiction
  intro hno
  apply no_popcount_mod_le_match_of_weightFloor c τ per minPerWt maxSlack hminPos hfloor B Y
    (Nat.le_trans (popcount_mod_two_pow_le _ Y) hY)
  intro t ht
  exact Classical.byContradiction fun hne => hno ⟨t, ht, hne⟩

/-- Universal unbounded-budget (`∀ B : Nat`) arbitrary-span breakdown from any linear popcount floor
(`Rule30DrivenLeft.L` / `HasAtMostBlack` form, no leftmost-support bound). -/
theorem no_hasAtMostBlack_match_of_weightFloor
    (c τ : Nat → Bool) (per minPerWt maxSlack : Nat)
    (hminPos : 0 < minPerWt)
    (hfloor : ∀ H : Nat, minPerWt * H ≤ per * popcount (seedOfSeq c H τ) + maxSlack)
    (B : Nat) (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < (per * B + maxSlack) / minPerWt + 1 ∧ Rule30DrivenLeft.L c s t (-1) ≠ τ t := by
  let H := (per * B + maxSlack) / minPerWt + 1
  obtain ⟨t, ht, hne⟩ :=
    no_popcount_le_match_of_weightFloor c τ per minPerWt maxSlack hminPos hfloor B
      (enc (fun i => s (-1 - (i : Int))) H) (popcount_enc_le hs H)
  refine ⟨t, ht, ?_⟩
  rw [L_col_m1_eq_tr_enc c s ht]
  exact hne

/-- Universal unbounded-budget (`∀ B : Nat`) arbitrary-span zero-boundary breakdown from any linear
popcount floor (`Rule30ZeroBoundary.zrow` / `HasAtMostBlackRow` form). -/
theorem no_zrow_hasAtMostBlackRow_match_of_weightFloor
    (τ : Nat → Bool) (per minPerWt maxSlack : Nat)
    (hminPos : 0 < minPerWt)
    (hfloor : ∀ H : Nat,
      minPerWt * H ≤ per * popcount (seedOfSeq (fun _ => false) H τ) + maxSlack)
    (B : Nat) (L : Nat → Bool) (hL : HasAtMostBlackRow B L) :
    ∃ t, t < (per * B + maxSlack) / minPerWt + 1 ∧ Rule30ZeroBoundary.zrow L t 1 ≠ τ t := by
  let s : Int → Bool := fun p => if p < 0 then L (-p).toNat else false
  let H := (per * B + maxSlack) / minPerWt + 1
  obtain ⟨t, ht, hne⟩ :=
    no_popcount_le_match_of_weightFloor (fun _ => false) τ per minPerWt maxSlack hminPos hfloor B
      (enc (fun i => s (-1 - (i : Int))) H) (popcount_enc_le hL H)
  refine ⟨t, ht, ?_⟩
  rw [← L_col_m1_eq_tr_enc (fun _ => false) s ht] at hne
  have hz := L_eq_zrow s t 1 (Nat.le_refl 1)
  rw [show -((1 : Nat) : Int) = -1 by rfl] at hz
  rw [hz] at hne
  have hcongr : Rule30ZeroBoundary.zrow (fun j => s (-(j : Int))) t 1 =
      Rule30ZeroBoundary.zrow L t 1 := by
    apply zrow_congr
    intro j hj
    dsimp only [s]
    rw [ite_eq_left (by omega), show (- -(j : Int)).toNat = j by omega]
  rw [hcongr] at hne
  exact hne

/-! ### Section 3: Coupled two-sided Rule 30 evolutions (`Rule30Realization.evol x`) and right-trap bridges -/

/-- Effective boundary step for any two-sided Rule 30 evolution `Rule30Realization.evol x`:
column `-1` sees column `0` only through `evol x t 0 && evol x (t + 1) 0`. -/
theorem evol_effective_step (x : Int → Bool) (t : Nat) :
    evol x (t + 1) (-1) = Rule30Jen.rule (evol x t (-2)) (evol x t (-1))
      (evol x t 0 && evol x (t + 1) 0) := by
  have hm1 : evol x (t + 1) (-1) = Rule30Jen.rule (evol x t (-2)) (evol x t (-1)) (evol x t 0) := rfl
  have h0 : evol x (t + 1) 0 = Rule30Jen.rule (evol x t (-1)) (evol x t 0) (evol x t 1) := rfl
  rw [hm1, h0]
  unfold Rule30Jen.rule
  cases evol x t (-2) <;> cases evol x t (-1) <;> cases evol x t 0 <;> cases evol x t 1 <;> rfl

/-- General effective-boundary coupling: for any two-sided Rule 30 evolution `evol x` and any base
tick `t₀`, the negative half-line `{p < 0}` from `t₀` on equals the driven left half
`Rule30DrivenLeft.L` under the effective boundary driver
`j ↦ evol x (t₀ + j) 0 && evol x (t₀ + j + 1) 0`. -/
theorem evol_left_eq_L_effective (x : Int → Bool) (t₀ : Nat) :
    ∀ (k : Nat) (p : Int), p < 0 →
      Rule30DrivenLeft.L (fun j => evol x (t₀ + j) 0 && evol x (t₀ + j + 1) 0)
        (fun q => evol x t₀ q) k p = evol x (t₀ + k) p
  | 0, p, hp => by
    rw [L_zero hp, Nat.add_zero]
  | k + 1, p, hp => by
    rw [L_succ hp,
      evol_left_eq_L_effective x t₀ k (p - 1) (by omega),
      evol_left_eq_L_effective x t₀ k p hp]
    by_cases h1 : p = -1
    · subst h1
      rw [show (-1 : Int) + 1 = 0 by rfl, L_col0, show t₀ + (k + 1) = (t₀ + k) + 1 by omega,
        evol_effective_step x (t₀ + k), show (-1 : Int) - 1 = -2 by rfl]
    · rw [evol_left_eq_L_effective x t₀ k (p + 1) (by omega),
        show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
      rfl

/-- Driver locality on `Rule30DrivenLeft.L`: two drivers agreeing on steps `< k` produce identical
states at step `k`. -/
private theorem L_driver_congr (s : Int → Bool) {c₁ c₂ : Nat → Bool} :
    ∀ (k : Nat), (∀ j, j < k → c₁ j = c₂ j) →
      ∀ (p : Int), p < 0 → Rule30DrivenLeft.L c₁ s k p = Rule30DrivenLeft.L c₂ s k p
  | 0, _, p, hp => by rw [L_zero hp, L_zero hp]
  | k + 1, h, p, hp => by
    rw [L_succ hp, L_succ hp,
      L_driver_congr s k (fun j hj => h j (by omega)) (p - 1) (by omega),
      L_driver_congr s k (fun j hj => h j (by omega)) p hp]
    congr 1
    by_cases h1 : p + 1 < 0
    · exact L_driver_congr s k (fun j hj => h j (by omega)) (p + 1) h1
    · have hp0 : p + 1 = 0 := by omega
      rw [hp0, L_col0, L_col0]
      exact h k (Nat.lt_succ_self k)

/-! #### 3.1 Period-3 `001` and `011` two-sided trap entry (universal `q = 3` weight bound) -/

private theorem ether_001_col1_values :
    ((9278 : Nat).testBit 0 = false) ∧
    ((Rule30DrivenPrefix.step true (Rule30DrivenPrefix.step false 9278)).testBit 0 = false) ∧
    ((12831 : Nat).testBit 0 = true) ∧
    ((Rule30DrivenPrefix.step true (Rule30DrivenPrefix.step false 12831)).testBit 0 = false) := by
  decide

private theorem col1_phase2_of_code14 {F : Nat → Nat → Bool} (hF : Rule30Ether.IsR30 F)
    {t c : Nat} (h0 : F t 0 = false) (h1 : F (t + 1) 0 = true) (hc : code F t 14 = c) :
    F (t + 2) 1 = (Rule30DrivenPrefix.step true (Rule30DrivenPrefix.step false c)).testBit 0 := by
  have f0 : Fits F t c 14 := by
    rw [← hc]
    exact fits_code F t 14
  have f1 : Fits F (t + 1) (Rule30DrivenPrefix.step false c) 13 := fits_step hF h0 f0
  have f2 : Fits F (t + 2) (Rule30DrivenPrefix.step true (Rule30DrivenPrefix.step false c)) 12 :=
    fits_step hF h1 f1
  exact (f2 0 (by omega)).symm

/-- Universal sparse-left all-`B` two-sided `trap001` entry: derived directly
from `Rule30SidewaysLinearPeriodBounds.periodic_target_disagreement_of_left_weight_le_linear` at
`q = 3` (`linearPeriodBound 3 = 5`). For any two-sided evolution `Rule30Realization.evol x` (no
support assumption on `{p > 0}`), if column `0` follows `false, true, false` for
`N = 16 + (5 * (B + 1) + 2) / 3` periods from tick `t` and the negative half-line at tick `t + 24`
has at most `B` black cells (arbitrary spatial span), then the 14-cell positive window at tick
`t + 3 * N` lies in `Rule30PeriodThreeEntryTables.trap001`. -/
theorem bounded_left_weight_enters_trap001 (x : Int → Bool)
    (B t : Nat)
    (hd : Drive (rightFilm x) false true false t (16 + (5 * (B + 1) + 2) / 3))
    (hleft : HasAtMostBlack B (fun p => evol x (t + 24) p)) :
    InTrap trap001 (rightFilm x) (t + 3 * (16 + (5 * (B + 1) + 2) / 3)) := by
  let q := (5 * (B + 1) + 2) / 3
  have h3q : 5 * (B + 1) ≤ 3 * q := by dsimp only [q]; omega
  apply Classical.byContradiction
  intro hno
  have hF := rightFilm_isR30 x
  have hout := outside_001 hF hd hno
  have heff_zero : ∀ j, j < 3 * q → (evol x (t + 24 + j) 0 && evol x (t + 24 + j + 1) 0) = false := by
    intro j hj
    let i := j / 3
    have hi : 8 + i < 16 + q := by omega
    obtain ⟨d0, _, d2⟩ := hd (8 + i) hi
    have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have e0 : t + 24 + j = t + 3 * (8 + i) := by omega
      rw [e0]
      change (rightFilm x (t + 3 * (8 + i)) 0 && rightFilm x (t + 3 * (8 + i) + 1) 0) = false
      rw [d0]; rfl
    · have e0 : t + 24 + j = t + 3 * (8 + i) + 1 := by omega
      rw [e0]
      change (rightFilm x (t + 3 * (8 + i) + 1) 0 && rightFilm x (t + 3 * (8 + i) + 2) 0) = false
      rw [d2]; simp
    · have e0 : t + 24 + j = t + 3 * (8 + i) + 2 := by omega
      rw [e0, show t + 3 * (8 + i) + 2 + 1 = t + 3 * (8 + i + 1) by omega]
      change (rightFilm x (t + 3 * (8 + i) + 2) 0 && rightFilm x (t + 3 * (8 + i + 1)) 0) = false
      rw [d2]; rfl
  have hL_zero : ∀ k, k < 3 * q →
      Rule30DrivenLeft.L (fun _ => false) (fun p => evol x (t + 24) p) k (-1) =
        evol x (t + 24 + k) (-1) := by
    intro k hk
    rw [← evol_left_eq_L_effective x (t + 24) k (-1) (by omega)]
    exact L_driver_congr (fun p => evol x (t + 24) p) k (fun j hj => (heff_zero j (by omega)).symm)
      (-1) (by omega)
  rcases hout with h9278 | h12831
  · obtain ⟨k, hk, hne⟩ := periodic_target_disagreement_of_left_weight_le_linear 3 (by decide)
      (fun _ => false) (target001OfGate [false]) (fun _ => rfl)
      (target001OfGate_periodic [false]) (Or.inr ⟨2, rfl⟩) 1 B
      (fun p => evol x (t + 24) p) hleft
    change k < 5 * (B + 1) at hk
    apply hne
    rw [hL_zero k (by omega)]
    let i := k / 3
    have hiq : i ≤ q := by omega
    have hi : 8 + i < 16 + q := by omega
    have hi1 : 8 + i + 1 < 16 + q := by omega
    obtain ⟨d0, d1, d2⟩ := hd (8 + i) hi
    obtain ⟨d0', _, _⟩ := hd (8 + i + 1) hi1
    have hcode := h9278 i hiq
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have ek : t + 24 + k = t + 24 + 3 * i := by omega
      rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
      have hc0 : evol x (t + 24 + 3 * i) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i) = t + 24 + 3 * i by omega] using d0
      have hc1 : evol x (t + 24 + 3 * i + 1) 0 = true := by
        simpa [rightFilm, show t + 3 * (8 + i) + 1 = t + 24 + 3 * i + 1 by omega] using d1
      have hr1 : evol x (t + 24 + 3 * i) (0 + 1) = false := by
        have hbit := cell_of_code hcode (j := 0) (by decide)
        simpa [rightFilm, ether_001_col1_values.1] using hbit
      rw [hc1, hc0, hr1]
      unfold target001OfGate
      rw [show (k + 1) % 3 = 1 by omega]
      simp [Nat.mod_one]
    · have ek : t + 24 + k = t + 24 + 3 * i + 1 := by omega
      rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
      have hc1 : evol x (t + 24 + 3 * i + 1) 0 = true := by
        simpa [rightFilm, show t + 3 * (8 + i) + 1 = t + 24 + 3 * i + 1 by omega] using d1
      have hc2 : evol x (t + 24 + 3 * i + 1 + 1) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i) + 2 = t + 24 + 3 * i + 1 + 1 by omega] using d2
      rw [hc2, hc1]
      unfold target001OfGate
      rw [show (k + 1) % 3 = 2 by omega]
      rfl
    · have ek : t + 24 + k = t + 24 + 3 * i + 2 := by omega
      rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
      have hc2 : evol x (t + 24 + 3 * i + 2) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i) + 2 = t + 24 + 3 * i + 2 by omega] using d2
      have hc3 : evol x (t + 24 + 3 * i + 2 + 1) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i + 1) = t + 24 + 3 * i + 2 + 1 by omega] using d0'
      have hr1 : evol x (t + 24 + 3 * i + 2) (0 + 1) = false := by
        have hstep2 := col1_phase2_of_code14 hF
          (by simpa [show t + 3 * (8 + i) = t + 24 + 3 * i by omega] using d0)
          (by simpa [show t + 3 * (8 + i) + 1 = t + 24 + 3 * i + 1 by omega] using d1) hcode
        simpa [rightFilm, ether_001_col1_values.2.1] using hstep2
      rw [hc3, hc2, hr1]
      unfold target001OfGate
      rw [show (k + 1) % 3 = 0 by omega]
      rfl
  · obtain ⟨k, hk, hne⟩ := periodic_target_disagreement_of_left_weight_le_linear 3 (by decide)
      (fun _ => false) (target001OfGate [true]) (fun _ => rfl)
      (target001OfGate_periodic [true]) (Or.inr ⟨2, rfl⟩) 1 B
      (fun p => evol x (t + 24) p) hleft
    change k < 5 * (B + 1) at hk
    apply hne
    rw [hL_zero k (by omega)]
    let i := k / 3
    have hiq : i ≤ q := by omega
    have hi : 8 + i < 16 + q := by omega
    have hi1 : 8 + i + 1 < 16 + q := by omega
    obtain ⟨d0, d1, d2⟩ := hd (8 + i) hi
    obtain ⟨d0', _, _⟩ := hd (8 + i + 1) hi1
    have hcode := h12831 i hiq
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have ek : t + 24 + k = t + 24 + 3 * i := by omega
      rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
      have hc0 : evol x (t + 24 + 3 * i) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i) = t + 24 + 3 * i by omega] using d0
      have hc1 : evol x (t + 24 + 3 * i + 1) 0 = true := by
        simpa [rightFilm, show t + 3 * (8 + i) + 1 = t + 24 + 3 * i + 1 by omega] using d1
      have hr1 : evol x (t + 24 + 3 * i) (0 + 1) = true := by
        have hbit := cell_of_code hcode (j := 0) (by decide)
        simpa [rightFilm, ether_001_col1_values.2.2.1] using hbit
      rw [hc1, hc0, hr1]
      unfold target001OfGate
      rw [show (k + 1) % 3 = 1 by omega]
      simp [Nat.mod_one]
    · have ek : t + 24 + k = t + 24 + 3 * i + 1 := by omega
      rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
      have hc1 : evol x (t + 24 + 3 * i + 1) 0 = true := by
        simpa [rightFilm, show t + 3 * (8 + i) + 1 = t + 24 + 3 * i + 1 by omega] using d1
      have hc2 : evol x (t + 24 + 3 * i + 1 + 1) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i) + 2 = t + 24 + 3 * i + 1 + 1 by omega] using d2
      rw [hc2, hc1]
      unfold target001OfGate
      rw [show (k + 1) % 3 = 2 by omega]
      rfl
    · have ek : t + 24 + k = t + 24 + 3 * i + 2 := by omega
      rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
      have hc2 : evol x (t + 24 + 3 * i + 2) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i) + 2 = t + 24 + 3 * i + 2 by omega] using d2
      have hc3 : evol x (t + 24 + 3 * i + 2 + 1) 0 = false := by
        simpa [rightFilm, show t + 3 * (8 + i + 1) = t + 24 + 3 * i + 2 + 1 by omega] using d0'
      have hr1 : evol x (t + 24 + 3 * i + 2) (0 + 1) = false := by
        have hstep2 := col1_phase2_of_code14 hF
          (by simpa [show t + 3 * (8 + i) = t + 24 + 3 * i by omega] using d0)
          (by simpa [show t + 3 * (8 + i) + 1 = t + 24 + 3 * i + 1 by omega] using d1) hcode
        simpa [rightFilm, ether_001_col1_values.2.2.2] using hstep2
      rw [hc3, hc2, hr1]
      unfold target001OfGate
      rw [show (k + 1) % 3 = 0 by omega]
      rfl

private theorem ether_011_col1_white : (142378952 : Nat).testBit 0 = false := by decide

/-- Universal sparse-left all-`B` two-sided `trap011` entry: derived directly
from `Rule30SidewaysLinearPeriodBounds.periodic_target_disagreement_of_left_weight_le_linear` at
`q = 3` (`linearPeriodBound 3 = 5`). For any two-sided evolution `Rule30Realization.evol x` (no
support assumption on `{p > 0}`), if column `0` follows `false, true, true` for
`N = 102 + (5 * (B + 1) + 2) / 3` periods from tick `t` and the negative half-line at tick `t + 153`
has at most `B` black cells (arbitrary spatial span), then the 14-cell positive window at tick
`t + 3 * N` lies in `Rule30PeriodThreeEntryTables.trap011`. -/
theorem bounded_left_weight_enters_trap011 (x : Int → Bool)
    (B t : Nat)
    (hd : Drive (rightFilm x) false true true t (102 + (5 * (B + 1) + 2) / 3))
    (hleft : HasAtMostBlack B (fun p => evol x (t + 153) p)) :
    InTrap trap011 (rightFilm x) (t + 3 * (102 + (5 * (B + 1) + 2) / 3)) := by
  let q := (5 * (B + 1) + 2) / 3
  have h3q : 5 * (B + 1) ≤ 3 * q := by dsimp only [q]; omega
  apply Classical.byContradiction
  intro hno
  have hF := rightFilm_isR30 x
  have hout := outside_011 hF hd hno
  have heff : ∀ j, j < 3 * q → (evol x (t + 153 + j) 0 && evol x (t + 153 + j + 1) 0) = drv011 j := by
    intro j hj
    let i := j / 3
    have hi : 51 + i < 102 + q := by omega
    have hi1 : 51 + i + 1 < 102 + q := by omega
    obtain ⟨d0, d1, d2⟩ := hd (51 + i) hi
    obtain ⟨d0', _, _⟩ := hd (51 + i + 1) hi1
    have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have e0 : t + 153 + j = t + 3 * (51 + i) := by omega
      rw [e0]
      change (rightFilm x (t + 3 * (51 + i)) 0 && rightFilm x (t + 3 * (51 + i) + 1) 0) = drv011 j
      rw [d0]
      unfold drv011; simp [hr]
    · have e0 : t + 153 + j = t + 3 * (51 + i) + 1 := by omega
      rw [e0]
      change (rightFilm x (t + 3 * (51 + i) + 1) 0 && rightFilm x (t + 3 * (51 + i) + 2) 0) = drv011 j
      rw [d1, d2]
      unfold drv011; simp [hr]
    · have e0 : t + 153 + j = t + 3 * (51 + i) + 2 := by omega
      rw [e0, show t + 3 * (51 + i) + 2 + 1 = t + 3 * (51 + i + 1) by omega]
      change (rightFilm x (t + 3 * (51 + i) + 2) 0 && rightFilm x (t + 3 * (51 + i + 1)) 0) = drv011 j
      rw [d2, d0']
      unfold drv011; simp [hr]
  obtain ⟨k, hk, hne⟩ := periodic_target_disagreement_of_left_weight_le_linear 3 (by decide)
    drv011 (target011OfGate [false]) (drv011_periodic 1)
    (target011OfGate_periodic [false]) (Or.inl ⟨1, rfl⟩) 0 B
    (fun p => evol x (t + 153) p) hleft
  change k < 5 * (B + 1) at hk
  apply hne
  simp only [Nat.add_zero]
  have hLk : Rule30DrivenLeft.L drv011 (fun p => evol x (t + 153) p) k (-1) =
      evol x (t + 153 + k) (-1) := by
    rw [← evol_left_eq_L_effective x (t + 153) k (-1) (by omega)]
    exact L_driver_congr (fun p => evol x (t + 153) p) k (fun j hj => (heff j (by omega)).symm)
      (-1) (by omega)
  rw [hLk]
  let i := k / 3
  have hiq : i ≤ q := by omega
  have hi : 51 + i < 102 + q := by omega
  have hi1 : 51 + i + 1 < 102 + q := by omega
  obtain ⟨d0, d1, d2⟩ := hd (51 + i) hi
  obtain ⟨d0', _, _⟩ := hd (51 + i + 1) hi1
  have hcode := hout i hiq
  have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have ek : t + 153 + k = t + 153 + 3 * i := by omega
    rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
    have hc0 : evol x (t + 153 + 3 * i) 0 = false := by
      simpa [rightFilm, show t + 3 * (51 + i) = t + 153 + 3 * i by omega] using d0
    have hc1 : evol x (t + 153 + 3 * i + 1) 0 = true := by
      simpa [rightFilm, show t + 3 * (51 + i) + 1 = t + 153 + 3 * i + 1 by omega] using d1
    have hr1 : evol x (t + 153 + 3 * i) (0 + 1) = false := by
      have hbit := cell_of_code hcode (j := 0) (by decide)
      simpa [rightFilm, ether_011_col1_white] using hbit
    rw [hc1, hc0, hr1]
    unfold target011OfGate
    rw [hr]
    simp [Nat.mod_one]
  · have ek : t + 153 + k = t + 153 + 3 * i + 1 := by omega
    rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
    have hc1 : evol x (t + 153 + 3 * i + 1) 0 = true := by
      simpa [rightFilm, show t + 3 * (51 + i) + 1 = t + 153 + 3 * i + 1 by omega] using d1
    have hc2 : evol x (t + 153 + 3 * i + 1 + 1) 0 = true := by
      simpa [rightFilm, show t + 3 * (51 + i) + 2 = t + 153 + 3 * i + 1 + 1 by omega] using d2
    rw [hc2, hc1]
    unfold target011OfGate
    rw [hr]; rfl
  · have ek : t + 153 + k = t + 153 + 3 * i + 2 := by omega
    rw [ek, show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0]
    have hc2 : evol x (t + 153 + 3 * i + 2) 0 = true := by
      simpa [rightFilm, show t + 3 * (51 + i) + 2 = t + 153 + 3 * i + 2 by omega] using d2
    have hc3 : evol x (t + 153 + 3 * i + 2 + 1) 0 = false := by
      simpa [rightFilm, show t + 3 * (51 + i + 1) = t + 153 + 3 * i + 2 + 1 by omega] using d0'
    rw [hc3, hc2]
    unfold target011OfGate
    rw [hr]; rfl

/-! #### 3.2 Period-2 (`altCol`) two-sided right-gate exclusions -/

/-- Under a finite window of alternating column `0` (`altCol`) starting at tick `t₀`, the negative
half-line `{p < 0}` of `evol x` evolves as the zero-driven left half `Rule30DrivenLeft.L (fun _ => false)`,
and column `-1` is black at even offsets and the complement of column `1` at odd offsets. -/
theorem twoSided_altCol_left_coupling (x : Int → Bool)
    {t₀ H : Nat} (halt : ∀ j, j ≤ H → evol x (t₀ + j) 0 = altCol j) :
    (∀ k, k < H → Rule30DrivenLeft.L (fun _ => false) (fun p => evol x t₀ p) k (-1) =
      evol x (t₀ + k) (-1)) ∧
    (∀ k, k < H → k % 2 = 0 → evol x (t₀ + k) (-1) = true) ∧
    (∀ k, k < H → k % 2 = 1 → evol x (t₀ + k) (-1) = !(evol x (t₀ + k) 1)) := by
  have heff : ∀ j, j < H → (evol x (t₀ + j) 0 && evol x (t₀ + j + 1) 0) = false := by
    intro j hj
    rw [halt j (by omega), show t₀ + j + 1 = t₀ + (j + 1) by omega, halt (j + 1) (by omega)]
    unfold altCol
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp [h0, show (j + 1) % 2 = 1 by omega]
    · simp [h1]
  refine ⟨fun k hk => ?_, fun k hk heven => ?_, fun k hk hodd => ?_⟩
  · rw [← evol_left_eq_L_effective x t₀ k (-1) (by omega)]
    exact L_driver_congr (fun p => evol x t₀ p) k (fun j hj => (heff j (by omega)).symm) (-1) (by omega)
  · rw [show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0,
      halt k (by omega), show t₀ + k + 1 = t₀ + (k + 1) by omega, halt (k + 1) (by omega)]
    unfold altCol
    simp [heven, show (k + 1) % 2 = 1 by omega]
  · rw [show (-1 : Int) = 0 - 1 by rfl, evol_left x _ 0,
      halt k (by omega), show t₀ + k + 1 = t₀ + (k + 1) by omega, halt (k + 1) (by omega)]
    unfold altCol
    simp [hodd, show (k + 1) % 2 = 0 by omega]

/-- Generic two-sided Period-2 right-gate exclusion: for any `evol x` (arbitrary infinite right
half) with alternating column `0` over `0 .. H`, if the left half at `t₀` cannot match
`targetP2OfOddBits oddBits` over `0 ..< H`, then column `1` at odd ticks cannot match `!oddBits`. -/
theorem twoSided_altCol_no_oddGate_of_left_break (x : Int → Bool)
    {t₀ H : Nat} (oddBits : List Bool) (φ : Nat) (hφ : φ % 2 = 0)
    (halt : ∀ j, j ≤ H → evol x (t₀ + j) 0 = altCol j)
    (hbrk : ∃ k, k < H ∧
      Rule30DrivenLeft.L (fun _ => false) (fun p => evol x t₀ p) k (-1) ≠
        targetP2OfOddBits oddBits (k + φ)) :
    ∃ s, 2 * s + 1 < H ∧
      evol x (t₀ + (2 * s + 1)) 1 ≠
        !(oddBits.getD (((2 * s + 1 + φ) / 2) % oddBits.length) false) := by
  obtain ⟨hL, heven, hodd⟩ := twoSided_altCol_left_coupling x halt
  obtain ⟨k, hk, hne⟩ := hbrk
  rw [hL k hk] at hne
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · exfalso
    apply hne
    rw [heven k hk h0]
    unfold targetP2OfOddBits
    have : (k + φ) % 2 = 0 := by omega
    simp [this]
  · refine ⟨k / 2, by omega, ?_⟩
    intro heq
    apply hne
    have hk_eq : 2 * (k / 2) + 1 = k := by omega
    rw [hk_eq] at heq
    rw [hodd k hk h1, heq, Bool.not_not]
    unfold targetP2OfOddBits
    have hodd_sum : (k + φ) % 2 = 1 := by omega
    simp [hodd_sum]

/-- Any uniform aligned even-phase linear weight floor on `targetP2OfOddBits oddBits` yields an
all-`B` two-sided odd-gate breakdown before `(per * B + evenSlack) / minEvenWt + 1` ticks at every
shift `k < p`. -/
theorem evenPhaseWeightFloor_no_twoSided_oddGate
    (x : Int → Bool)
    {p per minEvenWt evenSlack : Nat} {oddBits : List Bool}
    (hlen : oddBits.length = p)
    (hminPos : 0 < minEvenWt)
    (hfloor : ∀ k, k < p → ∀ H : Nat,
      minEvenWt * H ≤
        per * popcount (seedOfSeq (fun _ => false) H
          (fun t => targetP2OfOddBits oddBits (t + 2 * k))) + evenSlack)
    (B t₀ k : Nat) (hk : k < p)
    (halt : ∀ j, j ≤ (per * B + evenSlack) / minEvenWt + 1 → evol x (t₀ + j) 0 = altCol j)
    (hleft : HasAtMostBlack B (fun q => evol x t₀ q)) :
    ∃ s, 2 * s + 1 < (per * B + evenSlack) / minEvenWt + 1 ∧
      evol x (t₀ + (2 * s + 1)) 1 ≠ !(oddBits.getD ((k + s) % p) false) := by
  have hbrk := no_hasAtMostBlack_match_of_weightFloor (fun _ => false)
    (fun t => targetP2OfOddBits oddBits (t + 2 * k)) per minEvenWt evenSlack hminPos
    (hfloor k hk) B (fun q => evol x t₀ q) hleft
  obtain ⟨s, hs, hne⟩ := twoSided_altCol_no_oddGate_of_left_break x oddBits (2 * k) (by omega)
    halt hbrk
  refine ⟨s, hs, ?_⟩
  rw [hlen, show (2 * s + 1 + 2 * k) / 2 = k + s by omega] at hne
  exact hne

/-! #### 3.3 Worked example (`decide`): `targetP2Gap4` (`q = 8, pre = 9, per = 7`) and 6:1 phase split -/

/-- Period-2 column-`-1` target with odd-tick bits `[false, true, true, true]` (`q = 8`). -/
def targetP2Gap4 : Nat → Bool := targetP2OfOddBits [false, true, true, true]

private theorem p2_gap4_orbit_close :
    iterPairStep 8 (9 + 7) (enc (fun _ => false) 8, enc targetP2Gap4 8) =
      iterPairStep 8 9 (enc (fun _ => false) 8, enc targetP2Gap4 8) := by
  decide

private theorem p2_gap4_cycle_weights :
    ∀ φ, φ < 8 →
      orbitBitSum 8 φ (iterPairStep 8 9 (enc (fun _ => false) 8, enc targetP2Gap4 8)) 7 =
        match φ with
        | 2 | 6 => 6
        | 3 | 7 => 1
        | _ => 3 := by
  decide

private theorem p2_gap4_all_phases_init :
    ∀ φ, φ < 8 → ∀ H, H ≤ 9 + 7 →
      H ≤ 7 * orbitBitSum 8 φ (enc (fun _ => false) 8, enc targetP2Gap4 8) H + 1 := by
  decide

private theorem p2_gap4_phase2_init :
    ∀ H, H ≤ 9 + 7 →
      6 * H ≤ 7 * orbitBitSum 8 2 (enc (fun _ => false) 8, enc targetP2Gap4 8) H + 18 := by
  decide

private theorem p2_gap4_phase3_prefix_weight :
    orbitBitSum 8 3 (enc (fun _ => false) 8, enc targetP2Gap4 8) 9 = 4 := by
  decide

/-- All-phase linear weight floor for `targetP2Gap4` (`H ≤ 7 * pop + 1`), sharpening the universal
`linearPeriodBound 8 = 15` steps-per-black-cell bound to `7`. -/
theorem p2_gap4_weight_floor (φ : Nat) (hφ : φ < 8) (H : Nat) :
    H ≤ 7 * popcount (seedOfSeq (fun _ => false) H (fun t => targetP2Gap4 (t + φ))) + 1 := by
  have hcyc : 1 ≤ orbitBitSum 8 φ (iterPairStep 8 9 (enc (fun _ => false) 8, enc targetP2Gap4 8)) 7 := by
    rw [p2_gap4_cycle_weights φ hφ]
    split <;> omega
  have h := pairOrbit_weightFloor_of_cycle 8 φ 9 7 1 1 (fun _ => false) targetP2Gap4
    (by decide) hφ (by decide) (fun _ => rfl)
    (targetP2OfOddBits_periodic [false, true, true, true])
    p2_gap4_orbit_close hcyc (fun H' hH' => by simpa using p2_gap4_all_phases_init φ hφ H' hH') H
  simpa using h

/-- All-phase zero-boundary breakdown for `targetP2Gap4` before tick `7 * B + 2`. -/
theorem p2_gap4_no_hasAtMostBlackRow_match (φ : Nat) (hφ : φ < 8)
    (B : Nat) (L : Nat → Bool) (hL : HasAtMostBlackRow B L) :
    ∃ t, t < 7 * B + 2 ∧ Rule30ZeroBoundary.zrow L t 1 ≠ targetP2Gap4 (t + φ) := by
  have h := no_zrow_hasAtMostBlackRow_match_of_weightFloor (fun t => targetP2Gap4 (t + φ))
    7 1 1 (by decide) (fun H => by simpa using p2_gap4_weight_floor φ hφ H) B L hL
  simpa [show (7 * B + 1) / 1 + 1 = 7 * B + 2 by omega] using h

/-- All-phase driven-left breakdown for `targetP2Gap4` before tick `7 * B + 2`. -/
theorem p2_gap4_no_hasAtMostBlack_match (φ : Nat) (hφ : φ < 8)
    (B : Nat) (s : Int → Bool) (hs : HasAtMostBlack B s) :
    ∃ t, t < 7 * B + 2 ∧ Rule30DrivenLeft.L (fun _ => false) s t (-1) ≠ targetP2Gap4 (t + φ) := by
  have h := no_hasAtMostBlack_match_of_weightFloor (fun _ => false) (fun t => targetP2Gap4 (t + φ))
    7 1 1 (by decide) (fun H => by simpa using p2_gap4_weight_floor φ hφ H) B s hs
  simpa [show (7 * B + 1) / 1 + 1 = 7 * B + 2 by omega] using h

/-- High-density phase `φ = 2` of `targetP2Gap4` (`perWt = 6`, `per = 7`, `maxSlack = 18`). -/
theorem p2_gap4_phase2_weight_floor (H : Nat) :
    6 * H ≤ 7 * popcount (seedOfSeq (fun _ => false) H (fun t => targetP2Gap4 (t + 2))) + 18 := by
  have hcyc : 6 ≤ orbitBitSum 8 2 (iterPairStep 8 9 (enc (fun _ => false) 8, enc targetP2Gap4 8)) 7 := by
    rw [p2_gap4_cycle_weights 2 (by decide)]
    exact Nat.le_refl 6
  exact pairOrbit_weightFloor_of_cycle 8 2 9 7 6 18 (fun _ => false) targetP2Gap4
    (by decide) (by decide) (by decide) (fun _ => rfl)
    (targetP2OfOddBits_periodic [false, true, true, true])
    p2_gap4_orbit_close hcyc p2_gap4_phase2_init H

/-- High-density phase `φ = 2` breakdown before tick `(7 * B + 18) / 6 + 1`. -/
theorem p2_gap4_phase2_no_hasAtMostBlackRow_match
    (B : Nat) (L : Nat → Bool) (hL : HasAtMostBlackRow B L) :
    ∃ t, t < (7 * B + 18) / 6 + 1 ∧ Rule30ZeroBoundary.zrow L t 1 ≠ targetP2Gap4 (t + 2) :=
  no_zrow_hasAtMostBlackRow_match_of_weightFloor (fun t => targetP2Gap4 (t + 2))
    7 6 18 (by decide) p2_gap4_phase2_weight_floor B L hL

/-- Low-density phase `φ = 3` sharpness witness (`perWt = 1`, `per = 7`, 6:1 phase split against
phase `2`): for every `m : Nat`, the explicit finite seed
`Y := seedOfSeq (fun _ => false) (9 + 7 * m) (fun t => targetP2Gap4 (t + 3))` has Hamming
weight `m + 4` and matches `targetP2Gap4 (t + 3)` across all `9 + 7 * m` ticks. -/
theorem p2_gap4_phase3_low_weight_witness (m : Nat) :
    let Y := seedOfSeq (fun _ => false) (9 + 7 * m) (fun t => targetP2Gap4 (t + 3))
    popcount Y = m + 4 ∧
    (∀ t, t < 9 + 7 * m → tr (fun _ => false) Y t = targetP2Gap4 (t + 3)) ∧
    (∀ t, t < 9 + 7 * m → Rule30ZeroBoundary.zrow (IntegerForm.rowOfNat Y) t 1 = targetP2Gap4 (t + 3)) := by
  intro Y
  have hpop : popcount Y = m + 4 := by
    dsimp only [Y]
    rw [popcount_seedOfSeq_eq_orbitBitSum 8 (by decide) (fun _ => false) targetP2Gap4
      (fun _ => rfl) (targetP2OfOddBits_periodic [false, true, true, true]) 3 (by decide)]
    induction m with
    | zero => simpa using p2_gap4_phase3_prefix_weight
    | succ m ih =>
      have hadd := orbitBitSum_periodic_add 8 3 9 7
        (enc (fun _ => false) 8, enc targetP2Gap4 8)
        p2_gap4_orbit_close (7 * m)
      have hcyc3 : orbitBitSum 8 3 (iterPairStep 8 9 (enc (fun _ => false) 8, enc targetP2Gap4 8)) 7 = 1 :=
        p2_gap4_cycle_weights 3 (by decide)
      rw [show 9 + 7 * (m + 1) = 9 + 7 * m + 7 by omega, hadd, hcyc3, ih]
  refine ⟨hpop, ?_, ?_⟩
  · intro t ht
    exact tr_seedOfSeq (fun _ => false) (9 + 7 * m) (fun t => targetP2Gap4 (t + 3)) t ht
  · intro t ht
    rw [zrow_rowOfNat_eq_tr]
    exact tr_seedOfSeq (fun _ => false) (9 + 7 * m) (fun t => targetP2Gap4 (t + 3)) t ht

private theorem p2_gap4_evenPhase_init :
    ∀ k : Fin 4, ∀ H : Fin 17,
      3 * H.val ≤ 7 * orbitBitSum 8 (2 * k.val)
        (enc (fun _ => false) 8, enc targetP2Gap4 8) H.val + 1 := by
  decide

/-- Aligned even-phase linear weight floor for `targetP2Gap4` (`3 * H ≤ 7 * pop + 1`). -/
theorem p2_gap4_evenPhase_weight_floor (k : Nat) (hk : k < 4) (H : Nat) :
    3 * H ≤
      7 * popcount (seedOfSeq (fun _ => false) H (fun t => targetP2Gap4 (t + 2 * k))) + 1 := by
  have hcyc : 3 ≤ orbitBitSum 8 (2 * k)
      (iterPairStep 8 9 (enc (fun _ => false) 8, enc targetP2Gap4 8)) 7 := by
    rw [p2_gap4_cycle_weights (2 * k) (by omega)]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  exact pairOrbit_weightFloor_of_cycle 8 (2 * k) 9 7 3 1 (fun _ => false) targetP2Gap4
    (by decide) (by omega) (by decide) (fun _ => rfl)
    (targetP2OfOddBits_periodic [false, true, true, true])
    p2_gap4_orbit_close hcyc
    (fun H' hH' => p2_gap4_evenPhase_init ⟨k, hk⟩ ⟨H', by omega⟩) H

/-- All-`B` two-sided exclusion of the pure gap-4 period-2 right gate (`(7 * B + 1) / 3 + 1` ticks,
no support assumption on the right half and every aligned phase `φ ∈ {0, 2, 4, 6}`). -/
theorem bounded_left_weight_no_period2_gap4_gate (x : Int → Bool)
    (B t₀ φ : Nat) (hφ : φ < 8) (heven : φ % 2 = 0)
    (halt : ∀ j, j ≤ (7 * B + 1) / 3 + 1 → evol x (t₀ + j) 0 = altCol j)
    (hleft : HasAtMostBlack B (fun p => evol x t₀ p)) :
    ∃ s, 2 * s + 1 < (7 * B + 1) / 3 + 1 ∧
      evol x (t₀ + (2 * s + 1)) 1 ≠
        !(([false, true, true, true] : List Bool).getD (((2 * s + 1 + φ) / 2) % 4) false) := by
  obtain ⟨s, hs, hne⟩ := evenPhaseWeightFloor_no_twoSided_oddGate x (p := 4)
    (oddBits := [false, true, true, true]) (by decide) (by decide)
    p2_gap4_evenPhase_weight_floor B t₀ (φ / 2) (by omega) halt hleft
  refine ⟨s, hs, ?_⟩
  rw [show (2 * s + 1 + φ) / 2 = φ / 2 + s by omega]
  exact hne

end Rule30SidewaysLinearWeight
end Ruliology.CellularAutomata
