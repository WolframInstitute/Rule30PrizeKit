module

public import Ruliology.CellularAutomata.Rule30PeriodTwoQuintupleExclusions

/-!
# Pure-`{3, 5}` Period-2 Exclusions, Periodic `gate5` Impossibility on the Eastern Half-Plane, Two Self-Annihilating Gate-Trap Bridges, and 31-Word `NoSeed` / `ConjS4` Refinement

Building on `Rule30PeriodTwoQuintupleExclusions`, `Rule30PeriodTwoExclusions`, `Rule30GateTrap`,
`Rule30GateTrapWords`, `Rule30PeriodTwoWidth13`, and `Rule30PeriodTwoMass`, this module establishes:

1. Arbitrary-`R` local causal exclusions on the alternating-driven eastern half-plane `u R` for
   `s ≥ 1`, checked by the kernel on strips widened up to width 15 to 20 via bit-packed 4-successor
   odd-tick simulation (`insOdd4Fast`, `foldStep4Opt`, `widen1Fast`, `widen2Fast`, `runSched`) with
   `decide +kernel`, for every right half `R : Nat → Bool` (without `FinSupp` or `AltFrom T`):
   - `not_reads_353535353_of_pos` (strips widened from width 14 to 18), yielding
     `not_periodic_gate5_of_pos`: no right half `R : Nat → Bool` can sustain the period-8
     `[3, 5]` trace (`k % 8 = 0 ∨ k % 8 = 3`) from any `s ≥ 1`;
   - `not_reads_5353553_of_pos` (strips widened from width 13 to 15);
   - `not_reads_55555552_of_pos` (strips widened from width 13 to 18);
   - Fourteen companion arbitrary-`R` exclusions (widths 14 to 20) used as backward-extension
     branches under `AltFrom T`.
2. Two self-annihilating pure-`{3, 5}` gate-trap entry bridges for every right half `R` and `s ≥ 1`:
   - `reads_33535553_enters_trap` (strips widened from width 12 to 16, offset 32): reading
     `[3, 3, 5, 3, 5, 5, 5, 3]` forces `win R (2 * (s + 32) + 1) ∈ Rule30GateTrap.trap`;
   - `reads_3533335_enters_trap` (strips widened from width 15 to 19, plus 4 unconstrained double
     steps, offset 29): reading `[3, 5, 3, 3, 3, 3, 5]` forces
     `win R (2 * (s + 29) + 1) ∈ Rule30GateTrap.trap`.
   Because `[3, 3, 5, 3]` and `[3, 5, 3, 3]` are already excluded inside `Rule30GateTrap.trap` by
   `Rule30GateTrapWords.gap_words_of_entry`, each word is self-excluding after entry
   (`not_reads_33535553_from_trap`, `not_reads_3533335_from_trap`), yielding unconditional eventual
   exclusion (`eventually_not_reads_33535553`, `eventually_not_reads_3533335`) for every `R` and
   `¬ FinSupp (Psi R)` under `Q01Gap` (`not_finSupp_Psi_of_reads_33535553`,
   `not_finSupp_Psi_of_reads_3533335`).
3. `GE2` backward-extension reduction (`prev_gap_of_GE2`) and eight additional excluded gap words
   under `AltFrom T` beyond `twentyThreeExcludedGapWords` (`pure35FrontierGapWords`):
   - `[3, 5, 3, 5, 3, 5, 3]`, `[5, 3, 5, 3, 5, 5, 3]`, `[5, 3, 5, 3, 3, 3, 5]`,
     `[3, 3, 5, 3, 5, 5, 5, 3]`, `[3, 5, 3, 3, 3, 3, 5]`, `[3, 5, 5, 5, 5, 5, 3, 3]`,
     `[3, 5, 5, 5, 5, 5, 2]`, and `[5, 5, 5, 5, 5, 5, 5, 2]`.
4. Width-free 31-word `NoSeed`, linear mass-floor, and slope-4 reductions (`GE2Pure35Refined`,
   `NoSeedGE2Pure35Refined`, `MassFloorGE2Pure35Refined`, `ConjS4GE2Pure35Refined`):
   - Inclusion `GE2Pure35Refined_imp_GE2TwentyThreeWords` and the periodic `[3, 5]` separating trace
     witness `strict_refinement_GE2Pure35Refined_lt_GE2TwentyThreeWords` (`sepTraceGate5`, which
     lies in `GE2TwentyThreeWords` at every horizon `m` and fails `[3, 5, 3, 5, 3, 5, 3]` in
     `GE2Pure35Refined` at horizon `m = 28`).
   - Universal period-2 implications: `not_eventually_period_two_of_noSeed_GE2Pure35Refined`,
     `not_eventually_period_two_of_massFloor_GE2Pure35Refined`, and
     `not_eventually_period_two_of_conjS4_GE2Pure35Refined`.

`NoSeedGE2Pure35Refined`, `ConjS4GE2Pure35Refined`, `Q01Gap`, period 2, and Prize
Problems 1 to 3 remain open.
-/

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoPure35Exclusions

open Rule30Jen Rule30Prize Rule30PeriodTwo
open Rule30Ether (drv cell_eq_drv rowOf seg_congr)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u Psi)
open Rule30GateTrap (win trap trapCodes decode Q01Gap not_finSupp_Psi_of_Q01Gap)
open Rule30GateTrapWords (gapWord Reads)
open Rule30PeriodTwoWidth13 (tr GE2 GValid E2Run run run_succ delta pairOK gapOK NoSeedGE2
  prefixDet_GE2 rowNat tr_rowNat alt_guard alt_guard0 not_eventually_const exists_half
  noSeed_GE2_of_Q01)
open Rule30PeriodTwoExclusions (cellRight cell_eq_drv_altCol encOddW oddDstepW kickOfLeft
  AvoidsWordBefore)
open Rule30PeriodTwoQuintupleExclusions (twentyThreeExcludedGapWords GE2TwentyThreeWords
  NoSeedGE2TwentyThreeWords lang_GE2TwentyThreeWords)

/-! ### Section 1: Bit-Packed Odd-Tick Simulation, O(1) Bitset Widening, and Progressive Schedules -/

private theorem testBit_zero_eq (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_succ_eq (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ_inside]

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_nat_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem testBit_nat_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private theorem testBit_nat_land (a b i : Nat) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_shiftLeft_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
private theorem nat_shiftRight_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
private theorem nat_land_eq (a b : Nat) : Nat.land a b = (a &&& b) := rfl
private theorem nat_lor_eq (a b : Nat) : Nat.lor a b = (a ||| b) := rfl

private theorem testBit_nat_shiftLeft (a n i : Nat) :
    (Nat.shiftLeft a n).testBit i = (decide (n ≤ i) && a.testBit (i - n)) := by
  change (a <<< n).testBit i = _
  rw [Nat.testBit_shiftLeft]

private theorem testBit_nat_shiftRight (a n i : Nat) :
    (Nat.shiftRight a n).testBit i = a.testBit (n + i) := by
  change (a >>> n).testBit i = _
  rw [Nat.testBit_shiftRight]

private theorem shift1_eq_pow (n : Nat) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem nat_shift1_eq_pow (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n :=
  shift1_eq_pow n

private theorem land_pow2_sub1 (a k : Nat) : Nat.land a (Nat.shiftLeft 1 k - 1) = a % 2 ^ k := by
  rw [nat_shift1_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_nat_land, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

private theorem shiftL1_eq_mul2 (a : Nat) : (a <<< 1) = a * 2 := by
  rw [Nat.shiftLeft_eq]

private theorem shiftR1_eq_div2 (a : Nat) : (a >>> 1) = a / 2 := by
  rw [Nat.shiftRight_eq_div_pow]

private theorem nat_shiftL1_eq_mul2 (a : Nat) : Nat.shiftLeft a 1 = a * 2 :=
  shiftL1_eq_mul2 a

private theorem nat_shiftR1_eq_div2 (a : Nat) : Nat.shiftRight a 1 = a / 2 :=
  shiftR1_eq_div2 a

private theorem drv_step_pos (c R : Nat → Bool) (t p : Nat) :
    drv c R (t + 1) (p + 1) =
      bne (drv c R t p) (drv c R t (p + 1) || drv c R t (p + 2)) := rfl

private theorem encOddW_lt : ∀ (w : Nat) (row : Nat → Bool), encOddW w row < 2 ^ w
  | 0, _ => Nat.zero_lt_one
  | w + 1, row => by
    dsimp [encOddW]
    have ih := encOddW_lt w (fun p => row (p + 1))
    have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ']
    cases row 1 <;> simp <;> omega

private theorem testBit_encOddW : ∀ (w : Nat) (row : Nat → Bool) (i : Nat),
    (encOddW w row).testBit i = (decide (i < w) && row (i + 1))
  | 0, _, _ => by simp [encOddW]
  | w + 1, row, 0 => by dsimp [encOddW]; rw [testBit_zero_eq]; cases row 1 <;> simp
  | w + 1, row, i + 1 => by
    dsimp [encOddW]
    rw [testBit_succ_eq]
    have hdiv : ((if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))) / 2 =
        encOddW w (fun p => row (p + 1)) := by
      cases row 1 with
      | false => simp
      | true => simp; omega
    rw [hdiv, testBit_encOddW w]
    by_cases h : i < w <;> simp [h, show (i + 1 < w + 1) ↔ i < w by omega]

private theorem encOddW_mod_eq {W k : Nat} (hk : k ≤ W) (row : Nat → Bool) :
    encOddW W row % 2 ^ k = encOddW k row := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, testBit_encOddW, testBit_encOddW]
  by_cases hi : i < k
  · simp [hi, show i < W by omega]
  · simp [hi]

private theorem encOddW_succ_right : ∀ (w : Nat) (row : Nat → Bool),
    encOddW (w + 1) row = encOddW w row + (if row (w + 1) then 2 ^ w else 0)
  | 0, row => by simp [encOddW]
  | w + 1, row => by
    change (if row 1 then 1 else 0) + 2 * encOddW (w + 1) (fun p => row (p + 1)) =
      ((if row 1 then 1 else 0) + 2 * encOddW w (fun p => row (p + 1))) +
        (if row (w + 1 + 1) then 2 ^ (w + 1) else 0)
    rw [encOddW_succ_right w (fun p => row (p + 1)), Nat.pow_succ']
    cases row 1 <;> cases row (w + 1 + 1) <;> simp <;> omega

private theorem encOddW_drv_step2 (W : Nat) (R : Nat → Bool) (t : Nat) (ht : t % 2 = 1) :
    encOddW W (drv altCol R (t + 2)) =
      oddDstepW W (encOddW W (drv altCol R t))
        (drv altCol R t (W + 1)) (drv altCol R t (W + 2)) := by
  let u := encOddW W (drv altCol R t)
  let x1 := drv altCol R t (W + 1)
  let x2 := drv altCol R t (W + 2)
  let full := u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)
  have hfull_eq : full = encOddW (W + 2) (drv altCol R t) := by
    dsimp only [full, u, x1, x2]
    rw [shift1_eq_pow, shift1_eq_pow, encOddW_succ_right (W + 1), encOddW_succ_right W]
  have hev : ∀ i, i < W + 1 →
      ((Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))).testBit i =
        drv altCol R (t + 1) (i + 1) := by
    intro i hi
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    rw [hfull_eq, testBit_encOddW, testBit_encOddW]
    simp only [show i < W + 2 by omega, show i + 1 < W + 2 by omega, decide_true, Bool.true_and]
    rw [drv_step_pos]
    cases i with
    | zero =>
      rw [testBit_zero_eq, show (encOddW (W + 2) (drv altCol R t) * 2) % 2 = 0 by omega]
      have hc0 : drv altCol R t 0 = false := by
        rw [Rule30Ether.drv_col0]; simp [altCol, ht]
      rw [hc0]; rfl
    | succ j =>
      rw [testBit_succ_eq, show (encOddW (W + 2) (drv altCol R t) * 2) / 2 =
          encOddW (W + 2) (drv altCol R t) by omega, testBit_encOddW]
      simp only [show j < W + 2 by omega, decide_true, Bool.true_and]
  have h1 : encOddW W (drv altCol R (t + 2)) < 2 ^ W := encOddW_lt W _
  have h2 : oddDstepW W u x1 x2 < 2 ^ W := by
    unfold oddDstepW; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · rw [testBit_encOddW]
    simp only [hi, decide_true, Bool.true_and]
    unfold oddDstepW
    dsimp only
    let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
    change drv altCol R (t + 2) (i + 1) = ((Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W)).testBit i
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    rw [hev i (by omega), hev (i + 1) (by omega), show t + 2 = (t + 1) + 1 by omega, drv_step_pos]
    cases i with
    | zero =>
      rw [testBit_zero_eq]
      have hodd : (ev * 2 + 1) % 2 = 1 := by omega
      rw [hodd]
      have hc0 : drv altCol R (t + 1) 0 = true := by
        rw [Rule30Ether.drv_col0]; simp [altCol, show (t + 1) % 2 = 0 by omega]
      rw [hc0]; rfl
    | succ j =>
      rw [testBit_succ_eq]
      have hdiv : (ev * 2 + 1) / 2 = ev := by omega
      rw [hdiv, hev j (by omega)]
  · have hge : W ≤ i := Nat.not_lt.mp hi
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hge))]

private theorem oddDstepW_bit0_iff {W u : Nat} {x1 x2 : Bool} (hW : 3 ≤ W) :
    (oddDstepW W u x1 x2).testBit 0 = decide (u % 8 = 0) := by
  let full := u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)
  have hfull_bit : ∀ i, i < 3 → full.testBit i = u.testBit i := by
    intro i hi
    dsimp only [full]
    rw [shift1_eq_pow, shift1_eq_pow]
    have hpow1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
    have hm1 := Nat.testBit_mod_two_pow (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 ^ (W + 1) else 0)) W i
    have hm2 := Nat.testBit_mod_two_pow u W i
    simp only [show i < W by omega, decide_true, Bool.true_and] at hm1 hm2
    rw [← hm1, ← hm2]; congr 1; rw [hpow1]
    cases x1 <;> cases x2
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [Nat.add_mul_mod_self_right]
    · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      have e : u + 2 ^ W = u + 1 * 2 ^ W := by omega
      rw [e, Nat.add_mul_mod_self_right]
    · simp only [↓reduceIte]
      have e : u + 2 ^ W + 2 * 2 ^ W = u + 3 * 2 ^ W := by omega
      rw [e, Nat.add_mul_mod_self_right]
  unfold oddDstepW; dsimp only
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
  change ((Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W)).testBit 0 = _
  rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, Nat.testBit_mod_two_pow]
  simp only [show 0 < W by omega, decide_true, Bool.true_and]
  rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq, testBit_zero_eq]
  have hodd : (ev * 2 + 1) % 2 = 1 := by omega
  rw [hodd]; simp only [beq_self_eq_true]
  have hev0 : ev.testBit 0 = (u.testBit 0 || u.testBit 1) := by
    dsimp only [ev]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show 0 < W + 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq,
        testBit_zero_eq, show (full * 2) % 2 = 0 by omega, hfull_bit 0 (by decide), hfull_bit 1 (by decide)]
    simp
  have hev1 : ev.testBit 1 = bne (u.testBit 0) (u.testBit 1 || u.testBit 2) := by
    dsimp only [ev]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show 1 < W + 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq,
        testBit_succ_eq, show (full * 2) / 2 = full by omega,
        hfull_bit 0 (by decide), hfull_bit 1 (by decide), hfull_bit 2 (by decide)]
  rw [hev0, show (0 : Nat) + 1 = 1 from rfl, hev1]
  have hmod8 : u % 8 = (if u.testBit 0 then 1 else 0) + 2 * (if u.testBit 1 then 1 else 0) +
      4 * (if u.testBit 2 then 1 else 0) := by
    rw [testBit_zero_eq, testBit_of_div_pow u 1, testBit_of_div_pow u 2]
    have hlt : u % 8 < 8 := Nat.mod_lt u (by decide)
    have r0 : u % 2 = (u % 8) % 2 := by omega
    have r1 : (u / 2 ^ 1) % 2 = ((u % 8) / 2) % 2 := by simp only [Nat.pow_one]; omega
    have r2 : (u / 2 ^ 2) % 2 = ((u % 8) / 4) % 2 := by simp only [show (2 : Nat) ^ 2 = 4 from rfl]; omega
    rw [r0, r1, r2]
    rcases (by omega : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
        u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7) with
      h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  rw [hmod8]
  cases u.testBit 0 <;> cases u.testBit 1 <;> cases u.testBit 2 <;> decide

private theorem testBit_eq_of_lor_eq {m t k : Nat} (heq : Nat.lor m t = t) (hm : m.testBit k = true) :
    t.testBit k = true := by
  have hb := congrArg (fun x => x.testBit k) heq
  rw [testBit_nat_lor, hm, Bool.true_or] at hb
  exact hb.symm

/-- `keyW W u` rearranges `u < 2^W` so its top two bits sit in bits `0..1` and its low `W - 2`
bits sit in bits `2..W-1`. -/
private def keyW (W u : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (u % Nat.shiftLeft 1 (W - 2)) 2) (Nat.shiftRight u (W - 2))

private theorem keyW_lt {W u : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) : keyW W u < 2 ^ W := by
  unfold keyW
  rw [nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow, Nat.shiftLeft_eq, nat_shiftRight_eq, Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
    calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
  have hm : u % 2 ^ (W - 2) < 2 ^ (W - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd : u / 2 ^ (W - 2) < 4 := Nat.div_lt_of_lt_mul (by omega)
  rw [show (2 : Nat) ^ 2 = 4 from rfl]
  omega

private theorem keyW_decode {W u : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) :
    Nat.shiftRight (keyW W u) 2 + Nat.shiftLeft (keyW W u % 4) (W - 2) = u := by
  unfold keyW
  simp only [nat_add_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul,
      nat_shiftRight_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
  have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
    calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
  have hd : u / 2 ^ (W - 2) < 4 := Nat.div_lt_of_lt_mul (by omega)
  have h1 : (u % 2 ^ (W - 2) * 4 + u / 2 ^ (W - 2)) / 4 = u % 2 ^ (W - 2) := by
    rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < 4), Nat.div_eq_of_lt hd, Nat.add_zero]
  have h2 : (u % 2 ^ (W - 2) * 4 + u / 2 ^ (W - 2)) % 4 = u / 2 ^ (W - 2) := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  rw [h1, h2]
  have hdm := Nat.div_add_mod u (2 ^ (W - 2))
  rw [Nat.mul_comm] at hdm
  omega

private def top4LutLE : Nat := 0x5aa5124812cc5aed

private def insOdd4Fast (wm2 wm3 maskW1 maskW2 u acc : Nat) : Nat :=
  let ev0 := Nat.land (Nat.xor (Nat.shiftLeft u 1) (Nat.lor u (Nat.shiftRight u 1))) maskW1
  let v_lo := Nat.land (Nat.xor (Nat.add (Nat.shiftLeft ev0 1) 1) (Nat.lor ev0 (Nat.shiftRight ev0 1))) maskW2
  let idx := Nat.add (Nat.shiftLeft (Nat.shiftRight u wm2) 2) (Nat.land (Nat.shiftRight ev0 wm3) 3)
  let mask := Nat.land (Nat.shiftRight top4LutLE (Nat.shiftLeft idx 2)) 15
  Nat.lor acc (Nat.shiftLeft mask (Nat.shiftLeft v_lo 2))

private def top4Check (em2 em1 um2 um1 x1 x2 : Bool) : Bool :=
  let ew1 := bne um2 (um1 || x1)
  let ew  := bne um1 (x1 || x2)
  let om2 := bne em2 (em1 || ew1)
  let om1 := bne em1 (ew1 || ew)
  let idx := (if em2 then 1 else 0) + 2 * (if em1 then 1 else 0) +
             4 * (if um2 then 1 else 0) + 8 * (if um1 then 1 else 0)
  let bit := (if om2 then 1 else 0) + 2 * (if om1 then 1 else 0)
  ((Nat.shiftRight top4LutLE (Nat.shiftLeft idx 2)) % 16).testBit bit

private theorem top4Check_all :
    [false, true].all (fun em2 => [false, true].all (fun em1 =>
      [false, true].all (fun um2 => [false, true].all (fun um1 =>
        [false, true].all (fun x1 => [false, true].all (fun x2 =>
          top4Check em2 em1 um2 um1 x1 x2)))))) = true := by
  decide +kernel

private theorem mem_bools (b : Bool) : b ∈ [false, true] := by
  cases b <;> simp

private theorem top4LutLE_sound (em2 em1 um2 um1 x1 x2 : Bool) :
    let ew1 := bne um2 (um1 || x1)
    let ew  := bne um1 (x1 || x2)
    let om2 := bne em2 (em1 || ew1)
    let om1 := bne em1 (ew1 || ew)
    let idx := (if em2 then 1 else 0) + 2 * (if em1 then 1 else 0) +
               4 * (if um2 then 1 else 0) + 8 * (if um1 then 1 else 0)
    let bit := (if om2 then 1 else 0) + 2 * (if om1 then 1 else 0)
    ((Nat.shiftRight top4LutLE (Nat.shiftLeft idx 2)) % 16).testBit bit = true := by
  have h1 := List.all_eq_true.mp top4Check_all em2 (mem_bools em2)
  have h2 := List.all_eq_true.mp h1 em1 (mem_bools em1)
  have h3 := List.all_eq_true.mp h2 um2 (mem_bools um2)
  have h4 := List.all_eq_true.mp h3 um1 (mem_bools um1)
  have h5 := List.all_eq_true.mp h4 x1 (mem_bools x1)
  exact List.all_eq_true.mp h5 x2 (mem_bools x2)

private theorem insOdd4Fast_mono {wm2 wm3 m1 m2 u acc y : Nat} (h : acc.testBit y = true) :
    (insOdd4Fast wm2 wm3 m1 m2 u acc).testBit y = true := by
  unfold insOdd4Fast; dsimp only; rw [testBit_nat_lor, h]; rfl

private theorem insOdd4Fast_hits {W u acc : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) (x1 x2 : Bool) :
    (insOdd4Fast (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) u acc).testBit
      (keyW W (oddDstepW W u x1 x2)) = true := by
  let full := u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
  let v := oddDstepW W u x1 x2
  have hv_eq : v = (Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W) := rfl
  let ev0 := (Nat.xor (Nat.shiftLeft u 1) (Nat.lor u (Nat.shiftRight u 1))) % 2 ^ (W - 1)
  let v_lo := (Nat.xor (Nat.add (Nat.shiftLeft ev0 1) 1) (Nat.lor ev0 (Nat.shiftRight ev0 1))) % 2 ^ (W - 2)
  have hfull_bit : ∀ i, i < W + 2 →
      full.testBit i = if i < W then u.testBit i else if i = W then x1 else x2 := by
    intro i hi
    dsimp only [full]
    rw [shift1_eq_pow, shift1_eq_pow]
    have hpow1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
    by_cases hlt : i < W
    · simp only [hlt, ↓reduceIte]
      have hm1 := Nat.testBit_mod_two_pow (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 ^ (W + 1) else 0)) W i
      have hm2 := Nat.testBit_mod_two_pow u W i
      simp only [hlt, decide_true, Bool.true_and] at hm1 hm2
      rw [← hm1, ← hm2]; congr 1; rw [hpow1]
      cases x1 <;> cases x2
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [Nat.add_mul_mod_self_right]
      · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        have e : u + 2 ^ W = u + 1 * 2 ^ W := by omega
        rw [e, Nat.add_mul_mod_self_right]
      · simp only [↓reduceIte]
        have e : u + 2 ^ W + 2 * 2 ^ W = u + 3 * 2 ^ W := by omega
        rw [e, Nat.add_mul_mod_self_right]
    · simp only [hlt, ↓reduceIte]
      by_cases heqW : i = W
      · rw [heqW]; simp only [↓reduceIte]
        rw [testBit_of_div_pow, hpow1]
        have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
        have hdiv0 : u / 2 ^ W = 0 := Nat.div_eq_of_lt hu
        have hd : (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 * 2 ^ W else 0)) / 2 ^ W =
            (if x1 then 1 else 0) + (if x2 then 2 else 0) := by
          cases x1 <;> cases x2
          · simpa using hdiv0
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [Nat.add_mul_div_right u 2 hpos, hdiv0]
          · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have e : u + 2 ^ W = u + 1 * 2 ^ W := by omega
            rw [e, Nat.add_mul_div_right u 1 hpos, hdiv0]
          · simp only [↓reduceIte]
            have e : u + 2 ^ W + 2 * 2 ^ W = u + 3 * 2 ^ W := by omega
            rw [e, Nat.add_mul_div_right u 3 hpos, hdiv0]
        rw [hd]; cases x1 <;> cases x2 <;> decide
      · have hiW1 : i = W + 1 := by omega
        rw [hiW1]; simp only [show W + 1 ≠ W by omega, ↓reduceIte]
        rw [testBit_of_div_pow, hpow1]
        have hpos : 0 < 2 * 2 ^ W := by have := Nat.two_pow_pos W; omega
        have hd : (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 * 2 ^ W else 0)) / (2 * 2 ^ W) =
            if x2 then 1 else 0 := by
          cases x1 <;> cases x2
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact Nat.div_eq_of_lt (by omega)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have e : u + 2 * 2 ^ W = u + 1 * (2 * 2 ^ W) := by omega
            rw [e, Nat.add_mul_div_right _ 1 hpos, Nat.div_eq_of_lt (by omega)]
          · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            exact Nat.div_eq_of_lt (by omega)
          · simp only [↓reduceIte]
            have e : u + 2 ^ W + 2 * 2 ^ W = (u + 2 ^ W) + 1 * (2 * 2 ^ W) := by omega
            rw [e, Nat.add_mul_div_right _ 1 hpos, Nat.div_eq_of_lt (by omega)]
        rw [hd]; cases x2 <;> decide
  have hev_eq_ev0 : ∀ i, i < W - 1 → ev.testBit i = ev0.testBit i := by
    intro i hi
    dsimp only [ev, ev0]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp only [show i < W + 1 by omega, show i < W - 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, nat_shiftL1_eq_mul2, nat_shiftR1_eq_div2,
        testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
        ← testBit_succ_eq, ← testBit_succ_eq]
    have h0 : full.testBit i = u.testBit i := by rw [hfull_bit i (by omega)]; simp [show i < W by omega]
    have h1 : full.testBit (i + 1) = u.testBit (i + 1) := by rw [hfull_bit (i + 1) (by omega)]; simp [show i + 1 < W by omega]
    rw [h0, h1]
    cases i with
    | zero => rw [testBit_zero_eq, testBit_zero_eq]; simp
    | succ j =>
      rw [testBit_succ_eq (full * 2) j, testBit_succ_eq (u * 2) j,
          show (full * 2) / 2 = full by omega, show (u * 2) / 2 = u by omega, hfull_bit j (by omega)]
      simp [show j < W by omega]
  have hv_lo_eq : v % Nat.shiftLeft 1 (W - 2) = v_lo := by
    rw [nat_shift1_eq_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    dsimp only [v_lo]
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < W - 2
    · simp only [hi, decide_true, Bool.true_and]
      rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
      simp only [show i < W by omega, decide_true, Bool.true_and]
      rw [shiftL1_eq_mul2, shiftR1_eq_div2, nat_add_eq, nat_shiftL1_eq_mul2, nat_shiftR1_eq_div2,
          testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
          ← testBit_succ_eq, ← testBit_succ_eq,
          hev_eq_ev0 i (by omega), hev_eq_ev0 (i + 1) (by omega)]
      cases i with
      | zero => rw [testBit_zero_eq, testBit_zero_eq]; simp [show ∀ z, (z * 2 + 1) % 2 = 1 from fun _ => by omega]
      | succ j =>
        rw [testBit_succ_eq (ev * 2 + 1) j, testBit_succ_eq (ev0 * 2 + 1) j,
            show (ev * 2 + 1) / 2 = ev by omega, show (ev0 * 2 + 1) / 2 = ev0 by omega,
            hev_eq_ev0 j (by omega)]
    · simp [hi]
  have hev_W1 : ev.testBit (W - 1) = bne (u.testBit (W - 2)) (u.testBit (W - 1) || x1) := by
    dsimp only [ev]; rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W - 1 < W + 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (full * 2).testBit (W - 1) = full.testBit (W - 2) := by
      have hj : W - 1 = (W - 2) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (full * 2) / 2 = full by omega]
    rw [hmul, hfull_bit (W - 2) (by omega), hfull_bit (W - 1) (by omega),
        show W - 1 + 1 = W by omega, hfull_bit W (by omega)]
    simp [show W - 2 < W by omega, show W - 1 < W by omega]
  have hev_W : ev.testBit W = bne (u.testBit (W - 1)) (x1 || x2) := by
    dsimp only [ev]; rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W < W + 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (full * 2).testBit W = full.testBit (W - 1) := by
      have hj : W = (W - 1) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (full * 2) / 2 = full by omega]
    rw [hmul, hfull_bit (W - 1) (by omega), hfull_bit W (by omega), hfull_bit (W + 1) (by omega)]
    simp [show W - 1 < W by omega, show ¬ (W + 1 < W) by omega]
  have hv_W2 : v.testBit (W - 2) = bne (ev0.testBit (W - 3)) (ev0.testBit (W - 2) || ev.testBit (W - 1)) := by
    rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W - 2 < W by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (ev * 2 + 1).testBit (W - 2) = ev.testBit (W - 3) := by
      have hj : W - 2 = (W - 3) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (ev * 2 + 1) / 2 = ev by omega]
    rw [hmul, hev_eq_ev0 (W - 3) (by omega), hev_eq_ev0 (W - 2) (by omega), show W - 2 + 1 = W - 1 by omega]
  have hv_W1 : v.testBit (W - 1) = bne (ev0.testBit (W - 2)) (ev.testBit (W - 1) || ev.testBit W) := by
    rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W - 1 < W by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (ev * 2 + 1).testBit (W - 1) = ev.testBit (W - 2) := by
      have hj : W - 1 = (W - 2) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (ev * 2 + 1) / 2 = ev by omega]
    rw [hmul, hev_eq_ev0 (W - 2) (by omega), show W - 1 + 1 = W by omega]
  have htwo_bits : ∀ (n k : Nat),
      (Nat.shiftRight n k) % 4 = (if n.testBit k then 1 else 0) + 2 * (if n.testBit (k + 1) then 1 else 0) := by
    intro n k
    change (n >>> k) % 4 = _
    rw [Nat.shiftRight_eq_div_pow, testBit_of_div_pow, testBit_of_div_pow, Nat.pow_succ,
        ← Nat.div_div_eq_div_mul]
    have hq4 : n / 2 ^ k % 4 < 4 := Nat.mod_lt _ (by decide)
    have hr0 : n / 2 ^ k % 2 = (n / 2 ^ k % 4) % 2 := by omega
    have hr1 : n / 2 ^ k / 2 % 2 = (n / 2 ^ k % 4) / 2 % 2 := by omega
    rw [hr0, hr1]
    rcases (by omega : n / 2 ^ k % 4 = 0 ∨ n / 2 ^ k % 4 = 1 ∨ n / 2 ^ k % 4 = 2 ∨ n / 2 ^ k % 4 = 3) with
      h | h | h | h <;> rw [h] <;> decide
  have hv_lt : v < 2 ^ W := by
    rw [hv_eq, shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  have hu_hi : Nat.shiftRight u (W - 2) = (if u.testBit (W - 2) then 1 else 0) + 2 * (if u.testBit (W - 1) then 1 else 0) := by
    have hlt4 : Nat.shiftRight u (W - 2) < 4 := by
      change u >>> (W - 2) < 4
      rw [Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hm : (Nat.shiftRight u (W - 2)) % 4 = Nat.shiftRight u (W - 2) := Nat.mod_eq_of_lt hlt4
    rw [← hm, htwo_bits u (W - 2), show W - 2 + 1 = W - 1 by omega]
  have hv_hi : Nat.shiftRight v (W - 2) = (if v.testBit (W - 2) then 1 else 0) + 2 * (if v.testBit (W - 1) then 1 else 0) := by
    have hlt4 : Nat.shiftRight v (W - 2) < 4 := by
      change v >>> (W - 2) < 4
      rw [Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hm : (Nat.shiftRight v (W - 2)) % 4 = Nat.shiftRight v (W - 2) := Nat.mod_eq_of_lt hlt4
    rw [← hm, htwo_bits v (W - 2), show W - 2 + 1 = W - 1 by omega]
  have hev0_hi : (Nat.shiftRight ev0 (W - 3)) % 4 =
      (if ev0.testBit (W - 3) then 1 else 0) + 2 * (if ev0.testBit (W - 2) then 1 else 0) := by
    rw [htwo_bits ev0 (W - 3), show W - 3 + 1 = W - 2 by omega]
  unfold insOdd4Fast keyW; dsimp only
  have hland3 : ∀ x, Nat.land x 3 = x % 4 := fun x => land_pow2_sub1 x 2
  have hland15 : ∀ x, Nat.land x 15 = x % 16 := fun x => land_pow2_sub1 x 4
  rw [land_pow2_sub1, land_pow2_sub1, hland3, hland15]
  rw [hv_lo_eq, testBit_nat_lor, testBit_nat_shiftLeft, nat_add_eq]
  have hge : Nat.shiftLeft v_lo 2 ≤ Nat.shiftLeft v_lo 2 + Nat.shiftRight v (W - 2) := by omega
  have hsub : Nat.shiftLeft v_lo 2 + Nat.shiftRight v (W - 2) - Nat.shiftLeft v_lo 2 =
      Nat.shiftRight v (W - 2) := by omega
  rw [decide_eq_true hge, Bool.true_and, hsub]
  have hidx : Nat.add (Nat.shiftLeft (Nat.shiftRight u (W - 2)) 2) (Nat.shiftRight ev0 (W - 3) % 4) =
      (if ev0.testBit (W - 3) then 1 else 0) + 2 * (if ev0.testBit (W - 2) then 1 else 0) +
      4 * (if u.testBit (W - 2) then 1 else 0) + 8 * (if u.testBit (W - 1) then 1 else 0) := by
    rw [hu_hi, hev0_hi, nat_add_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [hidx, hv_hi, hv_W2, hv_W1, hev_W1, hev_W]
  have hsound := top4LutLE_sound (ev0.testBit (W - 3)) (ev0.testBit (W - 2))
    (u.testBit (W - 2)) (u.testBit (W - 1)) x1 x2
  dsimp only at hsound
  rw [hsound, Bool.or_true]

/-- Flat binary mask tree for nibble-leaf `keyW`-bitset traversal without `Prod` matching. -/
private inductive MTree where
  | leaf
  | node (half bits mask : Nat) (next : MTree)

private def mkMTree : Nat → MTree
  | 0 => .leaf
  | d + 1 =>
    let h := Nat.shiftLeft 1 d
    let b := Nat.shiftLeft h 2
    .node h b (Nat.shiftLeft 1 b - 1) (mkMTree d)

private def foldStep4Opt (wm2 wm3 m1 m2 p1 p2 p3 : Nat) : MTree → Nat → Nat → Nat → Nat
  | .leaf, base, S, acc =>
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else insOdd4Fast wm2 wm3 m1 m2 base acc
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else insOdd4Fast wm2 wm3 m1 m2 (Nat.add base p1) a0
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else insOdd4Fast wm2 wm3 m1 m2 (Nat.add base p2) a1
    if Nat.beq (Nat.land S 8) 0 then a2 else insOdd4Fast wm2 wm3 m1 m2 (Nat.add base p3) a2
  | .node half bits m next, base, S, acc =>
    if Nat.ble S m then
      foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 next base S acc
    else
      let lo := Nat.land S m
      let hi := Nat.shiftRight S bits
      let a1 := if Nat.beq lo 0 then acc else foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 next base lo acc
      foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 next (Nat.add base half) hi a1

private def buildStrideMask : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m =>
    let s := buildStrideMask k m
    Nat.lor s (Nat.shiftLeft s (Nat.shiftLeft 1 (k + 5)))

private def maskTrueW (W : Nat) : Nat := buildStrideMask (W - 5) 15
private def maskFalseW (W : Nat) : Nat := buildStrideMask (W - 5) (0xffffffff - 15)

private def runStep4Opt (W S : Nat) (bs : List Bool) : Nat :=
  let wm2 := W - 2; let wm3 := W - 3
  let m1 := Nat.shiftLeft 1 (W - 1) - 1
  let m2 := Nat.shiftLeft 1 wm2 - 1
  let p1 := Nat.shiftLeft 1 wm2
  let p2 := Nat.shiftLeft p1 1
  let p3 := Nat.add p1 p2
  let mt := mkMTree wm2
  let mT := maskTrueW W
  let mF := maskFalseW W
  bs.foldl (fun M b =>
    let M' := Nat.land M (if b then mT else mF)
    if Nat.beq M' 0 then 0 else foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 mt 0 M' 0) S

/-- Unconstrained odd double-step propagation on a `keyW`-bitset (all values of column 1 allowed). -/
private def runFreeStep4Opt (W S : Nat) : Nat → Nat
  | 0 => S
  | n + 1 =>
    let wm2 := W - 2; let wm3 := W - 3
    let m1 := Nat.shiftLeft 1 (W - 1) - 1
    let m2 := Nat.shiftLeft 1 wm2 - 1
    let p1 := Nat.shiftLeft 1 wm2
    let p2 := Nat.shiftLeft p1 1
    let p3 := Nat.add p1 p2
    let mt := mkMTree wm2
    let S' := if Nat.beq S 0 then 0 else foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 mt 0 S 0
    runFreeStep4Opt W S' n

/-- O(1) bitwise widening from width `W` to width `W + 1` in `keyW`-indexed bitset space. -/
private def widen1Fast (W S : Nat) : Nat :=
  let p0 := buildStrideMask (W - 5) 0x11111111
  let s0 := Nat.land S p0
  let s1 := Nat.land (Nat.shiftRight S 1) p0
  let s2 := Nat.land (Nat.shiftRight S 2) p0
  let s3 := Nat.land (Nat.shiftRight S 3) p0
  let lo := Nat.lor (Nat.lor s0 (Nat.shiftLeft s0 2))
                    (Nat.lor (Nat.shiftLeft s2 1) (Nat.shiftLeft s2 3))
  let hi := Nat.lor (Nat.lor s1 (Nat.shiftLeft s1 2))
                    (Nat.lor (Nat.shiftLeft s3 1) (Nat.shiftLeft s3 3))
  Nat.lor lo (Nat.shiftLeft hi (Nat.shiftLeft 1 W))

private def dup4 (x : Nat) : Nat :=
  let y := Nat.lor x (Nat.shiftLeft x 1)
  Nat.lor y (Nat.shiftLeft y 2)

/-- O(1) bitwise widening from width `W` to width `W + 2` in `keyW`-indexed bitset space. -/
private def widen2Fast (W S : Nat) : Nat :=
  let p0 := buildStrideMask (W - 5) 0x11111111
  let sh := Nat.shiftLeft 1 W
  let s0 := dup4 (Nat.land S p0)
  let s1 := dup4 (Nat.land (Nat.shiftRight S 1) p0)
  let s2 := dup4 (Nat.land (Nat.shiftRight S 2) p0)
  let s3 := dup4 (Nat.land (Nat.shiftRight S 3) p0)
  Nat.lor (Nat.lor s0 (Nat.shiftLeft s1 sh))
          (Nat.shiftLeft (Nat.lor s2 (Nat.shiftLeft s3 sh)) (Nat.shiftLeft sh 1))

/-- Progressive widening schedule executor on `keyW`-bitsets. -/
private def runSched (W S : Nat) (bs : List Bool) : List (Nat × Nat) → Nat
  | [] => S
  | (W', k) :: rest =>
    let S' := if W' = W then S else if W' = W + 1 then widen1Fast W S else widen2Fast W S
    runSched W' (runStep4Opt W' S' (bs.take k)) (bs.drop k) rest

private def schedEndW (W : Nat) : List (Nat × Nat) → Nat
  | [] => W
  | (W', _) :: rest => schedEndW W' rest

private def schedValid (W : Nat) (bs : List Bool) : List (Nat × Nat) → Bool
  | [] => bs.isEmpty
  | (W', k) :: rest =>
    (Nat.beq W' W || Nat.beq W' (W + 1) || Nat.beq W' (W + 2)) &&
    decide (k ≤ bs.length) &&
    schedValid W' (bs.drop k) rest

private def warm4LoopG2 (wm2 wm3 m1 m2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let b := Nat.shiftLeft q 4
    let a1 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 4) 3) acc
    let a2 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 8) 3) a1
    warm4LoopG2 wm2 wm3 m1 m2 q (insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 12) 3) a2)

private def warm4LoopG3 (wm2 wm3 m1 m2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let b := Nat.shiftLeft q 4
    let a1 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 7) 3) acc
    let a2 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 11) 3) a1
    warm4LoopG3 wm2 wm3 m1 m2 q (insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 15) 3) a2)

private def warm4LoopG4 (wm2 wm3 m1 m2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let b := Nat.shiftLeft q 4
    let a1 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft b 3) acc
    let a2 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 2) 3) a1
    let a3 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 6) 3) a2
    let a4 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 10) 3) a3
    warm4LoopG4 wm2 wm3 m1 m2 q (insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 14) 3) a4)

private def warm4LoopG5 (wm2 wm3 m1 m2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let b := Nat.shiftLeft q 4
    let a1 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 1) 3) acc
    let a2 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 3) 3) a1
    let a3 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 5) 3) a2
    let a4 := insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 9) 3) a3
    warm4LoopG5 wm2 wm3 m1 m2 q (insOdd4Fast wm2 wm3 m1 m2 (Nat.shiftLeft (Nat.add b 13) 3) a4)

private def warm4G2 (W : Nat) : Nat :=
  warm4LoopG2 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) (Nat.shiftLeft 1 (W - 7)) 0

private def warm4G3 (W : Nat) : Nat :=
  warm4LoopG3 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) (Nat.shiftLeft 1 (W - 7)) 0

private def warm4G4 (W : Nat) : Nat :=
  warm4LoopG4 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) (Nat.shiftLeft 1 (W - 7)) 0

private def warm4G5 (W : Nat) : Nat :=
  warm4LoopG5 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) (Nat.shiftLeft 1 (W - 7)) 0

private def codesKeyMask16 : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc =>
    let kv := Nat.add (Nat.shiftLeft (Nat.land c 16383) 2) (Nat.shiftRight c 14)
    codesKeyMask16 cs (Nat.lor acc (Nat.shiftLeft 1 kv))

/-! #### Early Dispatch of Width-14 to Width-20 Kernel Bitset Checks -/

private def trapMask16 : Nat := codesKeyMask16 trapCodes 0
private def trapMask19 : Nat := widen1Fast 18 (widen2Fast 16 trapMask16)

private def r_5353553 : Nat :=
  runSched 13 (warm4G5 13) (gapWord [5, 3, 5, 3, 5, 5, 3]).tail [(13, 1), (15, 28)]

private theorem chk_W15_5353553 : Nat.beq r_5353553 0 = true := by decide +kernel

private def r_55555552 : Nat :=
  runSched 15 (warm4G5 15) (gapWord [5, 5, 5, 5, 5, 5, 5, 2]).tail [(15, 2), (17, 1), (18, 34)]

private theorem chk_W18_55555552 : Nat.beq r_55555552 0 = true := by decide +kernel

private def r_33535553_trap : Nat :=
  runSched 12 (warm4G3 12) (gapWord [3, 3, 5, 3, 5, 5, 5, 3]).tail [(12, 12), (14, 6), (16, 14)]

private theorem chk_W16_33535553_trap :
    Nat.beq (Nat.lor r_33535553_trap trapMask16) trapMask16 = true := by decide +kernel

private def r_3533335_mid : Nat :=
  runSched 15 (warm4G3 15) (gapWord [3, 5, 3, 3, 3, 3, 5]).tail [(15, 6), (17, 8), (19, 11)]

private def r_3533335_trap : Nat :=
  runFreeStep4Opt 19 r_3533335_mid 4

private theorem chk_W19_3533335_trap :
    Nat.beq (Nat.lor r_3533335_trap trapMask19) trapMask19 = true := by decide +kernel

private def r_33535353 : Nat :=
  runSched 16 (warm4G3 16) (gapWord [3, 3, 5, 3, 5, 3, 5, 3]).tail [(16, 2), (18, 1), (19, 1), (20, 26)]

private theorem chk_W20_33535353 : Nat.beq r_33535353 0 = true := by decide +kernel

-- Shared union check for `[3,5,3,5,3,5,3,5,3]`, `[4,5,3,5,3,5,3,5,3]`, `[5,5,3,5,3,5,3,5,3]`,
-- and `[5,2,5,3,5,3,5,3,5,3]`: split after the shared `[5]` prefix of `[5,3,5,3,5,3,5,3]`.
private def p_s3a_3 : Nat :=
  runSched 14 (warm4G3 14) (gapWord [3]).tail [(14, 3)]

private def p_s3a_4 : Nat :=
  runSched 12 (warm4G4 12) (gapWord [4]).tail [(12, 3), (14, 1)]

private def p_s3a_5 : Nat :=
  runSched 14 (warm4G5 14) (gapWord [5]).tail [(14, 5)]

private def p_s3a_345_16 : Nat :=
  runSched 14 (Nat.lor (Nat.lor p_s3a_3 p_s3a_4) p_s3a_5) (gapWord [5]).tail [(14, 3), (16, 2)]

private def p_s3a_525_18 : Nat :=
  runSched 13 (warm4G5 13) (gapWord [5, 2, 5]).tail [(13, 1), (15, 2), (17, 2), (18, 7)]

private def r_s3a_union : Nat :=
  runStep4Opt 18 (Nat.lor (widen2Fast 16 p_s3a_345_16) p_s3a_525_18)
    (gapWord [3, 5, 3, 5, 3, 5, 3]).tail

private theorem chk_W18_s3a_union : Nat.beq r_s3a_union 0 = true := by decide +kernel

-- Shared union checks for the 6 backward-extension branches of `[5, 3, 5, 3, 3, 3, 5]`.
private def p_s3b_24 : Nat :=
  runSched 14 (warm4G2 14) (gapWord [2, 4]).tail [(14, 3), (16, 1), (17, 2)]

private def p_s3b_35 : Nat :=
  runSched 14 (warm4G3 14) (gapWord [3, 5]).tail [(14, 3), (16, 1), (17, 4)]

private def r_s3b_24_35 : Nat :=
  runStep4Opt 17 (Nat.lor p_s3b_24 p_s3b_35) (gapWord [5, 3, 5, 3, 3, 3, 5]).tail

private theorem chk_W17_s3b_24_35 : Nat.beq r_s3b_24_35 0 = true := by decide +kernel

private def p_s3b_52 : Nat :=
  runSched 15 (warm4G5 15) (gapWord [5, 2]).tail [(15, 4), (17, 3)]

private def p_s3b_53 : Nat :=
  runSched 15 (warm4G5 15) (gapWord [5, 3]).tail [(15, 1), (17, 1), (18, 6)]

private def r_s3b_52_53 : Nat :=
  runStep4Opt 18 (Nat.lor (widen1Fast 17 p_s3b_52) p_s3b_53) (gapWord [5, 3, 5, 3, 3, 3, 5]).tail

private theorem chk_W18_s3b_52_53 : Nat.beq r_s3b_52_53 0 = true := by decide +kernel

private def p_s3b_33 : Nat :=
  runSched 14 (warm4G3 14) (gapWord [3, 3]).tail [(14, 3), (16, 2), (18, 1)]

private def p_s3b_55 : Nat :=
  runSched 13 (warm4G5 13) (gapWord [5, 5]).tail [(13, 3), (15, 3), (17, 3), (19, 1)]

private def r_s3b_33_55 : Nat :=
  runStep4Opt 19 (Nat.lor (widen1Fast 18 p_s3b_33) p_s3b_55) (gapWord [5, 3, 5, 3, 3, 3, 5]).tail

private theorem chk_W19_s3b_33_55 : Nat.beq r_s3b_33_55 0 = true := by decide +kernel

private def s_3355555_14 : Nat :=
  runSched 12 (warm4G3 12) ((gapWord [3, 3, 5, 5, 5, 5, 5]).tail.take 12) [(12, 6), (14, 6)]

private def r_335555533 : Nat :=
  runSched 14 s_3355555_14 ((gapWord [3, 3, 5, 5, 5, 5, 5, 3, 3]).tail.drop 12) [(16, 25)]

private def r_33555552 : Nat :=
  runSched 14 s_3355555_14 ((gapWord [3, 3, 5, 5, 5, 5, 5, 2]).tail.drop 12) [(14, 21)]

private theorem chk_W16_3355555_both : Nat.beq (Nat.lor r_335555533 r_33555552) 0 = true := by decide +kernel

private def s_5355555_19 : Nat :=
  runSched 14 (warm4G5 14) (gapWord [5, 3, 5, 5, 5, 5, 5]).tail [(14, 2), (16, 3), (18, 2), (19, 26)]

private def r_535555533 : Nat :=
  runStep4Opt 19 s_5355555_19 ((gapWord [5, 3, 5, 5, 5, 5, 5, 3, 3]).tail.drop 33)

private def r_53555552 : Nat :=
  runStep4Opt 19 s_5355555_19 ((gapWord [5, 3, 5, 5, 5, 5, 5, 2]).tail.drop 33)

private theorem chk_W19_5355555_both : Nat.beq (Nat.lor r_535555533 r_53555552) 0 = true := by decide +kernel

/-! #### Soundness Proofs for `buildStrideMask`, `foldStep4Opt`, `widen1Fast`, `widen2Fast`, `runSched`, `warm4G2`–`G5`, and `trap` Masks -/

private theorem testBit_buildStrideMask (m : Nat) (hm : m < 2 ^ 32) :
    ∀ k i, (buildStrideMask k m).testBit i = (decide (i < 2 ^ (k + 5)) && m.testBit (i % 32))
  | 0, i => by
    dsimp only [buildStrideMask]
    by_cases hi : i < 32
    · simp only [show i < 2 ^ 5 by omega, decide_true, Bool.true_and, Nat.mod_eq_of_lt hi]
    · simp only [show ¬ (i < 2 ^ 5) by omega, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
  | k + 1, i => by
    dsimp only [buildStrideMask]
    rw [testBit_nat_lor, testBit_nat_shiftLeft, nat_shift1_eq_pow]
    have ih1 := testBit_buildStrideMask m hm k i
    have ih2 := testBit_buildStrideMask m hm k (i - 2 ^ (k + 5))
    rw [ih1, ih2]
    have hpow : 2 ^ (k + 1 + 5) = 2 ^ (k + 5) + 2 ^ (k + 5) := by
      have : k + 1 + 5 = (k + 5) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    by_cases h1 : i < 2 ^ (k + 5)
    · simp [h1, show ¬ (2 ^ (k + 5) ≤ i) by omega, show i < 2 ^ (k + 1 + 5) by omega]
    · have hge : 2 ^ (k + 5) ≤ i := Nat.not_lt.mp h1
      have hdvd : 32 ∣ 2 ^ (k + 5) := by
        rw [show (32 : Nat) = 2 ^ 5 from rfl]
        exact Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨c, hc⟩ := hdvd
      have hmod : (i - 2 ^ (k + 5)) % 32 = i % 32 := by
        have : i = (i - 2 ^ (k + 5)) + 32 * c := by omega
        conv => rhs; rw [this]
        rw [Nat.add_mul_mod_self_left]
      by_cases h2 : i < 2 ^ (k + 1 + 5)
      · simp [h1, hge, h2, show i - 2 ^ (k + 5) < 2 ^ (k + 5) by omega, hmod]
      · simp [h1, hge, h2, show ¬ (i - 2 ^ (k + 5) < 2 ^ (k + 5)) by omega]

private theorem maskFalse_mod32_check :
    (List.range 8).all (fun r8 => (List.range 4).all (fun r4 =>
      ((0xffffffff - 15 : Nat).testBit (4 * r8 + r4)) == (decide (r8 = 0) == false))) = true := by
  decide +kernel

private theorem maskTrue_mod32_check :
    (List.range 8).all (fun r8 => (List.range 4).all (fun r4 =>
      ((15 : Nat).testBit (4 * r8 + r4)) == (decide (r8 = 0) == true))) = true := by
  decide +kernel

private theorem testBit_maskW_keyW {W u : Nat} (hW : 5 ≤ W) (hu : u < 2 ^ W) (b : Bool) :
    (if b then maskTrueW W else maskFalseW W).testBit (keyW W u) = (decide (u % 8 = 0) == b) := by
  have hk : keyW W u < 2 ^ W := keyW_lt (by omega) hu
  have hpow : 2 ^ (W - 5 + 5) = 2 ^ W := congrArg (2 ^ ·) (by omega)
  have hmod32 : keyW W u % 32 = 4 * (u % 8) + u / 2 ^ (W - 2) := by
    unfold keyW
    rw [nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow, Nat.shiftLeft_eq, nat_shiftRight_eq,
        Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
    have hd8 : 8 ∣ 2 ^ (W - 2) := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
    have hmu8 : (u % 2 ^ (W - 2)) % 8 = u % 8 := Nat.mod_mod_of_dvd u hd8
    have hlt4 : u / 2 ^ (W - 2) < 4 := by
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have h4 : (u % 2 ^ (W - 2) * 4 + u / 2 ^ (W - 2)) % 32 = 4 * ((u % 2 ^ (W - 2)) % 8) + u / 2 ^ (W - 2) := by
      have hdm8 := Nat.div_add_mod (u % 2 ^ (W - 2)) 8
      have hlt8 := Nat.mod_lt (u % 2 ^ (W - 2)) (by decide : 0 < 8)
      calc (u % 2 ^ (W - 2) * 4 + u / 2 ^ (W - 2)) % 32
          = (32 * (u % 2 ^ (W - 2) / 8) + (4 * (u % 2 ^ (W - 2) % 8) + u / 2 ^ (W - 2))) % 32 := by
            congr 1; omega
        _ = (4 * (u % 2 ^ (W - 2) % 8) + u / 2 ^ (W - 2)) % 32 := Nat.mul_add_mod _ _ _
        _ = 4 * (u % 2 ^ (W - 2) % 8) + u / 2 ^ (W - 2) := Nat.mod_eq_of_lt (by omega)
    rw [h4, hmu8]
  have hlt4 : u / 2 ^ (W - 2) < 4 := by
    have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
      calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
    exact Nat.div_lt_of_lt_mul (by omega)
  have hu8 : u % 8 < 8 := Nat.mod_lt u (by decide)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [maskFalseW]
    rw [testBit_buildStrideMask (0xffffffff - 15) (by decide), hpow, decide_eq_true hk, Bool.true_and, hmod32]
    exact eq_of_beq (List.all_eq_true.mp
      (List.all_eq_true.mp maskFalse_mod32_check (u % 8) (List.mem_range.mpr hu8))
      (u / 2 ^ (W - 2)) (List.mem_range.mpr hlt4))
  · simp only [↓reduceIte]
    dsimp only [maskTrueW]
    rw [testBit_buildStrideMask 15 (by decide), hpow, decide_eq_true hk, Bool.true_and, hmod32]
    exact eq_of_beq (List.all_eq_true.mp
      (List.all_eq_true.mp maskTrue_mod32_check (u % 8) (List.mem_range.mpr hu8))
      (u / 2 ^ (W - 2)) (List.mem_range.mpr hlt4))

private theorem foldStep4Opt_mono (wm2 wm3 m1 m2 p1 p2 p3 : Nat) :
    ∀ mt base S acc y, acc.testBit y = true →
      (foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 mt base S acc).testBit y = true
  | .leaf, base, S, acc, y, hy => by
    dsimp only [foldStep4Opt]
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else insOdd4Fast wm2 wm3 m1 m2 base acc
    have h0 : a0.testBit y = true := by
      dsimp only [a0]; cases Nat.beq (Nat.land S 1) 0
      · exact insOdd4Fast_mono hy
      · exact hy
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else insOdd4Fast wm2 wm3 m1 m2 (Nat.add base p1) a0
    have h1 : a1.testBit y = true := by
      dsimp only [a1]; cases Nat.beq (Nat.land S 2) 0
      · exact insOdd4Fast_mono h0
      · exact h0
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else insOdd4Fast wm2 wm3 m1 m2 (Nat.add base p2) a1
    have h2 : a2.testBit y = true := by
      dsimp only [a2]; cases Nat.beq (Nat.land S 4) 0
      · exact insOdd4Fast_mono h1
      · exact h1
    change (if Nat.beq (Nat.land S 8) 0 then a2 else insOdd4Fast wm2 wm3 m1 m2 (Nat.add base p3) a2).testBit y = true
    cases Nat.beq (Nat.land S 8) 0
    · exact insOdd4Fast_mono h2
    · exact h2
  | .node half bits m next, base, S, acc, y, hy => by
    dsimp only [foldStep4Opt]
    cases Nat.ble S m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let a1 := if Nat.beq (Nat.land S m) 0 then acc else
        foldStep4Opt wm2 wm3 m1 m2 p1 p2 p3 next base (Nat.land S m) acc
      have h1 : a1.testBit y = true := by
        dsimp only [a1]
        cases Nat.beq (Nat.land S m) 0
        · exact foldStep4Opt_mono wm2 wm3 m1 m2 p1 p2 p3 next base (Nat.land S m) acc y hy
        · exact hy
      exact foldStep4Opt_mono wm2 wm3 m1 m2 p1 p2 p3 next (Nat.add base half) (Nat.shiftRight S bits) a1 y h1
    · simp only [↓reduceIte]
      exact foldStep4Opt_mono wm2 wm3 m1 m2 p1 p2 p3 next base S acc y hy

private theorem nat_beq_zero_false_of_testBit {n i : Nat} (h : n.testBit i = true) :
    Nat.beq n 0 = false := by
  cases hb : Nat.beq n 0 with
  | false => rfl
  | true =>
    have h0 : n = 0 := Nat.eq_of_beq_eq_true hb
    subst h0; simp at h

private theorem foldStep4Opt_hits_aux (W : Nat) (hW : 3 ≤ W) {u : Nat} (hu : u < 2 ^ W) (x1 x2 : Bool) :
    ∀ d base y S acc, y < 4 * 2 ^ d → base * 4 + y = keyW W u → S.testBit y = true →
      (foldStep4Opt (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1)
        (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1)
        (Nat.add (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1))
        (mkMTree d) base S acc).testBit (keyW W (oddDstepW W u x1 x2)) = true
  | 0, base, y, S, acc, hy_lt, hsum, hbit => by
    dsimp only [mkMTree, foldStep4Opt]
    have hkey_eq : keyW W u = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by
      unfold keyW
      rw [nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow, Nat.shiftLeft_eq,
          nat_shiftRight_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
    have hsum' : base * 4 + y = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by rw [← hkey_eq]; exact hsum
    have hdiv_lt : u / 2 ^ (W - 2) < 4 := by
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hylt4 : y < 4 := by have : (4 : Nat) * 2 ^ 0 = 4 := rfl; omega
    have hbase : base = u % 2 ^ (W - 2) := by
      have h0 : 0 ≤ u / 2 ^ (W - 2) := Nat.zero_le _
      omega
    have hy_eq : y = u / 2 ^ (W - 2) := by omega
    have hp1 : Nat.shiftLeft 1 (W - 2) = 2 ^ (W - 2) := nat_shift1_eq_pow (W - 2)
    have hp2 : Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1 = 2 * 2 ^ (W - 2) := by
      rw [hp1, nat_shiftL1_eq_mul2, Nat.mul_comm]
    have hp3 : Nat.add (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1) =
        3 * 2 ^ (W - 2) := by rw [nat_add_eq, hp2, hp1]; omega
    have hdm : u / 2 ^ (W - 2) * 2 ^ (W - 2) + u % 2 ^ (W - 2) = u := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod u (2 ^ (W - 2))
    have hnz : ∀ j, j < 4 → y = j → Nat.beq (Nat.land S (2 ^ j)) 0 = false := by
      intro j _ hye
      apply nat_beq_zero_false_of_testBit (i := j)
      rw [testBit_nat_land, Nat.testBit_two_pow_self, Bool.and_true, ← hye]; exact hbit
    have h_step : ∀ {a : Nat}, a.testBit (keyW W (oddDstepW W u x1 x2)) = true →
        ∀ k v, (if Nat.beq (Nat.land S k) 0 then a else insOdd4Fast (W - 2) (W - 3)
          (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) v a).testBit
          (keyW W (oddDstepW W u x1 x2)) = true := by
      intro a ha k v; cases Nat.beq (Nat.land S k) 0
      · exact insOdd4Fast_mono ha
      · exact ha
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else insOdd4Fast (W - 2) (W - 3)
      (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) base acc
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else insOdd4Fast (W - 2) (W - 3)
      (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) (Nat.add base (Nat.shiftLeft 1 (W - 2))) a0
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else insOdd4Fast (W - 2) (W - 3)
      (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1)
      (Nat.add base (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1)) a1
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl
    · have hu_eq : base = u := by rw [← hy_eq] at hdm; simp only [Nat.zero_mul, Nat.zero_add] at hdm; omega
      have h0 : a0.testBit (keyW W (oddDstepW W u x1 x2)) = true := by
        dsimp only [a0]; rw [hnz 0 (by decide) rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hu_eq]
        exact insOdd4Fast_hits hW hu x1 x2
      exact h_step (h_step (h_step h0 2 _) 4 _) 8 _
    · have hu_eq : Nat.add base (Nat.shiftLeft 1 (W - 2)) = u := by
        rw [← hy_eq] at hdm; simp only [Nat.one_mul] at hdm; rw [nat_add_eq, hp1]; omega
      have h1 : a1.testBit (keyW W (oddDstepW W u x1 x2)) = true := by
        dsimp only [a1]; rw [hnz 1 (by decide) rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hu_eq]
        exact insOdd4Fast_hits hW hu x1 x2
      exact h_step (h_step h1 4 _) 8 _
    · have hu_eq : Nat.add base (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1) = u := by
        rw [← hy_eq] at hdm; rw [nat_add_eq, hp2]; omega
      have h2 : a2.testBit (keyW W (oddDstepW W u x1 x2)) = true := by
        dsimp only [a2]; rw [hnz 2 (by decide) rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hu_eq]
        exact insOdd4Fast_hits hW hu x1 x2
      exact h_step h2 8 _
    · have hu_eq : Nat.add base (Nat.add (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1)) = u := by
        rw [← hy_eq] at hdm; rw [nat_add_eq, hp3]; omega
      rw [hnz 3 (by decide) rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hu_eq]
      exact insOdd4Fast_hits hW hu x1 x2
  | d + 1, base, y, S, acc, hy_lt, hsum, hbit => by
    dsimp only [mkMTree, foldStep4Opt]
    have hhalf : Nat.shiftLeft 1 d = 2 ^ d := nat_shift1_eq_pow d
    have hbits : Nat.shiftLeft (Nat.shiftLeft 1 d) 2 = 4 * 2 ^ d := by
      rw [hhalf, nat_shiftLeft_eq, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
    cases hble : Nat.ble S (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.shiftLeft 1 d) 2) - 1) with
    | true =>
      simp only [↓reduceIte]
      have hle : S ≤ 2 ^ (4 * 2 ^ d) - 1 := by
        have := Nat.le_of_ble_eq_true hble; rwa [nat_shift1_eq_pow, hbits] at this
      have hSlt : S < 2 ^ (4 * 2 ^ d) := by have := Nat.two_pow_pos (4 * 2 ^ d); omega
      have hylt' : y < 4 * 2 ^ d := by
        by_cases hlt : y < 4 * 2 ^ d
        · exact hlt
        · exfalso
          have h1 : S.testBit y = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hSlt (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hlt)))
          rw [h1] at hbit; exact Bool.noConfusion hbit
      exact foldStep4Opt_hits_aux W hW hu x1 x2 d base y S acc hylt' hsum hbit
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : y < 4 * 2 ^ d
      · have hlo_bit : (Nat.land S (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.shiftLeft 1 d) 2) - 1)).testBit y = true := by
          rw [land_pow2_sub1, Nat.testBit_mod_two_pow, hbits, decide_eq_true hlt, Bool.true_and]; exact hbit
        have hlo_nz : Nat.beq (Nat.land S (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.shiftLeft 1 d) 2) - 1)) 0 = false :=
          nat_beq_zero_false_of_testBit hlo_bit
        have h1 : (if Nat.beq (Nat.land S (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.shiftLeft 1 d) 2) - 1)) 0 then acc else
            foldStep4Opt (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1)
              (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1)
              (Nat.add (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1))
              (mkMTree d) base (Nat.land S (Nat.shiftLeft 1 (Nat.shiftLeft (Nat.shiftLeft 1 d) 2) - 1)) acc).testBit
            (keyW W (oddDstepW W u x1 x2)) = true := by
          rw [hlo_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact foldStep4Opt_hits_aux W hW hu x1 x2 d base y _ acc hlt hsum hlo_bit
        exact foldStep4Opt_mono _ _ _ _ _ _ _ (mkMTree d) _ _ _ _ h1
      · let y' := y - 4 * 2 ^ d
        have hy'_lt : y' < 4 * 2 ^ d := by rw [Nat.pow_succ'] at hy_lt; omega
        have hhi_bit : (Nat.shiftRight S (Nat.shiftLeft (Nat.shiftLeft 1 d) 2)).testBit y' = true := by
          rw [testBit_nat_shiftRight, hbits, show 4 * 2 ^ d + y' = y by omega]; exact hbit
        exact foldStep4Opt_hits_aux W hW hu x1 x2 d (Nat.add base (Nat.shiftLeft 1 d)) y' _ _ hy'_lt
          (by rw [nat_add_eq, hhalf]; omega) hhi_bit

private theorem foldStep4Opt_hits {W S u : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) (x1 x2 : Bool)
    (hS : S.testBit (keyW W u) = true) :
    (foldStep4Opt (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1)
      (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1)
      (Nat.add (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1))
      (mkMTree (W - 2)) 0 S 0).testBit (keyW W (oddDstepW W u x1 x2)) = true := by
  have hlt4 : keyW W u < 4 * 2 ^ (W - 2) := by
    have hp : 4 * 2 ^ (W - 2) = 2 ^ W := by
      calc 4 * 2 ^ (W - 2) = 2 ^ (W - 2) * 2 ^ 2 := by rw [Nat.mul_comm]
      _ = 2 ^ ((W - 2) + 2) := (Nat.pow_add 2 _ 2).symm
      _ = 2 ^ W := congrArg (2 ^ ·) (by omega)
    rw [hp]; exact keyW_lt hW hu
  exact foldStep4Opt_hits_aux W hW hu x1 x2 (W - 2) 0 (keyW W u) S 0 hlt4 (by simp) hS

private theorem runStep4Opt_hits (W : Nat) (hW : 5 ≤ W) (R : Nat → Bool) :
    ∀ (bs : List Bool) (s S : Nat),
      S.testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true →
      (∀ i, i < bs.length → u R (s + 1 + i) = bs.getD i false) →
      (runStep4Opt W S bs).testBit
        (keyW W (encOddW W (drv altCol R (2 * (s + bs.length) + 1)))) = true
  | [], s, S, hS, _ => by simpa [runStep4Opt] using hS
  | b :: bs, s, S, hS, hobs => by
    have hb : u R (s + 1) = b := by
      have h0 := hobs 0 (by simp); simpa using h0
    have hstep := encOddW_drv_step2 W R (2 * s + 1) (by omega)
    have hbit0 : (encOddW W (drv altCol R (2 * s + 3))).testBit 0 = b := by
      have he := testBit_encOddW W (drv altCol R (2 * s + 3)) 0
      simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
      rw [he, show 2 * s + 3 = 2 * (s + 1) + 1 by omega]; exact hb
    rw [hstep, oddDstepW_bit0_iff (by omega)] at hbit0
    let M' := Nat.land S (if b then maskTrueW W else maskFalseW W)
    have hM' : M'.testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
      dsimp only [M']
      rw [testBit_nat_land, hS, Bool.true_and, testBit_maskW_keyW hW (encOddW_lt W _) b, hbit0]
      exact beq_self_eq_true b
    have hM'_nz : Nat.beq M' 0 = false := nat_beq_zero_false_of_testBit hM'
    have hnext := foldStep4Opt_hits (W := W) (by omega) (encOddW_lt W _)
      (drv altCol R (2 * s + 1) (W + 1)) (drv altCol R (2 * s + 1) (W + 2)) hM'
    rw [← hstep] at hnext
    have hrun : runStep4Opt W S (b :: bs) =
        runStep4Opt W (foldStep4Opt (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1)
          (Nat.shiftLeft 1 (W - 2) - 1) (Nat.shiftLeft 1 (W - 2))
          (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1)
          (Nat.add (Nat.shiftLeft 1 (W - 2)) (Nat.shiftLeft (Nat.shiftLeft 1 (W - 2)) 1))
          (mkMTree (W - 2)) 0 M' 0) bs := by
      unfold runStep4Opt; dsimp only [List.foldl]
      change List.foldl _ (if Nat.beq M' 0 then 0 else _) bs = _
      rw [hM'_nz]; rfl
    rw [hrun]
    have hrec := runStep4Opt_hits W hW R bs (s + 1) _
      (by simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using hnext)
      (fun i hi => by
        have := hobs (i + 1) (by simp at hi ⊢; omega)
        simpa [show s + 1 + (i + 1) = s + 1 + 1 + i by omega] using this)
    rw [show s + (b :: bs).length = s + 1 + bs.length by simp; omega]
    exact hrec

private theorem runFreeStep4Opt_hits (W : Nat) (hW : 3 ≤ W) (R : Nat → Bool) :
    ∀ (n s S : Nat),
      S.testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true →
      (runFreeStep4Opt W S n).testBit
        (keyW W (encOddW W (drv altCol R (2 * (s + n) + 1)))) = true
  | 0, s, S, hS => by simpa [runFreeStep4Opt] using hS
  | n + 1, s, S, hS => by
    have hSnz : Nat.beq S 0 = false := nat_beq_zero_false_of_testBit hS
    have hstep := encOddW_drv_step2 W R (2 * s + 1) (by omega)
    have hnext := foldStep4Opt_hits (W := W) hW (encOddW_lt W _)
      (drv altCol R (2 * s + 1) (W + 1)) (drv altCol R (2 * s + 1) (W + 2)) hS
    rw [← hstep] at hnext
    dsimp only [runFreeStep4Opt]
    rw [hSnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hrec := runFreeStep4Opt_hits W hW R n (s + 1) _
      (by simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using hnext)
    rwa [show s + 1 + n = s + (n + 1) by omega] at hrec

private theorem p0_mod32_check :
    (List.range 32).all (fun r => (0x11111111 : Nat).testBit r == decide (r % 4 = 0)) = true := by
  decide +kernel

private theorem testBit_p0_iff {W k : Nat} (hW : 5 ≤ W) :
    (buildStrideMask (W - 5) 0x11111111).testBit k = (decide (k < 2 ^ W) && decide (k % 4 = 0)) := by
  rw [testBit_buildStrideMask _ (by decide), show 2 ^ (W - 5 + 5) = 2 ^ W from congrArg (2 ^ ·) (by omega)]
  by_cases hk : k < 2 ^ W
  · simp only [hk, decide_true, Bool.true_and]
    have hm : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hm4 : (k % 32) % 4 = k % 4 := by omega
    rw [← hm4]
    exact eq_of_beq (List.all_eq_true.mp p0_mod32_check (k % 32) (List.mem_range.mpr hm))
  · simp [hk]

private theorem widen1Fast_iff_aux {W S v : Nat} (hW : 5 ≤ W) (hv : v < 2 ^ (W + 1)) :
    (widen1Fast W S).testBit (keyW (W + 1) v) = S.testBit (keyW W (v % 2 ^ W)) := by
  have hpowW : 2 ^ W = 4 * 2 ^ (W - 2) := by
    calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
    _ = 4 * 2 ^ (W - 2) := Nat.mul_comm _ _
  have hpowW1 : 2 ^ (W - 1) = 2 * 2 ^ (W - 2) := by
    calc 2 ^ (W - 1) = 2 ^ ((W - 2) + 1) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 2) * 2 := by rw [Nat.pow_add, Nat.pow_one]
    _ = 2 * 2 ^ (W - 2) := Nat.mul_comm _ _
  have hpowW2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
  have hq_lt8 : v / 2 ^ (W - 2) < 8 := Nat.div_lt_of_lt_mul (by omega)
  have hlo_lt' : v % 2 ^ (W - 2) < 2 ^ (W - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨lo_v, hlo_v⟩ : ∃ x, x = v % 2 ^ (W - 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ x, x = v / 2 ^ (W - 2) := ⟨_, rfl⟩
  have hlo_lt : lo_v < 2 ^ (W - 2) := hlo_v ▸ hlo_lt'
  have hq_lt : q < 8 := hq ▸ hq_lt8
  have hv_eq : v = lo_v + q * 2 ^ (W - 2) := by
    have hdm := Nat.div_add_mod v (2 ^ (W - 2))
    rw [Nat.mul_comm] at hdm; rw [hlo_v, hq]; omega
  obtain ⟨b0, hb0_eq⟩ : ∃ x, x = q % 2 := ⟨_, rfl⟩
  obtain ⟨b1, hb1_eq⟩ : ∃ x, x = (q / 2) % 2 := ⟨_, rfl⟩
  obtain ⟨b2, hb2_eq⟩ : ∃ x, x = q / 4 := ⟨_, rfl⟩
  have hq_bits : q = b0 + 2 * b1 + 4 * b2 := by rw [hb0_eq, hb1_eq, hb2_eq]; omega
  have hb0_lt : b0 < 2 := by rw [hb0_eq]; omega
  have hb1_lt : b1 < 2 := by rw [hb1_eq]; omega
  have hb2_lt : b2 < 2 := by rw [hb2_eq]; omega
  have hv_decomp : v = lo_v + b0 * 2 ^ (W - 2) + b1 * 2 ^ (W - 1) + b2 * 2 ^ W := by
    rw [hv_eq, hq_bits, hpowW1, hpowW, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_left_comm b1 2 (2 ^ (W - 2)), Nat.mul_left_comm b2 4 (2 ^ (W - 2))]
    omega
  have hk_w : keyW W (v % 2 ^ W) = 4 * lo_v + b0 + 2 * b1 := by
    unfold keyW
    rw [nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow, Nat.shiftLeft_eq,
        nat_shiftRight_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
    have hsum1_lt : lo_v + b0 * 2 ^ (W - 2) + b1 * 2 ^ (W - 1) < 2 ^ W := by
      have : b0 * 2 ^ (W - 2) + b1 * (2 * 2 ^ (W - 2)) = (b0 + 2 * b1) * 2 ^ (W - 2) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm b1 2 (2 ^ (W - 2))]
      have h3 : (b0 + 2 * b1) * 2 ^ (W - 2) ≤ 3 * 2 ^ (W - 2) := Nat.mul_le_mul_right _ (by omega)
      rw [hpowW1, hpowW]; omega
    have hmodW : v % 2 ^ W = lo_v + b0 * 2 ^ (W - 2) + b1 * 2 ^ (W - 1) := by
      rw [hv_decomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum1_lt]
    rw [hmodW]
    have hsplit : lo_v + b0 * 2 ^ (W - 2) + b1 * 2 ^ (W - 1) = lo_v + (b0 + 2 * b1) * 2 ^ (W - 2) := by
      rw [hpowW1, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm b1 2 (2 ^ (W - 2))]; omega
    have h1 : (lo_v + b0 * 2 ^ (W - 2) + b1 * 2 ^ (W - 1)) % 2 ^ (W - 2) = lo_v := by
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt]
    have h2 : (lo_v + b0 * 2 ^ (W - 2) + b1 * 2 ^ (W - 1)) / 2 ^ (W - 2) = b0 + 2 * b1 := by
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
    rw [h1, h2]; omega
  have hk_w1 : keyW (W + 1) v = 4 * lo_v + b0 * 2 ^ W + b1 + 2 * b2 := by
    unfold keyW
    rw [show W + 1 - 2 = W - 1 by omega, nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow,
        Nat.shiftLeft_eq, nat_shiftRight_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
    have hsum0_lt : lo_v + b0 * 2 ^ (W - 2) < 2 ^ (W - 1) := by
      have : b0 * 2 ^ (W - 2) ≤ 1 * 2 ^ (W - 2) := Nat.mul_le_mul_right _ (by omega)
      rw [hpowW1]; omega
    have hsplit : v = (lo_v + b0 * 2 ^ (W - 2)) + (b1 + 2 * b2) * 2 ^ (W - 1) := by
      rw [hv_decomp, hpowW, hpowW1, Nat.add_mul, Nat.mul_assoc,
          Nat.mul_left_comm 2 b2 (2 * 2 ^ (W - 2)),
          show 2 * (2 * 2 ^ (W - 2)) = 4 * 2 ^ (W - 2) by omega]
      omega
    have h1 : v % 2 ^ (W - 1) = lo_v + b0 * 2 ^ (W - 2) := by
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum0_lt]
    have h2 : v / 2 ^ (W - 1) = b1 + 2 * b2 := by
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hsum0_lt, Nat.zero_add]
    rw [h1, h2, Nat.add_mul, Nat.mul_assoc, show 2 ^ (W - 2) * 4 = 2 ^ W by omega]
    omega
  rw [hk_w, hk_w1]
  unfold widen1Fast; dsimp only
  rw [nat_shift1_eq_pow]
  have hltW : 4 * lo_v + 3 < 2 ^ W := by omega
  have h4W : 4 ∣ 2 ^ W := by rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨cW, hcW⟩ := h4W
  simp only [testBit_nat_lor, testBit_nat_shiftLeft, testBit_nat_land, testBit_nat_shiftRight,
      testBit_p0_iff hW]
  rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
  rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl <;>
  rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_zero, Nat.mul_one]
  · simp [show 4 * lo_v < 2 ^ W by omega, show (4 * lo_v) % 4 = 0 by omega,
          show ¬ (2 ^ W ≤ 4 * lo_v) by omega]
    cases hl : S.testBit (4 * lo_v) <;> simp <;> omega
  · simp [show 4 * lo_v + 2 < 2 ^ W by omega, show ¬ (2 ^ W ≤ 4 * lo_v + 2) by omega,
          show 2 ≤ 4 * lo_v + 2 by omega, show 4 * lo_v + 2 - 2 = 4 * lo_v by omega,
          show 1 ≤ 4 * lo_v + 2 by omega, show 4 * lo_v + 2 - 1 = 4 * lo_v + 1 by omega,
          show (4 * lo_v) % 4 = 0 by omega]
    cases hl : S.testBit (4 * lo_v) <;> simp <;> omega
  · simp [show 4 * lo_v + 1 < 2 ^ W by omega, show ¬ (2 ^ W ≤ 4 * lo_v + 1) by omega,
          show 1 ≤ 4 * lo_v + 1 by omega, show 4 * lo_v + 1 - 1 = 4 * lo_v by omega,
          show (4 * lo_v) % 4 = 0 by omega,
          show 2 + 4 * lo_v = 4 * lo_v + 2 by omega]
    cases hl : S.testBit (4 * lo_v + 2) <;> simp <;> omega
  · simp [show 4 * lo_v < 2 ^ W by omega, show 4 * lo_v + 1 + 2 < 2 ^ W by omega,
          show ¬ (2 ^ W ≤ 4 * lo_v + 1 + 2) by omega,
          show 3 ≤ 4 * lo_v + 1 + 2 by omega, show 4 * lo_v + 1 + 2 - 3 = 4 * lo_v by omega,
          show 2 ≤ 4 * lo_v + 1 + 2 by omega, show 4 * lo_v + 1 + 2 - 2 = 4 * lo_v + 1 by omega,
          show 1 ≤ 4 * lo_v + 1 + 2 by omega, show 4 * lo_v + 1 + 2 - 1 = 4 * lo_v + 2 by omega,
          show (4 * lo_v) % 4 = 0 by omega,
          show (4 * lo_v + 1 + 2) % 4 ≠ 0 by omega,
          show 2 + 4 * lo_v = 4 * lo_v + 2 by omega]
  · simp [show 2 ^ W ≤ 4 * lo_v + 2 ^ W by omega, show 4 * lo_v + 2 ^ W - 2 ^ W = 4 * lo_v by omega,
          show ¬ (4 * lo_v + 2 ^ W < 2 ^ W) by omega,
          show 4 * lo_v < 2 ^ W by omega, show (4 * lo_v) % 4 = 0 by omega,
          show 1 + 4 * lo_v = 4 * lo_v + 1 by omega]
    cases hl : S.testBit (4 * lo_v + 1) <;> simp <;> omega
  · simp [show 2 ^ W ≤ 4 * lo_v + 2 ^ W + 2 by omega, show 4 * lo_v + 2 ^ W + 2 - 2 ^ W = 4 * lo_v + 2 by omega,
          show ¬ (4 * lo_v + 2 ^ W + 2 < 2 ^ W) by omega,
          show 2 ≤ 4 * lo_v + 2 by omega, show 4 * lo_v + 2 - 2 = 4 * lo_v by omega,
          show 1 ≤ 4 * lo_v + 2 by omega, show 4 * lo_v + 2 - 1 = 4 * lo_v + 1 by omega,
          show 4 * lo_v < 2 ^ W by omega, show (4 * lo_v) % 4 = 0 by omega,
          show 1 + 4 * lo_v = 4 * lo_v + 1 by omega]
    cases hl : S.testBit (4 * lo_v + 1) <;> simp <;> omega
  · simp [show 2 ^ W ≤ 4 * lo_v + 2 ^ W + 1 by omega, show 4 * lo_v + 2 ^ W + 1 - 2 ^ W = 4 * lo_v + 1 by omega,
          show ¬ (4 * lo_v + 2 ^ W + 1 < 2 ^ W) by omega,
          show 1 ≤ 4 * lo_v + 1 by omega, show 4 * lo_v + 1 - 1 = 4 * lo_v by omega,
          show 4 * lo_v < 2 ^ W by omega, show (4 * lo_v) % 4 = 0 by omega,
          show 3 + 4 * lo_v = 4 * lo_v + 1 + 2 by omega]
    cases hl : S.testBit (4 * lo_v + 1 + 2) <;> simp <;> omega
  · simp [show 2 ^ W ≤ 4 * lo_v + 2 ^ W + 1 + 2 by omega, show 4 * lo_v + 2 ^ W + 1 + 2 - 2 ^ W = 4 * lo_v + 3 by omega,
          show ¬ (4 * lo_v + 2 ^ W + 1 + 2 < 2 ^ W) by omega,
          show 3 ≤ 4 * lo_v + 3 by omega, show 4 * lo_v + 3 - 3 = 4 * lo_v by omega,
          show 2 ≤ 4 * lo_v + 3 by omega, show 4 * lo_v + 3 - 2 = 4 * lo_v + 1 by omega,
          show 1 ≤ 4 * lo_v + 3 by omega, show 4 * lo_v + 3 - 1 = 4 * lo_v + 2 by omega,
          show 4 * lo_v < 2 ^ W by omega, show (4 * lo_v) % 4 = 0 by omega,
          show 3 + 4 * lo_v = 4 * lo_v + 1 + 2 by omega]
    cases hl : S.testBit (4 * lo_v + 1 + 2) <;> simp <;> omega

private theorem widen1Fast_hits {W S : Nat} {row : Nat → Bool} (hW : 5 ≤ W)
    (hS : S.testBit (keyW W (encOddW W row)) = true) :
    (widen1Fast W S).testBit (keyW (W + 1) (encOddW (W + 1) row)) = true := by
  rw [widen1Fast_iff_aux hW (encOddW_lt (W + 1) row), encOddW_mod_eq (by omega) row]; exact hS

private theorem widen1Fast_rev {W S : Nat} {row : Nat → Bool} (hW : 5 ≤ W)
    (hS : (widen1Fast W S).testBit (keyW (W + 1) (encOddW (W + 1) row)) = true) :
    S.testBit (keyW W (encOddW W row)) = true := by
  rw [widen1Fast_iff_aux hW (encOddW_lt (W + 1) row), encOddW_mod_eq (by omega) row] at hS; exact hS

private theorem testBit_dup4_land_p0 {W x k : Nat} (hW : 5 ≤ W) :
    (dup4 (Nat.land x (buildStrideMask (W - 5) 0x11111111))).testBit k =
      (decide (k < 2 ^ W) && x.testBit (k - k % 4)) := by
  have hpowW4 : 4 ∣ 2 ^ W := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.pow_dvd_pow 2 (by omega)
  unfold dup4; dsimp only
  simp only [testBit_nat_lor, testBit_nat_shiftLeft, testBit_nat_land, testBit_p0_iff hW]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · rw [h, Nat.sub_zero]
    by_cases hk : k < 2 ^ W
    · simp [hk]
      cases hx : x.testBit k <;> simp <;> omega
    · simp [hk]
      omega
  · rw [h]
    have h1 : 1 ≤ k := by omega
    have hlt_iff : (k - 1 < 2 ^ W) ↔ (k < 2 ^ W) := by obtain ⟨c, hc⟩ := hpowW4; omega
    by_cases hk : k < 2 ^ W
    · simp [hk, h1, hlt_iff.mpr hk, show (k - 1) % 4 = 0 by omega]
      cases hx : x.testBit (k - 1) <;> simp <;> omega
    · simp [hk, h1, show ¬ (k - 1 < 2 ^ W) from fun h' => hk (hlt_iff.mp h')]
      omega
  · rw [h]
    have h2 : 2 ≤ k := by omega
    have h1 : 1 ≤ k := by omega
    have hlt_iff : (k - 2 < 2 ^ W) ↔ (k < 2 ^ W) := by obtain ⟨c, hc⟩ := hpowW4; omega
    by_cases hk : k < 2 ^ W
    · simp [hk, h2, h1, hlt_iff.mpr hk, show (k - 2) % 4 = 0 by omega,
            show (k - 1) % 4 ≠ 0 by omega]
      cases hx : x.testBit (k - 2) <;> simp <;> omega
    · simp [hk, h2, h1, show ¬ (k - 2 < 2 ^ W) from fun h' => hk (hlt_iff.mp h'),
            show (k - 1) % 4 ≠ 0 by omega]
      omega
  · rw [h]
    have h2 : 2 ≤ k := by omega
    have h1 : 1 ≤ k := by omega
    have hlt_iff : (k - 3 < 2 ^ W) ↔ (k < 2 ^ W) := by obtain ⟨c, hc⟩ := hpowW4; omega
    by_cases hk : k < 2 ^ W
    · simp [hk, h2, h1, show 1 ≤ k - 2 by omega, show k - 2 - 1 = k - 3 by omega,
            hlt_iff.mpr hk, show (k - 3) % 4 = 0 by omega,
            show (k - 1) % 4 ≠ 0 by omega, show (k - 2) % 4 ≠ 0 by omega]
    · simp [hk, h2, h1, show 1 ≤ k - 2 by omega, show k - 2 - 1 = k - 3 by omega,
            show ¬ (k - 3 < 2 ^ W) from fun h' => hk (hlt_iff.mp h'),
            show (k - 1) % 4 ≠ 0 by omega, show (k - 2) % 4 ≠ 0 by omega]

private theorem widen2Fast_iff_aux {W S v : Nat} (hW : 5 ≤ W) (hv : v < 2 ^ (W + 2)) :
    (widen2Fast W S).testBit (keyW (W + 2) v) = S.testBit (keyW W (v % 2 ^ W)) := by
  let u := v % 2 ^ W
  have hu_lt : u < 2 ^ W := Nat.mod_lt v (Nat.two_pow_pos W)
  have hpowW : 2 ^ W = 4 * 2 ^ (W - 2) := by
    calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
    _ = 4 * 2 ^ (W - 2) := Nat.mul_comm _ _
  obtain ⟨lo, hlo⟩ : ∃ x, x = u % 2 ^ (W - 2) := ⟨_, rfl⟩
  obtain ⟨hi, hhi_eq⟩ : ∃ x, x = u / 2 ^ (W - 2) := ⟨_, rfl⟩
  obtain ⟨top, htop_eq⟩ : ∃ x, x = v / 2 ^ W := ⟨_, rfl⟩
  have hlo_lt : lo < 2 ^ (W - 2) := hlo ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have hhi_lt : hi < 4 := hhi_eq ▸ Nat.div_lt_of_lt_mul (by omega)
  have htop_lt : top < 4 := by
    have hp : 2 ^ (W + 2) = 2 ^ W * 4 := by rw [Nat.pow_add]
    rw [htop_eq]; exact Nat.div_lt_of_lt_mul (by omega)
  have hk_w : keyW W u = 4 * lo + hi := by
    unfold keyW
    rw [nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow, Nat.shiftLeft_eq,
        nat_shiftRight_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl, ← hlo, ← hhi_eq]
    omega
  have hk_w2 : keyW (W + 2) v = 4 * lo + hi * 2 ^ W + top := by
    unfold keyW
    rw [show W + 2 - 2 = W by omega, nat_add_eq, nat_shiftLeft_eq, nat_shift1_eq_pow,
        Nat.shiftLeft_eq, nat_shiftRight_eq, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 2 = 4 from rfl, ← htop_eq]
    have hdm := Nat.div_add_mod u (2 ^ (W - 2))
    have hmul : u * 4 = 4 * lo + hi * 2 ^ W := by
      have : u = lo + hi * 2 ^ (W - 2) := by rw [hlo, hhi_eq, Nat.mul_comm]; omega
      conv => lhs; rw [this]
      rw [Nat.add_mul, Nat.mul_assoc, show 2 ^ (W - 2) * 4 = 2 ^ W by omega, Nat.mul_comm _ 4]
    change u * 4 + top = 4 * lo + hi * 2 ^ W + top
    omega
  rw [hk_w, hk_w2]
  unfold widen2Fast; dsimp only
  rw [nat_shift1_eq_pow, nat_shiftL1_eq_mul2]
  simp only [testBit_nat_lor, testBit_nat_shiftLeft, testBit_dup4_land_p0 hW, testBit_nat_shiftRight]
  have hltW : 4 * lo + top < 2 ^ W := by omega
  rcases (by omega : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3) with rfl | rfl | rfl | rfl
  · simp [hltW, show ¬ (2 ^ W ≤ 4 * lo + top) by omega, show ¬ (2 ^ W * 2 ≤ 4 * lo + top) by omega,
          show (4 * lo + top) % 4 = top by omega, show 4 * lo + top - top = 4 * lo by omega]
  · simp only [Nat.one_mul]
    simp [show 2 ^ W ≤ 4 * lo + 2 ^ W + top by omega,
          show ¬ (4 * lo + 2 ^ W + top < 2 ^ W) by omega,
          show ¬ (2 ^ W * 2 ≤ 4 * lo + 2 ^ W + top) by omega,
          show 4 * lo + 2 ^ W + top - 2 ^ W = 4 * lo + top by omega,
          hltW, show (4 * lo + top) % 4 = top by omega, show 4 * lo + top - top = 4 * lo by omega,
          show 1 + 4 * lo = 4 * lo + 1 by omega]
  · simp [show 2 ^ W * 2 ≤ 4 * lo + 2 * 2 ^ W + top by omega,
          show ¬ (4 * lo + 2 * 2 ^ W + top < 2 ^ W) by omega,
          show ¬ (4 * lo + 2 * 2 ^ W + top - 2 ^ W < 2 ^ W) by omega,
          show 4 * lo + 2 * 2 ^ W + top - 2 ^ W * 2 = 4 * lo + top by omega,
          show ¬ (2 ^ W ≤ 4 * lo + top) by omega,
          hltW, show (4 * lo + top) % 4 = top by omega, show 4 * lo + top - top = 4 * lo by omega,
          show 2 + 4 * lo = 4 * lo + 2 by omega]
  · simp [show 2 ^ W * 2 ≤ 4 * lo + 3 * 2 ^ W + top by omega,
          show 2 ^ W ≤ 4 * lo + 3 * 2 ^ W + top - 2 ^ W * 2 by omega,
          show ¬ (4 * lo + 3 * 2 ^ W + top < 2 ^ W) by omega,
          show ¬ (4 * lo + 3 * 2 ^ W + top - 2 ^ W < 2 ^ W) by omega,
          show ¬ (4 * lo + 3 * 2 ^ W + top - 2 ^ W * 2 < 2 ^ W) by omega,
          show 4 * lo + 3 * 2 ^ W + top - 2 ^ W * 2 - 2 ^ W = 4 * lo + top by omega,
          hltW, show (4 * lo + top) % 4 = top by omega, show 4 * lo + top - top = 4 * lo by omega,
          show 3 + 4 * lo = 4 * lo + 3 by omega]

private theorem widen2Fast_hits {W S : Nat} {row : Nat → Bool} (hW : 5 ≤ W)
    (hS : S.testBit (keyW W (encOddW W row)) = true) :
    (widen2Fast W S).testBit (keyW (W + 2) (encOddW (W + 2) row)) = true := by
  rw [widen2Fast_iff_aux hW (encOddW_lt (W + 2) row), encOddW_mod_eq (by omega) row]; exact hS

private theorem widen2Fast_rev {W S : Nat} {row : Nat → Bool} (hW : 5 ≤ W)
    (hS : (widen2Fast W S).testBit (keyW (W + 2) (encOddW (W + 2) row)) = true) :
    S.testBit (keyW W (encOddW W row)) = true := by
  rw [widen2Fast_iff_aux hW (encOddW_lt (W + 2) row), encOddW_mod_eq (by omega) row] at hS; exact hS

private theorem runSched_hits (R : Nat → Bool) :
    ∀ (sched : List (Nat × Nat)) (W s S : Nat) (bs : List Bool),
      5 ≤ W → schedValid W bs sched = true →
      S.testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true →
      (∀ i, i < bs.length → u R (s + 1 + i) = bs.getD i false) →
      (runSched W S bs sched).testBit
        (keyW (schedEndW W sched)
          (encOddW (schedEndW W sched) (drv altCol R (2 * (s + bs.length) + 1)))) = true
  | [], W, s, S, bs, _, hval, hS, _ => by
    dsimp only [schedValid, runSched, schedEndW] at hval ⊢
    rw [List.isEmpty_iff] at hval; subst hval; simpa using hS
  | (W', k) :: rest, W, s, S, bs, hW, hval, hS, hobs => by
    dsimp only [schedValid, runSched, schedEndW] at hval ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨hW_or, hk_le⟩, hval_rest⟩ := hval
    have hW'_ge : 5 ≤ W' := by rcases hW_or with (rfl | rfl) | rfl <;> omega
    let S' := if W' = W then S else if W' = W + 1 then widen1Fast W S else widen2Fast W S
    have hS' : S'.testBit (keyW W' (encOddW W' (drv altCol R (2 * s + 1)))) = true := by
      dsimp only [S']
      rcases hW_or with (rfl | rfl) | rfl
      · simp [hS]
      · simp only [show ¬ (W + 1 = W) by omega, ↓reduceIte]
        exact widen1Fast_hits hW hS
      · simp only [show ¬ (W + 2 = W) by omega, show ¬ (W + 2 = W + 1) by omega, ↓reduceIte]
        exact widen2Fast_hits hW hS
    have htake := runStep4Opt_hits W' hW'_ge R (bs.take k) s S' hS' (fun i hi => by
      rw [List.length_take] at hi
      have hi' : i < bs.length := by omega
      rw [hobs i hi', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by omega)])
    rw [List.length_take, Nat.min_eq_left hk_le] at htake
    have hrec := runSched_hits R rest W' (s + k) (runStep4Opt W' S' (bs.take k)) (bs.drop k)
      hW'_ge hval_rest htake (fun i hi => by
        rw [List.length_drop] at hi
        rw [show s + k + 1 + i = s + 1 + (k + i) by omega, hobs (k + i) (by omega),
            List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop])
    rwa [List.length_drop, show s + k + (bs.length - k) = s + bs.length by omega] at hrec

/-! #### Warm-Start Soundness (`warm4G2`, `warm4G3`, `warm4G4`, `warm4G5`) -/

private theorem warm4LoopG2_hits (W : Nat) (hW : 7 ≤ W) :
    ∀ N q r acc x1 x2, q < N → (r = 4 ∨ r = 8 ∨ r = 12) →
      Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W →
      (warm4LoopG2 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) N acc).testBit
        (keyW W (oddDstepW W (Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3) x1 x2)) = true
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | n + 1, q, r, acc, x1, x2, hlt, hr, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4LoopG2 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih => intro y a h; exact ih y _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono h)))
    dsimp only [warm4LoopG2]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2)))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2))
      · exact mono q _ _ (insOdd4Fast_hits (by omega) hltW x1 x2)
    · exact warm4LoopG2_hits W hW n q r _ x1 x2 (by omega) hr hltW

private theorem warm4LoopG3_hits (W : Nat) (hW : 7 ≤ W) :
    ∀ N q r acc x1 x2, q < N → (r = 7 ∨ r = 11 ∨ r = 15) →
      Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W →
      (warm4LoopG3 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) N acc).testBit
        (keyW W (oddDstepW W (Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3) x1 x2)) = true
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | n + 1, q, r, acc, x1, x2, hlt, hr, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4LoopG3 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih => intro y a h; exact ih y _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono h)))
    dsimp only [warm4LoopG3]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2)))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2))
      · exact mono q _ _ (insOdd4Fast_hits (by omega) hltW x1 x2)
    · exact warm4LoopG3_hits W hW n q r _ x1 x2 (by omega) hr hltW

private theorem warm4LoopG4_hits (W : Nat) (hW : 7 ≤ W) :
    ∀ N q r acc x1 x2, q < N → (r = 0 ∨ r = 2 ∨ r = 6 ∨ r = 10 ∨ r = 14) →
      Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W →
      (warm4LoopG4 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) N acc).testBit
        (keyW W (oddDstepW W (Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3) x1 x2)) = true
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | n + 1, q, r, acc, x1, x2, hlt, hr, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4LoopG4 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih =>
        intro y a h
        exact ih y _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono h)))))
    dsimp only [warm4LoopG4]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono
          (insOdd4Fast_hits (by omega) (by simpa using hltW) x1 x2)))))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2))))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2)))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2))
      · exact mono q _ _ (insOdd4Fast_hits (by omega) hltW x1 x2)
    · exact warm4LoopG4_hits W hW n q r _ x1 x2 (by omega) hr hltW

private theorem warm4LoopG5_hits (W : Nat) (hW : 7 ≤ W) :
    ∀ N q r acc x1 x2, q < N → (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 9 ∨ r = 13) →
      Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W →
      (warm4LoopG5 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) N acc).testBit
        (keyW W (oddDstepW W (Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3) x1 x2)) = true
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | n + 1, q, r, acc, x1, x2, hlt, hr, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4LoopG5 (W - 2) (W - 3) (Nat.shiftLeft 1 (W - 1) - 1) (Nat.shiftLeft 1 (W - 2) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih =>
        intro y a h
        exact ih y _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono h)))))
    dsimp only [warm4LoopG5]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2)))))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2))))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2)))
      · exact mono q _ _ (insOdd4Fast_mono (insOdd4Fast_hits (by omega) hltW x1 x2))
      · exact mono q _ _ (insOdd4Fast_hits (by omega) hltW x1 x2)
    · exact warm4LoopG5_hits W hW n q r _ x1 x2 (by omega) hr hltW

private theorem gap2_mod16_check :
    (List.range 16).all (fun k4 =>
      let u7 := k4 <<< 3
      let v5 := oddDstepW 5 (u7 % 32) (u7.testBit 5) (u7.testBit 6)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      !( !Nat.beq (v5 % 8) 0 && Nat.beq v3 0 ) ||
        Nat.beq (k4 % 16) 4 || Nat.beq (k4 % 16) 8 || Nat.beq (k4 % 16) 12) = true := by
  decide +kernel

private theorem gap3_mod16_check :
    (List.range 64).all (fun k6 =>
      let u9 := k6 <<< 3
      let v7 := oddDstepW 7 (u9 % 128) (u9.testBit 7) (u9.testBit 8)
      let v5 := oddDstepW 5 (v7 % 32) (v7.testBit 5) (v7.testBit 6)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      !( !Nat.beq (v7 % 8) 0 && !Nat.beq (v5 % 8) 0 && Nat.beq v3 0 ) ||
        Nat.beq (k6 % 16) 7 || Nat.beq (k6 % 16) 11 || Nat.beq (k6 % 16) 15) = true := by
  decide +kernel

private theorem gap4_mod16_check :
    (List.range 256).all (fun k8 =>
      let u11 := k8 <<< 3
      let v9 := oddDstepW 9 (u11 % 512) (u11.testBit 9) (u11.testBit 10)
      let v7 := oddDstepW 7 (v9 % 128) (v9.testBit 7) (v9.testBit 8)
      let v5 := oddDstepW 5 (v7 % 32) (v7.testBit 5) (v7.testBit 6)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      !( !Nat.beq (v9 % 8) 0 && !Nat.beq (v7 % 8) 0 && !Nat.beq (v5 % 8) 0 && Nat.beq v3 0 ) ||
        Nat.beq (k8 % 16) 0 || Nat.beq (k8 % 16) 2 || Nat.beq (k8 % 16) 6 ||
        Nat.beq (k8 % 16) 10 || Nat.beq (k8 % 16) 14) = true := by
  decide +kernel

private theorem gap5_mod16_check :
    (List.range 1024).all (fun k10 =>
      let u13 := k10 <<< 3
      let v11 := oddDstepW 11 (u13 % 2048) (u13.testBit 11) (u13.testBit 12)
      let v9 := oddDstepW 9 (v11 % 512) (v11.testBit 9) (v11.testBit 10)
      let v7 := oddDstepW 7 (v9 % 128) (v9.testBit 7) (v9.testBit 8)
      let v5 := oddDstepW 5 (v7 % 32) (v7.testBit 5) (v7.testBit 6)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      !( !Nat.beq (v11 % 8) 0 && !Nat.beq (v9 % 8) 0 && !Nat.beq (v7 % 8) 0 &&
         !Nat.beq (v5 % 8) 0 && Nat.beq v3 0 ) ||
        Nat.beq (k10 % 16) 1 || Nat.beq (k10 % 16) 3 || Nat.beq (k10 % 16) 5 ||
        Nat.beq (k10 % 16) 9 || Nat.beq (k10 % 16) 13) = true := by
  decide +kernel

private theorem encOddW_step_reduce (W : Nat) (R : Nat → Bool) (t : Nat) (ht : t % 2 = 1) :
    encOddW W (drv altCol R (t + 2)) =
      oddDstepW W (encOddW (W + 2) (drv altCol R t) % 2 ^ W)
        ((encOddW (W + 2) (drv altCol R t)).testBit W)
        ((encOddW (W + 2) (drv altCol R t)).testBit (W + 1)) := by
  rw [encOddW_drv_step2 W R t ht, encOddW_mod_eq (by omega) _]
  have h1 : (encOddW (W + 2) (drv altCol R t)).testBit W = drv altCol R t (W + 1) := by
    rw [testBit_encOddW]; simp
  have h2 : (encOddW (W + 2) (drv altCol R t)).testBit (W + 1) = drv altCol R t (W + 2) := by
    rw [testBit_encOddW]; simp
  rw [h1, h2]

private theorem u_eq_mod8_zero {W : Nat} (hW : 3 ≤ W) (R : Nat → Bool) (s : Nat) :
    u R (s + 1) = decide (encOddW W (drv altCol R (2 * s + 1)) % 8 = 0) := by
  have he := testBit_encOddW W (drv altCol R (2 * (s + 1) + 1)) 0
  simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
  have hstep := encOddW_drv_step2 W R (2 * s + 1) (by omega)
  rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at hstep
  change drv altCol R (2 * (s + 1) + 1) 1 = _
  rw [← he, hstep, oddDstepW_bit0_iff hW]

private theorem mod8_zero_of_u_true {W : Nat} (hW : 3 ≤ W) (R : Nat → Bool) (s : Nat)
    (h : u R (s + 1) = true) : encOddW W (drv altCol R (2 * s + 1)) % 8 = 0 := by
  have hu := u_eq_mod8_zero hW R s
  rw [h] at hu; exact of_decide_eq_true hu.symm

private theorem mod8_ne_zero_of_u_false {W : Nat} (hW : 3 ≤ W) (R : Nat → Bool) (s : Nat)
    (h : u R (s + 1) = false) : Nat.beq (encOddW W (drv altCol R (2 * s + 1)) % 8) 0 = false := by
  have hu := u_eq_mod8_zero hW R s
  rw [h] at hu
  cases hb : Nat.beq (encOddW W (drv altCol R (2 * s + 1)) % 8) 0 with
  | false => rfl
  | true =>
    have h0 := Nat.eq_of_beq_eq_true hb
    rw [h0] at hu; simp at hu

private theorem warm4G2_hits {W s : Nat} (hW : 7 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: false :: true :: bs)) :
    (warm4G2 W).testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
  let sp := s - 1
  have hsp : sp + 1 = s := by omega
  have hu0 : u R (sp + 1) = true := by rw [hsp]; simpa using hr 0 (by simp)
  have hu1 : u R (s + 1) = false := hr 1 (by simp)
  have hu2 : u R (s + 2) = true := hr 2 (by simp)
  have h7mod : encOddW 7 (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by decide) R sp hu0
  have hWmod : encOddW W (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by omega) R sp hu0
  let k4 := encOddW 7 (drv altCol R (2 * sp + 1)) / 8
  have hk4_lt : k4 < 16 := by have := encOddW_lt 7 (drv altCol R (2 * sp + 1)); omega
  have hu7 : encOddW 7 (drv altCol R (2 * sp + 1)) = k4 <<< 3 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]; omega
  have hv5 : encOddW 5 (drv altCol R (2 * s + 1)) =
      oddDstepW 5 ((k4 <<< 3) % 32) ((k4 <<< 3).testBit 5) ((k4 <<< 3).testBit 6) := by
    have h := encOddW_step_reduce 5 R (2 * sp + 1) (by omega)
    rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, hu7] at h; exact h
  have hv3 : encOddW 3 (drv altCol R (2 * (s + 1) + 1)) =
      oddDstepW 3 (encOddW 5 (drv altCol R (2 * s + 1)) % 8)
        ((encOddW 5 (drv altCol R (2 * s + 1))).testBit 3)
        ((encOddW 5 (drv altCol R (2 * s + 1))).testBit 4) := by
    have h := encOddW_step_reduce 3 R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at h; exact h
  have hb1 := mod8_ne_zero_of_u_false (W := 5) (by decide) R s hu1
  have hb2 : encOddW 3 (drv altCol R (2 * (s + 1) + 1)) = 0 := by
    have h0 := mod8_zero_of_u_true (W := 3) (by decide) R (s + 1) hu2
    have hlt := encOddW_lt 3 (drv altCol R (2 * (s + 1) + 1)); omega
  have hm := List.all_eq_true.mp gap2_mod16_check k4 (List.mem_range.mpr hk4_lt)
  dsimp only at hm
  rw [← hv5, ← hv3, hb1, hb2] at hm
  simp only [Bool.not_false, Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Nat.beq_eq] at hm
  let k := encOddW W (drv altCol R (2 * sp + 1)) / 8
  have hmod7 : encOddW W (drv altCol R (2 * sp + 1)) % 128 = encOddW 7 (drv altCol R (2 * sp + 1)) % 128 := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, encOddW_mod_eq hW, encOddW_mod_eq (by decide)]
  have hr_eq : k % 16 = k4 % 16 := by dsimp only [k, k4]; omega
  let q := k / 16; let r := k % 16
  have hr_mem : r = 4 ∨ r = 8 ∨ r = 12 := by
    rw [show r = k4 % 16 from hr_eq]
    rcases hm with (h4 | h8) | h12
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr h12)
  have hq_lt : q < Nat.shiftLeft 1 (W - 7) := by
    rw [nat_shift1_eq_pow]
    have hlt := encOddW_lt W (drv altCol R (2 * sp + 1))
    have hp : 2 ^ W = 128 * 2 ^ (W - 7) := by
      calc 2 ^ W = 2 ^ ((W - 7) + 7) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 7) * 128 := by rw [Nat.pow_add]
      _ = 128 * 2 ^ (W - 7) := Nat.mul_comm _ _
    dsimp only [q, k]; omega
  have huW : encOddW W (drv altCol R (2 * sp + 1)) = Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 := by
    rw [nat_shiftLeft_eq, nat_add_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 4 = 16 from rfl, show (2 : Nat) ^ 3 = 8 from rfl]
    dsimp only [q, r, k]; omega
  have hltW : Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W := by
    rw [← huW]; exact encOddW_lt W _
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, huW] at hstep
  rw [hstep]
  exact warm4LoopG2_hits W hW _ q r 0 _ _ hq_lt hr_mem hltW

private theorem warm4G3_hits {W s : Nat} (hW : 7 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: false :: false :: true :: bs)) :
    (warm4G3 W).testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
  let sp := s - 1
  have hsp : sp + 1 = s := by omega
  have hu0 : u R (sp + 1) = true := by rw [hsp]; simpa using hr 0 (by simp)
  have hu1 : u R (s + 1) = false := hr 1 (by simp)
  have hu2 : u R (s + 2) = false := hr 2 (by simp)
  have hu3 : u R (s + 3) = true := hr 3 (by simp)
  have h9mod : encOddW 9 (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by decide) R sp hu0
  have hWmod : encOddW W (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by omega) R sp hu0
  let k6 := encOddW 9 (drv altCol R (2 * sp + 1)) / 8
  have hk6_lt : k6 < 64 := by have := encOddW_lt 9 (drv altCol R (2 * sp + 1)); omega
  have hu9 : encOddW 9 (drv altCol R (2 * sp + 1)) = k6 <<< 3 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]; omega
  have hv7 : encOddW 7 (drv altCol R (2 * s + 1)) =
      oddDstepW 7 ((k6 <<< 3) % 128) ((k6 <<< 3).testBit 7) ((k6 <<< 3).testBit 8) := by
    have h := encOddW_step_reduce 7 R (2 * sp + 1) (by omega)
    rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, hu9] at h; exact h
  have hv5 : encOddW 5 (drv altCol R (2 * (s + 1) + 1)) =
      oddDstepW 5 (encOddW 7 (drv altCol R (2 * s + 1)) % 32)
        ((encOddW 7 (drv altCol R (2 * s + 1))).testBit 5)
        ((encOddW 7 (drv altCol R (2 * s + 1))).testBit 6) := by
    have h := encOddW_step_reduce 5 R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at h; exact h
  have hv3 : encOddW 3 (drv altCol R (2 * (s + 2) + 1)) =
      oddDstepW 3 (encOddW 5 (drv altCol R (2 * (s + 1) + 1)) % 8)
        ((encOddW 5 (drv altCol R (2 * (s + 1) + 1))).testBit 3)
        ((encOddW 5 (drv altCol R (2 * (s + 1) + 1))).testBit 4) := by
    have h := encOddW_step_reduce 3 R (2 * (s + 1) + 1) (by omega)
    rw [show 2 * (s + 1) + 1 + 2 = 2 * (s + 2) + 1 by omega] at h; exact h
  have hb1 := mod8_ne_zero_of_u_false (W := 7) (by decide) R s hu1
  have hb2 := mod8_ne_zero_of_u_false (W := 5) (by decide) R (s + 1) hu2
  have hb3 : encOddW 3 (drv altCol R (2 * (s + 2) + 1)) = 0 := by
    have h0 := mod8_zero_of_u_true (W := 3) (by decide) R (s + 2) hu3
    have hlt := encOddW_lt 3 (drv altCol R (2 * (s + 2) + 1)); omega
  have hm := List.all_eq_true.mp gap3_mod16_check k6 (List.mem_range.mpr hk6_lt)
  dsimp only at hm
  rw [← hv7, ← hv5, ← hv3, hb1, hb2, hb3] at hm
  simp only [Bool.not_false, Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Nat.beq_eq] at hm
  let k := encOddW W (drv altCol R (2 * sp + 1)) / 8
  have hmod7 : encOddW W (drv altCol R (2 * sp + 1)) % 128 = encOddW 9 (drv altCol R (2 * sp + 1)) % 128 := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, encOddW_mod_eq hW, encOddW_mod_eq (by decide)]
  have hr_eq : k % 16 = k6 % 16 := by dsimp only [k, k6]; omega
  let q := k / 16; let r := k % 16
  have hr_mem : r = 7 ∨ r = 11 ∨ r = 15 := by
    rw [show r = k6 % 16 from hr_eq]
    rcases hm with (h7 | h11) | h15
    · exact Or.inl h7
    · exact Or.inr (Or.inl h11)
    · exact Or.inr (Or.inr h15)
  have hq_lt : q < Nat.shiftLeft 1 (W - 7) := by
    rw [nat_shift1_eq_pow]
    have hlt := encOddW_lt W (drv altCol R (2 * sp + 1))
    have hp : 2 ^ W = 128 * 2 ^ (W - 7) := by
      calc 2 ^ W = 2 ^ ((W - 7) + 7) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 7) * 128 := by rw [Nat.pow_add]
      _ = 128 * 2 ^ (W - 7) := Nat.mul_comm _ _
    dsimp only [q, k]; omega
  have huW : encOddW W (drv altCol R (2 * sp + 1)) = Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 := by
    rw [nat_shiftLeft_eq, nat_add_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 4 = 16 from rfl, show (2 : Nat) ^ 3 = 8 from rfl]
    dsimp only [q, r, k]; omega
  have hltW : Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W := by
    rw [← huW]; exact encOddW_lt W _
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, huW] at hstep
  rw [hstep]
  exact warm4LoopG3_hits W hW _ q r 0 _ _ hq_lt hr_mem hltW

private theorem warm4G4_hits {W s : Nat} (hW : 7 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: false :: false :: false :: true :: bs)) :
    (warm4G4 W).testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
  let sp := s - 1
  have hsp : sp + 1 = s := by omega
  have hu0 : u R (sp + 1) = true := by rw [hsp]; simpa using hr 0 (by simp)
  have hu1 : u R (s + 1) = false := hr 1 (by simp)
  have hu2 : u R (s + 2) = false := hr 2 (by simp)
  have hu3 : u R (s + 3) = false := hr 3 (by simp)
  have hu4 : u R (s + 4) = true := hr 4 (by simp)
  have h11mod : encOddW 11 (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by decide) R sp hu0
  have hWmod : encOddW W (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by omega) R sp hu0
  let k8 := encOddW 11 (drv altCol R (2 * sp + 1)) / 8
  have hk8_lt : k8 < 256 := by have := encOddW_lt 11 (drv altCol R (2 * sp + 1)); omega
  have hu11 : encOddW 11 (drv altCol R (2 * sp + 1)) = k8 <<< 3 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]; omega
  have hv9 : encOddW 9 (drv altCol R (2 * s + 1)) =
      oddDstepW 9 ((k8 <<< 3) % 512) ((k8 <<< 3).testBit 9) ((k8 <<< 3).testBit 10) := by
    have h := encOddW_step_reduce 9 R (2 * sp + 1) (by omega)
    rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, hu11] at h; exact h
  have hv7 : encOddW 7 (drv altCol R (2 * (s + 1) + 1)) =
      oddDstepW 7 (encOddW 9 (drv altCol R (2 * s + 1)) % 128)
        ((encOddW 9 (drv altCol R (2 * s + 1))).testBit 7)
        ((encOddW 9 (drv altCol R (2 * s + 1))).testBit 8) := by
    have h := encOddW_step_reduce 7 R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at h; exact h
  have hv5 : encOddW 5 (drv altCol R (2 * (s + 2) + 1)) =
      oddDstepW 5 (encOddW 7 (drv altCol R (2 * (s + 1) + 1)) % 32)
        ((encOddW 7 (drv altCol R (2 * (s + 1) + 1))).testBit 5)
        ((encOddW 7 (drv altCol R (2 * (s + 1) + 1))).testBit 6) := by
    have h := encOddW_step_reduce 5 R (2 * (s + 1) + 1) (by omega)
    rw [show 2 * (s + 1) + 1 + 2 = 2 * (s + 2) + 1 by omega] at h; exact h
  have hv3 : encOddW 3 (drv altCol R (2 * (s + 3) + 1)) =
      oddDstepW 3 (encOddW 5 (drv altCol R (2 * (s + 2) + 1)) % 8)
        ((encOddW 5 (drv altCol R (2 * (s + 2) + 1))).testBit 3)
        ((encOddW 5 (drv altCol R (2 * (s + 2) + 1))).testBit 4) := by
    have h := encOddW_step_reduce 3 R (2 * (s + 2) + 1) (by omega)
    rw [show 2 * (s + 2) + 1 + 2 = 2 * (s + 3) + 1 by omega] at h; exact h
  have hb1 := mod8_ne_zero_of_u_false (W := 9) (by decide) R s hu1
  have hb2 := mod8_ne_zero_of_u_false (W := 7) (by decide) R (s + 1) hu2
  have hb3 := mod8_ne_zero_of_u_false (W := 5) (by decide) R (s + 2) hu3
  have hb4 : encOddW 3 (drv altCol R (2 * (s + 3) + 1)) = 0 := by
    have h0 := mod8_zero_of_u_true (W := 3) (by decide) R (s + 3) hu4
    have hlt := encOddW_lt 3 (drv altCol R (2 * (s + 3) + 1)); omega
  have hm := List.all_eq_true.mp gap4_mod16_check k8 (List.mem_range.mpr hk8_lt)
  dsimp only at hm
  rw [← hv9, ← hv7, ← hv5, ← hv3, hb1, hb2, hb3, hb4] at hm
  simp only [Bool.not_false, Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Nat.beq_eq] at hm
  let k := encOddW W (drv altCol R (2 * sp + 1)) / 8
  have hmod7 : encOddW W (drv altCol R (2 * sp + 1)) % 128 = encOddW 11 (drv altCol R (2 * sp + 1)) % 128 := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, encOddW_mod_eq hW, encOddW_mod_eq (by decide)]
  have hr_eq : k % 16 = k8 % 16 := by dsimp only [k, k8]; omega
  let q := k / 16; let r := k % 16
  have hr_mem : r = 0 ∨ r = 2 ∨ r = 6 ∨ r = 10 ∨ r = 14 := by
    rw [show r = k8 % 16 from hr_eq]
    rcases hm with (((h0 | h2) | h6) | h10) | h14
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h6))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h10)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h14)))
  have hq_lt : q < Nat.shiftLeft 1 (W - 7) := by
    rw [nat_shift1_eq_pow]
    have hlt := encOddW_lt W (drv altCol R (2 * sp + 1))
    have hp : 2 ^ W = 128 * 2 ^ (W - 7) := by
      calc 2 ^ W = 2 ^ ((W - 7) + 7) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 7) * 128 := by rw [Nat.pow_add]
      _ = 128 * 2 ^ (W - 7) := Nat.mul_comm _ _
    dsimp only [q, k]; omega
  have huW : encOddW W (drv altCol R (2 * sp + 1)) = Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 := by
    rw [nat_shiftLeft_eq, nat_add_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 4 = 16 from rfl, show (2 : Nat) ^ 3 = 8 from rfl]
    dsimp only [q, r, k]; omega
  have hltW : Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W := by
    rw [← huW]; exact encOddW_lt W _
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, huW] at hstep
  rw [hstep]
  exact warm4LoopG4_hits W hW _ q r 0 _ _ hq_lt hr_mem hltW

private theorem warm4G5_hits {W s : Nat} (hW : 7 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: false :: false :: false :: false :: true :: bs)) :
    (warm4G5 W).testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
  let sp := s - 1
  have hsp : sp + 1 = s := by omega
  have hu0 : u R (sp + 1) = true := by rw [hsp]; simpa using hr 0 (by simp)
  have hu1 : u R (s + 1) = false := hr 1 (by simp)
  have hu2 : u R (s + 2) = false := hr 2 (by simp)
  have hu3 : u R (s + 3) = false := hr 3 (by simp)
  have hu4 : u R (s + 4) = false := hr 4 (by simp)
  have hu5 : u R (s + 5) = true := hr 5 (by simp)
  have h13mod : encOddW 13 (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by decide) R sp hu0
  have hWmod : encOddW W (drv altCol R (2 * sp + 1)) % 8 = 0 := mod8_zero_of_u_true (by omega) R sp hu0
  let k10 := encOddW 13 (drv altCol R (2 * sp + 1)) / 8
  have hk10_lt : k10 < 1024 := by have := encOddW_lt 13 (drv altCol R (2 * sp + 1)); omega
  have hu13 : encOddW 13 (drv altCol R (2 * sp + 1)) = k10 <<< 3 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl]; omega
  have hv11 : encOddW 11 (drv altCol R (2 * s + 1)) =
      oddDstepW 11 ((k10 <<< 3) % 2048) ((k10 <<< 3).testBit 11) ((k10 <<< 3).testBit 12) := by
    have h := encOddW_step_reduce 11 R (2 * sp + 1) (by omega)
    rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, hu13] at h; exact h
  have hv9 : encOddW 9 (drv altCol R (2 * (s + 1) + 1)) =
      oddDstepW 9 (encOddW 11 (drv altCol R (2 * s + 1)) % 512)
        ((encOddW 11 (drv altCol R (2 * s + 1))).testBit 9)
        ((encOddW 11 (drv altCol R (2 * s + 1))).testBit 10) := by
    have h := encOddW_step_reduce 9 R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at h; exact h
  have hv7 : encOddW 7 (drv altCol R (2 * (s + 2) + 1)) =
      oddDstepW 7 (encOddW 9 (drv altCol R (2 * (s + 1) + 1)) % 128)
        ((encOddW 9 (drv altCol R (2 * (s + 1) + 1))).testBit 7)
        ((encOddW 9 (drv altCol R (2 * (s + 1) + 1))).testBit 8) := by
    have h := encOddW_step_reduce 7 R (2 * (s + 1) + 1) (by omega)
    rw [show 2 * (s + 1) + 1 + 2 = 2 * (s + 2) + 1 by omega] at h; exact h
  have hv5 : encOddW 5 (drv altCol R (2 * (s + 3) + 1)) =
      oddDstepW 5 (encOddW 7 (drv altCol R (2 * (s + 2) + 1)) % 32)
        ((encOddW 7 (drv altCol R (2 * (s + 2) + 1))).testBit 5)
        ((encOddW 7 (drv altCol R (2 * (s + 2) + 1))).testBit 6) := by
    have h := encOddW_step_reduce 5 R (2 * (s + 2) + 1) (by omega)
    rw [show 2 * (s + 2) + 1 + 2 = 2 * (s + 3) + 1 by omega] at h; exact h
  have hv3 : encOddW 3 (drv altCol R (2 * (s + 4) + 1)) =
      oddDstepW 3 (encOddW 5 (drv altCol R (2 * (s + 3) + 1)) % 8)
        ((encOddW 5 (drv altCol R (2 * (s + 3) + 1))).testBit 3)
        ((encOddW 5 (drv altCol R (2 * (s + 3) + 1))).testBit 4) := by
    have h := encOddW_step_reduce 3 R (2 * (s + 3) + 1) (by omega)
    rw [show 2 * (s + 3) + 1 + 2 = 2 * (s + 4) + 1 by omega] at h; exact h
  have hb1 := mod8_ne_zero_of_u_false (W := 11) (by decide) R s hu1
  have hb2 := mod8_ne_zero_of_u_false (W := 9) (by decide) R (s + 1) hu2
  have hb3 := mod8_ne_zero_of_u_false (W := 7) (by decide) R (s + 2) hu3
  have hb4 := mod8_ne_zero_of_u_false (W := 5) (by decide) R (s + 3) hu4
  have hb5 : encOddW 3 (drv altCol R (2 * (s + 4) + 1)) = 0 := by
    have h0 := mod8_zero_of_u_true (W := 3) (by decide) R (s + 4) hu5
    have hlt := encOddW_lt 3 (drv altCol R (2 * (s + 4) + 1)); omega
  have hm := List.all_eq_true.mp gap5_mod16_check k10 (List.mem_range.mpr hk10_lt)
  dsimp only at hm
  rw [← hv11, ← hv9, ← hv7, ← hv5, ← hv3, hb1, hb2, hb3, hb4, hb5] at hm
  simp only [Bool.not_false, Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Nat.beq_eq] at hm
  let k := encOddW W (drv altCol R (2 * sp + 1)) / 8
  have hmod7 : encOddW W (drv altCol R (2 * sp + 1)) % 128 = encOddW 13 (drv altCol R (2 * sp + 1)) % 128 := by
    rw [show (128 : Nat) = 2 ^ 7 from rfl, encOddW_mod_eq hW, encOddW_mod_eq (by decide)]
  have hr_eq : k % 16 = k10 % 16 := by dsimp only [k, k10]; omega
  let q := k / 16; let r := k % 16
  have hr_mem : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 9 ∨ r = 13 := by
    rw [show r = k10 % 16 from hr_eq]
    rcases hm with (((h1 | h3) | h5) | h9) | h13
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h9)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h13)))
  have hq_lt : q < Nat.shiftLeft 1 (W - 7) := by
    rw [nat_shift1_eq_pow]
    have hlt := encOddW_lt W (drv altCol R (2 * sp + 1))
    have hp : 2 ^ W = 128 * 2 ^ (W - 7) := by
      calc 2 ^ W = 2 ^ ((W - 7) + 7) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 7) * 128 := by rw [Nat.pow_add]
      _ = 128 * 2 ^ (W - 7) := Nat.mul_comm _ _
    dsimp only [q, k]; omega
  have huW : encOddW W (drv altCol R (2 * sp + 1)) = Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 := by
    rw [nat_shiftLeft_eq, nat_add_eq, nat_shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 4 = 16 from rfl, show (2 : Nat) ^ 3 = 8 from rfl]
    dsimp only [q, r, k]; omega
  have hltW : Nat.shiftLeft (Nat.add (Nat.shiftLeft q 4) r) 3 < 2 ^ W := by
    rw [← huW]; exact encOddW_lt W _
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega, huW] at hstep
  rw [hstep]
  exact warm4LoopG5_hits W hW _ q r 0 _ _ hq_lt hr_mem hltW

private theorem codesKeyMask16_mem_lt : ∀ (cs : List Nat) (acc u : Nat),
    u < 2 ^ 16 → (∀ c ∈ cs, c < 2 ^ 16) →
    (codesKeyMask16 cs acc).testBit (keyW 16 u) = true → acc.testBit (keyW 16 u) = true ∨ u ∈ cs
  | [], _, _, _, _, h => Or.inl h
  | c :: cs, acc, u, hu, hlt, h => by
    have hc_lt : c < 2 ^ 16 := hlt c (List.mem_cons.mpr (Or.inl rfl))
    have hcs_lt : ∀ x ∈ cs, x < 2 ^ 16 := fun x hx => hlt x (List.mem_cons.mpr (Or.inr hx))
    rcases codesKeyMask16_mem_lt cs _ u hu hcs_lt h with hor | hmem
    · rw [testBit_nat_lor, Bool.or_eq_true] at hor
      rcases hor with ha | hc
      · exact Or.inl ha
      · rw [nat_shift1_eq_pow, Nat.testBit_two_pow] at hc
        have hkv : Nat.add (Nat.shiftLeft (Nat.land c 16383) 2) (Nat.shiftRight c 14) = keyW 16 c := by
          unfold keyW
          rw [show (16383 : Nat) = Nat.shiftLeft 1 14 - 1 from rfl, land_pow2_sub1,
              show Nat.shiftLeft 1 (16 - 2) = 2 ^ 14 from rfl]
        rw [hkv] at hc
        have hkeq : keyW 16 c = keyW 16 u := of_decide_eq_true hc
        have hce : c = u := by
          rw [← keyW_decode (by decide) hc_lt, hkeq, keyW_decode (by decide) hu]
        exact Or.inr (List.mem_cons.mpr (Or.inl hce.symm))
    · exact Or.inr (List.mem_cons.mpr (Or.inr hmem))

private theorem trapCodes_lt : trapCodes.all (fun c => decide (c < 2 ^ 16)) = true := by
  decide +kernel

private theorem decode_encOddW_16 (R : Nat → Bool) (t : Nat) :
    decode (encOddW 16 (drv altCol R t)) = win R t := by
  unfold decode win rowOf
  refine seg_congr 16 _ _ (fun i hi => ?_)
  have he := testBit_encOddW 16 (drv altCol R t) i
  simp only [hi, decide_true, Bool.true_and] at he
  rw [he, show i + 1 = 0 + i + 1 by omega]

private theorem false_of_beq_zero {M i : Nat} (h0 : Nat.beq M 0 = true) (hM : M.testBit i = true) : False := by
  rw [Nat.eq_of_beq_eq_true h0] at hM; simp at hM

private theorem lor_hits_left (A B : Nat) {i : Nat} (h : A.testBit i = true) :
    (Nat.lor A B).testBit i = true := by
  rw [testBit_nat_lor, h]; rfl

private theorem lor_hits_right (A B : Nat) {i : Nat} (h : B.testBit i = true) :
    (Nat.lor A B).testBit i = true := by
  rw [testBit_nat_lor, h, Bool.or_true]

private theorem false_of_beq_zero_lor_left {A B i : Nat}
    (h0 : Nat.beq (Nat.lor A B) 0 = true) (hA : A.testBit i = true) : False :=
  false_of_beq_zero h0 (lor_hits_left A B hA)

private theorem false_of_beq_zero_lor_right {A B i : Nat}
    (h0 : Nat.beq (Nat.lor A B) 0 = true) (hB : B.testBit i = true) : False :=
  false_of_beq_zero h0 (lor_hits_right A B hB)

private theorem mem_trap_of_mask16 {R : Nat → Bool} {t : Nat}
    (ht : trapMask16.testBit (keyW 16 (encOddW 16 (drv altCol R t))) = true) :
    win R t ∈ trap := by
  dsimp only [trapMask16] at ht
  have hall : ∀ c ∈ trapCodes, c < 2 ^ 16 := fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp trapCodes_lt c hc)
  rcases codesKeyMask16_mem_lt trapCodes 0 _ (encOddW_lt 16 _) hall ht with h0 | hmem
  · simp at h0
  · rw [← decode_encOddW_16]
    exact List.mem_map.mpr ⟨_, hmem, rfl⟩

private theorem mem_trap_of_sub16 {M : Nat} {R : Nat → Bool} {t : Nat}
    (hsub : Nat.beq (Nat.lor M trapMask16) trapMask16 = true)
    (hM : M.testBit (keyW 16 (encOddW 16 (drv altCol R t))) = true) :
    win R t ∈ trap :=
  mem_trap_of_mask16 (testBit_eq_of_lor_eq (Nat.eq_of_beq_eq_true hsub) hM)

private theorem mem_trap_of_sub19 {M : Nat} {R : Nat → Bool} {t : Nat}
    (hsub : Nat.beq (Nat.lor M trapMask19) trapMask19 = true)
    (hM : M.testBit (keyW 19 (encOddW 19 (drv altCol R t))) = true) :
    win R t ∈ trap := by
  have h19 : trapMask19.testBit (keyW 19 (encOddW 19 (drv altCol R t))) = true :=
    testBit_eq_of_lor_eq (Nat.eq_of_beq_eq_true hsub) hM
  have h18 : (widen2Fast 16 trapMask16).testBit (keyW 18 (encOddW 18 (drv altCol R t))) = true :=
    widen1Fast_rev (W := 18) (by decide) h19
  have h16 : trapMask16.testBit (keyW 16 (encOddW 16 (drv altCol R t))) = true :=
    widen2Fast_rev (W := 16) (by decide) h18
  exact mem_trap_of_mask16 h16

private theorem reads_tail {f : Nat → Bool} {s : Nat} {b : Bool} {bs : List Bool}
    (hr : Reads f s (b :: bs)) :
    ∀ i, i < bs.length → f (s + 1 + i) = bs.getD i false := by
  intro i hi
  have h := hr (i + 1) (by simp; omega)
  rw [show s + 1 + i = s + (i + 1) by omega]
  simpa using h

private theorem reads_slice {f : Nat → Bool} {s a : Nat} {w sub : List Bool}
    (hr : Reads f s w)
    (hchk : (List.range sub.length).all (fun i =>
      decide (a + i < w.length) && (sub.getD i false == w.getD (a + i) false)) = true) :
    ∀ i, i < sub.length → f (s + a + i) = sub.getD i false := by
  intro i hi
  have hm := List.all_eq_true.mp hchk i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  rw [show s + a + i = s + (a + i) by omega, hm.2]
  exact hr (a + i) hm.1

private theorem reads_slice_off {f : Nat → Bool} {s k a : Nat} {w sub : List Bool}
    (hr : Reads f s w) (hoff : s + k + 1 = s + a)
    (hchk : (List.range sub.length).all (fun i =>
      decide (a + i < w.length) && (sub.getD i false == w.getD (a + i) false)) = true) :
    ∀ i, i < sub.length → f (s + k + 1 + i) = sub.getD i false := by
  intro i hi
  rw [show s + k + 1 + i = s + a + i by omega]
  exact reads_slice (a := a) hr hchk i hi

private theorem gapWord_take_append (pre suf : List Nat) :
    (gapWord (pre ++ suf)).take (gapWord pre).length = gapWord pre := by
  induction pre with
  | nil => cases suf <;> rfl
  | cons g gs ih =>
    simp only [List.cons_append, gapWord, List.length_cons, List.length_append, List.length_replicate]
    rw [List.take_succ_cons, List.take_append, List.length_replicate,
        List.take_of_length_le (by rw [List.length_replicate]; omega), Nat.add_sub_cancel_left, ih]

private theorem reads_prefix_of_gapWord {f : Nat → Bool} {j : Nat} {pre suf : List Nat}
    (hr : Reads f j (gapWord (pre ++ suf))) : Reads f j (gapWord pre) := by
  rw [← gapWord_take_append pre suf]
  exact Rule30GateTrapWords.reads_take hr (gapWord pre).length

/-! ### Section 2: Arbitrary-`R` Pure-`{3, 5}` Local Exclusions and Periodic `gate5` Impossibility -/

private theorem s3a_345_false (R : Nat → Bool) (k : Nat)
    (h14 : (Nat.lor (Nat.lor p_s3a_3 p_s3a_4) p_s3a_5).testBit
      (keyW 14 (encOddW 14 (drv altCol R (2 * k + 1)))) = true)
    (h5 : ∀ i, i < (gapWord [5]).tail.length → u R (k + 1 + i) = (gapWord [5]).tail.getD i false)
    (htail : ∀ i, i < (gapWord [3, 5, 3, 5, 3, 5, 3]).tail.length →
      u R (k + 5 + 1 + i) = (gapWord [3, 5, 3, 5, 3, 5, 3]).tail.getD i false) : False := by
  have h16 : p_s3a_345_16.testBit (keyW 16 (encOddW 16 (drv altCol R (2 * (k + 5) + 1)))) = true := by
    dsimp only [p_s3a_345_16]
    have h := runSched_hits R [(14, 3), (16, 2)] 14 k (Nat.lor (Nat.lor p_s3a_3 p_s3a_4) p_s3a_5)
      (gapWord [5]).tail (by decide) (by decide) h14 h5
    rw [show (gapWord [5]).tail.length = 5 from rfl] at h
    exact h
  have h18 : (Nat.lor (widen2Fast 16 p_s3a_345_16) p_s3a_525_18).testBit
      (keyW 18 (encOddW 18 (drv altCol R (2 * (k + 5) + 1)))) = true :=
    lor_hits_left (widen2Fast 16 p_s3a_345_16) p_s3a_525_18 (widen2Fast_hits (W := 16) (by decide) h16)
  have hend : r_s3a_union.testBit (keyW 18 (encOddW 18 (drv altCol R
      (2 * (k + 5 + (gapWord [3, 5, 3, 5, 3, 5, 3]).tail.length) + 1)))) = true := by
    dsimp only [r_s3a_union]
    exact runStep4Opt_hits 18 (by decide) R (gapWord [3, 5, 3, 5, 3, 5, 3]).tail (k + 5)
      (Nat.lor (widen2Fast 16 p_s3a_345_16) p_s3a_525_18) h18 htail
  exact false_of_beq_zero chk_W18_s3a_union hend

/-- Arbitrary-`R` exclusion of `[3, 5, 3, 5, 3, 5, 3, 5, 3]` for `s ≥ 1`
(checked by the kernel on strips widened from width 14 to 18). -/
theorem not_reads_353535353_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 5, 3, 5, 3, 5, 3, 5, 3]) := by
  intro hr
  have hgw : gapWord [3, 5, 3, 5, 3, 5, 3, 5, 3] =
      true :: false :: false :: true :: (gapWord [3, 5, 3, 5, 3, 5, 3, 5, 3]).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 14) (by decide) hs R _ (by rwa [← hgw])
  have hp3 : p_s3a_3.testBit (keyW 14 (encOddW 14 (drv altCol R (2 * (s + 3) + 1)))) = true := by
    dsimp only [p_s3a_3]
    have h := runSched_hits R [(14, 3)] 14 s (warm4G3 14) (gapWord [3]).tail (by decide) (by decide)
      hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [3]).tail.length = 3 from rfl] at h; exact h
  exact s3a_345_false R (s + 3) (lor_hits_left (Nat.lor p_s3a_3 p_s3a_4) p_s3a_5 (lor_hits_left p_s3a_3 p_s3a_4 hp3))
    (reads_slice_off (a := 4) hr (by omega) rfl)
    (reads_slice_off (a := 9) hr (by omega) rfl)

private theorem gapWord_353535353_mod8 :
    (List.range (gapWord [3, 5, 3, 5, 3, 5, 3, 5, 3]).length).all (fun i =>
      decide (i % 8 = 0 ∨ i % 8 = 3) == (gapWord [3, 5, 3, 5, 3, 5, 3, 5, 3]).getD i false) = true := by
  decide +kernel

/-- Periodic `[3, 5]` (`gate5`, period 8) impossibility on the alternating-driven eastern half-plane:
no right half `R : Nat → Bool` (finite or infinite) can sustain `u R (s + k) = decide (k % 8 = 0 ∨ k % 8 = 3)`
for all `k` from any `s ≥ 1`. -/
theorem not_periodic_gate5_of_pos (R : Nat → Bool) (s : Nat) (hs : 1 ≤ s) :
    ¬ (∀ k, u R (s + k) = decide (k % 8 = 0 ∨ k % 8 = 3)) := by
  intro hper
  apply not_reads_353535353_of_pos R hs
  intro i hi
  rw [hper i]
  exact eq_of_beq (List.all_eq_true.mp gapWord_353535353_mod8 i (List.mem_range.mpr hi))

/-- Arbitrary-`R` exclusion of `[5, 3, 5, 3, 5, 5, 3]` for `s ≥ 1`
(checked by the kernel on strips widened from width 13 to 15). -/
theorem not_reads_5353553_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 3, 5, 3, 5, 5, 3]) := by
  intro hr
  have hgw : gapWord [5, 3, 5, 3, 5, 5, 3] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 3, 5, 3, 5, 5, 3]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 13) (by decide) hs R _ (by rwa [← hgw])
  have hend : r_5353553.testBit (keyW 15 (encOddW 15 (drv altCol R (2 * (s + (gapWord [5, 3, 5, 3, 5, 5, 3]).tail.length) + 1)))) = true := by
    dsimp only [r_5353553]
    exact runSched_hits R [(13, 1), (15, 28)] 13 s (warm4G5 13)
      (gapWord [5, 3, 5, 3, 5, 5, 3]).tail (by decide) (by decide) hw0 (reads_tail hr)
  exact false_of_beq_zero chk_W15_5353553 hend

/-- Arbitrary-`R` exclusion of `[5, 5, 5, 5, 5, 5, 5, 2]` for `s ≥ 1`
(checked by the kernel on strips widened from width 15 to 18). -/
theorem not_reads_55555552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 5, 5, 5, 5, 5, 5, 2]) := by
  intro hr
  have hgw : gapWord [5, 5, 5, 5, 5, 5, 5, 2] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 5, 5, 5, 5, 5, 5, 2]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 15) (by decide) hs R _ (by rwa [← hgw])
  have hend : r_55555552.testBit (keyW 18 (encOddW 18 (drv altCol R (2 * (s + (gapWord [5, 5, 5, 5, 5, 5, 5, 2]).tail.length) + 1)))) = true := by
    dsimp only [r_55555552]
    exact runSched_hits R [(15, 2), (17, 1), (18, 34)] 15 s (warm4G5 15)
      (gapWord [5, 5, 5, 5, 5, 5, 5, 2]).tail (by decide) (by decide) hw0 (reads_tail hr)
  exact false_of_beq_zero chk_W18_55555552 hend

/-! ### Section 3: Self-Annihilating Pure-`{3, 5}` Gate-Trap Bridges -/

/-- One-way pure-`{3, 5}` gate-trap bridge on `[3, 3, 5, 3, 5, 5, 5, 3]`
(checked by the kernel on strips widened from width 12 to 16, offset 32). -/
theorem reads_33535553_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [3, 3, 5, 3, 5, 5, 5, 3])) :
    win R (2 * (s + 32) + 1) ∈ trap := by
  have hgw : gapWord [3, 3, 5, 3, 5, 5, 5, 3] =
      true :: false :: false :: true :: (gapWord [3, 3, 5, 3, 5, 5, 5, 3]).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 12) (by decide) hs R _ (by rwa [← hgw])
  have hend : r_33535553_trap.testBit (keyW 16 (encOddW 16 (drv altCol R (2 * (s + 32) + 1)))) = true := by
    dsimp only [r_33535553_trap]
    have h := runSched_hits R [(12, 12), (14, 6), (16, 14)] 12 s (warm4G3 12)
      (gapWord [3, 3, 5, 3, 5, 5, 5, 3]).tail (by decide) (by decide) hw0 (reads_tail hr)
    rw [show (gapWord [3, 3, 5, 3, 5, 5, 5, 3]).tail.length = 32 from rfl] at h
    exact h
  exact mem_trap_of_sub16 chk_W16_33535553_trap hend

/-- `[3, 3, 5, 3, 5, 5, 5, 3]` cannot be read inside `Rule30GateTrap.trap` (it begins with `[3, 3, 5, 3]`). -/
theorem not_reads_33535553_from_trap (R : Nat → Bool) {t0 : Nat} (h0 : t0 % 2 = 1)
    (hw : win R t0 ∈ trap) (s : Nat) (hs : t0 ≤ 2 * s + 1) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 3, 5, 5, 5, 3]) := fun hr =>
  (Rule30GateTrapWords.gap_words_of_entry R h0 hw s hs).2.1
    (reads_prefix_of_gapWord (pre := [3, 3, 5, 3]) (suf := [5, 5, 5, 3]) hr)

/-- Unconditional eventual exclusion of `[3, 3, 5, 3, 5, 5, 5, 3]` for every right half `R`. -/
theorem eventually_not_reads_33535553 (R : Nat → Bool) :
    ∃ K, ∀ s, K ≤ s → ¬ Reads (u R) s (gapWord [3, 3, 5, 3, 5, 5, 5, 3]) := by
  by_cases hex : ∃ s1, 1 ≤ s1 ∧ Reads (u R) s1 (gapWord [3, 3, 5, 3, 5, 5, 5, 3])
  · obtain ⟨s1, hs1, h1⟩ := hex
    exact ⟨s1 + 32, fun s2 hs2 =>
      not_reads_33535553_from_trap R (by omega) (reads_33535553_enters_trap R hs1 h1) s2 (by omega)⟩
  · exact ⟨1, fun s hs hr => hex ⟨s, hs, hr⟩⟩

theorem not_finSupp_Psi_of_reads_33535553 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [3, 3, 5, 3, 5, 5, 5, 3])) : ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_33535553_enters_trap R hs hr)

/-- One-way pure-`{3, 5}` gate-trap bridge on `[3, 5, 3, 3, 3, 3, 5]`
(checked by the kernel on strips widened from width 15 to 19 plus 4 unconstrained double steps, offset 29). -/
theorem reads_3533335_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [3, 5, 3, 3, 3, 3, 5])) :
    win R (2 * (s + 29) + 1) ∈ trap := by
  have hgw : gapWord [3, 5, 3, 3, 3, 3, 5] =
      true :: false :: false :: true :: (gapWord [3, 5, 3, 3, 3, 3, 5]).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 15) (by decide) hs R _ (by rwa [← hgw])
  have hmid : r_3533335_mid.testBit (keyW 19 (encOddW 19 (drv altCol R (2 * (s + 25) + 1)))) = true := by
    dsimp only [r_3533335_mid]
    have h := runSched_hits R [(15, 6), (17, 8), (19, 11)] 15 s (warm4G3 15)
      (gapWord [3, 5, 3, 3, 3, 3, 5]).tail (by decide) (by decide) hw0 (reads_tail hr)
    rw [show (gapWord [3, 5, 3, 3, 3, 3, 5]).tail.length = 25 from rfl] at h
    exact h
  have hend : r_3533335_trap.testBit (keyW 19 (encOddW 19 (drv altCol R (2 * (s + 29) + 1)))) = true := by
    dsimp only [r_3533335_trap]
    have h := runFreeStep4Opt_hits 19 (by decide) R 4 (s + 25) r_3533335_mid hmid
    rw [show s + 25 + 4 = s + 29 by omega] at h
    exact h
  exact mem_trap_of_sub19 chk_W19_3533335_trap hend

/-- `[3, 5, 3, 3, 3, 3, 5]` cannot be read inside `Rule30GateTrap.trap` (it begins with `[3, 5, 3, 3]`). -/
theorem not_reads_3533335_from_trap (R : Nat → Bool) {t0 : Nat} (h0 : t0 % 2 = 1)
    (hw : win R t0 ∈ trap) (s : Nat) (hs : t0 ≤ 2 * s + 1) :
    ¬ Reads (u R) s (gapWord [3, 5, 3, 3, 3, 3, 5]) := fun hr =>
  (Rule30GateTrapWords.gap_words_of_entry R h0 hw s hs).2.2.1
    (reads_prefix_of_gapWord (pre := [3, 5, 3, 3]) (suf := [3, 3, 5]) hr)

/-- Unconditional eventual exclusion of `[3, 5, 3, 3, 3, 3, 5]` for every right half `R`. -/
theorem eventually_not_reads_3533335 (R : Nat → Bool) :
    ∃ K, ∀ s, K ≤ s → ¬ Reads (u R) s (gapWord [3, 5, 3, 3, 3, 3, 5]) := by
  by_cases hex : ∃ s1, 1 ≤ s1 ∧ Reads (u R) s1 (gapWord [3, 5, 3, 3, 3, 3, 5])
  · obtain ⟨s1, hs1, h1⟩ := hex
    exact ⟨s1 + 29, fun s2 hs2 =>
      not_reads_3533335_from_trap R (by omega) (reads_3533335_enters_trap R hs1 h1) s2 (by omega)⟩
  · exact ⟨1, fun s hs hr => hex ⟨s, hs, hr⟩⟩

theorem not_finSupp_Psi_of_reads_3533335 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [3, 5, 3, 3, 3, 3, 5])) : ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_3533335_enters_trap R hs hr)

/-! ### Section 4: Companion Arbitrary-`R` Exclusions for `GE2` Backward Extensions -/

/-- Arbitrary-`R` exclusion of `[3, 3, 5, 3, 5, 3, 5, 3]` for `s ≥ 1` (widths 16 to 20). -/
theorem not_reads_33535353_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 3, 5, 3, 5, 3]) := by
  intro hr
  have hgw : gapWord [3, 3, 5, 3, 5, 3, 5, 3] =
      true :: false :: false :: true :: (gapWord [3, 3, 5, 3, 5, 3, 5, 3]).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 16) (by decide) hs R _ (by rwa [← hgw])
  have hend : r_33535353.testBit (keyW 20 (encOddW 20 (drv altCol R (2 * (s + (gapWord [3, 3, 5, 3, 5, 3, 5, 3]).tail.length) + 1)))) = true := by
    dsimp only [r_33535353]
    exact runSched_hits R [(16, 2), (18, 1), (19, 1), (20, 26)] 16 s (warm4G3 16)
      (gapWord [3, 3, 5, 3, 5, 3, 5, 3]).tail (by decide) (by decide) hw0 (reads_tail hr)
  exact false_of_beq_zero chk_W20_33535353 hend

/-- Arbitrary-`R` exclusion of `[5, 2, 5, 3, 5, 3, 5, 3, 5, 3]` for `s ≥ 1` (widths 13 to 18). -/
theorem not_reads_5253535353_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 2, 5, 3, 5, 3, 5, 3, 5, 3]) := by
  intro hr
  have hgw : gapWord [5, 2, 5, 3, 5, 3, 5, 3, 5, 3] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 2, 5, 3, 5, 3, 5, 3, 5, 3]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 13) (by decide) hs R _ (by rwa [← hgw])
  have hp525 : p_s3a_525_18.testBit (keyW 18 (encOddW 18 (drv altCol R (2 * (s + 12) + 1)))) = true := by
    dsimp only [p_s3a_525_18]
    have h := runSched_hits R [(13, 1), (15, 2), (17, 2), (18, 7)] 13 s (warm4G5 13)
      (gapWord [5, 2, 5]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [5, 2, 5]).tail.length = 12 from rfl] at h; exact h
  have h18 := lor_hits_right (widen2Fast 16 p_s3a_345_16) p_s3a_525_18 hp525
  have hend : r_s3a_union.testBit (keyW 18 (encOddW 18 (drv altCol R
      (2 * (s + 12 + (gapWord [3, 5, 3, 5, 3, 5, 3]).tail.length) + 1)))) = true := by
    dsimp only [r_s3a_union]
    exact runStep4Opt_hits 18 (by decide) R (gapWord [3, 5, 3, 5, 3, 5, 3]).tail (s + 12)
      (Nat.lor (widen2Fast 16 p_s3a_345_16) p_s3a_525_18) h18 (reads_slice_off (a := 13) hr (by omega) rfl)
  exact false_of_beq_zero chk_W18_s3a_union hend

/-- Arbitrary-`R` exclusion of `[4, 5, 3, 5, 3, 5, 3, 5, 3]` for `s ≥ 1` (widths 12 to 18). -/
theorem not_reads_453535353_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [4, 5, 3, 5, 3, 5, 3, 5, 3]) := by
  intro hr
  have hgw : gapWord [4, 5, 3, 5, 3, 5, 3, 5, 3] =
      true :: false :: false :: false :: true :: (gapWord [4, 5, 3, 5, 3, 5, 3, 5, 3]).tail.drop 4 := rfl
  have hw0 := warm4G4_hits (W := 12) (by decide) hs R _ (by rwa [← hgw])
  have hp4 : p_s3a_4.testBit (keyW 14 (encOddW 14 (drv altCol R (2 * (s + 4) + 1)))) = true := by
    dsimp only [p_s3a_4]
    have h := runSched_hits R [(12, 3), (14, 1)] 12 s (warm4G4 12) (gapWord [4]).tail (by decide) (by decide)
      hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [4]).tail.length = 4 from rfl] at h; exact h
  exact s3a_345_false R (s + 4) (lor_hits_left (Nat.lor p_s3a_3 p_s3a_4) p_s3a_5 (lor_hits_right p_s3a_3 p_s3a_4 hp4))
    (reads_slice_off (a := 5) hr (by omega) rfl)
    (reads_slice_off (a := 10) hr (by omega) rfl)

/-- Arbitrary-`R` exclusion of `[5, 5, 3, 5, 3, 5, 3, 5, 3]` for `s ≥ 1` (widths 14 to 18). -/
theorem not_reads_553535353_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 5, 3, 5, 3, 5, 3, 5, 3]) := by
  intro hr
  have hgw : gapWord [5, 5, 3, 5, 3, 5, 3, 5, 3] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 5, 3, 5, 3, 5, 3, 5, 3]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 14) (by decide) hs R _ (by rwa [← hgw])
  have hp5 : p_s3a_5.testBit (keyW 14 (encOddW 14 (drv altCol R (2 * (s + 5) + 1)))) = true := by
    dsimp only [p_s3a_5]
    have h := runSched_hits R [(14, 5)] 14 s (warm4G5 14) (gapWord [5]).tail (by decide) (by decide)
      hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [5]).tail.length = 5 from rfl] at h; exact h
  exact s3a_345_false R (s + 5) (lor_hits_right (Nat.lor p_s3a_3 p_s3a_4) p_s3a_5 hp5)
    (reads_slice_off (a := 6) hr (by omega) rfl)
    (reads_slice_off (a := 11) hr (by omega) rfl)

/-- Arbitrary-`R` exclusion of `[2, 4, 5, 3, 5, 3, 3, 3, 5]` for `s ≥ 1` (widths 14 to 17). -/
theorem not_reads_245353335_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [2, 4, 5, 3, 5, 3, 3, 3, 5]) := by
  intro hr
  have hgw : gapWord [2, 4, 5, 3, 5, 3, 3, 3, 5] =
      true :: false :: true :: (gapWord [2, 4, 5, 3, 5, 3, 3, 3, 5]).tail.drop 2 := rfl
  have hw0 := warm4G2_hits (W := 14) (by decide) hs R _ (by rwa [← hgw])
  have hp : p_s3b_24.testBit (keyW 17 (encOddW 17 (drv altCol R (2 * (s + 6) + 1)))) = true := by
    dsimp only [p_s3b_24]
    have h := runSched_hits R [(14, 3), (16, 1), (17, 2)] 14 s (warm4G2 14)
      (gapWord [2, 4]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [2, 4]).tail.length = 6 from rfl] at h; exact h
  have hend : r_s3b_24_35.testBit (keyW 17 (encOddW 17 (drv altCol R
      (2 * (s + 6 + (gapWord [5, 3, 5, 3, 3, 3, 5]).tail.length) + 1)))) = true := by
    dsimp only [r_s3b_24_35]
    exact runStep4Opt_hits 17 (by decide) R (gapWord [5, 3, 5, 3, 3, 3, 5]).tail (s + 6)
      (Nat.lor p_s3b_24 p_s3b_35) (lor_hits_left p_s3b_24 p_s3b_35 hp) (reads_slice_off (a := 7) hr (by omega) rfl)
  exact false_of_beq_zero chk_W17_s3b_24_35 hend

/-- Arbitrary-`R` exclusion of `[3, 5, 5, 3, 5, 3, 3, 3, 5]` for `s ≥ 1` (widths 14 to 17). -/
theorem not_reads_355353335_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 5, 5, 3, 5, 3, 3, 3, 5]) := by
  intro hr
  have hgw : gapWord [3, 5, 5, 3, 5, 3, 3, 3, 5] =
      true :: false :: false :: true :: (gapWord [3, 5, 5, 3, 5, 3, 3, 3, 5]).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 14) (by decide) hs R _ (by rwa [← hgw])
  have hp : p_s3b_35.testBit (keyW 17 (encOddW 17 (drv altCol R (2 * (s + 8) + 1)))) = true := by
    dsimp only [p_s3b_35]
    have h := runSched_hits R [(14, 3), (16, 1), (17, 4)] 14 s (warm4G3 14)
      (gapWord [3, 5]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [3, 5]).tail.length = 8 from rfl] at h; exact h
  have hend : r_s3b_24_35.testBit (keyW 17 (encOddW 17 (drv altCol R
      (2 * (s + 8 + (gapWord [5, 3, 5, 3, 3, 3, 5]).tail.length) + 1)))) = true := by
    dsimp only [r_s3b_24_35]
    exact runStep4Opt_hits 17 (by decide) R (gapWord [5, 3, 5, 3, 3, 3, 5]).tail (s + 8)
      (Nat.lor p_s3b_24 p_s3b_35) (lor_hits_right p_s3b_24 p_s3b_35 hp) (reads_slice_off (a := 9) hr (by omega) rfl)
  exact false_of_beq_zero chk_W17_s3b_24_35 hend

/-- Arbitrary-`R` exclusion of `[5, 2, 5, 3, 5, 3, 3, 3, 5]` for `s ≥ 1` (widths 15 to 18). -/
theorem not_reads_525353335_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 2, 5, 3, 5, 3, 3, 3, 5]) := by
  intro hr
  have hgw : gapWord [5, 2, 5, 3, 5, 3, 3, 3, 5] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 2, 5, 3, 5, 3, 3, 3, 5]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 15) (by decide) hs R _ (by rwa [← hgw])
  have hp : p_s3b_52.testBit (keyW 17 (encOddW 17 (drv altCol R (2 * (s + 7) + 1)))) = true := by
    dsimp only [p_s3b_52]
    have h := runSched_hits R [(15, 4), (17, 3)] 15 s (warm4G5 15)
      (gapWord [5, 2]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [5, 2]).tail.length = 7 from rfl] at h; exact h
  have h18 := lor_hits_left (widen1Fast 17 p_s3b_52) p_s3b_53 (widen1Fast_hits (W := 17) (by decide) hp)
  have hend : r_s3b_52_53.testBit (keyW 18 (encOddW 18 (drv altCol R
      (2 * (s + 7 + (gapWord [5, 3, 5, 3, 3, 3, 5]).tail.length) + 1)))) = true := by
    dsimp only [r_s3b_52_53]
    exact runStep4Opt_hits 18 (by decide) R (gapWord [5, 3, 5, 3, 3, 3, 5]).tail (s + 7)
      (Nat.lor (widen1Fast 17 p_s3b_52) p_s3b_53) h18 (reads_slice_off (a := 8) hr (by omega) rfl)
  exact false_of_beq_zero chk_W18_s3b_52_53 hend

/-- Arbitrary-`R` exclusion of `[5, 3, 5, 3, 5, 3, 3, 3, 5]` for `s ≥ 1` (widths 15 to 18). -/
theorem not_reads_535353335_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 3, 5, 3, 5, 3, 3, 3, 5]) := by
  intro hr
  have hgw : gapWord [5, 3, 5, 3, 5, 3, 3, 3, 5] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 3, 5, 3, 5, 3, 3, 3, 5]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 15) (by decide) hs R _ (by rwa [← hgw])
  have hp : p_s3b_53.testBit (keyW 18 (encOddW 18 (drv altCol R (2 * (s + 8) + 1)))) = true := by
    dsimp only [p_s3b_53]
    have h := runSched_hits R [(15, 1), (17, 1), (18, 6)] 15 s (warm4G5 15)
      (gapWord [5, 3]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [5, 3]).tail.length = 8 from rfl] at h; exact h
  have h18 := lor_hits_right (widen1Fast 17 p_s3b_52) p_s3b_53 hp
  have hend : r_s3b_52_53.testBit (keyW 18 (encOddW 18 (drv altCol R
      (2 * (s + 8 + (gapWord [5, 3, 5, 3, 3, 3, 5]).tail.length) + 1)))) = true := by
    dsimp only [r_s3b_52_53]
    exact runStep4Opt_hits 18 (by decide) R (gapWord [5, 3, 5, 3, 3, 3, 5]).tail (s + 8)
      (Nat.lor (widen1Fast 17 p_s3b_52) p_s3b_53) h18 (reads_slice_off (a := 9) hr (by omega) rfl)
  exact false_of_beq_zero chk_W18_s3b_52_53 hend

/-- Arbitrary-`R` exclusion of `[3, 3, 5, 3, 5, 3, 3, 3, 5]` for `s ≥ 1` (widths 14 to 19). -/
theorem not_reads_335353335_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 3, 5, 3, 3, 3, 5]) := by
  intro hr
  have hgw : gapWord [3, 3, 5, 3, 5, 3, 3, 3, 5] =
      true :: false :: false :: true :: (gapWord [3, 3, 5, 3, 5, 3, 3, 3, 5]).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 14) (by decide) hs R _ (by rwa [← hgw])
  have hp : p_s3b_33.testBit (keyW 18 (encOddW 18 (drv altCol R (2 * (s + 6) + 1)))) = true := by
    dsimp only [p_s3b_33]
    have h := runSched_hits R [(14, 3), (16, 2), (18, 1)] 14 s (warm4G3 14)
      (gapWord [3, 3]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [3, 3]).tail.length = 6 from rfl] at h; exact h
  have h19 := lor_hits_left (widen1Fast 18 p_s3b_33) p_s3b_55 (widen1Fast_hits (W := 18) (by decide) hp)
  have hend : r_s3b_33_55.testBit (keyW 19 (encOddW 19 (drv altCol R
      (2 * (s + 6 + (gapWord [5, 3, 5, 3, 3, 3, 5]).tail.length) + 1)))) = true := by
    dsimp only [r_s3b_33_55]
    exact runStep4Opt_hits 19 (by decide) R (gapWord [5, 3, 5, 3, 3, 3, 5]).tail (s + 6)
      (Nat.lor (widen1Fast 18 p_s3b_33) p_s3b_55) h19 (reads_slice_off (a := 7) hr (by omega) rfl)
  exact false_of_beq_zero chk_W19_s3b_33_55 hend

/-- Arbitrary-`R` exclusion of `[5, 5, 5, 3, 5, 3, 3, 3, 5]` for `s ≥ 1` (widths 13 to 19). -/
theorem not_reads_555353335_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 5, 5, 3, 5, 3, 3, 3, 5]) := by
  intro hr
  have hgw : gapWord [5, 5, 5, 3, 5, 3, 3, 3, 5] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 5, 5, 3, 5, 3, 3, 3, 5]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 13) (by decide) hs R _ (by rwa [← hgw])
  have hp : p_s3b_55.testBit (keyW 19 (encOddW 19 (drv altCol R (2 * (s + 10) + 1)))) = true := by
    dsimp only [p_s3b_55]
    have h := runSched_hits R [(13, 3), (15, 3), (17, 3), (19, 1)] 13 s (warm4G5 13)
      (gapWord [5, 5]).tail (by decide) (by decide) hw0 (reads_slice (a := 1) hr rfl)
    rw [show (gapWord [5, 5]).tail.length = 10 from rfl] at h; exact h
  have h19 := lor_hits_right (widen1Fast 18 p_s3b_33) p_s3b_55 hp
  have hend : r_s3b_33_55.testBit (keyW 19 (encOddW 19 (drv altCol R
      (2 * (s + 10 + (gapWord [5, 3, 5, 3, 3, 3, 5]).tail.length) + 1)))) = true := by
    dsimp only [r_s3b_33_55]
    exact runStep4Opt_hits 19 (by decide) R (gapWord [5, 3, 5, 3, 3, 3, 5]).tail (s + 10)
      (Nat.lor (widen1Fast 18 p_s3b_33) p_s3b_55) h19 (reads_slice_off (a := 11) hr (by omega) rfl)
  exact false_of_beq_zero chk_W19_s3b_33_55 hend

private theorem s_3355555_14_hits {R : Nat → Bool} {s : Nat} (hs : 1 ≤ s) {w : List Bool}
    (hr : Reads (u R) s w)
    (hpref : w.take 13 = (gapWord [3, 3, 5, 5, 5, 5, 5]).take 13) :
    s_3355555_14.testBit (keyW 14 (encOddW 14 (drv altCol R (2 * (s + 12) + 1)))) = true := by
  have hr13 : Reads (u R) s ((gapWord [3, 3, 5, 5, 5, 5, 5]).take 13) := by
    rw [← hpref]; exact Rule30GateTrapWords.reads_take hr 13
  have hgw : (gapWord [3, 3, 5, 5, 5, 5, 5]).take 13 =
      true :: false :: false :: true :: ((gapWord [3, 3, 5, 5, 5, 5, 5]).take 13).tail.drop 3 := rfl
  have hw0 := warm4G3_hits (W := 12) (by decide) hs R _ (by rwa [← hgw])
  dsimp only [s_3355555_14]
  have h14 := runSched_hits R [(12, 6), (14, 6)] 12 s (warm4G3 12)
    ((gapWord [3, 3, 5, 5, 5, 5, 5]).tail.take 12) (by decide) (by decide) hw0
    (reads_slice (a := 1) hr13 rfl)
  rw [show ((gapWord [3, 3, 5, 5, 5, 5, 5]).tail.take 12).length = 12 from rfl] at h14
  exact h14

/-- Arbitrary-`R` exclusion of `[3, 3, 5, 5, 5, 5, 5, 3, 3]` for `s ≥ 1` (widths 12 to 16). -/
theorem not_reads_335555533_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 5, 5, 5, 5, 3, 3]) := by
  intro hr
  have hm := s_3355555_14_hits hs hr rfl
  have hend : r_335555533.testBit (keyW 16 (encOddW 16 (drv altCol R (2 * (s + 12 + ((gapWord [3, 3, 5, 5, 5, 5, 5, 3, 3]).tail.drop 12).length) + 1)))) = true := by
    dsimp only [r_335555533]
    exact runSched_hits R [(16, 25)] 14 (s + 12) s_3355555_14
      ((gapWord [3, 3, 5, 5, 5, 5, 5, 3, 3]).tail.drop 12) (by decide) (by decide) hm
      (reads_slice_off (a := 13) hr (by omega) rfl)
  exact false_of_beq_zero_lor_left chk_W16_3355555_both hend

/-- Arbitrary-`R` exclusion of `[3, 3, 5, 5, 5, 5, 5, 2]` for `s ≥ 1` (widths 12 to 14). -/
theorem not_reads_33555552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 5, 5, 5, 5, 2]) := by
  intro hr
  have hm := s_3355555_14_hits hs hr rfl
  have hend : r_33555552.testBit (keyW 14 (encOddW 14 (drv altCol R (2 * (s + 12 + ((gapWord [3, 3, 5, 5, 5, 5, 5, 2]).tail.drop 12).length) + 1)))) = true := by
    dsimp only [r_33555552]
    exact runSched_hits R [(14, 21)] 14 (s + 12) s_3355555_14
      ((gapWord [3, 3, 5, 5, 5, 5, 5, 2]).tail.drop 12) (by decide) (by decide) hm
      (reads_slice_off (a := 13) hr (by omega) rfl)
  exact false_of_beq_zero_lor_right chk_W16_3355555_both hend

private theorem s_5355555_19_hits {R : Nat → Bool} {s : Nat} (hs : 1 ≤ s) {w : List Bool}
    (hr : Reads (u R) s w)
    (hpref : w.take 34 = gapWord [5, 3, 5, 5, 5, 5, 5]) :
    s_5355555_19.testBit (keyW 19 (encOddW 19 (drv altCol R (2 * (s + 33) + 1)))) = true := by
  have hr34 : Reads (u R) s (gapWord [5, 3, 5, 5, 5, 5, 5]) := by
    rw [← hpref]; exact Rule30GateTrapWords.reads_take hr 34
  have hgw : gapWord [5, 3, 5, 5, 5, 5, 5] =
      true :: false :: false :: false :: false :: true :: (gapWord [5, 3, 5, 5, 5, 5, 5]).tail.drop 5 := rfl
  have hw0 := warm4G5_hits (W := 14) (by decide) hs R _ (by rwa [← hgw])
  dsimp only [s_5355555_19]
  have h := runSched_hits R [(14, 2), (16, 3), (18, 2), (19, 26)] 14 s (warm4G5 14)
    (gapWord [5, 3, 5, 5, 5, 5, 5]).tail (by decide) (by decide) hw0 (reads_tail hr34)
  rw [show (gapWord [5, 3, 5, 5, 5, 5, 5]).tail.length = 33 from rfl] at h
  exact h

/-- Arbitrary-`R` exclusion of `[5, 3, 5, 5, 5, 5, 5, 3, 3]` for `s ≥ 1` (widths 14 to 19). -/
theorem not_reads_535555533_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 3, 5, 5, 5, 5, 5, 3, 3]) := by
  intro hr
  have hm := s_5355555_19_hits hs hr rfl
  have hend : r_535555533.testBit (keyW 19 (encOddW 19 (drv altCol R (2 * (s + 33 + ((gapWord [5, 3, 5, 5, 5, 5, 5, 3, 3]).tail.drop 33).length) + 1)))) = true := by
    dsimp only [r_535555533]
    exact runStep4Opt_hits 19 (by decide) R
      ((gapWord [5, 3, 5, 5, 5, 5, 5, 3, 3]).tail.drop 33) (s + 33) s_5355555_19 hm
      (reads_slice_off (a := 34) hr (by omega) rfl)
  exact false_of_beq_zero_lor_left chk_W19_5355555_both hend

/-- Arbitrary-`R` exclusion of `[5, 3, 5, 5, 5, 5, 5, 2]` for `s ≥ 1` (widths 14 to 19). -/
theorem not_reads_53555552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [5, 3, 5, 5, 5, 5, 5, 2]) := by
  intro hr
  have hm := s_5355555_19_hits hs hr rfl
  have hend : r_53555552.testBit (keyW 19 (encOddW 19 (drv altCol R (2 * (s + 33 + ((gapWord [5, 3, 5, 5, 5, 5, 5, 2]).tail.drop 33).length) + 1)))) = true := by
    dsimp only [r_53555552]
    exact runStep4Opt_hits 19 (by decide) R
      ((gapWord [5, 3, 5, 5, 5, 5, 5, 2]).tail.drop 33) (s + 33) s_5355555_19 hm
      (reads_slice_off (a := 34) hr (by omega) rfl)
  exact false_of_beq_zero_lor_right chk_W19_5355555_both hend

/-! ### Section 5: `GE2` Backward-Extension Reduction and 31-Word Pure-`{3, 5}` Language (`GE2Pure35Refined`) -/

private theorem delta_false_step {q q' : Nat} (hq10 : 10 ≤ q) (hq60 : q < 60)
    (hd : delta 1 q false = some q') :
    (q - 10) % 10 < 9 ∧ q' = q + 1 := by
  unfold delta at hd
  have h1 : ¬ (q < 10) := by omega
  simp only [h1, ↓reduceIte, hq60, Bool.false_eq_true] at hd
  split at hd
  · rename_i hlt; simp only [Option.some.injEq] at hd; exact ⟨hlt, hd.symm⟩
  · simp at hd

private theorem delta_true_step {q q' : Nat} (hq10 : 10 ≤ q) (hq60 : q < 60)
    (hd : delta 1 q true = some q') :
    let rem := (q - 10) % 10
    let pi := (q - 10) / 10
    let g := (rem + 1) / 2
    rem % 2 = 1 ∧ 3 ≤ rem ∧ 2 ≤ g ∧ g ≤ 5 ∧
    (pi = 0 ∨ pairOK 1 (pi + 1) g = true) ∧ q' = 10 + 10 * (g - 1) := by
  unfold delta at hd
  have h1 : ¬ (q < 10) := by omega
  simp only [h1, ↓reduceIte, hq60] at hd
  split at hd
  · rename_i hcond1
    split at hd
    · rename_i hcond2
      simp only [Option.some.injEq] at hd
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, gapOK, ↓reduceIte] at hcond1 hcond2
      exact ⟨hcond1.1, hcond1.2, hcond2.1.1, hcond2.1.2, hcond2.2, hd.symm⟩
    · simp at hd
  · simp at hd

private theorem run_ge_ten {k : Nat → Bool} :
    ∀ t q, run 1 k 10 t = some q → 10 ≤ q ∧ q < 60
  | 0, q, h => by simp [run] at h; omega
  | t + 1, q, h => by
    rw [run_succ] at h
    cases hp : run 1 k 10 t with
    | none => rw [hp] at h; simp at h
    | some q0 =>
      rw [hp] at h; dsimp [Option.bind] at h
      have ⟨h10, h60⟩ := run_ge_ten t q0 hp
      cases hk : k (t + 1) with
      | false =>
        rw [hk] at h
        have ⟨hlt, hq⟩ := delta_false_step h10 h60 h
        omega
      | true =>
        rw [hk] at h
        have ⟨_, _, hg2, hg5, _, hq⟩ := delta_true_step h10 h60 h
        omega

private theorem run_false_chain {k : Nat → Bool} {t0 q0 : Nat}
    (h10 : 10 ≤ q0) (h60 : q0 < 60) (hrem0 : (q0 - 10) % 10 = 0)
    (hr0 : run 1 k 10 t0 = some q0) :
    ∀ d, d ≤ 9 → (∀ i, 1 ≤ i → i ≤ d → k (t0 + i) = false) →
      run 1 k 10 (t0 + d) = some (q0 + d)
  | 0, _, _ => by simpa using hr0
  | d + 1, hd, hall => by
    have ih := run_false_chain h10 h60 hrem0 hr0 d (by omega) (fun i hi1 hid => hall i hi1 (by omega))
    rw [show t0 + (d + 1) = (t0 + d) + 1 by omega, run_succ, ih]
    dsimp [Option.bind]
    rw [show t0 + d + 1 = t0 + (d + 1) by omega, hall (d + 1) (by omega) (by omega)]
    unfold delta
    have hq1 : ¬ (q0 + d < 10) := by omega
    have hq2 : q0 + d < 60 := by omega
    have hq3 : (q0 + d - 10) % 10 < 9 := by omega
    simp only [hq1, ↓reduceIte, hq2, hq3, Bool.false_eq_true]
    congr 1

private theorem exists_prev_kick {b : Nat → Bool} (h0 : kickOfLeft b 0 = true) :
    ∀ j, 0 < j → ∃ i, i < j ∧ kickOfLeft b i = true ∧ ∀ r, i < r → r < j → kickOfLeft b r = false
  | 0, h => by omega
  | j + 1, _ => by
    cases hb : kickOfLeft b j with
    | true => exact ⟨j, by omega, hb, fun r h1 h2 => by omega⟩
    | false =>
      cases j with
      | zero => rw [h0] at hb; exact Bool.noConfusion hb
      | succ j' =>
        obtain ⟨i, hi_lt, hi_t, hi_f⟩ := exists_prev_kick h0 (j' + 1) (by omega)
        refine ⟨i, by omega, hi_t, fun r h1 h2 => ?_⟩
        by_cases heq : r = j' + 1
        · subst heq; exact hb
        · exact hi_f r h1 (by omega)

private theorem run_at_kick_mod10 {b : Nat → Bool} {m : Nat} (hge : GE2 b m) :
    ∀ j, j < m → kickOfLeft b j = true →
      ∃ q, run 1 (fun s => s % 2 == 0 && !b s) 10 (2 * j) = some q ∧ 10 ≤ q ∧ q < 60 ∧ (q - 10) % 10 = 0
  | 0, _, _ => ⟨10, rfl, by omega, by omega, by decide⟩
  | j + 1, hjm, hk => by
    have hsome := hge.2 (2 * (j + 1)) (by omega)
    cases hrun : run 1 (fun s => s % 2 == 0 && !b s) 10 (2 * (j + 1)) with
    | none => rw [hrun] at hsome; simp at hsome
    | some q =>
      have ⟨h10, h60⟩ := run_ge_ten (2 * (j + 1)) q hrun
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, run_succ] at hrun
      cases hp : run 1 (fun s => s % 2 == 0 && !b s) 10 (2 * j + 1) with
      | none => rw [hp] at hrun; simp at hrun
      | some q0 =>
        rw [hp] at hrun; dsimp [Option.bind] at hrun
        have ⟨hp10, hp60⟩ := run_ge_ten (2 * j + 1) q0 hp
        have hk2 : ((2 * j + 1 + 1) % 2 == 0 && !b (2 * j + 1 + 1)) = true := by
          have : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
          rw [this]; dsimp only [kickOfLeft] at hk; simp [hk]
        rw [hk2] at hrun
        have ⟨_, _, hg2, hg5, _, hqeq⟩ := delta_true_step hp10 hp60 hrun
        exact ⟨q, rfl, h10, h60, by omega⟩

private theorem reads_gapWord_cons {f : Nat → Bool} {j g : Nat} {gs : List Nat}
    (hg : 1 ≤ g) (hj : g ≤ j)
    (hstart : f (j - g) = true)
    (hzeros : ∀ r, 1 ≤ r → r < g → f (j - g + r) = false)
    (hrest : Reads f j (gapWord gs)) :
    Reads f (j - g) (gapWord (g :: gs)) := by
  intro i hi
  have hgw : gapWord (g :: gs) = true :: (List.replicate (g - 1) false ++ gapWord gs) := rfl
  rw [hgw] at hi ⊢
  cases i with
  | zero => simpa using hstart
  | succ i' =>
    simp only [List.length_cons, List.length_append, List.length_replicate] at hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_append]
    by_cases hlt : i' < g - 1
    · simp only [List.length_replicate, hlt, ↓reduceIte, List.getElem?_replicate, Option.getD_some]
      exact hzeros (i' + 1) (by omega) (by omega)
    · simp only [List.length_replicate, hlt, ↓reduceIte]
      have hidx : j - g + (i' + 1) = j + (i' - (g - 1)) := by omega
      rw [hidx, ← List.getD_eq_getElem?_getD]
      exact hrest (i' - (g - 1)) (by omega)

/-- `GE2` Backward-Extension Lemma (`prev_gap_of_GE2`): in any `GE2 b m` trace, if a kick at
`j ≥ 5` starts `gapWord (g_next :: rest)` within horizon `m`, then there is a preceding gap
`g ∈ {2, 3, 4, 5}` with `pairOK 1 g g_next = true` such that `j - g` reads
`gapWord (g :: g_next :: rest)`. -/
private theorem prev_gap_of_GE2 {b : Nat → Bool} {m j g_next : Nat} {rest : List Nat}
    (hge : GE2 b m) (hj5 : 5 ≤ j) (hgn1 : 1 ≤ g_next) (hgn5 : g_next ≤ 5)
    (hjm : j + g_next < m)
    (hr : Reads (kickOfLeft b) j (gapWord (g_next :: rest))) :
    ∃ g, (g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) ∧ pairOK 1 g g_next = true ∧
      Reads (kickOfLeft b) (j - g) (gapWord (g :: g_next :: rest)) := by
  have hk0 : kickOfLeft b 0 = true := by
    dsimp only [kickOfLeft]; rw [hge.1.1 (by omega)]; rfl
  have hkj : kickOfLeft b j = true := by
    have h0 := hr 0 (by simp [gapWord]); simpa [gapWord] using h0
  obtain ⟨i, hij, hki, hmid⟩ := exists_prev_kick hk0 j (by omega)
  let g := j - i
  have hg_pos : 1 ≤ g := by omega
  obtain ⟨qi, hri, hqi10, hqi60, hqirem⟩ := run_at_kick_mod10 hge i (by omega) hki
  let kfn : Nat → Bool := fun s => s % 2 == 0 && !b s
  have hfalse_ij : ∀ d, 1 ≤ d → d ≤ 2 * g - 1 → kfn (2 * i + d) = false := by
    intro d hd1 hdg
    dsimp only [kfn]
    by_cases hev : (2 * i + d) % 2 = 0
    · obtain ⟨r, rfl⟩ := (⟨d / 2, by omega⟩ : ∃ r, d = 2 * r)
      have hkr := hmid (i + r) (by omega) (by omega)
      dsimp only [kickOfLeft] at hkr
      rw [show 2 * i + 2 * r = 2 * (i + r) by omega, hkr]; simp
    · simp; omega
  have hg_le5 : g ≤ 5 := by
    by_cases hle5 : g ≤ 5
    · exact hle5
    · exfalso
      have hr9 := run_false_chain hqi10 hqi60 hqirem hri 9 (by omega) (fun d hd1 hd9 => hfalse_ij d hd1 (by omega))
      have h10_some := hge.2 (2 * i + 10) (by omega)
      rw [show 2 * i + 10 = (2 * i + 9) + 1 by omega, run_succ, hr9] at h10_some
      dsimp [Option.bind] at h10_some
      have hk10 : ((2 * i + 9 + 1) % 2 == 0 && !b (2 * i + 9 + 1)) = false := by
        rw [show 2 * i + 9 + 1 = 2 * i + 10 by omega]; exact hfalse_ij 10 (by omega) (by omega)
      rw [hk10] at h10_some
      unfold delta at h10_some
      simp [show ¬ (qi + 9 < 10) by omega, show qi + 9 < 60 by omega] at h10_some
      omega
  have hr_prev := run_false_chain hqi10 hqi60 hqirem hri (2 * g - 1) (by omega) hfalse_ij
  have hrj_some := hge.2 (2 * j) (by omega)
  cases hrj : run 1 kfn 10 (2 * j) with
  | none => rw [hrj] at hrj_some; simp at hrj_some
  | some qj =>
    have hrj_eq : 2 * j = (2 * i + (2 * g - 1)) + 1 := by omega
    rw [hrj_eq, run_succ, hr_prev] at hrj
    dsimp [Option.bind] at hrj
    have hkj2 : kfn (2 * i + (2 * g - 1) + 1) = true := by
      rw [← hrj_eq]; dsimp only [kfn, kickOfLeft] at hkj ⊢; simp [hkj]
    rw [hkj2] at hrj
    have ⟨_, hrem3, hg2, hg5, _, hqj_eq⟩ := delta_true_step (by omega) (by omega) hrj
    have hrem_eq : (qi + (2 * g - 1) - 10) % 10 = 2 * g - 1 := by omega
    have hg_eq : ((qi + (2 * g - 1) - 10) % 10 + 1) / 2 = g := by rw [hrem_eq]; omega
    rw [hg_eq] at hg2 hg5 hqj_eq
    have hfalse_next : ∀ d, 1 ≤ d → d ≤ 2 * g_next - 1 → kfn (2 * j + d) = false := by
      intro d hd1 hdn
      dsimp only [kfn]
      by_cases hev : (2 * j + d) % 2 = 0
      · obtain ⟨r, rfl⟩ := (⟨d / 2, by omega⟩ : ∃ r, d = 2 * r)
        have hkr : kickOfLeft b (j + r) = false := by
          have h := hr r (by simp [gapWord]; omega)
          have hget : (gapWord (g_next :: rest)).getD r false = false := by
            have hgw : gapWord (g_next :: rest) = true :: (List.replicate (g_next - 1) false ++ gapWord rest) := rfl
            rw [hgw, show r = (r - 1) + 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                List.getElem?_append]
            simp only [List.length_replicate, show r - 1 < g_next - 1 by omega, ↓reduceIte,
                List.getElem?_replicate, Option.getD_some]
          rw [hget] at h; exact h
        dsimp only [kickOfLeft] at hkr
        rw [show 2 * j + 2 * r = 2 * (j + r) by omega, hkr]; simp
      · simp; omega
    have hkj_next : kickOfLeft b (j + g_next) = true := by
      have hrest_pos : 1 ≤ (gapWord rest).length := by cases rest <;> simp [gapWord]
      have h := hr g_next (by simp [gapWord]; omega)
      have hget : (gapWord (g_next :: rest)).getD g_next false = true := by
        have hgw : gapWord (g_next :: rest) = true :: (List.replicate (g_next - 1) false ++ gapWord rest) := rfl
        rw [hgw, show g_next = (g_next - 1) + 1 by omega, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
            List.getElem?_append]
        have hsub0 : g_next - 1 + 1 - 1 = g_next - 1 := by omega
        rw [List.length_replicate, hsub0]
        simp only [show ¬ (g_next - 1 < g_next - 1) by omega, ↓reduceIte, Nat.sub_self]
        cases rest <;> rfl
      rw [hget] at h; exact h
    have hrj_real : run 1 kfn 10 (2 * j) = some qj := by
      rw [hrj_eq, run_succ, hr_prev]; simpa [hkj2] using hrj
    have hqj_rem0 : (qj - 10) % 10 = 0 := by omega
    have hr_before_next := run_false_chain (by omega) (by omega) hqj_rem0 hrj_real (2 * g_next - 1) (by omega) hfalse_next
    have hr_next_some := hge.2 (2 * (j + g_next)) (by omega)
    cases hr_next : run 1 kfn 10 (2 * (j + g_next)) with
    | none => rw [hr_next] at hr_next_some; simp at hr_next_some
    | some q_next =>
      have hnext_eq : 2 * (j + g_next) = (2 * j + (2 * g_next - 1)) + 1 := by omega
      rw [hnext_eq, run_succ, hr_before_next] at hr_next
      dsimp [Option.bind] at hr_next
      have hknext2 : kfn (2 * j + (2 * g_next - 1) + 1) = true := by
        rw [← hnext_eq]; dsimp only [kfn, kickOfLeft] at hkj_next ⊢; simp [hkj_next]
      rw [hknext2] at hr_next
      have ⟨_, _, _, _, hpair_or, _⟩ := delta_true_step (by omega) (by omega) hr_next
      have hpi_eq : (qj + (2 * g_next - 1) - 10) / 10 = g - 1 := by omega
      have hgn_eq : ((qj + (2 * g_next - 1) - 10) % 10 + 1) / 2 = g_next := by omega
      rw [hpi_eq, hgn_eq] at hpair_or
      have hpair : pairOK 1 g g_next = true := by
        rcases hpair_or with h0 | hp
        · omega
        · rwa [show g - 1 + 1 = g by omega] at hp
      refine ⟨g, by omega, hpair, ?_⟩
      refine reads_gapWord_cons hg_pos (by omega) (by rw [show j - g = i by omega]; exact hki)
        (fun r hr1 hrg => hmid (j - g + r) (by omega) (by omega)) hr

private theorem exists_white_m1_after (T : Nat) (hT : Rule30PeriodTwoWidth13.AltFrom T) (N : Nat) :
    ∃ k0, N ≤ k0 ∧ cell (T + 2 * k0 + 1) (-1) = false := by
  refine Classical.byContradiction fun hno' => ?_
  have hno : ∀ k0, N ≤ k0 → cell (T + 2 * k0 + 1) (-1) ≠ false :=
    fun k0 hk hc => hno' ⟨k0, hk, hc⟩
  apply not_eventually_const (rowNat T) (T + 2 * N)
  intro t ht
  rw [tr_rowNat T (alt_guard0 hT) t]
  rcases exists_half t with ⟨j, rfl | rfl⟩
  · exact Rule30PeriodTwo.m1_even hT j
  · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega]
    cases hc : cell (T + 2 * j + 1) (-1)
    · exact absurd hc (hno j (by omega))
    · rfl

/-- The eight pure-`{3, 5}` and companion gap words excluded beyond `twentyThreeExcludedGapWords`:
`[3, 5, 3, 5, 3, 5, 3]`, `[5, 3, 5, 3, 5, 5, 3]`, `[5, 3, 5, 3, 3, 3, 5]`,
`[3, 3, 5, 3, 5, 5, 5, 3]`, `[3, 5, 3, 3, 3, 3, 5]`, `[3, 5, 5, 5, 5, 5, 3, 3]`,
`[3, 5, 5, 5, 5, 5, 2]`, and `[5, 5, 5, 5, 5, 5, 5, 2]`. -/
def pure35FrontierGapWords : List (List Bool) :=
  ([[3, 5, 3, 5, 3, 5, 3], [5, 3, 5, 3, 5, 5, 3], [5, 3, 5, 3, 3, 3, 5],
    [3, 3, 5, 3, 5, 5, 5, 3], [3, 5, 3, 3, 3, 3, 5], [3, 5, 5, 5, 5, 5, 3, 3],
    [3, 5, 5, 5, 5, 5, 2], [5, 5, 5, 5, 5, 5, 5, 2]] : List (List Nat)).map gapWord

/-- All thirty-one width-free excluded gap words
(`twentyThreeExcludedGapWords ++ pure35FrontierGapWords`). -/
def thirtyOneExcludedGapWords : List (List Bool) :=
  twentyThreeExcludedGapWords ++ pure35FrontierGapWords

/-- Width-free 31-word left-trace language (`GE2Pure35Refined`): `GE2 b m` together with
exclusion of all 31 gap words (`twentyThreeExcludedGapWords ++ pure35FrontierGapWords`) on
`kickOfLeft b` across `0 .. m - 1`. -/
def GE2Pure35Refined (b : Nat → Bool) (m : Nat) : Prop :=
  GE2 b m ∧ ∀ w ∈ thirtyOneExcludedGapWords, AvoidsWordBefore b m w

/-- Open width-free hypothesis `NoSeedGE2Pure35Refined`: no finite integer left seed `X`
keeps all its trace prefixes in `GE2Pure35Refined`. -/
def NoSeedGE2Pure35Refined : Prop := ∀ X : Nat, ¬ ∀ m, GE2Pure35Refined (tr X) m

/-- Linear seed-weight floor hypothesis on finite `GE2Pure35Refined` traces. -/
def MassFloorGE2Pure35Refined (q d : Nat) : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE2Pure35Refined (tr Y) m →
    2 * m ≤ q * Rule30PeriodTwoMass.wt (2 * m) Y + d

/-- Slope-4 mass hypothesis on `GE2Pure35Refined` (`ConjS4GE2Pure35Refined`, open). -/
def ConjS4GE2Pure35Refined : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE2Pure35Refined (tr Y) m →
    2 * m + 2 ≤ 4 * Rule30PeriodTwoMass.wt (2 * m) Y

theorem GE2Pure35Refined_imp_GE2TwentyThreeWords {b : Nat → Bool} {m : Nat}
    (h : GE2Pure35Refined b m) : GE2TwentyThreeWords b m :=
  ⟨h.1, fun w hw => h.2 w (List.mem_append_left _ hw)⟩

theorem noSeed_GE2Pure35Refined_of_noSeed_GE2TwentyThreeWords (h : NoSeedGE2TwentyThreeWords) :
    NoSeedGE2Pure35Refined :=
  fun X hall => h X (fun m => GE2Pure35Refined_imp_GE2TwentyThreeWords (hall m))

theorem noSeed_GE2Pure35Refined_of_noSeed_GE2 (h : NoSeedGE2) : NoSeedGE2Pure35Refined :=
  fun X hall => h X (fun m => (hall m).1)

theorem noSeed_GE2Pure35Refined_of_Q01 (hQ : Rule30PeriodTwo.Q01) : NoSeedGE2Pure35Refined :=
  noSeed_GE2Pure35Refined_of_noSeed_GE2 (noSeed_GE2_of_Q01 hQ)

private theorem mem_of_any_beq {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : xs.any (· == x) = true) : x ∈ xs := by
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at heq; rwa [← heq]

private def needed23Lists : List (List Nat) :=
  [[2, 2, 5], [2, 5, 5, 3], [4, 5, 5, 3, 5]]

private theorem needed23_in_twentyThree :
    needed23Lists.all (fun gs => twentyThreeExcludedGapWords.any (· == gapWord gs)) = true := by
  decide +kernel

private theorem mem_twentyThree_of_needed {gs : List Nat} (h : gs ∈ needed23Lists) :
    gapWord gs ∈ twentyThreeExcludedGapWords :=
  mem_of_any_beq (List.all_eq_true.mp needed23_in_twentyThree gs h)

/-- Eventual `GE2Pure35Refined` membership under `AltFrom T` (`lang_GE2Pure35Refined`):
under `AltFrom T`, every late left trace starting at a white cell of column `-1` lies in
`GE2Pure35Refined` for all prefix lengths `m`. -/
theorem lang_GE2Pure35Refined (T : Nat) (hT : Rule30PeriodTwoWidth13.AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, GE2Pure35Refined (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m := by
  obtain ⟨K23, hK23⟩ := lang_GE2TwentyThreeWords T hT
  obtain ⟨S1, hS1⟩ := eventually_not_reads_33535553 (cellRight T)
  obtain ⟨S2, hS2⟩ := eventually_not_reads_3533335 (cellRight T)
  let N0 := K23 + S1 + S2 + 1
  obtain ⟨ka, hka_ge, hka_w⟩ := exists_white_m1_after T hT N0
  let b0 : Nat → Bool := fun s => cell (T + 2 * ka + 1 + s) (-1)
  have hb0_all : ∀ M, GE2TwentyThreeWords b0 M := hK23 ka (by omega) hka_w
  have hb0_kick : ∀ p, kickOfLeft b0 p = u (cellRight T) (ka + p) := by
    intro p
    dsimp only [b0, kickOfLeft]
    rw [show T + 2 * ka + 1 + 2 * p = T + 2 * (ka + p) + 1 by omega,
        ← Rule30PeriodTwo.p1_odd hT (ka + p),
        show T + 2 * (ka + p) + 1 = T + (2 * (ka + p) + 1) by omega]
    exact cell_eq_drv_altCol hT (2 * (ka + p) + 1) 1
  have hreads_u : ∀ p w, Reads (kickOfLeft b0) p w → Reads (u (cellRight T)) (ka + p) w := by
    intro p w hr i hi
    rw [show ka + p + i = ka + (p + i) by omega, ← hb0_kick (p + i)]
    exact hr i hi
  have hno23 : ∀ p gs, gs ∈ needed23Lists → ¬ Reads (kickOfLeft b0) p (gapWord gs) := by
    intro p gs hmem hr
    exact (hb0_all (p + (gapWord gs).length + 1)).2 (gapWord gs) (mem_twentyThree_of_needed hmem) p (by omega) hr
  have hno_3535353 : ∀ p, 20 ≤ p → ¬ Reads (kickOfLeft b0) p (gapWord [3, 5, 3, 5, 3, 5, 3]) := by
    intro p hp hr
    obtain ⟨g1, hg1, hp1, hr1⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr
    rcases hg1 with rfl | rfl | rfl | rfl
    · simp [pairOK] at hp1
    · exact not_reads_33535353_of_pos (cellRight T) (by omega) (hreads_u _ _ hr1)
    · simp [pairOK] at hp1
    · obtain ⟨g0, hg0, _, hr0⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr1
      rcases hg0 with rfl | rfl | rfl | rfl
      · obtain ⟨gm, hgm, hpm, hrm⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr0
        rcases hgm with rfl | rfl | rfl | rfl
        · exact hno23 (p - 5 - 2 - 2) [2, 2, 5] (by simp [needed23Lists])
            (reads_prefix_of_gapWord (pre := [2, 2, 5]) (suf := [3, 5, 3, 5, 3, 5, 3]) hrm)
        · simp [pairOK] at hpm
        · simp [pairOK] at hpm
        · exact not_reads_5253535353_of_pos (cellRight T) (by omega) (hreads_u _ _ hrm)
      · exact not_reads_353535353_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
      · exact not_reads_453535353_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
      · exact not_reads_553535353_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
  have hno_5353335 : ∀ p, 20 ≤ p → ¬ Reads (kickOfLeft b0) p (gapWord [5, 3, 5, 3, 3, 3, 5]) := by
    intro p hp hr
    obtain ⟨g1, hg1, _, hr1⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr
    rcases hg1 with rfl | rfl | rfl | rfl
    · obtain ⟨g0, hg0, hp0, hr0⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr1
      rcases hg0 with rfl | rfl | rfl | rfl
      · exact hno23 (p - 2 - 2) [2, 2, 5] (by simp [needed23Lists])
          (reads_prefix_of_gapWord (pre := [2, 2, 5]) (suf := [3, 5, 3, 3, 3, 5]) hr0)
      · simp [pairOK] at hp0
      · simp [pairOK] at hp0
      · exact not_reads_525353335_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
    · obtain ⟨g0, hg0, hp0, hr0⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr1
      rcases hg0 with rfl | rfl | rfl | rfl
      · simp [pairOK] at hp0
      · exact not_reads_335353335_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
      · simp [pairOK] at hp0
      · exact not_reads_535353335_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
    · obtain ⟨g0, hg0, hp0, hr0⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr1
      rcases hg0 with rfl | rfl | rfl | rfl
      · exact not_reads_245353335_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
      · simp [pairOK] at hp0
      · simp [pairOK] at hp0
      · simp [pairOK] at hp0
    · obtain ⟨g0, hg0, _, hr0⟩ := prev_gap_of_GE2 (hb0_all (p + 35)).1 (by omega) (by decide) (by decide) (by omega) hr1
      rcases hg0 with rfl | rfl | rfl | rfl
      · exact hno23 (p - 5 - 2) [2, 5, 5, 3] (by simp [needed23Lists])
          (reads_prefix_of_gapWord (pre := [2, 5, 5, 3]) (suf := [5, 3, 3, 3, 5]) hr0)
      · exact not_reads_355353335_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
      · exact hno23 (p - 5 - 4) [4, 5, 5, 3, 5] (by simp [needed23Lists])
          (reads_prefix_of_gapWord (pre := [4, 5, 5, 3, 5]) (suf := [3, 3, 3, 5]) hr0)
      · exact not_reads_555353335_of_pos (cellRight T) (by omega) (hreads_u _ _ hr0)
  have hno_35555533 : ∀ p, 20 ≤ p → ¬ Reads (kickOfLeft b0) p (gapWord [3, 5, 5, 5, 5, 5, 3, 3]) := by
    intro p hp hr
    obtain ⟨g, hg, hp1, hr1⟩ := prev_gap_of_GE2 (hb0_all (p + 40)).1 (by omega) (by decide) (by decide) (by omega) hr
    rcases hg with rfl | rfl | rfl | rfl
    · simp [pairOK] at hp1
    · exact not_reads_335555533_of_pos (cellRight T) (by omega) (hreads_u _ _ hr1)
    · simp [pairOK] at hp1
    · exact not_reads_535555533_of_pos (cellRight T) (by omega) (hreads_u _ _ hr1)
  have hno_3555552 : ∀ p, 20 ≤ p → ¬ Reads (kickOfLeft b0) p (gapWord [3, 5, 5, 5, 5, 5, 2]) := by
    intro p hp hr
    obtain ⟨g, hg, hp1, hr1⟩ := prev_gap_of_GE2 (hb0_all (p + 40)).1 (by omega) (by decide) (by decide) (by omega) hr
    rcases hg with rfl | rfl | rfl | rfl
    · simp [pairOK] at hp1
    · exact not_reads_33555552_of_pos (cellRight T) (by omega) (hreads_u _ _ hr1)
    · simp [pairOK] at hp1
    · exact not_reads_53555552_of_pos (cellRight T) (by omega) (hreads_u _ _ hr1)
  refine ⟨ka + 25, fun k0 hk0 hw m => ?_⟩
  have h23 := hK23 k0 (by omega) hw m
  refine ⟨h23.1, fun w hw_mem => ?_⟩
  rcases List.mem_append.mp hw_mem with hw23 | hw8
  · exact h23.2 w hw23
  · intro j hj hr
    let p := (k0 - ka) + j
    have hr_b0 : Reads (kickOfLeft b0) p w := by
      intro i hi
      dsimp only [b0, kickOfLeft, p]
      have h := hr i hi
      dsimp only [kickOfLeft] at h
      rw [show T + 2 * ka + 1 + 2 * (k0 - ka + j + i) = T + 2 * k0 + 1 + 2 * (j + i) by omega]
      exact h
    unfold pure35FrontierGapWords at hw8
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw8
    rcases hw8 with ⟨gs, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact hno_3535353 p (by omega) hr_b0
    · exact not_reads_5353553_of_pos (cellRight T) (by omega) (hreads_u _ _ hr_b0)
    · exact hno_5353335 p (by omega) hr_b0
    · exact hS1 (ka + p) (by omega) (hreads_u _ _ hr_b0)
    · exact hS2 (ka + p) (by omega) (hreads_u _ _ hr_b0)
    · exact hno_35555533 p (by omega) hr_b0
    · exact hno_3555552 p (by omega) hr_b0
    · exact not_reads_55555552_of_pos (cellRight T) (by omega) (hreads_u _ _ hr_b0)

/-! ### Section 6: Separating Trace Witness (`sepTraceGate5`) and Universal Period-2 Implications -/

/-- Explicit periodic `[3, 5]` (`gate5`) left trace: white at `t % 16 ∈ {0, 6}`, black otherwise.
Its `kickOfLeft` is purely 8-periodic with gaps `3, 5, 3, 5, ...`; it stays in `GE2TwentyThreeWords`
at every horizon `m` and fails `[3, 5, 3, 5, 3, 5, 3]` in `GE2Pure35Refined` at horizon `m = 28`. -/
def sepTraceGate5 (t : Nat) : Bool :=
  !(t % 16 == 0 || t % 16 == 6)

private theorem sepTraceGate5_kick (j : Nat) :
    kickOfLeft sepTraceGate5 j = decide (j % 8 = 0 ∨ j % 8 = 3) := by
  unfold kickOfLeft sepTraceGate5
  have h1 : ((2 * j) % 16 = 0) ↔ (j % 8 = 0) := by omega
  have h2 : ((2 * j) % 16 = 6) ↔ (j % 8 = 3) := by omega
  by_cases ha : j % 8 = 0
  · simp [ha, h1.mpr ha]
  · by_cases hb : j % 8 = 3
    · simp [hb, h2.mpr hb]
    · have ha' : (2 * j) % 16 ≠ 0 := fun h => ha (h1.mp h)
      have hb' : (2 * j) % 16 ≠ 6 := fun h => hb (h2.mp h)
      simp [ha, hb, ha', hb']

private def sepGate5State (r : Nat) : Nat :=
  if r < 10 then 30 + r else 50 + (r - 10)

private theorem sepTraceGate5_run_ge6 :
    ∀ k, run 1 (fun s => s % 2 == 0 && !sepTraceGate5 s) 10 (6 + k) =
      some (sepGate5State (k % 16)) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6 + (k + 1) = (6 + k) + 1 by omega, run_succ, ih]
    dsimp [Option.bind]
    have hkick : ((6 + k + 1) % 2 == 0 && !sepTraceGate5 (6 + k + 1)) =
        decide ((k + 1) % 16 = 0 ∨ (k + 1) % 16 = 10) := by
      unfold sepTraceGate5
      have h0 : ((6 + k + 1) % 16 = 6) ↔ ((k + 1) % 16 = 0) := by omega
      have h10 : ((6 + k + 1) % 16 = 0) ↔ ((k + 1) % 16 = 10) := by omega
      by_cases ha : (k + 1) % 16 = 0
      · have hev : (6 + k + 1) % 2 = 0 := by omega
        simp [ha, hev, h0.mpr ha]
      · by_cases hb : (k + 1) % 16 = 10
        · have hev : (6 + k + 1) % 2 = 0 := by omega
          simp [hb, hev, h10.mpr hb]
        · have ha' : (6 + k + 1) % 16 ≠ 6 := fun h => ha (h0.mp h)
          have hb' : (6 + k + 1) % 16 ≠ 0 := fun h => hb (h10.mp h)
          simp [ha, hb, ha', hb']
    rw [hkick]
    have hlt16 : k % 16 < 16 := Nat.mod_lt k (by decide)
    rcases (by omega :
        k % 16 = 0 ∨ k % 16 = 1 ∨ k % 16 = 2 ∨ k % 16 = 3 ∨
        k % 16 = 4 ∨ k % 16 = 5 ∨ k % 16 = 6 ∨ k % 16 = 7 ∨
        k % 16 = 8 ∨ k % 16 = 9 ∨ k % 16 = 10 ∨ k % 16 = 11 ∨
        k % 16 = 12 ∨ k % 16 = 13 ∨ k % 16 = 14 ∨ k % 16 = 15) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      · rw [h, show (k + 1) % 16 = (k % 16 + 1) % 16 by omega, h]; decide

private theorem sepTraceGate5_run_lt6 :
    (List.range 6).all (fun j =>
      (run 1 (fun s => s % 2 == 0 && !sepTraceGate5 s) 10 j).isSome) = true := by
  decide +kernel

private theorem sepTraceGate5_GE2 (m : Nat) : GE2 sepTraceGate5 m := by
  refine ⟨⟨fun _ => rfl, fun j _ => ?_, fun j _ => ?_⟩, fun j _ => ?_⟩
  · unfold sepTraceGate5
    have h1 : (2 * j + 1) % 16 ≠ 0 := by omega
    have h2 : (2 * j + 1) % 16 ≠ 6 := by omega
    simp [h1, h2]
  · unfold sepTraceGate5
    by_cases h : (2 * j) % 16 = 0 ∨ (2 * j) % 16 = 6
    · have h1 : (2 * j + 2) % 16 ≠ 0 := by omega
      have h2 : (2 * j + 2) % 16 ≠ 6 := by omega
      simp [h1, h2]
    · have h1 : (2 * j) % 16 ≠ 0 := fun he => h (Or.inl he)
      have h2 : (2 * j) % 16 ≠ 6 := fun he => h (Or.inr he)
      simp [h1, h2]
  · by_cases hlt : j < 6
    · exact List.all_eq_true.mp sepTraceGate5_run_lt6 j (List.mem_range.mpr hlt)
    · rw [show j = 6 + (j - 6) by omega, sepTraceGate5_run_ge6]; rfl

private theorem sepTraceGate5_avoids_23 :
    twentyThreeExcludedGapWords.all (fun w =>
      (List.range 8).all (fun r =>
        (List.range w.length).any (fun i =>
          decide ((r + i) % 8 = 0 ∨ (r + i) % 8 = 3) != w.getD i false))) = true := by
  decide +kernel

theorem sepTraceGate5_in_GE2TwentyThreeWords (m : Nat) :
    GE2TwentyThreeWords sepTraceGate5 m := by
  refine ⟨sepTraceGate5_GE2 m, fun w hw j _ hr => ?_⟩
  have hmod : j % 8 < 8 := Nat.mod_lt j (by decide)
  have hm := List.all_eq_true.mp (List.all_eq_true.mp sepTraceGate5_avoids_23 w hw)
    (j % 8) (List.mem_range.mpr hmod)
  obtain ⟨i, hi_mem, hne⟩ := List.any_eq_true.mp hm
  have hi_lt : i < w.length := List.mem_range.mp hi_mem
  have hki := hr i hi_lt
  rw [sepTraceGate5_kick] at hki
  have hmod_eq : (j + i) % 8 = (j % 8 + i) % 8 := by omega
  rw [hmod_eq] at hki
  rw [← hki] at hne
  simp at hne

theorem sepTraceGate5_not_GE2Pure35Refined :
    ¬ GE2Pure35Refined sepTraceGate5 28 := by
  intro ⟨_, havoid⟩
  have hmem : gapWord [3, 5, 3, 5, 3, 5, 3] ∈ thirtyOneExcludedGapWords :=
    List.mem_append_right _ (by simp [pure35FrontierGapWords])
  apply havoid (gapWord [3, 5, 3, 5, 3, 5, 3]) hmem 0 (by decide)
  intro i hi
  have hchk : (List.range (gapWord [3, 5, 3, 5, 3, 5, 3]).length).all (fun k =>
      kickOfLeft sepTraceGate5 k == (gapWord [3, 5, 3, 5, 3, 5, 3]).getD k false) = true := by
    decide +kernel
  simpa using eq_of_beq (List.all_eq_true.mp hchk i (List.mem_range.mpr hi))

/-- Strict inclusion of `GE2Pure35Refined` in `GE2TwentyThreeWords`
(`strict_refinement_GE2Pure35Refined_lt_GE2TwentyThreeWords`):
`GE2Pure35Refined` implies `GE2TwentyThreeWords` at every horizon, and the periodic `[3, 5]`
trace `sepTraceGate5` lies in `GE2TwentyThreeWords` at all horizons yet leaves
`GE2Pure35Refined` at horizon `28`. -/
theorem strict_refinement_GE2Pure35Refined_lt_GE2TwentyThreeWords :
    (∀ b m, GE2Pure35Refined b m → GE2TwentyThreeWords b m) ∧
    ∃ b, (∀ m, GE2TwentyThreeWords b m) ∧ ¬ (∀ m, GE2Pure35Refined b m) :=
  ⟨fun _ _ h => GE2Pure35Refined_imp_GE2TwentyThreeWords h,
   ⟨sepTraceGate5, sepTraceGate5_in_GE2TwentyThreeWords,
    fun hall => sepTraceGate5_not_GE2Pure35Refined (hall 28)⟩⟩

/-- Width-free 31-word `NoSeed` reduction (`not_eventually_period_two_of_noSeed_GE2Pure35Refined`):
if no finite left seed stays in `GE2Pure35Refined` forever, column `0` of single-cell Rule 30 is
not eventually 2-periodic for any transient. -/
theorem not_eventually_period_two_of_noSeed_GE2Pure35Refined (h : NoSeedGE2Pure35Refined) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hp⟩
  obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨K, hK⟩ := lang_GE2Pure35Refined T hT
  obtain ⟨k0, hk0, hw⟩ := exists_white_m1_after T hT K
  apply h (rowNat (T + 2 * k0 + 1))
  intro m
  have hfun : tr (rowNat (T + 2 * k0 + 1)) = fun s => cell (T + 2 * k0 + 1 + s) (-1) :=
    funext (tr_rowNat _ (alt_guard hT k0))
  rw [hfun]
  exact hK k0 hk0 hw m

private theorem prefixDet_GE2Pure35Refined {b b' : Nat → Bool} {m : Nat}
    (heq : ∀ t, t < 2 * m → b t = b' t) (h : GE2Pure35Refined b m) :
    GE2Pure35Refined b' m := by
  refine ⟨prefixDet_GE2 b b' m heq h.1, fun w hw j hj hr => h.2 w hw j hj ?_⟩
  intro i hi
  have := hr i hi
  dsimp only [kickOfLeft] at this ⊢
  rw [heq (2 * (j + i)) (by omega)]
  exact this

/-- Linear `GE2Pure35Refined` mass floor implies `NoSeedGE2Pure35Refined`. -/
theorem noSeed_GE2Pure35Refined_of_massFloorGE2Pure35Refined {q d : Nat} (_hq : 0 < q)
    (h : MassFloorGE2Pure35Refined q d) : NoSeedGE2Pure35Refined := by
  intro X hX
  let m := q * Rule30PeriodTwoMass.wt X X + d + 1
  let Y := X % 2 ^ (2 * m)
  have hY : Y < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h31 : GE2Pure35Refined (tr Y) m :=
    prefixDet_GE2Pure35Refined (fun t ht => (Rule30PeriodTwoMass.tr_mod X (2 * m) t ht).symm) (hX m)
  have hfloor := h m Y (by omega) hY h31
  have hwt : Rule30PeriodTwoMass.wt (2 * m) Y ≤ Rule30PeriodTwoMass.wt X X := by
    dsimp only [Y]
    rw [Rule30PeriodTwoMass.wt_mod]
    exact Rule30PeriodTwoMass.wt_le_total X (2 * m)
  have hmul : q * Rule30PeriodTwoMass.wt (2 * m) Y ≤ q * Rule30PeriodTwoMass.wt X X :=
    Nat.mul_le_mul_left q hwt
  omega

/-- Linear `GE2Pure35Refined` mass floor excludes eventual period 2. -/
theorem not_eventually_period_two_of_massFloor_GE2Pure35Refined {q d : Nat} (hq : 0 < q)
    (h : MassFloorGE2Pure35Refined q d) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_noSeed_GE2Pure35Refined
    (noSeed_GE2Pure35Refined_of_massFloorGE2Pure35Refined hq h)

/-- `ConjS4GE2Pure35Refined` excludes eventual period 2. -/
theorem not_eventually_period_two_of_conjS4_GE2Pure35Refined (h : ConjS4GE2Pure35Refined) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_massFloor_GE2Pure35Refined (q := 4) (d := 0) (by decide)
    (fun m Y hm hY hg => by have := h m Y hm hY hg; omega)

end Rule30PeriodTwoPure35Exclusions
end Ruliology.CellularAutomata
