module

public import Ruliology.CellularAutomata.Rule30PeriodTwoExclusions
public import Ruliology.CellularAutomata.Rule30MassCounterexamples
public import Ruliology.CellularAutomata.Rule30PeriodTwoMass

/-!
# Quintuple and Sextuple Exclusions, Five Gate-Trap Bridges, 23-Word `NoSeed` Reduction, `MassCounterexamples` Refutation, and Periodic-Gate Sideways Mass Laws

Building on `Rule30PeriodTwoExclusions`, `Rule30MassCounterexamples`, and `Rule30PeriodTwoMass`,
this module establishes:

1. Thirteen local causal quintuple and sextuple exclusions, checked by the kernel on strips of
   width 10 to 15 via bit-packed 4-successor odd-tick simulation (`insOdd4LE`, `foldStep4`), for
   every right half `R : Nat → Bool` (finite or infinite, without `AltFrom T`):
   - Five quintuples: `not_reads_25255` (`W = 10`, all `s`), `not_reads_55524` (`W = 11`, all `s`),
     `not_reads_33552_of_pos` (`W = 10`, `s ≥ 1`), `not_reads_25552_of_pos` (`W = 13`, `s ≥ 1`),
     and `not_reads_25533_of_pos` (`W = 15`, `s ≥ 1`).
   - Eight sextuples: `not_reads_252522` (`W = 12`, all `s`), `not_reads_252524` (`W = 12`, all
     `s`), `not_reads_252535` (`W = 13`, all `s`), `not_reads_353552` (`W = 11` for `s = 0`,
     `W = 10` for `s ≥ 1`), `not_reads_552453` (`W = 12`, all `s`), `not_reads_335552_of_pos`
     (`W = 10`, `s ≥ 1`), `not_reads_455255_of_pos` (`W = 10`, `s ≥ 1`), and
     `not_reads_255552_of_pos` (`W = 11`, `s ≥ 1`).
2. Five one-way `{3, 5}` gate-trap bridges, checked by the kernel on strips of width 16: for every
   right half `R` and `s ≥ 1`, reading `[2, 2, 4, 5, 5]` (offset `16`), `[2, 4, 5, 5, 3]` (`18`),
   `[2, 4, 5, 5, 5]` (`18`), `[4, 5, 5, 3, 5]` (`20`), or `[2, 5, 5, 5, 5, 3]` (`25`) forces
   `win R (2 * (s + offset) + 1) ∈ Rule30GateTrap.trap`, where every subsequent gap lies in
   `{3, 5}` (`gaps_of_entry`). Hence each occurs at most once for `s ≥ 1` (`reads_*_at_most_once`,
   `eventually_not_reads_*`) and under `Q01Gap` forces `¬ FinSupp (Psi R)`
   (`not_finSupp_Psi_of_reads_*`).
3. Width-free 14-word and 23-word `NoSeed` reductions (`GE2FourteenWords`, `GE2TwentyThreeWords`,
   `NoSeedGE2FourteenWords`, `NoSeedGE2TwentyThreeWords`): restricting `GE2FiveWords` by excluding
   14 and 23 gap words respectively yields width-free weakenings of `NoSeedGE2` (and `Q01`) that
   still exclude eventual period 2 of column `0`.
4. Refutation of `Rule30MassCounterexamples` on `GE2` (`massCounterexample_ether_not_GE2`,
   `massCounterexample_row_not_GE2`): every spike seed `Rule30MassCounterexamples.Suffix.row n q`
   (`n ≥ 3`, arbitrary `q : Nat`) agrees with `ether` before tick `16`, emits white cells at ticks
   `0, 6, 14` (forbidden gap pair `(3, 4)`), and fails `GE2` by horizon `m = 8`.
5. Slope-4 mass hypotheses on `GE2` and `GE2TwentyThreeWords` (`MassFloorGE2`, `ConjS4GE2`,
   `ConjS4GE2TwentyThreeWords`) and sideways triangular inversion (`seedOfTrace`, `seedOfTrace_eq`,
   `popcount_eq_wt`): any `MassFloorGE2 q d` (`q > 0`), `ConjS4GE2`
   (`2 * m + 2 ≤ 4 * wt (2 * m) Y`), or `ConjS4GE2TwentyThreeWords` excludes eventual period 2 of
   column `0`.
6. Periodic-gate sideways mass laws (`gate5_mass_law`, `pureGap2_mass_law`, `pureGap3_mass_law`),
   checked by the kernel over one period of the sideways column map: for any purely `T`-periodic
   wall trace `b`, every depth `d < H` of any seed `Y` agreeing with `b` below `H` equals bit `0`
   of the finite `T`-periodic sideways orbit `perCol T (packTrace T b) d` (`wt_eq_cnt_perCol`),
   yielding two-sided linear mass laws for all `H`, slope-4 floors `H + 2 ≤ 4 * wt H Y` for all
   `H ≥ 2`, and non-existence of infinite finite-seed realizations (`no_finite_seed_gate5`,
   `no_finite_seed_pureGap2`, `no_finite_seed_pureGap3`) for:
   - `gate5` (`b t = decide (t % 10 != 0)`, `[5]^∞`, period `155`, density `68/155`),
   - pure gap `2` (`b t = decide (t % 4 != 0)`, `[2]^∞`, period `7`, density `3/7`),
   - pure gap `3` (`b t = decide (t % 6 != 0)`, `[3]^∞`, period `84`, density `43/84`).
-/

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoQuintupleExclusions

open Rule30Jen Rule30Prize Rule30PeriodTwo
open Rule30Ether (drv drv_col0 cell_eq_drv rowOf seg_congr)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoSideways (u Psi)
open Rule30GateTrap (win trap trapCodes decode gaps_of_entry Q01Gap not_finSupp_Psi_of_Q01Gap)
open Rule30GateTrapWords (gapWord Reads)
open Rule30PeriodTwoWidth13 (tr GE2 E2Run run run_congr delta pairOK gapOK NoSeedGE2 lang_GE2
  prefixDet_GE2 not_eventually_period_two_of_noSeed_GE2 rowNat tr_rowNat alt_guard alt_guard0
  not_eventually_const exists_half noSeed_GE2_of_Q01)
open Rule30PeriodTwoExclusions (cellRight cell_eq_drv_altCol encOddW oddFromInitW oddDstepW
  foldBits initZeroTrueLoop warmOddTrueLoop stepMaskBits simZeroTrueTail simWarmTrueTail codesMask
  kickOfLeft AvoidsWordBefore fiveExcludedGapWords GE2FiveWords NoSeedGE2FiveWords lang_GE2FiveWords)

/-! ### Section 1: Soundness of Bit-Packed 4-Successor Odd-Tick Simulation -/

private theorem testBit_zero_eq (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_succ_eq (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ_inside]

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_zero_of_lt_pow2 {a w i : Nat} (ha : a < 2 ^ w) (hi : w ≤ i) :
    a.testBit i = false := by
  have hm : a % 2 ^ w = a := Nat.mod_eq_of_lt ha
  rw [← hm, Nat.testBit_mod_two_pow]
  simp [Nat.not_lt.mpr hi]

private theorem testBit_nat_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem testBit_nat_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private theorem testBit_nat_land (a b i : Nat) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

private theorem shift1_eq_pow (n : Nat) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem land_pow2_sub1 (a k : Nat) : Nat.land a ((1 <<< k) - 1) = a % (1 <<< k) := by
  rw [shift1_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_nat_land, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

private theorem shiftL1_eq_mul2 (a : Nat) : (a <<< 1) = a * 2 := by
  rw [Nat.shiftLeft_eq]

private theorem shiftR1_eq_div2 (a : Nat) : (a >>> 1) = a / 2 := by
  rw [Nat.shiftRight_eq_div_pow]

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

private theorem encOddW_drv_one (W : Nat) (R : Nat → Bool) :
    encOddW W (drv altCol R 1) = oddFromInitW W (encOddW (W + 1) (drv altCol R 0)) := by
  let u0 := encOddW (W + 1) (drv altCol R 0)
  have h1 : encOddW W (drv altCol R 1) < 2 ^ W := encOddW_lt W _
  have h2 : oddFromInitW W u0 < 2 ^ W := by
    unfold oddFromInitW; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · rw [testBit_encOddW]
    simp only [hi, decide_true, Bool.true_and]
    rw [drv_step_pos]
    unfold oddFromInitW
    rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    congr 1
    · cases i with
      | zero => rw [testBit_zero_eq, drv_col0]; simp [altCol]
      | succ j =>
        rw [testBit_succ_eq, show (u0 * 2 + 1) / 2 = u0 by omega]
        have he := testBit_encOddW (W + 1) (drv altCol R 0) j
        simp only [show j < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
    · congr 1
      · have he := testBit_encOddW (W + 1) (drv altCol R 0) i
        simp only [show i < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
      · have he := testBit_encOddW (W + 1) (drv altCol R 0) (i + 1)
        simp only [show i + 1 < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
  · have hge : W ≤ i := by omega
    rw [testBit_zero_of_lt_pow2 h1 hge, testBit_zero_of_lt_pow2 h2 hge]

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
    rw [shift1_eq_pow, shift1_eq_pow,
        encOddW_succ_right (W + 1) (drv altCol R t),
        encOddW_succ_right W (drv altCol R t)]
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
  have hev_eq : ev = encOddW (W + 1) (drv altCol R (t + 1)) := by
    have he1 : ev < 2 ^ (W + 1) := by
      dsimp only [ev]; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos (W + 1))
    have he2 : encOddW (W + 1) (drv altCol R (t + 1)) < 2 ^ (W + 1) := encOddW_lt (W + 1) _
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < W + 1
    · dsimp only [ev]
      rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, hfull_eq,
          Nat.testBit_mod_two_pow, testBit_encOddW]
      simp only [hi, decide_true, Bool.true_and]
      rw [drv_step_pos, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
      congr 1
      · cases i with
        | zero =>
          rw [testBit_zero_eq, drv_col0]
          have ha : altCol t = false := by unfold altCol; simp [ht]
          rw [ha]; simp
        | succ j =>
          rw [testBit_succ_eq, show (encOddW (W + 2) (drv altCol R t) * 2) / 2 =
              encOddW (W + 2) (drv altCol R t) by omega]
          have he := testBit_encOddW (W + 2) (drv altCol R t) j
          simp only [show j < W + 2 by omega, decide_true, Bool.true_and] at he
          exact he
      · congr 1
        · have he := testBit_encOddW (W + 2) (drv altCol R t) i
          simp only [show i < W + 2 by omega, decide_true, Bool.true_and] at he
          exact he
        · have he := testBit_encOddW (W + 2) (drv altCol R t) (i + 1)
          simp only [show i + 1 < W + 2 by omega, decide_true, Bool.true_and] at he
          exact he
    · have hge : W + 1 ≤ i := by omega
      rw [testBit_zero_of_lt_pow2 he1 hge, testBit_zero_of_lt_pow2 he2 hge]
  have h1 : encOddW W (drv altCol R (t + 2)) < 2 ^ W := encOddW_lt W _
  have h2 : oddDstepW W u x1 x2 < 2 ^ W := by
    unfold oddDstepW; rw [shift1_eq_pow]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < W
  · rw [testBit_encOddW]
    simp only [hi, decide_true, Bool.true_and]
    rw [show t + 2 = (t + 1) + 1 by omega, drv_step_pos]
    change _ = ((Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W)).testBit i
    rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, hev_eq, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
    rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    congr 1
    · cases i with
      | zero =>
        rw [testBit_zero_eq, drv_col0]
        have ha : altCol (t + 1) = true := by unfold altCol; simp; omega
        rw [ha]; simp
      | succ j =>
        rw [testBit_succ_eq, show (encOddW (W + 1) (drv altCol R (t + 1)) * 2 + 1) / 2 =
            encOddW (W + 1) (drv altCol R (t + 1)) by omega]
        have he := testBit_encOddW (W + 1) (drv altCol R (t + 1)) j
        simp only [show j < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
    · congr 1
      · have he := testBit_encOddW (W + 1) (drv altCol R (t + 1)) i
        simp only [show i < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
      · have he := testBit_encOddW (W + 1) (drv altCol R (t + 1)) (i + 1)
        simp only [show i + 1 < W + 1 by omega, decide_true, Bool.true_and] at he
        exact he.symm
  · have hge : W ≤ i := by omega
    rw [testBit_zero_of_lt_pow2 h1 hge, testBit_zero_of_lt_pow2 h2 hge]

private theorem oddDstepW_bit0_iff {W u : Nat} {x1 x2 : Bool}
    (hW : 3 ≤ W) :
    (oddDstepW W u x1 x2).testBit 0 = decide (u % 8 = 0) := by
  have hfull_low : ∀ j < 3,
      (u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)).testBit j = u.testBit j := by
    intro j hj
    have hm1 := Nat.testBit_mod_two_pow (u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)) W j
    have hm2 := Nat.testBit_mod_two_pow u W j
    simp only [show j < W by omega, decide_true, Bool.true_and] at hm1 hm2
    rw [shift1_eq_pow, shift1_eq_pow] at hm1 ⊢
    have hpow1 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ']
    have hmod : (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 ^ (W + 1) else 0)) % 2 ^ W = u % 2 ^ W := by
      rw [hpow1]
      cases x1 with
      | false =>
        cases x2 with
        | false => simp
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; rw [Nat.add_mul_mod_self_right]
      | true =>
        cases x2 with
        | false =>
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have e : u + 2 ^ W = u + 1 * 2 ^ W := by omega
          rw [e, Nat.add_mul_mod_self_right]
        | true =>
          simp only [↓reduceIte]
          have e : u + 2 ^ W + 2 * 2 ^ W = u + 3 * 2 ^ W := by omega
          rw [e, Nat.add_mul_mod_self_right]
    rw [← hm1, hmod, hm2]
  rw [shift1_eq_pow, shift1_eq_pow] at hfull_low
  have hodd_m : ∀ z : Nat, (z * 2 + 1) % 2 = 1 := fun _ => by omega
  have hev_m : ∀ z : Nat, (z * 2) % 2 = 0 := fun _ => by omega
  have hmul_div : ∀ z : Nat, (z * 2) / 2 = z := fun _ => by omega
  unfold oddDstepW
  dsimp only
  rw [shift1_eq_pow, shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2,
      shiftL1_eq_mul2, shiftR1_eq_div2, Nat.testBit_mod_two_pow]
  simp only [show 0 < W by omega, decide_true, Bool.true_and]
  rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq, testBit_zero_eq, hodd_m]
  simp only [beq_self_eq_true, Nat.testBit_mod_two_pow,
             show 0 < W + 1 by omega, show 1 < W + 1 by omega, decide_true, Bool.true_and]
  rw [testBit_nat_xor, testBit_nat_xor, testBit_nat_lor, testBit_nat_lor,
      testBit_zero_eq, hev_m, testBit_succ_eq (_ * 2) 0, hmul_div,
      ← testBit_succ_eq _ 0, ← testBit_succ_eq _ 1]
  simp only [Nat.zero_add, hfull_low 0 (by omega), hfull_low 1 (by omega), hfull_low 2 (by omega)]
  have h012 : (!u.testBit 0 && !u.testBit 1 && !u.testBit 2) = decide (u % 8 = 0) := by
    rw [testBit_zero_eq, testBit_of_div_pow u 1, testBit_of_div_pow u 2,
        Nat.pow_one, show (2 : Nat) ^ 2 = 4 from rfl]
    have hlt : u % 8 < 8 := Nat.mod_lt u (by decide)
    have hr0 : u % 2 = (u % 8) % 2 := by omega
    have hr1 : (u / 2) % 2 = ((u % 8) / 2) % 2 := by omega
    have hr2 : (u / 4) % 2 = ((u % 8) / 4) % 2 := by omega
    rw [hr0, hr1, hr2]
    rcases (by omega : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
        u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7) with
      h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  rw [← h012]
  cases u.testBit 0 <;> cases u.testBit 1 <;> cases u.testBit 2 <;> decide

private theorem oddDstepW_bit0_true_div8 {W u : Nat} {x1 x2 : Bool}
    (hW : 3 ≤ W) (hu : u < 2 ^ W) (h0 : (oddDstepW W u x1 x2).testBit 0 = true) :
    u = (u / 8) <<< 3 ∧ u / 8 < 1 <<< (W - 3) := by
  rw [oddDstepW_bit0_iff hW, decide_eq_true_eq] at h0
  have hpW : 2 ^ W = 8 * 2 ^ (W - 3) := by
    calc 2 ^ W = 2 ^ ((W - 3) + 3) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 3) * 8 := by rw [Nat.pow_add]
    _ = 8 * 2 ^ (W - 3) := Nat.mul_comm _ _
  rw [Nat.shiftLeft_eq, shift1_eq_pow]
  refine ⟨by omega, by omega⟩

/-- Bit index packing a `W`-bit window `u < 2 ^ W` (`W ≥ 3`) with its top two bits in the lowest
two bit positions so all four `(x1, x2)` successors of `u` occupy four adjacent bits. -/
private def keyW (W u : Nat) : Nat :=
  ((u % (1 <<< (W - 2))) <<< 2) + (u >>> (W - 2))

private theorem keyW_lt {W u : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) : keyW W u < 2 ^ W := by
  unfold keyW
  rw [shift1_eq_pow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
    calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
    _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
  have hm : u % 2 ^ (W - 2) < 2 ^ (W - 2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd : u / 2 ^ (W - 2) < 4 := Nat.div_lt_of_lt_mul (by omega)
  rw [show (2 : Nat) ^ 2 = 4 from rfl]
  omega

private theorem keyW_decode {W u : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) :
    (keyW W u >>> 2) + ((keyW W u % 4) <<< (W - 2)) = u := by
  unfold keyW
  rw [shift1_eq_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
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

/-- 64-bit lookup table: nibble `idx = em2 + 2 * em1 + 4 * um2 + 8 * um1` holds the 4-bit mask of
reachable top-2-bit pairs `(om2 + 2 * om1)` across `(x1, x2) ∈ {0, 1}²`. -/
private def top4LutLE : Nat := 0x5aa5124812cc5aed

/-- Insert all four `(x1, x2)` double-step successors of `u` into the `keyW`-indexed bitset `acc` in
a single bitwise evaluation. -/
private def insOdd4LE (W maskW1 maskW2 u acc : Nat) : Nat :=
  let ev0 := Nat.land (Nat.xor (u <<< 1) (Nat.lor u (u >>> 1))) maskW1
  let v_lo := Nat.land (Nat.xor ((ev0 <<< 1) + 1) (Nat.lor ev0 (ev0 >>> 1))) maskW2
  let idx := ((u >>> (W - 2)) <<< 2) + Nat.land (ev0 >>> (W - 3)) 3
  let t4 := Nat.land (top4LutLE >>> (idx <<< 2)) 15
  Nat.lor acc (t4 <<< (v_lo <<< 2))

private theorem top4LutLE_sound (em2 em1 um2 um1 x1 x2 : Bool) :
    let ew1 := bne um2 (um1 || x1)
    let ew  := bne um1 (x1 || x2)
    let om2 := bne em2 (em1 || ew1)
    let om1 := bne em1 (ew1 || ew)
    let idx := (if em2 then 1 else 0) + 2 * (if em1 then 1 else 0) +
               4 * (if um2 then 1 else 0) + 8 * (if um1 then 1 else 0)
    let bit := (if om2 then 1 else 0) + 2 * (if om1 then 1 else 0)
    ((top4LutLE >>> (idx <<< 2)) % 16).testBit bit = true := by
  cases em2 <;> cases em1 <;> cases um2 <;> cases um1 <;> cases x1 <;> cases x2 <;> decide

private theorem insOdd4LE_mono {W maskW1 maskW2 u acc y : Nat} (h : acc.testBit y = true) :
    (insOdd4LE W maskW1 maskW2 u acc).testBit y = true := by
  unfold insOdd4LE
  dsimp only
  rw [testBit_nat_lor, h]
  rfl

private theorem insOdd4LE_hits {W u acc : Nat} (hW : 3 ≤ W) (hu : u < 2 ^ W) (x1 x2 : Bool) :
    (insOdd4LE W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) u acc).testBit
      (keyW W (oddDstepW W u x1 x2)) = true := by
  let full := u + (if x1 then 1 <<< W else 0) + (if x2 then 1 <<< (W + 1) else 0)
  let ev := (Nat.xor (full <<< 1) (Nat.lor full (full >>> 1))) % (1 <<< (W + 1))
  let v := oddDstepW W u x1 x2
  have hv_eq : v = (Nat.xor ((ev <<< 1) + 1) (Nat.lor ev (ev >>> 1))) % (1 <<< W) := rfl
  let ev0 := (Nat.xor (u <<< 1) (Nat.lor u (u >>> 1))) % (1 <<< (W - 1))
  let v_lo := (Nat.xor ((ev0 <<< 1) + 1) (Nat.lor ev0 (ev0 >>> 1))) % (1 <<< (W - 2))
  -- 1. `full` agrees with `u` on bits `< W`, has `x1` at `W`, `x2` at `W + 1`.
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
      rw [← hm1, ← hm2]
      congr 1
      rw [hpow1]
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
      · rw [heqW]
        simp only [↓reduceIte]
        rw [testBit_of_div_pow, hpow1]
        have hdiv0 : u / 2 ^ W = 0 := Nat.div_eq_of_lt hu
        have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
        have hd : (u + (if x1 then 2 ^ W else 0) + (if x2 then 2 * 2 ^ W else 0)) / 2 ^ W =
            (if x1 then 1 else 0) + 2 * (if x2 then 1 else 0) := by
          cases x1 <;> cases x2
          · simp [hdiv0]
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [Nat.add_mul_div_right u 2 hpos, hdiv0]
          · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            have e : u + 2 ^ W = u + 1 * 2 ^ W := by omega
            rw [e, Nat.add_mul_div_right u 1 hpos, hdiv0]
          · simp only [↓reduceIte]
            have e : u + 2 ^ W + 2 * 2 ^ W = u + 3 * 2 ^ W := by omega
            rw [e, Nat.add_mul_div_right u 3 hpos, hdiv0]
        rw [hd]
        cases x1 <;> cases x2 <;> decide
      · have hiW1 : i = W + 1 := by omega
        rw [hiW1]
        simp only [show W + 1 ≠ W by omega, ↓reduceIte]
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
        rw [hd]
        cases x2 <;> decide
  -- 2. `ev` agrees with `ev0` on bits `< W - 1`.
  have hev_eq_ev0 : ∀ i, i < W - 1 → ev.testBit i = ev0.testBit i := by
    intro i hi
    dsimp only [ev, ev0]
    rw [shift1_eq_pow, shift1_eq_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp only [show i < W + 1 by omega, show i < W - 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, shiftL1_eq_mul2, shiftR1_eq_div2,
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
  -- 3. `v % 2^(W - 2) = v_lo`.
  have hv_lo_eq : v % (1 <<< (W - 2)) = v_lo := by
    rw [shift1_eq_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    dsimp only [v_lo]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < W - 2
    · simp only [hi, decide_true, Bool.true_and]
      rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
      simp only [show i < W by omega, decide_true, Bool.true_and]
      rw [shiftL1_eq_mul2, shiftR1_eq_div2, shiftL1_eq_mul2, shiftR1_eq_div2,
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
  -- 4. Compute top 2 bits of `ev` and `v`.
  have hev_W1 : ev.testBit (W - 1) = bne (u.testBit (W - 2)) (u.testBit (W - 1) || x1) := by
    dsimp only [ev]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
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
    dsimp only [ev]
    rw [shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W < W + 1 by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (full * 2).testBit W = full.testBit (W - 1) := by
      have hj : W = (W - 1) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (full * 2) / 2 = full by omega]
    rw [hmul, hfull_bit (W - 1) (by omega), hfull_bit W (by omega), hfull_bit (W + 1) (by omega)]
    simp [show W - 1 < W by omega, show ¬ (W + 1 < W) by omega]
  have hv_W2 : v.testBit (W - 2) =
      bne (ev0.testBit (W - 3)) (ev0.testBit (W - 2) || bne (u.testBit (W - 2)) (u.testBit (W - 1) || x1)) := by
    rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W - 2 < W by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (ev * 2 + 1).testBit (W - 2) = ev.testBit (W - 3) := by
      have hj : W - 2 = (W - 3) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (ev * 2 + 1) / 2 = ev by omega]
    rw [hmul, hev_eq_ev0 (W - 3) (by omega), hev_eq_ev0 (W - 2) (by omega),
        show W - 2 + 1 = W - 1 by omega, hev_W1]
  have hv_W1 : v.testBit (W - 1) =
      bne (ev0.testBit (W - 2)) (bne (u.testBit (W - 2)) (u.testBit (W - 1) || x1) ||
        bne (u.testBit (W - 1)) (x1 || x2)) := by
    rw [hv_eq, shift1_eq_pow, Nat.testBit_mod_two_pow]
    simp only [show W - 1 < W by omega, decide_true, Bool.true_and]
    rw [shiftL1_eq_mul2, shiftR1_eq_div2, testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq]
    have hmul : (ev * 2 + 1).testBit (W - 1) = ev.testBit (W - 2) := by
      have hj : W - 1 = (W - 2) + 1 := by omega
      conv => lhs; rw [hj]
      rw [testBit_succ_eq, show (ev * 2 + 1) / 2 = ev by omega]
    rw [hmul, hev_eq_ev0 (W - 2) (by omega), hev_W1, show W - 1 + 1 = W by omega, hev_W]
  -- 5. Match `idx` and `v >>> (W - 2)` to `top4LutLE_sound`.
  have htwo_bits : ∀ (n k : Nat),
      (n >>> k) % 4 = (if n.testBit k then 1 else 0) + 2 * (if n.testBit (k + 1) then 1 else 0) := by
    intro n k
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
  have hu_hi : u >>> (W - 2) = (if u.testBit (W - 2) then 1 else 0) + 2 * (if u.testBit (W - 1) then 1 else 0) := by
    have hlt4 : u >>> (W - 2) < 4 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hm : (u >>> (W - 2)) % 4 = u >>> (W - 2) := Nat.mod_eq_of_lt hlt4
    rw [← hm, htwo_bits u (W - 2), show W - 2 + 1 = W - 1 by omega]
  have hv_hi : v >>> (W - 2) = (if v.testBit (W - 2) then 1 else 0) + 2 * (if v.testBit (W - 1) then 1 else 0) := by
    have hlt4 : v >>> (W - 2) < 4 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hm : (v >>> (W - 2)) % 4 = v >>> (W - 2) := Nat.mod_eq_of_lt hlt4
    rw [← hm, htwo_bits v (W - 2), show W - 2 + 1 = W - 1 by omega]
  have hev0_hi : (ev0 >>> (W - 3)) % 4 =
      (if ev0.testBit (W - 3) then 1 else 0) + 2 * (if ev0.testBit (W - 2) then 1 else 0) := by
    rw [htwo_bits ev0 (W - 3), show W - 3 + 1 = W - 2 by omega]
  unfold insOdd4LE keyW
  dsimp only
  rw [land_pow2_sub1, land_pow2_sub1,
      show (3 : Nat) = (1 <<< 2) - 1 from rfl, land_pow2_sub1,
      show (15 : Nat) = (1 <<< 4) - 1 from rfl, land_pow2_sub1]
  change (Nat.lor acc
    (((top4LutLE >>> ((((u >>> (W - 2)) <<< 2) + (ev0 >>> (W - 3)) % 4) <<< 2)) % 16) <<<
      (v_lo <<< 2))).testBit (((v % (1 <<< (W - 2))) <<< 2) + (v >>> (W - 2))) = true
  rw [hv_lo_eq, testBit_nat_lor, Nat.testBit_shiftLeft]
  have hge : v_lo <<< 2 ≤ (v_lo <<< 2) + (v >>> (W - 2)) := by omega
  have hsub : (v_lo <<< 2) + (v >>> (W - 2)) - (v_lo <<< 2) = v >>> (W - 2) := by omega
  rw [decide_eq_true hge, Bool.true_and, hsub]
  have hidx : ((u >>> (W - 2)) <<< 2) + (ev0 >>> (W - 3)) % 4 =
      (if ev0.testBit (W - 3) then 1 else 0) + 2 * (if ev0.testBit (W - 2) then 1 else 0) +
      4 * (if u.testBit (W - 2) then 1 else 0) + 8 * (if u.testBit (W - 1) then 1 else 0) := by
    rw [hu_hi, hev0_hi, Nat.shiftLeft_eq]
    omega
  rw [hidx, hv_hi, hv_W2, hv_W1]
  have hsound := top4LutLE_sound (ev0.testBit (W - 3)) (ev0.testBit (W - 2))
    (u.testBit (W - 2)) (u.testBit (W - 1)) x1 x2
  dsimp only at hsound
  rw [hsound, Bool.or_true]

private theorem oddFromInitW_bit0_iff {W u0 : Nat} (hW : 1 ≤ W) :
    (oddFromInitW W u0).testBit 0 = decide (u0 % 4 = 0) := by
  unfold oddFromInitW
  rw [shift1_eq_pow, shiftL1_eq_mul2, shiftR1_eq_div2, Nat.testBit_mod_two_pow]
  simp only [show 0 < W by omega, decide_true, Bool.true_and]
  rw [testBit_nat_xor, testBit_nat_lor, ← testBit_succ_eq, testBit_zero_eq,
      show (u0 * 2 + 1) % 2 = 1 by omega]
  simp only [beq_self_eq_true]
  rw [testBit_zero_eq, testBit_of_div_pow u0 1, Nat.pow_one]
  have hlt : u0 % 4 < 4 := Nat.mod_lt u0 (by decide)
  have hr0 : u0 % 2 = (u0 % 4) % 2 := by omega
  have hr1 : (u0 / 2) % 2 = ((u0 % 4) / 2) % 2 := by omega
  rw [hr0, hr1]
  rcases (by omega : u0 % 4 = 0 ∨ u0 % 4 = 1 ∨ u0 % 4 = 2 ∨ u0 % 4 = 3) with h | h | h | h <;>
    rw [h] <;> decide

/-- Initial `s = 0` (`t = 0 → t = 1`) `keyW`-indexed bitset of width-`W` windows with `u R 0 = true`
(enumerating only `u0 = k <<< 2`, since `(oddFromInitW W u0).testBit 0 = true ↔ u0 % 4 = 0`). -/
private def initZero4Loop (W maskW2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let v := oddFromInitW W (k <<< 2)
    let kv := ((v % maskW2) <<< 2) + (v >>> (W - 2))
    initZero4Loop W maskW2 k (Nat.lor acc (1 <<< kv))

/-- Warm (`s ≥ 1`) `keyW`-indexed bitset of width-`W` windows with `u R s = true`. -/
private def warm4Loop (W maskW1 maskW2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => warm4Loop W maskW1 maskW2 k (insOdd4LE W maskW1 maskW2 (k <<< 3) acc)

/-- Warm (`s ≥ 1`) `keyW`-indexed bitset filtered to `k % 16 ∈ {4, 8, 12}`, which is necessary
whenever a gap-2 prefix `[true, false, true]` starts at `s`. -/
private def warm4LoopG2 (W maskW1 maskW2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let base := q <<< 4
    let a1 := insOdd4LE W maskW1 maskW2 ((base + 4) <<< 3) acc
    let a2 := insOdd4LE W maskW1 maskW2 ((base + 8) <<< 3) a1
    warm4LoopG2 W maskW1 maskW2 q (insOdd4LE W maskW1 maskW2 ((base + 12) <<< 3) a2)

/-- Warm (`s ≥ 1`) `keyW`-indexed bitset filtered to `k % 16 ∈ {0, 2, 6, 10, 14}`, which is
necessary whenever a gap-4 prefix `[true, false, false, false, true]` starts at `s`. -/
private def warm4LoopG4 (W maskW1 maskW2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let base := q <<< 4
    let a1 := insOdd4LE W maskW1 maskW2 (base <<< 3) acc
    let a2 := insOdd4LE W maskW1 maskW2 ((base + 2) <<< 3) a1
    let a3 := insOdd4LE W maskW1 maskW2 ((base + 6) <<< 3) a2
    let a4 := insOdd4LE W maskW1 maskW2 ((base + 10) <<< 3) a3
    warm4LoopG4 W maskW1 maskW2 q (insOdd4LE W maskW1 maskW2 ((base + 14) <<< 3) a4)

/-- Replicate a 32-bit filter pattern `m` across `2^(k + 5)` bits by repeated doubling. -/
private def buildStrideMask : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m =>
    let s := buildStrideMask k m
    Nat.lor s (s <<< (1 <<< (k + 5)))

private def maskTrueW (W : Nat) : Nat := buildStrideMask (W - 5) 15
private def maskFalseW (W : Nat) : Nat := buildStrideMask (W - 5) (0xffffffff - 15)

/-- Precomputed `(half_nibbles, half_bits, lo_mask)` triples for nibble-leaf bitset traversal. -/
private def halfMaskTriples4 : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | d + 1 =>
    let half := 1 <<< d
    let bits := half <<< 2
    (half, bits, (1 <<< bits) - 1) :: halfMaskTriples4 d

/-- Nibble-leaf divide-and-conquer transition on a pre-masked `keyW`-indexed bitset `S`. -/
private def foldStep4 (W m1 m2 p1 p2 p3 : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat
  | [], base, S, acc =>
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else insOdd4LE W m1 m2 base acc
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else insOdd4LE W m1 m2 (base + p1) a0
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else insOdd4LE W m1 m2 (base + p2) a1
    if Nat.beq (Nat.land S 8) 0 then a2 else insOdd4LE W m1 m2 (base + p3) a2
  | (half, bits, m) :: ms, base, S, acc =>
    let lo := Nat.land S m
    let hi := S >>> bits
    let a1 := if Nat.beq lo 0 then acc else foldStep4 W m1 m2 p1 p2 p3 ms base lo acc
    if Nat.beq hi 0 then a1 else foldStep4 W m1 m2 p1 p2 p3 ms (base + half) hi a1

private def runStep4 (W : Nat) (S : Nat) (bs : List Bool) : Nat :=
  let m1 := (1 <<< (W - 1)) - 1
  let m2 := (1 <<< (W - 2)) - 1
  let p1 := 1 <<< (W - 2)
  let p2 := p1 <<< 1
  let p3 := p1 + p2
  let ms := halfMaskTriples4 (W - 2)
  let mT := maskTrueW W
  let mF := maskFalseW W
  bs.foldl (fun M b =>
    let M' := Nat.land M (if b then mT else mF)
    if Nat.beq M' 0 then 0 else foldStep4 W m1 m2 p1 p2 p3 ms 0 M' 0) S

/-- Initial `s = 0` (`t = 0 → t = 1`) `keyW`-indexed bitset filtered to `k % 16 ∈ {4, 8, 12}`,
which is necessary whenever a gap-2 prefix `[true, false, true]` starts at `s = 0`. -/
private def initZero4LoopG2 (W maskW2 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | q + 1, acc =>
    let base := q <<< 4
    let v1 := oddFromInitW W ((base + 4) <<< 2)
    let a1 := Nat.lor acc (1 <<< (((v1 % maskW2) <<< 2) + (v1 >>> (W - 2))))
    let v2 := oddFromInitW W ((base + 8) <<< 2)
    let a2 := Nat.lor a1 (1 <<< (((v2 % maskW2) <<< 2) + (v2 >>> (W - 2))))
    let v3 := oddFromInitW W ((base + 12) <<< 2)
    initZero4LoopG2 W maskW2 q (Nat.lor a2 (1 <<< (((v3 % maskW2) <<< 2) + (v3 >>> (W - 2)))))

private def initZero4 (W : Nat) : Nat :=
  initZero4Loop W (1 <<< (W - 2)) (1 <<< (W - 1)) 0

private def initZero4G2 (W : Nat) : Nat :=
  initZero4LoopG2 W (1 <<< (W - 2)) (1 <<< (W - 5)) 0

private def warm4 (W : Nat) : Nat :=
  warm4Loop W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) (1 <<< (W - 3)) 0

private def warm4G2 (W : Nat) : Nat :=
  warm4LoopG2 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) (1 <<< (W - 7)) 0

private def warm4G4 (W : Nat) : Nat :=
  warm4LoopG4 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) (1 <<< (W - 7)) 0

/-- Widen a width-`W` `keyW`-bitset `S` to width `W + 1` (over-approximating bit `W` by `{0, 1}`). -/
private def widen1Loop (p1 : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat
  | [], base, S, acc =>
    let m0 := (if Nat.beq (Nat.land S 1) 0 then 0 else 5) +
              (if Nat.beq (Nat.land S 4) 0 then 0 else 10)
    let a1 := if Nat.beq m0 0 then acc else Nat.lor acc (m0 <<< (base <<< 2))
    let m1 := (if Nat.beq (Nat.land S 2) 0 then 0 else 5) +
              (if Nat.beq (Nat.land S 8) 0 then 0 else 10)
    if Nat.beq m1 0 then a1 else Nat.lor a1 (m1 <<< ((base + p1) <<< 2))
  | (half, bits, m) :: ms, base, S, acc =>
    let lo := Nat.land S m
    let hi := S >>> bits
    let a1 := if Nat.beq lo 0 then acc else widen1Loop p1 ms base lo acc
    if Nat.beq hi 0 then a1 else widen1Loop p1 ms (base + half) hi a1

private def widen1 (W S : Nat) : Nat :=
  if Nat.beq S 0 then 0 else widen1Loop (1 <<< (W - 2)) (halfMaskTriples4 (W - 2)) 0 S 0

/-- Widen a width-`W` `keyW`-bitset `S` to width `W + 2` (over-approximating bits `W, W + 1` by `{0..3}`). -/
private def widen2Loop (p1 p2 p3 : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat
  | [], base, S, acc =>
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else Nat.lor acc (15 <<< (base <<< 2))
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else Nat.lor a0 (15 <<< ((base + p1) <<< 2))
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else Nat.lor a1 (15 <<< ((base + p2) <<< 2))
    if Nat.beq (Nat.land S 8) 0 then a2 else Nat.lor a2 (15 <<< ((base + p3) <<< 2))
  | (half, bits, m) :: ms, base, S, acc =>
    let lo := Nat.land S m
    let hi := S >>> bits
    let a1 := if Nat.beq lo 0 then acc else widen2Loop p1 p2 p3 ms base lo acc
    if Nat.beq hi 0 then a1 else widen2Loop p1 p2 p3 ms (base + half) hi a1

private def widen2 (W S : Nat) : Nat :=
  let p1 := 1 <<< (W - 2)
  let p2 := p1 <<< 1
  let p3 := p1 + p2
  if Nat.beq S 0 then 0 else widen2Loop p1 p2 p3 (halfMaskTriples4 (W - 2)) 0 S 0

/-- Encode a list of width-`W` window codes into the `keyW`-indexed bitset space. -/
private def codesKeyMask (W : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | c :: cs, acc =>
    let k := ((c % (1 <<< (W - 2))) <<< 2) + (c >>> (W - 2))
    codesKeyMask W cs (Nat.lor acc (1 <<< k))

private theorem testBit_ins_self (v a : Nat) : (Nat.lor a (1 <<< v)).testBit v = true := by
  rw [testBit_nat_lor, shift1_eq_pow, Nat.testBit_two_pow]; simp

private theorem testBit_ins_mono {y v a : Nat} (h : a.testBit y = true) :
    (Nat.lor a (1 <<< v)).testBit y = true := by
  rw [testBit_nat_lor, h]; rfl

private theorem initZero4Loop_hits (W : Nat) :
    ∀ N k acc, k < N →
      (initZero4Loop W (1 <<< (W - 2)) N acc).testBit (keyW W (oddFromInitW W (k <<< 2))) = true
  | 0, _, _, hlt => by omega
  | n + 1, k, acc, hlt => by
    have mono : ∀ m y a, a.testBit y = true → (initZero4Loop W (1 <<< (W - 2)) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih => intro y a h; exact ih y _ (testBit_ins_mono h)
    dsimp only [initZero4Loop]
    by_cases heq : k = n
    · subst heq
      exact mono k _ _ (testBit_ins_self _ _)
    · exact initZero4Loop_hits W n k _ (by omega)

private theorem warm4Loop_hits (W : Nat) (hW : 3 ≤ W) :
    ∀ N k acc (x1 x2 : Bool), k < N → (k <<< 3) < 2 ^ W →
      (warm4Loop W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) N acc).testBit
        (keyW W (oddDstepW W (k <<< 3) x1 x2)) = true
  | 0, _, _, _, _, hlt, _ => by omega
  | n + 1, k, acc, x1, x2, hlt, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4Loop W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih => intro y a h; exact ih y _ (insOdd4LE_mono h)
    dsimp only [warm4Loop]
    by_cases heq : k = n
    · subst heq
      exact mono k _ _ (insOdd4LE_hits hW hltW x1 x2)
    · exact warm4Loop_hits W hW n k _ x1 x2 (by omega) hltW

private theorem warm4LoopG2_hits (W : Nat) (hW : 3 ≤ W) :
    ∀ N q r acc (x1 x2 : Bool), q < N → (r = 4 ∨ r = 8 ∨ r = 12) →
      (((q <<< 4) + r) <<< 3) < 2 ^ W →
      (warm4LoopG2 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) N acc).testBit
        (keyW W (oddDstepW W (((q <<< 4) + r) <<< 3) x1 x2)) = true
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | n + 1, q, r, acc, x1, x2, hlt, hr, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4LoopG2 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih => intro y a h; exact ih y _ (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono h)))
    dsimp only [warm4LoopG2]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl
      · exact mono q _ _ (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_hits hW hltW x1 x2)))
      · exact mono q _ _ (insOdd4LE_mono (insOdd4LE_hits hW hltW x1 x2))
      · exact mono q _ _ (insOdd4LE_hits hW hltW x1 x2)
    · exact warm4LoopG2_hits W hW n q r _ x1 x2 (by omega) hr hltW

private theorem warm4LoopG4_hits (W : Nat) (hW : 3 ≤ W) :
    ∀ N q r acc (x1 x2 : Bool), q < N → (r = 0 ∨ r = 2 ∨ r = 6 ∨ r = 10 ∨ r = 14) →
      (((q <<< 4) + r) <<< 3) < 2 ^ W →
      (warm4LoopG4 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) N acc).testBit
        (keyW W (oddDstepW W (((q <<< 4) + r) <<< 3) x1 x2)) = true
  | 0, _, _, _, _, _, hlt, _, _ => by omega
  | n + 1, q, r, acc, x1, x2, hlt, hr, hltW => by
    have mono : ∀ m y a, a.testBit y = true →
        (warm4LoopG4 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih =>
        intro y a h
        exact ih y _ (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono h)))))
    dsimp only [warm4LoopG4]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simpa using mono q _ _ (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_hits hW hltW x1 x2)))))
      · exact mono q _ _ (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_hits hW hltW x1 x2))))
      · exact mono q _ _ (insOdd4LE_mono (insOdd4LE_mono (insOdd4LE_hits hW hltW x1 x2)))
      · exact mono q _ _ (insOdd4LE_mono (insOdd4LE_hits hW hltW x1 x2))
      · exact mono q _ _ (insOdd4LE_hits hW hltW x1 x2)
    · exact warm4LoopG4_hits W hW n q r _ x1 x2 (by omega) hr hltW

private theorem nat_beq_zero_false_of_testBit {x i : Nat} (h : x.testBit i = true) :
    Nat.beq x 0 = false := by
  cases hb : Nat.beq x 0 with
  | false => rfl
  | true =>
    have h0 : x = 0 := Nat.eq_of_beq_eq_true hb
    subst h0; simp at h

private theorem buildStrideMask_hits (m : Nat) :
    ∀ k i, i < 2 ^ (k + 5) → m.testBit (i % 32) = true →
      (buildStrideMask k m).testBit i = true
  | 0, i, hi, hm => by
    dsimp only [buildStrideMask]
    rwa [Nat.mod_eq_of_lt (show i < 32 by simpa using hi)] at hm
  | k + 1, i, hi, hm => by
    dsimp only [buildStrideMask]
    rw [testBit_nat_lor]
    by_cases hlt : i < 2 ^ (k + 5)
    · rw [buildStrideMask_hits m k i hlt hm]; rfl
    · rw [Nat.testBit_shiftLeft, shift1_eq_pow, decide_eq_true (by omega), Bool.true_and]
      have hsub_lt : i - 2 ^ (k + 5) < 2 ^ (k + 5) := by
        rw [show k + 1 + 5 = (k + 5) + 1 by omega, Nat.pow_succ'] at hi; omega
      have hmod_eq : (i - 2 ^ (k + 5)) % 32 = i % 32 := by
        have h32 : 32 ∣ 2 ^ (k + 5) := by
          have hp : 2 ^ (k + 5) = 32 * 2 ^ k := by
            rw [Nat.pow_add, Nat.mul_comm]
          exact ⟨2 ^ k, hp⟩
        obtain ⟨q, hq⟩ := h32
        have hsum : (i - 2 ^ (k + 5)) + 32 * q = i := by omega
        calc (i - 2 ^ (k + 5)) % 32 = ((i - 2 ^ (k + 5)) + 32 * q) % 32 :=
              (Nat.add_mul_mod_self_left _ _ _).symm
          _ = i % 32 := by rw [hsum]
      rw [buildStrideMask_hits m k (i - 2 ^ (k + 5)) hsub_lt (by rwa [hmod_eq]), Bool.or_true]

private theorem maskBit_hits {W u : Nat} (hW : 5 ≤ W) (hu : u < 2 ^ W) (b : Bool)
    (hbit : decide (u % 8 = 0) = b) :
    (if b then maskTrueW W else maskFalseW W).testBit (keyW W u) = true := by
  have hlt : keyW W u < 2 ^ ((W - 5) + 5) := by
    rw [show W - 5 + 5 = W by omega]; exact keyW_lt (by omega) hu
  have hkey32 : keyW W u % 32 = (u % 8) * 4 + u / 2 ^ (W - 2) := by
    unfold keyW
    rw [shift1_eq_pow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl]
    have h8 : 8 ∣ 2 ^ (W - 2) := by
      have hp : 2 ^ (W - 2) = 8 * 2 ^ (W - 5) := by
        calc 2 ^ (W - 2) = 2 ^ ((W - 5) + 3) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 5) * 8 := by rw [Nat.pow_add]
        _ = 8 * 2 ^ (W - 5) := Nat.mul_comm _ _
      exact ⟨2 ^ (W - 5), hp⟩
    have hmod8 : (u % 2 ^ (W - 2)) % 8 = u % 8 := Nat.mod_mod_of_dvd u h8
    have hdiv8 : u % 2 ^ (W - 2) = 8 * (u % 2 ^ (W - 2) / 8) + u % 8 := by omega
    have hd_lt : u / 2 ^ (W - 2) < 4 := by
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    rw [hdiv8, Nat.add_mul, show 8 * (u % 2 ^ (W - 2) / 8) * 4 = 32 * (u % 2 ^ (W - 2) / 8) by omega,
        Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hd_lt : u / 2 ^ (W - 2) < 4 := by
    have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
      calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
    exact Nat.div_lt_of_lt_mul (by omega)
  cases b with
  | true =>
    simp only [↓reduceIte, maskTrueW]
    apply buildStrideMask_hits 15 (W - 5) (keyW W u) hlt
    have hu0 : u % 8 = 0 := of_decide_eq_true hbit
    rw [hkey32, hu0]
    have h4 : ∀ n, n < 4 → (15 : Nat).testBit (0 * 4 + n) = true := by
      intro n hn
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide
    exact h4 _ hd_lt
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, maskFalseW]
    apply buildStrideMask_hits (0xffffffff - 15) (W - 5) (keyW W u) hlt
    have hune : u % 8 ≠ 0 := of_decide_eq_false hbit
    have hu8 : u % 8 < 8 := Nat.mod_lt u (by decide)
    rw [hkey32]
    have hlt32 : (u % 8) * 4 + u / 2 ^ (W - 2) < 32 := by clear hkey32 hlt; omega
    have hge4 : 4 ≤ (u % 8) * 4 + u / 2 ^ (W - 2) := by
      have := Nat.zero_le (u / 2 ^ (W - 2)); clear hkey32 hlt; omega
    have hchk : (List.range 32).all (fun k => decide (k < 4) || (0xffffffff - 15 : Nat).testBit k) = true := by
      decide
    have hm := List.all_eq_true.mp hchk ((u % 8) * 4 + u / 2 ^ (W - 2)) (List.mem_range.mpr hlt32)
    have hnot : decide ((u % 8) * 4 + u / 2 ^ (W - 2) < 4) = false := decide_eq_false (by omega)
    rw [hnot, Bool.false_or] at hm
    exact hm

private theorem foldStep4_mono (W m1 m2 p1 p2 p3 : Nat) :
    ∀ ms base S acc y, acc.testBit y = true →
      (foldStep4 W m1 m2 p1 p2 p3 ms base S acc).testBit y = true
  | [], base, S, acc, y, hy => by
    dsimp only [foldStep4]
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else insOdd4LE W m1 m2 base acc
    have h0 : a0.testBit y = true := by
      dsimp only [a0]; cases Nat.beq (Nat.land S 1) 0 <;> simp [hy, insOdd4LE_mono]
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else insOdd4LE W m1 m2 (base + p1) a0
    have h1 : a1.testBit y = true := by
      dsimp only [a1]; cases Nat.beq (Nat.land S 2) 0 <;> simp [h0, insOdd4LE_mono]
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else insOdd4LE W m1 m2 (base + p2) a1
    have h2 : a2.testBit y = true := by
      dsimp only [a2]; cases Nat.beq (Nat.land S 4) 0 <;> simp [h1, insOdd4LE_mono]
    change (if Nat.beq (Nat.land S 8) 0 then a2 else insOdd4LE W m1 m2 (base + p3) a2).testBit y = true
    cases Nat.beq (Nat.land S 8) 0 <;> simp [h2, insOdd4LE_mono]
  | (half, bits, m) :: ms, base, S, acc, y, hy => by
    dsimp only [foldStep4]
    have h1 : (if Nat.beq (Nat.land S m) 0 then acc else foldStep4 W m1 m2 p1 p2 p3 ms base (Nat.land S m) acc).testBit y = true := by
      cases Nat.beq (Nat.land S m) 0
      · exact foldStep4_mono W m1 m2 p1 p2 p3 ms base (Nat.land S m) acc y hy
      · exact hy
    cases Nat.beq (S >>> bits) 0
    · exact foldStep4_mono W m1 m2 p1 p2 p3 ms (base + half) (S >>> bits) _ y h1
    · exact h1

private theorem foldStep4_hits_aux (W : Nat) (hW : 5 ≤ W)
    {u : Nat} (hu : u < 2 ^ W) (x1 x2 : Bool) :
    ∀ d base y S acc,
      y < 4 * 2 ^ d →
      base * 4 + y = keyW W u →
      S.testBit y = true →
      (foldStep4 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1)
        (1 <<< (W - 2)) ((1 <<< (W - 2)) <<< 1) ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1))
        (halfMaskTriples4 d) base S acc).testBit (keyW W (oddDstepW W u x1 x2)) = true
  | 0, base, y, S, acc, hy, hby, hS => by
    dsimp only [halfMaskTriples4, foldStep4]
    have hy4 : y < 4 := by simpa using hy
    have hkey_eq : keyW W u = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by
      unfold keyW; rw [shift1_eq_pow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [hkey_eq] at hby
    have hdiv_lt : u / 2 ^ (W - 2) < 4 := by
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hdiv_ge : 0 ≤ u / 2 ^ (W - 2) := Nat.zero_le _
    have hbase_eq : base = u % 2 ^ (W - 2) := by omega
    have hy_eq : y = u / 2 ^ (W - 2) := by omega
    have hu_decomp : base + y * 2 ^ (W - 2) = u := by
      rw [hbase_eq, hy_eq, Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod u (2 ^ (W - 2))
    have hmono_if : ∀ (cond : Bool) (u' a : Nat), a.testBit (keyW W (oddDstepW W u x1 x2)) = true →
        (if cond then a else insOdd4LE W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1) u' a).testBit
          (keyW W (oddDstepW W u x1 x2)) = true := by
      intro cond u' a ha; cases cond <;> simp [ha, insOdd4LE_mono]
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl
    · have hnz : Nat.beq (Nat.land S 1) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 0) (by rw [testBit_nat_land, hS]; rfl)
      apply hmono_if; apply hmono_if; apply hmono_if
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base = u by omega]; exact insOdd4LE_hits (by omega) hu x1 x2
    · have hnz : Nat.beq (Nat.land S 2) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 1) (by rw [testBit_nat_land, hS]; rfl)
      apply hmono_if; apply hmono_if
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + (1 <<< (W - 2)) = u by rw [shift1_eq_pow]; omega]
      exact insOdd4LE_hits (by omega) hu x1 x2
    · have hnz : Nat.beq (Nat.land S 4) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 2) (by rw [testBit_nat_land, hS]; rfl)
      apply hmono_if
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + ((1 <<< (W - 2)) <<< 1) = u by rw [shiftL1_eq_mul2, shift1_eq_pow]; omega]
      exact insOdd4LE_hits (by omega) hu x1 x2
    · have hnz : Nat.beq (Nat.land S 8) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 3) (by rw [testBit_nat_land, hS]; rfl)
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1)) = u by rw [shiftL1_eq_mul2, shift1_eq_pow]; omega]
      exact insOdd4LE_hits (by omega) hu x1 x2
  | d + 1, base, y, S, acc, hy, hby, hS => by
    dsimp only [halfMaskTriples4, foldStep4]
    have hhalf : (1 <<< d) = 2 ^ d := shift1_eq_pow d
    have hbits : ((1 <<< d) <<< 2) = 4 * 2 ^ d := by
      rw [hhalf, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
    by_cases hlt : y < 4 * 2 ^ d
    · have hlo_bit : (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)).testBit y = true := by
        rw [land_pow2_sub1, shift1_eq_pow, Nat.testBit_mod_two_pow, hbits, decide_eq_true hlt, Bool.true_and]
        exact hS
      have hlo_nz : Nat.beq (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) 0 = false :=
        nat_beq_zero_false_of_testBit hlo_bit
      have h1 : (if Nat.beq (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) 0 then acc else
          foldStep4 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1)
            (1 <<< (W - 2)) ((1 <<< (W - 2)) <<< 1) ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1))
            (halfMaskTriples4 d) base (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) acc).testBit
          (keyW W (oddDstepW W u x1 x2)) = true := by
        rw [hlo_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldStep4_hits_aux W hW hu x1 x2 d base y _ acc hlt hby hlo_bit
      cases Nat.beq (S >>> ((1 <<< d) <<< 2)) 0
      · exact foldStep4_mono W _ _ _ _ _ (halfMaskTriples4 d) _ _ _ _ h1
      · exact h1
    · let y' := y - 4 * 2 ^ d
      have hy'_lt : y' < 4 * 2 ^ d := by
        rw [Nat.pow_succ'] at hy; omega
      have hhi_bit : (S >>> ((1 <<< d) <<< 2)).testBit y' = true := by
        rw [Nat.testBit_shiftRight, hbits, show 4 * 2 ^ d + y' = y by omega]
        exact hS
      have hhi_nz : Nat.beq (S >>> ((1 <<< d) <<< 2)) 0 = false :=
        nat_beq_zero_false_of_testBit hhi_bit
      rw [hhi_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldStep4_hits_aux W hW hu x1 x2 d (base + (1 <<< d)) y' _ _ hy'_lt
        (by rw [hhalf]; omega) hhi_bit

private theorem runStep4_hits (W : Nat) (hW : 5 ≤ W) (R : Nat → Bool) :
    ∀ (bs : List Bool) (s : Nat) (S : Nat),
      S.testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true →
      (∀ i, i < bs.length → u R (s + 1 + i) = bs.getD i false) →
      (runStep4 W S bs).testBit
        (keyW W (encOddW W (drv altCol R (2 * (s + bs.length) + 1)))) = true
  | [], s, S, hS, _ => by simpa [runStep4] using hS
  | b :: bs, s, S, hS, hread => by
    unfold runStep4
    simp only [List.foldl_cons, List.length_cons]
    have hstep := encOddW_drv_step2 W R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at hstep
    have hb0 : (encOddW W (drv altCol R (2 * (s + 1) + 1))).testBit 0 = b := by
      have he := testBit_encOddW W (drv altCol R (2 * (s + 1) + 1)) 0
      simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
      exact he.trans (hread 0 (by simp))
    rw [hstep] at hb0
    have hbit_eq : decide (encOddW W (drv altCol R (2 * s + 1)) % 8 = 0) = b :=
      (oddDstepW_bit0_iff (by omega)).symm.trans hb0
    have hM'_bit : (Nat.land S (if b then maskTrueW W else maskFalseW W)).testBit
        (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
      rw [testBit_nat_land, hS, maskBit_hits hW (encOddW_lt W _) b hbit_eq]; rfl
    have hM'_nz : Nat.beq (Nat.land S (if b then maskTrueW W else maskFalseW W)) 0 = false :=
      nat_beq_zero_false_of_testBit hM'_bit
    have hkey_lt4 : keyW W (encOddW W (drv altCol R (2 * s + 1))) < 4 * 2 ^ (W - 2) := by
      have hp : 4 * 2 ^ (W - 2) = 2 ^ W := by
        calc 4 * 2 ^ (W - 2) = 2 ^ (W - 2) * 2 ^ 2 := by rw [Nat.mul_comm]
        _ = 2 ^ ((W - 2) + 2) := (Nat.pow_add 2 _ 2).symm
        _ = 2 ^ W := congrArg (2 ^ ·) (by omega)
      rw [hp]; exact keyW_lt (by omega) (encOddW_lt W _)
    have hS1 : (if Nat.beq (Nat.land S (if b then maskTrueW W else maskFalseW W)) 0 then 0 else
        foldStep4 W ((1 <<< (W - 1)) - 1) ((1 <<< (W - 2)) - 1)
          (1 <<< (W - 2)) ((1 <<< (W - 2)) <<< 1) ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1))
          (halfMaskTriples4 (W - 2)) 0 (Nat.land S (if b then maskTrueW W else maskFalseW W)) 0).testBit
        (keyW W (encOddW W (drv altCol R (2 * (s + 1) + 1)))) = true := by
      rw [hM'_nz, hstep]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldStep4_hits_aux W hW (encOddW_lt W _)
        (drv altCol R (2 * s + 1) (W + 1)) (drv altCol R (2 * s + 1) (W + 2))
        (W - 2) 0 (keyW W (encOddW W (drv altCol R (2 * s + 1)))) _ 0
        hkey_lt4 (by omega) hM'_bit
    have ih := runStep4_hits W hW R bs (s + 1) _ hS1 (fun i hi => by
      have hr := hread (i + 1) (by simp; omega)
      simpa [show s + 1 + 1 + i = s + 1 + (i + 1) by omega] using hr)
    unfold runStep4 at ih
    simpa [show s + 1 + bs.length = s + (bs.length + 1) by omega] using ih

private theorem initZero4_runStep4_hits {W : Nat} (hW : 5 ≤ W) (R : Nat → Bool) (bs : List Bool)
    (hr : Reads (u R) 0 (true :: bs)) :
    (runStep4 W (initZero4 W) bs).testBit
      (keyW W (encOddW W (drv altCol R (2 * bs.length + 1)))) = true := by
  have hu0_lt : encOddW (W + 1) (drv altCol R 0) < 2 ^ (W + 1) := encOddW_lt (W + 1) _
  have hstep1 := encOddW_drv_one W R
  have hb0 : (encOddW W (drv altCol R 1)).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R 1) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep1, oddFromInitW_bit0_iff (by omega), decide_eq_true_eq] at hb0
  let k := encOddW (W + 1) (drv altCol R 0) / 4
  have hdiv4 : encOddW (W + 1) (drv altCol R 0) = k <<< 2 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl]; omega
  have hk_lt : k < 1 <<< (W - 1) := by
    rw [shift1_eq_pow]
    have hp : 2 ^ (W + 1) = 4 * 2 ^ (W - 1) := by
      calc 2 ^ (W + 1) = 2 ^ ((W - 1) + 2) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 1) * 4 := by rw [Nat.pow_add]
      _ = 4 * 2 ^ (W - 1) := Nat.mul_comm _ _
    omega
  rw [hdiv4] at hstep1
  have hinit := initZero4Loop_hits W (1 <<< (W - 1)) k 0 hk_lt
  rw [← hstep1] at hinit
  have h := runStep4_hits W hW R bs 0 _ hinit (fun i hi => by
    simpa [show 0 + 1 + i = i + 1 by omega] using hr (i + 1) (by simp; omega))
  unfold initZero4
  simpa using h

private theorem warm4_runStep4_hits {W s : Nat} (hW : 5 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: bs)) :
    (runStep4 W (warm4 W) bs).testBit
      (keyW W (encOddW W (drv altCol R (2 * (s + bs.length) + 1)))) = true := by
  let sp := s - 1
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega] at hstep
  have hb0 : (encOddW W (drv altCol R (2 * s + 1))).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R (2 * s + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep] at hb0
  obtain ⟨hdiv8, hk_lt⟩ := oddDstepW_bit0_true_div8 (by omega) (encOddW_lt W _) hb0
  have hltW : (encOddW W (drv altCol R (2 * sp + 1)) / 8) <<< 3 < 2 ^ W := by
    rw [← hdiv8]; exact encOddW_lt W _
  rw [hdiv8] at hstep
  have hwarm := warm4Loop_hits W (by omega) (1 <<< (W - 3))
    (encOddW W (drv altCol R (2 * sp + 1)) / 8) 0
    (drv altCol R (2 * sp + 1) (W + 1)) (drv altCol R (2 * sp + 1) (W + 2)) hk_lt hltW
  rw [← hstep] at hwarm
  exact runStep4_hits W hW R bs s _ hwarm (fun i hi => by
    simpa [show s + (i + 1) = s + 1 + i by omega] using hr (i + 1) (by simp; omega))

private theorem gap2_mod16_check :
    (List.range 16).all (fun k4 =>
      let u := k4 <<< 3
      let v5 := oddDstepW 5 (u % 32) (u.testBit 5) (u.testBit 6)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      !Nat.beq v3 0 || Nat.beq k4 4 || Nat.beq k4 8 || Nat.beq k4 12) = true := by
  decide +kernel

private theorem warm4G2_runStep4_hits {W s : Nat} (hW : 7 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: false :: true :: bs)) :
    (runStep4 W (warm4G2 W) (false :: true :: bs)).testBit
      (keyW W (encOddW W (drv altCol R (2 * (s + (false :: true :: bs).length) + 1)))) = true := by
  let sp := s - 1
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega] at hstep
  have hb0 : (encOddW W (drv altCol R (2 * s + 1))).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R (2 * s + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep] at hb0
  obtain ⟨hdiv8, hk_lt⟩ := oddDstepW_bit0_true_div8 (by omega) (encOddW_lt W _) hb0
  -- Also `u R (s + 2) = true`, so `encOddW 3 (drv altCol R (2 * s + 3)) = 0`.
  have hb2 : (encOddW W (drv altCol R (2 * (s + 2) + 1))).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R (2 * (s + 2) + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 2 (by simp))
  have hstep2 := encOddW_drv_step2 W R (2 * (s + 1) + 1) (by omega)
  rw [show 2 * (s + 1) + 1 + 2 = 2 * (s + 2) + 1 by omega] at hstep2
  rw [hstep2, oddDstepW_bit0_iff (by omega), decide_eq_true_eq] at hb2
  have hv3_zero : encOddW 3 (drv altCol R (2 * (s + 1) + 1)) = 0 := by
    rw [← encOddW_mod_eq (show 3 ≤ W by omega)]; exact hb2
  -- Trace `encOddW 7` -> `encOddW 5` -> `encOddW 3` using `encOddW_drv_step2`.
  let k := encOddW W (drv altCol R (2 * sp + 1)) / 8
  let q := k / 16
  let r := k % 16
  have hr_lt : r < 16 := Nat.mod_lt k (by decide)
  have hu7 : encOddW 7 (drv altCol R (2 * sp + 1)) = r <<< 3 := by
    rw [← encOddW_mod_eq (show 7 ≤ W by omega), hdiv8, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show (k * 8) % 128 = (k % 16) * 8
    omega
  have hv5 : encOddW 5 (drv altCol R (2 * s + 1)) =
      oddDstepW 5 ((r <<< 3) % 32) ((r <<< 3).testBit 5) ((r <<< 3).testBit 6) := by
    have hs5 := encOddW_drv_step2 5 R (2 * sp + 1) (by omega)
    rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega] at hs5
    rw [hs5, ← encOddW_mod_eq (show 5 ≤ 7 by decide), hu7]
    have ht5 : (r <<< 3).testBit 5 = drv altCol R (2 * sp + 1) 6 := by
      rw [← hu7, testBit_encOddW]; simp
    have ht6 : (r <<< 3).testBit 6 = drv altCol R (2 * sp + 1) 7 := by
      rw [← hu7, testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 5) rfl) ht5.symm) ht6.symm
  have hv3 : encOddW 3 (drv altCol R (2 * (s + 1) + 1)) =
      oddDstepW 3 (encOddW 5 (drv altCol R (2 * s + 1)) % 8)
        ((encOddW 5 (drv altCol R (2 * s + 1))).testBit 3)
        ((encOddW 5 (drv altCol R (2 * s + 1))).testBit 4) := by
    have hs3 := encOddW_drv_step2 3 R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at hs3
    rw [hs3, ← encOddW_mod_eq (show 3 ≤ 5 by decide)]
    have ht3 : (encOddW 5 (drv altCol R (2 * s + 1))).testBit 3 = drv altCol R (2 * s + 1) 4 := by
      rw [testBit_encOddW]; simp
    have ht4 : (encOddW 5 (drv altCol R (2 * s + 1))).testBit 4 = drv altCol R (2 * s + 1) 5 := by
      rw [testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 3) rfl) ht3.symm) ht4.symm
  rw [hv5] at hv3
  have hr_mem : r = 4 ∨ r = 8 ∨ r = 12 := by
    have hm := List.all_eq_true.mp gap2_mod16_check r (List.mem_range.mpr hr_lt)
    dsimp only at hm
    rw [← hv3, hv3_zero] at hm
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at hm
    rcases hm with (h4 | h8) | h12
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr h12)
  have hq_lt : q < 1 <<< (W - 7) := by
    rw [shift1_eq_pow] at hk_lt ⊢
    have hp : 2 ^ (W - 3) = 16 * 2 ^ (W - 7) := by
      calc 2 ^ (W - 3) = 2 ^ ((W - 7) + 4) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 7) * 16 := by rw [Nat.pow_add]
      _ = 16 * 2 ^ (W - 7) := Nat.mul_comm _ _
    omega
  have hk_eq : encOddW W (drv altCol R (2 * sp + 1)) / 8 = (q <<< 4) + r := by
    rw [Nat.shiftLeft_eq]
    show k = (k / 16) * 16 + k % 16
    omega
  have hltW : (((q <<< 4) + r) <<< 3) < 2 ^ W := by
    rw [← hk_eq, ← hdiv8]; exact encOddW_lt W _
  rw [hdiv8, hk_eq] at hstep
  have hwarm := warm4LoopG2_hits W (by omega) (1 <<< (W - 7)) q r 0
    (drv altCol R (2 * sp + 1) (W + 1)) (drv altCol R (2 * sp + 1) (W + 2)) hq_lt hr_mem hltW
  rw [← hstep] at hwarm
  exact runStep4_hits W (by omega) R (false :: true :: bs) s _ hwarm (fun i hi => by
    simpa [show s + (i + 1) = s + 1 + i by omega] using hr (i + 1) (by simp at hi ⊢; omega))

private theorem gap4_mod16_check :
    (List.range 256).all (fun k8 =>
      let u := k8 <<< 3
      let v9 := oddDstepW 9 (u % 512) (u.testBit 9) (u.testBit 10)
      let v7 := oddDstepW 7 (v9 % 128) (v9.testBit 7) (v9.testBit 8)
      let v5 := oddDstepW 5 (v7 % 32) (v7.testBit 5) (v7.testBit 6)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      let r := k8 % 16
      !( !Nat.beq (v7 % 8) 0 && !Nat.beq (v5 % 8) 0 && Nat.beq v3 0 ) ||
        Nat.beq r 0 || Nat.beq r 2 || Nat.beq r 6 || Nat.beq r 10 || Nat.beq r 14) = true := by
  decide +kernel

private theorem warm4G4_init_hits {W s : Nat} (hW : 11 ≤ W) (hs : 1 ≤ s) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) s (true :: false :: false :: false :: true :: bs)) :
    (warm4G4 W).testBit (keyW W (encOddW W (drv altCol R (2 * s + 1)))) = true := by
  let sp := s - 1
  have hstep := encOddW_drv_step2 W R (2 * sp + 1) (by omega)
  rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega] at hstep
  have hb0 : (encOddW W (drv altCol R (2 * s + 1))).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R (2 * s + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep] at hb0
  obtain ⟨hdiv8, hk_lt⟩ := oddDstepW_bit0_true_div8 (by omega) (encOddW_lt W _) hb0
  -- Read `u R (s + 2) = false`, `u R (s + 3) = false`, `u R (s + 4) = true`.
  have hb2 : encOddW 7 (drv altCol R (2 * (s + 1) + 1)) % 8 ≠ 0 := by
    have he := testBit_encOddW W (drv altCol R (2 * (s + 2) + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    have hu : (encOddW W (drv altCol R (2 * (s + 2) + 1))).testBit 0 = false := he.trans (hr 2 (by simp))
    have hs2 := encOddW_drv_step2 W R (2 * (s + 1) + 1) (by omega)
    rw [show 2 * (s + 1) + 1 + 2 = 2 * (s + 2) + 1 by omega] at hs2
    rw [hs2, oddDstepW_bit0_iff (by omega), decide_eq_false_iff_not] at hu
    intro h0; apply hu
    rw [← encOddW_mod_eq (show 7 ≤ W by omega)] at h0
    have := Nat.mod_mod_of_dvd (encOddW W (drv altCol R (2 * (s + 1) + 1))) (by decide : 8 ∣ 2 ^ 7)
    omega
  have hb3 : encOddW 5 (drv altCol R (2 * (s + 2) + 1)) % 8 ≠ 0 := by
    have he := testBit_encOddW W (drv altCol R (2 * (s + 3) + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    have hu : (encOddW W (drv altCol R (2 * (s + 3) + 1))).testBit 0 = false := he.trans (hr 3 (by simp))
    have hs3 := encOddW_drv_step2 W R (2 * (s + 2) + 1) (by omega)
    rw [show 2 * (s + 2) + 1 + 2 = 2 * (s + 3) + 1 by omega] at hs3
    rw [hs3, oddDstepW_bit0_iff (by omega), decide_eq_false_iff_not] at hu
    intro h0; apply hu
    rw [← encOddW_mod_eq (show 5 ≤ W by omega)] at h0
    have := Nat.mod_mod_of_dvd (encOddW W (drv altCol R (2 * (s + 2) + 1))) (by decide : 8 ∣ 2 ^ 5)
    omega
  have hv3_zero : encOddW 3 (drv altCol R (2 * (s + 3) + 1)) = 0 := by
    have he := testBit_encOddW W (drv altCol R (2 * (s + 4) + 1)) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    have hu : (encOddW W (drv altCol R (2 * (s + 4) + 1))).testBit 0 = true := he.trans (hr 4 (by simp))
    have hs4 := encOddW_drv_step2 W R (2 * (s + 3) + 1) (by omega)
    rw [show 2 * (s + 3) + 1 + 2 = 2 * (s + 4) + 1 by omega] at hs4
    rw [hs4, oddDstepW_bit0_iff (by omega), decide_eq_true_eq] at hu
    rw [← encOddW_mod_eq (show 3 ≤ W by omega)]; exact hu
  let k := encOddW W (drv altCol R (2 * sp + 1)) / 8
  let k8 := k % 256
  let q := k / 16
  let r := k % 16
  have hk8_lt : k8 < 256 := Nat.mod_lt k (by decide)
  have hu11 : encOddW 11 (drv altCol R (2 * sp + 1)) = k8 <<< 3 := by
    rw [← encOddW_mod_eq (show 11 ≤ W by omega), hdiv8, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show (k * 8) % 2048 = (k % 256) * 8
    omega
  have hv9 : encOddW 9 (drv altCol R (2 * s + 1)) =
      oddDstepW 9 ((k8 <<< 3) % 512) ((k8 <<< 3).testBit 9) ((k8 <<< 3).testBit 10) := by
    have hs9 := encOddW_drv_step2 9 R (2 * sp + 1) (by omega)
    rw [show 2 * sp + 1 + 2 = 2 * s + 1 by omega] at hs9
    rw [hs9, ← encOddW_mod_eq (show 9 ≤ 11 by decide), hu11]
    have ht9 : (k8 <<< 3).testBit 9 = drv altCol R (2 * sp + 1) 10 := by rw [← hu11, testBit_encOddW]; simp
    have ht10 : (k8 <<< 3).testBit 10 = drv altCol R (2 * sp + 1) 11 := by rw [← hu11, testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 9) rfl) ht9.symm) ht10.symm
  have hv7 : encOddW 7 (drv altCol R (2 * (s + 1) + 1)) =
      oddDstepW 7 (encOddW 9 (drv altCol R (2 * s + 1)) % 128)
        ((encOddW 9 (drv altCol R (2 * s + 1))).testBit 7)
        ((encOddW 9 (drv altCol R (2 * s + 1))).testBit 8) := by
    have hs7 := encOddW_drv_step2 7 R (2 * s + 1) (by omega)
    rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] at hs7
    rw [hs7, ← encOddW_mod_eq (show 7 ≤ 9 by decide)]
    have ht7 : (encOddW 9 (drv altCol R (2 * s + 1))).testBit 7 = drv altCol R (2 * s + 1) 8 := by rw [testBit_encOddW]; simp
    have ht8 : (encOddW 9 (drv altCol R (2 * s + 1))).testBit 8 = drv altCol R (2 * s + 1) 9 := by rw [testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 7) rfl) ht7.symm) ht8.symm
  have hv5 : encOddW 5 (drv altCol R (2 * (s + 2) + 1)) =
      oddDstepW 5 (encOddW 7 (drv altCol R (2 * (s + 1) + 1)) % 32)
        ((encOddW 7 (drv altCol R (2 * (s + 1) + 1))).testBit 5)
        ((encOddW 7 (drv altCol R (2 * (s + 1) + 1))).testBit 6) := by
    have hs5 := encOddW_drv_step2 5 R (2 * (s + 1) + 1) (by omega)
    rw [show 2 * (s + 1) + 1 + 2 = 2 * (s + 2) + 1 by omega] at hs5
    rw [hs5, ← encOddW_mod_eq (show 5 ≤ 7 by decide)]
    have ht5 : (encOddW 7 (drv altCol R (2 * (s + 1) + 1))).testBit 5 = drv altCol R (2 * (s + 1) + 1) 6 := by rw [testBit_encOddW]; simp
    have ht6 : (encOddW 7 (drv altCol R (2 * (s + 1) + 1))).testBit 6 = drv altCol R (2 * (s + 1) + 1) 7 := by rw [testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 5) rfl) ht5.symm) ht6.symm
  have hv3 : encOddW 3 (drv altCol R (2 * (s + 3) + 1)) =
      oddDstepW 3 (encOddW 5 (drv altCol R (2 * (s + 2) + 1)) % 8)
        ((encOddW 5 (drv altCol R (2 * (s + 2) + 1))).testBit 3)
        ((encOddW 5 (drv altCol R (2 * (s + 2) + 1))).testBit 4) := by
    have hs3 := encOddW_drv_step2 3 R (2 * (s + 2) + 1) (by omega)
    rw [show 2 * (s + 2) + 1 + 2 = 2 * (s + 3) + 1 by omega] at hs3
    rw [hs3, ← encOddW_mod_eq (show 3 ≤ 5 by decide)]
    have ht3 : (encOddW 5 (drv altCol R (2 * (s + 2) + 1))).testBit 3 = drv altCol R (2 * (s + 2) + 1) 4 := by rw [testBit_encOddW]; simp
    have ht4 : (encOddW 5 (drv altCol R (2 * (s + 2) + 1))).testBit 4 = drv altCol R (2 * (s + 2) + 1) 5 := by rw [testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 3) rfl) ht3.symm) ht4.symm
  have hr_mem : r = 0 ∨ r = 2 ∨ r = 6 ∨ r = 10 ∨ r = 14 := by
    have hm := List.all_eq_true.mp gap4_mod16_check k8 (List.mem_range.mpr hk8_lt)
    dsimp only at hm
    rw [← hv9, ← hv7, ← hv5, ← hv3, hv3_zero] at hm
    have hb2f : Nat.beq (encOddW 7 (drv altCol R (2 * (s + 1) + 1)) % 8) 0 = false := by
      cases h : Nat.beq (encOddW 7 (drv altCol R (2 * (s + 1) + 1)) % 8) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hb2
    have hb3f : Nat.beq (encOddW 5 (drv altCol R (2 * (s + 2) + 1)) % 8) 0 = false := by
      cases h : Nat.beq (encOddW 5 (drv altCol R (2 * (s + 2) + 1)) % 8) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hb3
    rw [hb2f, hb3f] at hm
    simp only [Bool.not_false, Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Nat.beq_eq] at hm
    have hr_eq : k8 % 16 = r := by dsimp only [k8, r]; omega
    rw [hr_eq] at hm
    rcases hm with (((h0 | h2) | h6) | h10) | h14
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h6))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h10)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h14)))
  have hq_lt : q < 1 <<< (W - 7) := by
    rw [shift1_eq_pow] at hk_lt ⊢
    have hp : 2 ^ (W - 3) = 16 * 2 ^ (W - 7) := by
      calc 2 ^ (W - 3) = 2 ^ ((W - 7) + 4) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 7) * 16 := by rw [Nat.pow_add]
      _ = 16 * 2 ^ (W - 7) := Nat.mul_comm _ _
    omega
  have hk_eq : encOddW W (drv altCol R (2 * sp + 1)) / 8 = (q <<< 4) + r := by
    rw [Nat.shiftLeft_eq]
    show k = (k / 16) * 16 + k % 16
    omega
  have hltW : (((q <<< 4) + r) <<< 3) < 2 ^ W := by
    rw [← hk_eq, ← hdiv8]; exact encOddW_lt W _
  rw [hdiv8, hk_eq] at hstep
  have hwarm := warm4LoopG4_hits W (by omega) (1 <<< (W - 7)) q r 0
    (drv altCol R (2 * sp + 1) (W + 1)) (drv altCol R (2 * sp + 1) (W + 2)) hq_lt hr_mem hltW
  rw [← hstep] at hwarm
  exact hwarm

private theorem codesKeyMask_mem_lt (W : Nat) : ∀ (cs : List Nat) (acc u : Nat),
    3 ≤ W → u < 2 ^ W → (∀ c ∈ cs, c < 2 ^ W) →
    (codesKeyMask W cs acc).testBit (keyW W u) = true → acc.testBit (keyW W u) = true ∨ u ∈ cs
  | [], _, _, _, _, _, h => Or.inl h
  | c :: cs, acc, u, hW, hu, hlt, h => by
    have hc_lt : c < 2 ^ W := hlt c (List.mem_cons.mpr (Or.inl rfl))
    have hcs_lt : ∀ x ∈ cs, x < 2 ^ W := fun x hx => hlt x (List.mem_cons.mpr (Or.inr hx))
    rcases codesKeyMask_mem_lt W cs _ u hW hu hcs_lt h with hor | hmem
    · rw [testBit_nat_lor, Bool.or_eq_true] at hor
      rcases hor with ha | hc
      · exact Or.inl ha
      · rw [shift1_eq_pow, Nat.testBit_two_pow] at hc
        have hkeq : keyW W c = keyW W u := of_decide_eq_true hc
        have hce : c = u := by
          rw [← keyW_decode hW hc_lt, hkeq, keyW_decode hW hu]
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

private theorem initZero4LoopG2_hits (W : Nat) :
    ∀ N q r acc, q < N → (r = 4 ∨ r = 8 ∨ r = 12) →
      (initZero4LoopG2 W (1 <<< (W - 2)) N acc).testBit
        (keyW W (oddFromInitW W (((q <<< 4) + r) <<< 2))) = true
  | 0, _, _, _, hlt, _ => by omega
  | n + 1, q, r, acc, hlt, hr => by
    have mono : ∀ m y a, a.testBit y = true →
        (initZero4LoopG2 W (1 <<< (W - 2)) m a).testBit y = true := by
      intro m; induction m with
      | zero => intros _ _ h; exact h
      | succ m ih => intro y a h; exact ih y _ (testBit_ins_mono (testBit_ins_mono (testBit_ins_mono h)))
    dsimp only [initZero4LoopG2]
    by_cases heq : q = n
    · subst heq
      rcases hr with rfl | rfl | rfl
      · exact mono q _ _ (testBit_ins_mono (testBit_ins_mono (testBit_ins_self _ _)))
      · exact mono q _ _ (testBit_ins_mono (testBit_ins_self _ _))
      · exact mono q _ _ (testBit_ins_self _ _)
    · exact initZero4LoopG2_hits W n q r _ (by omega) hr

private theorem gap2_zero_mod16_check :
    (List.range 16).all (fun k4 =>
      let v5 := oddFromInitW 5 (k4 <<< 2)
      let v3 := oddDstepW 3 (v5 % 8) (v5.testBit 3) (v5.testBit 4)
      !( !Nat.beq (v5 % 8) 0 && Nat.beq v3 0 ) ||
        Nat.beq k4 4 || Nat.beq k4 8 || Nat.beq k4 12) = true := by
  decide +kernel

private theorem initZero4G2_runStep4_hits {W : Nat} (hW : 5 ≤ W) (R : Nat → Bool)
    (bs : List Bool) (hr : Reads (u R) 0 (true :: false :: true :: bs)) :
    (runStep4 W (initZero4G2 W) (false :: true :: bs)).testBit
      (keyW W (encOddW W (drv altCol R (2 * (false :: true :: bs).length + 1)))) = true := by
  have hu0_lt : encOddW (W + 1) (drv altCol R 0) < 2 ^ (W + 1) := encOddW_lt (W + 1) _
  have hstep1 := encOddW_drv_one W R
  have hb0 : (encOddW W (drv altCol R 1)).testBit 0 = true := by
    have he := testBit_encOddW W (drv altCol R 1) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    exact he.trans (hr 0 (by simp))
  rw [hstep1, oddFromInitW_bit0_iff (by omega), decide_eq_true_eq] at hb0
  let k := encOddW (W + 1) (drv altCol R 0) / 4
  let q := k / 16
  let r := k % 16
  have hr_lt : r < 16 := Nat.mod_lt k (by decide)
  have hdiv4 : encOddW (W + 1) (drv altCol R 0) = k <<< 2 := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl]; omega
  have hu6 : encOddW 6 (drv altCol R 0) = r <<< 2 := by
    rw [← encOddW_mod_eq (show 6 ≤ W + 1 by omega), hdiv4, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    show (k * 4) % 64 = (k % 16) * 4
    omega
  have hv5 : encOddW 5 (drv altCol R 1) = oddFromInitW 5 (r <<< 2) := by
    rw [encOddW_drv_one 5 R, hu6]
  have hb1 : encOddW 5 (drv altCol R 1) % 8 ≠ 0 := by
    have he := testBit_encOddW W (drv altCol R 3) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    have hu : (encOddW W (drv altCol R 3)).testBit 0 = false := he.trans (hr 1 (by simp))
    have hs1 := encOddW_drv_step2 W R 1 (by omega)
    rw [hs1, oddDstepW_bit0_iff (by omega), decide_eq_false_iff_not] at hu
    intro h0; apply hu
    rw [← encOddW_mod_eq (show 5 ≤ W by omega)] at h0
    have := Nat.mod_mod_of_dvd (encOddW W (drv altCol R 1)) (by decide : 8 ∣ 2 ^ 5)
    omega
  have hv3_zero : encOddW 3 (drv altCol R 3) = 0 := by
    have he := testBit_encOddW W (drv altCol R 5) 0
    simp only [show 0 < W by omega, decide_true, Bool.true_and] at he
    have hu : (encOddW W (drv altCol R 5)).testBit 0 = true := he.trans (hr 2 (by simp))
    have hs2 := encOddW_drv_step2 W R 3 (by omega)
    rw [hs2, oddDstepW_bit0_iff (by omega), decide_eq_true_eq] at hu
    rw [← encOddW_mod_eq (show 3 ≤ W by omega)]; exact hu
  have hv3 : encOddW 3 (drv altCol R 3) =
      oddDstepW 3 (encOddW 5 (drv altCol R 1) % 8)
        ((encOddW 5 (drv altCol R 1)).testBit 3)
        ((encOddW 5 (drv altCol R 1)).testBit 4) := by
    have hs3 := encOddW_drv_step2 3 R 1 (by decide)
    rw [hs3, ← encOddW_mod_eq (show 3 ≤ 5 by decide)]
    have ht3 : (encOddW 5 (drv altCol R 1)).testBit 3 = drv altCol R 1 4 := by rw [testBit_encOddW]; simp
    have ht4 : (encOddW 5 (drv altCol R 1)).testBit 4 = drv altCol R 1 5 := by rw [testBit_encOddW]; simp
    exact congr (congr (congrArg (oddDstepW 3) rfl) ht3.symm) ht4.symm
  have hr_mem : r = 4 ∨ r = 8 ∨ r = 12 := by
    have hm := List.all_eq_true.mp gap2_zero_mod16_check r (List.mem_range.mpr hr_lt)
    dsimp only at hm
    rw [← hv5, ← hv3, hv3_zero] at hm
    have hnb : Nat.beq (encOddW 5 (drv altCol R 1) % 8) 0 = false := by
      cases h : Nat.beq (encOddW 5 (drv altCol R 1) % 8) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp h) hb1
    rw [hnb] at hm
    simp only [Bool.not_false, Nat.beq_refl, Bool.and_true, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, Nat.beq_eq] at hm
    rcases hm with (h4 | h8) | h12
    · exact Or.inl h4
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr h12)
  have hq_lt : q < 1 <<< (W - 5) := by
    rw [shift1_eq_pow]
    have hp : 2 ^ (W + 1) = 64 * 2 ^ (W - 5) := by
      calc 2 ^ (W + 1) = 2 ^ ((W - 5) + 6) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 5) * 64 := by rw [Nat.pow_add]
      _ = 64 * 2 ^ (W - 5) := Nat.mul_comm _ _
    omega
  have hk_eq : k = (q <<< 4) + r := by
    rw [Nat.shiftLeft_eq]
    show k = (k / 16) * 16 + k % 16
    omega
  rw [hdiv4, hk_eq] at hstep1
  have hinit := initZero4LoopG2_hits W (1 <<< (W - 5)) q r 0 hq_lt hr_mem
  rw [← hstep1] at hinit
  have h := runStep4_hits W hW R (false :: true :: bs) 0 _ hinit (fun i hi => by
    simpa [show 0 + 1 + i = i + 1 by omega] using hr (i + 1) (by simp at hi ⊢; omega))
  unfold initZero4G2
  simpa using h

private theorem widen1Loop_mono (p1 : Nat) :
    ∀ ms base S acc y, acc.testBit y = true → (widen1Loop p1 ms base S acc).testBit y = true
  | [], base, S, acc, y, hy => by
    dsimp only [widen1Loop]
    let m0 := (if Nat.beq (Nat.land S 1) 0 then 0 else 5) +
              (if Nat.beq (Nat.land S 4) 0 then 0 else 10)
    let a1 := if Nat.beq m0 0 then acc else Nat.lor acc (m0 <<< (base <<< 2))
    have h1 : a1.testBit y = true := by
      dsimp only [a1]; cases Nat.beq m0 0 <;> simp [hy]
    let m1 := (if Nat.beq (Nat.land S 2) 0 then 0 else 5) +
              (if Nat.beq (Nat.land S 8) 0 then 0 else 10)
    change (if Nat.beq m1 0 then a1 else Nat.lor a1 (m1 <<< ((base + p1) <<< 2))).testBit y = true
    cases Nat.beq m1 0 <;> simp [h1]
  | (half, bits, m) :: ms, base, S, acc, y, hy => by
    dsimp only [widen1Loop]
    have h1 : (if Nat.beq (Nat.land S m) 0 then acc else widen1Loop p1 ms base (Nat.land S m) acc).testBit y = true := by
      cases Nat.beq (Nat.land S m) 0
      · exact widen1Loop_mono p1 ms base (Nat.land S m) acc y hy
      · exact hy
    cases Nat.beq (S >>> bits) 0
    · exact widen1Loop_mono p1 ms (base + half) (S >>> bits) _ y h1
    · exact h1

private theorem widen1Loop_hits_aux (W : Nat) (hW : 3 ≤ W) {v : Nat} (hv : v < 2 ^ (W + 1)) :
    ∀ d base y S acc, y < 4 * 2 ^ d → base * 4 + y = keyW W (v % 2 ^ W) → S.testBit y = true →
      (widen1Loop (1 <<< (W - 2)) (halfMaskTriples4 d) base S acc).testBit (keyW (W + 1) v) = true
  | 0, base, y, S, acc, hy_lt, hsum, hbit => by
    dsimp only [halfMaskTriples4, widen1Loop]
    let u := v % 2 ^ W
    have hu_lt : u < 2 ^ W := Nat.mod_lt v (Nat.two_pow_pos W)
    have hkey_eq : keyW W u = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by
      unfold keyW; rw [shift1_eq_pow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hsum' : base * 4 + y = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by
      rw [← hkey_eq]; exact hsum
    have hdiv_lt : u / 2 ^ (W - 2) < 4 := by
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hy4 : y < 4 := by simpa using hy_lt
    have hdiv_ge : 0 ≤ u / 2 ^ (W - 2) := Nat.zero_le _
    have hbase_eq : base = u % 2 ^ (W - 2) := by omega
    have hy_eq : y = u / 2 ^ (W - 2) := by omega
    have hu_eq : u = base + y * 2 ^ (W - 2) := by
      rw [hbase_eq, hy_eq, Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod u (2 ^ (W - 2))).symm
    let q := v / 2 ^ W
    have hq_lt : q < 2 := by
      dsimp only [q]
      have hp : 2 ^ (W + 1) = 2 ^ W * 2 := by rw [Nat.pow_succ]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hv_eq : v = u + q * 2 ^ W := by
      dsimp only [u, q]; rw [Nat.mul_comm, Nat.add_comm]; exact (Nat.div_add_mod v (2 ^ W)).symm
    have hpW1 : 2 ^ (W - 1) = 2 ^ (W - 2) * 2 := by
      calc 2 ^ (W - 1) = 2 ^ ((W - 2) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 2) * 2 := by rw [Nat.pow_add]
    have hpW : 2 ^ W = 2 ^ (W - 1) * 2 := by
      calc 2 ^ W = 2 ^ ((W - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 ^ (W - 1) * 2 := by rw [Nat.pow_add]
    have hbase_lt : base < 2 ^ (W - 2) := by rw [hbase_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hkeyW1 : keyW (W + 1) v = ((v % 2 ^ (W - 1)) <<< 2) + (v / 2 ^ (W - 1)) := by
      unfold keyW; rw [show W + 1 - 2 = W - 1 by omega, shift1_eq_pow, Nat.shiftRight_eq_div_pow]
    rw [hkeyW1]
    have hmono_if : ∀ (c : Bool) (m pos a : Nat), a.testBit (((v % 2 ^ (W - 1)) <<< 2) + v / 2 ^ (W - 1)) = true →
        (if c then a else Nat.lor a (m <<< pos)).testBit (((v % 2 ^ (W - 1)) <<< 2) + v / 2 ^ (W - 1)) = true := by
      intro c m pos a ha; cases c <;> simp [ha]
    have hlor_hit : ∀ (pos m a : Nat), m.testBit (v / 2 ^ (W - 1)) = true →
        (Nat.lor a (m <<< (pos <<< 2))).testBit ((pos <<< 2) + v / 2 ^ (W - 1)) = true := by
      intro pos m a hm
      rw [testBit_nat_lor, Nat.testBit_shiftLeft,
          decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left, hm, Bool.or_true]
    have hq2 : q = 0 ∨ q = 1 := by have := Nat.zero_le q; clear hv_eq hsum' hkey_eq; omega
    have hmul2 : q * (2 ^ (W - 1) * 2) = 2 ^ (W - 1) * (2 * q) := by
      rw [Nat.mul_comm (2 ^ (W - 1)) 2, ← Nat.mul_assoc, Nat.mul_comm (q * 2), Nat.mul_comm q 2]
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl
    · have hv_form : v = base + 2 ^ (W - 1) * (2 * q) := by
        rw [hv_eq, hu_eq, hpW, hmul2]; simp
      have hmod : v % 2 ^ (W - 1) = base := by
        rw [hv_form, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : v / 2 ^ (W - 1) = 2 * q := by
        rw [hv_form, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hnz : Nat.beq (Nat.land S 1) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 0) (by rw [testBit_nat_land, hbit]; rfl)
      apply hmono_if
      rw [hnz, hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.land S 4) 0 with
      | true =>
        simp only [↓reduceIte, Nat.add_zero, show Nat.beq 5 0 = false from rfl, Bool.false_eq_true]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show Nat.beq (5 + 10) 0 = false from rfl]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
    · have hv_form : v = (base + 2 ^ (W - 2)) + 2 ^ (W - 1) * (2 * q) := by
        rw [hv_eq, hu_eq, hpW, hmul2]; simp
      have hmod : v % 2 ^ (W - 1) = base + (1 <<< (W - 2)) := by
        rw [hv_form, shift1_eq_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : v / 2 ^ (W - 1) = 2 * q := by
        rw [hv_form, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hnz : Nat.beq (Nat.land S 2) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 1) (by rw [testBit_nat_land, hbit]; rfl)
      rw [hnz, hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.land S 8) 0 with
      | true =>
        simp only [↓reduceIte, Nat.add_zero, show Nat.beq 5 0 = false from rfl, Bool.false_eq_true]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show Nat.beq (5 + 10) 0 = false from rfl]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
    · have hv_form : v = base + 2 ^ (W - 1) * (2 * q + 1) := by
        rw [hv_eq, hu_eq, hpW, hmul2, Nat.mul_add, Nat.mul_one, show 2 * 2 ^ (W - 2) = 2 ^ (W - 1) by omega]
        omega
      have hmod : v % 2 ^ (W - 1) = base := by
        rw [hv_form, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : v / 2 ^ (W - 1) = 2 * q + 1 := by
        rw [hv_form, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hnz : Nat.beq (Nat.land S 4) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 2) (by rw [testBit_nat_land, hbit]; rfl)
      apply hmono_if
      rw [hnz, hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.land S 1) 0 with
      | true =>
        simp only [↓reduceIte, Nat.zero_add, show Nat.beq 10 0 = false from rfl, Bool.false_eq_true]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show Nat.beq (5 + 10) 0 = false from rfl]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
    · have hv_form : v = (base + 2 ^ (W - 2)) + 2 ^ (W - 1) * (2 * q + 1) := by
        rw [hv_eq, hu_eq, hpW, hmul2, Nat.mul_add, Nat.mul_one, show 3 * 2 ^ (W - 2) = 2 ^ (W - 2) + 2 ^ (W - 1) by omega]
        omega
      have hmod : v % 2 ^ (W - 1) = base + (1 <<< (W - 2)) := by
        rw [hv_form, shift1_eq_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : v / 2 ^ (W - 1) = 2 * q + 1 := by
        rw [hv_form, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hnz : Nat.beq (Nat.land S 8) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 3) (by rw [testBit_nat_land, hbit]; rfl)
      rw [hnz, hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq (Nat.land S 2) 0 with
      | true =>
        simp only [↓reduceIte, Nat.zero_add, show Nat.beq 10 0 = false from rfl, Bool.false_eq_true]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, show Nat.beq (5 + 10) 0 = false from rfl]
        apply hlor_hit; rw [hdiv]; rcases hq2 with hq | hq <;> rw [hq] <;> decide
  | d + 1, base, y, S, acc, hy_lt, hsum, hbit => by
    dsimp only [halfMaskTriples4, widen1Loop]
    have hhalf : (1 <<< d) = 2 ^ d := shift1_eq_pow d
    have hbits : ((1 <<< d) <<< 2) = 4 * 2 ^ d := by
      rw [hhalf, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
    by_cases hlt : y < 4 * 2 ^ d
    · have hlo_bit : (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)).testBit y = true := by
        rw [land_pow2_sub1, shift1_eq_pow, Nat.testBit_mod_two_pow, hbits, decide_eq_true hlt, Bool.true_and]
        exact hbit
      have hlo_nz : Nat.beq (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) 0 = false :=
        nat_beq_zero_false_of_testBit hlo_bit
      have h1 : (if Nat.beq (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) 0 then acc else
          widen1Loop (1 <<< (W - 2)) (halfMaskTriples4 d) base
            (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) acc).testBit (keyW (W + 1) v) = true := by
        rw [hlo_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact widen1Loop_hits_aux W hW hv d base y _ acc hlt hsum hlo_bit
      cases Nat.beq (S >>> ((1 <<< d) <<< 2)) 0
      · exact widen1Loop_mono (1 <<< (W - 2)) (halfMaskTriples4 d) _ _ _ _ h1
      · exact h1
    · let y' := y - 4 * 2 ^ d
      have hy'_lt : y' < 4 * 2 ^ d := by rw [Nat.pow_succ'] at hy_lt; omega
      have hhi_bit : (S >>> ((1 <<< d) <<< 2)).testBit y' = true := by
        rw [Nat.testBit_shiftRight, hbits, show 4 * 2 ^ d + y' = y by omega]; exact hbit
      have hhi_nz : Nat.beq (S >>> ((1 <<< d) <<< 2)) 0 = false :=
        nat_beq_zero_false_of_testBit hhi_bit
      rw [hhi_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact widen1Loop_hits_aux W hW hv d (base + (1 <<< d)) y' _ _ hy'_lt (by rw [hhalf]; omega) hhi_bit

private theorem widen1_hits {W S : Nat} {row : Nat → Bool} (hW : 3 ≤ W)
    (hS : S.testBit (keyW W (encOddW W row)) = true) :
    (widen1 W S).testBit (keyW (W + 1) (encOddW (W + 1) row)) = true := by
  unfold widen1
  rw [nat_beq_zero_false_of_testBit hS]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hmod : encOddW (W + 1) row % 2 ^ W = encOddW W row := encOddW_mod_eq (by omega) row
  have hlt4 : keyW W (encOddW W row) < 4 * 2 ^ (W - 2) := by
    have hp : 4 * 2 ^ (W - 2) = 2 ^ W := by
      calc 4 * 2 ^ (W - 2) = 2 ^ (W - 2) * 2 ^ 2 := by rw [Nat.mul_comm]
      _ = 2 ^ ((W - 2) + 2) := (Nat.pow_add 2 _ 2).symm
      _ = 2 ^ W := congrArg (2 ^ ·) (by omega)
    rw [hp]; exact keyW_lt hW (encOddW_lt W row)
  exact widen1Loop_hits_aux W hW (encOddW_lt (W + 1) row) (W - 2) 0
    (keyW W (encOddW W row)) S 0 hlt4 (by rw [Nat.zero_mul, Nat.zero_add, hmod]) hS

private theorem widen2Loop_mono (p1 p2 p3 : Nat) :
    ∀ ms base S acc y, acc.testBit y = true → (widen2Loop p1 p2 p3 ms base S acc).testBit y = true
  | [], base, S, acc, y, hy => by
    dsimp only [widen2Loop]
    let a0 := if Nat.beq (Nat.land S 1) 0 then acc else Nat.lor acc (15 <<< (base <<< 2))
    have h0 : a0.testBit y = true := by
      dsimp only [a0]; cases Nat.beq (Nat.land S 1) 0 <;> simp [hy]
    let a1 := if Nat.beq (Nat.land S 2) 0 then a0 else Nat.lor a0 (15 <<< ((base + p1) <<< 2))
    have h1 : a1.testBit y = true := by
      dsimp only [a1]; cases Nat.beq (Nat.land S 2) 0 <;> simp [h0]
    let a2 := if Nat.beq (Nat.land S 4) 0 then a1 else Nat.lor a1 (15 <<< ((base + p2) <<< 2))
    have h2 : a2.testBit y = true := by
      dsimp only [a2]; cases Nat.beq (Nat.land S 4) 0 <;> simp [h1]
    change (if Nat.beq (Nat.land S 8) 0 then a2 else Nat.lor a2 (15 <<< ((base + p3) <<< 2))).testBit y = true
    cases Nat.beq (Nat.land S 8) 0 <;> simp [h2]
  | (half, bits, m) :: ms, base, S, acc, y, hy => by
    dsimp only [widen2Loop]
    have h1 : (if Nat.beq (Nat.land S m) 0 then acc else widen2Loop p1 p2 p3 ms base (Nat.land S m) acc).testBit y = true := by
      cases Nat.beq (Nat.land S m) 0
      · exact widen2Loop_mono p1 p2 p3 ms base (Nat.land S m) acc y hy
      · exact hy
    cases Nat.beq (S >>> bits) 0
    · exact widen2Loop_mono p1 p2 p3 ms (base + half) (S >>> bits) _ y h1
    · exact h1

private theorem widen2Loop_hits_aux (W : Nat) (hW : 3 ≤ W) {v : Nat} (hv : v < 2 ^ (W + 2)) :
    ∀ d base y S acc, y < 4 * 2 ^ d → base * 4 + y = keyW W (v % 2 ^ W) → S.testBit y = true →
      (widen2Loop (1 <<< (W - 2)) ((1 <<< (W - 2)) <<< 1) ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1))
        (halfMaskTriples4 d) base S acc).testBit (keyW (W + 2) v) = true
  | 0, base, y, S, acc, hy_lt, hsum, hbit => by
    dsimp only [halfMaskTriples4, widen2Loop]
    let u := v % 2 ^ W
    have hu_lt : u < 2 ^ W := Nat.mod_lt v (Nat.two_pow_pos W)
    have hkey_eq : keyW W u = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by
      unfold keyW; rw [shift1_eq_pow, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hsum' : base * 4 + y = (u % 2 ^ (W - 2)) * 4 + u / 2 ^ (W - 2) := by
      rw [← hkey_eq]; exact hsum
    have hdiv_lt : u / 2 ^ (W - 2) < 4 := by
      have hp : 2 ^ W = 2 ^ (W - 2) * 4 := by
        calc 2 ^ W = 2 ^ ((W - 2) + 2) := congrArg (2 ^ ·) (by omega)
        _ = 2 ^ (W - 2) * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hy4 : y < 4 := by simpa using hy_lt
    have hdiv_ge : 0 ≤ u / 2 ^ (W - 2) := Nat.zero_le _
    have hbase_eq : base = u % 2 ^ (W - 2) := by omega
    have hy_eq : y = u / 2 ^ (W - 2) := by omega
    have hu_eq : base + y * 2 ^ (W - 2) = u := by
      rw [hbase_eq, hy_eq, Nat.mul_comm, Nat.add_comm]; exact Nat.div_add_mod u (2 ^ (W - 2))
    have htop_lt : v >>> W < 4 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ (W + 2) = 2 ^ W * 4 := by rw [Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hkeyW2 : keyW (W + 2) v = (u <<< 2) + (v >>> W) := by
      unfold keyW; rw [show W + 2 - 2 = W by omega, shift1_eq_pow]
    rw [hkeyW2]
    have hmono_if : ∀ (c : Bool) (pos a : Nat), a.testBit ((u <<< 2) + (v >>> W)) = true →
        (if c then a else Nat.lor a (15 <<< pos)).testBit ((u <<< 2) + (v >>> W)) = true := by
      intro c pos a ha; cases c <;> simp [ha]
    have hlor15 : ∀ a : Nat, (Nat.lor a (15 <<< (u <<< 2))).testBit ((u <<< 2) + (v >>> W)) = true := by
      intro a
      rw [testBit_nat_lor, Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right _ _),
          Bool.true_and, Nat.add_sub_cancel_left]
      have h4 : ∀ n, n < 4 → (15 : Nat).testBit n = true := by
        intro n hn; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> decide
      rw [h4 _ htop_lt, Bool.or_true]
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) with rfl | rfl | rfl | rfl
    · have hnz : Nat.beq (Nat.land S 1) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 0) (by rw [testBit_nat_land, hbit]; rfl)
      apply hmono_if; apply hmono_if; apply hmono_if
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base = u by omega]; exact hlor15 acc
    · have hnz : Nat.beq (Nat.land S 2) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 1) (by rw [testBit_nat_land, hbit]; rfl)
      apply hmono_if; apply hmono_if
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + (1 <<< (W - 2)) = u by rw [shift1_eq_pow]; omega]; exact hlor15 _
    · have hnz : Nat.beq (Nat.land S 4) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 2) (by rw [testBit_nat_land, hbit]; rfl)
      apply hmono_if
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + ((1 <<< (W - 2)) <<< 1) = u by rw [shiftL1_eq_mul2, shift1_eq_pow]; omega]; exact hlor15 _
    · have hnz : Nat.beq (Nat.land S 8) 0 = false :=
        nat_beq_zero_false_of_testBit (i := 3) (by rw [testBit_nat_land, hbit]; rfl)
      rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show base + ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1)) = u by rw [shiftL1_eq_mul2, shift1_eq_pow]; omega]
      exact hlor15 _
  | d + 1, base, y, S, acc, hy_lt, hsum, hbit => by
    dsimp only [halfMaskTriples4, widen2Loop]
    have hhalf : (1 <<< d) = 2 ^ d := shift1_eq_pow d
    have hbits : ((1 <<< d) <<< 2) = 4 * 2 ^ d := by
      rw [hhalf, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
    by_cases hlt : y < 4 * 2 ^ d
    · have hlo_bit : (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)).testBit y = true := by
        rw [land_pow2_sub1, shift1_eq_pow, Nat.testBit_mod_two_pow, hbits, decide_eq_true hlt, Bool.true_and]
        exact hbit
      have hlo_nz : Nat.beq (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) 0 = false :=
        nat_beq_zero_false_of_testBit hlo_bit
      have h1 : (if Nat.beq (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) 0 then acc else
          widen2Loop (1 <<< (W - 2)) ((1 <<< (W - 2)) <<< 1) ((1 <<< (W - 2)) + ((1 <<< (W - 2)) <<< 1))
            (halfMaskTriples4 d) base (Nat.land S ((1 <<< ((1 <<< d) <<< 2)) - 1)) acc).testBit
          (keyW (W + 2) v) = true := by
        rw [hlo_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact widen2Loop_hits_aux W hW hv d base y _ acc hlt hsum hlo_bit
      cases Nat.beq (S >>> ((1 <<< d) <<< 2)) 0
      · exact widen2Loop_mono _ _ _ (halfMaskTriples4 d) _ _ _ _ h1
      · exact h1
    · let y' := y - 4 * 2 ^ d
      have hy'_lt : y' < 4 * 2 ^ d := by rw [Nat.pow_succ'] at hy_lt; omega
      have hhi_bit : (S >>> ((1 <<< d) <<< 2)).testBit y' = true := by
        rw [Nat.testBit_shiftRight, hbits, show 4 * 2 ^ d + y' = y by omega]; exact hbit
      have hhi_nz : Nat.beq (S >>> ((1 <<< d) <<< 2)) 0 = false :=
        nat_beq_zero_false_of_testBit hhi_bit
      rw [hhi_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact widen2Loop_hits_aux W hW hv d (base + (1 <<< d)) y' _ _ hy'_lt (by rw [hhalf]; omega) hhi_bit

private theorem widen2_hits {W S : Nat} {row : Nat → Bool} (hW : 3 ≤ W)
    (hS : S.testBit (keyW W (encOddW W row)) = true) :
    (widen2 W S).testBit (keyW (W + 2) (encOddW (W + 2) row)) = true := by
  unfold widen2
  rw [nat_beq_zero_false_of_testBit hS]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hmod : encOddW (W + 2) row % 2 ^ W = encOddW W row := encOddW_mod_eq (by omega) row
  have hlt4 : keyW W (encOddW W row) < 4 * 2 ^ (W - 2) := by
    have hp : 4 * 2 ^ (W - 2) = 2 ^ W := by
      calc 4 * 2 ^ (W - 2) = 2 ^ (W - 2) * 2 ^ 2 := by rw [Nat.mul_comm]
      _ = 2 ^ ((W - 2) + 2) := (Nat.pow_add 2 _ 2).symm
      _ = 2 ^ W := congrArg (2 ^ ·) (by omega)
    rw [hp]; exact keyW_lt hW (encOddW_lt W row)
  exact widen2Loop_hits_aux W hW (encOddW_lt (W + 2) row) (W - 2) 0
    (keyW W (encOddW W row)) S 0 hlt4 (by rw [Nat.zero_mul, Nat.zero_add, hmod]) hS

/-! ### Section 2: Thirteen Arbitrary-`R` Local Causal Quintuple & Sextuple Exclusions -/

private theorem chk_W10_all :
    let w0 := runStep4 10 (warm4 10) [false]
    let w3 := runStep4 10 w0 [false, true]
    let w3355 := runStep4 10 w3 ((gapWord [3, 3, 5, 5]).tail.drop 3)
    Nat.beq (runStep4 10 (initZero4G2 10) (gapWord [2, 5, 2, 5, 5]).tail) 0 &&
    Nat.beq (runStep4 10 (warm4G2 10) (gapWord [2, 5, 2, 5, 5]).tail) 0 &&
    Nat.beq (runStep4 10 w3355 ((gapWord [3, 3, 5, 5, 2]).tail.drop 16)) 0 &&
    Nat.beq (runStep4 10 w3 ((gapWord [3, 5, 3, 5, 5, 2]).tail.drop 3)) 0 &&
    Nat.beq (runStep4 10 w3355 ((gapWord [3, 3, 5, 5, 5, 2]).tail.drop 16)) 0 &&
    Nat.beq (runStep4 10 w0 ((gapWord [4, 5, 5, 2, 5, 5]).tail.drop 1)) 0 = true := by
  decide +kernel

private theorem chk_W11_all :
    let z0 := runStep4 11 (initZero4 11) [false]
    let w0 := runStep4 11 (warm4 11) [false]
    Nat.beq (runStep4 11 z0 ((gapWord [5, 5, 5, 2, 4]).tail.drop 1)) 0 &&
    Nat.beq (runStep4 11 z0 ((gapWord [3, 5, 3, 5, 5, 2]).tail.drop 1)) 0 &&
    Nat.beq (runStep4 11 w0 ((gapWord [5, 5, 5, 2, 4]).tail.drop 1)) 0 &&
    Nat.beq (runStep4 11 (warm4G2 11) (gapWord [2, 5, 5, 5, 5, 2]).tail) 0 = true := by
  decide +kernel

private theorem chk_W12_all :
    let z25252 := runStep4 12 (initZero4G2 12) (gapWord [2, 5, 2, 5, 2]).tail
    let w25252 := runStep4 12 (warm4G2 12) (gapWord [2, 5, 2, 5, 2]).tail
    let z552453 := runStep4 12 (widen2 10 (runStep4 10 (initZero4 10) ((gapWord [5, 5, 2, 4, 5, 3]).tail.take 6)))
      ((gapWord [5, 5, 2, 4, 5, 3]).tail.drop 6)
    let w552453 := runStep4 12 (widen2 10 (runStep4 10 (warm4 10) ((gapWord [5, 5, 2, 4, 5, 3]).tail.take 6)))
      ((gapWord [5, 5, 2, 4, 5, 3]).tail.drop 6)
    Nat.beq (runStep4 12 z25252 ((gapWord [2, 5, 2, 5, 2, 2]).tail.drop 16)) 0 &&
    Nat.beq (runStep4 12 z25252 ((gapWord [2, 5, 2, 5, 2, 4]).tail.drop 16)) 0 &&
    Nat.beq z552453 0 &&
    Nat.beq (runStep4 12 w25252 ((gapWord [2, 5, 2, 5, 2, 2]).tail.drop 16)) 0 &&
    Nat.beq (runStep4 12 w25252 ((gapWord [2, 5, 2, 5, 2, 4]).tail.drop 16)) 0 &&
    Nat.beq w552453 0 = true := by
  decide +kernel

private def pref_22455_16 : List Bool := (gapWord [2, 2, 4, 5, 5]).tail.take 16
private def pref_2455_18 : List Bool := (gapWord [2, 4, 5, 5, 3]).tail.take 18
private def pref_45535_20 : List Bool := (gapWord [4, 5, 5, 3, 5]).tail.take 20
private def tail_255553 : List Bool := (gapWord [2, 5, 5, 5, 5, 3]).tail

private theorem chk_W13_252535_25552_255553 :
    let trapM := codesKeyMask 16 trapCodes 0
    let sub (m : Nat) : Bool := Nat.beq (Nat.lor m trapM) trapM
    let z252535 := runStep4 13 (initZero4G2 13) (gapWord [2, 5, 2, 5, 3, 5]).tail
    let m13_g2 := runStep4 13 (warm4G2 13) [false, true]
    let m13_g2_2f := runStep4 13 m13_g2 [false, false]
    let m13_g2_3f := runStep4 13 m13_g2_2f [false]
    let m13_25 := runStep4 13 m13_g2_3f [false, true]
    let w252535 := runStep4 13 m13_25 ((gapWord [2, 5, 2, 5, 3, 5]).tail.drop 7)
    let m13_255 := runStep4 13 m13_25 [false, false, false, false, true]
    let w25552 := runStep4 13 m13_255 ((gapWord [2, 5, 5, 5, 2]).tail.drop 12)
    let m15_2555 := runStep4 15 (widen2 13 m13_255) [false]
    let m16_255553 := runStep4 16 (widen1 15 m15_2555) (tail_255553.drop 13)
    Nat.beq z252535 0 && Nat.beq w252535 0 && Nat.beq w25552 0 && sub m16_255553 = true := by
  decide +kernel

private theorem chk_W15_25533_W16_22455 :
    let trapM := codesKeyMask 16 trapCodes 0
    let sub (m : Nat) : Bool := Nat.beq (Nat.lor m trapM) trapM
    let m13_g2 := runStep4 13 (warm4G2 13) [false, true]
    let m13_22 := runStep4 13 m13_g2 ((pref_22455_16.take 7).drop 2)
    let m15_22 := runStep4 15 (widen2 13 m13_22) ((pref_22455_16.take 14).drop 7)
    let m16_22 := runStep4 16 (widen1 15 m15_22) (pref_22455_16.drop 14)
    let m13_g2_2f := runStep4 13 m13_g2 [false, false]
    let m15_25533 := runStep4 15 (widen2 13 m13_g2_2f) ((gapWord [2, 5, 5, 3, 3]).tail.drop 4)
    Nat.beq m15_25533 0 && sub m16_22 = true := by
  decide +kernel

private theorem chk_W16_2455 :
    let trapM := codesKeyMask 16 trapCodes 0
    let sub (m : Nat) : Bool := Nat.beq (Nat.lor m trapM) trapM
    let m13_g2 := runStep4 13 (warm4G2 13) [false, true]
    let m13_g2_2f := runStep4 13 m13_g2 [false, false]
    let m13_g2_3f := runStep4 13 m13_g2_2f [false]
    let m13_24 := runStep4 13 m13_g2_3f ((pref_2455_18.take 7).drop 5)
    let m15_24 := runStep4 15 (widen2 13 m13_24) ((pref_2455_18.take 12).drop 7)
    let m16_24 := runStep4 16 (widen1 15 m15_24) (pref_2455_18.drop 12)
    sub m16_24 = true := by
  decide +kernel

private theorem chk_W16_45535 :
    let trapM := codesKeyMask 16 trapCodes 0
    let sub (m : Nat) : Bool := Nat.beq (Nat.lor m trapM) trapM
    let m12_45 := runStep4 12 (warm4G4 12) (pref_45535_20.take 2)
    let m14_45 := runStep4 14 (widen2 12 m12_45) ((pref_45535_20.drop 2).take 15)
    let m16_45 := runStep4 16 (widen2 14 m14_45) (pref_45535_20.drop 17)
    sub m16_45 = true := by
  decide +kernel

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

private theorem runStep4_append (W S : Nat) (p q : List Bool) :
    runStep4 W S (p ++ q) = runStep4 W (runStep4 W S p) q := by
  unfold runStep4; rw [List.foldl_append]

private theorem runStep4_zero_of_split {W : Nat} {R : Nat → Bool} {bs p q : List Bool}
    (hW : 5 ≤ W) (hgw : bs = p ++ q)
    (hr : Reads (u R) 0 (true :: bs))
    (h0 : runStep4 W (runStep4 W (initZero4 W) p) q = 0) :
    False := by
  have hh := initZero4_runStep4_hits hW R bs hr
  rw [hgw, runStep4_append, h0] at hh
  simp at hh

private theorem runStep4_zeroG2_of_split {W : Nat} {R : Nat → Bool} {bs p q : List Bool}
    (hW : 5 ≤ W) (hgw : false :: true :: bs = p ++ q)
    (hr : Reads (u R) 0 (true :: false :: true :: bs))
    (h0 : runStep4 W (runStep4 W (initZero4G2 W) p) q = 0) :
    False := by
  have hh := initZero4G2_runStep4_hits hW R bs hr
  rw [hgw, runStep4_append, h0] at hh
  simp at hh

private theorem runStep4_warm_of_split {W s : Nat} {R : Nat → Bool} {bs p q : List Bool}
    (hW : 5 ≤ W) (hs : 1 ≤ s) (hgw : bs = p ++ q)
    (hr : Reads (u R) s (true :: bs))
    (h0 : runStep4 W (runStep4 W (warm4 W) p) q = 0) :
    False := by
  have hh := warm4_runStep4_hits hW hs R bs hr
  rw [hgw, runStep4_append, h0] at hh
  simp at hh

private theorem runStep4_warm_of_split3 {W s : Nat} {R : Nat → Bool} {bs p q r : List Bool}
    (hW : 5 ≤ W) (hs : 1 ≤ s) (hgw : bs = (p ++ q) ++ r)
    (hr : Reads (u R) s (true :: bs))
    (h0 : runStep4 W (runStep4 W (runStep4 W (warm4 W) p) q) r = 0) :
    False := by
  have hh := warm4_runStep4_hits hW hs R bs hr
  rw [hgw, runStep4_append, runStep4_append, h0] at hh
  simp at hh

private theorem runStep4_warm_of_split4 {W s : Nat} {R : Nat → Bool} {bs p q r t : List Bool}
    (hW : 5 ≤ W) (hs : 1 ≤ s) (hgw : bs = ((p ++ q) ++ r) ++ t)
    (hr : Reads (u R) s (true :: bs))
    (h0 : runStep4 W (runStep4 W (runStep4 W (runStep4 W (warm4 W) p) q) r) t = 0) :
    False := by
  have hh := warm4_runStep4_hits hW hs R bs hr
  rw [hgw, runStep4_append, runStep4_append, runStep4_append, h0] at hh
  simp at hh

private theorem runStep4_warmG2_of_split {W s : Nat} {R : Nat → Bool} {bs p q : List Bool}
    (hW : 7 ≤ W) (hs : 1 ≤ s) (hgw : false :: true :: bs = p ++ q)
    (hr : Reads (u R) s (true :: false :: true :: bs))
    (h0 : runStep4 W (runStep4 W (warm4G2 W) p) q = 0) :
    False := by
  have hh := warm4G2_runStep4_hits hW hs R bs hr
  rw [hgw, runStep4_append, h0] at hh
  simp at hh

/-- Universal Exclusion of `(2, 5, 2, 5, 5)` (`not_reads_25255`): for every right half `R`
and every step `s`, `u R` does not read `gapWord [2, 5, 2, 5, 5]` from `s` (width `10`). -/
theorem not_reads_25255 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [2, 5, 2, 5, 5]) := by
  intro hr
  have hc := chk_W10_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [2, 5, 2, 5, 5] = true :: false :: true :: (gapWord [2, 5, 2, 5, 5]).tail.drop 2 := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    have hh := initZero4G2_runStep4_hits (W := 10) (by decide) R _ hr
    have ht : false :: true :: (gapWord [2, 5, 2, 5, 5]).tail.drop 2 = (gapWord [2, 5, 2, 5, 5]).tail := rfl
    rw [ht, hc.1.1.1.1.1] at hh; simp at hh
  | succ _ =>
    have hh := warm4G2_runStep4_hits (W := 10) (by decide) (by omega) R _ hr
    have ht : false :: true :: (gapWord [2, 5, 2, 5, 5]).tail.drop 2 = (gapWord [2, 5, 2, 5, 5]).tail := rfl
    rw [ht, hc.1.1.1.1.2] at hh; simp at hh

/-- Universal Exclusion of `(5, 5, 5, 2, 4)` (`not_reads_55524`): for every right half `R`
and every step `s`, `u R` does not read `gapWord [5, 5, 5, 2, 4]` from `s` (width `11`). -/
theorem not_reads_55524 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [5, 5, 5, 2, 4]) := by
  intro hr
  have hc := chk_W11_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [5, 5, 5, 2, 4] = true :: (gapWord [5, 5, 5, 2, 4]).tail := rfl
  rw [hgw] at hr
  cases s with
  | zero => exact runStep4_zero_of_split (W := 11) (by decide) (p := [false]) (q := (gapWord [5, 5, 5, 2, 4]).tail.drop 1) rfl hr hc.1.1.1
  | succ _ => exact runStep4_warm_of_split (W := 11) (by decide) (by omega) (p := [false]) (q := (gapWord [5, 5, 5, 2, 4]).tail.drop 1) rfl hr hc.1.2

/-- Universal Exclusion of `(3, 3, 5, 5, 2)` for `s ≥ 1` (`not_reads_33552_of_pos`): for
every right half `R` and every `s ≥ 1`, `u R` does not read `gapWord [3, 3, 5, 5, 2]`
from `s` (width `10`). -/
theorem not_reads_33552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 5, 2]) := by
  intro hr
  have hc := chk_W10_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [3, 3, 5, 5, 2] = true :: (gapWord [3, 3, 5, 5, 2]).tail := rfl
  rw [hgw] at hr
  exact runStep4_warm_of_split4 (W := 10) (by decide) hs
    (p := [false]) (q := [false, true]) (r := (gapWord [3, 3, 5, 5]).tail.drop 3)
    (t := (gapWord [3, 3, 5, 5, 2]).tail.drop 16) rfl hr hc.1.1.1.2

/-- Universal Exclusion of `(2, 5, 5, 5, 2)` for `s ≥ 1` (`not_reads_25552_of_pos`): for
every right half `R` and every `s ≥ 1`, `u R` does not read `gapWord [2, 5, 5, 5, 2]`
from `s` (width `13`). -/
theorem not_reads_25552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [2, 5, 5, 5, 2]) := by
  intro hr
  have hc := chk_W13_252535_25552_255553
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [2, 5, 5, 5, 2] = true :: false :: true :: (gapWord [2, 5, 5, 5, 2]).tail.drop 2 := rfl
  rw [hgw] at hr
  have hh := warm4G2_runStep4_hits (W := 13) (by decide) hs R _ hr
  have hsp : false :: true :: (gapWord [2, 5, 5, 5, 2]).tail.drop 2 =
      ((((([false, true] ++ [false, false]) ++ [false]) ++ [false, true]) ++
        [false, false, false, false, true]) ++ (gapWord [2, 5, 5, 5, 2]).tail.drop 12) := rfl
  rw [hsp, runStep4_append, runStep4_append, runStep4_append, runStep4_append, runStep4_append,
      hc.1.2] at hh
  simp at hh

/-- Universal Exclusion of `(2, 5, 5, 3, 3)` for `s ≥ 1` (`not_reads_25533_of_pos`): for
every right half `R` and every `s ≥ 1`, `u R` does not read `gapWord [2, 5, 5, 3, 3]`
from `s` (width `15`). -/
theorem not_reads_25533_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [2, 5, 5, 3, 3]) := by
  intro hr
  have hc := chk_W15_25533_W16_22455
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hpref4 : (gapWord [2, 5, 5, 3, 3]).take 5 = true :: false :: true :: [false, false] := rfl
  have hr4 : Reads (u R) s (true :: false :: true :: [false, false]) := by
    rw [← hpref4]; exact Rule30GateTrapWords.reads_take hr 5
  have h13 := warm4G2_runStep4_hits (W := 13) (by decide) hs R _ hr4
  have hsp4 : ([false, true, false, false] : List Bool) = [false, true] ++ [false, false] := rfl
  have hlen4 : ([false, true, false, false] : List Bool).length = 4 := rfl
  rw [hlen4, hsp4, runStep4_append] at h13
  have h15_start := widen2_hits (W := 13) (by decide) h13
  have hrem := reads_slice (a := 5) (sub := (gapWord [2, 5, 5, 3, 3]).tail.drop 4) hr (by decide)
  have hend := runStep4_hits 15 (by decide) R ((gapWord [2, 5, 5, 3, 3]).tail.drop 4) (s + 4) _ h15_start
    (fun i hi => by simpa [show s + 4 + 1 + i = s + 5 + i by omega] using hrem i hi)
  rw [hc.1] at hend
  simp at hend

/-- Universal Exclusion of `(2, 5, 2, 5, 2, 2)` (`not_reads_252522`): for every right half `R` and every step `s`, `u R` does not read the word
(width `12`). -/
theorem not_reads_252522 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [2, 5, 2, 5, 2, 2]) := by
  intro hr
  have hc := chk_W12_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [2, 5, 2, 5, 2, 2] = true :: false :: true :: (gapWord [2, 5, 2, 5, 2, 2]).tail.drop 2 := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    exact runStep4_zeroG2_of_split (W := 12) (by decide)
      (p := (gapWord [2, 5, 2, 5, 2]).tail) (q := (gapWord [2, 5, 2, 5, 2, 2]).tail.drop 16)
      rfl hr hc.1.1.1.1.1
  | succ _ =>
    exact runStep4_warmG2_of_split (W := 12) (by decide) (by omega)
      (p := (gapWord [2, 5, 2, 5, 2]).tail) (q := (gapWord [2, 5, 2, 5, 2, 2]).tail.drop 16)
      rfl hr hc.1.1.2

/-- Universal Exclusion of `(2, 5, 2, 5, 2, 4)` (`not_reads_252524`): for every right half `R` and every step `s`, `u R` does not read the word
(width `12`). -/
theorem not_reads_252524 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [2, 5, 2, 5, 2, 4]) := by
  intro hr
  have hc := chk_W12_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [2, 5, 2, 5, 2, 4] = true :: false :: true :: (gapWord [2, 5, 2, 5, 2, 4]).tail.drop 2 := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    exact runStep4_zeroG2_of_split (W := 12) (by decide)
      (p := (gapWord [2, 5, 2, 5, 2]).tail) (q := (gapWord [2, 5, 2, 5, 2, 4]).tail.drop 16)
      rfl hr hc.1.1.1.1.2
  | succ _ =>
    exact runStep4_warmG2_of_split (W := 12) (by decide) (by omega)
      (p := (gapWord [2, 5, 2, 5, 2]).tail) (q := (gapWord [2, 5, 2, 5, 2, 4]).tail.drop 16)
      rfl hr hc.1.2

/-- Universal Exclusion of `(2, 5, 2, 5, 3, 5)` (`not_reads_252535`): for every right half `R` and every step `s`, `u R` does not read the word
(width `13`). -/
theorem not_reads_252535 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [2, 5, 2, 5, 3, 5]) := by
  intro hr
  have hc := chk_W13_252535_25552_255553
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [2, 5, 2, 5, 3, 5] = true :: false :: true :: (gapWord [2, 5, 2, 5, 3, 5]).tail.drop 2 := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    have hh := initZero4G2_runStep4_hits (W := 13) (by decide) R _ hr
    have ht : false :: true :: (gapWord [2, 5, 2, 5, 3, 5]).tail.drop 2 = (gapWord [2, 5, 2, 5, 3, 5]).tail := rfl
    rw [ht, hc.1.1.1] at hh; simp at hh
  | succ _ =>
    have hh := warm4G2_runStep4_hits (W := 13) (by decide) (by omega) R _ hr
    have hsp : false :: true :: (gapWord [2, 5, 2, 5, 3, 5]).tail.drop 2 =
        (((([false, true] ++ [false, false]) ++ [false]) ++ [false, true]) ++
          (gapWord [2, 5, 2, 5, 3, 5]).tail.drop 7) := rfl
    rw [hsp, runStep4_append, runStep4_append, runStep4_append, runStep4_append,
        hc.1.1.2] at hh
    simp at hh

/-- Universal Exclusion of `(3, 5, 3, 5, 5, 2)` (`not_reads_353552`): for every right half `R` and every step `s`, `u R` does not read the word
(width `11` for `s = 0`, width `10` for `s ≥ 1`). -/
theorem not_reads_353552 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [3, 5, 3, 5, 5, 2]) := by
  intro hr
  have hgw : gapWord [3, 5, 3, 5, 5, 2] = true :: (gapWord [3, 5, 3, 5, 5, 2]).tail := rfl
  rw [hgw] at hr
  cases s with
  | zero =>
    have hc := chk_W11_all
    dsimp only at hc
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
    exact runStep4_zero_of_split (W := 11) (by decide) (p := [false]) (q := (gapWord [3, 5, 3, 5, 5, 2]).tail.drop 1) rfl hr hc.1.1.2
  | succ _ =>
    have hc := chk_W10_all
    dsimp only at hc
    simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
    exact runStep4_warm_of_split3 (W := 10) (by decide) (by omega)
      (p := [false]) (q := [false, true]) (r := (gapWord [3, 5, 3, 5, 5, 2]).tail.drop 3) rfl hr hc.1.1.2

/-- Universal Exclusion of `(5, 5, 2, 4, 5, 3)` (`not_reads_552453`): for every right half
`R` and every step `s`, `u R` does not read `gapWord [5, 5, 2, 4, 5, 3]` (width `12`). -/
theorem not_reads_552453 (R : Nat → Bool) (s : Nat) :
    ¬ Reads (u R) s (gapWord [5, 5, 2, 4, 5, 3]) := by
  intro hr
  have hc := chk_W12_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hpref6 : (gapWord [5, 5, 2, 4, 5, 3]).take 7 = true :: (gapWord [5, 5, 2, 4, 5, 3]).tail.take 6 := rfl
  have hr6 : Reads (u R) s (true :: (gapWord [5, 5, 2, 4, 5, 3]).tail.take 6) := by
    rw [← hpref6]; exact Rule30GateTrapWords.reads_take hr 7
  have hlen6 : ((gapWord [5, 5, 2, 4, 5, 3]).tail.take 6).length = 6 := rfl
  have hrem := reads_slice (a := 7) (sub := (gapWord [5, 5, 2, 4, 5, 3]).tail.drop 6) hr (by decide)
  cases s with
  | zero =>
    have h10 := initZero4_runStep4_hits (W := 10) (by decide) R _ hr6
    rw [hlen6] at h10
    have h12_start := widen2_hits (W := 10) (by decide) h10
    have hend := runStep4_hits 12 (by decide) R ((gapWord [5, 5, 2, 4, 5, 3]).tail.drop 6) 6 _ h12_start
      (fun i hi => by simpa [show 6 + 1 + i = 0 + 7 + i by omega] using hrem i hi)
    rw [hc.1.1.1.2] at hend; simp at hend
  | succ n =>
    have h10 := warm4_runStep4_hits (W := 10) (by decide) (by omega) R _ hr6
    rw [hlen6] at h10
    have h12_start := widen2_hits (W := 10) (by decide) h10
    have hend := runStep4_hits 12 (by decide) R ((gapWord [5, 5, 2, 4, 5, 3]).tail.drop 6) (n + 1 + 6) _ h12_start
      (fun i hi => by simpa [show n + 1 + 6 + 1 + i = n + 1 + 7 + i by omega] using hrem i hi)
    rw [hc.2] at hend; simp at hend

/-- Universal Exclusion of `(3, 3, 5, 5, 5, 2)` for `s ≥ 1` (`not_reads_335552_of_pos`): width `10`. -/
theorem not_reads_335552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [3, 3, 5, 5, 5, 2]) := by
  intro hr
  have hc := chk_W10_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [3, 3, 5, 5, 5, 2] = true :: (gapWord [3, 3, 5, 5, 5, 2]).tail := rfl
  rw [hgw] at hr
  exact runStep4_warm_of_split4 (W := 10) (by decide) hs
    (p := [false]) (q := [false, true]) (r := (gapWord [3, 3, 5, 5]).tail.drop 3)
    (t := (gapWord [3, 3, 5, 5, 5, 2]).tail.drop 16) rfl hr hc.1.2

/-- Universal Exclusion of `(4, 5, 5, 2, 5, 5)` for `s ≥ 1` (`not_reads_455255_of_pos`): width `10`. -/
theorem not_reads_455255_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [4, 5, 5, 2, 5, 5]) := by
  intro hr
  have hc := chk_W10_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [4, 5, 5, 2, 5, 5] = true :: (gapWord [4, 5, 5, 2, 5, 5]).tail := rfl
  rw [hgw] at hr
  exact runStep4_warm_of_split (W := 10) (by decide) hs (p := [false]) (q := (gapWord [4, 5, 5, 2, 5, 5]).tail.drop 1) rfl hr hc.2

/-- Universal Exclusion of `(2, 5, 5, 5, 5, 2)` for `s ≥ 1` (`not_reads_255552_of_pos`): width `11`. -/
theorem not_reads_255552_of_pos (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s) :
    ¬ Reads (u R) s (gapWord [2, 5, 5, 5, 5, 2]) := by
  intro hr
  have hc := chk_W11_all
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hgw : gapWord [2, 5, 5, 5, 5, 2] = true :: false :: true :: (gapWord [2, 5, 5, 5, 5, 2]).tail.drop 2 := rfl
  rw [hgw] at hr
  have hh := warm4G2_runStep4_hits (W := 11) (by decide) hs R _ hr
  have ht : false :: true :: (gapWord [2, 5, 5, 5, 5, 2]).tail.drop 2 = (gapWord [2, 5, 5, 5, 5, 2]).tail := rfl
  rw [ht, hc.2] at hh; simp at hh

/-! ### Section 3: Five One-Way `{3, 5}` Gate-Trap Quintuple & Sextuple Bridges at Width `16` -/

private theorem mem_trap_of_keyMask {R : Nat → Bool} {t M : Nat}
    (hbit : M.testBit (keyW 16 (encOddW 16 (drv altCol R t))) = true)
    (hsub : Nat.lor M (codesKeyMask 16 trapCodes 0) = codesKeyMask 16 trapCodes 0) :
    win R t ∈ trap := by
  have hor : (Nat.lor M (codesKeyMask 16 trapCodes 0)).testBit
      (keyW 16 (encOddW 16 (drv altCol R t))) = true := by
    rw [testBit_nat_lor, hbit]; rfl
  rw [hsub] at hor
  have hlt : ∀ c ∈ trapCodes, c < 2 ^ 16 := fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp trapCodes_lt c hc)
  rcases codesKeyMask_mem_lt 16 trapCodes 0 _ (by decide) (encOddW_lt 16 _) hlt hor with h0 | hmem
  · simp at h0
  · rw [← decode_encOddW_16 R t]
    exact List.mem_map_of_mem hmem

/-- One-Way `{3, 5}` Gate-Trap Entry on `(2, 2, 4, 5, 5)` (`reads_22455_enters_trap`): for
every right half `R` and `s ≥ 1`, reading `gapWord [2, 2, 4, 5, 5]` puts
`win R (2 * (s + 16) + 1)` into `Rule30GateTrap.trap`. -/
theorem reads_22455_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 2, 4, 5, 5])) :
    win R (2 * (s + 16) + 1) ∈ trap := by
  have hc := chk_W15_25533_W16_22455
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hpref7 : (gapWord [2, 2, 4, 5, 5]).take 8 =
      true :: false :: true :: (pref_22455_16.take 7).drop 2 := rfl
  have hr7 : Reads (u R) s (true :: false :: true :: (pref_22455_16.take 7).drop 2) := by
    rw [← hpref7]; exact Rule30GateTrapWords.reads_take hr 8
  have h13 := warm4G2_runStep4_hits (W := 13) (by decide) hs R _ hr7
  have hsp7 : false :: true :: (pref_22455_16.take 7).drop 2 =
      [false, true] ++ (pref_22455_16.take 7).drop 2 := rfl
  have hlen7 : (false :: true :: (pref_22455_16.take 7).drop 2).length = 7 := rfl
  rw [hlen7, hsp7, runStep4_append] at h13
  have h15_start := widen2_hits (W := 13) (by decide) h13
  have hrem15 := reads_slice (a := 8) (sub := (pref_22455_16.take 14).drop 7) hr (by decide)
  have h15 := runStep4_hits 15 (by decide) R ((pref_22455_16.take 14).drop 7) (s + 7) _ h15_start
    (fun i hi => by simpa [show s + 7 + 1 + i = s + 8 + i by omega] using hrem15 i hi)
  have hlen15 : ((pref_22455_16.take 14).drop 7).length = 7 := rfl
  rw [hlen15, show s + 7 + 7 = s + 14 by omega] at h15
  have h16_start := widen1_hits (W := 15) (by decide) h15
  have hrem16 := reads_slice (a := 15) (sub := pref_22455_16.drop 14) hr (by decide)
  have hend := runStep4_hits 16 (by decide) R (pref_22455_16.drop 14) (s + 14) _ h16_start
    (fun i hi => by simpa [show s + 14 + 1 + i = s + 15 + i by omega] using hrem16 i hi)
  have hlen_end : (pref_22455_16.drop 14).length = 2 := rfl
  rw [hlen_end, show s + 14 + 2 = s + 16 by omega] at hend
  exact mem_trap_of_keyMask hend hc.2

private theorem reads_2455_enters_trap_aux (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (true :: pref_2455_18)) :
    win R (2 * (s + 18) + 1) ∈ trap := by
  have hc := chk_W16_2455
  dsimp only at hc
  simp only [Nat.beq_eq] at hc
  have hpref7 : (true :: pref_2455_18).take 8 =
      true :: false :: true :: (pref_2455_18.take 7).drop 2 := rfl
  have hr7 : Reads (u R) s (true :: false :: true :: (pref_2455_18.take 7).drop 2) := by
    rw [← hpref7]; exact Rule30GateTrapWords.reads_take hr 8
  have h13 := warm4G2_runStep4_hits (W := 13) (by decide) hs R _ hr7
  have hsp7 : false :: true :: (pref_2455_18.take 7).drop 2 =
      ((([false, true] ++ [false, false]) ++ [false]) ++ (pref_2455_18.take 7).drop 5) := rfl
  have hlen7 : (false :: true :: (pref_2455_18.take 7).drop 2).length = 7 := rfl
  rw [hlen7, hsp7, runStep4_append, runStep4_append, runStep4_append] at h13
  have h15_start := widen2_hits (W := 13) (by decide) h13
  have hrem15 := reads_slice (a := 8) (sub := (pref_2455_18.take 12).drop 7) hr (by decide)
  have h15 := runStep4_hits 15 (by decide) R ((pref_2455_18.take 12).drop 7) (s + 7) _ h15_start
    (fun i hi => by simpa [show s + 7 + 1 + i = s + 8 + i by omega] using hrem15 i hi)
  have hlen15 : ((pref_2455_18.take 12).drop 7).length = 5 := rfl
  rw [hlen15, show s + 7 + 5 = s + 12 by omega] at h15
  have h16_start := widen1_hits (W := 15) (by decide) h15
  have hrem16 := reads_slice (a := 13) (sub := pref_2455_18.drop 12) hr (by decide)
  have hend := runStep4_hits 16 (by decide) R (pref_2455_18.drop 12) (s + 12) _ h16_start
    (fun i hi => by simpa [show s + 12 + 1 + i = s + 13 + i by omega] using hrem16 i hi)
  have hlen_end : (pref_2455_18.drop 12).length = 6 := rfl
  rw [hlen_end, show s + 12 + 6 = s + 18 by omega] at hend
  exact mem_trap_of_keyMask hend hc

/-- One-Way `{3, 5}` Gate-Trap Entry on `(2, 4, 5, 5, 3)` (`reads_24553_enters_trap`): for
every right half `R` and `s ≥ 1`, reading `gapWord [2, 4, 5, 5, 3]` puts
`win R (2 * (s + 18) + 1)` into `Rule30GateTrap.trap`. -/
theorem reads_24553_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 4, 5, 5, 3])) :
    win R (2 * (s + 18) + 1) ∈ trap := by
  have hpref : (gapWord [2, 4, 5, 5, 3]).take 19 = true :: pref_2455_18 := rfl
  exact reads_2455_enters_trap_aux R hs (by rw [← hpref]; exact Rule30GateTrapWords.reads_take hr 19)

/-- One-Way `{3, 5}` Gate-Trap Entry on `(2, 4, 5, 5, 5)` (`reads_24555_enters_trap`): for
every right half `R` and `s ≥ 1`, reading `gapWord [2, 4, 5, 5, 5]` puts
`win R (2 * (s + 18) + 1)` into `Rule30GateTrap.trap`. -/
theorem reads_24555_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 4, 5, 5, 5])) :
    win R (2 * (s + 18) + 1) ∈ trap := by
  have hpref : (gapWord [2, 4, 5, 5, 5]).take 19 = true :: pref_2455_18 := rfl
  exact reads_2455_enters_trap_aux R hs (by rw [← hpref]; exact Rule30GateTrapWords.reads_take hr 19)

/-- One-Way `{3, 5}` Gate-Trap Entry on `(4, 5, 5, 3, 5)` (`reads_45535_enters_trap`): for
every right half `R` and `s ≥ 1`, reading `gapWord [4, 5, 5, 3, 5]` puts
`win R (2 * (s + 20) + 1)` into `Rule30GateTrap.trap`. -/
theorem reads_45535_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [4, 5, 5, 3, 5])) :
    win R (2 * (s + 20) + 1) ∈ trap := by
  have hc := chk_W16_45535
  dsimp only at hc
  simp only [Nat.beq_eq] at hc
  have hpref20 : (gapWord [4, 5, 5, 3, 5]).take 21 =
      true :: false :: false :: false :: true :: pref_45535_20.drop 4 := rfl
  have hr20 : Reads (u R) s (true :: false :: false :: false :: true :: pref_45535_20.drop 4) := by
    rw [← hpref20]; exact Rule30GateTrapWords.reads_take hr 21
  have h12_start := warm4G4_init_hits (W := 12) (by decide) hs R _ hr20
  have hrem2 := reads_slice (a := 1) (sub := pref_45535_20.take 2) hr (by decide)
  have h12 := runStep4_hits 12 (by decide) R (pref_45535_20.take 2) s _ h12_start
    (fun i hi => by simpa [show s + 1 + i = s + 1 + i by omega] using hrem2 i hi)
  have hlen2 : (pref_45535_20.take 2).length = 2 := rfl
  rw [hlen2] at h12
  have h14_start := widen2_hits (W := 12) (by decide) h12
  have hrem15 := reads_slice (a := 3) (sub := (pref_45535_20.drop 2).take 15) hr (by decide)
  have h14 := runStep4_hits 14 (by decide) R ((pref_45535_20.drop 2).take 15) (s + 2) _ h14_start
    (fun i hi => by simpa [show s + 2 + 1 + i = s + 3 + i by omega] using hrem15 i hi)
  have hlen15 : ((pref_45535_20.drop 2).take 15).length = 15 := rfl
  rw [hlen15, show s + 2 + 15 = s + 17 by omega] at h14
  have h16_start := widen2_hits (W := 14) (by decide) h14
  have hrem3 := reads_slice (a := 18) (sub := pref_45535_20.drop 17) hr (by decide)
  have hend := runStep4_hits 16 (by decide) R (pref_45535_20.drop 17) (s + 17) _ h16_start
    (fun i hi => by simpa [show s + 17 + 1 + i = s + 18 + i by omega] using hrem3 i hi)
  have hlen3 : (pref_45535_20.drop 17).length = 3 := rfl
  rw [hlen3, show s + 17 + 3 = s + 20 by omega] at hend
  exact mem_trap_of_keyMask hend hc

/-- One-Way `{3, 5}` Gate-Trap Entry on `(2, 5, 5, 5, 5, 3)` (`reads_255553_enters_trap`): for
every right half `R` and `s ≥ 1`, reading `gapWord [2, 5, 5, 5, 5, 3]` puts
`win R (2 * (s + 25) + 1)` into `Rule30GateTrap.trap`. -/
theorem reads_255553_enters_trap (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 5, 5, 5, 5, 3])) :
    win R (2 * (s + 25) + 1) ∈ trap := by
  have hc := chk_W13_252535_25552_255553
  dsimp only at hc
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at hc
  have hpref12 : (gapWord [2, 5, 5, 5, 5, 3]).take 13 =
      true :: false :: true :: (tail_255553.take 12).drop 2 := rfl
  have hr12 : Reads (u R) s (true :: false :: true :: (tail_255553.take 12).drop 2) := by
    rw [← hpref12]; exact Rule30GateTrapWords.reads_take hr 13
  have h13 := warm4G2_runStep4_hits (W := 13) (by decide) hs R _ hr12
  have hsp12 : false :: true :: (tail_255553.take 12).drop 2 =
      ((((([false, true] ++ [false, false]) ++ [false]) ++ [false, true]) ++
        [false, false, false, false, true])) := rfl
  have hlen12 : (false :: true :: (tail_255553.take 12).drop 2).length = 12 := rfl
  rw [hlen12, hsp12, runStep4_append, runStep4_append, runStep4_append, runStep4_append] at h13
  have h15_start := widen2_hits (W := 13) (by decide) h13
  have hrem15 := reads_slice (a := 13) (sub := [false]) hr (by decide)
  have h15 := runStep4_hits 15 (by decide) R [false] (s + 12) _ h15_start
    (fun i hi => by simpa [show s + 12 + 1 + i = s + 13 + i by omega] using hrem15 i hi)
  have hlen15 : ([false] : List Bool).length = 1 := rfl
  rw [hlen15, show s + 12 + 1 = s + 13 by omega] at h15
  have h16_start := widen1_hits (W := 15) (by decide) h15
  have hrem16 := reads_slice (a := 14) (sub := tail_255553.drop 13) hr (by decide)
  have hend := runStep4_hits 16 (by decide) R (tail_255553.drop 13) (s + 13) _ h16_start
    (fun i hi => by simpa [show s + 13 + 1 + i = s + 14 + i by omega] using hrem16 i hi)
  have hlen_end : (tail_255553.drop 13).length = 12 := rfl
  rw [hlen_end, show s + 13 + 12 = s + 25 by omega] at hend
  exact mem_trap_of_keyMask hend hc.2

/-- Boolean checker verifying that `w` cannot self-overlap at any shift `1 ≤ d < offset`. -/
private def noSelfOverlapBefore (w : List Bool) (offset : Nat) : Bool :=
  (List.range offset).all fun d =>
    decide (d = 0) ||
      (List.range (w.length - d)).any fun i => w.getD i false != w.getD (d + i) false

private theorem not_reads_strict_gt_of_trap {R : Nat → Bool} {w : List Bool} {offset s1 s2 : Nat}
    (_hs1 : 1 ≤ s1) (hlt : s1 < s2)
    (hno : noSelfOverlapBefore w offset = true)
    (htrap : Reads (u R) s1 w → win R (2 * (s1 + offset) + 1) ∈ trap)
    (hforbid : win R (2 * (s1 + offset) + 1) ∈ trap → s1 + offset ≤ s2 → Reads (u R) s2 w → False)
    (h1 : Reads (u R) s1 w) (h2 : Reads (u R) s2 w) : False := by
  by_cases hover : s2 < s1 + offset
  · let d := s2 - s1
    have hd_pos : 1 ≤ d := by omega
    have hd_lt : d < offset := by omega
    have hm := List.all_eq_true.mp hno d (List.mem_range.mpr hd_lt)
    simp only [show d ≠ 0 by omega, decide_false, Bool.false_or] at hm
    obtain ⟨i, hi_mem, hne⟩ := List.any_eq_true.mp hm
    have hi_lt : i < w.length - d := List.mem_range.mp hi_mem
    have h_i : u R (s2 + i) = w.getD i false := h2 i (by omega)
    have h_di : u R (s1 + (d + i)) = w.getD (d + i) false := h1 (d + i) (by omega)
    rw [show s1 + (d + i) = s2 + i by omega, h_i] at h_di
    rw [h_di] at hne
    simp at hne
  · exact hforbid (htrap h1) (by omega) h2

private theorem forbid_first_gap2 {R : Nat → Bool} {w : List Bool} {t0 s2 : Nat}
    (ht0 : t0 % 2 = 1) (hw0 : w.getD 0 false = true) (hw2 : w.getD 2 false = true)
    (hlen : 3 ≤ w.length) (htrap : win R t0 ∈ trap) (hge : t0 ≤ 2 * s2 + 1)
    (h2 : Reads (u R) s2 w) : False := by
  have hu0 : u R s2 = true := by have h := h2 0 (by omega); rwa [Nat.add_zero, hw0] at h
  have hu2 : u R (s2 + 2) = true := (h2 2 (by omega)).trans hw2
  rcases gaps_of_entry R ht0 htrap s2 hge hu0 with ⟨_, hf2, _⟩ | ⟨_, hf2, _⟩
  · rw [hf2] at hu2; exact Bool.noConfusion hu2
  · rw [hf2] at hu2; exact Bool.noConfusion hu2

private theorem forbid_first_gap4 {R : Nat → Bool} {w : List Bool} {t0 s2 : Nat}
    (ht0 : t0 % 2 = 1) (hw0 : w.getD 0 false = true)
    (hw3 : w.getD 3 false = false) (hw4 : w.getD 4 false = true)
    (hlen : 5 ≤ w.length) (htrap : win R t0 ∈ trap) (hge : t0 ≤ 2 * s2 + 1)
    (h2 : Reads (u R) s2 w) : False := by
  have hu0 : u R s2 = true := by have h := h2 0 (by omega); rwa [Nat.add_zero, hw0] at h
  have hu3 : u R (s2 + 3) = false := (h2 3 (by omega)).trans hw3
  have hu4 : u R (s2 + 4) = true := (h2 4 (by omega)).trans hw4
  rcases gaps_of_entry R ht0 htrap s2 hge hu0 with ⟨_, _, ht3⟩ | ⟨_, _, _, hf4, _⟩
  · rw [ht3] at hu3; exact Bool.noConfusion hu3
  · rw [hf4] at hu4; exact Bool.noConfusion hu4

private theorem noOverlap_22455 : noSelfOverlapBefore (gapWord [2, 2, 4, 5, 5]) 16 = true := by decide +kernel
private theorem noOverlap_24553 : noSelfOverlapBefore (gapWord [2, 4, 5, 5, 3]) 18 = true := by decide +kernel
private theorem noOverlap_24555 : noSelfOverlapBefore (gapWord [2, 4, 5, 5, 5]) 18 = true := by decide +kernel
private theorem noOverlap_45535 : noSelfOverlapBefore (gapWord [4, 5, 5, 3, 5]) 20 = true := by decide +kernel
private theorem noOverlap_255553 : noSelfOverlapBefore (gapWord [2, 5, 5, 5, 5, 3]) 25 = true := by decide +kernel

private theorem at_most_once_of_strict {R : Nat → Bool} {w : List Bool}
    (hstrict : ∀ {s1 s2}, 1 ≤ s1 → s1 < s2 → Reads (u R) s1 w → Reads (u R) s2 w → False)
    {s1 s2 : Nat} (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 w) (h2 : Reads (u R) s2 w) : s1 = s2 := by
  by_cases hlt : s1 < s2
  · exact False.elim (hstrict hs1 hlt h1 h2)
  · by_cases hgt : s2 < s1
    · exact False.elim (hstrict hs2 hgt h2 h1)
    · omega

private theorem eventually_not_reads_of_at_most_once {R : Nat → Bool} {w : List Bool}
    (hamo : ∀ {s1 s2}, 1 ≤ s1 → 1 ≤ s2 → Reads (u R) s1 w → Reads (u R) s2 w → s1 = s2) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s w := by
  by_cases hex : ∃ s1, 1 ≤ s1 ∧ Reads (u R) s1 w
  · obtain ⟨s1, hs1, h1⟩ := hex
    refine ⟨s1 + 1, fun s hs hr => ?_⟩
    have heq := hamo hs1 (by omega) h1 hr
    omega
  · refine ⟨1, fun s hs hr => hex ⟨s, hs, hr⟩⟩

/-- At-Most-Once Theorem for `(2, 2, 4, 5, 5)` (`reads_22455_at_most_once`). -/
theorem reads_22455_at_most_once (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 (gapWord [2, 2, 4, 5, 5]))
    (h2 : Reads (u R) s2 (gapWord [2, 2, 4, 5, 5])) : s1 = s2 :=
  at_most_once_of_strict (fun hs1' hlt' ha hb =>
    not_reads_strict_gt_of_trap hs1' hlt' noOverlap_22455
      (reads_22455_enters_trap R hs1')
      (fun ht hge h2' => forbid_first_gap2 (by omega) rfl rfl (by decide) ht (by omega) h2') ha hb)
    hs1 hs2 h1 h2

/-- At-Most-Once Theorem for `(2, 4, 5, 5, 3)` (`reads_24553_at_most_once`). -/
theorem reads_24553_at_most_once (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 (gapWord [2, 4, 5, 5, 3]))
    (h2 : Reads (u R) s2 (gapWord [2, 4, 5, 5, 3])) : s1 = s2 :=
  at_most_once_of_strict (fun hs1' hlt' ha hb =>
    not_reads_strict_gt_of_trap hs1' hlt' noOverlap_24553
      (reads_24553_enters_trap R hs1')
      (fun ht hge h2' => forbid_first_gap2 (by omega) rfl rfl (by decide) ht (by omega) h2') ha hb)
    hs1 hs2 h1 h2

/-- At-Most-Once Theorem for `(2, 4, 5, 5, 5)` (`reads_24555_at_most_once`). -/
theorem reads_24555_at_most_once (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 (gapWord [2, 4, 5, 5, 5]))
    (h2 : Reads (u R) s2 (gapWord [2, 4, 5, 5, 5])) : s1 = s2 :=
  at_most_once_of_strict (fun hs1' hlt' ha hb =>
    not_reads_strict_gt_of_trap hs1' hlt' noOverlap_24555
      (reads_24555_enters_trap R hs1')
      (fun ht hge h2' => forbid_first_gap2 (by omega) rfl rfl (by decide) ht (by omega) h2') ha hb)
    hs1 hs2 h1 h2

/-- At-Most-Once Theorem for `(4, 5, 5, 3, 5)` (`reads_45535_at_most_once`). -/
theorem reads_45535_at_most_once (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 (gapWord [4, 5, 5, 3, 5]))
    (h2 : Reads (u R) s2 (gapWord [4, 5, 5, 3, 5])) : s1 = s2 :=
  at_most_once_of_strict (fun hs1' hlt' ha hb =>
    not_reads_strict_gt_of_trap hs1' hlt' noOverlap_45535
      (reads_45535_enters_trap R hs1')
      (fun ht hge h2' => forbid_first_gap4 (by omega) rfl rfl rfl (by decide) ht (by omega) h2') ha hb)
    hs1 hs2 h1 h2

/-- At-Most-Once Theorem for `(2, 5, 5, 5, 5, 3)` (`reads_255553_at_most_once`). -/
theorem reads_255553_at_most_once (R : Nat → Bool) {s1 s2 : Nat}
    (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2)
    (h1 : Reads (u R) s1 (gapWord [2, 5, 5, 5, 5, 3]))
    (h2 : Reads (u R) s2 (gapWord [2, 5, 5, 5, 5, 3])) : s1 = s2 :=
  at_most_once_of_strict (fun hs1' hlt' ha hb =>
    not_reads_strict_gt_of_trap hs1' hlt' noOverlap_255553
      (reads_255553_enters_trap R hs1')
      (fun ht hge h2' => forbid_first_gap2 (by omega) rfl rfl (by decide) ht (by omega) h2') ha hb)
    hs1 hs2 h1 h2

theorem eventually_not_reads_22455 (R : Nat → Bool) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s (gapWord [2, 2, 4, 5, 5]) :=
  eventually_not_reads_of_at_most_once (reads_22455_at_most_once R)

theorem eventually_not_reads_24553 (R : Nat → Bool) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s (gapWord [2, 4, 5, 5, 3]) :=
  eventually_not_reads_of_at_most_once (reads_24553_at_most_once R)

theorem eventually_not_reads_24555 (R : Nat → Bool) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s (gapWord [2, 4, 5, 5, 5]) :=
  eventually_not_reads_of_at_most_once (reads_24555_at_most_once R)

theorem eventually_not_reads_45535 (R : Nat → Bool) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s (gapWord [4, 5, 5, 3, 5]) :=
  eventually_not_reads_of_at_most_once (reads_45535_at_most_once R)

theorem eventually_not_reads_255553 (R : Nat → Bool) :
    ∃ S, ∀ s, S ≤ s → ¬ Reads (u R) s (gapWord [2, 5, 5, 5, 5, 3]) :=
  eventually_not_reads_of_at_most_once (reads_255553_at_most_once R)

theorem not_finSupp_Psi_of_reads_22455 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 2, 4, 5, 5])) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_22455_enters_trap R hs hr)

theorem not_finSupp_Psi_of_reads_24553 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 4, 5, 5, 3])) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_24553_enters_trap R hs hr)

theorem not_finSupp_Psi_of_reads_24555 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 4, 5, 5, 5])) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_24555_enters_trap R hs hr)

theorem not_finSupp_Psi_of_reads_45535 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [4, 5, 5, 3, 5])) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_45535_enters_trap R hs hr)

theorem not_finSupp_Psi_of_reads_255553 (hQ : Q01Gap) (R : Nat → Bool) {s : Nat} (hs : 1 ≤ s)
    (hr : Reads (u R) s (gapWord [2, 5, 5, 5, 5, 3])) :
    ¬ Rule30ZeroBoundary.FinSupp (Psi R) :=
  not_finSupp_Psi_of_Q01Gap hQ R (by omega) (reads_255553_enters_trap R hs hr)

/-! ### Section 4: Width-Free 14-Word & 23-Word `NoSeed` Reductions (`GE2FourteenWords`, `GE2TwentyThreeWords`) -/

/-- The nine newly excluded quintuple gap words (five unconditional local causal exclusions and
four one-way `{3, 5}` gate-trap entry bridges). -/
def nineExcludedQuintuples : List (List Bool) :=
  ([[2, 5, 2, 5, 5], [5, 5, 5, 2, 4], [3, 3, 5, 5, 2], [2, 5, 5, 5, 2], [2, 5, 5, 3, 3],
    [2, 2, 4, 5, 5], [2, 4, 5, 5, 3], [2, 4, 5, 5, 5], [4, 5, 5, 3, 5]] : List (List Nat)).map gapWord

/-- All fourteen width-free excluded gap words (`fiveExcludedGapWords ++ nineExcludedQuintuples`). -/
def fourteenExcludedGapWords : List (List Bool) :=
  fiveExcludedGapWords ++ nineExcludedQuintuples

/-- The nine newly excluded sextuple gap words (eight local causal exclusions on strips of width 10 to 13 and one width-16 gate-trap bridge). -/
def nineExcludedSextuples : List (List Bool) :=
  ([[2, 5, 2, 5, 2, 2], [2, 5, 2, 5, 2, 4], [2, 5, 2, 5, 3, 5], [3, 5, 3, 5, 5, 2],
    [5, 5, 2, 4, 5, 3], [3, 3, 5, 5, 5, 2], [4, 5, 5, 2, 5, 5], [2, 5, 5, 5, 5, 2],
    [2, 5, 5, 5, 5, 3]] : List (List Nat)).map gapWord

/-- All twenty-three width-free excluded gap words
(`fourteenExcludedGapWords ++ nineExcludedSextuples`). -/
def twentyThreeExcludedGapWords : List (List Bool) :=
  fourteenExcludedGapWords ++ nineExcludedSextuples

/-- Width-Free 14-Word Strengthened Left-Trace Language (`GE2FourteenWords`): `GE2 b m`
together with exclusion of all `14` gap words (`225, 352, 2552, 2553, 4524` plus the `9`
quintuples above) on `kickOfLeft b` across `0 .. m - 1`. -/
def GE2FourteenWords (b : Nat → Bool) (m : Nat) : Prop :=
  GE2 b m ∧ ∀ w ∈ fourteenExcludedGapWords, AvoidsWordBefore b m w

/-- Open Width-Free Hypothesis `NoSeedGE2FourteenWords`: no finite integer left seed `X` keeps
all its trace prefixes in `GE2FourteenWords`. -/
def NoSeedGE2FourteenWords : Prop := ∀ X : Nat, ¬ ∀ m, GE2FourteenWords (tr X) m

/-- Width-Free 23-Word Strengthened Left-Trace Language (`GE2TwentyThreeWords`): `GE2 b m`
together with exclusion of all `23` gap words (`fourteenExcludedGapWords ++ nineExcludedSextuples`)
on `kickOfLeft b` across `0 .. m - 1`. -/
def GE2TwentyThreeWords (b : Nat → Bool) (m : Nat) : Prop :=
  GE2 b m ∧ ∀ w ∈ twentyThreeExcludedGapWords, AvoidsWordBefore b m w

/-- Open Width-Free Hypothesis `NoSeedGE2TwentyThreeWords`: no finite integer left seed `X`
keeps all its trace prefixes in `GE2TwentyThreeWords`. -/
def NoSeedGE2TwentyThreeWords : Prop := ∀ X : Nat, ¬ ∀ m, GE2TwentyThreeWords (tr X) m

theorem GE2FourteenWords_imp_GE2FiveWords {b : Nat → Bool} {m : Nat}
    (h : GE2FourteenWords b m) : GE2FiveWords b m :=
  ⟨h.1, fun w hw => h.2 w (List.mem_append_left _ hw)⟩

theorem noSeed_GE2FourteenWords_of_noSeed_GE2FiveWords (h : NoSeedGE2FiveWords) :
    NoSeedGE2FourteenWords :=
  fun X hall => h X (fun m => GE2FourteenWords_imp_GE2FiveWords (hall m))

theorem noSeed_GE2FourteenWords_of_noSeed_GE2 (h : NoSeedGE2) : NoSeedGE2FourteenWords :=
  fun X hall => h X (fun m => (hall m).1)

theorem noSeed_GE2FourteenWords_of_Q01 (hQ : Rule30PeriodTwo.Q01) : NoSeedGE2FourteenWords :=
  noSeed_GE2FourteenWords_of_noSeed_GE2 (noSeed_GE2_of_Q01 hQ)

theorem GE2TwentyThreeWords_imp_GE2FourteenWords {b : Nat → Bool} {m : Nat}
    (h : GE2TwentyThreeWords b m) : GE2FourteenWords b m :=
  ⟨h.1, fun w hw => h.2 w (List.mem_append_left _ hw)⟩

theorem noSeed_GE2TwentyThreeWords_of_noSeed_GE2FourteenWords (h : NoSeedGE2FourteenWords) :
    NoSeedGE2TwentyThreeWords :=
  fun X hall => h X (fun m => GE2TwentyThreeWords_imp_GE2FourteenWords (hall m))

theorem noSeed_GE2TwentyThreeWords_of_noSeed_GE2 (h : NoSeedGE2) : NoSeedGE2TwentyThreeWords :=
  fun X hall => h X (fun m => (hall m).1)

theorem noSeed_GE2TwentyThreeWords_of_Q01 (hQ : Rule30PeriodTwo.Q01) : NoSeedGE2TwentyThreeWords :=
  noSeed_GE2TwentyThreeWords_of_noSeed_GE2 (noSeed_GE2_of_Q01 hQ)

/-- Eventual `GE2FourteenWords` Membership Under `AltFrom T` (`lang_GE2FourteenWords`): under
`AltFrom T`, every late left trace starting at a white cell of column `-1` lies in
`GE2FourteenWords` for all prefix lengths `m`. -/
theorem lang_GE2FourteenWords (T : Nat) (hT : Rule30PeriodTwoWidth13.AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, GE2FourteenWords (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m := by
  obtain ⟨K5, hK5⟩ := lang_GE2FiveWords T hT
  obtain ⟨S1, hS1⟩ := eventually_not_reads_22455 (cellRight T)
  obtain ⟨S2, hS2⟩ := eventually_not_reads_24553 (cellRight T)
  obtain ⟨S3, hS3⟩ := eventually_not_reads_24555 (cellRight T)
  obtain ⟨S4, hS4⟩ := eventually_not_reads_45535 (cellRight T)
  refine ⟨K5 + S1 + S2 + S3 + S4 + 1, fun k0 hk0 hw m => ?_⟩
  have h5 := hK5 k0 (by omega) hw m
  refine ⟨h5.1, fun w hw_mem => ?_⟩
  rcases List.mem_append.mp hw_mem with hw5 | hw9
  · exact h5.2 w hw5
  · intro j hj hr
    have hrel : ∀ i, kickOfLeft (fun s => cell (T + 2 * k0 + 1 + s) (-1)) (j + i) =
        u (cellRight T) (k0 + j + i) := by
      intro i
      dsimp only [kickOfLeft]
      rw [show T + 2 * k0 + 1 + 2 * (j + i) = T + 2 * (k0 + j + i) + 1 by omega,
          ← Rule30PeriodTwo.p1_odd hT (k0 + j + i),
          show T + 2 * (k0 + j + i) + 1 = T + (2 * (k0 + j + i) + 1) by omega]
      exact cell_eq_drv_altCol hT (2 * (k0 + j + i) + 1) 1
    have hr_u : Reads (u (cellRight T)) (k0 + j) w := by
      intro i hi
      rw [← hrel i]
      exact hr i hi
    unfold nineExcludedQuintuples at hw9
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw9
    rcases hw9 with ⟨gs, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact not_reads_25255 (cellRight T) (k0 + j) hr_u
    · exact not_reads_55524 (cellRight T) (k0 + j) hr_u
    · exact not_reads_33552_of_pos (cellRight T) (by omega) hr_u
    · exact not_reads_25552_of_pos (cellRight T) (by omega) hr_u
    · exact not_reads_25533_of_pos (cellRight T) (by omega) hr_u
    · exact hS1 (k0 + j) (by omega) hr_u
    · exact hS2 (k0 + j) (by omega) hr_u
    · exact hS3 (k0 + j) (by omega) hr_u
    · exact hS4 (k0 + j) (by omega) hr_u

/-- Eventual `GE2TwentyThreeWords` Membership Under `AltFrom T` (`lang_GE2TwentyThreeWords`):
under `AltFrom T`, every late left trace starting at a white cell of column `-1` lies in
`GE2TwentyThreeWords` for all prefix lengths `m`. -/
theorem lang_GE2TwentyThreeWords (T : Nat) (hT : Rule30PeriodTwoWidth13.AltFrom T) :
    ∃ K, ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) = false →
      ∀ m, GE2TwentyThreeWords (fun s => cell (T + 2 * k0 + 1 + s) (-1)) m := by
  obtain ⟨K14, hK14⟩ := lang_GE2FourteenWords T hT
  obtain ⟨S5, hS5⟩ := eventually_not_reads_255553 (cellRight T)
  refine ⟨K14 + S5 + 1, fun k0 hk0 hw m => ?_⟩
  have h14 := hK14 k0 (by omega) hw m
  refine ⟨h14.1, fun w hw_mem => ?_⟩
  rcases List.mem_append.mp hw_mem with hw14 | hw9s
  · exact h14.2 w hw14
  · intro j hj hr
    have hrel : ∀ i, kickOfLeft (fun s => cell (T + 2 * k0 + 1 + s) (-1)) (j + i) =
        u (cellRight T) (k0 + j + i) := by
      intro i
      dsimp only [kickOfLeft]
      rw [show T + 2 * k0 + 1 + 2 * (j + i) = T + 2 * (k0 + j + i) + 1 by omega,
          ← Rule30PeriodTwo.p1_odd hT (k0 + j + i),
          show T + 2 * (k0 + j + i) + 1 = T + (2 * (k0 + j + i) + 1) by omega]
      exact cell_eq_drv_altCol hT (2 * (k0 + j + i) + 1) 1
    have hr_u : Reads (u (cellRight T)) (k0 + j) w := by
      intro i hi
      rw [← hrel i]
      exact hr i hi
    unfold nineExcludedSextuples at hw9s
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw9s
    rcases hw9s with ⟨gs, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact not_reads_252522 (cellRight T) (k0 + j) hr_u
    · exact not_reads_252524 (cellRight T) (k0 + j) hr_u
    · exact not_reads_252535 (cellRight T) (k0 + j) hr_u
    · exact not_reads_353552 (cellRight T) (k0 + j) hr_u
    · exact not_reads_552453 (cellRight T) (k0 + j) hr_u
    · exact not_reads_335552_of_pos (cellRight T) (by omega) hr_u
    · exact not_reads_455255_of_pos (cellRight T) (by omega) hr_u
    · exact not_reads_255552_of_pos (cellRight T) (by omega) hr_u
    · exact hS5 (k0 + j) (by omega) hr_u

/-- Width-Free 14-Word Period-Two Exclusion
(`not_eventually_period_two_of_noSeed_GE2FourteenWords`): if no finite left seed stays in
`GE2FourteenWords` forever, column `0` of single-cell Rule 30 is not eventually 2-periodic for
any transient. -/
theorem not_eventually_period_two_of_noSeed_GE2FourteenWords (h : NoSeedGE2FourteenWords) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hp⟩
  obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨K, hK⟩ := lang_GE2FourteenWords T hT
  have hwhite : ∃ k0, K ≤ k0 ∧ cell (T + 2 * k0 + 1) (-1) = false := by
    refine Classical.byContradiction fun hno' => ?_
    have hno : ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) ≠ false :=
      fun k0 hk hc => hno' ⟨k0, hk, hc⟩
    apply not_eventually_const (rowNat T) (T + 2 * K)
    intro t ht
    rw [tr_rowNat T (alt_guard0 hT) t]
    rcases exists_half t with ⟨j, rfl | rfl⟩
    · exact Rule30PeriodTwo.m1_even hT j
    · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega]
      cases hc : cell (T + 2 * j + 1) (-1)
      · exact absurd hc (hno j (by omega))
      · rfl
  obtain ⟨k0, hk0, hw⟩ := hwhite
  apply h (rowNat (T + 2 * k0 + 1))
  intro m
  have hfun : tr (rowNat (T + 2 * k0 + 1)) = fun s => cell (T + 2 * k0 + 1 + s) (-1) :=
    funext (tr_rowNat _ (alt_guard hT k0))
  rw [hfun]
  exact hK k0 hk0 hw m

/-- Width-Free 23-Word Period-Two Exclusion
(`not_eventually_period_two_of_noSeed_GE2TwentyThreeWords`): if no finite left seed stays in
`GE2TwentyThreeWords` forever, column `0` of single-cell Rule 30 is not eventually 2-periodic for
any transient. -/
theorem not_eventually_period_two_of_noSeed_GE2TwentyThreeWords (h : NoSeedGE2TwentyThreeWords) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t := by
  rintro ⟨T0, hp⟩
  obtain ⟨T, hT⟩ := Rule30PeriodTwo.normalize hp
  obtain ⟨K, hK⟩ := lang_GE2TwentyThreeWords T hT
  have hwhite : ∃ k0, K ≤ k0 ∧ cell (T + 2 * k0 + 1) (-1) = false := by
    refine Classical.byContradiction fun hno' => ?_
    have hno : ∀ k0, K ≤ k0 → cell (T + 2 * k0 + 1) (-1) ≠ false :=
      fun k0 hk hc => hno' ⟨k0, hk, hc⟩
    apply not_eventually_const (rowNat T) (T + 2 * K)
    intro t ht
    rw [tr_rowNat T (alt_guard0 hT) t]
    rcases exists_half t with ⟨j, rfl | rfl⟩
    · exact Rule30PeriodTwo.m1_even hT j
    · rw [show T + (2 * j + 1) = T + 2 * j + 1 by omega]
      cases hc : cell (T + 2 * j + 1) (-1)
      · exact absurd hc (hno j (by omega))
      · rfl
  obtain ⟨k0, hk0, hw⟩ := hwhite
  apply h (rowNat (T + 2 * k0 + 1))
  intro m
  have hfun : tr (rowNat (T + 2 * k0 + 1)) = fun s => cell (T + 2 * k0 + 1 + s) (-1) :=
    funext (tr_rowNat _ (alt_guard hT k0))
  rw [hfun]
  exact hK k0 hk0 hw m

/-! ### Section 5: Refutation of `Rule30MassCounterexamples` on `GE2` -/

open Rule30ZeroBoundary.IntegerForm (F iter testBit_F_zero testBit_F_succ)
open Rule30MassCounterexamples (ether spikes seed cut)

private theorem testBit_iter_F_congr {X Y W : Nat}
    (h0 : ∀ d, d < W → X.testBit d = Y.testBit d) :
    ∀ t d, t + d < W → (iter F t X).testBit d = (iter F t Y).testBit d
  | 0, d, hd => h0 d (by omega)
  | t + 1, 0, hd => by
    change (F (iter F t X)).testBit 0 = (F (iter F t Y)).testBit 0
    rw [testBit_F_zero, testBit_F_zero,
        testBit_iter_F_congr h0 t 1 (by omega),
        testBit_iter_F_congr h0 t 0 (by omega)]
  | t + 1, d + 1, hd => by
    change (F (iter F t X)).testBit (d + 1) = (F (iter F t Y)).testBit (d + 1)
    rw [testBit_F_succ, testBit_F_succ,
        testBit_iter_F_congr h0 t (d + 2) (by omega),
        testBit_iter_F_congr h0 t (d + 1) (by omega),
        testBit_iter_F_congr h0 t d (by omega)]

private theorem spikes_testBit_lt_16 : ∀ (n d : Nat), 3 ≤ n → d < 16 →
    (spikes n).testBit d = (spikes 3).testBit d
  | 0, _, hn, _ => by omega
  | 1, _, hn, _ => by omega
  | 2, _, hn, _ => by omega
  | 3, _, _, _ => rfl
  | n + 4, d, _, hd => by
    unfold spikes
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    have hne : 1 + 7 * (n + 3) ≠ d := by omega
    simp only [hne, decide_false, Bool.or_false]
    exact spikes_testBit_lt_16 (n + 3) d (by omega) hd

private theorem row_testBit_lt_16 (n q d : Nat) (hn : 3 ≤ n) (hd : d < 16) :
    (Rule30MassCounterexamples.Suffix.row n q).testBit d = (seed 3).testBit d := by
  unfold Rule30MassCounterexamples.Suffix.row seed cut
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hlt : ¬ (1 + 7 * n ≤ d) := by omega
  simp only [hlt, decide_false, Bool.false_and, Bool.or_false, Nat.testBit_or]
  rw [spikes_testBit_lt_16 n d hn hd]

private theorem tr_row_eq_ether_lt_16 (n q t : Nat) (hn : 3 ≤ n) (ht : t < 16) :
    tr (Rule30MassCounterexamples.Suffix.row n q) t = ether t 0 := by
  have h1 : tr (Rule30MassCounterexamples.Suffix.row n q) t = tr (seed 3) t :=
    testBit_iter_F_congr (row_testBit_lt_16 n q · hn) t 0 (by omega)
  have h2 : ∀ s, s < 16 → tr (seed 3) s = ether s 0 := by decide +kernel
  exact h1.trans (h2 t ht)

private theorem ether_E2Run_fails_14 :
    (run 1 (fun s => s % 2 == 0 && !ether s 0) 10 14).isSome = false := by
  decide +kernel

/-- Refutation of `Rule30MassCounterexamples.ether` on `GE2` (`massCounterexample_ether_not_GE2`):
the periodic background `ether` produces white cells on column `-1` at `t = 0, 6, 14`, yielding
the forbidden `(3, 4)` gap pair at `j = 14 < 2 * 8`, so `ether` already fails `GE2` at horizon
`m = 8` (`16` ticks). -/
theorem massCounterexample_ether_not_GE2 {m : Nat} (hm : 8 ≤ m) :
    ¬ GE2 (fun t => ether t 0) m := by
  intro ⟨_, he2⟩
  have h14 := he2 14 (by omega)
  rw [ether_E2Run_fails_14] at h14
  exact Bool.noConfusion h14

/-- Refutation of Every `Rule30MassCounterexamples.Suffix.row n q` (`n ≥ 3`) on `GE2`
(`massCounterexample_row_not_GE2`): while `Rule30MassCounterexamples` refutes `MassFloor q d`
(`q < 7`) on raw `GWord`, for every spike count `n ≥ 3` and every suffix `q : Nat`,
`cut n = 1 + 7 * n ≥ 22 > 16`, so `tr (Suffix.row n q)` agrees with `ether` before tick `16`
and already fails `GE2` at horizon `m = 8` (and every `m ≥ 8`). -/
theorem massCounterexample_row_not_GE2 (n q : Nat) (hn : 3 ≤ n) {m : Nat} (hm : 8 ≤ m) :
    ¬ GE2 (tr (Rule30MassCounterexamples.Suffix.row n q)) m := by
  intro ⟨_, he2⟩
  have h14 := he2 14 (by omega)
  have hcongr : run 1 (fun s => s % 2 == 0 && !tr (Rule30MassCounterexamples.Suffix.row n q) s) 10 14 =
      run 1 (fun s => s % 2 == 0 && !ether s 0) 10 14 := by
    refine run_congr 1 _ _ 10 14 (fun i hi => ?_)
    rw [tr_row_eq_ether_lt_16 n q i hn (by omega)]
  rw [hcongr, ether_E2Run_fails_14] at h14
  exact Bool.noConfusion h14

/-! ### Section 6: Slope-4 Mass Hypotheses and Sideways Triangular Inversion -/

/-- A positive linear floor on the seed weight of finite `GE2` traces at even horizons `2 * m`. -/
def MassFloorGE2 (q d : Nat) : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE2 (tr Y) m →
    2 * m ≤ q * Rule30PeriodTwoMass.wt (2 * m) Y + d

/-- Slope-4 mass hypothesis on `GE2` (`ConjS4GE2`, open): every finite `GE2` trace of
even length `2 * m ≥ 2` has seed weight satisfying `2 * m + 2 ≤ 4 * wt (2 * m) Y`. -/
def ConjS4GE2 : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE2 (tr Y) m →
    2 * m + 2 ≤ 4 * Rule30PeriodTwoMass.wt (2 * m) Y

/-- A positive linear floor on the seed weight of finite `GE2TwentyThreeWords` traces. -/
def MassFloorGE2TwentyThreeWords (q d : Nat) : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE2TwentyThreeWords (tr Y) m →
    2 * m ≤ q * Rule30PeriodTwoMass.wt (2 * m) Y + d

/-- Slope-4 mass hypothesis on `GE2TwentyThreeWords` (`ConjS4GE2TwentyThreeWords`, open):
weaker than `ConjS4GE2`, yet still sufficient to exclude eventual period `2` of column `0`. -/
def ConjS4GE2TwentyThreeWords : Prop :=
  ∀ m Y : Nat, 1 ≤ m → Y < 2 ^ (2 * m) → GE2TwentyThreeWords (tr Y) m →
    2 * m + 2 ≤ 4 * Rule30PeriodTwoMass.wt (2 * m) Y

/-- Linear `GE2` Mass Floor Implies `NoSeedGE2` (`noSeed_GE2_of_massFloorGE2`). -/
theorem noSeed_GE2_of_massFloorGE2 {q d : Nat} (_hq : 0 < q) (h : MassFloorGE2 q d) :
    NoSeedGE2 := by
  intro X hX
  let m := q * Rule30PeriodTwoMass.wt X X + d + 1
  let Y := X % 2 ^ (2 * m)
  have hY : Y < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hge2 : GE2 (tr Y) m :=
    prefixDet_GE2 (tr X) (tr Y) m (fun t ht => (Rule30PeriodTwoMass.tr_mod X (2 * m) t ht).symm) (hX m)
  have hfloor := h m Y (by omega) hY hge2
  have hwt : Rule30PeriodTwoMass.wt (2 * m) Y ≤ Rule30PeriodTwoMass.wt X X := by
    dsimp only [Y]
    rw [Rule30PeriodTwoMass.wt_mod]
    exact Rule30PeriodTwoMass.wt_le_total X (2 * m)
  have hmul : q * Rule30PeriodTwoMass.wt (2 * m) Y ≤ q * Rule30PeriodTwoMass.wt X X :=
    Nat.mul_le_mul_left q hwt
  omega

/-- Linear `GE2` Mass Floor Excludes Period `2` (`not_eventually_period_two_of_massFloorGE2`). -/
theorem not_eventually_period_two_of_massFloorGE2 {q d : Nat} (hq : 0 < q) (h : MassFloorGE2 q d) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_noSeed_GE2 (noSeed_GE2_of_massFloorGE2 hq h)

/-- `ConjS4GE2` Excludes Period `2` (`not_eventually_period_two_of_conjS4_GE2`). -/
theorem not_eventually_period_two_of_conjS4_GE2 (h : ConjS4GE2) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_massFloorGE2 (q := 4) (d := 0) (by decide) (fun m Y hm hY hg => by
    have := h m Y hm hY hg; omega)

private theorem prefixDet_GE2TwentyThreeWords {b b' : Nat → Bool} {m : Nat}
    (heq : ∀ t, t < 2 * m → b t = b' t) (h : GE2TwentyThreeWords b m) :
    GE2TwentyThreeWords b' m := by
  refine ⟨prefixDet_GE2 b b' m heq h.1, fun w hw j hj hr => h.2 w hw j hj ?_⟩
  intro i hi
  have := hr i hi
  dsimp only [kickOfLeft] at this ⊢
  rw [heq (2 * (j + i)) (by omega)]
  exact this

/-- Linear `GE2TwentyThreeWords` Mass Floor Implies `NoSeedGE2TwentyThreeWords`. -/
theorem noSeed_GE2TwentyThreeWords_of_massFloorGE2TwentyThreeWords {q d : Nat} (_hq : 0 < q)
    (h : MassFloorGE2TwentyThreeWords q d) : NoSeedGE2TwentyThreeWords := by
  intro X hX
  let m := q * Rule30PeriodTwoMass.wt X X + d + 1
  let Y := X % 2 ^ (2 * m)
  have hY : Y < 2 ^ (2 * m) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h23 : GE2TwentyThreeWords (tr Y) m :=
    prefixDet_GE2TwentyThreeWords (fun t ht => (Rule30PeriodTwoMass.tr_mod X (2 * m) t ht).symm) (hX m)
  have hfloor := h m Y (by omega) hY h23
  have hwt : Rule30PeriodTwoMass.wt (2 * m) Y ≤ Rule30PeriodTwoMass.wt X X := by
    dsimp only [Y]
    rw [Rule30PeriodTwoMass.wt_mod]
    exact Rule30PeriodTwoMass.wt_le_total X (2 * m)
  have hmul : q * Rule30PeriodTwoMass.wt (2 * m) Y ≤ q * Rule30PeriodTwoMass.wt X X :=
    Nat.mul_le_mul_left q hwt
  omega

/-- Linear `GE2TwentyThreeWords` Mass Floor Excludes Period `2`. -/
theorem not_eventually_period_two_of_massFloorGE2TwentyThreeWords {q d : Nat} (hq : 0 < q)
    (h : MassFloorGE2TwentyThreeWords q d) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_noSeed_GE2TwentyThreeWords
    (noSeed_GE2TwentyThreeWords_of_massFloorGE2TwentyThreeWords hq h)

/-- `ConjS4GE2TwentyThreeWords` Excludes Period `2`. -/
theorem not_eventually_period_two_of_conjS4_GE2TwentyThreeWords (h : ConjS4GE2TwentyThreeWords) :
    ¬ ∃ T0, ∀ t, T0 ≤ t → center (t + 2) = center t :=
  not_eventually_period_two_of_massFloorGE2TwentyThreeWords (q := 4) (d := 0) (by decide)
    (fun m Y hm hY hg => by have := h m Y hm hY hg; omega)

/-! #### Exact Sideways Triangular Inversion (`seedOfTrace`) and Bit-Counting `popcount` -/

/-- Pack the first `H` bits of a trace `b` into a natural number (`bit t = b t` for `t < H`). -/
def packTrace : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | H + 1, b => packTrace H b + (if b H then 2 ^ H else 0)

theorem packTrace_lt : ∀ (H : Nat) (b : Nat → Bool), packTrace H b < 2 ^ H
  | 0, _ => Nat.zero_lt_one
  | H + 1, b => by
    dsimp only [packTrace]
    have ih := packTrace_lt H b
    rw [Nat.pow_succ]
    cases b H <;> simp <;> omega

theorem testBit_packTrace : ∀ (H : Nat) (b : Nat → Bool) (t : Nat),
    (packTrace H b).testBit t = (decide (t < H) && b t)
  | 0, _, _ => by simp [packTrace]
  | H + 1, b, t => by
    dsimp only [packTrace]
    have hlt := packTrace_lt H b
    rcases Nat.lt_trichotomy t H with h | rfl | h
    · cases hb : b H with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, testBit_packTrace H b t,
          decide_eq_true h, decide_eq_true (show t < H + 1 by omega), Bool.true_and]
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, testBit_packTrace H b t]
        simp [h, show t < H + 1 by omega]
    · cases hb : b t with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.testBit_lt_two_pow hlt]; simp
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp
    · have hsum : packTrace H b + (if b H then 2 ^ H else 0) < 2 ^ t := by
        have hp : 2 ^ (H + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h
        rw [Nat.pow_succ] at hp
        cases b H <;> simp <;> omega
      rw [Nat.testBit_lt_two_pow hsum]
      simp [show ¬ (t < H + 1) by omega]

/-- Sideways triangular column-inversion loop: given columns `prev = C_{k-2}` and `cur = C_{k-1}`,
computes `C_k, ..., C_{k+rem-1}` via `C_{j+2} = (C_{j+1} >>> 1) ^^^ (C_{j+1} ||| C_j)` and
accumulates bit `j = C_j.testBit 0` into `acc`. -/
def seedOfTraceLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | rem + 1, k, prev, cur, acc =>
    let next := Nat.xor (cur >>> 1) (Nat.lor cur prev)
    let acc' := acc + (if next.testBit 0 then 2 ^ k else 0)
    seedOfTraceLoop rem (k + 1) cur next acc'

/-- Exact Sideways Triangular Inversion (`seedOfTrace`): from the packed `H`-bit wall trace `c0`,
recovers the unique seed `Y < 2 ^ H` whose forward zero-wall Rule 30 trace agrees with `c0` on
`0 .. H - 1`. -/
def seedOfTrace (H c0 : Nat) : Nat :=
  match H with
  | 0 => 0
  | 1 => if c0.testBit 0 then 1 else 0
  | rem + 2 =>
    let c1 := Nat.xor (c0 >>> 1) c0
    let acc0 := (if c0.testBit 0 then 1 else 0) + (if c1.testBit 0 then 2 else 0)
    seedOfTraceLoop rem 2 c0 c1 acc0

private theorem seedOfTraceLoop_inv (H Y : Nat) (hY : Y < 2 ^ H) :
    ∀ (rem k prev cur acc : Nat),
      2 ≤ k →
      k + rem = H →
      (∀ t, t + (k - 2) < H → prev.testBit t = (iter F t Y).testBit (k - 2)) →
      (∀ t, t + (k - 1) < H → cur.testBit t = (iter F t Y).testBit (k - 1)) →
      acc < 2 ^ k →
      (∀ i, i < k → acc.testBit i = Y.testBit i) →
      seedOfTraceLoop rem k prev cur acc = Y
  | 0, k, _, _, acc, _, hkH, _, _, hacc_lt, hacc_bit => by
    have hk : k = H := by omega
    subst hk
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · exact hacc_bit i hi
    · dsimp only [seedOfTraceLoop]
      rw [testBit_zero_of_lt_pow2 hacc_lt (by omega), testBit_zero_of_lt_pow2 hY (by omega)]
  | rem + 1, k, prev, cur, acc, hk2, hkH, hprev, hcur, hacc_lt, hacc_bit => by
    dsimp only [seedOfTraceLoop]
    let next := Nat.xor (cur >>> 1) (Nat.lor cur prev)
    have hnext : ∀ t, t + k < H → next.testBit t = (iter F t Y).testBit k := by
      intro t ht
      dsimp only [next]
      rw [testBit_nat_xor, testBit_nat_lor, shiftR1_eq_div2, ← testBit_succ_eq,
          hcur (t + 1) (by omega), hcur t (by omega), hprev t (by omega)]
      have hrec := Rule30PeriodTwoMass.x_rec Y (k - 2) t
      unfold Rule30PeriodTwoMass.x at hrec
      rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hrec
      exact hrec.symm
    have hnext0 : next.testBit 0 = Y.testBit k := by
      have h0 := hnext 0 (by omega)
      simpa [iter] using h0
    let acc' := acc + (if next.testBit 0 then 2 ^ k else 0)
    have hacc'_lt : acc' < 2 ^ (k + 1) := by
      dsimp only [acc']
      rw [Nat.pow_succ]
      cases next.testBit 0 <;> simp <;> omega
    have hacc'_bit : ∀ i, i < k + 1 → acc'.testBit i = Y.testBit i := by
      intro i hi
      dsimp only [acc']
      by_cases hlt : i < k
      · cases hb : next.testBit 0 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hacc_bit i hlt
        | true =>
          simp only [↓reduceIte]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
          exact hacc_bit i hlt
      · have hik : i = k := by omega
        subst hik
        rw [hnext0]
        cases hb : Y.testBit i with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.testBit_lt_two_pow hacc_lt
        | true =>
          simp only [↓reduceIte]
          rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hacc_lt]
          rfl
    exact seedOfTraceLoop_inv H Y hY rem (k + 1) cur next acc' (by omega) (by omega)
      (by simpa [Nat.add_sub_cancel] using hcur)
      (by simpa [Nat.add_sub_cancel] using hnext)
      hacc'_lt hacc'_bit

/-- Soundness of Sideways Triangular Inversion (`seedOfTrace_eq`): for every horizon `H` and
every seed `Y < 2 ^ H`, `seedOfTrace H (packTrace H (tr Y)) = Y`. -/
theorem seedOfTrace_eq {H Y : Nat} (hY : Y < 2 ^ H) :
    seedOfTrace H (packTrace H (tr Y)) = Y := by
  cases H with
  | zero =>
    unfold seedOfTrace
    have : Y = 0 := by simp at hY; omega
    exact this.symm
  | succ H' =>
    cases H' with
    | zero =>
      unfold seedOfTrace
      have h0 : (packTrace 1 (tr Y)).testBit 0 = Y.testBit 0 := by
        rw [testBit_packTrace]; simp [tr, iter]
      rw [h0]
      have hlt2 : Y < 2 := by simpa using hY
      rcases (by omega : Y = 0 ∨ Y = 1) with rfl | rfl <;> decide
    | succ rem =>
      unfold seedOfTrace
      dsimp only
      let c0 := packTrace (rem + 2) (tr Y)
      let c1 := Nat.xor (c0 >>> 1) c0
      have hc0 : ∀ t, t + 0 < rem + 2 → c0.testBit t = (iter F t Y).testBit 0 := by
        intro t ht
        dsimp only [c0]
        rw [testBit_packTrace]
        simp [show t < rem + 2 by omega, tr]
      have hc1 : ∀ t, t + 1 < rem + 2 → c1.testBit t = (iter F t Y).testBit 1 := by
        intro t ht
        dsimp only [c1]
        rw [testBit_nat_xor, shiftR1_eq_div2, ← testBit_succ_eq,
            hc0 (t + 1) (by omega), hc0 t (by omega)]
        exact (Rule30PeriodTwoMass.x_rec0 Y t).symm
      have hc0_0 : c0.testBit 0 = Y.testBit 0 := by simpa [iter] using hc0 0 (by omega)
      have hc1_0 : c1.testBit 0 = Y.testBit 1 := by simpa [iter] using hc1 0 (by omega)
      let acc0 := (if c0.testBit 0 then 1 else 0) + (if c1.testBit 0 then 2 else 0)
      have hacc0_lt : acc0 < 2 ^ 2 := by
        dsimp only [acc0]; cases c0.testBit 0 <;> cases c1.testBit 0 <;> decide
      have hacc0_bit : ∀ i, i < 2 → acc0.testBit i = Y.testBit i := by
        intro i hi
        dsimp only [acc0]
        rw [hc0_0, hc1_0]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          cases Y.testBit 0 <;> cases Y.testBit 1 <;> decide
      exact seedOfTraceLoop_inv (rem + 2) Y hY rem 2 c0 c1 acc0
        (by decide) (by omega) hc0 hc1 hacc0_lt hacc0_bit

/-- Fast structural bit-counting popcount over the lowest `fuel` bits of `x`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => (if x % 2 == 1 then 1 else 0) + popcount fuel (x >>> 1)

private theorem cnt_succ_shift (f : Nat → Bool) :
    ∀ n, Rule30PeriodTwoMass.cnt f (n + 1) =
      (if f 0 then 1 else 0) + Rule30PeriodTwoMass.cnt (fun i => f (i + 1)) n
  | 0 => by simp [Rule30PeriodTwoMass.cnt]
  | n + 1 => by
    show Rule30PeriodTwoMass.cnt f (n + 1) + (if f (n + 1) then 1 else 0) =
      (if f 0 then 1 else 0) +
        (Rule30PeriodTwoMass.cnt (fun i => f (i + 1)) n + (if f (n + 1) then 1 else 0))
    rw [cnt_succ_shift f n]
    omega

/-- `popcount` Equals `Rule30PeriodTwoMass.wt` (`popcount_eq_wt`). -/
theorem popcount_eq_wt : ∀ (H Y : Nat), popcount H Y = Rule30PeriodTwoMass.wt H Y
  | 0, _ => rfl
  | H + 1, Y => by
    unfold popcount Rule30PeriodTwoMass.wt
    rw [cnt_succ_shift, shiftR1_eq_div2, popcount_eq_wt H (Y / 2)]
    unfold Rule30PeriodTwoMass.wt
    rw [← testBit_zero_eq Y]
    congr 1
    exact Rule30PeriodTwoMass.cnt_congr (fun i _ => (testBit_succ_eq Y i).symm) H (Nat.le_refl _)

/-! ### Section 7: Periodic-Wall Sideways Orbit and Mass Laws (`gate5`, Pure Gap `2`, Pure Gap `3`) -/

/-- Cyclic right rotation of a `T`-bit column mask (`bit t` gets `bit ((t + 1) % T)`). -/
def rotR (T c : Nat) : Nat :=
  Nat.lor (c >>> 1) (if c.testBit 0 then 1 <<< (T - 1) else 0)

/-- One depth step of the `T`-periodic sideways column recurrence `(c_d, c_{d+1}) ↦ (c_{d+1}, c_{d+2})`. -/
def perStep (T : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.2, Nat.xor (rotR T p.2) (Nat.lor p.2 p.1))

/-- `d`-th consecutive column pair `(c_d, c_{d+1})` of the `T`-periodic sideways orbit initialized
from a `T`-bit wall trace mask `c0`. -/
def perPair (T c0 : Nat) : Nat → Nat × Nat
  | 0 => (c0, Nat.xor (rotR T c0) c0)
  | d + 1 => perStep T (perPair T c0 d)

/-- `d`-th sideways column mask `c_d` of the `T`-periodic orbit initialized from `c0`. -/
def perCol (T c0 d : Nat) : Nat := (perPair T c0 d).1

private theorem nat_xor_lt_pow2 {a b T : Nat} (ha : a < 2 ^ T) (hb : b < 2 ^ T) :
    Nat.xor a b < 2 ^ T :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_nat_xor, testBit_zero_of_lt_pow2 ha hi, testBit_zero_of_lt_pow2 hb hi]; rfl

private theorem nat_lor_lt_pow2 {a b T : Nat} (ha : a < 2 ^ T) (hb : b < 2 ^ T) :
    Nat.lor a b < 2 ^ T :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_nat_lor, testBit_zero_of_lt_pow2 ha hi, testBit_zero_of_lt_pow2 hb hi]; rfl

private theorem rotR_lt {T c : Nat} (hT : 0 < T) (hc : c < 2 ^ T) : rotR T c < 2 ^ T := by
  unfold rotR
  refine nat_lor_lt_pow2 ?_ ?_
  · rw [shiftR1_eq_div2]; omega
  · cases c.testBit 0 with
    | false => exact Nat.two_pow_pos T
    | true =>
      rw [shift1_eq_pow]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem testBit_rotR {T c t : Nat} (_hT : 0 < T) (hc : c < 2 ^ T) (ht : t < T) :
    (rotR T c).testBit t = c.testBit ((t + 1) % T) := by
  unfold rotR
  rw [testBit_nat_lor, shiftR1_eq_div2, ← testBit_succ_eq]
  by_cases hlt : t + 1 < T
  · rw [Nat.mod_eq_of_lt hlt]
    have hhi : (if c.testBit 0 then 1 <<< (T - 1) else 0).testBit t = false := by
      cases c.testBit 0 with
      | false => exact Nat.zero_testBit t
      | true =>
        simp only [↓reduceIte, Nat.testBit_shiftLeft]
        have hnot : ¬ (T - 1 ≤ t) := by omega
        simp [hnot]
    rw [hhi, Bool.or_false]
  · have hteq : t = T - 1 := by omega
    have hm : (t + 1) % T = 0 := by rw [show t + 1 = T by omega, Nat.mod_self]
    rw [hm, show t + 1 = T by omega, testBit_zero_of_lt_pow2 hc (Nat.le_refl T), Bool.false_or]
    cases hb : c.testBit 0 with
    | false => exact Nat.zero_testBit t
    | true =>
      simp only [↓reduceIte, Nat.testBit_shiftLeft, show T - 1 ≤ t by omega, decide_true,
        Bool.true_and, show t - (T - 1) = 0 by omega]
      decide

private theorem perPair_lt {T c0 : Nat} (hT : 0 < T) (hc0 : c0 < 2 ^ T) :
    ∀ d, (perPair T c0 d).1 < 2 ^ T ∧ (perPair T c0 d).2 < 2 ^ T
  | 0 => ⟨hc0, nat_xor_lt_pow2 (rotR_lt hT hc0) hc0⟩
  | d + 1 => by
    obtain ⟨h1, h2⟩ := perPair_lt hT hc0 d
    refine ⟨h2, nat_xor_lt_pow2 (rotR_lt hT h2) (nat_lor_lt_pow2 h2 h1)⟩

private theorem perCol_succ_succ (T c0 d : Nat) :
    perCol T c0 (d + 2) =
      Nat.xor (rotR T (perCol T c0 (d + 1))) (Nat.lor (perCol T c0 (d + 1)) (perCol T c0 d)) := by
  unfold perCol
  cases hp : perPair T c0 d with
  | mk a b => simp [perPair, perStep, hp]

private theorem per_mod_eq {b : Nat → Bool} {T : Nat} (_hT : 0 < T) (hper : ∀ t, b (t + T) = b t) :
    ∀ t, b (t % T) = b t := by
  have hmul : ∀ k r, b (r + k * T) = b r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r + (k + 1) * T = (r + k * T) + T by rw [Nat.succ_mul]; omega, hper, ih]
  intro t
  have := hmul (t / T) (t % T)
  rw [show t % T + t / T * T = t by rw [Nat.mul_comm]; exact Nat.mod_add_div t T] at this
  exact this.symm

/-- Periodic-Wall Sideways Causality (`perCol_eq_iter`):
if `b` is purely `T`-periodic (`0 < T`) and a finite seed `Y` agrees with `b` on `0 .. H - 1`,
then every spacetime cell `(iter F t Y).testBit d` inside the causal triangle `t + d < H` equals
bit `t % T` of the deterministic `T`-periodic sideways orbit `perCol T (packTrace T b) d`. -/
theorem perCol_eq_iter {T H Y : Nat} {b : Nat → Bool} (hT : 0 < T)
    (hper : ∀ t, b (t + T) = b t) (htr : ∀ t, t < H → tr Y t = b t) :
    ∀ d t, t + d < H → (perCol T (packTrace T b) d).testBit (t % T) = (iter F t Y).testBit d := by
  let c0 := packTrace T b
  have hc0_lt : c0 < 2 ^ T := packTrace_lt T b
  have hc0_bit : ∀ u, c0.testBit (u % T) = b u := by
    intro u
    rw [testBit_packTrace, decide_eq_true (Nat.mod_lt u hT), Bool.true_and, per_mod_eq hT hper u]
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t ht
    match d with
    | 0 =>
      show c0.testBit (t % T) = (iter F t Y).testBit 0
      rw [hc0_bit t, ← htr t (by omega)]
      rfl
    | 1 =>
      show (Nat.xor (rotR T c0) c0).testBit (t % T) = (iter F t Y).testBit 1
      rw [testBit_nat_xor, testBit_rotR hT hc0_lt (Nat.mod_lt t hT),
          show (t % T + 1) % T = (t + 1) % T by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
          hc0_bit (t + 1), hc0_bit t, ← htr (t + 1) (by omega), ← htr t (by omega)]
      exact (Rule30PeriodTwoMass.x_rec0 Y t).symm
    | k + 2 =>
      have hlt1 : perCol T c0 (k + 1) < 2 ^ T := (perPair_lt hT hc0_lt (k + 1)).1
      rw [perCol_succ_succ T c0 k, testBit_nat_xor, testBit_nat_lor,
          testBit_rotR hT hlt1 (Nat.mod_lt t hT),
          show (t % T + 1) % T = (t + 1) % T by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
          ih (k + 1) (by omega) (t + 1) (by omega),
          ih (k + 1) (by omega) t (by omega),
          ih k (by omega) t (by omega)]
      exact (Rule30PeriodTwoMass.x_rec Y k t).symm

/-- Exact Seed Weight Formula for Any Periodic-Wall Prefix (`wt_eq_cnt_perCol`):
every finite seed `Y` following a `T`-periodic trace `b` for `H` steps has exact weight `wt H Y`
equal to the first-`H` popcount of bit `0` along the `T`-periodic sideways orbit. -/
theorem wt_eq_cnt_perCol {T H Y : Nat} {b : Nat → Bool} (hT : 0 < T)
    (hper : ∀ t, b (t + T) = b t) (htr : ∀ t, t < H → tr Y t = b t) :
    Rule30PeriodTwoMass.wt H Y =
      Rule30PeriodTwoMass.cnt (fun d => (perCol T (packTrace T b) d).testBit 0) H := by
  unfold Rule30PeriodTwoMass.wt
  refine Rule30PeriodTwoMass.cnt_congr (fun d hd => ?_) H (Nat.le_refl H)
  have h := perCol_eq_iter hT hper htr d 0 (by omega)
  simpa [Nat.zero_mod, iter] using h.symm

private theorem perPair_add_period {T c0 P : Nat} (hloop : perPair T c0 P = perPair T c0 0) :
    ∀ d, perPair T c0 (d + P) = perPair T c0 d
  | 0 => by simpa using hloop
  | d + 1 => by
    rw [show d + 1 + P = (d + P) + 1 by omega]
    unfold perPair
    rw [perPair_add_period hloop d]

private theorem cnt_add_period (f : Nat → Bool) (P : Nat) (hper : ∀ d, f (d + P) = f d) :
    ∀ n, Rule30PeriodTwoMass.cnt f (n + P) =
      Rule30PeriodTwoMass.cnt f n + Rule30PeriodTwoMass.cnt f P := by
  have hadd : ∀ a b, Rule30PeriodTwoMass.cnt f (a + b) =
      Rule30PeriodTwoMass.cnt f a + Rule30PeriodTwoMass.cnt (fun d => f (a + d)) b := by
    intro a b
    induction b with
    | zero => simp [Rule30PeriodTwoMass.cnt]
    | succ b ih =>
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simp only [Rule30PeriodTwoMass.cnt, ih]
      omega
  intro n
  have h1 := hadd P n
  rw [Nat.add_comm P n] at h1
  rw [h1, Nat.add_comm]
  congr 1
  exact Rule30PeriodTwoMass.cnt_congr (fun d _ => by rw [Nat.add_comm P d]; exact hper d) n (Nat.le_refl n)

private theorem cnt_div_mod_period (f : Nat → Bool) {P : Nat} (_hP : 0 < P)
    (hper : ∀ d, f (d + P) = f d) (H : Nat) :
    Rule30PeriodTwoMass.cnt f H =
      (H / P) * Rule30PeriodTwoMass.cnt f P + Rule30PeriodTwoMass.cnt f (H % P) := by
  have hmul : ∀ q r, Rule30PeriodTwoMass.cnt f (q * P + r) =
      q * Rule30PeriodTwoMass.cnt f P + Rule30PeriodTwoMass.cnt f r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul, show q * P + P + r = (q * P + r) + P by omega,
          cnt_add_period f P hper (q * P + r), ih]
      omega
  have := hmul (H / P) (H % P)
  rw [show H / P * P + H % P = H by rw [Nat.mul_comm]; exact Nat.div_add_mod H P] at this
  exact this

private def orbitBitsLoop (T : Nat) (p : Nat × Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => p.1.testBit 0 :: orbitBitsLoop T (perStep T p) n

private theorem orbitBitsLoop_spec (T c0 : Nat) :
    ∀ n d, (orbitBitsLoop T (perPair T c0 d) n).length = n ∧
      ∀ k, k < n → (orbitBitsLoop T (perPair T c0 d) n).getD k false = (perCol T c0 (d + k)).testBit 0
  | 0, _ => ⟨rfl, fun _ hk => by omega⟩
  | n + 1, d => by
    have hstep : perStep T (perPair T c0 d) = perPair T c0 (d + 1) := rfl
    have ih := orbitBitsLoop_spec T c0 n (d + 1)
    dsimp only [orbitBitsLoop]
    rw [hstep]
    refine ⟨by simp [ih.1], fun k hk => ?_⟩
    cases k with
    | zero => rfl
    | succ k =>
      simpa [List.getD_cons_succ, show d + 1 + k = d + (k + 1) by omega] using ih.2 k (by omega)

private def checkOrbitLinearAux (P W Clo Chi : Nat) : List Bool → Nat → Nat → Bool
  | [], _, _ => true
  | bit :: rest, r, w =>
    decide (W * r ≤ P * w + Clo) &&
    decide (P * w ≤ W * r + Chi) &&
    checkOrbitLinearAux P W Clo Chi rest (r + 1) (w + if bit then 1 else 0)

private def checkOrbitSlope4Aux : List Bool → Nat → Nat → Bool
  | [], _, _ => true
  | bit :: rest, H, w =>
    (if Nat.ble 2 H then decide (H + 2 ≤ 4 * w) else true) &&
    checkOrbitSlope4Aux rest (H + 1) (w + if bit then 1 else 0)

private theorem checkOrbitLinearAux_spec (P W Clo Chi : Nat) (f : Nat → Bool) :
    ∀ (bs : List Bool) (pos : Nat),
      (∀ k, k < bs.length → bs.getD k false = f (pos + k)) →
      checkOrbitLinearAux P W Clo Chi bs pos (Rule30PeriodTwoMass.cnt f pos) = true →
      ∀ k, k < bs.length →
        W * (pos + k) ≤ P * Rule30PeriodTwoMass.cnt f (pos + k) + Clo ∧
        P * Rule30PeriodTwoMass.cnt f (pos + k) ≤ W * (pos + k) + Chi
  | [], _, _, _, _, hk => by simp at hk
  | bit :: rest, pos, hbs, hchk, k, hk => by
    unfold checkOrbitLinearAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hb0 : bit = f pos := by simpa using hbs 0 (by simp)
    cases k with
    | zero => simpa using hchk.1
    | succ k =>
      have hcnt : Rule30PeriodTwoMass.cnt f pos + (if bit then 1 else 0) =
          Rule30PeriodTwoMass.cnt f (pos + 1) := by
        rw [hb0]; rfl
      rw [hcnt] at hchk
      have ih := checkOrbitLinearAux_spec P W Clo Chi f rest (pos + 1)
        (fun i hi => by
          simpa [List.getD_cons_succ, show pos + 1 + i = pos + (i + 1) by omega] using
            hbs (i + 1) (by simp; omega))
        hchk.2 k (by simp at hk; omega)
      simpa [show pos + 1 + k = pos + (k + 1) by omega] using ih

private theorem checkOrbitSlope4Aux_spec (f : Nat → Bool) :
    ∀ (bs : List Bool) (pos : Nat),
      (∀ k, k < bs.length → bs.getD k false = f (pos + k)) →
      checkOrbitSlope4Aux bs pos (Rule30PeriodTwoMass.cnt f pos) = true →
      ∀ k, k < bs.length → 2 ≤ pos + k →
        (pos + k) + 2 ≤ 4 * Rule30PeriodTwoMass.cnt f (pos + k)
  | [], _, _, _, _, hk, _ => by simp at hk
  | bit :: rest, pos, hbs, hchk, k, hk, h2 => by
    unfold checkOrbitSlope4Aux at hchk
    simp only [Bool.and_eq_true] at hchk
    have hb0 : bit = f pos := by simpa using hbs 0 (by simp)
    cases k with
    | zero =>
      have hle : Nat.ble 2 pos = true := Nat.ble_eq.mpr (by omega)
      have h1 := hchk.1
      rw [hle] at h1
      simpa using of_decide_eq_true h1
    | succ k =>
      have hcnt : Rule30PeriodTwoMass.cnt f pos + (if bit then 1 else 0) =
          Rule30PeriodTwoMass.cnt f (pos + 1) := by
        rw [hb0]; rfl
      rw [hcnt] at hchk
      have ih := checkOrbitSlope4Aux_spec f rest (pos + 1)
        (fun i hi => by
          simpa [List.getD_cons_succ, show pos + 1 + i = pos + (i + 1) by omega] using
            hbs (i + 1) (by simp; omega))
        hchk.2 k (by simp at hk; omega) (by omega)
      simpa [show pos + 1 + k = pos + (k + 1) by omega] using ih

private def checkPeriodicOrbitLaw (T c0 P W Clo Chi : Nat) : Bool :=
  decide (0 < T) &&
  decide (2 ≤ P) &&
  decide (0 < W) &&
  decide (P ≤ 4 * W) &&
  decide (perPair T c0 P = perPair T c0 0) &&
  let bs := orbitBitsLoop T (perPair T c0 0) P
  decide (bs.count true = W) &&
  checkOrbitLinearAux P W Clo Chi bs 0 0 &&
  checkOrbitSlope4Aux (bs ++ bs) 0 0

private theorem count_true_eq_cnt (f : Nat → Bool) :
    ∀ (bs : List Bool) (pos : Nat),
      (∀ k, k < bs.length → bs.getD k false = f (pos + k)) →
      Rule30PeriodTwoMass.cnt f (pos + bs.length) =
        Rule30PeriodTwoMass.cnt f pos + bs.count true
  | [], pos, _ => by simp
  | bit :: rest, pos, hbs => by
    have hb0 : bit = f pos := by simpa using hbs 0 (by simp)
    have ih := count_true_eq_cnt f rest (pos + 1) (fun k hk => by
      simpa [List.getD_cons_succ, show pos + 1 + k = pos + (k + 1) by omega] using
        hbs (k + 1) (by simp; omega))
    simp only [List.length_cons, List.count_cons, beq_iff_eq]
    rw [show pos + (rest.length + 1) = (pos + 1) + rest.length by omega, ih]
    have hcnt : Rule30PeriodTwoMass.cnt f (pos + 1) =
        Rule30PeriodTwoMass.cnt f pos + if bit then 1 else 0 := by rw [hb0]; rfl
    rw [hcnt]
    cases bit
    · simp
    · simp; omega

private theorem periodic_wall_mass_law {T P W Clo Chi : Nat} {b : Nat → Bool}
    (hper : ∀ t, b (t + T) = b t)
    (hchk : checkPeriodicOrbitLaw T (packTrace T b) P W Clo Chi = true) :
    (∀ H Y : Nat, (∀ t, t < H → tr Y t = b t) →
      W * H ≤ P * Rule30PeriodTwoMass.wt H Y + Clo ∧
      P * Rule30PeriodTwoMass.wt H Y ≤ W * H + Chi ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y)) ∧
    (∀ Y : Nat, ∃ t, tr Y t ≠ b t) := by
  let c0 := packTrace T b
  let f : Nat → Bool := fun d => (perCol T c0 d).testBit 0
  unfold checkPeriodicOrbitLaw at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hT, hP2⟩, hWpos⟩, hP4W⟩, hloop⟩, ⟨hWcnt, hlin⟩, hsl4⟩
  have hP : 0 < P := by omega
  have hf_per : ∀ d, f (d + P) = f d := fun d => by
    dsimp only [f, perCol]
    rw [perPair_add_period hloop d]
  obtain ⟨hbs_len, hbs_get⟩ := orbitBitsLoop_spec T c0 P 0
  have hW_eq : Rule30PeriodTwoMass.cnt f P = W := by
    have hc := count_true_eq_cnt f (orbitBitsLoop T (perPair T c0 0) P) 0
      (fun k hk => by simpa [f] using hbs_get k (by rw [hbs_len] at hk; exact hk))
    rw [hbs_len, Nat.zero_add, hWcnt] at hc
    simpa [Rule30PeriodTwoMass.cnt] using hc
  have hlin_r : ∀ r, r < P →
      W * r ≤ P * Rule30PeriodTwoMass.cnt f r + Clo ∧
      P * Rule30PeriodTwoMass.cnt f r ≤ W * r + Chi := by
    intro r hr
    have := checkOrbitLinearAux_spec P W Clo Chi f (orbitBitsLoop T (perPair T c0 0) P) 0
      (fun k hk => by simpa [f] using hbs_get k (by rw [hbs_len] at hk; exact hk))
      hlin r (by rw [hbs_len]; exact hr)
    simpa using this
  have hsl4_2P : ∀ H, H < 2 * P → 2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.cnt f H := by
    intro H hH h2
    let bs := orbitBitsLoop T (perPair T c0 0) P
    have hlen2 : (bs ++ bs).length = 2 * P := by rw [List.length_append, hbs_len]; omega
    have hget2 : ∀ k, k < (bs ++ bs).length → (bs ++ bs).getD k false = f (0 + k) := by
      intro k hk
      rw [hlen2] at hk
      rw [Nat.zero_add, List.getD_eq_getElem?_getD]
      by_cases hlt : k < P
      · rw [List.getElem?_append_left (by rw [hbs_len]; exact hlt), ← List.getD_eq_getElem?_getD]
        simpa [f] using hbs_get k hlt
      · rw [List.getElem?_append_right (by rw [hbs_len]; omega), hbs_len,
            ← List.getD_eq_getElem?_getD]
        have h1 := hbs_get (k - P) (by omega)
        simp only [Nat.zero_add] at h1
        rw [h1]
        have h2' := hf_per (k - P)
        rw [show k - P + P = k by omega] at h2'
        exact h2'.symm
    have := checkOrbitSlope4Aux_spec f (bs ++ bs) 0 hget2 hsl4 H (by rw [hlen2]; exact hH) (by omega)
    simpa using this
  have hmain : ∀ H Y : Nat, (∀ t, t < H → tr Y t = b t) →
      W * H ≤ P * Rule30PeriodTwoMass.wt H Y + Clo ∧
      P * Rule30PeriodTwoMass.wt H Y ≤ W * H + Chi ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) := by
    intro H Y htr
    rw [wt_eq_cnt_perCol hT hper htr]
    change W * H ≤ P * Rule30PeriodTwoMass.cnt f H + Clo ∧
      P * Rule30PeriodTwoMass.cnt f H ≤ W * H + Chi ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.cnt f H)
    have hdm := cnt_div_mod_period f hP hf_per H
    rw [hW_eq] at hdm
    have hH_eq : H = (H / P) * P + H % P := by rw [Nat.mul_comm]; exact (Nat.div_add_mod H P).symm
    obtain ⟨hlo, hhi⟩ := hlin_r (H % P) (Nat.mod_lt H hP)
    refine ⟨?_, ?_, ?_⟩
    · rw [hdm]
      have hWH : W * H = (H / P) * (P * W) + W * (H % P) := by
        conv => lhs; rw [hH_eq]
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm W P]
      have hPwt : P * (H / P * W + Rule30PeriodTwoMass.cnt f (H % P)) =
          (H / P) * (P * W) + P * Rule30PeriodTwoMass.cnt f (H % P) := by
        rw [Nat.mul_add, Nat.mul_left_comm]
      omega
    · rw [hdm]
      have hWH : W * H = (H / P) * (P * W) + W * (H % P) := by
        conv => lhs; rw [hH_eq]
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm W P]
      have hPwt : P * (H / P * W + Rule30PeriodTwoMass.cnt f (H % P)) =
          (H / P) * (P * W) + P * Rule30PeriodTwoMass.cnt f (H % P) := by
        rw [Nat.mul_add, Nat.mul_left_comm]
      omega
    · intro h2
      by_cases hlt : H < 2 * P
      · exact hsl4_2P H hlt h2
      · have hq1 : 1 ≤ H / P := by
          have := Nat.div_le_div_right (c := P) (show 2 * P ≤ H by omega)
          rw [Nat.mul_div_cancel _ hP] at this
          omega
        let H0 := P + H % P
        have hH0_lt : H0 < 2 * P := by have := Nat.mod_lt H hP; omega
        have hH0_ge2 : 2 ≤ H0 := by omega
        have hbase := hsl4_2P H0 hH0_lt hH0_ge2
        have hcnt0 : Rule30PeriodTwoMass.cnt f H0 = W + Rule30PeriodTwoMass.cnt f (H % P) := by
          dsimp only [H0]
          rw [Nat.add_comm, cnt_add_period f P hf_per (H % P), hW_eq, Nat.add_comm]
        rw [hcnt0] at hbase
        rw [hdm]
        have hstep_mul : (H / P - 1) * P ≤ (H / P - 1) * (4 * W) := Nat.mul_le_mul_left _ hP4W
        have hH_split : H = (H / P - 1) * P + H0 := by
          dsimp only [H0]
          have : (H / P - 1) * P + P = (H / P) * P := by
            conv => rhs; rw [show H / P = (H / P - 1) + 1 by omega]
            rw [Nat.succ_mul]
          omega
        have hW_split : H / P * W = (H / P - 1) * W + W := by
          conv => lhs; rw [show H / P = (H / P - 1) + 1 by omega]
          rw [Nat.succ_mul]
        rw [hW_split]
        conv => lhs; rw [hH_split]
        have h4mul : 4 * ((H / P - 1) * W + W + Rule30PeriodTwoMass.cnt f (H % P)) =
            (H / P - 1) * (4 * W) + 4 * (W + Rule30PeriodTwoMass.cnt f (H % P)) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm]
          omega
        omega
  refine ⟨hmain, fun Y => ?_⟩
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ t, tr Y t = b t := fun t =>
    Classical.byContradiction fun hne => hno ⟨t, hne⟩
  have hY_lt : Y < 2 ^ Y := Nat.lt_two_pow_self
  let H := P * Y + Clo + 1
  have hwt_le : Rule30PeriodTwoMass.wt H Y ≤ Y := by
    have hconst : ∀ n, Y ≤ n → Rule30PeriodTwoMass.wt n Y = Rule30PeriodTwoMass.wt Y Y := by
      intro n hn
      induction n with
      | zero =>
        have hY0 : Y = 0 := by omega
        rw [hY0]
      | succ n ih =>
        by_cases heq : n + 1 = Y
        · rw [heq]
        · have hle : Y ≤ n := by omega
          show Rule30PeriodTwoMass.wt n Y + (if Y.testBit n then 1 else 0) = _
          rw [testBit_zero_of_lt_pow2 hY_lt hle, ih hle]
          simp
    have hHY : Y ≤ H := by
      have : 1 * Y ≤ P * Y := Nat.mul_le_mul_right Y hP
      omega
    rw [hconst H hHY]
    exact Rule30PeriodTwoMass.cnt_le Y.testBit Y
  have hlow := (hmain H Y (fun t _ => hall t)).1
  have hWH : H ≤ W * H := by
    have := Nat.mul_le_mul_right H hWpos
    simpa using this
  have hPwt : P * Rule30PeriodTwoMass.wt H Y ≤ P * Y := Nat.mul_le_mul_left P hwt_le
  omega

private theorem chk_orbit_gate5 :
    checkPeriodicOrbitLaw 10 (packTrace 10 (fun t => decide (t % 10 != 0))) 155 68 294 520 = true := by
  decide +kernel

private theorem chk_orbit_pureGap2 :
    checkPeriodicOrbitLaw 4 (packTrace 4 (fun t => decide (t % 4 != 0))) 7 3 3 5 = true := by
  decide +kernel

private theorem chk_orbit_pureGap3 :
    checkPeriodicOrbitLaw 6 (packTrace 6 (fun t => decide (t % 6 != 0))) 84 43 201 200 = true := by
  decide +kernel

/-- Exact Periodic-Gate Mass Law for `gate5` (`[5]^∞`, `T = 10`, Density `68/155`):
every finite seed `Y : Nat` whose wall trace agrees with `Rule30GapBarrier`'s period-`5` gate
`b t = decide (t % 10 != 0)` for `H` steps obeys the exact two-sided linear mass law
`68 * H ≤ 155 * wt H Y + 294` and `155 * wt H Y ≤ 68 * H + 520`, as well as the all-horizon
slope-4 mass floor `H + 2 ≤ 4 * wt H Y` for all `H ≥ 2`. -/
theorem gate5_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = decide (t % 10 != 0)) →
      68 * H ≤ 155 * Rule30PeriodTwoMass.wt H Y + 294 ∧
      155 * Rule30PeriodTwoMass.wt H Y ≤ 68 * H + 520 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (periodic_wall_mass_law (T := 10) (b := fun t => decide (t % 10 != 0))
    (fun t => by simp [Nat.add_mod_right]) chk_orbit_gate5).1

/-- No Finite Seed Realizes `gate5` Forever (`no_finite_seed_gate5`):
elementary corollary of `gate5_mass_law` (linear mass density `68/155 > 0`). -/
theorem no_finite_seed_gate5 : ∀ Y : Nat, ∃ t, tr Y t ≠ decide (t % 10 != 0) :=
  (periodic_wall_mass_law (T := 10) (b := fun t => decide (t % 10 != 0))
    (fun t => by simp [Nat.add_mod_right]) chk_orbit_gate5).2

/-- Exact Periodic-Gate Mass Law for Pure Gap `2` (`[2]^∞`, `T = 4`, Density `3/7`):
every finite seed `Y : Nat` following `b t = decide (t % 4 != 0)` for `H` steps obeys
`3 * H ≤ 7 * wt H Y + 3`, `7 * wt H Y ≤ 3 * H + 5`, and `H + 2 ≤ 4 * wt H Y` (`H ≥ 2`). -/
theorem pureGap2_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = decide (t % 4 != 0)) →
      3 * H ≤ 7 * Rule30PeriodTwoMass.wt H Y + 3 ∧
      7 * Rule30PeriodTwoMass.wt H Y ≤ 3 * H + 5 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (periodic_wall_mass_law (T := 4) (b := fun t => decide (t % 4 != 0))
    (fun t => by simp [Nat.add_mod_right]) chk_orbit_pureGap2).1

/-- No Finite Seed Realizes Pure Gap `2` Forever (`no_finite_seed_pureGap2`). -/
theorem no_finite_seed_pureGap2 : ∀ Y : Nat, ∃ t, tr Y t ≠ decide (t % 4 != 0) :=
  (periodic_wall_mass_law (T := 4) (b := fun t => decide (t % 4 != 0))
    (fun t => by simp [Nat.add_mod_right]) chk_orbit_pureGap2).2

/-- Exact Periodic-Gate Mass Law for Pure Gap `3` (`[3]^∞`, `T = 6`, Density `43/84`):
every finite seed `Y : Nat` following `b t = decide (t % 6 != 0)` for `H` steps obeys
`43 * H ≤ 84 * wt H Y + 201`, `84 * wt H Y ≤ 43 * H + 200`, and `H + 2 ≤ 4 * wt H Y` (`H ≥ 2`). -/
theorem pureGap3_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = decide (t % 6 != 0)) →
      43 * H ≤ 84 * Rule30PeriodTwoMass.wt H Y + 201 ∧
      84 * Rule30PeriodTwoMass.wt H Y ≤ 43 * H + 200 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (periodic_wall_mass_law (T := 6) (b := fun t => decide (t % 6 != 0))
    (fun t => by simp [Nat.add_mod_right]) chk_orbit_pureGap3).1

/-- No Finite Seed Realizes Pure Gap `3` Forever (`no_finite_seed_pureGap3`). -/
theorem no_finite_seed_pureGap3 : ∀ Y : Nat, ∃ t, tr Y t ≠ decide (t % 6 != 0) :=
  (periodic_wall_mass_law (T := 6) (b := fun t => decide (t % 6 != 0))
    (fun t => by simp [Nat.add_mod_right]) chk_orbit_pureGap3).2

end Rule30PeriodTwoQuintupleExclusions
end Ruliology.CellularAutomata
