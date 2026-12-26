module

public import Ruliology.CellularAutomata.Rule30Certificates.OrderSixWalsh
public import Ruliology.CellularAutomata.Rule30OneStepWalshBarriers

/-!
# Order-6 one-step Walsh coboundary, minimum-width duals, and pair-block syzygies

Extends `Rule30OneStepWalshBarriers` with three components using the certificates of
`Rule30Certificates.OrderSixWalsh`. `Rule30Prize.Problem2` remains open.

- Certified staircase witnesses for orders `2`, `3`, and `6`: `psi2` on `[-1, 3]` (scale `1`,
  bound `4`), `psi3` on `[-1, 5]` (scale `1`, bound `11`), and `psi6` on `[-1, 11]` (scale `1`,
  bound `287320`), proved via soundness of the packed lane-parallel Walsh-Hadamard transform.
- Farkas-Parseval dual impossibility theorems for orders `2` through `6`: no one-step coboundary
  of nonzero scale with potential supported on `[0, m - 1]` and `m ≤ 2 * d - 2` annihilates all
  Walsh coefficients below weight `d` (`no_coboundary_le_width_of_dual_witness`,
  `no_order_two_coboundary_width_le_two` through `no_order_six_coboundary_width_le_ten`).
- Singleton-and-pair gap-3 zero-column syzygies: generalizing `Rule30OneStepWalshBarriers.Gap3`,
  for any mixed sequence `R` of singletons and adjacent pairs separated by gaps of at least `3`,
  the one-step difference `spinProd R ∘ stepCfg - spinProd R` has pure Walsh order at least
  `R.length` (`pairGap3_step_order_preserved`, `pairGap3_zero_walsh_column`,
  `pairGap3_coboundary_gauge_invariance`).
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30OrderSixWalsh

open Rule30Jen Rule30Prize Rule30Realization
open Rule30CurtisHedlundShift (stepCfg)
open Rule30FixedWalsh (spin timeSum centerSpin)
open Rule30OneStepWalshBarriers

/-! ## 1. Soundness of packed lane-parallel FWHT checks -/

private def lanePow (lb w : Nat) : Nat :=
  2 ^ (lb * 2 ^ w)

private theorem lanePow_zero (lb : Nat) : lanePow lb 0 = 2 ^ lb := by
  simp [lanePow]

private theorem lanePow_succ (lb w : Nat) : lanePow lb (w + 1) = lanePow lb w * lanePow lb w := by
  unfold lanePow
  rw [← Nat.pow_add]
  congr 1
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private theorem shiftLeft_lane_eq (lb w : Nat) : 1 <<< (lb * (1 <<< w)) = lanePow lb w := by
  simp only [Nat.shiftLeft_eq, Nat.one_mul, lanePow]

private theorem pMod0_eq_lanePow0 : pMod0 = lanePow 64 0 := by
  decide

private def repOne (lb : Nat) : Nat → Nat
  | 0 => 1
  | w + 1 =>
    let r := repOne lb w
    r + r * lanePow lb w

private theorem pRep_eq_repOne_step {w r s : Nat} (hr : r = repOne 64 w)
    (hs : s = 64 * (1 <<< w)) :
    r + (r <<< s) = repOne 64 (w + 1) := by
  rw [hr, hs, repOne, Nat.shiftLeft_eq]
  congr 1
  congr 1
  rw [Nat.shiftLeft_eq, Nat.one_mul, lanePow]

private theorem pRep0_eq : pRep0 = repOne 64 0 := rfl
private theorem pRep1_eq : pRep1 = repOne 64 1 := by
  unfold pRep1; exact pRep_eq_repOne_step pRep0_eq (by decide)
private theorem pRep2_eq : pRep2 = repOne 64 2 := by
  unfold pRep2; exact pRep_eq_repOne_step pRep1_eq (by decide)
private theorem pRep3_eq : pRep3 = repOne 64 3 := by
  unfold pRep3; exact pRep_eq_repOne_step pRep2_eq (by decide)
private theorem pRep4_eq : pRep4 = repOne 64 4 := by
  unfold pRep4; exact pRep_eq_repOne_step pRep3_eq (by decide)
private theorem pRep5_eq : pRep5 = repOne 64 5 := by
  unfold pRep5; exact pRep_eq_repOne_step pRep4_eq (by decide)
private theorem pRep6_eq : pRep6 = repOne 64 6 := by
  unfold pRep6; exact pRep_eq_repOne_step pRep5_eq (by decide)
private theorem pRep7_eq : pRep7 = repOne 64 7 := by
  unfold pRep7; exact pRep_eq_repOne_step pRep6_eq (by decide)
private theorem pRep8_eq : pRep8 = repOne 64 8 := by
  unfold pRep8; exact pRep_eq_repOne_step pRep7_eq (by decide)
private theorem pRep9_eq : pRep9 = repOne 64 9 := by
  unfold pRep9; exact pRep_eq_repOne_step pRep8_eq (by decide)
private theorem pRep10_eq : pRep10 = repOne 64 10 := by
  unfold pRep10; exact pRep_eq_repOne_step pRep9_eq (by decide)
private theorem pRep11_eq : pRep11 = repOne 64 11 := by
  unfold pRep11; exact pRep_eq_repOne_step pRep10_eq (by decide)
private theorem pRep12_eq : pRep12 = repOne 64 12 := by
  unfold pRep12; exact pRep_eq_repOne_step pRep11_eq (by decide)

private theorem pRepAt_eq_repOne {w : Nat} (hw : w ≤ 12) : pRepAt w = repOne 64 w := by
  match w with
  | 0 => exact pRep0_eq
  | 1 => exact pRep1_eq
  | 2 => exact pRep2_eq
  | 3 => exact pRep3_eq
  | 4 => exact pRep4_eq
  | 5 => exact pRep5_eq
  | 6 => exact pRep6_eq
  | 7 => exact pRep7_eq
  | 8 => exact pRep8_eq
  | 9 => exact pRep9_eq
  | 10 => exact pRep10_eq
  | 11 => exact pRep11_eq
  | 12 => exact pRep12_eq
  | n + 13 => omega

private def AbsLt (B : Nat) : {w : Nat} → Vec w → Prop
  | 0, .leaf z => -(B : Int) < z ∧ z < (B : Int)
  | _ + 1, .node l r => AbsLt B l ∧ AbsLt B r

private theorem absLt_of_min_max {w B : Nat} (v : Vec w)
    (hmin : -(B : Int) < Vec.minVal v) (hmax : Vec.maxVal v < (B : Int)) : AbsLt B v := by
  induction v with
  | leaf z => exact ⟨hmin, hmax⟩
  | node l r ihl ihr =>
    simp only [Vec.minVal, Vec.maxVal] at hmin hmax
    exact ⟨ihl (by omega) (by omega), ihr (by omega) (by omega)⟩

private theorem absLt_add {w B1 B2 : Nat} {u v : Vec w}
    (hu : AbsLt B1 u) (hv : AbsLt B2 v) : AbsLt (B1 + B2) (Vec.add u v) := by
  induction w with
  | zero =>
    cases u; cases v; simp only [AbsLt, Vec.add] at hu hv ⊢; omega
  | succ w ih =>
    cases u; cases v
    exact ⟨ih hu.1 hv.1, ih hu.2 hv.2⟩

private theorem absLt_sub {w B1 B2 : Nat} {u v : Vec w}
    (hu : AbsLt B1 u) (hv : AbsLt B2 v) : AbsLt (B1 + B2) (Vec.sub u v) := by
  induction w with
  | zero =>
    cases u; cases v; simp only [AbsLt, Vec.sub] at hu hv ⊢; omega
  | succ w ih =>
    cases u; cases v
    exact ⟨ih hu.1 hv.1, ih hu.2 hv.2⟩

private theorem absLt_fwht {w B : Nat} {v : Vec w} (hv : AbsLt B v) :
    AbsLt (B * 2 ^ w) (Vec.fwht v) := by
  induction w with
  | zero =>
    cases v; simpa [Vec.fwht] using hv
  | succ w ih =>
    cases v with | node l r =>
    have hfl := ih hv.1
    have hfr := ih hv.2
    have hpow : B * 2 ^ w + B * 2 ^ w = B * 2 ^ (w + 1) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    refine ⟨?_, ?_⟩
    · simpa [hpow] using absLt_add hfl hfr
    · simpa [hpow] using absLt_sub hfl hfr

private def packBias (lb B : Nat) : {w : Nat} → Vec w → Nat
  | 0, .leaf z => (z + (B : Int)).toNat
  | w + 1, .node l r => packBias lb B l + packBias lb B r * lanePow lb w

private theorem lanePow_mono {lb a b : Nat} (hab : a ≤ b) : lanePow lb a ≤ lanePow lb b := by
  unfold lanePow
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left lb (Nat.pow_le_pow_right (by decide) hab))

private theorem packBias_lt {lb w B : Nat} {v : Vec w}
    (hv : AbsLt B v) (hB : 2 * B ≤ lanePow lb 0) : packBias lb B v < lanePow lb w := by
  induction w with
  | zero =>
    cases v with | leaf z =>
    simp only [AbsLt, packBias] at hv ⊢
    omega
  | succ w ih =>
    cases v with | node l r =>
    have hl := ih hv.1
    have hr := ih hv.2
    rw [packBias, lanePow_succ]
    have h1 : packBias lb B l + packBias lb B r * lanePow lb w <
        lanePow lb w + packBias lb B r * lanePow lb w := Nat.add_lt_add_right hl _
    have h2 : lanePow lb w + packBias lb B r * lanePow lb w =
        (packBias lb B r + 1) * lanePow lb w := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have h3 : (packBias lb B r + 1) * lanePow lb w ≤ lanePow lb w * lanePow lb w :=
      Nat.mul_le_mul_right (lanePow lb w) hr
    omega

private theorem packBias_add {lb w B1 B2 : Nat} {u v : Vec w}
    (hu : AbsLt B1 u) (hv : AbsLt B2 v) :
    packBias lb (B1 + B2) (Vec.add u v) = packBias lb B1 u + packBias lb B2 v := by
  induction w with
  | zero =>
    cases u; cases v; simp only [AbsLt, Vec.add, packBias] at hu hv ⊢; omega
  | succ w ih =>
    cases u; cases v
    simp only [packBias, Vec.add, ih hu.1 hv.1, ih hu.2 hv.2, Nat.add_mul]
    omega

private theorem packBias_sub_eq {lb w B : Nat} {u v : Vec w}
    (hu : AbsLt B u) (hv : AbsLt B v) :
    packBias lb (B + B) (Vec.sub u v) + packBias lb B v =
      packBias lb B u + (B + B) * repOne lb w := by
  induction w with
  | zero =>
    cases u; cases v; simp only [AbsLt, Vec.sub, packBias, repOne] at hu hv ⊢; omega
  | succ w ih =>
    cases u; cases v
    have ihl := ih hu.1 hv.1
    have ihr := ih hu.2 hv.2
    simp only [packBias, Vec.sub, repOne]
    have hmul :
        (packBias lb (B + B) _ + packBias lb B _) * lanePow lb w =
          (packBias lb B _ + (B + B) * repOne lb w) * lanePow lb w :=
      congrArg (· * lanePow lb w) ihr
    rw [Nat.add_mul, Nat.add_mul] at hmul
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega

private theorem pFwhtPacked_eq_packBias {w : Nat} (hw : w ≤ 13) (B : Nat) (v : Vec w)
    (hv : AbsLt B v) (hB : 2 * (B * 2 ^ w) ≤ lanePow 64 0) :
    pFwhtPacked B v = packBias 64 (B * 2 ^ w) (Vec.fwht v) := by
  induction w with
  | zero =>
    cases v; simp [pFwhtPacked, packBias, Vec.fwht]
  | succ w ih =>
    cases v with | node l r =>
    have hBw_le : 2 * (B * 2 ^ w) ≤ lanePow 64 0 := by
      have : B * 2 ^ w ≤ B * 2 ^ (w + 1) :=
        Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hfl_eq := ih (by omega) l hv.1 hBw_le
    have hfr_eq := ih (by omega) r hv.2 hBw_le
    have hfl_bd : AbsLt (B * 2 ^ w) (Vec.fwht l) := absLt_fwht hv.1
    have hfr_bd : AbsLt (B * 2 ^ w) (Vec.fwht r) := absLt_fwht hv.2
    have hpow : B * 2 ^ w + B * 2 ^ w = B * 2 ^ (w + 1) := by
      rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    have hadd_eq : packBias 64 (B * 2 ^ (w + 1)) (Vec.add (Vec.fwht l) (Vec.fwht r)) =
        packBias 64 (B * 2 ^ w) (Vec.fwht l) + packBias 64 (B * 2 ^ w) (Vec.fwht r) := by
      simpa [hpow] using packBias_add (lb := 64) hfl_bd hfr_bd
    have hsub_rel := packBias_sub_eq (lb := 64) hfl_bd hfr_bd
    rw [hpow] at hsub_rel
    have hsub_eq : packBias 64 (B * 2 ^ (w + 1)) (Vec.sub (Vec.fwht l) (Vec.fwht r)) =
        (packBias 64 (B * 2 ^ w) (Vec.fwht l) + (B * 2 ^ (w + 1)) * repOne 64 w) -
          packBias 64 (B * 2 ^ w) (Vec.fwht r) := by
      omega
    simp only [pFwhtPacked, Vec.fwht, packBias]
    rw [hfl_eq, hfr_eq, pRepAt_eq_repOne (by omega), Nat.shiftLeft_eq _ (64 * (1 <<< w))]
    rw [show 2 ^ (64 * (1 <<< w)) = lanePow 64 w by simp [Nat.shiftLeft_eq, lanePow]]
    have hbw2 : (2 * B) <<< w = B * 2 ^ (w + 1) := by
      rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_two, Nat.two_mul, Nat.add_mul, Nat.mul_add]
    rw [hbw2, hadd_eq, hsub_eq]

private theorem allLowZero_zero {w : Nat} (f : Vec w) : allLowZero 0 f = true := by
  cases f <;> rfl

private theorem lanePow_pos (lb w : Nat) : 0 < lanePow lb w := by
  unfold lanePow
  exact Nat.pow_pos (by decide : 0 < 2)

private theorem allLowZero_of_checkLowPacked (lb bias : Nat) :
    (d w : Nat) → (f : Vec w) → AbsLt bias f → 2 * bias ≤ lanePow lb 0 →
    checkLowPacked lb bias d w (packBias lb bias f) = true → allLowZero d f = true
  | 0, _, f, _, _, _ => allLowZero_zero f
  | _ + 1, 0, .leaf z, hf, _, hchk => by
    simp only [checkLowPacked, packBias, beq_iff_eq] at hchk
    simp only [AbsLt] at hf
    simp only [allLowZero, beq_iff_eq]
    omega
  | d + 1, w + 1, .node l r, hf, hB, hchk => by
    simp only [checkLowPacked, Bool.and_eq_true, packBias] at hchk
    rw [shiftLeft_lane_eq] at hchk
    have hl_lt : packBias lb bias l < lanePow lb w := packBias_lt hf.1 hB
    have hlo : (packBias lb bias l + packBias lb bias r * lanePow lb w) % lanePow lb w =
        packBias lb bias l := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl_lt]
    have hhi : (packBias lb bias l + packBias lb bias r * lanePow lb w) / lanePow lb w =
        packBias lb bias r := by
      rw [Nat.add_mul_div_right _ _ (lanePow_pos lb w),
        Nat.div_eq_of_lt hl_lt, Nat.zero_add]
    simp only [Nat.shiftRight_eq_div_pow] at hchk
    rw [show 2 ^ (lb * (1 <<< w)) = lanePow lb w by simp [Nat.shiftLeft_eq, lanePow]] at hchk
    rw [hlo, hhi] at hchk
    simp only [allLowZero, Bool.and_eq_true]
    exact ⟨allLowZero_of_checkLowPacked lb bias (d + 1) w l hf.1 hB hchk.1,
           allLowZero_of_checkLowPacked lb bias d w r hf.2 hB hchk.2⟩

private theorem allHighZero_of_checkHighPacked (lb bias : Nat) :
    (d w : Nat) → (f : Vec w) → AbsLt bias f → 2 * bias ≤ lanePow lb 0 →
    checkHighPacked lb bias d w (packBias lb bias f) = true → allHighZero d f = true
  | 0, 0, .leaf z, hf, _, hchk => by
    simp only [checkHighPacked, packBias, beq_iff_eq] at hchk
    simp only [AbsLt] at hf
    simp only [allHighZero, beq_iff_eq]
    omega
  | 0, w + 1, .node l r, hf, hB, hchk => by
    simp only [checkHighPacked, Bool.and_eq_true, packBias] at hchk
    rw [shiftLeft_lane_eq] at hchk
    have hl_lt : packBias lb bias l < lanePow lb w := packBias_lt hf.1 hB
    have hlo : (packBias lb bias l + packBias lb bias r * lanePow lb w) % lanePow lb w =
        packBias lb bias l := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl_lt]
    have hhi : (packBias lb bias l + packBias lb bias r * lanePow lb w) / lanePow lb w =
        packBias lb bias r := by
      rw [Nat.add_mul_div_right _ _ (lanePow_pos lb w),
        Nat.div_eq_of_lt hl_lt, Nat.zero_add]
    simp only [Nat.shiftRight_eq_div_pow] at hchk
    rw [show 2 ^ (lb * (1 <<< w)) = lanePow lb w by simp [Nat.shiftLeft_eq, lanePow]] at hchk
    rw [hlo, hhi] at hchk
    simp only [allHighZero, Bool.and_eq_true]
    exact ⟨allHighZero_of_checkHighPacked lb bias 0 w l hf.1 hB hchk.1,
           allHighZero_of_checkHighPacked lb bias 0 w r hf.2 hB hchk.2⟩
  | _ + 1, 0, .leaf _, _, _, _ => rfl
  | d + 1, w + 1, .node l r, hf, hB, hchk => by
    simp only [checkHighPacked, Bool.and_eq_true, packBias] at hchk
    rw [shiftLeft_lane_eq] at hchk
    have hl_lt : packBias lb bias l < lanePow lb w := packBias_lt hf.1 hB
    have hlo : (packBias lb bias l + packBias lb bias r * lanePow lb w) % lanePow lb w =
        packBias lb bias l := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl_lt]
    have hhi : (packBias lb bias l + packBias lb bias r * lanePow lb w) / lanePow lb w =
        packBias lb bias r := by
      rw [Nat.add_mul_div_right _ _ (lanePow_pos lb w),
        Nat.div_eq_of_lt hl_lt, Nat.zero_add]
    simp only [Nat.shiftRight_eq_div_pow] at hchk
    rw [show 2 ^ (lb * (1 <<< w)) = lanePow lb w by simp [Nat.shiftLeft_eq, lanePow]] at hchk
    rw [hlo, hhi] at hchk
    simp only [allHighZero, Bool.and_eq_true]
    exact ⟨allHighZero_of_checkHighPacked lb bias (d + 1) w l hf.1 hB hchk.1,
           allHighZero_of_checkHighPacked lb bias d w r hf.2 hB hchk.2⟩

private theorem absLt_mono {w B1 B2 : Nat} {v : Vec w} (h : B1 ≤ B2) (hv : AbsLt B1 v) :
    AbsLt B2 v := by
  induction v with
  | leaf z => simp only [AbsLt] at hv ⊢; omega
  | node _ _ ihl ihr => exact ⟨ihl hv.1, ihr hv.2⟩

private theorem absLt_padLeft {w B : Nat} {v : Vec w} (hv : AbsLt B v) : AbsLt B (padLeft v) :=
  ⟨hv, hv⟩

private theorem absLt_padRight {w B : Nat} {v : Vec w} (hv : AbsLt B v) : AbsLt B (padRight v) := by
  induction v with
  | leaf _ => exact ⟨hv, hv⟩
  | node _ _ ihl ihr => exact ⟨ihl hv.1, ihr hv.2⟩

private theorem absLt_constVec (w B : Nat) (c : Int) (hc : -(B : Int) < c ∧ c < (B : Int)) :
    AbsLt B (constVec w c) := by
  induction w with
  | zero => exact hc
  | succ _ ih => exact ⟨ih, ih⟩

private theorem absLt_spin0Vec (m : Nat) : AbsLt 2 (spin0Vec 1 m) :=
  absLt_padLeft ⟨absLt_constVec m 2 1 (by omega), absLt_constVec m 2 (-1) (by omega)⟩

private theorem absLt_pullStepAux {m B : Nat} {psi : Vec m} (a b : Bool) (hpsi : AbsLt B psi) :
    AbsLt B (pullStepAux psi a b) := by
  induction m generalizing a b with
  | zero => cases psi; exact hpsi
  | succ _ ih =>
    cases psi with | node l r =>
    exact ⟨ih b false (by cases rule a b false; exact hpsi.1; exact hpsi.2),
           ih b true (by cases rule a b true; exact hpsi.1; exact hpsi.2)⟩

private theorem absLt_pullStep {m B : Nat} {psi : Vec m} (hpsi : AbsLt B psi) :
    AbsLt B (pullStep psi) :=
  ⟨⟨absLt_pullStepAux false false hpsi, absLt_pullStepAux false true hpsi⟩,
   ⟨absLt_pullStepAux true false hpsi, absLt_pullStepAux true true hpsi⟩⟩

private theorem psi6_low_zero : allLowZero 6 (Vec.fwht (coboundaryVec S6 psi6)) = true := by
  have hpsi_bd : AbsLt 143661 psi6 :=
    absLt_of_min_max psi6 (by rw [psi6_min]; omega) (by rw [psi6_max]; omega)
  have hcob_raw : AbsLt (2 + 143661 + 143661) (coboundaryVec S6 psi6) := by
    rw [coboundaryVec, show S6 = 1 by rfl]
    exact absLt_sub (absLt_add (absLt_spin0Vec 11) (absLt_pullStep hpsi_bd))
      (absLt_padLeft (absLt_padRight hpsi_bd))
  have habs : AbsLt 524288 (coboundaryVec S6 psi6) := absLt_mono (by omega) hcob_raw
  have hB : 2 * (524288 * 2 ^ 13) ≤ lanePow 64 0 := by
    rw [← pMod0_eq_lanePow0]; decide
  have heq := pFwhtPacked_eq_packBias (w := 13) (by omega) 524288 (coboundaryVec S6 psi6) habs hB
  have hchk := psi6_packed_ok
  rw [show (524288 : Nat) <<< 13 = 524288 * 2 ^ 13 by rw [Nat.shiftLeft_eq]] at hchk
  rw [heq] at hchk
  exact allLowZero_of_checkLowPacked 64 (524288 * 2 ^ 13) 6 13 _ (absLt_fwht habs) hB hchk

private theorem dual6_high_zero : allHighZero 6 (Vec.fwht physDual6) = true := by
  have hmin : -((17179869184 : Nat) : Int) < Vec.minVal physDual6 := by
    simpa using (of_decide_eq_true dual6_min_gt)
  have hmax : Vec.maxVal physDual6 < ((17179869184 : Nat) : Int) := by
    simpa using (of_decide_eq_true dual6_max_lt)
  have habs := absLt_of_min_max _ hmin hmax
  have hB : 2 * (17179869184 * 2 ^ 12) ≤ lanePow 64 0 := by
    rw [← pMod0_eq_lanePow0]; decide
  have heq := pFwhtPacked_eq_packBias (w := 12) (by omega) 17179869184 physDual6 habs hB
  have hchk := dual6_high_packed_ok
  rw [show (17179869184 : Nat) <<< 12 = 17179869184 * 2 ^ 12 by rw [Nat.shiftLeft_eq]] at hchk
  rw [heq] at hchk
  exact allHighZero_of_checkHighPacked 64 (17179869184 * 2 ^ 12) 6 12 _ (absLt_fwht habs) hB hchk

/-! ## 2. Certified order-2, order-3, and order-6 coboundary witnesses -/

/-- One-step 5-site order-2 coboundary score on the center column (window `[-1, 3]`, scale `1`). -/
def score2 (s n : Nat) : Int :=
  trajCoboundarySum 1 psi2 seed s n

/-- Every Walsh-Fourier coefficient of the 5-site observable of Hamming weight `< 2` vanishes. -/
theorem five_site_order_two_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 5 mask (-1) < 2) :
    walshInner (coboundaryVec 1 psi2) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi2_low_zero mask (-1) hw

/-- Telescoping bound for `score2`: endpoint error is at most `4`. -/
theorem five_site_order_two_telescoping (s n : Nat) :
    (score2 s n - centerSpin s n).natAbs ≤ 4 := by
  have h := trajCoboundarySum_bound 1 psi2 seed s n
  have heq : spinSum (fun t => evol seed t 0) s n = centerSpin s n := by
    congr 1; funext t; rw [evol_seed]; rfl
  rw [heq, Int.one_mul, psi2_max, psi2_min] at h
  exact h

/-- `Problem2` holds if and only if the 5-site order-2 coboundary score is `o(n)`. -/
theorem five_site_order_two_iff_problem2 : ScoreLittleO score2 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 1) psi2

/-- One-step 7-site order-3 coboundary score on the center column (window `[-1, 5]`, scale `1`). -/
def score3 (s n : Nat) : Int :=
  trajCoboundarySum 1 psi3 seed s n

/-- Every Walsh-Fourier coefficient of the 7-site observable of Hamming weight `< 3` vanishes. -/
theorem seven_site_order_three_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 7 mask (-1) < 3) :
    walshInner (coboundaryVec 1 psi3) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi3_low_zero mask (-1) hw

/-- Telescoping bound for `score3`: endpoint error is at most `11`. -/
theorem seven_site_order_three_telescoping (s n : Nat) :
    (score3 s n - centerSpin s n).natAbs ≤ 11 := by
  have h := trajCoboundarySum_bound 1 psi3 seed s n
  have heq : spinSum (fun t => evol seed t 0) s n = centerSpin s n := by
    congr 1; funext t; rw [evol_seed]; rfl
  rw [heq, Int.one_mul, psi3_max, psi3_min] at h
  exact h

/-- `Problem2` holds if and only if the 7-site order-3 coboundary score is `o(n)`. -/
theorem seven_site_order_three_iff_problem2 : ScoreLittleO score3 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 1) psi3

/-- One-step 13-site order-6 coboundary score on the center column (`[-1, 11]`, scale `1`). -/
def score6 (s n : Nat) : Int :=
  trajCoboundarySum S6 psi6 seed s n

/-- Every Walsh-Fourier coefficient of the 13-site observable of Hamming weight `< 6` vanishes. -/
theorem thirteen_site_order_six_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 13 mask (-1) < 6) :
    walshInner (coboundaryVec S6 psi6) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi6_low_zero mask (-1) hw

/-- Telescoping bound for `score6`: endpoint error is at most `287320`. -/
theorem thirteen_site_order_six_telescoping (s n : Nat) :
    (score6 s n - centerSpin s n).natAbs ≤ 287320 := by
  have h := trajCoboundarySum_bound S6 psi6 seed s n
  have heq : spinSum (fun t => evol seed t 0) s n = centerSpin s n := by
    congr 1; funext t; rw [evol_seed]; rfl
  rw [heq, show S6 = 1 by rfl, Int.one_mul, psi6_max, psi6_min] at h
  exact h

/-- `Problem2` holds if and only if the 13-site order-6 coboundary score is `o(n)`. -/
theorem thirteen_site_order_six_iff_problem2 : ScoreLittleO score6 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 1) psi6

/-- If every spatial spin product on `[-1, 11]` of weight `6` to `13` sums to `o(n)`,
then `Problem2` holds. -/
theorem problem2_of_order_six_correlations_littleO
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → 6 ≤ A.length → A.length ≤ 13 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p ≤ 11) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (timeSum (fun t => spinProd A (cell t)) n).natAbs ≤ n) :
    Problem2 :=
  problem2_of_coboundary_correlations (by decide : 0 < 1) psi6 psi6_low_zero
    (fun A hinc hlo hhi hbd => hcorr A hinc hlo hhi (fun p hp => by have := hbd p hp; omega))

/-! ## 3. Farkas-Parseval dual engine and minimum-width sharpness -/

private theorem treeDot_add_left {w : Nat} (u1 u2 v : Vec w) :
    treeDot (Vec.add u1 u2) v = treeDot u1 v + treeDot u2 v := by
  induction w with
  | zero => cases u1; cases u2; cases v; simp only [Vec.add, treeDot]; grind
  | succ w ih =>
    cases u1; cases u2; cases v; simp only [Vec.add, treeDot, ih]; grind

private theorem treeDot_add_right {w : Nat} (u v1 v2 : Vec w) :
    treeDot u (Vec.add v1 v2) = treeDot u v1 + treeDot u v2 := by
  induction w with
  | zero => cases u; cases v1; cases v2; simp only [Vec.add, treeDot]; grind
  | succ w ih =>
    cases u; cases v1; cases v2; simp only [Vec.add, treeDot, ih]; grind

private theorem treeDot_sub_right {w : Nat} (u v1 v2 : Vec w) :
    treeDot u (Vec.sub v1 v2) = treeDot u v1 - treeDot u v2 := by
  induction w with
  | zero => cases u; cases v1; cases v2; simp only [Vec.sub, treeDot]; grind
  | succ w ih =>
    cases u; cases v1; cases v2; simp only [Vec.sub, treeDot, ih]; grind

private theorem treeDot_constVec_zero {w : Nat} (v : Vec w) :
    treeDot (constVec w 0) v = 0 := by
  induction w with
  | zero => cases v; simp [constVec, treeDot]
  | succ w ih => cases v; simp [constVec, treeDot, ih]

private theorem isZeroVec_sound {w : Nat} {u v : Vec w}
    (h : isZeroVec (Vec.sub u v) = true) : u = v := by
  induction w with
  | zero =>
    cases u; cases v; simp only [Vec.sub, isZeroVec, beq_iff_eq] at h; congr; omega
  | succ w ih =>
    cases u; cases v
    simp only [Vec.sub, isZeroVec, Bool.and_eq_true] at h
    rw [ih h.1, ih h.2]

private theorem treeDot_sub_left {w : Nat} (u1 u2 v : Vec w) :
    treeDot (Vec.sub u1 u2) v = treeDot u1 v - treeDot u2 v := by
  induction w with
  | zero => cases u1; cases u2; cases v; simp only [Vec.sub, treeDot]; grind
  | succ w ih =>
    cases u1; cases u2; cases v; simp only [Vec.sub, treeDot, ih]; grind

private theorem treeDot_fwht {w : Nat} (u v : Vec w) :
    treeDot (Vec.fwht u) (Vec.fwht v) = (2 : Int) ^ w * treeDot u v := by
  induction w with
  | zero => cases u; cases v; simp [Vec.fwht, treeDot]
  | succ w ih =>
    cases u with | node ul ur =>
    cases v with | node vl vr =>
    simp only [Vec.fwht, treeDot, treeDot_add_left, treeDot_sub_left,
      treeDot_add_right, treeDot_sub_right]
    rw [ih ul vl, ih ur vr, Int.pow_succ]
    grind

private theorem treeDot_eq_zero_of_high_low :
    (d : Nat) → {w : Nat} → (f1 f2 : Vec w) →
    allHighZero d f1 = true → allLowZero d f2 = true → treeDot f1 f2 = 0
  | 0, 0, .leaf a, .leaf _, h1, _ => by
    simp only [allHighZero, beq_iff_eq] at h1; simp [treeDot, h1]
  | 0, _ + 1, .node l1 r1, .node l2 r2, h1, _ => by
    simp only [allHighZero, Bool.and_eq_true] at h1
    simp only [treeDot, treeDot_eq_zero_of_high_low 0 l1 l2 h1.1 (allLowZero_zero l2),
      treeDot_eq_zero_of_high_low 0 r1 r2 h1.2 (allLowZero_zero r2), Int.add_zero]
  | _ + 1, 0, .leaf _, .leaf b, _, h2 => by
    simp only [allLowZero, beq_iff_eq] at h2; simp [treeDot, h2]
  | d + 1, _ + 1, .node l1 r1, .node l2 r2, h1, h2 => by
    simp only [allHighZero, Bool.and_eq_true] at h1
    simp only [allLowZero, Bool.and_eq_true] at h2
    simp only [treeDot, treeDot_eq_zero_of_high_low (d + 1) l1 l2 h1.1 h2.1,
      treeDot_eq_zero_of_high_low d r1 r2 h1.2 h2.2, Int.add_zero]

private theorem treeDot_eq_zero_of_high_low_orig {w d : Nat} (u v : Vec w)
    (hu : allHighZero d (Vec.fwht u) = true) (hv : allLowZero d (Vec.fwht v) = true) :
    treeDot u v = 0 := by
  have h1 := treeDot_eq_zero_of_high_low d (Vec.fwht u) (Vec.fwht v) hu hv
  rw [treeDot_fwht] at h1
  have hpos : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
  rcases Int.mul_eq_zero.mp h1 with hpow | hdot
  · omega
  · exact hdot

private theorem treeDot_padRight {w : Nat} (u : Vec (w + 1)) (v : Vec w) :
    treeDot u (padRight v) = treeDot (adjPadRight u) v := by
  induction w with
  | zero =>
    cases u with | node l r =>
    cases l; cases r; cases v
    simp only [padRight, adjPadRight, treeDot]; grind
  | succ w ih =>
    cases u with | node ul ur =>
    cases v with | node vl vr =>
    simp only [padRight, adjPadRight, treeDot, ih]

private theorem treeDot_pad {m : Nat} (u : Vec (m + 2)) (psi : Vec m) :
    treeDot u (padLeft (padRight psi)) = treeDot (adjPad u) psi := by
  cases u with | node l r =>
  simp only [padLeft, adjPad, treeDot, ← treeDot_padRight, treeDot_add_left]

private theorem treeDot_pullStepAux {m : Nat} (v psi : Vec m) (a b : Bool) :
    treeDot v (pullStepAux psi a b) = treeDot (adjPullStepAux v a b) psi := by
  induction m generalizing a b with
  | zero => cases v; cases psi; simp [pullStepAux, adjPullStepAux, treeDot]
  | succ m ih =>
    cases v with | node vl vr =>
    cases psi with | node pl pr =>
    simp only [pullStepAux, adjPullStepAux, treeDot]
    rw [ih vl _ b false, ih vr _ b true]
    cases hr0 : rule a b false <;> cases hr1 : rule a b true <;>
      simp [treeDot_add_left, treeDot_constVec_zero] <;> grind

private theorem treeDot_pullStep {m : Nat} (u : Vec (m + 2)) (psi : Vec m) :
    treeDot u (pullStep psi) = treeDot (adjPullStep u) psi := by
  cases u with | node l r =>
  cases l with | node u00 u01 =>
  cases r with | node u10 u11 =>
  simp only [pullStep, adjPullStep, treeDot, treeDot_add_left, treeDot_pullStepAux]

private theorem treeDot_constVec_scale {w : Nat} (S : Int) (u : Vec w) (c : Int) :
    treeDot u (constVec w (S * c)) = S * treeDot u (constVec w c) := by
  induction w with
  | zero => cases u; simp only [constVec, treeDot]; grind
  | succ w ih => cases u; simp only [constVec, treeDot, ih]; grind

private theorem treeDot_spin0Vec_scale {m : Nat} (S : Int) (u : Vec (m + 2)) :
    treeDot u (spin0Vec S m) = S * treeDot u (spin0Vec 1 m) := by
  cases u with | node l r =>
  cases l with | node l0 l1 =>
  cases r with | node r0 r1 =>
  have h1 : ∀ (v : Vec m), treeDot v (constVec m S) = S * treeDot v (constVec m 1) := by
    intro v; simpa using treeDot_constVec_scale S v 1
  simp only [spin0Vec, padLeft, treeDot, h1,
    show -S = S * (-1) by omega, treeDot_constVec_scale]
  grind

private def iterPadRight {w : Nat} : (k : Nat) → Vec w → Vec (w + k)
  | 0, v => v
  | k + 1, v => padRight (iterPadRight k v)

private theorem add_padRight {w : Nat} (u v : Vec w) :
    Vec.add (padRight u) (padRight v) = padRight (Vec.add u v) := by
  induction w with
  | zero => cases u; cases v; rfl
  | succ w ih => cases u; cases v; simp [padRight, Vec.add, ih]

private theorem sub_padRight {w : Nat} (u v : Vec w) :
    Vec.sub (padRight u) (padRight v) = padRight (Vec.sub u v) := by
  induction w with
  | zero => cases u; cases v; rfl
  | succ w ih => cases u; cases v; simp [padRight, Vec.sub, ih]

private theorem constVec_padRight (w : Nat) (c : Int) :
    padRight (constVec w c) = constVec (w + 1) c := by
  induction w with
  | zero => rfl
  | succ w ih => simp [padRight, constVec, ih]

private theorem spin0Vec_padRight (S : Int) (m : Nat) :
    padRight (spin0Vec S m) = spin0Vec S (m + 1) := by
  simp [spin0Vec, padLeft, padRight, constVec_padRight]

private theorem pullStepAux_padRight {m : Nat} (psi : Vec m) (a b : Bool) :
    pullStepAux (padRight psi) a b = padRight (pullStepAux psi a b) := by
  induction m generalizing a b with
  | zero => cases psi; simp [padRight, pullStepAux]
  | succ m ih =>
    cases psi with | node l r =>
    simp only [padRight, pullStepAux]
    cases rule a b false <;> cases rule a b true <;> simp [ih]

private theorem pullStep_padRight {m : Nat} (psi : Vec m) :
    pullStep (padRight psi) = padRight (pullStep psi) := by
  simp [pullStep, padRight, pullStepAux_padRight]

private theorem coboundaryVec_padRight {m : Nat} (S : Int) (psi : Vec m) :
    coboundaryVec S (padRight psi) = padRight (coboundaryVec S psi) := by
  rw [coboundaryVec, coboundaryVec, pullStep_padRight, ← spin0Vec_padRight]
  rw [show padLeft (padRight (padRight psi)) = padRight (padLeft (padRight psi)) from rfl]
  rw [add_padRight, sub_padRight]

private theorem eval_fwht_eq_walshInner' {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int) :
    Vec.eval (Vec.fwht v) mask off = walshInner v mask off := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih =>
    cases v with | node l r =>
    have hadd : ∀ {k : Nat} (a b : Vec k) (o : Int),
        Vec.eval (Vec.add a b) mask o = Vec.eval a mask o + Vec.eval b mask o := by
      intro k a b o
      induction k generalizing o with
      | zero => cases a; cases b; rfl
      | succ k ihk => cases a; cases b; simp only [Vec.add, Vec.eval]; cases mask o <;> exact ihk ..
    have hsub : ∀ {k : Nat} (a b : Vec k) (o : Int),
        Vec.eval (Vec.sub a b) mask o = Vec.eval a mask o - Vec.eval b mask o := by
      intro k a b o
      induction k generalizing o with
      | zero => cases a; cases b; rfl
      | succ k ihk => cases a; cases b; simp only [Vec.sub, Vec.eval]; cases mask o <;> exact ihk ..
    simp only [Vec.fwht, Vec.eval, walshInner]
    cases mask off
    · rw [hadd, ih l, ih r]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [hsub, ih l, ih r]; simp only [↓reduceIte]; omega

private theorem walshInner_padRight' {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask (off + w) = false) :
    walshInner (padRight v) mask off = 2 * walshInner v mask off := by
  induction w generalizing off with
  | zero =>
    cases v; simp only [padRight, walshInner]
    have : mask off = false := by simpa using h
    rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | succ w ih =>
    cases v
    simp only [padRight, walshInner]
    have h' : mask (off + 1 + w) = false := by
      rwa [show off + 1 + w = off + (w + 1) by omega]
    rw [ih _ (off + 1) h', ih _ (off + 1) h']
    cases mask off <;> grind

private theorem walshInner_iterPadRight {w : Nat} (k : Nat) (v : Vec w)
    (mask : Int → Bool) (off : Int)
    (h : ∀ p, off + w ≤ p → mask p = false) :
    walshInner (iterPadRight k v) mask off = (2 : Int) ^ k * walshInner v mask off := by
  induction k with
  | zero => simp [iterPadRight]
  | succ k ih =>
    change walshInner (padRight (iterPadRight k v)) mask off =
      (2 : Int) ^ (k + 1) * walshInner v mask off
    rw [walshInner_padRight' _ mask off (h _ (by omega)), ih, Int.pow_succ]
    grind

private theorem walshInner_congr {w : Nat} (v : Vec w) (m1 m2 : Int → Bool) (off : Int)
    (h : ∀ p, off ≤ p → p < off + w → m1 p = m2 p) :
    walshInner v m1 off = walshInner v m2 off := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih =>
    cases v
    simp only [walshInner, h off (by omega) (by omega),
      ih _ (off + 1) (fun p h1 h2 => h p (by omega) (by omega))]

private theorem eval_congr {w : Nat} (f : Vec w) (m1 m2 : Int → Bool) (off : Int)
    (h : ∀ p, off ≤ p → p < off + w → m1 p = m2 p) :
    Vec.eval f m1 off = Vec.eval f m2 off := by
  induction w generalizing off with
  | zero => cases f; rfl
  | succ w ih =>
    cases f
    simp only [Vec.eval, h off (by omega) (by omega)]
    cases m2 off <;> exact ih _ (off + 1) (fun p h1 h2 => h p (by omega) (by omega))

private theorem maskWeight_congr_gt (m1 m2 : Int → Bool) (cut : Int)
    (h : ∀ p, cut < p → m1 p = m2 p) :
    ∀ (k : Nat) (o : Int), cut < o → maskWeight k m1 o = maskWeight k m2 o
  | 0, _, _ => rfl
  | k + 1, o, ho => by
    simp only [maskWeight, h o ho, maskWeight_congr_gt m1 m2 cut h k (o + 1) (by omega)]

private theorem allLowZero_of_eval_zero :
    (d : Nat) → {w : Nat} → (f : Vec w) → (off : Int) →
    (∀ mask : Int → Bool, maskWeight w mask off < d → Vec.eval f mask off = 0) →
    allLowZero d f = true
  | 0, _, f, _, _ => allLowZero_zero f
  | d + 1, 0, .leaf v, off, h => by
    have hv := h (fun _ => false) (by simp [maskWeight])
    simpa [allLowZero, Vec.eval] using hv
  | d + 1, w + 1, .node l r, off, h => by
    simp only [allLowZero, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply allLowZero_of_eval_zero (d + 1) l (off + 1)
      intro mask hlt
      let mask' : Int → Bool := fun p => if p = off then false else mask p
      have hwt : maskWeight (w + 1) mask' off < d + 1 := by
        have heq := maskWeight_congr_gt mask' mask off (fun p hp => by simp [mask']; omega)
          w (off + 1) (by omega)
        simp only [maskWeight, mask', ↓reduceIte, Bool.false_eq_true, Nat.zero_add] at heq ⊢
        omega
      have hv := h mask' hwt
      simp only [Vec.eval, mask', ↓reduceIte, Bool.false_eq_true] at hv
      rwa [eval_congr l mask' mask (off + 1) (fun p h1 _ => by simp [mask']; omega)] at hv
    · apply allLowZero_of_eval_zero d r (off + 1)
      intro mask hlt
      let mask' : Int → Bool := fun p => if p = off then true else mask p
      have hwt : maskWeight (w + 1) mask' off < d + 1 := by
        have heq := maskWeight_congr_gt mask' mask off (fun p hp => by simp [mask']; omega)
          w (off + 1) (by omega)
        simp only [maskWeight, mask', ↓reduceIte] at heq ⊢
        omega
      have hv := h mask' hwt
      simp only [Vec.eval, mask', ↓reduceIte] at hv
      rwa [eval_congr r mask' mask (off + 1) (fun p h1 _ => by simp [mask']; omega)] at hv

private def padRight2 : {w : Nat} → Vec w → Vec (w + 1)
  | 0, .leaf x => .node (.leaf (2 * x)) (.leaf 0)
  | _ + 1, .node l r => .node (padRight2 l) (padRight2 r)

private theorem padRight2_add {w : Nat} (u v : Vec w) :
    Vec.add (padRight2 u) (padRight2 v) = padRight2 (Vec.add u v) := by
  induction w with
  | zero =>
    cases u; cases v; simp only [padRight2, Vec.add]; congr 1; congr 1; omega
  | succ w ih => cases u; cases v; simp [padRight2, Vec.add, ih]

private theorem padRight2_sub {w : Nat} (u v : Vec w) :
    Vec.sub (padRight2 u) (padRight2 v) = padRight2 (Vec.sub u v) := by
  induction w with
  | zero =>
    cases u; cases v; simp only [padRight2, Vec.sub]; congr 1; congr 1; omega
  | succ w ih => cases u; cases v; simp [padRight2, Vec.sub, ih]

private theorem fwht_padRight {w : Nat} (v : Vec w) :
    Vec.fwht (padRight v) = padRight2 (Vec.fwht v) := by
  induction w with
  | zero =>
    cases v with | leaf x =>
    simp only [padRight, Vec.fwht, padRight2, Vec.add, Vec.sub]
    congr 1
    · congr 1; omega
    · congr 1; omega
  | succ w ih =>
    cases v with | node l r =>
    simp only [padRight, Vec.fwht, padRight2, ih, padRight2_add, padRight2_sub]

private theorem allLowZero_padRight2 :
    (d : Nat) → {w : Nat} → (f : Vec w) → allLowZero d f = true →
    allLowZero d (padRight2 f) = true
  | 0, _, f, _ => allLowZero_zero (padRight2 f)
  | 1, 0, .leaf x, hf => by
    simp only [allLowZero, beq_iff_eq] at hf
    simp [padRight2, allLowZero, hf]
  | _ + 2, 0, .leaf x, hf => by
    simp only [allLowZero, beq_iff_eq] at hf
    simp [padRight2, allLowZero, hf]
  | d + 1, _ + 1, .node l r, hf => by
    simp only [padRight2, allLowZero, Bool.and_eq_true] at hf ⊢
    exact ⟨allLowZero_padRight2 (d + 1) l hf.1, allLowZero_padRight2 d r hf.2⟩

private theorem allLowZero_coboundary_iterPadRight {m d : Nat} (k : Nat) (S : Int) (psi : Vec m)
    (h : allLowZero d (Vec.fwht (coboundaryVec S psi)) = true) :
    allLowZero d (Vec.fwht (coboundaryVec S (iterPadRight k psi))) = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change allLowZero d (Vec.fwht (coboundaryVec S (padRight (iterPadRight k psi)))) = true
    rw [coboundaryVec_padRight, fwht_padRight]
    exact allLowZero_padRight2 d _ ih

/-- General Farkas-Parseval impossibility criterion with width monotonicity: a physical-space
dual witness at width `m` rules out order-`d` one-step coboundaries at every width `m' ≤ m`. -/
theorem no_coboundary_le_width_of_dual_witness {m m' d : Nat} (hle : m' ≤ m)
    (physDual : Vec (m + 2))
    (hhigh : allHighZero d (Vec.fwht physDual) = true)
    (hadj : adjPullStep physDual = adjPad physDual)
    (hdot : treeDot physDual (spin0Vec 1 m) ≠ 0)
    (S : Int) (hS : S ≠ 0) (psi : Vec m') :
    ∃ mask : Int → Bool, maskWeight (m' + 2) mask (-1) < d ∧
      walshInner (coboundaryVec S psi) mask (-1) ≠ 0 := by
  apply Classical.byContradiction
  intro hnone
  have hvan' : ∀ mask : Int → Bool, maskWeight (m' + 2) mask (-1) < d →
      walshInner (coboundaryVec S psi) mask (-1) = 0 := by
    intro mask hw
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨mask, hw, hne⟩
  have hall' : allLowZero d (Vec.fwht (coboundaryVec S psi)) = true :=
    allLowZero_of_eval_zero d _ (-1) (fun mask hw => by
      rw [eval_fwht_eq_walshInner']
      exact hvan' mask hw)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  let psi' : Vec (m' + k) := iterPadRight k psi
  have hall : allLowZero d (Vec.fwht (coboundaryVec S psi')) = true :=
    allLowZero_coboundary_iterPadRight k S psi hall'
  have hzero : treeDot physDual (coboundaryVec S psi') = 0 :=
    treeDot_eq_zero_of_high_low_orig physDual _ hhigh hall
  rw [coboundaryVec, treeDot_sub_right, treeDot_add_right, treeDot_spin0Vec_scale,
    treeDot_pullStep, treeDot_pad, hadj] at hzero
  have hSdot : S * treeDot physDual (spin0Vec 1 (m' + k)) = 0 := by omega
  rcases Int.mul_eq_zero.mp hSdot with hS0 | hd0
  · exact hS hS0
  · exact hdot hd0

/-- No one-step coboundary of nonzero scale with potential width `≤ 2` cancels all Walsh
coefficients below order `2`. -/
theorem no_order_two_coboundary_width_le_two {m : Nat} (hm : m ≤ 2) (S : Int) (hS : S ≠ 0)
    (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 2) mask (-1) < 2 ∧
      walshInner (coboundaryVec S psi) mask (-1) ≠ 0 :=
  no_coboundary_le_width_of_dual_witness hm physDual2 dual2_high_zero
    (isZeroVec_sound dual2_adj_ok) (of_decide_eq_true dual2_dot_ne_zero) S hS psi

/-- No one-step coboundary of nonzero scale with potential width `≤ 4` cancels all Walsh
coefficients below order `3`. -/
theorem no_order_three_coboundary_width_le_four {m : Nat} (hm : m ≤ 4) (S : Int) (hS : S ≠ 0)
    (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 2) mask (-1) < 3 ∧
      walshInner (coboundaryVec S psi) mask (-1) ≠ 0 :=
  no_coboundary_le_width_of_dual_witness hm physDual3 dual3_high_zero
    (isZeroVec_sound dual3_adj_ok) (of_decide_eq_true dual3_dot_ne_zero) S hS psi

/-- No one-step coboundary of nonzero scale with potential width `≤ 6` cancels all Walsh
coefficients below order `4`. -/
theorem no_order_four_coboundary_width_le_six {m : Nat} (hm : m ≤ 6) (S : Int) (hS : S ≠ 0)
    (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 2) mask (-1) < 4 ∧
      walshInner (coboundaryVec S psi) mask (-1) ≠ 0 :=
  no_coboundary_le_width_of_dual_witness hm physDual4 dual4_high_zero
    (isZeroVec_sound dual4_adj_ok) (of_decide_eq_true dual4_dot_ne_zero) S hS psi

/-- No one-step coboundary of nonzero scale with potential width `≤ 8` cancels all Walsh
coefficients below order `5`. -/
theorem no_order_five_coboundary_width_le_eight {m : Nat} (hm : m ≤ 8) (S : Int) (hS : S ≠ 0)
    (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 2) mask (-1) < 5 ∧
      walshInner (coboundaryVec S psi) mask (-1) ≠ 0 :=
  no_coboundary_le_width_of_dual_witness hm physDual5 dual5_high_zero
    (isZeroVec_sound dual5_adj_ok) (of_decide_eq_true dual5_dot_ne_zero) S hS psi

/-- No one-step coboundary of nonzero scale with potential width `≤ 10` cancels all Walsh
coefficients below order `6`. -/
theorem no_order_six_coboundary_width_le_ten {m : Nat} (hm : m ≤ 10) (S : Int) (hS : S ≠ 0)
    (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 2) mask (-1) < 6 ∧
      walshInner (coboundaryVec S psi) mask (-1) ≠ 0 :=
  no_coboundary_le_width_of_dual_witness hm physDual6 dual6_high_zero
    (isZeroVec_sound dual6_adj_ok) (of_decide_eq_true dual6_dot_ne_zero) S hS psi

/-! ## 4. Singleton-and-pair gap-3 zero-column syzygies -/

/-- Nonempty strictly increasing site list decomposed into singletons `[p]` and adjacent pairs
`[p, p + 1]` separated by inter-block gaps of at least `3`. -/
inductive PairGap3 : List Int → Prop
  | single (p : Int) : PairGap3 [p]
  | pair (p : Int) : PairGap3 [p, p + 1]
  | consSingle (p q : Int) (rest : List Int) (hpq : p + 3 ≤ q) (hrest : PairGap3 (q :: rest)) :
      PairGap3 (p :: q :: rest)
  | consPair (p q : Int) (rest : List Int) (hpq : p + 4 ≤ q) (hrest : PairGap3 (q :: rest)) :
      PairGap3 (p :: (p + 1) :: q :: rest)

/-- Every `Gap3` site list is in particular a `PairGap3` site list (with no pairs). -/
theorem gap3_imp_pairGap3 {S : List Int} (hg : Gap3 S) : PairGap3 S := by
  induction hg with
  | singleton p => exact .single p
  | cons p q rest hpq _ ih => exact .consSingle p q rest hpq ih

/-- Number of singleton and adjacent-pair blocks in a `PairGap3` decomposition. -/
def pairBlockCount : List Int → Nat
  | [] => 0
  | [_] => 1
  | p :: q :: rest =>
    if q = p + 1 then 1 + pairBlockCount rest else 1 + pairBlockCount (q :: rest)

/-- Unnormalized Walsh expansion of `2 * spin (stepCfg row p)`. -/
def stepFactor0 (p : Int) : WalshPoly :=
  [(-1, [p - 1]), (1, [p - 1, p]), (1, [p - 1, p + 1]), (1, [p - 1, p, p + 1])]

/-- Unnormalized Walsh expansion of `2 * spin (stepCfg row p) * spin (stepCfg row (p + 1))`. -/
def pairStepFactor0 (p : Int) : WalshPoly :=
  adjacentPairStepPoly (p - 1)

/-- Product of `stepFactor0` and `pairStepFactor0` factors over a `PairGap3` block list. -/
def pairStepPoly : List Int → WalshPoly
  | [] => [(1, [])]
  | [p] => stepFactor0 p
  | p :: q :: rest =>
    if q = p + 1 then mulPoly (pairStepFactor0 p) (pairStepPoly rest)
    else mulPoly (stepFactor0 p) (pairStepPoly (q :: rest))

/-- Unnormalized Walsh expansion of `2 ^ pairBlockCount R * (chi_R ∘ stepCfg - chi_R)`. -/
def pairGapDiffPoly (R : List Int) : WalshPoly :=
  pairStepPoly R ++ [(-(2 : Int) ^ pairBlockCount R, R)]

private theorem eval_walshPoly_append' (P Q : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (P ++ Q) row = WalshPoly.eval P row + WalshPoly.eval Q row := by
  induction P with
  | nil => simp [WalshPoly.eval]
  | cons t rest ih =>
    simp only [List.cons_append, WalshPoly.eval, List.foldr_cons] at ih ⊢; omega

private theorem eval_mulPoly' (P Q : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (mulPoly P Q) row = WalshPoly.eval P row * WalshPoly.eval Q row := by
  have hprod : ∀ (s t : List Int), spinProd (s ++ t) row = spinProd s row * spinProd t row := by
    intro s t
    induction s with
    | nil => simp [spinProd]
    | cons p rest ih =>
      simp only [List.cons_append, spinProd, List.foldr_cons] at ih ⊢; rw [ih]; grind
  induction P with
  | nil => simp [mulPoly, WalshPoly.eval]
  | cons a rest ih =>
    simp only [mulPoly, List.flatMap_cons, eval_walshPoly_append']
    change WalshPoly.eval (Q.map (fun b => (a.1 * b.1, a.2 ++ b.2))) row +
        WalshPoly.eval (mulPoly rest Q) row =
      (a.1 * spinProd a.2 row + WalshPoly.eval rest row) * WalshPoly.eval Q row
    rw [ih]
    have hmap : ∀ (T : WalshPoly),
        WalshPoly.eval (T.map (fun b => (a.1 * b.1, a.2 ++ b.2))) row =
          a.1 * spinProd a.2 row * WalshPoly.eval T row := by
      intro T
      induction T with
      | nil => simp [WalshPoly.eval]
      | cons b qs ihq =>
        simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ihq ⊢
        rw [ihq, hprod]; grind
    rw [hmap Q]; grind

private theorem eval_stepFactor0 (p : Int) (row : Int → Bool) :
    WalshPoly.eval (stepFactor0 p) row = 2 * spin (stepCfg row p) := by
  simp only [stepFactor0, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil,
    stepCfg, rule, spin]
  by_cases h1 : row (p - 1) = true <;> by_cases h2 : row p = true <;>
    by_cases h3 : row (p + 1) = true <;> simp [h1, h2, h3]

private theorem eval_pairStepFactor0 (p : Int) (row : Int → Bool) :
    WalshPoly.eval (pairStepFactor0 p) row =
      2 * spin (stepCfg row p) * spin (stepCfg row (p + 1)) := by
  have h := (adjacent_pair_step_decomposition (p - 1)).2 row
  simpa [pairStepFactor0, show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega]
    using h.symm

private theorem strictlyIncreasing_append {s t : List Int}
    (hs : StrictlyIncreasing s) (ht : StrictlyIncreasing t)
    (hlt : ∀ a ∈ s, ∀ b ∈ t, a < b) : StrictlyIncreasing (s ++ t) := by
  induction s with
  | nil => simpa using ht
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases t with
      | nil => trivial
      | cons b tb => exact ⟨hlt a (by simp) b (by simp), ht⟩
    | cons c cs =>
      exact ⟨hs.1, ih hs.2 (fun x hx b hb => hlt x (by simp [hx]) b hb)⟩

private theorem pairGap3_inc {R : List Int} (hg : PairGap3 R) : StrictlyIncreasing R := by
  induction hg with
  | single _ => trivial
  | pair p => simp [StrictlyIncreasing]; omega
  | consSingle p q rest hpq _ ih => exact ⟨by omega, ih⟩
  | consPair p q rest hpq _ ih => exact ⟨by omega, ⟨by omega, ih⟩⟩

private theorem pairStepPoly_spec {R : List Int} (hg : PairGap3 R) :
    (∀ t ∈ pairStepPoly R, StrictlyIncreasing t.2 ∧ R.length ≤ t.2.length ∧
      (∀ p, R.head? = some p → ∀ r ∈ t.2, p - 1 ≤ r) ∧
      (∀ r ∈ t.2, ∃ s ∈ R, r ≤ s + 1)) ∧
    (∀ row : Int → Bool,
      WalshPoly.eval (pairStepPoly R) row =
        (2 : Int) ^ pairBlockCount R * spinProd R (stepCfg row)) := by
  induction hg with
  | single p =>
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [pairStepPoly, stepFactor0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      all_goals
        refine ⟨by simp [StrictlyIncreasing]; try omega, by simp, ?_, ?_⟩
        · intro p' hp' r hr; simp at hp' hr; omega
        · intro r hr; refine ⟨p, by simp, ?_⟩; simp at hr; omega
    · intro row
      simp [pairStepPoly, pairBlockCount, eval_stepFactor0, spinProd]
  | pair p =>
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [pairStepPoly, ↓reduceIte, mulPoly, pairStepFactor0, adjacentPairStepPoly,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
        List.map_cons, List.map_nil, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      all_goals
        refine ⟨by simp [StrictlyIncreasing]; try omega, by simp, ?_, ?_⟩
        · intro p' hp' r hr; simp at hp' hr; omega
        · intro r hr; refine ⟨p + 1, by simp, ?_⟩; simp at hr; omega
    · intro row
      simp only [pairStepPoly, pairBlockCount, ↓reduceIte]
      rw [eval_mulPoly', eval_pairStepFactor0]
      simp only [WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil,
        Nat.add_zero, Int.pow_one]
      grind
  | consSingle p q rest hpq _ ih =>
    obtain ⟨hspec, heval⟩ := ih
    have hne : ¬ (q = p + 1) := by omega
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [pairStepPoly, hne, ↓reduceIte, mulPoly, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      obtain ⟨hb_inc, hb_len, hb_lo, hb_hi⟩ := hspec b hb
      have hb_lo' : ∀ r ∈ b.2, q - 1 ≤ r := hb_lo q rfl
      have ha_ok : StrictlyIncreasing a.2 ∧ 1 ≤ a.2.length ∧
          (∀ r ∈ a.2, p - 1 ≤ r ∧ r ≤ p + 1) := by
        simp only [stepFactor0, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        all_goals refine ⟨by simp [StrictlyIncreasing]; try omega, by simp, fun r hr => by simp at hr; omega⟩
      refine ⟨strictlyIncreasing_append ha_ok.1 hb_inc
          (fun x hx y hy => by have := ha_ok.2.2 x hx; have := hb_lo' y hy; omega),
        by simp only [List.length_append, List.length_cons] at hb_len ⊢; omega,
        fun p' hp' r hr => by
          simp at hp'; subst hp'
          rcases List.mem_append.mp hr with h1 | h2
          · exact (ha_ok.2.2 r h1).1
          · have := hb_lo' r h2; omega,
        fun r hr => by
          rcases List.mem_append.mp hr with h1 | h2
          · exact ⟨p, by simp, (ha_ok.2.2 r h1).2⟩
          · obtain ⟨s, hs, hrs⟩ := hb_hi r h2; exact ⟨s, by simp [hs], hrs⟩⟩
    · intro row
      simp only [pairStepPoly, pairBlockCount, hne, ↓reduceIte, eval_mulPoly',
        eval_stepFactor0, heval, spinProd, List.foldr_cons, Int.pow_add, Int.pow_one]
      grind
  | consPair p q rest hpq _ ih =>
    obtain ⟨hspec, heval⟩ := ih
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [pairStepPoly, ↓reduceIte,
        mulPoly, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      obtain ⟨hb_inc, hb_len, hb_lo, hb_hi⟩ := hspec b hb
      have hb_lo' : ∀ r ∈ b.2, q - 1 ≤ r := hb_lo q rfl
      have ha_ok : StrictlyIncreasing a.2 ∧ 2 ≤ a.2.length ∧
          (∀ r ∈ a.2, p - 1 ≤ r ∧ r ≤ p + 2) := by
        simp only [pairStepFactor0, adjacentPairStepPoly, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        all_goals refine ⟨by simp [StrictlyIncreasing]; try omega, by simp, fun r hr => by simp at hr; omega⟩
      refine ⟨strictlyIncreasing_append ha_ok.1 hb_inc
          (fun x hx y hy => by have := ha_ok.2.2 x hx; have := hb_lo' y hy; omega),
        by simp only [List.length_append, List.length_cons] at hb_len ⊢; omega,
        fun p' hp' r hr => by
          simp at hp'; subst hp'
          rcases List.mem_append.mp hr with h1 | h2
          · exact (ha_ok.2.2 r h1).1
          · have := hb_lo' r h2; omega,
        fun r hr => by
          rcases List.mem_append.mp hr with h1 | h2
          · exact ⟨p + 1, by simp, by have := (ha_ok.2.2 r h1).2; omega⟩
          · obtain ⟨s, hs, hrs⟩ := hb_hi r h2; exact ⟨s, by simp [hs], hrs⟩⟩
    · intro row
      simp only [pairStepPoly, pairBlockCount, ↓reduceIte,
        eval_mulPoly', eval_pairStepFactor0, heval, spinProd, List.foldr_cons,
        Int.pow_add, Int.pow_one]
      grind

/-- For every `PairGap3` list `R`, the scaled one-step difference
`2 ^ pairBlockCount R * (chi_R ∘ stepCfg - chi_R)` equals `pairGapDiffPoly R`, whose monomials
are all strictly increasing of weight at least `R.length` and lie inside `[-1, m]` whenever
`R ⊆ [0, m)`. -/
theorem pairGap3_step_order_preserved {m : Nat} {R : List Int} (hg : PairGap3 R)
    (hbd : ∀ p ∈ R, 0 ≤ p ∧ p < (m : Int)) :
    PureOrderAtLeast R.length (pairGapDiffPoly R) ∧
    (∀ t ∈ pairGapDiffPoly R, ∀ r ∈ t.2, (-1 : Int) ≤ r ∧ r < (-1 : Int) + (m + 2 : Nat)) ∧
    ∀ row : Int → Bool,
      (2 : Int) ^ pairBlockCount R * (spinProd R (stepCfg row) - spinProd R row) =
        WalshPoly.eval (pairGapDiffPoly R) row := by
  obtain ⟨hspec, heval⟩ := pairStepPoly_spec hg
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [pairGapDiffPoly, List.mem_append, List.mem_singleton] at ht
    rcases ht with h1 | rfl
    · exact ⟨(hspec t h1).1, (hspec t h1).2.1⟩
    · exact ⟨pairGap3_inc hg, Nat.le_refl _⟩
  · intro t ht r hr
    simp only [pairGapDiffPoly, List.mem_append, List.mem_singleton] at ht
    rcases ht with h1 | rfl
    · obtain ⟨_, _, hlo, hhi⟩ := hspec t h1
      have hrl : -1 ≤ r := by
        cases hR : R with
        | nil => rw [hR] at hg; cases hg
        | cons p rest =>
          have hp := hbd p (by simp [hR])
          have := hlo p (by simp [hR]) r hr
          omega
      obtain ⟨s, hs, hrs⟩ := hhi r hr
      have := hbd s hs
      omega
    · have := hbd r hr
      omega
  · intro row
    rw [pairGapDiffPoly, eval_walshPoly_append', heval]
    simp only [WalshPoly.eval, List.foldr_cons, List.foldr_nil]
    grind

/-- Pointwise multiplication of two `Vec w` trees. -/
def vecMul : {w : Nat} → Vec w → Vec w → Vec w
  | 0, .leaf a, .leaf b => .leaf (a * b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (vecMul l1 l2) (vecMul r1 r2)

/-- Scalar multiplication of a `Vec w` tree. -/
def vecScale (k : Int) : {w : Nat} → Vec w → Vec w
  | 0, .leaf a => .leaf (k * a)
  | _ + 1, .node l r => .node (vecScale k l) (vecScale k r)

/-- `Vec w` tree representing `spin (row p)` on `[off, off + w)` when `off ≤ p < off + w`. -/
def singleSpinAt : (w : Nat) → Int → Int → Vec w
  | 0, _, _ => .leaf 1
  | w + 1, off, p =>
    if off = p then .node (constVec w 1) (constVec w (-1))
    else let sub := singleSpinAt w (off + 1) p; .node sub sub

/-- `Vec w` tree representing `spinProd R row` on `[off, off + w)` when `R ⊆ [off, off + w)`. -/
def spinProdVecAt (w : Nat) (off : Int) : List Int → Vec w
  | [] => constVec w 1
  | p :: rest => vecMul (singleSpinAt w off p) (spinProdVecAt w off rest)

/-- `Vec m` tree representing `spinProd R row` on `[0, m)` when `R ⊆ [0, m)`. -/
def spinProdVec (m : Nat) (R : List Int) : Vec m :=
  spinProdVecAt m 0 R

private theorem eval_vecMul {w : Nat} (u v : Vec w) (row : Int → Bool) (off : Int) :
    Vec.eval (vecMul u v) row off = Vec.eval u row off * Vec.eval v row off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih => cases u; cases v; simp only [vecMul, Vec.eval]; cases row off <;> exact ih ..

private theorem eval_vecScale (k : Int) {w : Nat} (v : Vec w) (row : Int → Bool) (off : Int) :
    Vec.eval (vecScale k v) row off = k * Vec.eval v row off := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih => cases v; simp only [vecScale, Vec.eval]; cases row off <;> exact ih ..

private theorem eval_constVec' (w : Nat) (c : Int) (row : Int → Bool) (off : Int) :
    Vec.eval (constVec w c) row off = c := by
  induction w generalizing off with
  | zero => rfl
  | succ w ih => simp only [constVec, Vec.eval]; cases row off <;> exact ih ..

private theorem eval_singleSpinAt (w : Nat) (off p : Int) (row : Int → Bool)
    (hp : off ≤ p ∧ p < off + w) :
    Vec.eval (singleSpinAt w off p) row off = spin (row p) := by
  induction w generalizing off with
  | zero => omega
  | succ w ih =>
    simp only [singleSpinAt]
    by_cases h : off = p
    · subst h
      simp only [↓reduceIte, Vec.eval, spin]
      cases row off <;> simp [eval_constVec']
    · simp only [h, ↓reduceIte, Vec.eval]
      cases row off <;> exact ih (off + 1) (by omega)

private theorem eval_spinProdVecAt (w : Nat) (off : Int) (R : List Int) (row : Int → Bool)
    (hbd : ∀ p ∈ R, off ≤ p ∧ p < off + w) :
    Vec.eval (spinProdVecAt w off R) row off = spinProd R row := by
  induction R with
  | nil => simp [spinProdVecAt, eval_constVec', spinProd]
  | cons p rest ih =>
    simp only [spinProdVecAt, eval_vecMul, eval_singleSpinAt w off p row (hbd p (by simp)),
      ih (fun q hq => hbd q (by simp [hq])), spinProd, List.foldr_cons]

private theorem strictlyIncreasing_head_lt {a : Int} {rest : List Int}
    (hinc : StrictlyIncreasing (a :: rest)) : ∀ x ∈ rest, a < x := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b bs ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hinc.1
    · exact Int.lt_trans hinc.1 (ih hinc.2 x hx')

private theorem strictlyIncreasing_erase {s : List Int} (hinc : StrictlyIncreasing s) (q : Int) :
    StrictlyIncreasing (s.erase q) := by
  induction s with
  | nil => trivial
  | cons a rest ih =>
    by_cases ha : a = q
    · subst ha
      rw [List.erase_cons_head]
      cases rest with
      | nil => trivial
      | cons _ _ => exact hinc.2
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using ha)]
      cases hre : rest.erase q with
      | nil => trivial
      | cons c cs =>
        have hinc_rest : StrictlyIncreasing rest := by
          cases rest with | nil => trivial | cons _ _ => exact hinc.2
        have hci : StrictlyIncreasing (c :: cs) := by
          rw [← hre]; exact ih hinc_rest
        have hc_mem : c ∈ rest := List.mem_of_mem_erase (by rw [hre]; simp)
        exact ⟨strictlyIncreasing_head_lt hinc c hc_mem, hci⟩

private theorem not_mem_erase_of_strictlyIncreasing {s : List Int} (hinc : StrictlyIncreasing s)
    (q : Int) : q ∉ s.erase q := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a = q
    · subst ha
      rw [List.erase_cons_head]
      intro hin
      have := strictlyIncreasing_head_lt hinc a hin
      omega
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using ha)]
      intro hin
      simp only [List.mem_cons] at hin
      rcases hin with heq | hin'
      · exact ha heq.symm
      · have hinc_rest : StrictlyIncreasing rest := by
          cases rest with | nil => trivial | cons _ _ => exact hinc.2
        exact ih hinc_rest hin'

private def walshSumRows (f : (Int → Bool) → Int) (mask : Int → Bool) :
    Nat → Int → Int
  | 0, _ => f (fun _ => false)
  | k + 1, off =>
    walshSumRows (fun r => f (fun p => if p = off then false else r p)) mask k (off + 1) +
      (if mask off then -1 else 1) *
        walshSumRows (fun r => f (fun p => if p = off then true else r p)) mask k (off + 1)

private theorem walshInner_eq_walshSumRows {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner v mask off = walshSumRows (fun r => Vec.eval v r off) mask w off := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih =>
    cases v with | node l r =>
    simp only [walshInner, walshSumRows]
    have hcg : ∀ (k : Nat) (o : Int) (f1 f2 : (Int → Bool) → Int),
        (∀ row, f1 row = f2 row) →
        walshSumRows f1 mask k o = walshSumRows f2 mask k o := by
      intro k o f1 f2 hf
      induction k generalizing o f1 f2 with
      | zero => exact hf _
      | succ k ihk =>
        simp only [walshSumRows, ihk (o + 1) _ _ (fun _ => hf _)]
    congr 1
    · rw [ih l (off + 1)]
      exact hcg w (off + 1) _ _ (fun row => by
        simp only [Vec.eval, ↓reduceIte, Bool.false_eq_true]
        exact eval_congr l row _ (off + 1) (fun p h1 _ => by simp; omega))
    · congr 1
      rw [ih r (off + 1)]
      exact hcg w (off + 1) _ _ (fun row => by
        simp only [Vec.eval, ↓reduceIte]
        exact eval_congr r row _ (off + 1) (fun p h1 _ => by simp; omega))

private theorem walshSumRows_add (f g : (Int → Bool) → Int) (mask : Int → Bool) (w : Nat)
    (off : Int) :
    walshSumRows (fun r => f r + g r) mask w off =
      walshSumRows f mask w off + walshSumRows g mask w off := by
  induction w generalizing off f g with
  | zero => rfl
  | succ w ih =>
    simp only [walshSumRows, ih]; cases mask off <;> grind

private theorem walshSumRows_const_mul (c : Int) (f : (Int → Bool) → Int) (mask : Int → Bool)
    (w : Nat) (off : Int) :
    walshSumRows (fun r => c * f r) mask w off = c * walshSumRows f mask w off := by
  induction w generalizing off f with
  | zero => rfl
  | succ w ih =>
    simp only [walshSumRows, ih]; cases mask off <;> grind

private theorem walshSumRows_zero (mask : Int → Bool) (w : Nat) (off : Int) :
    walshSumRows (fun _ => 0) mask w off = 0 := by
  induction w generalizing off with
  | zero => rfl
  | succ w ih =>
    simp only [walshSumRows, ih]; cases mask off <;> grind

private theorem walshSumRows_eval_poly (P : WalshPoly) (mask : Int → Bool) (w : Nat) (off : Int)
    (h : ∀ t ∈ P, walshSumRows (fun r => spinProd t.2 r) mask w off = 0) :
    walshSumRows (fun r => WalshPoly.eval P r) mask w off = 0 := by
  induction P with
  | nil => exact walshSumRows_zero mask w off
  | cons t rest ih =>
    have hstep : (fun r => WalshPoly.eval (t :: rest) r) =
        (fun r => t.1 * spinProd t.2 r + WalshPoly.eval rest r) := rfl
    rw [hstep, walshSumRows_add, walshSumRows_const_mul,
      h t (by simp), Int.mul_zero, Int.zero_add, ih (fun u hu => h u (by simp [hu]))]

private theorem walshSumRows_spinProd_flip (s : List Int) (p : Int) (mask : Int → Bool)
    (w : Nat) (off : Int) (hmem : p ∈ s) (hnd : StrictlyIncreasing s)
    (hp : off ≤ p ∧ p < off + w) (hmask : mask p = false) :
    walshSumRows (fun r => spinProd s r) mask w off = 0 := by
  have hspin_upd : ∀ (s' : List Int) (row : Int → Bool) (q : Int) (b : Bool),
      q ∉ s' → spinProd s' (fun x => if x = q then b else row x) = spinProd s' row := by
    intro s' row q b hq
    induction s' with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.mem_cons, not_or] at hq
      change spin (if a = q then b else row a) *
          spinProd rest (fun x => if x = q then b else row x) =
        spin (row a) * spinProd rest row
      rw [ite_eq_right (Ne.symm hq.1), ih hq.2]
  have hspin_one : ∀ (s' : List Int) (row : Int → Bool) (q : Int) (b : Bool),
      StrictlyIncreasing s' → q ∈ s' →
      spinProd s' (fun x => if x = q then b else row x) =
        spin b * spinProd (s'.erase q) row := by
    intro s' row q b hinc hm
    induction s' with
    | nil => cases hm
    | cons a rest ih =>
      have hna : a ∉ rest := fun hin => by
        have := strictlyIncreasing_head_lt hinc a hin; omega
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · rw [List.erase_cons_head]
        change spin (if q = q then b else row q) *
            spinProd rest (fun x => if x = q then b else row x) =
          spin b * spinProd rest row
        rw [ite_eq_left rfl, hspin_upd rest row q b hna]
      · have hne : a ≠ q := fun heq => hna (heq ▸ hm')
        have hinc_rest : StrictlyIncreasing rest := by
          cases rest with | nil => trivial | cons _ _ => exact hinc.2
        rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hne)]
        change spin (if a = q then b else row a) *
            spinProd rest (fun x => if x = q then b else row x) =
          spin b * (spin (row a) * spinProd (rest.erase q) row)
        rw [ite_eq_right hne, ih hinc_rest hm']
        grind
  induction w generalizing off s with
  | zero => omega
  | succ w ih =>
    simp only [walshSumRows]
    by_cases h : off = p
    · subst h
      have hcg : ∀ (k : Nat) (o : Int) (f1 f2 : (Int → Bool) → Int),
          (∀ r, f1 r = -f2 r) →
          walshSumRows f1 mask k o = -walshSumRows f2 mask k o := by
        intro k o f1 f2 hf
        induction k generalizing o f1 f2 with
        | zero => exact hf _
        | succ k ihk =>
          simp only [walshSumRows, ihk (o + 1) _ _ (fun _ => hf _)]
          cases mask o <;> grind
      rw [hmask]; simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      have hneg := hcg w (off + 1)
        (fun r => spinProd s (fun x => if x = off then false else r x))
        (fun r => spinProd s (fun x => if x = off then true else r x))
        (fun r => by
          rw [hspin_one s r off false hnd hmem, hspin_one s r off true hnd hmem]
          simp [spin])
      omega
    · have h0 := ih s (off + 1) hmem hnd (by omega)
      have hcg : ∀ (b : Bool),
          walshSumRows (fun r => spinProd s (fun x => if x = off then b else r x)) mask w (off + 1) =
            0 := by
        intro b
        by_cases hmo : off ∈ s
        · have hinc_e : StrictlyIncreasing (s.erase off) := strictlyIncreasing_erase hnd off
          have hmem_e : p ∈ s.erase off := (List.mem_erase_of_ne (Ne.symm h)).mpr hmem
          have heq : (fun r => spinProd s (fun x => if x = off then b else r x)) =
              (fun r => spin b * spinProd (s.erase off) r) :=
            funext (fun r => hspin_one s r off b hnd hmo)
          rw [heq, walshSumRows_const_mul, ih (s.erase off) (off + 1) hmem_e hinc_e (by omega),
            Int.mul_zero]
        · have heq : (fun r => spinProd s (fun x => if x = off then b else r x)) =
              (fun r => spinProd s r) :=
            funext (fun r => hspin_upd s r off b hmo)
          rw [heq, h0]
      rw [hcg false, hcg true]
      cases mask off <;> grind

private theorem exists_unmasked_of_wt_lt {w : Nat} {s : List Int} {mask : Int → Bool} {off : Int}
    (hinc : StrictlyIncreasing s) (hbd : ∀ p ∈ s, off ≤ p ∧ p < off + w)
    (hlt : maskWeight w mask off < s.length) :
    ∃ p ∈ s, mask p = false := by
  induction w generalizing off s with
  | zero =>
    cases s with
    | nil => simp [maskWeight] at hlt
    | cons p _ => have := hbd p (by simp); omega
  | succ w ih =>
    simp only [maskWeight] at hlt
    by_cases hmem : off ∈ s
    · cases hm : mask off
      · exact ⟨off, hmem, hm⟩
      · have hinc_e : StrictlyIncreasing (s.erase off) := strictlyIncreasing_erase hinc off
        have hlen : (s.erase off).length + 1 = s.length := by
          have := List.length_erase_of_mem hmem
          have := List.length_pos_of_mem hmem
          omega
        simp only [hm, ↓reduceIte] at hlt
        obtain ⟨p, hp, hpm⟩ := ih (off := off + 1) hinc_e
          (fun q hq => by
            have hqm := List.mem_of_mem_erase hq
            have hne : q ≠ off := fun heq => not_mem_erase_of_strictlyIncreasing hinc off (heq ▸ hq)
            have := hbd q hqm
            omega)
          (by omega)
        exact ⟨p, List.mem_of_mem_erase hp, hpm⟩
    · have hbd' : ∀ p ∈ s, off + 1 ≤ p ∧ p < off + 1 + w := by
        intro p hp
        have := hbd p hp
        have hne : p ≠ off := fun heq => hmem (heq ▸ hp)
        omega
      have hlt' : maskWeight w mask (off + 1) < s.length := by
        cases hm : mask off <;> simp [hm] at hlt <;> omega
      exact ih hinc hbd' hlt'

private theorem walshInner_add' {w : Nat} (u v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (Vec.add u v) mask off = walshInner u mask off + walshInner v mask off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih => cases u; cases v; simp only [Vec.add, walshInner, ih]; cases mask off <;> grind

private theorem walshInner_sub' {w : Nat} (u v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (Vec.sub u v) mask off = walshInner u mask off - walshInner v mask off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih => cases u; cases v; simp only [Vec.sub, walshInner, ih]; cases mask off <;> grind

private theorem walshInner_vecScale (k : Int) {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (vecScale k v) mask off = k * walshInner v mask off := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih => cases v; simp only [vecScale, walshInner, ih]; cases mask off <;> grind

private theorem pullStep_add {m : Nat} (u v : Vec m) :
    pullStep (Vec.add u v) = Vec.add (pullStep u) (pullStep v) := by
  have haux : ∀ {k : Nat} (x y : Vec k) (a b : Bool),
      pullStepAux (Vec.add x y) a b = Vec.add (pullStepAux x a b) (pullStepAux y a b) := by
    intro k x y a b
    induction k generalizing a b with
    | zero => cases x; cases y; rfl
    | succ k ih =>
      cases x; cases y; simp only [Vec.add, pullStepAux]
      cases rule a b false <;> cases rule a b true <;> simp [ih]
  simp [pullStep, Vec.add, haux]

private theorem pullStep_vecScale (k : Int) {m : Nat} (u : Vec m) :
    pullStep (vecScale k u) = vecScale k (pullStep u) := by
  have haux : ∀ {j : Nat} (x : Vec j) (a b : Bool),
      pullStepAux (vecScale k x) a b = vecScale k (pullStepAux x a b) := by
    intro j x a b
    induction j generalizing a b with
    | zero => cases x; rfl
    | succ j ih =>
      cases x; simp only [vecScale, pullStepAux]
      cases rule a b false <;> cases rule a b true <;> simp [ih]
  simp [pullStep, vecScale, haux]

private theorem padRight_add {w : Nat} (u v : Vec w) :
    padRight (Vec.add u v) = Vec.add (padRight u) (padRight v) :=
  (add_padRight u v).symm

private theorem padRight_vecScale (k : Int) {w : Nat} (u : Vec w) :
    padRight (vecScale k u) = vecScale k (padRight u) := by
  induction w with
  | zero => cases u; rfl
  | succ w ih => cases u; simp [padRight, vecScale, ih]

/-- Every `PairGap3` potential `spinProdVec m R` supported inside `[0, m)` produces a zero
Walsh column across all coefficients of Hamming weight below `R.length`. -/
theorem pairGap3_zero_walsh_column {m : Nat} {R : List Int} (hg : PairGap3 R)
    (hbd : ∀ p ∈ R, 0 ≤ p ∧ p < (m : Int)) (mask : Int → Bool)
    (hw : maskWeight (m + 2) mask (-1) < R.length) :
    walshInner (coboundaryVec 0 (spinProdVec m R)) mask (-1) = 0 := by
  obtain ⟨hpure, hdom, heval⟩ := pairGap3_step_order_preserved hg hbd
  have hscaled : (2 : Int) ^ pairBlockCount R *
      walshInner (coboundaryVec 0 (spinProdVec m R)) mask (-1) = 0 := by
    rw [walshInner_eq_walshSumRows, ← walshSumRows_const_mul]
    have hfun : (fun r => (2 : Int) ^ pairBlockCount R *
          Vec.eval (coboundaryVec 0 (spinProdVec m R)) r (-1)) =
        (fun r => WalshPoly.eval (pairGapDiffPoly R) r) := by
      funext r
      rw [eval_coboundaryVec, Int.zero_mul, Int.zero_add, spinProdVec,
        eval_spinProdVecAt m 0 R (stepCfg r) (fun p hp => by have := hbd p hp; omega),
        eval_spinProdVecAt m 0 R r (fun p hp => by have := hbd p hp; omega),
        heval r]
    rw [hfun]
    apply walshSumRows_eval_poly
    intro t ht
    obtain ⟨hinc, hlen⟩ := hpure t ht
    have htb : ∀ p ∈ t.2, (-1 : Int) ≤ p ∧ p < (-1 : Int) + (m + 2 : Nat) := hdom t ht
    obtain ⟨p, hpm, hmask⟩ := exists_unmasked_of_wt_lt hinc htb (Nat.lt_of_lt_of_le hw hlen)
    exact walshSumRows_spinProd_flip t.2 p mask (m + 2) (-1) hpm hinc (htb p hpm) hmask
  have hpos : (0 : Int) < (2 : Int) ^ pairBlockCount R := Int.pow_pos (by decide)
  rcases Int.mul_eq_zero.mp hscaled with h1 | h2
  · omega
  · exact h2

/-- Adding any integer multiple of a `PairGap3` potential `spinProdVec m R` supported inside
`[0, m)` leaves every Walsh coefficient of `coboundaryVec S psi` of weight below `R.length`
unchanged. -/
theorem pairGap3_coboundary_gauge_invariance {m : Nat} {R : List Int} (hg : PairGap3 R)
    (hbd : ∀ p ∈ R, 0 ≤ p ∧ p < (m : Int)) (S k : Int) (psi : Vec m)
    (mask : Int → Bool) (hw : maskWeight (m + 2) mask (-1) < R.length) :
    walshInner (coboundaryVec S (Vec.add psi (vecScale k (spinProdVec m R)))) mask (-1) =
      walshInner (coboundaryVec S psi) mask (-1) := by
  have hdecomp : coboundaryVec S (Vec.add psi (vecScale k (spinProdVec m R))) =
      Vec.add (coboundaryVec S psi) (vecScale k (coboundaryVec 0 (spinProdVec m R))) := by
    simp only [coboundaryVec, pullStep_add, pullStep_vecScale, padRight_add, padRight_vecScale]
    have hpl_add : ∀ {w : Nat} (u v : Vec w), padLeft (Vec.add u v) = Vec.add (padLeft u) (padLeft v) :=
      fun _ _ => rfl
    have hpl_sc : ∀ {w : Nat} (u : Vec w), padLeft (vecScale k u) = vecScale k (padLeft u) :=
      fun _ => rfl
    rw [hpl_add, hpl_sc]
    have hz : spin0Vec 0 m = constVec (m + 2) 0 := by
      simp [spin0Vec, padLeft, constVec]
    rw [hz]
    have hgen : ∀ {w : Nat} (a b c d e : Vec w),
        Vec.sub (Vec.add a (Vec.add b (vecScale k c))) (Vec.add d (vecScale k e)) =
        Vec.add (Vec.sub (Vec.add a b) d) (vecScale k (Vec.sub (Vec.add (constVec w 0) c) e)) := by
      intro w a b c d e
      induction w with
      | zero =>
        cases a; cases b; cases c; cases d; cases e
        simp only [Vec.add, Vec.sub, vecScale, constVec]
        grind
      | succ w ih =>
        cases a; cases b; cases c; cases d; cases e
        simp only [Vec.add, Vec.sub, vecScale, constVec, ih]
    exact hgen ..
  rw [hdecomp, walshInner_add', walshInner_vecScale,
    pairGap3_zero_walsh_column hg hbd mask hw, Int.mul_zero, Int.add_zero]

end Ruliology.CellularAutomata.Rule30OrderSixWalsh
