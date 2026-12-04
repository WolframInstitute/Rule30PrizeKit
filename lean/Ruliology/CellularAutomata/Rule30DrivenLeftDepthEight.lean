module

public import Ruliology.CellularAutomata.Rule30DrivenLeftDepthTwo
public import Ruliology.CellularAutomata.Rule30DrivenParentBand
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred4
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred5
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred6
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred7
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred8

/-!
# Rule 30: Driven Left-Edge Inverse Cutoffs (`k = 4..8`) and Width-2 Parent-Band Periodicity

`Rule30DrivenLeftDepthTwo` and `Rule30DrivenParentBand` establish the inverse-tick edge
cutoffs for `k = 1, 2, 3` at `(8, 9)`, `(24, 25)`, and `(31, 32)`, proving
`TargetAt 1 9`, `TargetAt 2 25`, `TargetAt 3 32`, recurrent ancestor edges up to `k = 3`, and
width-1 parent-band periodicity from age 31.

Here we extend the capped wall-absorption forward trace to `bCap = 91` (`t ≤ 132`, compressed via
`SW = 6` inner-bit subset grouping into 42,212 groups in `DrivenLeftForward`, checked with
`decide +kernel`) and combine it with five sideways predecessor DAG certificates
(`DrivenLeftPred4..8`, 116,940 DAG nodes checked with `decide +kernel`) plus five wall-mask
counterexample witnesses to establish the sharp inverse-tick cutoffs for `k = 4..8`:

* `k = 4`: `(72, 73)` (`ExactAt 4 2 72`, `ExactAt 4 1 73`, `¬ ExactAt 4 2 71`, `¬ ExactAt 4 1 72`)
* `k = 5`: `(81, 82)` (`ExactAt 5 2 81`, `ExactAt 5 1 82`, `¬ ExactAt 5 2 80`, `¬ ExactAt 5 1 81`)
* `k = 6`: `(108, 109)` (`ExactAt 6 2 108`, `ExactAt 6 1 109`, `¬ ExactAt 6 2 107`, `¬ ExactAt 6 1 108`)
* `k = 7`: `(131, 132)` (`ExactAt 7 2 131`, `ExactAt 7 1 132`, `¬ ExactAt 7 2 130`, `¬ ExactAt 7 1 131`)
* `k = 8`: `(132, 133)` (`ExactAt 8 2 132`, `ExactAt 8 1 133`, `¬ ExactAt 8 2 131`, `¬ ExactAt 8 1 132`)

Downstream via `Rule30DrivenParentBand`, these give all-age structural theorems over arbitrary
walls and left starts:
* `targetAt_four_through_eight`: `TargetAt 4 73`, `TargetAt 5 82`,
  `TargetAt 6 109`, `TargetAt 7 132`, and `TargetAt 8 133`;
* `recurrent_ancestors_edge_four_to_eight`: 4-, 5-, 6-, 7-, and 8-step
  full-line ancestor edges of every recurrent black-edged row;
* `parent_band_history_three_to_seven`: 3- through 7-step autonomous left-diagonal
  histories of driven parent bands;
* `parent_band_width_two_on_cycle_from_81`: width-2 parent-band periodicity
  on every recurrent cycle from age 81 onward (via `ExactAt 5 2 81`, `2 ^ 2 = 4`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenLeftDepthEight

open Ruliology.CellularAutomata
open Rule30Jen Rule30DrivenLeft Rule30EveryKLine Rule30FiniteConfigs
open Rule30Realization Rule30FiniteDiagonals Rule30UniversalLeftSide
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30EveryKStatement
open Rule30DrivenLeftDepthTwo Rule30DrivenParentBand
open Rule30Certificates.DrivenLeftForward
open Rule30Certificates.DrivenLeftPred
open Rule30Certificates.DrivenLeftPred4
open Rule30Certificates.DrivenLeftPred5
open Rule30Certificates.DrivenLeftPred6
open Rule30Certificates.DrivenLeftPred7
open Rule30Certificates.DrivenLeftPred8

/-! ## Bitwise & mask decomposition helpers -/

private theorem stepKFwd_eq_stepK (K v : Nat) : stepKFwd K v = stepK K v := by
  unfold stepKFwd stepK
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

private theorem testBit_bit_add_two_mul (b : Bool) (m : Nat) :
    ((if b then 1 else 0) + 2 * m).testBit 0 = b ∧
    ∀ j, ((if b then 1 else 0) + 2 * m).testBit (j + 1) = m.testBit j := by
  refine ⟨?_, fun j => ?_⟩
  · cases b <;> simp [Nat.testBit_zero, Nat.add_mul_mod_self_left]
  · cases b <;> simp [Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem testBit_revMaskAux (mask : Nat) :
    ∀ (len idx : Nat), (revMaskAux mask len).testBit idx = (decide (idx < len) && mask.testBit (len - 1 - idx))
  | 0, _ => by simp [revMaskAux]
  | rem + 1, 0 => by unfold revMaskAux; rw [(testBit_bit_add_two_mul _ _).1]; simp
  | rem + 1, idx + 1 => by
    unfold revMaskAux
    rw [(testBit_bit_add_two_mul _ _).2 idx, testBit_revMaskAux mask rem idx]
    have hsub : rem - 1 - idx = rem + 1 - 1 - (idx + 1) := by omega
    rw [hsub]; simp [Nat.succ_lt_succ_iff]

private theorem testBit_add_shiftLeft {p u w : Nat} (hp : p < 2 ^ w) (j : Nat) :
    (p + (u <<< w)).testBit j = if j < w then p.testBit j else u.testBit (j - w) := by
  by_cases hj : j < w
  · simp only [hj, ↓reduceIte]
    have hmod : (p + (u <<< w)) % 2 ^ w = p := by
      rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    have htb := congrArg (fun x => x.testBit j) hmod
    rwa [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] at htb
  · simp only [hj, ↓reduceIte]
    have hdiv : (p + (u <<< w)) >>> w = u := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hp, Nat.zero_add]
    have htb := congrArg (fun x => x.testBit (j - w)) hdiv
    rwa [Nat.testBit_shiftRight, show w + (j - w) = j by omega] at htb

private theorem testBit_add_cond_two_pow {core len : Nat} (hlt : core < 2 ^ len) (c : Bool) (j : Nat) :
    (core + (if c then 2 ^ len else 0)).testBit j =
      if j < len then core.testBit j else if j = len then c else false := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases hj : j < len
    · simp [hj]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hj]
  · simp only [↓reduceIte]
    rcases Nat.lt_trichotomy j len with hj | rfl | hj
    · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]; simp [hj]
    · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp
    · have hlt2 : core + 2 ^ len < 2 ^ (len + 1) := by rw [Nat.pow_succ]; omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [show ¬ j < len by omega, show j ≠ len by omega]

private theorem mono_of_step {f : Nat → Nat} {N : Nat}
    (hstep : ∀ i, i < N → f i ≤ f (i + 1)) :
    ∀ {a b : Nat}, a ≤ b → b ≤ N → f a ≤ f b
  | a, 0, hab, _ => by
    cases a with
    | zero => exact Nat.le_refl _
    | succ _ => omega
  | a, b + 1, hab, hbN => by
    by_cases heq : a = b + 1
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_trans (mono_of_step hstep (by omega) (by omega)) (hstep b (by omega))

private theorem mono_unique_slot {f : Nat → Nat} {N a b idx : Nat}
    (hmono : ∀ x y, x ≤ y → y ≤ N → f x ≤ f y)
    (haN : a + 1 ≤ N) (hbN : b + 1 ≤ N)
    (ha0 : f a ≤ idx) (ha1 : idx < f (a + 1))
    (hb0 : f b ≤ idx) (hb1 : idx < f (b + 1)) : a = b := by
  by_cases hlt : a < b
  · have := hmono (a + 1) b (by omega) (by omega); omega
  · by_cases hgt : b < a
    · have := hmono (b + 1) a (by omega) (by omega); omega
    · omega

private theorem decomp_of_groupCoversMask {w g m : Nat} (h : groupCoversMask w g m = true) :
    grpP g < 2 ^ w ∧
    ((m >>> w) &&& 63) < 64 ∧
    (grpS g).testBit ((m >>> w) &&& 63) = true ∧
    m = grpP g + (((m >>> w) &&& 63) <<< w) ∧
    m < 2 ^ (w + 6) := by
  unfold groupCoversMask at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.one_shiftLeft] at h
  obtain ⟨⟨hp_eq, hs_bit⟩, hm_lt⟩ := h
  rw [Nat.and_two_pow_sub_one_eq_mod] at hp_eq
  have hp_lt : grpP g < 2 ^ w := by rw [hp_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
  have hpow : 2 ^ (w + 6) = 2 ^ w * 64 := Nat.pow_add 2 w 6
  have hdiv_lt : m / 2 ^ w < 64 := Nat.div_lt_of_lt_mul (by omega)
  have hu_eq : (m >>> w) &&& 63 = m / 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hdiv_lt
  refine ⟨hp_lt, by rw [hu_eq]; exact hdiv_lt, hs_bit, ?_, by omega⟩
  rw [hp_eq, hu_eq, Nat.shiftLeft_eq, Nat.mul_comm]
  exact (Nat.mod_add_div m (2 ^ w)).symm

private theorem groupCoversMask_of_decomp {w g p u : Nat}
    (hp_eq : grpP g = p) (hp_lt : p < 2 ^ w) (hu_lt : u < 64)
    (hs_bit : (grpS g).testBit u = true) :
    groupCoversMask w g (p + (u <<< w)) = true := by
  unfold groupCoversMask
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.one_shiftLeft]
  have hmod : (p + (u <<< w)) &&& (2 ^ w - 1) = p := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hp_lt]
  have hdiv : ((p + (u <<< w)) >>> w) &&& 63 = u := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hp_lt, Nat.zero_add,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hu_lt]
  have hlt : p + (u <<< w) + 1 ≤ 2 ^ (w + 6) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add, show (2 ^ 6 : Nat) = 64 from rfl]
    have : u * 2 ^ w ≤ 63 * 2 ^ w := Nat.mul_le_mul_right (2 ^ w) (by omega)
    omega
  exact ⟨⟨by rw [hp_eq, hmod], by rw [hdiv]; exact hs_bit⟩, hlt⟩

/-! ## Forward `bCap = 91` trace coverage (`t = 6..132`) -/

/-- `InFwdLayer t m`: mask `m` is covered by some `SW = 6` group in layer `t` of `DrivenLeftForward`. -/
def InFwdLayer (t m : Nat) : Prop :=
  ∃ idx, layerOff t ≤ idx ∧ idx < layerOff (t + 1) ∧
    groupCoversMask (min (t + 2) 91 - 6) (getGroupRaw idx) m = true

private theorem layerOff_mono_raw :
    allBelow (fun t => Nat.ble (layerOff t) (layerOff (t + 1))) 133 = true := by
  decide +kernel

private theorem layerOff_le_num_raw :
    allBelow (fun t => Nat.ble (layerOff t) numFwdGroups) 134 = true := by
  decide +kernel

private theorem layerOff_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 133) :
    layerOff a ≤ layerOff b :=
  mono_of_step (f := layerOff)
    (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun t => Nat.ble (layerOff t) (layerOff (t + 1))) layerOff_mono_raw hi))
    hab hb

private theorem layerOff_le_num {t : Nat} (ht : t ≤ 133) : layerOff t ≤ numFwdGroups :=
  Nat.ble_eq.mp (allBelow_at (f := fun t => Nat.ble (layerOff t) numFwdGroups) layerOff_le_num_raw (by omega))

private def base6Covers : Bool :=
  (reachableBands 91 6).all fun m =>
    anyRange (fun idx => groupCoversMask 2 (getGroupRaw idx) m) (layerOff 6) (layerOff 7 - layerOff 6)

private theorem base6Covers_ok : base6Covers = true := by decide +kernel

private theorem inFwdLayer_six {m : Nat} (hm : m ∈ reachableBands 91 6) : InFwdLayer 6 m := by
  have h1 := List.all_eq_true.mp base6Covers_ok m hm
  obtain ⟨idx, hlo, hhi, hcov⟩ := anyRange_iff.mp h1
  have hle : layerOff 6 ≤ layerOff 7 := layerOff_mono (by decide) (by decide)
  exact ⟨idx, hlo, by change idx < layerOff 7; omega, hcov⟩

private def capUpper (b2 b1 : Bool) (u : Nat) : Nat :=
  (stepK 8 ((if b2 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * u))) >>> 2

private def growUpper5 (b1 : Bool) (u : Nat) : Nat :=
  (stepK 7 ((if b1 then 1 else 0) + 2 * u)) >>> 2

private theorem capUpper_atom_raw :
    allBelow (fun u =>
      (capAtom false false u).testBit (capUpper false false u) &&
      (capAtom false true u).testBit (capUpper false true u) &&
      (capAtom true false u).testBit (capUpper true false u) &&
      (capAtom true true u).testBit (capUpper true true u)) 64 = true := by
  decide +kernel

private theorem capUpper_in_atom (b2 b1 : Bool) {u : Nat} (hu : u < 64) :
    capUpper b2 b1 u < 64 ∧ (capAtom b2 b1 u).testBit (capUpper b2 b1 u) = true := by
  have hlt : capUpper b2 b1 u < 64 := by
    unfold capUpper
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))
  have hrow := allBelow_at capUpper_atom_raw hu
  simp only [Bool.and_eq_true] at hrow
  refine ⟨hlt, ?_⟩
  cases b2 <;> cases b1
  · exact hrow.1.1.1
  · exact hrow.1.1.2
  · exact hrow.1.2
  · exact hrow.2

private def growAtomPairCheck (b1 : Bool) (u : Nat) (ext : Bool) : Bool :=
  (!u.testBit 5 || (ext == !u.testBit 4)) == false ||
  (growAtom b1 u).testBit (growUpper5 b1 u + (if ext then 32 else 0) + (if u.testBit 0 then 64 else 0))

private theorem growUpper_atom_raw :
    allBelow (fun u =>
      growAtomPairCheck false u false && growAtomPairCheck false u true &&
      growAtomPairCheck true u false && growAtomPairCheck true u true) 64 = true := by
  decide +kernel

private theorem growUpper_in_atom (b1 : Bool) {u : Nat} (hu : u < 64) (ext : Bool)
    (hext : u.testBit 5 = true → ext = !u.testBit 4) :
    growUpper5 b1 u + (if ext then 32 else 0) < 64 ∧
    (growAtom b1 u).testBit (growUpper5 b1 u + (if ext then 32 else 0) + (if u.testBit 0 then 64 else 0)) = true := by
  have h5_lt : growUpper5 b1 u < 32 := by
    unfold growUpper5
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))
  have hlt : growUpper5 b1 u + (if ext then 32 else 0) < 64 := by split <;> omega
  have hrow := allBelow_at growUpper_atom_raw hu
  simp only [Bool.and_eq_true] at hrow
  have hchk : growAtomPairCheck b1 u ext = true := by
    cases b1 <;> cases ext
    · exact hrow.1.1.1
    · exact hrow.1.1.2
    · exact hrow.1.2
    · exact hrow.2
  unfold growAtomPairCheck at hchk
  have hcond : (!u.testBit 5 || (ext == !u.testBit 4)) = true := by
    cases hb5 : u.testBit 5
    · simp
    · simp [hext hb5]
  rw [hcond] at hchk
  simp only [Bool.true_beq, Bool.false_or] at hchk
  exact ⟨hlt, hchk⟩

private theorem v7_testBit (b1 : Bool) (u k : Nat) :
    ((if b1 then 1 else 0) + 2 * u).testBit k =
      if k = 0 then b1 else u.testBit (k - 1) := by
  cases k with
  | zero => rw [(testBit_bit_add_two_mul b1 u).1]; simp
  | succ k => rw [(testBit_bit_add_two_mul b1 u).2 k]; simp

private theorem v8_testBit (b2 b1 : Bool) (u k : Nat) :
    ((if b2 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * u)).testBit k =
      if k = 0 then b2 else if k = 1 then b1 else u.testBit (k - 2) := by
  cases k with
  | zero => rw [(testBit_bit_add_two_mul b2 _).1]; simp
  | succ k =>
    rw [(testBit_bit_add_two_mul b2 _).2 k, v7_testBit]
    cases k <;> simp

private theorem stepK_low_eq {w K p u j : Nat} (hp : p < 2 ^ w) (hj : j < w) (hwK : w ≤ K) :
    (stepK K (p + (u <<< w))).testBit j = (stepK w p).testBit j := by
  have hjK : j < K := by omega
  rcases j with _ | _ | j
  · rw [stepK_bit_zero (by omega), stepK_bit_zero (by omega), testBit_add_shiftLeft hp 0]
    simp [hj]
  · rw [stepK_bit_one (by omega), stepK_bit_one (by omega),
      testBit_add_shiftLeft hp 0, testBit_add_shiftLeft hp 1]
    simp [show 0 < w by omega, hj]
  · rw [stepK_bit_step (by omega), stepK_bit_step hj,
      testBit_add_shiftLeft hp j, testBit_add_shiftLeft hp (j + 1), testBit_add_shiftLeft hp (j + 2)]
    simp [show j < w by omega, show j + 1 < w by omega, hj]

private theorem stepK_cap_decomp {w p u : Nat} (hw : 2 ≤ w) (hp : p < 2 ^ w) :
    stepK (w + 6) (p + (u <<< w)) =
      stepKFwd w p + ((capUpper (p.testBit (w - 2)) (p.testBit (w - 1)) u) <<< w) := by
  rw [stepKFwd_eq_stepK]
  have hcore_lt : stepK w p < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hcap_lt : capUpper (p.testBit (w - 2)) (p.testBit (w - 1)) u < 64 := by
    unfold capUpper; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_add_shiftLeft hcore_lt j]
  by_cases hjw : j < w
  · simp only [hjw, ↓reduceIte]
    exact stepK_low_eq hp hjw (by omega)
  · simp only [hjw, ↓reduceIte]
    by_cases hj6 : j < w + 6
    · let r := j - w
      have hr6 : r < 6 := by dsimp [r]; omega
      have hj_eq : j = (w - 2 + r) + 2 := by dsimp [r]; omega
      rw [hj_eq, stepK_bit_step (by omega)]
      unfold capUpper
      rw [Nat.testBit_shiftRight, show 2 + (w - 2 + r + 2 - w) = r + 2 by omega,
        stepK_bit_step (by omega)]
      have m_at : ∀ k, (p + (u <<< w)).testBit (w - 2 + k) =
          ((if p.testBit (w - 2) then 1 else 0) +
            2 * ((if p.testBit (w - 1) then 1 else 0) + 2 * u)).testBit k := by
        intro k
        rw [testBit_add_shiftLeft hp (w - 2 + k), v8_testBit]
        rcases k with _ | _ | k
        · rw [ite_eq_left (by omega : w - 2 + 0 < w), show w - 2 + 0 = w - 2 by omega]; simp
        · rw [ite_eq_left (by omega : w - 2 + 1 < w), show w - 2 + 1 = w - 1 by omega]; simp
        · rw [ite_eq_right (by omega : ¬ (w - 2 + (k + 2) < w)), show w - 2 + (k + 2) - w = k by omega]; simp
      rw [show w - 2 + r + 1 = w - 2 + (r + 1) by omega,
        show w - 2 + r + 2 = w - 2 + (r + 2) by omega,
        m_at r, m_at (r + 1), m_at (r + 2)]
    · have hlhs : stepK (w + 6) (p + (u <<< w)) < 2 ^ (w + 6) := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlhs (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcap_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ j - w by omega)))]

private theorem stepK_grow_decomp {w p u : Nat} (hw : 2 ≤ w) (hp : p < 2 ^ w) (ext : Bool) :
    stepK (w + 6) (p + (u <<< w)) + (if ext then 2 ^ (w + 6) else 0) =
      (stepKFwd w p + (if xor (p.testBit (w - 2)) (p.testBit (w - 1) || u.testBit 0) then 1 <<< w else 0)) +
      ((growUpper5 (p.testBit (w - 1)) u + (if ext then 32 else 0)) <<< (w + 1)) := by
  rw [stepKFwd_eq_stepK, Nat.one_shiftLeft]
  have hcore_lt : stepK w p < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  let bitW := xor (p.testBit (w - 2)) (p.testBit (w - 1) || u.testBit 0)
  have hpNext_lt : stepK w p + (if bitW then 2 ^ w else 0) < 2 ^ (w + 1) := by
    rw [Nat.pow_succ]; split <;> omega
  have hg5_lt : growUpper5 (p.testBit (w - 1)) u < 2 ^ 5 := by
    unfold growUpper5; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))
  have hlhs_core : stepK (w + 6) (p + (u <<< w)) < 2 ^ (w + 6) := Nat.mod_lt _ (Nat.two_pow_pos _)
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_add_cond_two_pow hlhs_core ext j, testBit_add_shiftLeft hpNext_lt j]
  by_cases hjw1 : j < w + 1
  · simp only [hjw1, show j < w + 6 by omega, ↓reduceIte]
    rw [testBit_add_cond_two_pow hcore_lt bitW j]
    by_cases hjw : j < w
    · simp only [hjw, ↓reduceIte]; exact stepK_low_eq hp hjw (by omega)
    · have hjeq : j = w := by omega
      rw [hjeq]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have hsw := stepK_bit_step (K := w + 6) (j := w - 2) (by omega) (p + (u <<< w))
      rw [show w - 2 + 2 = w by omega] at hsw
      rw [hsw, testBit_add_shiftLeft hp (w - 2), testBit_add_shiftLeft hp (w - 2 + 1),
        testBit_add_shiftLeft hp w,
        ite_eq_left (by omega : w - 2 < w), ite_eq_left (by omega : w - 2 + 1 < w),
        ite_eq_right (Nat.lt_irrefl w),
        show w - 2 + 1 = w - 1 by omega, Nat.sub_self]
  · simp only [hjw1, ↓reduceIte]
    rw [show (32 : Nat) = 2 ^ 5 from rfl, testBit_add_cond_two_pow hg5_lt ext (j - (w + 1))]
    by_cases hj6 : j < w + 6
    · have hr5 : j - (w + 1) < 5 := by omega
      simp only [hj6, hr5, ↓reduceIte]
      let r := j - (w + 1)
      have hj_eq : j = (w - 1 + r) + 2 := by dsimp [r]; omega
      rw [hj_eq, stepK_bit_step (by omega)]
      unfold growUpper5
      rw [Nat.testBit_shiftRight, show 2 + (w - 1 + r + 2 - (w + 1)) = r + 2 by omega,
        stepK_bit_step (by omega)]
      have m_at : ∀ k, (p + (u <<< w)).testBit (w - 1 + k) =
          ((if p.testBit (w - 1) then 1 else 0) + 2 * u).testBit k := by
        intro k
        rw [testBit_add_shiftLeft hp (w - 1 + k), v7_testBit]
        rcases k with _ | k
        · rw [ite_eq_left (by omega : w - 1 + 0 < w), show w - 1 + 0 = w - 1 by omega]; simp
        · rw [ite_eq_right (by omega : ¬ (w - 1 + (k + 1) < w)), show w - 1 + (k + 1) - w = k by omega]; simp
      rw [show w - 1 + r + 1 = w - 1 + (r + 1) by omega,
        show w - 1 + r + 2 = w - 1 + (r + 2) by omega,
        m_at r, m_at (r + 1), m_at (r + 2)]
    · simp only [hj6, show ¬ (j - (w + 1) < 5) by omega, ↓reduceIte]
      by_cases hjeq : j = w + 6
      · rw [hjeq]; simp [show w + 6 - (w + 1) = 5 by omega]
      · simp [hjeq, show j - (w + 1) ≠ 5 by omega]

private theorem inFwdLayer_step {t m c : Nat} (ht6 : 6 ≤ t) (ht132 : t < 132)
    (hm : InFwdLayer t m) (hc : c ∈ stepBandOne 91 t (min (t + 2) 91) m) :
    InFwdLayer (t + 1) c := by
  obtain ⟨idx, hlo, hhi, hcov⟩ := hm
  have hidx_lt : idx < numFwdGroups := Nat.lt_of_lt_of_le hhi (layerOff_le_num (by omega))
  have hchk := checkFwdGroup_of_lt hidx_lt
  unfold checkFwdGroup at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨htg6, htg132⟩, htg_lo⟩, htg_hi⟩, _⟩, hbody⟩ := hchk
  have htg_eq : grpT (getGroupRaw idx) = t :=
    mono_unique_slot (fun x y hxy hy => layerOff_mono hxy hy)
      (by omega) (by omega) htg_lo htg_hi hlo hhi
  rw [htg_eq, ite_eq_right (by omega : ¬ 132 ≤ t)] at hbody
  let len := min (t + 2) 91
  let w := len - 6
  let g := getGroupRaw idx
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_groupCoversMask hcov
  by_cases ht89 : 89 ≤ t
  · -- Capped regime (`len = 91, w = 85`)
    have hlen91 : min (t + 2) 91 = 91 := by omega
    have hlen91' : min (t + 1 + 2) 91 = 91 := by omega
    have hw85 : min (t + 2) 91 - 6 = 85 := by omega
    rw [ite_eq_left ht89] at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hbody
    obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_t0⟩, hreq_sub⟩ := hbody
    have hc_eq : c = stepK 91 m := by
      rw [hlen91] at hc
      unfold stepBandOne at hc
      rw [ite_eq_right (by omega)] at hc
      simpa using hc
    rw [hw85] at hp_lt hu_lt hs_bit hm_eq
    let b2 := (grpP g).testBit 83
    let b1 := (grpP g).testBit 84
    let u := (m >>> 85) &&& 63
    obtain ⟨hu'_lt, hatom⟩ := capUpper_in_atom b2 b1 hu_lt
    have himg := imgCap_has_atom b2 b1 (grpS g) u hu_lt hs_bit hatom
    have hts_bit : (grpS (getGroupRaw (grpTgt0 g))).testBit (capUpper b2 b1 u) = true := by
      have hc1 := congrArg (fun x => x.testBit (capUpper b2 b1 u)) hreq_sub
      rwa [Nat.testBit_and, himg, Bool.true_and] at hc1
    refine ⟨grpTgt0 g, ht0_lo, ht0_hi, ?_⟩
    rw [hlen91', show 91 - 6 = 85 from rfl, hc_eq, hm_eq, show (91 : Nat) = 85 + 6 from rfl,
      stepK_cap_decomp (by decide) hp_lt]
    have hcore_lt : stepKFwd 85 (grpP g) < 2 ^ 85 := by
      rw [stepKFwd_eq_stepK]; exact Nat.mod_lt _ (Nat.two_pow_pos 85)
    exact groupCoversMask_of_decomp hp_t0 hcore_lt hu'_lt hts_bit
  · -- Growing regime (`6 ≤ t < 89`, `len = t + 2`, `w = t - 4 ≥ 2`)
    rw [ite_eq_right ht89] at hbody
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨heven_ok, hodd_ok⟩ := hbody
    have hlen_eq : min (t + 2) 91 = t + 2 := by omega
    have hnext_w : min (t + 1 + 2) 91 - 6 = w + 1 := by dsimp [w, len]; omega
    have hw_ge2 : 2 ≤ w := by dsimp [w, len]; omega
    have hlen_w6 : min (t + 2) 91 = w + 6 := by dsimp [w, len]; omega
    have hble_if : (if t + 2 ≤ 91 then t + 2 else 91) - 6 = w := by
      rw [ite_eq_left (by omega : t + 2 ≤ 91)]; dsimp [w, len]; omega
    rw [hble_if] at heven_ok hodd_ok
    -- Extract `ext : Bool` from `c ∈ stepBandOne 91 t (w + 6) m`
    let u := (m >>> w) &&& 63
    have hm_b5 : m.testBit (w + 5) = u.testBit 5 := by
      rw [hm_eq, testBit_add_shiftLeft hp_lt (w + 5), ite_eq_right (by omega), show w + 5 - w = 5 by omega]
    have hm_b4 : m.testBit (w + 4) = u.testBit 4 := by
      rw [hm_eq, testBit_add_shiftLeft hp_lt (w + 4), ite_eq_right (by omega), show w + 4 - w = 4 by omega]
    have hex_ext : ∃ ext : Bool,
        (u.testBit 5 = true → ext = !u.testBit 4) ∧
        c = stepK (w + 6) m + (if ext then 2 ^ (w + 6) else 0) := by
      rw [hlen_w6] at hc
      unfold stepBandOne at hc
      rw [ite_eq_left ⟨by omega, by omega⟩, show w + 6 - 2 = w + 4 by omega,
        show w + 6 - 1 = w + 5 by omega, hm_b5, hm_b4] at hc
      cases hb5 : u.testBit 5
      · rw [hb5] at hc
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨u.testBit 4, fun h => Bool.noConfusion h, rfl⟩
        · exact ⟨!u.testBit 4, fun h => Bool.noConfusion h, rfl⟩
      · rw [hb5] at hc
        simp only [↓reduceIte, List.mem_singleton] at hc
        exact ⟨!u.testBit 4, fun _ => rfl, hc⟩
    obtain ⟨ext, hext_cond, hc_eq⟩ := hex_ext
    let b1 := (grpP g).testBit (w - 1)
    let b2 := (grpP g).testBit (w - 2)
    obtain ⟨hu'_lt, hatom⟩ := growUpper_in_atom b1 hu_lt ext hext_cond
    let u' := growUpper5 b1 u + (if ext then 32 else 0)
    have hdecomp := stepK_grow_decomp (u := u) hw_ge2 hp_lt ext
    rw [← hm_eq] at hdecomp
    have hcore_lt : stepKFwd w (grpP g) < 2 ^ w := by
      rw [stepKFwd_eq_stepK]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
    cases hu0 : u.testBit 0
    · -- Even `u`: target `grpTgt0 g` (`reqE = im &&& 2^64 - 1`)
      rw [hu0] at hatom
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hatom
      have himg : (imgGrow b1 (grpS g)).testBit u' = true :=
        imgGrow_has_atom b1 (grpS g) u hu_lt hs_bit hatom
      have hreqE_bit : ((imgGrow b1 (grpS g)) &&& 0xffffffffffffffff).testBit u' = true := by
        rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, decide_eq_true hu'_lt, Bool.true_and]
        exact himg
      have hreqE_nz : (((imgGrow b1 (grpS g)) &&& 0xffffffffffffffff) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        rw [hz] at hreqE_bit; simp at hreqE_bit
      rw [hreqE_nz, Bool.false_or] at heven_ok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at heven_ok
      obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_t0⟩, hsub_t0⟩ := heven_ok
      have hts_bit : (grpS (getGroupRaw (grpTgt0 g))).testBit u' = true := by
        have hc1 := congrArg (fun x => x.testBit u') hsub_t0
        rwa [Nat.testBit_and, hreqE_bit, Bool.true_and] at hc1
      refine ⟨grpTgt0 g, ht0_lo, ht0_hi, ?_⟩
      rw [hnext_w, hc_eq, hdecomp]
      simp only [hu0, Bool.or_false]
      have hpE_lt : stepKFwd w (grpP g) + (if xor b2 b1 then 1 <<< w else 0) < 2 ^ (w + 1) := by
        rw [Nat.one_shiftLeft, Nat.pow_succ]; split <;> omega
      exact groupCoversMask_of_decomp hp_t0 hpE_lt hu'_lt hts_bit
    · -- Odd `u`: target `grpTgt1 g` (`reqO = (im >>> 64) &&& 2^64 - 1`)
      rw [hu0] at hatom
      simp only [↓reduceIte] at hatom
      have himg : (imgGrow b1 (grpS g)).testBit (u' + 64) = true :=
        imgGrow_has_atom b1 (grpS g) u hu_lt hs_bit hatom
      have hreqO_bit : (((imgGrow b1 (grpS g)) >>> 64) &&& 0xffffffffffffffff).testBit u' = true := by
        rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, decide_eq_true hu'_lt, Bool.true_and, Nat.testBit_shiftRight,
          Nat.add_comm 64 u']
        exact himg
      have hreqO_nz : ((((imgGrow b1 (grpS g)) >>> 64) &&& 0xffffffffffffffff) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        rw [hz] at hreqO_bit; simp at hreqO_bit
      rw [hreqO_nz, Bool.false_or] at hodd_ok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hodd_ok
      obtain ⟨⟨⟨ht1_lo, ht1_hi⟩, hp_t1⟩, hsub_t1⟩ := hodd_ok
      have hts_bit : (grpS (getGroupRaw (grpTgt1 g))).testBit u' = true := by
        have hc1 := congrArg (fun x => x.testBit u') hsub_t1
        rwa [Nat.testBit_and, hreqO_bit, Bool.true_and] at hc1
      refine ⟨grpTgt1 g, ht1_lo, ht1_hi, ?_⟩
      rw [hnext_w, hc_eq, hdecomp]
      have hxor_true : xor b2 (b1 || true) = !b2 := by cases b2 <;> cases b1 <;> rfl
      rw [hu0, hxor_true]
      have hpO_lt : stepKFwd w (grpP g) + (if !b2 then 1 <<< w else 0) < 2 ^ (w + 1) := by
        rw [Nat.one_shiftLeft, Nat.pow_succ]; split <;> omega
      exact groupCoversMask_of_decomp hp_t1 hpO_lt hu'_lt hts_bit

private theorem mem_insertUniq_local (x z : Nat) (ys : List Nat) :
    z ∈ insertUniq x ys ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertUniq]
  | cons y ys ih =>
    unfold insertUniq
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, ih, or_left_comm]

private theorem mem_dedupNat_local (z : Nat) (xs : List Nat) :
    z ∈ dedupNat xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x xs ih => simp [dedupNat, mem_insertUniq_local, ih]

private theorem reachableBands_inFwdLayer {t : Nat} (ht6 : 6 ≤ t) (ht132 : t ≤ 132) :
    ∀ {m : Nat}, m ∈ reachableBands 91 t → InFwdLayer t m := by
  obtain ⟨d, rfl⟩ : ∃ d, t = 6 + d := ⟨t - 6, by omega⟩
  induction d with
  | zero => intro m hm; exact inFwdLayer_six hm
  | succ d ih =>
    intro m hm
    rw [show 6 + (d + 1) = (6 + d) + 1 by omega] at hm ⊢
    unfold reachableBands at hm
    rw [mem_dedupNat_local] at hm
    obtain ⟨m0, hm0, hstep⟩ := List.mem_flatMap.mp hm
    exact inFwdLayer_step (by omega) (by omega) (ih (by omega) (by omega) hm0) hstep

/-- Every wall-driven left row `L wall (start2 b) t` (`6 ≤ t ≤ 132`) has its `min (t + 2) 91`-cell
leftmost band covered by `InFwdLayer t`. -/
theorem fwdLayer_complete (wall : Nat → Bool) (b : Bool) {t : Nat}
    (ht6 : 6 ≤ t) (ht132 : t ≤ 132) :
    ∃ m, InFwdLayer t m ∧ MatchesBand (L wall (start2 b) t) t (min (t + 2) 91) m := by
  obtain ⟨m, hmem, hmatch⟩ := reachableBands_complete.1 (bCap := 91) (by decide) wall b t
  exact ⟨m, reachableBands_inFwdLayer ht6 ht132 hmem, hmatch⟩

/-! ## Soundness of `O(1)`-bitwise sideways predecessor DAG edges (`validPredEdge_sound`) -/

private theorem and_one_beq_one (x : Nat) : (x &&& 1 == 1) = x.testBit 0 := by
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (2 ^ 1 : Nat) = 2 from rfl, Nat.testBit_zero]
  cases h : x % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by have := Nat.mod_lt x (by decide : 0 < 2); omega
    subst hk; simp

private theorem shl1_add_toNat (x : Nat) (b : Bool) :
    (x <<< 1) + b.toNat = (if b then 1 else 0) + 2 * x := by
  cases b <;> simp [Nat.shiftLeft_eq] <;> omega

private theorem xor_cancel_right {a b c : Bool} (h : xor a c = xor b c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem validPredEdge_sound {edgeM rMask nxt : Nat} {y z : Int → Bool} {p₀ : Int}
    (hM : 2 ≤ edgeM)
    (hstep : ∀ p, p ≤ p₀ → stepLine z p = y p)
    (hrm : ∀ idx, idx < edgeM + 1 → rMask.testBit idx = y (p₀ - (idx : Int)))
    (hy_tail : ∀ j, edgeM ≤ j → y (p₀ - (j : Int)) = false)
    (hv : validPredEdge edgeM rMask (z p₀) (z (p₀ + 1)) nxt = true) :
    (∀ idx, idx < (edgeM - 1) + 1 → nxt.testBit idx = z (p₀ - (idx : Int))) ∧
    (∀ j, edgeM - 1 ≤ j → z (p₀ - (j : Int)) = false) := by
  unfold validPredEdge at hv
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.one_shiftLeft] at hv
  obtain ⟨⟨hb0, hnxt_lt⟩, hbits⟩ := hv
  rw [and_one_beq_one] at hb0
  have hbit_eq : ∀ u, u < edgeM + 1 →
      xor (nxt.testBit (u + 1)) (nxt.testBit u || (if u = 0 then z (p₀ + 1) else nxt.testBit (u - 1))) =
        y (p₀ - (u : Int)) := by
    intro u hu
    have hc := congrArg (fun v => v.testBit u) hbits
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hu, Bool.true_and,
      Bool.true_and, hrm u hu, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 u,
      Nat.testBit_or, shl1_add_toNat] at hc
    cases u with
    | zero => rwa [(testBit_bit_add_two_mul (z (p₀ + 1)) nxt).1] at hc
    | succ k =>
      rw [(testBit_bit_add_two_mul (z (p₀ + 1)) nxt).2 k] at hc
      simpa using hc
  have hmatch_all : ∀ idx, idx ≤ edgeM + 1 → nxt.testBit idx = z (p₀ - (idx : Int)) := by
    intro idx
    induction idx using Nat.strongRecOn with
    | ind idx ih =>
      intro hle
      rcases idx with _ | _ | k
      · simpa using hb0
      · have heq0 := hbit_eq 0 (by omega)
        simp only [↓reduceIte] at heq0
        have hs0 := hstep p₀ (Int.le_refl _)
        unfold stepLine rule at hs0
        rw [show p₀ - ((0 : Nat) : Int) = p₀ by omega, ← hs0, hb0] at heq0
        rw [show p₀ - ((1 : Nat) : Int) = p₀ - 1 by omega]
        exact xor_cancel_right heq0
      · have heqk := hbit_eq (k + 1) (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 1 - 1 = k by omega] at heqk
        have hsk := hstep (p₀ - ((k + 1 : Nat) : Int)) (by omega)
        unfold stepLine rule at hsk
        have e1 : p₀ - ((k + 1 : Nat) : Int) - 1 = p₀ - ((k + 2 : Nat) : Int) := by omega
        have e2 : p₀ - ((k + 1 : Nat) : Int) + 1 = p₀ - (k : Int) := by omega
        rw [e1, e2] at hsk
        rw [← hsk, ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)] at heqk
        exact xor_cancel_right heqk
  have hz_m1 : z (p₀ - ((edgeM - 1 : Nat) : Int)) = false := by
    rw [← hmatch_all (edgeM - 1) (by omega)]
    exact Nat.testBit_lt_two_pow (by omega)
  have hz_m0 : z (p₀ - (edgeM : Int)) = false := by
    rw [← hmatch_all edgeM (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show nxt < 2 ^ (edgeM - 1) by omega)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have htail_pair : ∀ d : Nat,
      z (p₀ - ((edgeM - 1 + d : Nat) : Int)) = false ∧
      z (p₀ - ((edgeM + d : Nat) : Int)) = false := by
    intro d
    induction d with
    | zero => simpa using ⟨hz_m1, hz_m0⟩
    | succ d ih =>
      refine ⟨by simpa [show edgeM - 1 + (d + 1) = edgeM + d by omega] using ih.2, ?_⟩
      have hy0 := hy_tail (edgeM + d) (by omega)
      have hs := hstep (p₀ - ((edgeM + d : Nat) : Int)) (by omega)
      unfold stepLine rule at hs
      have e1 : p₀ - ((edgeM + d : Nat) : Int) - 1 = p₀ - ((edgeM + (d + 1) : Nat) : Int) := by omega
      have e2 : p₀ - ((edgeM + d : Nat) : Int) + 1 = p₀ - ((edgeM - 1 + d : Nat) : Int) := by omega
      rw [e1, e2, hy0, ih.2, ih.1] at hs
      cases hzv : z (p₀ - ((edgeM + (d + 1) : Nat) : Int))
      · rfl
      · rw [hzv] at hs; simp at hs
  refine ⟨fun idx hidx => hmatch_all idx (by omega), fun j hj => ?_⟩
  simpa [show edgeM - 1 + (j - (edgeM - 1)) = j by omega] using (htail_pair (j - (edgeM - 1))).1

/-! ## Generic DAG walk soundness for `(k, T, bSub)` -/

private theorem exactAt_of_dag
    (k T bSub numNodes : Nat)
    (dagOff getDagNode : Nat → Nat)
    (checkNode : Nat → Bool)
    (hbSub_le : bSub ≤ min (T + 2) 91)
    (hk_bSub : k + 2 ≤ bSub)
    (hT6 : 6 ≤ T) (hT132 : T ≤ 132)
    (hoff_mono : ∀ a b, a ≤ b → b ≤ k + 1 → dagOff a ≤ dagOff b)
    (hoff_top : dagOff (k + 1) ≤ numNodes)
    (hnode_def : ∀ idx, checkNode idx =
      (let nd := getDagNode idx
       let rMask := dagMask nd
       let rem := dagRem nd
       let ch := dagCh nd
       Nat.ble rem k && Nat.ble (dagOff rem) idx && Nat.ble (idx + 1) (dagOff (rem + 1)) &&
       if rem == 0 then rMask.testBit (bSub - k - 1)
       else
         let edgeM := bSub - (k - rem)
         let c00 := ch &&& 65535
         let c01 := (ch >>> 16) &&& 65535
         let c10 := (ch >>> 32) &&& 65535
         let c11 := (ch >>> 48) &&& 65535
         Nat.ble (dagOff (rem - 1)) c00 && Nat.ble (c00 + 1) (dagOff rem) && validPredEdge edgeM rMask false false (dagMask (getDagNode c00)) &&
         Nat.ble (dagOff (rem - 1)) c01 && Nat.ble (c01 + 1) (dagOff rem) && validPredEdge edgeM rMask false true (dagMask (getDagNode c01)) &&
         Nat.ble (dagOff (rem - 1)) c10 && Nat.ble (c10 + 1) (dagOff rem) && validPredEdge edgeM rMask true false (dagMask (getDagNode c10)) &&
         Nat.ble (dagOff (rem - 1)) c11 && Nat.ble (c11 + 1) (dagOff rem) && validPredEdge edgeM rMask true true (dagMask (getDagNode c11))))
    (hnode_ok : ∀ idx, idx < numNodes → checkNode idx = true)
    (hroot : ∀ m, InFwdLayer T m → ∃ mSub r,
      (∀ j, j < bSub → mSub.testBit j = m.testBit j) ∧
      dagOff k ≤ r ∧ r < dagOff (k + 1) ∧
      dagMask (getDagNode r) = revMaskAux mSub bSub) :
    ExactAt k 2 T := by
  intro wall s x hs1 hs0 hx0 hx
  have hs_eq := start_eq_start2 hs1 hs0
  let b := s (-1)
  have hL_eq : ∀ p, p < 0 → L wall s T p = L wall (start2 b) T p := fun p hp =>
    L_congr_start wall hs_eq T p
  obtain ⟨m, hIn, hm_match⟩ := fwdLayer_complete wall b hT6 hT132
  obtain ⟨mSub, r0, hmSub_bits, hr0_lo, hr0_hi, hr0_mask⟩ := hroot m hIn
  have hs_cells := start2_cells b
  have hedge := edge (c := wall) hs_cells.2.2 hs_cells.1 (by decide) T
  have hwhite : ∀ p : Int, p < -((T + 2 : Nat) : Int) → L wall (start2 b) T p = false := by
    intro p hp; apply hedge.1; rw [show (2 + T : Nat) = T + 2 by omega]; exact hp
  let p₀ : Int := -((T + 2 : Nat) : Int) + ((bSub - 1 : Nat) : Int)
  have hp0_neg : p₀ < 0 := by dsimp [p₀]; omega
  -- Walk `steps` (`0 ≤ steps ≤ k`, `rem = k - steps`) from `r0` to a `rem = 0` leaf!
  have hwalk : ∀ steps, steps ≤ k →
      ∃ ndIdx,
        dagOff (k - steps) ≤ ndIdx ∧ ndIdx < dagOff (k - steps + 1) ∧
        (∀ idx, idx < (bSub - steps) + 1 →
          (dagMask (getDagNode ndIdx)).testBit idx = x steps (p₀ - (idx : Int))) ∧
        (∀ j, bSub - steps ≤ j → x steps (p₀ - (j : Int)) = false) := by
    intro steps
    induction steps with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      refine ⟨r0, hr0_lo, hr0_hi, fun idx hidx => ?_, fun j hj => ?_⟩
      · rw [hr0_mask, testBit_revMaskAux, hx0 (p₀ - (idx : Int)) (by dsimp [p₀]; omega),
          hL_eq _ (by dsimp [p₀]; omega)]
        by_cases hlt : idx < bSub
        · simp only [hlt, decide_true, Bool.true_and]
          rw [hmSub_bits (bSub - 1 - idx) (by omega), hm_match.2.2 (bSub - 1 - idx) (by omega)]
          congr 1; dsimp [p₀]; omega
        · simp only [hlt, decide_false, Bool.false_and]
          exact (hwhite (p₀ - (idx : Int)) (by dsimp [p₀]; omega)).symm
      · rw [hx0 (p₀ - (j : Int)) (by dsimp [p₀]; omega), hL_eq _ (by dsimp [p₀]; omega)]
        exact hwhite (p₀ - (j : Int)) (by dsimp [p₀]; omega)
    | succ st ih =>
      intro hst
      obtain ⟨curIdx, hcur_lo, hcur_hi, hcur_bits, hcur_tail⟩ := ih (by omega)
      let rem := k - st
      have hrem_pos : 1 ≤ rem := by dsimp [rem]; omega
      have hcur_lt_num : curIdx < numNodes :=
        Nat.lt_of_lt_of_le hcur_hi (Nat.le_trans (hoff_mono (rem + 1) (k + 1) (by dsimp [rem]; omega) (Nat.le_refl _)) hoff_top)
      have hc := hnode_ok curIdx hcur_lt_num
      rw [hnode_def curIdx] at hc
      dsimp only at hc
      have hrem_eq : dagRem (getDagNode curIdx) = rem := by
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        have hb := hc.1
        exact mono_unique_slot hoff_mono (by omega) (by dsimp [rem]; omega)
          hb.1.2 hb.2 hcur_lo hcur_hi
      rw [hrem_eq] at hc
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      have hbr_all := hc.2
      have hrem_ne0 : (rem == 0) = false := beq_false_of_ne (by omega)
      rw [hrem_ne0] at hbr_all
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hbr_all
      have hedgeM_eq : bSub - (k - rem) = bSub - st := by dsimp [rem]; omega
      rw [hedgeM_eq] at hbr_all
      have hrem_sub : rem - 1 = k - (st + 1) := by dsimp [rem]; omega
      have hrem_next : rem = k - (st + 1) + 1 := by dsimp [rem]; omega
      -- Pick the matching `(b0, br)` branch out of `c00, c01, c10, c11`
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩, c1⟩, c2⟩, c3⟩, d1⟩, d2⟩, d3⟩ := hbr_all
      let b0 := x (st + 1) p₀
      let br := x (st + 1) (p₀ + 1)
      have hpick : ∃ chIdx, dagOff (rem - 1) ≤ chIdx ∧ chIdx < dagOff rem ∧
          validPredEdge (bSub - st) (dagMask (getDagNode curIdx)) b0 br (dagMask (getDagNode chIdx)) = true := by
        dsimp [b0, br]
        cases x (st + 1) p₀ <;> cases x (st + 1) (p₀ + 1)
        · exact ⟨_, a1, a2, a3⟩
        · exact ⟨_, b1, b2, b3⟩
        · exact ⟨_, c1, c2, c3⟩
        · exact ⟨_, d1, d2, d3⟩
      obtain ⟨chIdx, hch_lo, hch_hi, hv_edge⟩ := hpick
      have hsound := validPredEdge_sound (y := x st) (z := x (st + 1)) (p₀ := p₀)
        (by omega)
        (fun p hp => hx st (by omega) p (by dsimp [p₀] at hp; omega))
        hcur_bits hcur_tail hv_edge
      rw [show bSub - st - 1 = bSub - (st + 1) by omega] at hsound
      exact ⟨chIdx, hrem_sub ▸ hch_lo, hrem_next ▸ hch_hi, hsound.1, hsound.2⟩
  obtain ⟨leafIdx, hleaf_lo, hleaf_hi, hleaf_bits, hleaf_tail⟩ := hwalk k (Nat.le_refl _)
  simp only [Nat.sub_self] at hleaf_lo hleaf_hi
  have hleaf_lt_num : leafIdx < numNodes :=
    Nat.lt_of_lt_of_le hleaf_hi (Nat.le_trans (hoff_mono 1 (k + 1) (by omega) (Nat.le_refl _)) hoff_top)
  have hlc := hnode_ok leafIdx hleaf_lt_num
  rw [hnode_def leafIdx] at hlc
  dsimp only at hlc
  have hrem0 : dagRem (getDagNode leafIdx) = 0 := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hlc
    have hb := hlc.1
    exact mono_unique_slot hoff_mono (by omega) (by omega) hb.1.2 hb.2 hleaf_lo hleaf_hi
  rw [hrem0] at hlc
  simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte] at hlc
  have hhit_bit : x k (p₀ - ((bSub - k - 1 : Nat) : Int)) = true := by
    rw [← hleaf_bits (bSub - k - 1) (by omega)]
    exact hlc.2
  refine ⟨?_, fun p hp => ?_⟩
  · have heq : p₀ - ((bSub - k - 1 : Nat) : Int) = -((2 : Nat) : Int) - (T : Int) + (k : Int) := by
      dsimp [p₀]; omega
    rwa [← heq]
  · let j : Nat := (p₀ - p).toNat
    have hj_eq : p₀ - (j : Int) = p := by dsimp [j, p₀] at *; omega
    rw [← hj_eq]
    exact hleaf_tail j (by dsimp [j, p₀] at *; omega)

/-! ## Root-group bridge helpers (`bSub ≤ w_T`, `bSub = w_T + 1`, `bSub = w_T + 6`) -/

private theorem parity_masks_raw :
    allBelow (fun u =>
      if u.testBit 0 then (0xaaaaaaaaaaaaaaaa : Nat).testBit u
      else (0x5555555555555555 : Nat).testBit u) 64 = true := by
  decide +kernel

private theorem root_of_le {w bSub p u : Nat} (hle : bSub ≤ w) (hp : p < 2 ^ w) :
    ∀ j, j < bSub → (p &&& ((1 <<< bSub) - 1)).testBit j = (p + (u <<< w)).testBit j := by
  intro j hj
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
    decide_eq_true hj, Bool.true_and, testBit_add_shiftLeft hp j, ite_eq_left (by omega)]

private theorem root_of_succ_even {w p u : Nat} (hp : p < 2 ^ w) (hu0 : u.testBit 0 = false) :
    ∀ j, j < w + 1 → p.testBit j = (p + (u <<< w)).testBit j := by
  intro j hj
  rw [testBit_add_shiftLeft hp j]
  by_cases hjw : j < w
  · simp [hjw]
  · have hjeq : j = w := by omega
    rw [hjeq]
    simp [Nat.lt_irrefl, Nat.testBit_lt_two_pow hp, hu0]

private theorem root_of_succ_odd {w p u : Nat} (hp : p < 2 ^ w) (hu0 : u.testBit 0 = true) :
    ∀ j, j < w + 1 → (p + (1 <<< w)).testBit j = (p + (u <<< w)).testBit j := by
  intro j hj
  rw [Nat.one_shiftLeft, show p + 2 ^ w = p + (if true then 2 ^ w else 0) by simp,
    testBit_add_cond_two_pow hp true j, testBit_add_shiftLeft hp j]
  by_cases hjw : j < w
  · simp [hjw]
  · have hjeq : j = w := by omega
    rw [hjeq]
    simp [Nat.lt_irrefl, hu0]

/-! ## Positive cutoffs `ExactAt 4 2 72` .. `ExactAt 8 2 132` -/

private theorem dagOff4_mono_raw :
    allBelow (fun r => Nat.ble (dagOff4 r) (dagOff4 (r + 1))) 5 &&
    Nat.ble (dagOff4 5) numDagNodes4 && (layerOff 73 - layerOff 72 == 648) = true := by decide +kernel

private theorem dagOff5_mono_raw :
    allBelow (fun r => Nat.ble (dagOff5 r) (dagOff5 (r + 1))) 6 &&
    Nat.ble (dagOff5 6) numDagNodes5 && (layerOff 82 - layerOff 81 == 1421) = true := by decide +kernel

private theorem dagOff6_mono_raw :
    allBelow (fun r => Nat.ble (dagOff6 r) (dagOff6 (r + 1))) 7 &&
    Nat.ble (dagOff6 7) numDagNodes6 && (layerOff 109 - layerOff 108 == 32) = true := by decide +kernel

private theorem dagOff7_mono_raw :
    allBelow (fun r => Nat.ble (dagOff7 r) (dagOff7 (r + 1))) 8 &&
    Nat.ble (dagOff7 8) numDagNodes7 && (layerOff 132 - layerOff 131 == 8) = true := by decide +kernel

private theorem dagOff8_mono_raw :
    allBelow (fun r => Nat.ble (dagOff8 r) (dagOff8 (r + 1))) 9 &&
    Nat.ble (dagOff8 9) numDagNodes8 && (layerOff 133 - layerOff 132 == 8) = true := by decide +kernel

theorem exactAt_four_seventyTwo : ExactAt 4 2 72 := by
  have hm := dagOff4_mono_raw; simp only [Bool.and_eq_true, Nat.ble_eq] at hm
  obtain ⟨⟨hm_step, hm_top⟩, _⟩ := hm
  have hcnt : layerOff 73 = layerOff 72 + 648 := by decide +kernel
  refine exactAt_of_dag 4 72 69 numDagNodes4 dagOff4 getDagNode4 checkDagNode4
    (by decide) (by decide) (by decide) (by decide)
    (fun a b hab hb => mono_of_step (f := dagOff4) (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff4 r) (dagOff4 (r + 1))) hm_step hi)) hab hb)
    hm_top (fun _ => rfl) (fun _ h => checkDagNode4_of_lt h) (fun m ⟨idx, hlo, hhi, hcov⟩ => ?_)
  change idx < layerOff 73 at hhi
  have hj_lt : idx - layerOff 72 < 648 := by omega
  have hr := checkRootGroup4_of_lt hj_lt
  unfold checkRootGroup4 at hr
  rw [show layerOff 72 + (idx - layerOff 72) = idx by omega] at hr
  simp only [Bool.and_eq_true] at hr
  have hw : min (72 + 2) 91 - 6 = 68 := rfl
  rw [hw] at hcov
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_groupCoversMask hcov
  have hpm := allBelow_at parity_masks_raw hu_lt
  let u := (m >>> 68) &&& 63
  cases hu0 : u.testBit 0
  · simp only [u, hu0, Bool.false_eq_true, ↓reduceIte] at hpm
    have hnz : ((grpS (getGroupRaw idx) &&& 0x5555555555555555) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have htb := congrArg (fun x => x.testBit u) hz
      rw [Nat.testBit_and, hs_bit, hpm] at htb; simp at htb
    have hr0 := hr.1; rw [hnz, Bool.false_or] at hr0
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr0
    exact ⟨grpP (getGroupRaw idx), rootIdx0_4 (idx - layerOff 72),
      fun j hj => by rw [hm_eq]; exact root_of_succ_even hp_lt hu0 j hj,
      hr0.1.1, hr0.1.2, hr0.2⟩
  · simp only [u, hu0, ↓reduceIte] at hpm
    have hnz : ((grpS (getGroupRaw idx) &&& 0xaaaaaaaaaaaaaaaa) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have htb := congrArg (fun x => x.testBit u) hz
      rw [Nat.testBit_and, hs_bit, hpm] at htb; simp at htb
    have hr1 := hr.2; rw [hnz, Bool.false_or] at hr1
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr1
    exact ⟨grpP (getGroupRaw idx) + (1 <<< 68), rootIdx1_4 (idx - layerOff 72),
      fun j hj => by rw [hm_eq]; exact root_of_succ_odd hp_lt hu0 j hj,
      hr1.1.1, hr1.1.2, hr1.2⟩

theorem exactAt_five_eightyOne : ExactAt 5 2 81 := by
  have hm := dagOff5_mono_raw; simp only [Bool.and_eq_true, Nat.ble_eq] at hm
  obtain ⟨⟨hm_step, hm_top⟩, _⟩ := hm
  have hcnt : layerOff 82 = layerOff 81 + 1421 := by decide +kernel
  refine exactAt_of_dag 5 81 72 numDagNodes5 dagOff5 getDagNode5 checkDagNode5
    (by decide) (by decide) (by decide) (by decide)
    (fun a b hab hb => mono_of_step (f := dagOff5) (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff5 r) (dagOff5 (r + 1))) hm_step hi)) hab hb)
    hm_top (fun _ => rfl) (fun _ h => checkDagNode5_of_lt h) (fun m ⟨idx, hlo, hhi, hcov⟩ => ?_)
  change idx < layerOff 82 at hhi
  have hj_lt : idx - layerOff 81 < 1421 := by omega
  have hr := checkRootGroup5_of_lt hj_lt
  unfold checkRootGroup5 at hr
  rw [show layerOff 81 + (idx - layerOff 81) = idx by omega] at hr
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr
  have hw : min (81 + 2) 91 - 6 = 77 := rfl
  rw [hw] at hcov
  obtain ⟨hp_lt, _, _, hm_eq, _⟩ := decomp_of_groupCoversMask hcov
  exact ⟨grpP (getGroupRaw idx) &&& ((1 <<< 72) - 1), rootIdx0_5 (idx - layerOff 81),
    fun j hj => by rw [hm_eq]; exact root_of_le (by decide) hp_lt j hj,
    hr.1.1, hr.1.2, hr.2⟩

theorem exactAt_six_oneHundredEight : ExactAt 6 2 108 := by
  have hm := dagOff6_mono_raw; simp only [Bool.and_eq_true, Nat.ble_eq] at hm
  obtain ⟨⟨hm_step, hm_top⟩, _⟩ := hm
  have hcnt : layerOff 109 = layerOff 108 + 32 := by decide +kernel
  refine exactAt_of_dag 6 108 82 numDagNodes6 dagOff6 getDagNode6 checkDagNode6
    (by decide) (by decide) (by decide) (by decide)
    (fun a b hab hb => mono_of_step (f := dagOff6) (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff6 r) (dagOff6 (r + 1))) hm_step hi)) hab hb)
    hm_top (fun _ => rfl) (fun _ h => checkDagNode6_of_lt h) (fun m ⟨idx, hlo, hhi, hcov⟩ => ?_)
  change idx < layerOff 109 at hhi
  have hj_lt : idx - layerOff 108 < 32 := by omega
  have hr := checkRootGroup6_of_lt hj_lt
  unfold checkRootGroup6 at hr
  rw [show layerOff 108 + (idx - layerOff 108) = idx by omega] at hr
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr
  have hw : min (108 + 2) 91 - 6 = 85 := rfl
  rw [hw] at hcov
  obtain ⟨hp_lt, _, _, hm_eq, _⟩ := decomp_of_groupCoversMask hcov
  exact ⟨grpP (getGroupRaw idx) &&& ((1 <<< 82) - 1), rootIdx0_6 (idx - layerOff 108),
    fun j hj => by rw [hm_eq]; exact root_of_le (by decide) hp_lt j hj,
    hr.1.1, hr.1.2, hr.2⟩

theorem exactAt_seven_oneHundredThirtyOne : ExactAt 7 2 131 := by
  have hm := dagOff7_mono_raw; simp only [Bool.and_eq_true, Nat.ble_eq] at hm
  obtain ⟨⟨hm_step, hm_top⟩, _⟩ := hm
  have hcnt : layerOff 132 = layerOff 131 + 8 := by decide +kernel
  refine exactAt_of_dag 7 131 86 numDagNodes7 dagOff7 getDagNode7 checkDagNode7
    (by decide) (by decide) (by decide) (by decide)
    (fun a b hab hb => mono_of_step (f := dagOff7) (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff7 r) (dagOff7 (r + 1))) hm_step hi)) hab hb)
    hm_top (fun _ => rfl) (fun _ h => checkDagNode7_of_lt h) (fun m ⟨idx, hlo, hhi, hcov⟩ => ?_)
  change idx < layerOff 132 at hhi
  have hj_lt : idx - layerOff 131 < 8 := by omega
  have hr := checkRootGroup7_of_lt hj_lt
  unfold checkRootGroup7 at hr
  rw [show layerOff 131 + (idx - layerOff 131) = idx by omega] at hr
  simp only [Bool.and_eq_true] at hr
  have hw : min (131 + 2) 91 - 6 = 85 := rfl
  rw [hw] at hcov
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_groupCoversMask hcov
  have hpm := allBelow_at parity_masks_raw hu_lt
  let u := (m >>> 85) &&& 63
  cases hu0 : u.testBit 0
  · simp only [u, hu0, Bool.false_eq_true, ↓reduceIte] at hpm
    have hnz : ((grpS (getGroupRaw idx) &&& 0x5555555555555555) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have htb := congrArg (fun x => x.testBit u) hz
      rw [Nat.testBit_and, hs_bit, hpm] at htb; simp at htb
    have hr0 := hr.1; rw [hnz, Bool.false_or] at hr0
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr0
    exact ⟨grpP (getGroupRaw idx), rootIdx0_7 (idx - layerOff 131),
      fun j hj => by rw [hm_eq]; exact root_of_succ_even hp_lt hu0 j hj,
      hr0.1.1, hr0.1.2, hr0.2⟩
  · simp only [u, hu0, ↓reduceIte] at hpm
    have hnz : ((grpS (getGroupRaw idx) &&& 0xaaaaaaaaaaaaaaaa) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro hz
      have htb := congrArg (fun x => x.testBit u) hz
      rw [Nat.testBit_and, hs_bit, hpm] at htb; simp at htb
    have hr1 := hr.2; rw [hnz, Bool.false_or] at hr1
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr1
    exact ⟨grpP (getGroupRaw idx) + (1 <<< 85), rootIdx1_7 (idx - layerOff 131),
      fun j hj => by rw [hm_eq]; exact root_of_succ_odd hp_lt hu0 j hj,
      hr1.1.1, hr1.1.2, hr1.2⟩

theorem exactAt_eight_oneHundredThirtyTwo : ExactAt 8 2 132 := by
  have hm := dagOff8_mono_raw; simp only [Bool.and_eq_true, Nat.ble_eq] at hm
  obtain ⟨⟨hm_step, hm_top⟩, _⟩ := hm
  have hcnt : layerOff 133 = layerOff 132 + 8 := by decide +kernel
  have hmono : ∀ a b, a ≤ b → b ≤ 9 → dagOff8 a ≤ dagOff8 b :=
    fun a b hab hb => mono_of_step (f := dagOff8) (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff8 r) (dagOff8 (r + 1))) hm_step hi)) hab hb
  refine exactAt_of_dag 8 132 91 numDagNodes8 dagOff8 getDagNode8 checkDagNode8
    (by decide) (by decide) (by decide) (by decide) hmono
    hm_top (fun _ => rfl) (fun _ h => checkDagNode8_of_lt h) (fun m ⟨idx, hlo, hhi, hcov⟩ => ?_)
  change idx < layerOff 133 at hhi
  have hj_lt : idx - layerOff 132 < 8 := by omega
  have hr := checkRootGroup8_of_lt hj_lt
  unfold checkRootGroup8 at hr
  rw [show layerOff 132 + (idx - layerOff 132) = idx by omega] at hr
  have hw : min (132 + 2) 91 - 6 = 85 := rfl
  rw [hw] at hcov
  obtain ⟨_, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_groupCoversMask hcov
  have hu_ok := allBelow_at hr hu_lt
  rw [hs_bit, Bool.not_true, Bool.false_or] at hu_ok
  obtain ⟨r, hr_lo, hr_hi, hr_mask⟩ := anyRange_iff.mp hu_ok
  have hle89 : dagOff8 8 ≤ dagOff8 9 := hmono 8 9 (by decide) (by decide)
  rw [beq_iff_eq, ← hm_eq] at hr_mask
  exact ⟨m, r, fun _ _ => rfl, hr_lo, by change r < dagOff8 9; omega, hr_mask⟩

/-! ## Sharpness witnesses (`¬ ExactAt k 2 (T - 1)` and `¬ ExactAt k 1 T`) -/

private theorem stepK_matches_L_local {wall : Nat → Bool} {b : Bool} {t len mask : Nat}
    (hlen2 : 2 ≤ len) (hlen_t : len ≤ t + 2)
    (hm : MatchesBand (L wall (start2 b) t) t len mask) :
    stepK len mask < 2 ^ len ∧
    (stepK len mask).testBit 0 = true ∧
    ∀ j, j < len →
      (stepK len mask).testBit j = L wall (start2 b) (t + 1) (-((t + 3 : Nat) : Int) + (j : Int)) := by
  have hs_cells := start2_cells b
  have hedge := edge (c := wall) hs_cells.2.2 hs_cells.1 (by decide) t
  have h2t : (2 + t : Nat) = t + 2 := by omega
  have hwhite : ∀ p : Int, p < -((t + 2 : Nat) : Int) → L wall (start2 b) t p = false := by
    intro p hp; apply hedge.1; rw [h2t]; exact hp
  have hlt : stepK len mask < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos len)
  have hb0 : (stepK len mask).testBit 0 = true := by
    rw [stepK_bit_zero (by omega)]; exact hm.2.1
  refine ⟨hlt, hb0, fun j hj => ?_⟩
  have hp_neg : -((t + 3 : Nat) : Int) + (j : Int) < 0 := by omega
  rw [L_succ hp_neg]
  simp only [stepK, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h2 : 2 ≤ j
  · have p1 : -((t + 3 : Nat) : Int) + (j : Int) - 1 = -((t + 2 : Nat) : Int) + ((j - 2 : Nat) : Int) := by omega
    have p2 : -((t + 3 : Nat) : Int) + (j : Int) = -((t + 2 : Nat) : Int) + ((j - 1 : Nat) : Int) := by omega
    have p3 : -((t + 3 : Nat) : Int) + (j : Int) + 1 = -((t + 2 : Nat) : Int) + (j : Int) := by omega
    rw [p3, p1, p2, ← hm.2.2 (j - 2) (by omega), ← hm.2.2 (j - 1) (by omega), ← hm.2.2 j hj]
    simp [show 2 ≤ j by omega, show 1 ≤ j by omega, rule]
  · by_cases h1 : j = 1
    · subst h1
      have hleft : L wall (start2 b) t (-((t + 3 : Nat) : Int) + ((1 : Nat) : Int) - 1) = false := hwhite _ (by omega)
      have p2 : -((t + 3 : Nat) : Int) + ((1 : Nat) : Int) = -((t + 2 : Nat) : Int) + ((0 : Nat) : Int) := by omega
      have p3 : -((t + 3 : Nat) : Int) + ((1 : Nat) : Int) + 1 = -((t + 2 : Nat) : Int) + ((1 : Nat) : Int) := by omega
      rw [p3, hleft, p2, ← hm.2.2 0 (by omega), ← hm.2.2 1 (by omega)]
      simp [rule]
    · have h0 : j = 0 := by omega
      subst h0
      have hleft : L wall (start2 b) t (-((t + 3 : Nat) : Int) + ((0 : Nat) : Int) - 1) = false := hwhite _ (by omega)
      have hmid : L wall (start2 b) t (-((t + 3 : Nat) : Int) + ((0 : Nat) : Int)) = false := hwhite _ (by omega)
      have p3 : -((t + 3 : Nat) : Int) + ((0 : Nat) : Int) + 1 = -((t + 2 : Nat) : Int) + ((0 : Nat) : Int) := by omega
      rw [p3, hleft, hmid, ← hm.2.2 0 (by omega)]
      simp [rule]

private theorem evalWallMask_matches_local (wallMask t : Nat) :
    MatchesBand (L (fun τ => wallMask.testBit τ) (start2 false) t) t (t + 2) (evalWallMask wallMask t) := by
  induction t with
  | zero =>
    refine ⟨by simp [evalWallMask], by simp [evalWallMask], fun j hj => ?_⟩
    have hjc : j = 0 ∨ j = 1 := by omega
    rcases hjc with rfl | rfl <;> (rw [L_zero (by omega)]; simp [evalWallMask]; decide)
  | succ t ih =>
    obtain ⟨hc_lt, hc_b0, hcore⟩ := stepK_matches_L_local (hlen2 := by omega) (hlen_t := Nat.le_refl _) ih
    let extB := xor ((evalWallMask wallMask t).testBit t) ((evalWallMask wallMask t).testBit (t + 1) || wallMask.testBit t)
    have hdef : evalWallMask wallMask (t + 1) = stepK (t + 2) (evalWallMask wallMask t) + (if extB then 2 ^ (t + 2) else 0) := by
      simp [evalWallMask, stepSingleWall, extB]
    have hpow : 2 ^ (t + 1 + 2) = 2 * 2 ^ (t + 2) := by
      rw [show t + 1 + 2 = (t + 2) + 1 by omega, Nat.pow_succ]; omega
    rw [hdef]
    refine ⟨by rw [hpow]; split <;> omega,
            by rw [testBit_add_cond_two_pow hc_lt extB 0]; simp [hc_b0], fun j hj => ?_⟩
    rw [testBit_add_cond_two_pow hc_lt extB j]
    by_cases hjl : j < t + 2
    · simp only [hjl, ↓reduceIte]; exact hcore j hjl
    · have hjeq : j = t + 2 := by omega
      subst hjeq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have p0 : -((t + 1 + 2 : Nat) : Int) + ((t + 2 : Nat) : Int) = -1 := by omega
      have p1 : (-1 : Int) - 1 = -((t + 2 : Nat) : Int) + (t : Int) := by omega
      have p2 : (-1 : Int) = -((t + 2 : Nat) : Int) + ((t + 1 : Nat) : Int) := by omega
      have p3 : (-1 : Int) + 1 = 0 := by omega
      rw [p0, L_succ (by omega), p3, L_col0, p1, p2, ← ih.2.2 t (by omega), ← ih.2.2 (t + 1) (by omega)]
      rfl

private theorem invRayPack_testBit_local (r : Nat → Bool) (b0 br : Bool) (rMask : Nat) :
    ∀ (rem off : Nat) (bCur bPrev : Bool),
      (∀ u, off ≤ u → u < off + rem → rMask.testBit u = r u) →
      bCur = invRay r b0 br off →
      ((off = 0 ∧ bPrev = br) ∨ (∃ k, off = k + 1 ∧ bPrev = invRay r b0 br k)) →
      ∀ i, i < rem → (invRayPack rMask rem off bCur bPrev).testBit i = invRay r b0 br (off + 1 + i)
  | 0, _, _, _, _, _, _, i, hi => by omega
  | rem + 1, off, bCur, bPrev, hrs, hCur, hPrev, i, hi => by
    have hr0 : rMask.testBit off = r off := hrs off (Nat.le_refl _) (by omega)
    have hnxt : xor (rMask.testBit off) (bCur || bPrev) = invRay r b0 br (off + 1) := by
      rcases hPrev with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;> (rw [hr0, hCur]; rfl)
    unfold invRayPack
    cases hscrut : xor (rMask.testBit off) (bCur || bPrev)
    · simp only
      have h0_eq : 2 * invRayPack rMask rem (off + 1) false bCur =
          (if false then 1 else 0) + 2 * invRayPack rMask rem (off + 1) false bCur := (Nat.zero_add _).symm
      rw [h0_eq]
      cases i with
      | zero => rw [(testBit_bit_add_two_mul _ _).1, Nat.add_zero, ← hnxt, hscrut]
      | succ j =>
        rw [(testBit_bit_add_two_mul _ _).2 j]
        have ih := invRayPack_testBit_local r b0 br rMask rem (off + 1) false bCur
          (fun u hu1 hu2 => hrs u (by omega) (by omega))
          (hscrut.symm.trans hnxt) (Or.inr ⟨off, rfl, hCur⟩) j (by omega)
        rw [ih]; congr 1; omega
    · simp only
      have h1_eq : 1 + 2 * invRayPack rMask rem (off + 1) true bCur =
          (if true then 1 else 0) + 2 * invRayPack rMask rem (off + 1) true bCur := rfl
      rw [h1_eq]
      cases i with
      | zero => rw [(testBit_bit_add_two_mul _ _).1, Nat.add_zero, ← hnxt, hscrut]
      | succ j =>
        rw [(testBit_bit_add_two_mul _ _).2 j]
        have ih := invRayPack_testBit_local r b0 br rMask rem (off + 1) true bCur
          (fun u hu1 hu2 => hrs u (by omega) (by omega))
          (hscrut.symm.trans hnxt) (Or.inr ⟨off, rfl, hCur⟩) j (by omega)
        rw [ih]; congr 1; omega

private theorem buildInvRayMask_testBit_local (r : Nat → Bool) (nBits : Nat) (b0 br : Bool) (rMask : Nat)
    (hrs : ∀ u, u < nBits → rMask.testBit u = r u) :
    ∀ idx, idx < nBits + 1 → (buildInvRayMask nBits b0 br rMask).testBit idx = invRay r b0 br idx := by
  intro idx hidx; unfold buildInvRayMask
  cases idx with
  | zero => rw [(testBit_bit_add_two_mul _ _).1]; rfl
  | succ j =>
    rw [(testBit_bit_add_two_mul _ _).2 j]
    have hp := invRayPack_testBit_local r b0 br rMask nBits 0 b0 br
      (fun u _ hu => hrs u (by omega)) rfl (Or.inl ⟨rfl, rfl⟩) j (by omega)
    simpa [show 0 + 1 + j = j + 1 by omega] using hp

private theorem ray_eq_invRay_local {y z : Int → Bool} {p₀ : Int}
    (hstep : ∀ p, p ≤ p₀ → stepLine z p = y p) :
    ∀ idx : Nat, z (p₀ - (idx : Int)) = invRay (fun j => y (p₀ - (j : Int))) (z p₀) (z (p₀ + 1)) idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    rcases idx with _ | _ | idx
    · simp [invRay]
    · have hs := hstep p₀ (Int.le_refl _)
      unfold stepLine rule at hs
      have hp1 : p₀ - ((1 : Nat) : Int) = p₀ - 1 := by omega
      have hp0 : p₀ - ((0 : Nat) : Int) = p₀ := by omega
      rw [hp1]; unfold invRay; rw [hp0, ← hs]
      cases z (p₀ - 1) <;> cases (z p₀ || z (p₀ + 1)) <;> rfl
    · have hs := hstep (p₀ - ((idx + 1 : Nat) : Int)) (by omega)
      unfold stepLine rule at hs
      have e1 : p₀ - ((idx + 1 : Nat) : Int) - 1 = p₀ - ((idx + 2 : Nat) : Int) := by omega
      have e2 : p₀ - ((idx + 1 : Nat) : Int) + 1 = p₀ - (idx : Int) := by omega
      rw [e1, e2] at hs; unfold invRay
      rw [← ih (idx + 1) (by omega), ← ih idx (by omega), ← hs]
      cases z (p₀ - ((idx + 2 : Nat) : Int)) <;>
        cases (z (p₀ - ((idx + 1 : Nat) : Int)) || z (p₀ - (idx : Int))) <;> rfl

private theorem stepLine_backPair_local (b0 br : Bool) (y : Int → Bool) (p : Int) (hp : p < 0) :
    stepLine (backPair b0 br y) p = y p := by
  let n := (-p - 1).toNat
  have a : ¬ (0 : Int) < p - 1 ∧ (-(p - 1)).toNat = n + 2 := by omega
  have b : ¬ (0 : Int) < p ∧ (-p).toNat = n + 1 := by omega
  have c : ¬ (0 : Int) < p + 1 ∧ (-(p + 1)).toNat = n := by omega
  simp only [stepLine, backPair, a.1, b.1, c.1, ↓reduceIte, a.2, b.2, c.2,
    backPairBits, show -(n : Int) - 1 = p by omega, rule]
  cases y p <;> cases backPairBits b0 br y (n + 1) <;> cases backPairBits b0 br y n <;> rfl

private theorem applyPairsNat_matches_local (pairs : List (Bool × Bool)) (nBits rMask : Nat) (y : Int → Bool)
    (hmatch : ∀ idx, idx < nBits → rMask.testBit idx = y (-1 - (idx : Int))) :
    ∀ idx, idx < nBits + pairs.length →
      (applyPairsNat pairs nBits rMask).testBit idx =
        (pairs.foldl (fun cur pr => backPair pr.1 pr.2 cur) y) (-1 - (idx : Int)) := by
  induction pairs generalizing nBits rMask y with
  | nil => intro idx hidx; simp only [applyPairsNat, List.foldl_nil]; exact hmatch idx (by simpa using hidx)
  | cons pr rest ih =>
    intro idx hidx; simp only [applyPairsNat, List.foldl_cons]
    have hray := ray_eq_invRay_local (z := backPair pr.1 pr.2 y) (y := y) (p₀ := -1)
      (fun p hp => stepLine_backPair_local pr.1 pr.2 y p (by omega))
    have hb0 : backPair pr.1 pr.2 y (-1) = pr.1 := rfl
    have hbr : backPair pr.1 pr.2 y ((-1 : Int) + 1) = pr.2 := rfl
    refine ih (nBits + 1) (buildInvRayMask nBits pr.1 pr.2 rMask) (backPair pr.1 pr.2 y) (fun j hj => ?_) idx
      (by simp at hidx; omega)
    rw [buildInvRayMask_testBit_local (fun u => y (-1 - (u : Int))) nBits pr.1 pr.2 rMask hmatch j hj, ← hb0, ← hbr]
    exact (hray j).symm

private theorem buildBadChain_eq_foldl_local (wallMask T : Nat) (pairs : List (Bool × Bool)) :
    ∀ k, k ≤ pairs.length →
      buildBadChain wallMask T pairs k =
        (pairs.take k).foldl (fun cur pr => backPair pr.1 pr.2 cur) (buildBadChain wallMask T pairs 0)
  | 0, _ => rfl
  | k + 1, hk => by
    have htake : pairs.take (k + 1) = pairs.take k ++ [pairs.getD k (false, false)] := by
      have hlt : k < pairs.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← buildBadChain_eq_foldl_local wallMask T pairs k (by omega)]
    rfl

private theorem not_exactAt_of_evalBadBit_local {k T wallMask : Nat} (pairs : List (Bool × Bool))
    (hlen : pairs.length = k) (hk : k ≤ T + 1)
    (hfalse : evalBadBit wallMask T pairs (T + 1 - k) = false) : ¬ ExactAt k 2 T := by
  intro h
  have hs := start2_cells false
  have hres := h (fun τ => wallMask.testBit τ) (start2 false) (buildBadChain wallMask T pairs)
    hs.1 hs.2.2 (fun _ _ => rfl) (fun i _ p hp => by simp only [buildBadChain]; exact stepLine_backPair_local _ _ _ p hp)
  have hm := evalWallMask_matches_local wallMask T
  have hr0_match : ∀ j, j < T + 2 →
      (revMaskAux (evalWallMask wallMask T) (T + 2)).testBit j = buildBadChain wallMask T pairs 0 (-1 - (j : Int)) := by
    intro j hj
    rw [testBit_revMaskAux, decide_eq_true hj, Bool.true_and, hm.2.2 (T + 2 - 1 - j) (by omega)]
    simp only [buildBadChain]; congr 1; omega
  have heq : evalBadBit wallMask T pairs (T + 1 - k) =
      buildBadChain wallMask T pairs pairs.length (-1 - ((T + 1 - k : Nat) : Int)) := by
    unfold evalBadBit
    rw [applyPairsNat_matches_local pairs (T + 2) _ _ hr0_match (T + 1 - k) (by omega),
        buildBadChain_eq_foldl_local wallMask T pairs pairs.length (Nat.le_refl _), List.take_length]
  rw [hlen, show (-1 : Int) - ((T + 1 - k : Nat) : Int) = -((2 : Nat) : Int) - (T : Int) + (k : Int) by omega] at heq
  rw [← heq, hfalse] at hres
  exact Bool.noConfusion hres.1

/-- Sharp `k = 4` cutoff pair `(72, 73)` (`exactAt_four_seventyTwo_sharp`). -/
theorem exactAt_four_seventyTwo_sharp :
    ExactAt 4 2 72 ∧ ExactAt 4 1 73 ∧ ¬ ExactAt 4 2 71 ∧ ¬ ExactAt 4 1 72 := by
  have hn : ¬ ExactAt 4 2 71 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0x10000000200000)
      [(false, true), (false, false), (false, false), (false, false)] rfl (by decide) (by decide +kernel)
  exact ⟨exactAt_four_seventyTwo,
         exactAt_of_two exactAt_four_seventyTwo (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Sharp `k = 5` cutoff pair `(81, 82)` (`exactAt_five_eightyOne_sharp`). -/
theorem exactAt_five_eightyOne_sharp :
    ExactAt 5 2 81 ∧ ExactAt 5 1 82 ∧ ¬ ExactAt 5 2 80 ∧ ¬ ExactAt 5 1 81 := by
  have hn : ¬ ExactAt 5 2 80 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0xa02427b8804b822821b)
      [(true, false), (false, false), (false, false), (false, false), (false, false)]
      rfl (by decide) (by decide +kernel)
  exact ⟨exactAt_five_eightyOne,
         exactAt_of_two exactAt_five_eightyOne (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Sharp `k = 6` cutoff pair `(108, 109)` (`exactAt_six_oneHundredEight_sharp`). -/
theorem exactAt_six_oneHundredEight_sharp :
    ExactAt 6 2 108 ∧ ExactAt 6 1 109 ∧ ¬ ExactAt 6 2 107 ∧ ¬ ExactAt 6 1 108 := by
  have hn : ¬ ExactAt 6 2 107 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0x22a416da211491048c46316701b)
      [(true, false), (false, false), (false, false), (false, false), (false, false), (false, false)]
      rfl (by decide) (by decide +kernel)
  exact ⟨exactAt_six_oneHundredEight,
         exactAt_of_two exactAt_six_oneHundredEight (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Sharp `k = 7` cutoff pair `(131, 132)` (`exactAt_seven_oneHundredThirtyOne_sharp`). -/
theorem exactAt_seven_oneHundredThirtyOne_sharp :
    ExactAt 7 2 131 ∧ ExactAt 7 1 132 ∧ ¬ ExactAt 7 2 130 ∧ ¬ ExactAt 7 1 131 := by
  have hn : ¬ ExactAt 7 2 130 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0x315d617ba4404908218910a406136701b)
      (List.replicate 7 (false, false)) (by decide) (by decide) (by decide +kernel)
  exact ⟨exactAt_seven_oneHundredThirtyOne,
         exactAt_of_two exactAt_seven_oneHundredThirtyOne (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Sharp `k = 8` cutoff pair `(132, 133)` (`exactAt_eight_oneHundredThirtyTwo_sharp`). -/
theorem exactAt_eight_oneHundredThirtyTwo_sharp :
    ExactAt 8 2 132 ∧ ExactAt 8 1 133 ∧ ¬ ExactAt 8 2 131 ∧ ¬ ExactAt 8 1 132 := by
  have hn : ¬ ExactAt 8 2 131 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0x10000000000000000000004000)
      (List.replicate 8 (false, false)) (by decide) (by decide) (by decide +kernel)
  exact ⟨exactAt_eight_oneHundredThirtyTwo,
         exactAt_of_two exactAt_eight_oneHundredThirtyTwo (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Combined sharp cutoffs through eight inverse ticks (`k = 4..8`). -/
theorem exactAt_four_through_eight_sharp :
    (ExactAt 4 2 72 ∧ ExactAt 4 1 73 ∧ ¬ ExactAt 4 2 71 ∧ ¬ ExactAt 4 1 72) ∧
    (ExactAt 5 2 81 ∧ ExactAt 5 1 82 ∧ ¬ ExactAt 5 2 80 ∧ ¬ ExactAt 5 1 81) ∧
    (ExactAt 6 2 108 ∧ ExactAt 6 1 109 ∧ ¬ ExactAt 6 2 107 ∧ ¬ ExactAt 6 1 108) ∧
    (ExactAt 7 2 131 ∧ ExactAt 7 1 132 ∧ ¬ ExactAt 7 2 130 ∧ ¬ ExactAt 7 1 131) ∧
    (ExactAt 8 2 132 ∧ ExactAt 8 1 133 ∧ ¬ ExactAt 8 2 131 ∧ ¬ ExactAt 8 1 132) :=
  ⟨exactAt_four_seventyTwo_sharp,
   exactAt_five_eightyOne_sharp,
   exactAt_six_oneHundredEight_sharp,
   exactAt_seven_oneHundredThirtyOne_sharp,
   exactAt_eight_oneHundredThirtyTwo_sharp⟩

/-! ## Downstream corollaries: `TargetAt`, recurrent ancestor edges, parent-band histories & width-2 cycles -/

/-- All-age `TargetAt 4 73`, `TargetAt 5 82`, `TargetAt 6 109`, `TargetAt 7 132`, and `TargetAt 8 133`. -/
theorem targetAt_four_through_eight :
    TargetAt 4 73 ∧ TargetAt 5 82 ∧ TargetAt 6 109 ∧ TargetAt 7 132 ∧ TargetAt 8 133 :=
  ⟨targetAt_of_exactAt (by decide) exactAt_four_seventyTwo,
   targetAt_of_exactAt (by decide) exactAt_five_eightyOne,
   targetAt_of_exactAt (by decide) exactAt_six_oneHundredEight,
   targetAt_of_exactAt (by decide) exactAt_seven_oneHundredThirtyOne,
   targetAt_of_exactAt (by decide) exactAt_eight_oneHundredThirtyTwo⟩

/-- General bridge from `ExactAt k 2 T` to the exact `k`-step full-line ancestor edge of any
recurrent black-edged row `y`. -/
theorem ancestor_edge_of_exactAt_gen {k T : Nat} (h : ExactAt k 2 T)
    (y z : Int → Bool) (edgePos : Int)
    (black : y edgePos = true) (white : ∀ p, p < edgePos → y p = false)
    (recur : RecurrentAt y edgePos) (anc : evol z k = y) :
    z (edgePos + (k : Int)) = true ∧ ∀ p, p < edgePos + (k : Int) → z p = false := by
  let y0 : Int → Bool := fun p => y (p + edgePos)
  have hy0_b : y0 0 = true := by simpa [y0] using black
  have hy0_w : ∀ p, p < 0 → y0 p = false := fun p hp => white (p + edgePos) (by omega)
  have hband_eq : ∀ w, bandK y0 0 w = bandK y edgePos w := by
    intro w; apply Nat.eq_of_testBit_eq; intro j
    simp only [testBit_bandK, y0, show (0 : Int) + (j : Int) + edgePos = edgePos + (j : Int) by omega]
  have hrec0 : RecurrentAt y0 0 := fun w => by rw [hband_eq w]; exact recur w
  obtain ⟨wall, s, hs, hw, matchRow⟩ := realize_recurrent y0 hy0_b hy0_w T (hrec0 (T + 2))
  let chain : Nat → Int → Bool := fun i p =>
    if i = 0 then L wall s T p else evol z (k - i) (p + edgePos + 2 + (T : Int))
  have hsteps : ∀ i, i < k → ∀ p, p < 0 → stepLine (chain (i + 1)) p = chain i p := by
    intro i hi p hp
    by_cases hi0 : i = 0
    · subst hi0
      simp only [chain, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
      rw [matchRow p hp]
      have hkeq : k = (k - 1) + 1 := by omega
      have hev : y (p + 2 + (T : Int) + edgePos) = stepLine (evol z (k - 1)) (p + edgePos + 2 + (T : Int)) := by
        rw [← anc, hkeq, evol_succ]; congr 1; omega
      dsimp [y0]; rw [hev]
      simp only [stepLine, show p - 1 + edgePos + 2 + (T : Int) = p + edgePos + 2 + (T : Int) - 1 by omega,
        show p + 1 + edgePos + 2 + (T : Int) = p + edgePos + 2 + (T : Int) + 1 by omega]
    · simp only [chain, hi0, Nat.succ_ne_zero, ↓reduceIte]
      have hsub : k - i = (k - (i + 1)) + 1 := by omega
      rw [hsub, evol_succ]
      simp only [stepLine, show p - 1 + edgePos + 2 + (T : Int) = p + edgePos + 2 + (T : Int) - 1 by omega,
        show p + 1 + edgePos + 2 + (T : Int) = p + edgePos + 2 + (T : Int) + 1 by omega]
  by_cases hk0 : k = 0
  · subst hk0
    have heq : z = y := anc
    subst heq
    simpa using And.intro black white
  · obtain ⟨hit, clear⟩ := h wall s chain hs (by simpa using hw) (fun _ _ => by simp [chain]) hsteps
    simp only [chain, hk0, ↓reduceIte, Nat.sub_self, evol] at hit clear
    refine ⟨?_, fun p hp => ?_⟩
    · have he1 : -((2 : Nat) : Int) - (T : Int) + (k : Int) + edgePos + 2 + (T : Int) = edgePos + (k : Int) := by omega
      rw [he1] at hit; exact hit
    · have hc := clear (p - edgePos - 2 - (T : Int)) (by omega)
      have he2 : p - edgePos - 2 - (T : Int) + edgePos + 2 + (T : Int) = p := by omega
      rw [he2] at hc; exact hc

/-- 4- through 8-step full-line ancestor edges of every recurrent black-edged row. -/
theorem recurrent_ancestors_edge_four_to_eight (y z : Int → Bool) (edgePos : Int)
    (black : y edgePos = true) (white : ∀ p, p < edgePos → y p = false)
    (recur : RecurrentAt y edgePos) :
    (evol z 4 = y → z (edgePos + 4) = true ∧ ∀ p, p < edgePos + 4 → z p = false) ∧
    (evol z 5 = y → z (edgePos + 5) = true ∧ ∀ p, p < edgePos + 5 → z p = false) ∧
    (evol z 6 = y → z (edgePos + 6) = true ∧ ∀ p, p < edgePos + 6 → z p = false) ∧
    (evol z 7 = y → z (edgePos + 7) = true ∧ ∀ p, p < edgePos + 7 → z p = false) ∧
    (evol z 8 = y → z (edgePos + 8) = true ∧ ∀ p, p < edgePos + 8 → z p = false) :=
  ⟨fun h4 => ancestor_edge_of_exactAt_gen exactAt_four_seventyTwo y z edgePos black white recur h4,
   fun h5 => ancestor_edge_of_exactAt_gen exactAt_five_eightyOne y z edgePos black white recur h5,
   fun h6 => ancestor_edge_of_exactAt_gen exactAt_six_oneHundredEight y z edgePos black white recur h6,
   fun h7 => ancestor_edge_of_exactAt_gen exactAt_seven_oneHundredThirtyOne y z edgePos black white recur h7,
   fun h8 => ancestor_edge_of_exactAt_gen exactAt_eight_oneHundredThirtyTwo y z edgePos black white recur h8⟩

/-- 3- through 7-step autonomous left-diagonal histories of driven parent bands. -/
theorem parent_band_history_three_to_seven :
    (∀ {w t : Nat}, 72 ≤ t → w + 3 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 3) ∧
    (∀ {w t : Nat}, 81 ≤ t → w + 4 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 4) ∧
    (∀ {w t : Nat}, 108 ≤ t → w + 5 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 5) ∧
    (∀ {w t : Nat}, 131 ≤ t → w + 6 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 6) ∧
    (∀ {w t : Nat}, 132 ≤ t → w + 7 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 7) :=
  ⟨fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 4 72 t (by decide) ht exactAt_four_seventyTwo) hroom wall s z hb hw hp,
   fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 5 81 t (by decide) ht exactAt_five_eightyOne) hroom wall s z hb hw hp,
   fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 6 108 t (by decide) ht exactAt_six_oneHundredEight) hroom wall s z hb hw hp,
   fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 7 131 t (by decide) ht exactAt_seven_oneHundredThirtyOne) hroom wall s z hb hw hp,
   fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 8 132 t (by decide) ht exactAt_eight_oneHundredThirtyTwo) hroom wall s z hb hw hp⟩

/-- Width-2 parent-band periodicity on every recurrent cycle from age 81 (`parent_band_width_two_on_cycle_from_81`). -/
theorem parent_band_width_two_on_cycle_from_81 {t : Nat} (ht : 81 ≤ t)
    (wall : Nat → Bool) (s z : Int → Bool) (black : s (-2) = true)
    (white : ∀ p, p < -2 → s p = false)
    (parent : ∀ p, p < 0 → stepLine z p = L wall s t p) :
    ∃ q, 0 < q ∧ rowAt 2 (bandK z (-1 - (t : Int)) 2) q = bandK z (-1 - (t : Int)) 2 :=
  parent_band_on_cycle (n := 4) (w := 2)
    (exactAt_zero_and_age_mono.2 5 81 t (by decide) ht exactAt_five_eightyOne)
    (by omega) (by decide) wall s z black white parent

end Ruliology.CellularAutomata.Rule30DrivenLeftDepthEight
