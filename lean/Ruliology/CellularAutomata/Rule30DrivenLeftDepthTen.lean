module

public import Ruliology.CellularAutomata.Rule30DrivenLeftDepthEight
public import Ruliology.CellularAutomata.Rule30DrivenParentBand
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred910

/-!
# Rule 30: Driven Left-Edge Inverse Cutoffs (`k = 9, 10`) and Width-3 Parent-Band Periodicity

`Rule30DrivenLeftDepthEight` establishes the inverse-tick edge cutoffs for `k = 4..8` through
`(132, 133)`, yielding width-2 parent-band periodicity from age 81.

Here we extend the capped wall-absorption forward trace from `t = 89` (`bCap = 91`, bridged from
`DrivenLeftForward`) up to `bCap = 110`, `t ≤ 142` (145,387 `SW = 6` groups in `DrivenLeftForward10`,
checked with `decide +kernel`), isolate the single exceptional 110-bit band at `T = 133` (`excMask9`)
onto a `bCap = 128` preimage fiber (`t = 108..133`, 191 `SW = 6` groups in `DrivenLeftExc9`), and
check right-truncation-minimized predecessor DAG certificates (81 + 19 + 100 = 200 nodes in
`DrivenLeftPred910`, checked with `decide +kernel`) plus two wall-mask counterexample witnesses to
establish:

* `k = 9`: `(133, 134)` (`ExactAt 9 2 133`, `ExactAt 9 1 134`, `¬ ExactAt 9 2 132`, `¬ ExactAt 9 1 133`)
* `k = 10`: `(142, 143)` (`ExactAt 10 2 142`, `ExactAt 10 1 143`, `¬ ExactAt 10 2 141`, `¬ ExactAt 10 1 142`)

Downstream via `Rule30DrivenParentBand` and `Rule30DrivenLeftDepthEight`, these give all-age
structural theorems over arbitrary walls and left starts:
* `targetAt_nine_and_ten`: `TargetAt 9 134` and `TargetAt 10 143`;
* `recurrent_ancestors_edge_nine_and_ten`: 9- and 10-step full-line ancestor edges
  of every recurrent black-edged row;
* `parent_band_history_eight_and_nine`: 8-step (from `t ≥ 133`) and 9-step
  (from `t ≥ 142`) autonomous left-diagonal histories of driven parent bands;
* `parent_band_width_three_on_cycle_from_133`: width-3 parent-band periodicity
  on every recurrent cycle from age 133 onward (via `ExactAt 9 2 133`, `2 ^ 3 = 8`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenLeftDepthTen

open Ruliology.CellularAutomata
open Rule30Jen Rule30DrivenLeft Rule30EveryKLine Rule30FiniteConfigs
open Rule30Realization Rule30FiniteDiagonals Rule30UniversalLeftSide
open Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm Rule30EveryKStatement
open Rule30DrivenLeftDepthTwo Rule30DrivenParentBand Rule30DrivenLeftDepthEight
open Rule30Certificates.DrivenLeftForward
open Rule30Certificates.DrivenLeftForward10
open Rule30Certificates.DrivenLeftExc9
open Rule30Certificates.DrivenLeftPred
open Rule30Certificates.DrivenLeftPred910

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

private theorem decomp_of_sw6_cover {w gp gs m : Nat}
    (h : ((gp == (m &&& ((1 <<< w) - 1))) && gs.testBit ((m >>> w) &&& 63) && Nat.ble (m + 1) (1 <<< (w + 6))) = true) :
    gp < 2 ^ w ∧
    ((m >>> w) &&& 63) < 64 ∧
    gs.testBit ((m >>> w) &&& 63) = true ∧
    m = gp + (((m >>> w) &&& 63) <<< w) ∧
    m < 2 ^ (w + 6) := by
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.one_shiftLeft] at h
  obtain ⟨⟨hp_eq, hs_bit⟩, hm_lt⟩ := h
  rw [Nat.and_two_pow_sub_one_eq_mod] at hp_eq
  have hp_lt : gp < 2 ^ w := by rw [hp_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
  have hpow : 2 ^ (w + 6) = 2 ^ w * 64 := Nat.pow_add 2 w 6
  have hdiv_lt : m / 2 ^ w < 64 := Nat.div_lt_of_lt_mul (by omega)
  have hu_eq : (m >>> w) &&& 63 = m / 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow, show (63 : Nat) = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hdiv_lt
  refine ⟨hp_lt, by rw [hu_eq]; exact hdiv_lt, hs_bit, ?_, by omega⟩
  rw [hp_eq, hu_eq, Nat.shiftLeft_eq, Nat.mul_comm]
  exact (Nat.mod_add_div m (2 ^ w)).symm

private theorem sw6_cover_of_decomp {w gp gs p u : Nat}
    (hp_eq : gp = p) (hp_lt : p < 2 ^ w) (hu_lt : u < 64)
    (hs_bit : gs.testBit u = true) :
    ((gp == ((p + (u <<< w)) &&& ((1 <<< w) - 1))) &&
      gs.testBit (((p + (u <<< w)) >>> w) &&& 63) &&
      Nat.ble ((p + (u <<< w)) + 1) (1 <<< (w + 6))) = true := by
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

private theorem stepBandOne_step_local {bCap : Nat} (hbCap : 2 ≤ bCap) (wall : Nat → Bool) (b : Bool) (t mask : Nat)
    (hm : MatchesBand (L wall (start2 b) t) t (min (t + 2) bCap) mask) :
    ∃ cand ∈ stepBandOne bCap t (min (t + 2) bCap) mask,
      MatchesBand (L wall (start2 b) (t + 1)) (t + 1) (min (t + 1 + 2) bCap) cand := by
  have hlen2 : 2 ≤ min (t + 2) bCap := Nat.le_min.mpr ⟨by omega, hbCap⟩
  have hlen_t : min (t + 2) bCap ≤ t + 2 := Nat.min_le_left _ _
  obtain ⟨hcore_lt, hcore_b0, hcore⟩ := stepK_matches_L_local hlen2 hlen_t hm
  by_cases hgrow : min (t + 2) bCap = t + 2 ∧ min (t + 2) bCap < bCap
  · obtain ⟨hlen_eq, hlt_cap⟩ := hgrow
    have hlt_t : t + 2 < bCap := by omega
    have hnext_min : min (t + 1 + 2) bCap = (t + 2) + 1 := by omega
    rw [hlen_eq] at hcore_lt hcore_b0 hcore hm ⊢
    rw [hnext_min]
    have hm1_val : L wall (start2 b) (t + 1) (-1) =
        xor (mask.testBit t) (mask.testBit (t + 1) || wall t) := by
      have p1 : (-1 : Int) - 1 = -((t + 2 : Nat) : Int) + (t : Int) := by omega
      have p2 : (-1 : Int) = -((t + 2 : Nat) : Int) + ((t + 1 : Nat) : Int) := by omega
      have p3 : (-1 : Int) + 1 = 0 := by omega
      rw [L_succ (by omega), p3, L_col0, p1, p2,
          ← hm.2.2 t (by omega), ← hm.2.2 (t + 1) (by omega)]
      rfl
    let extBit : Bool := xor (mask.testBit t) (mask.testBit (t + 1) || wall t)
    let cand : Nat := stepK (t + 2) mask + (if extBit then 2 ^ (t + 2) else 0)
    refine ⟨cand, ?_, ?_, ?_, fun j hj => ?_⟩
    · unfold stepBandOne
      have hcond : (t + 2 = t + 2 ∧ t + 2 < bCap) := ⟨rfl, hlt_t⟩
      rw [ite_eq_left hcond]
      have hsub2 : t + 2 - 2 = t := by omega
      have hsub1 : t + 2 - 1 = t + 1 := by omega
      rw [hsub2, hsub1]
      by_cases hbm1 : mask.testBit (t + 1) = true
      · simp [cand, extBit, hbm1]
      · have hbm1_f : mask.testBit (t + 1) = false := Bool.eq_false_iff.mpr hbm1
        simp only [cand, extBit, hbm1_f, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        cases wall t <;> simp
    · rw [Nat.pow_succ]; dsimp [cand]; split <;> omega
    · dsimp [cand]; rw [testBit_add_cond_two_pow hcore_lt extBit 0]; simp [hcore_b0]
    · dsimp [cand]; rw [testBit_add_cond_two_pow hcore_lt extBit j]
      by_cases hjl : j < t + 2
      · simp only [hjl, ↓reduceIte]; exact hcore j hjl
      · have hjeq : j = t + 2 := by omega
        subst hjeq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact hm1_val.symm.trans (by congr 1; omega)
  · have hnext_min : min (t + 1 + 2) bCap = min (t + 2) bCap := by omega
    rw [hnext_min]
    refine ⟨stepK (min (t + 2) bCap) mask, ?_, hcore_lt, hcore_b0, hcore⟩
    unfold stepBandOne; rw [ite_eq_right hgrow]; simp

/-! ## Forward `bCap = 110` trace coverage (`t = 89..142`) -/

/-- `InFwdLayer10 t m`: mask `m` is covered by some `SW = 6` group in layer `t` of `DrivenLeftForward10`. -/
def InFwdLayer10 (t m : Nat) : Prop :=
  ∃ idx, layerOff10 t ≤ idx ∧ idx < layerOff10 (t + 1) ∧
    group10CoversMask (min (t + 2) 110 - 6) (getGroup10Raw idx) m = true

private theorem layerOff10_mono_raw :
    allBelow (fun t => Nat.ble (layerOff10 t) (layerOff10 (t + 1))) 143 = true := by
  decide +kernel

private theorem layerOff10_le_num_raw :
    allBelow (fun t => Nat.ble (layerOff10 t) numFwd10Groups) 144 = true := by
  decide +kernel

private theorem layerOff10_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 143) :
    layerOff10 a ≤ layerOff10 b :=
  mono_of_step (f := layerOff10)
    (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun t => Nat.ble (layerOff10 t) (layerOff10 (t + 1))) layerOff10_mono_raw hi))
    hab hb

private theorem layerOff10_le_num {t : Nat} (ht : t ≤ 143) : layerOff10 t ≤ numFwd10Groups :=
  Nat.ble_eq.mp (allBelow_at (f := fun t => Nat.ble (layerOff10 t) numFwd10Groups) layerOff10_le_num_raw (by omega))

private theorem base89_counts :
    layerOff 90 = layerOff 89 + 2631 ∧ layerOff10 90 = layerOff10 89 + 2631 := by
  decide +kernel

private theorem inFwdLayer10_89 {m : Nat} (hm : InFwdLayer 89 m) : InFwdLayer10 89 m := by
  obtain ⟨idx, hlo, hhi, hcov⟩ := hm
  change idx < layerOff 90 at hhi
  have hc := base89_counts
  have hj_lt : idx - layerOff 89 < 2631 := by omega
  have hb := checkBase89_of_lt hj_lt
  unfold checkBase89 at hb
  dsimp only at hb
  rw [show layerOff 89 + (idx - layerOff 89) = idx by omega] at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hp_eq, hs_sub⟩ := hb
  have hw85 : min (89 + 2) 91 - 6 = 85 := rfl
  rw [hw85] at hcov
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
  let u := (m >>> 85) &&& 63
  have hs_new : (grp10S (getGroup10Raw (layerOff10 89 + (idx - layerOff 89)))).testBit u = true := by
    have htb := congrArg (fun x => x.testBit u) hs_sub
    rwa [Nat.testBit_and, hs_bit, Bool.true_and] at htb
  refine ⟨layerOff10 89 + (idx - layerOff 89), by omega, by change layerOff10 89 + (idx - layerOff 89) < layerOff10 90; omega, ?_⟩
  change group10CoversMask 85 (getGroup10Raw (layerOff10 89 + (idx - layerOff 89))) m = true
  rw [hm_eq]
  exact sw6_cover_of_decomp hp_eq hp_lt hu_lt hs_new

private theorem inFwdLayer10_step {t m c : Nat} (ht89 : 89 ≤ t) (ht142 : t < 142)
    (hm : InFwdLayer10 t m) (hc : c ∈ stepBandOne 110 t (min (t + 2) 110) m) :
    InFwdLayer10 (t + 1) c := by
  obtain ⟨idx, hlo, hhi, hcov⟩ := hm
  have hidx_lt : idx < numFwd10Groups := Nat.lt_of_lt_of_le hhi (layerOff10_le_num (by omega))
  have hchk := checkFwd10Group_of_lt hidx_lt
  unfold checkFwd10Group at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨htg89, htg142⟩, htg_lo⟩, htg_hi⟩, _⟩, hbody⟩ := hchk
  have htg_eq : grp10T (getGroup10Raw idx) = t :=
    mono_unique_slot (fun x y hxy hy => layerOff10_mono hxy hy)
      (by omega) (by omega) htg_lo htg_hi hlo hhi
  rw [htg_eq, ite_eq_right (by omega : ¬ 142 ≤ t)] at hbody
  let len := min (t + 2) 110
  let w := len - 6
  let g := getGroup10Raw idx
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
  by_cases ht108 : 108 ≤ t
  · -- Capped regime (`len = 110, w = 104`)
    have hlen110 : min (t + 2) 110 = 110 := by omega
    have hlen110' : min (t + 1 + 2) 110 = 110 := by omega
    have hw104 : min (t + 2) 110 - 6 = 104 := by omega
    rw [ite_eq_left ht108] at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hbody
    obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_t0⟩, hreq_sub⟩ := hbody
    have hc_eq : c = stepK 110 m := by
      rw [hlen110] at hc
      unfold stepBandOne at hc
      rw [ite_eq_right (by omega)] at hc
      simpa using hc
    rw [hw104] at hp_lt hu_lt hs_bit hm_eq
    let b2 := (grp10P g).testBit 102
    let b1 := (grp10P g).testBit 103
    let u := (m >>> 104) &&& 63
    obtain ⟨hu'_lt, hatom⟩ := capUpper_in_atom b2 b1 hu_lt
    have himg := imgCap_has_atom b2 b1 (grp10S g) u hu_lt hs_bit hatom
    have hts_bit : (grp10S (getGroup10Raw (grp10Tgt0 g))).testBit (capUpper b2 b1 u) = true := by
      have hc1 := congrArg (fun x => x.testBit (capUpper b2 b1 u)) hreq_sub
      rwa [Nat.testBit_and, himg, Bool.true_and] at hc1
    refine ⟨grp10Tgt0 g, ht0_lo, ht0_hi, ?_⟩
    rw [hlen110', show 110 - 6 = 104 from rfl, hc_eq, hm_eq, show (110 : Nat) = 104 + 6 from rfl,
      stepK_cap_decomp (by decide) hp_lt]
    have hcore_lt : stepKFwd 104 (grp10P g) < 2 ^ 104 := by
      rw [stepKFwd_eq_stepK]; exact Nat.mod_lt _ (Nat.two_pow_pos 104)
    exact sw6_cover_of_decomp hp_t0 hcore_lt hu'_lt hts_bit
  · -- Growing regime (`89 ≤ t < 108`, `len = t + 2`, `w = t - 4 ≥ 2`)
    rw [ite_eq_right ht108] at hbody
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨heven_ok, hodd_ok⟩ := hbody
    have hnext_w : min (t + 1 + 2) 110 - 6 = w + 1 := by dsimp [w, len]; omega
    have hw_ge2 : 2 ≤ w := by dsimp [w, len]; omega
    have hlen_w6 : min (t + 2) 110 = w + 6 := by dsimp [w, len]; omega
    have hble_if : (if t + 2 ≤ 110 then t + 2 else 110) - 6 = w := by
      rw [ite_eq_left (by omega : t + 2 ≤ 110)]; dsimp [w, len]; omega
    rw [hble_if] at heven_ok hodd_ok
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
    let b1 := (grp10P g).testBit (w - 1)
    let b2 := (grp10P g).testBit (w - 2)
    obtain ⟨hu'_lt, hatom⟩ := growUpper_in_atom b1 hu_lt ext hext_cond
    let u' := growUpper5 b1 u + (if ext then 32 else 0)
    have hdecomp := stepK_grow_decomp (u := u) hw_ge2 hp_lt ext
    rw [← hm_eq] at hdecomp
    have hcore_lt : stepKFwd w (grp10P g) < 2 ^ w := by
      rw [stepKFwd_eq_stepK]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
    cases hu0 : u.testBit 0
    · rw [hu0] at hatom
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hatom
      have himg : (imgGrow b1 (grp10S g)).testBit u' = true :=
        imgGrow_has_atom b1 (grp10S g) u hu_lt hs_bit hatom
      have hreqE_bit : ((imgGrow b1 (grp10S g)) &&& 0xffffffffffffffff).testBit u' = true := by
        rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, decide_eq_true hu'_lt, Bool.true_and]
        exact himg
      have hreqE_nz : (((imgGrow b1 (grp10S g)) &&& 0xffffffffffffffff) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        rw [hz] at hreqE_bit; simp at hreqE_bit
      rw [hreqE_nz, Bool.false_or] at heven_ok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at heven_ok
      obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_t0⟩, hsub_t0⟩ := heven_ok
      have hts_bit : (grp10S (getGroup10Raw (grp10Tgt0 g))).testBit u' = true := by
        have hc1 := congrArg (fun x => x.testBit u') hsub_t0
        rwa [Nat.testBit_and, hreqE_bit, Bool.true_and] at hc1
      refine ⟨grp10Tgt0 g, ht0_lo, ht0_hi, ?_⟩
      rw [hnext_w, hc_eq, hdecomp]
      simp only [hu0, Bool.or_false]
      have hpE_lt : stepKFwd w (grp10P g) + (if xor b2 b1 then 1 <<< w else 0) < 2 ^ (w + 1) := by
        rw [Nat.one_shiftLeft, Nat.pow_succ]; split <;> omega
      exact sw6_cover_of_decomp hp_t0 hpE_lt hu'_lt hts_bit
    · rw [hu0] at hatom
      simp only [↓reduceIte] at hatom
      have himg : (imgGrow b1 (grp10S g)).testBit (u' + 64) = true :=
        imgGrow_has_atom b1 (grp10S g) u hu_lt hs_bit hatom
      have hreqO_bit : (((imgGrow b1 (grp10S g)) >>> 64) &&& 0xffffffffffffffff).testBit u' = true := by
        rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, decide_eq_true hu'_lt, Bool.true_and, Nat.testBit_shiftRight,
          Nat.add_comm 64 u']
        exact himg
      have hreqO_nz : ((((imgGrow b1 (grp10S g)) >>> 64) &&& 0xffffffffffffffff) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        rw [hz] at hreqO_bit; simp at hreqO_bit
      rw [hreqO_nz, Bool.false_or] at hodd_ok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hodd_ok
      obtain ⟨⟨⟨ht1_lo, ht1_hi⟩, hp_t1⟩, hsub_t1⟩ := hodd_ok
      have hts_bit : (grp10S (getGroup10Raw (grp10Tgt1 g))).testBit u' = true := by
        have hc1 := congrArg (fun x => x.testBit u') hsub_t1
        rwa [Nat.testBit_and, hreqO_bit, Bool.true_and] at hc1
      refine ⟨grp10Tgt1 g, ht1_lo, ht1_hi, ?_⟩
      rw [hnext_w, hc_eq, hdecomp]
      have hxor_true : xor b2 (b1 || true) = !b2 := by cases b2 <;> cases b1 <;> rfl
      rw [hu0, hxor_true]
      have hpO_lt : stepKFwd w (grp10P g) + (if !b2 then 1 <<< w else 0) < 2 ^ (w + 1) := by
        rw [Nat.one_shiftLeft, Nat.pow_succ]; split <;> omega
      exact sw6_cover_of_decomp hp_t1 hpO_lt hu'_lt hts_bit

/-- Every wall-driven left row `L wall (start2 b) t` (`89 ≤ t ≤ 142`) has its `min (t + 2) 110`-cell
leftmost band covered by `InFwdLayer10 t`. -/
theorem fwdLayer10_complete (wall : Nat → Bool) (b : Bool) {t : Nat}
    (ht89 : 89 ≤ t) (ht142 : t ≤ 142) :
    ∃ m, InFwdLayer10 t m ∧ MatchesBand (L wall (start2 b) t) t (min (t + 2) 110) m := by
  obtain ⟨d, rfl⟩ : ∃ d, t = 89 + d := ⟨t - 89, by omega⟩
  induction d with
  | zero =>
    obtain ⟨m, hIn, hmatch⟩ := fwdLayer_complete wall b (t := 89) (by decide) (by decide)
    exact ⟨m, inFwdLayer10_89 hIn, hmatch⟩
  | succ d ih =>
    obtain ⟨m0, hm0_in, hm0_match⟩ := ih (by omega) (by omega)
    rw [show 89 + (d + 1) = (89 + d) + 1 by omega]
    obtain ⟨cand, hstep, hcm⟩ := stepBandOne_step_local (bCap := 110) (by decide) wall b (89 + d) m0 hm0_match
    exact ⟨cand, inFwdLayer10_step (by omega) (by omega) hm0_in hstep, hcm⟩

/-! ## Surgical `bCap = 128` exceptional fiber for `ExactAt 9 2 133` (`t = 108..133`) -/

/-- `InExcLayer t m`: mask `m` is covered by some `SW = 6` group in layer `t` of `DrivenLeftExc9`. -/
def InExcLayer (t m : Nat) : Prop :=
  ∃ idx, excOff t ≤ idx ∧ idx < excOff (t + 1) ∧
    excGroupCoversMask (min (t + 2) 128 - 6) (getExcGroupRaw idx) m = true

private theorem excOff_mono_raw :
    allBelow (fun t => Nat.ble (excOff t) (excOff (t + 1))) 134 = true := by
  decide +kernel

private theorem excOff_le_num_raw :
    allBelow (fun t => Nat.ble (excOff t) numExcGroups) 135 = true := by
  decide +kernel

private theorem excOff_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 134) :
    excOff a ≤ excOff b :=
  mono_of_step (f := excOff)
    (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun t => Nat.ble (excOff t) (excOff (t + 1))) excOff_mono_raw hi))
    hab hb

private theorem excOff_le_num {t : Nat} (ht : t ≤ 134) : excOff t ≤ numExcGroups :=
  Nat.ble_eq.mp (allBelow_at (f := fun t => Nat.ble (excOff t) numExcGroups) excOff_le_num_raw (by omega))

private theorem matchesBand_eq {f : Int → Bool} {t len m1 m2 : Nat}
    (h1 : MatchesBand f t len m1) (h2 : MatchesBand f t len m2) : m1 = m2 := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < len
  · rw [h1.2.2 j hj, h2.2.2 j hj]
  · have hpow : 2 ^ len ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1.1 hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2.1 hpow)]

private theorem iterStepKFwd_matches_L {wall : Nat → Bool} {b : Bool} :
    ∀ (d t m : Nat), 108 ≤ t → MatchesBand (L wall (start2 b) t) t 110 m →
      MatchesBand (L wall (start2 b) (t + d)) (t + d) 110 (iterStepKFwd 110 m d)
  | 0, t, m, _, hm => by simpa [iterStepKFwd] using hm
  | d + 1, t, m, ht, hm => by
    have hstep := stepK_matches_L_local (hlen2 := by decide) (hlen_t := by omega) hm
    rw [← stepKFwd_eq_stepK] at hstep
    have hnext : MatchesBand (L wall (start2 b) (t + 1)) (t + 1) 110 (stepKFwd 110 m) := hstep
    have ih := iterStepKFwd_matches_L d (t + 1) (stepKFwd 110 m) (by omega) hnext
    simpa [iterStepKFwd, show t + 1 + d = t + (d + 1) by omega] using ih

private theorem stepKFwd_low_eq {w K m : Nat} (hwK : w ≤ K) :
    (stepKFwd K m) &&& ((1 <<< w) - 1) = stepKFwd w (m &&& ((1 <<< w) - 1)) := by
  rw [stepKFwd_eq_stepK, stepKFwd_eq_stepK, Nat.one_shiftLeft,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hp : m % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
  have hm_eq : m = m % 2 ^ w + ((m / 2 ^ w) <<< w) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]; exact (Nat.mod_add_div m (2 ^ w)).symm
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · simp only [hj, decide_true, Bool.true_and]
    have h := stepK_low_eq (u := m / 2 ^ w) hp hj hwK
    rwa [← hm_eq] at h
  · simp only [hj, decide_false, Bool.false_and]
    have hlt : stepK w (m % 2 ^ w) < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))).symm

private theorem iterStepKFwd_low_eq {w K : Nat} (hwK : w ≤ K) :
    ∀ (d m : Nat), (iterStepKFwd K m d) &&& ((1 <<< w) - 1) = iterStepKFwd w (m &&& ((1 <<< w) - 1)) d
  | 0, _ => rfl
  | d + 1, m => by
    simp only [iterStepKFwd]
    rw [iterStepKFwd_low_eq hwK d (stepKFwd K m), stepKFwd_low_eq hwK]

private def iterFollow10 (idx : Nat) : Nat → Nat
  | 0 => idx
  | d + 1 => grp10Tgt0 (getGroup10Raw (iterFollow10 idx d))

private theorem iterFollow10_inv (idx : Nat)
    (hlo0 : layerOff10 108 ≤ idx) (hhi0 : idx < layerOff10 109) :
    ∀ d, d ≤ 25 →
      layerOff10 (108 + d) ≤ iterFollow10 idx d ∧
      iterFollow10 idx d < layerOff10 (108 + d + 1) ∧
      grp10P (getGroup10Raw (iterFollow10 idx d)) = iterStepKFwd 104 (grp10P (getGroup10Raw idx)) d := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨hlo0, hhi0, rfl⟩
  | succ d ih =>
    intro hd
    obtain ⟨hlo, hhi, hp⟩ := ih (by omega)
    have hlt_num : iterFollow10 idx d < numFwd10Groups :=
      Nat.lt_of_lt_of_le hhi (layerOff10_le_num (by omega))
    have hchk := checkFwd10Group_of_lt hlt_num
    unfold checkFwd10Group at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
    obtain ⟨⟨⟨⟨⟨htg89, htg142⟩, htg_lo⟩, htg_hi⟩, _⟩, hbody⟩ := hchk
    have htg_eq : grp10T (getGroup10Raw (iterFollow10 idx d)) = 108 + d :=
      mono_unique_slot (fun x y hxy hy => layerOff10_mono hxy hy)
        (by omega) (by omega) htg_lo htg_hi hlo hhi
    rw [htg_eq, ite_eq_right (by omega : ¬ 142 ≤ 108 + d), ite_eq_left (by omega : 108 ≤ 108 + d)] at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hbody
    obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_next⟩, _⟩ := hbody
    have hiter_succ : ∀ n v, stepKFwd 104 (iterStepKFwd 104 v n) = iterStepKFwd 104 v (n + 1) := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ihn => intro v; exact ihn (stepKFwd 104 v)
    refine ⟨by simpa [iterFollow10, show 108 + (d + 1) = 108 + d + 1 by omega] using ht0_lo,
            by
              change grp10Tgt0 (getGroup10Raw (iterFollow10 idx d)) < layerOff10 (108 + (d + 1) + 1)
              rw [show 108 + (d + 1) + 1 = 108 + d + 2 by omega]
              omega, ?_⟩
    change grp10P (getGroup10Raw (grp10Tgt0 (getGroup10Raw (iterFollow10 idx d)))) = _
    rw [hp_next, hp, hiter_succ]

private theorem exc_layer_counts :
    layerOff10 134 = layerOff10 133 + 49 ∧ layerOff10 109 = layerOff10 108 + 10364 := by
  decide +kernel

private theorem inExcLayer_108_of_excMask9 {m108 : Nat}
    (hIn : InFwdLayer10 108 m108) (himg : iterStepKFwd 110 m108 25 = excMask9) :
    InExcLayer 108 m108 := by
  obtain ⟨idx, hlo, hhi, hcov⟩ := hIn
  change idx < layerOff10 109 at hhi
  have hw104 : min (108 + 2) 110 - 6 = 104 := rfl
  rw [hw104] at hcov
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
  have hinv := iterFollow10_inv idx hlo hhi
  obtain ⟨hlo25, hhi25, hp25⟩ := hinv 25 (Nat.le_refl _)
  change layerOff10 133 ≤ iterFollow10 idx 25 at hlo25
  change iterFollow10 idx 25 < layerOff10 134 at hhi25
  have hp_m108 : grp10P (getGroup10Raw idx) = m108 &&& ((1 <<< 104) - 1) := by
    rw [hm_eq, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp_lt]
  have hp25_exc : grp10P (getGroup10Raw (iterFollow10 idx 25)) = excMask9P := by
    rw [hp25, hp_m108, ← iterStepKFwd_low_eq (w := 104) (K := 110) (by decide) 25 m108, himg]; rfl
  have hcnt := exc_layer_counts
  have hj133 : iterFollow10 idx 25 - layerOff10 133 < 49 := by omega
  have hpre133 := checkExcPre133_of_lt hj133
  unfold checkExcPre133 at hpre133
  dsimp only at hpre133
  rw [show layerOff10 133 + (iterFollow10 idx 25 - layerOff10 133) = iterFollow10 idx 25 by omega,
    hp25_exc] at hpre133
  simp only [bne_self_eq_false, Bool.false_or] at hpre133
  have hback : ∀ r, r ≤ 25 → isExcPreGroup (108 + (25 - r)) (iterFollow10 idx (25 - r)) = true := by
    intro r
    induction r with
    | zero => intro _; simpa using hpre133
    | succ r ih =>
      intro hr
      have hnxt := ih (by omega)
      let d := 25 - (r + 1)
      have hd_eq : 25 - r = d + 1 := by dsimp [d]; omega
      rw [hd_eq] at hnxt
      obtain ⟨hlo_d, hhi_d, _⟩ := hinv d (by dsimp [d]; omega)
      have hlo_108 : layerOff10 108 ≤ iterFollow10 idx d :=
        Nat.le_trans (layerOff10_mono (by omega) (by omega)) hlo_d
      have hhi_133 : iterFollow10 idx d < layerOff10 133 :=
        Nat.lt_of_lt_of_le hhi_d (layerOff10_mono (by dsimp [d]; omega) (by omega))
      have hlt_num : iterFollow10 idx d < numFwd10Groups :=
        Nat.lt_of_lt_of_le hhi_d (layerOff10_le_num (by dsimp [d]; omega))
      have hchk := checkFwd10Group_of_lt hlt_num
      unfold checkFwd10Group at hchk
      simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
      obtain ⟨⟨⟨⟨⟨htg89, htg142⟩, htg_lo⟩, htg_hi⟩, _⟩, _⟩ := hchk
      have htg_eq : grp10T (getGroup10Raw (iterFollow10 idx d)) = 108 + d :=
        mono_unique_slot (fun x y hxy hy => layerOff10_mono hxy hy)
          (by omega) (by dsimp [d]; omega) htg_lo htg_hi hlo_d hhi_d
      have hstep := checkExcPreStep_of_range hlo_108 hhi_133
      unfold checkExcPreStep at hstep
      dsimp only at hstep
      rw [htg_eq] at hstep
      have hnxt' : isExcPreGroup (108 + d + 1) (grp10Tgt0 (getGroup10Raw (iterFollow10 idx d))) = true := by
        simpa [iterFollow10, show 108 + (d + 1) = 108 + d + 1 by omega] using hnxt
      rw [hnxt', Bool.not_true, Bool.false_or] at hstep
      exact hstep
  have hpre108 := hback 25 (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.add_zero, iterFollow10] at hpre108
  unfold isExcPreGroup at hpre108
  simp only [Bool.and_eq_true] at hpre108
  have hpre108_bit : excPreMask_108.testBit (idx - layerOff10 108) = true := hpre108.2
  have hj108 : idx - layerOff10 108 < 10364 := by omega
  have hlist_chk := checkExcPre108List_of_lt hj108
  unfold checkExcPre108List at hlist_chk
  rw [hpre108_bit, Bool.not_true, Bool.false_or,
    show layerOff10 108 + (idx - layerOff10 108) = idx by omega] at hlist_chk
  have hmem_list : idx ∈ excPre108List := List.contains_iff_mem.mp hlist_chk
  have hseed := List.all_eq_true.mp excSeed108_ok idx hmem_list
  have hu_ok := allBelow_at hseed hu_lt
  rw [hs_bit, Bool.not_true, Bool.false_or, ← hm_eq, himg, bne_self_eq_false, Bool.false_or] at hu_ok
  obtain ⟨ei, hei_lo, hei_hi, hei_cov⟩ := anyRange_iff.mp hu_ok
  have hle_exc : excOff 108 ≤ excOff 109 := excOff_mono (by decide) (by decide)
  exact ⟨ei, hei_lo, by change ei < excOff 109; omega, hei_cov⟩

private theorem inExcLayer_step {t m c : Nat} (ht108 : 108 ≤ t) (ht133 : t < 133)
    (hm : InExcLayer t m) (hc : c ∈ stepBandOne 128 t (min (t + 2) 128) m) :
    InExcLayer (t + 1) c := by
  obtain ⟨idx, hlo, hhi, hcov⟩ := hm
  have hidx_lt : idx < numExcGroups := Nat.lt_of_lt_of_le hhi (excOff_le_num (by omega))
  have hchk := checkExcGroup_of_lt hidx_lt
  unfold checkExcGroup at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨⟨htg108, htg133⟩, htg_lo⟩, htg_hi⟩, _⟩, hbody⟩ := hchk
  have htg_eq : excT (getExcGroupRaw idx) = t :=
    mono_unique_slot (fun x y hxy hy => excOff_mono hxy hy)
      (by omega) (by omega) htg_lo htg_hi hlo hhi
  rw [htg_eq, ite_eq_right (by omega : ¬ 133 ≤ t)] at hbody
  let len := min (t + 2) 128
  let w := len - 6
  let g := getExcGroupRaw idx
  obtain ⟨hp_lt, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
  by_cases ht126 : 126 ≤ t
  · -- Capped regime (`len = 128, w = 122`)
    have hlen128 : min (t + 2) 128 = 128 := by omega
    have hlen128' : min (t + 1 + 2) 128 = 128 := by omega
    have hw122 : min (t + 2) 128 - 6 = 122 := by omega
    rw [ite_eq_left ht126] at hbody
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hbody
    obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_t0⟩, hreq_sub⟩ := hbody
    have hc_eq : c = stepK 128 m := by
      rw [hlen128] at hc
      unfold stepBandOne at hc
      rw [ite_eq_right (by omega)] at hc
      simpa using hc
    rw [hw122] at hp_lt hu_lt hs_bit hm_eq
    let b2 := (excP g).testBit 120
    let b1 := (excP g).testBit 121
    let u := (m >>> 122) &&& 63
    obtain ⟨hu'_lt, hatom⟩ := capUpper_in_atom b2 b1 hu_lt
    have himg := imgCap_has_atom b2 b1 (excS g) u hu_lt hs_bit hatom
    have hts_bit : (excS (getExcGroupRaw (excTgt0 g))).testBit (capUpper b2 b1 u) = true := by
      have hc1 := congrArg (fun x => x.testBit (capUpper b2 b1 u)) hreq_sub
      rwa [Nat.testBit_and, himg, Bool.true_and] at hc1
    refine ⟨excTgt0 g, ht0_lo, ht0_hi, ?_⟩
    rw [hlen128', show 128 - 6 = 122 from rfl, hc_eq, hm_eq, show (128 : Nat) = 122 + 6 from rfl,
      stepK_cap_decomp (by decide) hp_lt]
    have hcore_lt : stepKFwd 122 (excP g) < 2 ^ 122 := by
      rw [stepKFwd_eq_stepK]; exact Nat.mod_lt _ (Nat.two_pow_pos 122)
    exact sw6_cover_of_decomp hp_t0 hcore_lt hu'_lt hts_bit
  · -- Growing regime (`108 ≤ t < 126`, `len = t + 2`, `w = t - 4 ≥ 2`)
    rw [ite_eq_right ht126] at hbody
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨heven_ok, hodd_ok⟩ := hbody
    have hnext_w : min (t + 1 + 2) 128 - 6 = w + 1 := by dsimp [w, len]; omega
    have hw_ge2 : 2 ≤ w := by dsimp [w, len]; omega
    have hlen_w6 : min (t + 2) 128 = w + 6 := by dsimp [w, len]; omega
    have hble_if : (if t + 2 ≤ 128 then t + 2 else 128) - 6 = w := by
      rw [ite_eq_left (by omega : t + 2 ≤ 128)]; dsimp [w, len]; omega
    rw [hble_if] at heven_ok hodd_ok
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
    let b1 := (excP g).testBit (w - 1)
    let b2 := (excP g).testBit (w - 2)
    obtain ⟨hu'_lt, hatom⟩ := growUpper_in_atom b1 hu_lt ext hext_cond
    let u' := growUpper5 b1 u + (if ext then 32 else 0)
    have hdecomp := stepK_grow_decomp (u := u) hw_ge2 hp_lt ext
    rw [← hm_eq] at hdecomp
    have hcore_lt : stepKFwd w (excP g) < 2 ^ w := by
      rw [stepKFwd_eq_stepK]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
    cases hu0 : u.testBit 0
    · rw [hu0] at hatom
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hatom
      have himg : (imgGrow b1 (excS g)).testBit u' = true :=
        imgGrow_has_atom b1 (excS g) u hu_lt hs_bit hatom
      have hreqE_bit : ((imgGrow b1 (excS g)) &&& 0xffffffffffffffff).testBit u' = true := by
        rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, decide_eq_true hu'_lt, Bool.true_and]
        exact himg
      have hreqE_nz : (((imgGrow b1 (excS g)) &&& 0xffffffffffffffff) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        rw [hz] at hreqE_bit; simp at hreqE_bit
      rw [hreqE_nz, Bool.false_or] at heven_ok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at heven_ok
      obtain ⟨⟨⟨ht0_lo, ht0_hi⟩, hp_t0⟩, hsub_t0⟩ := heven_ok
      have hts_bit : (excS (getExcGroupRaw (excTgt0 g))).testBit u' = true := by
        have hc1 := congrArg (fun x => x.testBit u') hsub_t0
        rwa [Nat.testBit_and, hreqE_bit, Bool.true_and] at hc1
      refine ⟨excTgt0 g, ht0_lo, ht0_hi, ?_⟩
      rw [hnext_w, hc_eq, hdecomp]
      simp only [hu0, Bool.or_false]
      have hpE_lt : stepKFwd w (excP g) + (if xor b2 b1 then 1 <<< w else 0) < 2 ^ (w + 1) := by
        rw [Nat.one_shiftLeft, Nat.pow_succ]; split <;> omega
      exact sw6_cover_of_decomp hp_t0 hpE_lt hu'_lt hts_bit
    · rw [hu0] at hatom
      simp only [↓reduceIte] at hatom
      have himg : (imgGrow b1 (excS g)).testBit (u' + 64) = true :=
        imgGrow_has_atom b1 (excS g) u hu_lt hs_bit hatom
      have hreqO_bit : (((imgGrow b1 (excS g)) >>> 64) &&& 0xffffffffffffffff).testBit u' = true := by
        rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.testBit_mod_two_pow, decide_eq_true hu'_lt, Bool.true_and, Nat.testBit_shiftRight,
          Nat.add_comm 64 u']
        exact himg
      have hreqO_nz : ((((imgGrow b1 (excS g)) >>> 64) &&& 0xffffffffffffffff) == 0) = false := by
        rw [beq_eq_false_iff_ne]; intro hz
        rw [hz] at hreqO_bit; simp at hreqO_bit
      rw [hreqO_nz, Bool.false_or] at hodd_ok
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hodd_ok
      obtain ⟨⟨⟨ht1_lo, ht1_hi⟩, hp_t1⟩, hsub_t1⟩ := hodd_ok
      have hts_bit : (excS (getExcGroupRaw (excTgt1 g))).testBit u' = true := by
        have hc1 := congrArg (fun x => x.testBit u') hsub_t1
        rwa [Nat.testBit_and, hreqO_bit, Bool.true_and] at hc1
      refine ⟨excTgt1 g, ht1_lo, ht1_hi, ?_⟩
      rw [hnext_w, hc_eq, hdecomp]
      have hxor_true : xor b2 (b1 || true) = !b2 := by cases b2 <;> cases b1 <;> rfl
      rw [hu0, hxor_true]
      have hpO_lt : stepKFwd w (excP g) + (if !b2 then 1 <<< w else 0) < 2 ^ (w + 1) := by
        rw [Nat.one_shiftLeft, Nat.pow_succ]; split <;> omega
      exact sw6_cover_of_decomp hp_t1 hpO_lt hu'_lt hts_bit

private theorem excLayer_complete_133 (wall : Nat → Bool) (b : Bool)
    (hexc : MatchesBand (L wall (start2 b) 133) 133 110 excMask9) :
    ∃ m128, InExcLayer 133 m128 ∧ MatchesBand (L wall (start2 b) 133) 133 128 m128 := by
  obtain ⟨m108, hm108_in, hm108_match⟩ := fwdLayer10_complete wall b (t := 108) (by decide) (by decide)
  have h110_eq : min (108 + 2) 110 = 110 := rfl
  rw [h110_eq] at hm108_match
  have himg_match := iterStepKFwd_matches_L 25 108 m108 (by decide) hm108_match
  have himg_eq : iterStepKFwd 110 m108 25 = excMask9 := matchesBand_eq himg_match hexc
  have hseed : InExcLayer 108 m108 := inExcLayer_108_of_excMask9 hm108_in himg_eq
  have hstep_all : ∀ d, d ≤ 25 →
      ∃ md, InExcLayer (108 + d) md ∧ MatchesBand (L wall (start2 b) (108 + d)) (108 + d) (min (108 + d + 2) 128) md := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨m108, hseed, hm108_match⟩
    | succ d ih =>
      intro hd
      obtain ⟨md, hmd_in, hmd_match⟩ := ih (by omega)
      rw [show 108 + (d + 1) = (108 + d) + 1 by omega]
      obtain ⟨cand, hstep, hcm⟩ := stepBandOne_step_local (bCap := 128) (by decide) wall b (108 + d) md hmd_match
      exact ⟨cand, inExcLayer_step (by omega) (by omega) hmd_in hstep, hcm⟩
  exact hstep_all 25 (Nat.le_refl _)

/-! ## Soundness of right-truncation-minimized predecessor DAGs (`validPredEdge_sound` + `exactAt_row_of_trimmed_dag`) -/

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

private theorem exactAt_row_of_trimmed_dag
    {k T len numNodes : Nat}
    {dagOff : Nat → Nat} {getNode : Nat → TrimmedDagNode}
    (hlen : len ≤ T + 2)
    (hoff_mono : ∀ a b, a ≤ b → b ≤ k + 1 → dagOff a ≤ dagOff b)
    (hoff_top : dagOff (k + 1) ≤ numNodes)
    (hnode_ok : allBelow (checkTrimmedNode k getNode dagOff) numNodes = true)
    {wall : Nat → Bool} {s : Int → Bool} {x : Nat → Int → Bool}
    (hs1 : s (-2) = true) (hs0 : ∀ p, p < -2 → s p = false)
    (hx0 : ∀ p, p < 0 → x 0 p = L wall s T p)
    (hx : ∀ i, i < k → ∀ p, p < 0 → stepLine (x (i + 1)) p = x i p)
    {m r0 : Nat}
    (hm_match : MatchesBand (L wall (start2 (s (-1))) T) T len m)
    (hr0_lo : dagOff k ≤ r0) (hr0_hi : r0 < dagOff (k + 1))
    (hr0_pos : 1 ≤ (getNode r0).edgeM) (hr0_le : (getNode r0).edgeM ≤ len)
    (hr0_mask : (getNode r0).rMask = (revMaskAux m len) >>> (len - (getNode r0).edgeM)) :
    x k (-((2 : Nat) : Int) - (T : Int) + (k : Int)) = true ∧
    ∀ p, p < -((2 : Nat) : Int) - (T : Int) + (k : Int) → x k p = false := by
  have hs_eq := start_eq_start2 hs1 hs0
  let b := s (-1)
  have hL_eq : ∀ p, p < 0 → L wall s T p = L wall (start2 b) T p := fun p _ =>
    L_congr_start wall hs_eq T p
  have hs_cells := start2_cells b
  have hedge := edge (c := wall) hs_cells.2.2 hs_cells.1 (by decide) T
  have hwhite : ∀ p : Int, p < -((T + 2 : Nat) : Int) → L wall (start2 b) T p = false := by
    intro p hp; apply hedge.1; rw [show (2 + T : Nat) = T + 2 by omega]; exact hp
  have hwalk : ∀ steps, steps ≤ k →
      ∃ (ndIdx : Nat) (p₀ : Int),
        p₀ < 0 ∧
        dagOff (k - steps) ≤ ndIdx ∧ ndIdx < dagOff (k - steps + 1) ∧
        1 ≤ (getNode ndIdx).edgeM ∧
        p₀ - (((getNode ndIdx).edgeM - 1 : Nat) : Int) = -((T + 2 : Nat) : Int) + (steps : Int) ∧
        (∀ idx, idx < (getNode ndIdx).edgeM + 1 →
          (getNode ndIdx).rMask.testBit idx = x steps (p₀ - (idx : Int))) ∧
        (∀ j, (getNode ndIdx).edgeM ≤ j → x steps (p₀ - (j : Int)) = false) := by
    intro steps
    induction steps with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      let e0 := (getNode r0).edgeM
      let p₀ : Int := -((T + 2 : Nat) : Int) + ((e0 - 1 : Nat) : Int)
      refine ⟨r0, p₀, by dsimp [p₀, e0]; omega, hr0_lo, hr0_hi, hr0_pos, by dsimp [p₀, e0]; omega,
        fun idx hidx => ?_, fun j hj => ?_⟩
      · rw [hr0_mask, Nat.testBit_shiftRight, testBit_revMaskAux,
          hx0 (p₀ - (idx : Int)) (by dsimp [p₀, e0]; omega),
          hL_eq _ (by dsimp [p₀, e0]; omega)]
        by_cases hlt : idx < e0
        · have hlt_len : len - (getNode r0).edgeM + idx < len := by dsimp [e0] at hlt; omega
          simp only [hlt_len, decide_true, Bool.true_and]
          rw [hm_match.2.2 (len - 1 - (len - (getNode r0).edgeM + idx)) (by omega)]
          congr 1; dsimp [p₀, e0]; omega
        · have hge_len : ¬ (len - (getNode r0).edgeM + idx < len) := by dsimp [e0] at hlt; omega
          simp only [hge_len, decide_false, Bool.false_and]
          exact (hwhite (p₀ - (idx : Int)) (by dsimp [p₀, e0]; omega)).symm
      · rw [hx0 (p₀ - (j : Int)) (by dsimp [p₀, e0]; omega), hL_eq _ (by dsimp [p₀, e0]; omega)]
        exact hwhite (p₀ - (j : Int)) (by dsimp [p₀, e0]; omega)
    | succ st ih =>
      intro hst
      obtain ⟨curIdx, p₀, hp0_neg, hcur_lo, hcur_hi, _, hcur_edge, hcur_bits, hcur_tail⟩ := ih (by omega)
      let rem := k - st
      have hcur_lt_num : curIdx < numNodes :=
        Nat.lt_of_lt_of_le hcur_hi (Nat.le_trans (hoff_mono (rem + 1) (k + 1) (by dsimp [rem]; omega) (Nat.le_refl _)) hoff_top)
      have hc := allBelow_at hnode_ok hcur_lt_num
      unfold checkTrimmedNode at hc
      dsimp only at hc
      have hrem_eq : (getNode curIdx).rem = rem := by
        simp only [Bool.and_eq_true, Nat.ble_eq] at hc
        have hb := hc.1
        exact mono_unique_slot hoff_mono (by omega) (by dsimp [rem]; omega)
          hb.1.2 hb.2 hcur_lo hcur_hi
      rw [hrem_eq] at hc
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      have hbr_all := hc.2
      have hrem_ne0 : (rem == 0) = false := beq_false_of_ne (by dsimp [rem]; omega)
      rw [hrem_ne0] at hbr_all
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbr_all
      obtain ⟨⟨⟨hb00, hb01⟩, hb10⟩, hb11⟩ := hbr_all
      let b0 := x (st + 1) p₀
      let br := x (st + 1) (p₀ + 1)
      have hpick : ∃ chIdx lo,
          checkTrimmedBranch getNode dagOff rem (getNode curIdx).edgeM (getNode curIdx).rMask b0 br chIdx lo = true := by
        dsimp [b0, br]
        cases x (st + 1) p₀ <;> cases x (st + 1) (p₀ + 1)
        · exact ⟨_, _, hb00⟩
        · exact ⟨_, _, hb01⟩
        · exact ⟨_, _, hb10⟩
        · exact ⟨_, _, hb11⟩
      obtain ⟨chIdx, lo, hbr⟩ := hpick
      unfold checkTrimmedBranch at hbr
      dsimp only at hbr
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at hbr
      obtain ⟨⟨⟨⟨hch_lo, hch_hi⟩, hcM_pos⟩, hcM_le⟩, hlo_lt, hv_edge⟩ := hbr
      let eP := (getNode curIdx).edgeM
      let eC := (getNode chIdx).edgeM
      let sShift := eP - 1 - eC
      have hsound := validPredEdge_sound (y := x st) (z := x (st + 1)) (p₀ := p₀)
        (by dsimp [eP] at *; omega)
        (fun p hp => hx st (by omega) p (by omega))
        hcur_bits hcur_tail hv_edge
      let p₀' : Int := p₀ - (sShift : Int)
      have hrem_sub : rem - 1 = k - (st + 1) := by dsimp [rem]; omega
      have hrem_next : rem = k - (st + 1) + 1 := by dsimp [rem]; omega
      refine ⟨chIdx, p₀', by dsimp [p₀']; omega, hrem_sub ▸ hch_lo, hrem_next ▸ hch_hi, hcM_pos,
        by dsimp [p₀', sShift, eP, eC] at *; omega, fun idx hidx => ?_, fun j hj => ?_⟩
      · have hidx_s : idx + sShift < (eP - 1) + 1 := by dsimp [sShift, eP, eC] at *; omega
        have hb_eq := hsound.1 (idx + sShift) hidx_s
        have hlo_lt' : lo < 2 ^ sShift := by dsimp [sShift, eP, eC]; omega
        rw [testBit_add_shiftLeft hlo_lt' (idx + sShift),
          ite_eq_right (by omega : ¬ idx + sShift < sShift),
          show idx + sShift - sShift = idx by omega] at hb_eq
        rw [show p₀ - ((idx + sShift : Nat) : Int) = p₀' - (idx : Int) by dsimp [p₀']; omega] at hb_eq
        exact hb_eq
      · have hj_s : eP - 1 ≤ j + sShift := by dsimp [sShift, eP, eC] at *; omega
        have hz_eq := hsound.2 (j + sShift) hj_s
        rw [show p₀ - ((j + sShift : Nat) : Int) = p₀' - (j : Int) by dsimp [p₀']; omega] at hz_eq
        exact hz_eq
  obtain ⟨leafIdx, p₀, _, hleaf_lo, hleaf_hi, hleaf_pos, hleaf_edge, hleaf_bits, hleaf_tail⟩ := hwalk k (Nat.le_refl _)
  simp only [Nat.sub_self] at hleaf_lo hleaf_hi
  have hleaf_lt_num : leafIdx < numNodes :=
    Nat.lt_of_lt_of_le hleaf_hi (Nat.le_trans (hoff_mono 1 (k + 1) (by omega) (Nat.le_refl _)) hoff_top)
  have hlc := allBelow_at hnode_ok hleaf_lt_num
  unfold checkTrimmedNode at hlc
  dsimp only at hlc
  have hrem0 : (getNode leafIdx).rem = 0 := by
    simp only [Bool.and_eq_true, Nat.ble_eq] at hlc
    have hb := hlc.1
    exact mono_unique_slot hoff_mono (by omega) (by omega) hb.1.2 hb.2 hleaf_lo hleaf_hi
  rw [hrem0] at hlc
  simp only [Bool.and_eq_true, beq_self_eq_true, ↓reduceIte] at hlc
  have hhit_bit : x k (p₀ - (((getNode leafIdx).edgeM - 1 : Nat) : Int)) = true := by
    rw [← hleaf_bits ((getNode leafIdx).edgeM - 1) (by omega)]
    exact hlc.2.2
  refine ⟨?_, fun p hp => ?_⟩
  · have heq : p₀ - (((getNode leafIdx).edgeM - 1 : Nat) : Int) = -((2 : Nat) : Int) - (T : Int) + (k : Int) := by
      omega
    rwa [← heq]
  · let j : Nat := (p₀ - p).toNat
    have hj_eq : p₀ - (j : Int) = p := by dsimp [j]; omega
    rw [← hj_eq]
    exact hleaf_tail j (by dsimp [j]; omega)

/-! ## Positive cutoffs `ExactAt 9 2 133` and `ExactAt 10 2 142` -/

private theorem dagOff_depth10_mono_raw :
    allBelow (fun r => Nat.ble (dagOff9Bulk r) (dagOff9Bulk (r + 1))) 10 &&
    Nat.ble (dagOff9Bulk 10) numNodes9Bulk &&
    allBelow (fun r => Nat.ble (dagOff9Exc r) (dagOff9Exc (r + 1))) 10 &&
    Nat.ble (dagOff9Exc 10) numNodes9Exc &&
    allBelow (fun r => Nat.ble (dagOff10 r) (dagOff10 (r + 1))) 11 &&
    Nat.ble (dagOff10 11) numNodes10 = true := by
  decide +kernel

private theorem root_layer_counts_depth10 :
    layerOff10 134 = layerOff10 133 + 49 ∧
    excOff 134 = excOff 133 + 4 ∧
    layerOff10 143 = layerOff10 142 + 13 := by
  decide +kernel

/-- Positive `k = 9` cutoff (`exactAt_nine_oneHundredThirtyThree`): `ExactAt 9 2 133`. -/
theorem exactAt_nine_oneHundredThirtyThree : ExactAt 9 2 133 := by
  have hm := dagOff_depth10_mono_raw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hm
  have hmono_bulk : ∀ a b, a ≤ b → b ≤ 10 → dagOff9Bulk a ≤ dagOff9Bulk b :=
    fun a b hab hb => mono_of_step (f := dagOff9Bulk)
      (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff9Bulk r) (dagOff9Bulk (r + 1))) hm.1.1.1.1.1 hi)) hab hb
  have hmono_exc : ∀ a b, a ≤ b → b ≤ 10 → dagOff9Exc a ≤ dagOff9Exc b :=
    fun a b hab hb => mono_of_step (f := dagOff9Exc)
      (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff9Exc r) (dagOff9Exc (r + 1))) hm.1.1.1.2 hi)) hab hb
  have hrc := root_layer_counts_depth10
  intro wall s x hs1 hs0 hx0 hx
  let b := s (-1)
  obtain ⟨m133, hm133_in, hm133_match⟩ := fwdLayer10_complete wall b (by decide : 89 ≤ 133) (by decide : 133 ≤ 142)
  have h110_eq : min (133 + 2) 110 = 110 := rfl
  rw [h110_eq] at hm133_match
  by_cases hexc : m133 = excMask9
  · -- Surgical `bCap = 128` exceptional fiber (`Pred9Exc`)
    rw [hexc] at hm133_match
    obtain ⟨m128, ⟨idx, hlo, hhi, hcov⟩, hm128_match⟩ := excLayer_complete_133 wall b hm133_match
    change idx < excOff 134 at hhi
    have hj_lt : idx - excOff 133 < 4 := by omega
    have hr := checkRootGroup9Exc_of_lt hj_lt
    unfold checkRootGroup9Exc at hr
    rw [show excOff 133 + (idx - excOff 133) = idx by omega] at hr
    have hw122 : min (133 + 2) 128 - 6 = 122 := rfl
    rw [hw122] at hcov
    obtain ⟨_, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
    have hu_ok := allBelow_at hr hu_lt
    dsimp only at hu_ok
    rw [hs_bit, Bool.not_true, Bool.false_or] at hu_ok
    obtain ⟨r0, hr0_lo, hr0_hi, hr0_chk⟩ := anyRange_iff.mp hu_ok
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr0_chk
    rw [← hm_eq] at hr0_chk
    have hle910 : dagOff9Exc 9 ≤ dagOff9Exc 10 := hmono_exc 9 10 (by decide) (by decide)
    exact exactAt_row_of_trimmed_dag (k := 9) (T := 133) (len := 128) (by decide) hmono_exc
      hm.1.1.2 dag9Exc_ok hs1 hs0 hx0 hx hm128_match hr0_lo (by change r0 < dagOff9Exc 10; omega)
      hr0_chk.1.1 hr0_chk.1.2 hr0_chk.2
  · -- Bulk `bCap = 110` branch (`Pred9Bulk`)
    obtain ⟨idx, hlo, hhi, hcov⟩ := hm133_in
    change idx < layerOff10 134 at hhi
    have hj_lt : idx - layerOff10 133 < 49 := by omega
    have hr := checkRootGroup9Bulk_of_lt hj_lt
    unfold checkRootGroup9Bulk at hr
    rw [show layerOff10 133 + (idx - layerOff10 133) = idx by omega] at hr
    have hw104 : min (133 + 2) 110 - 6 = 104 := rfl
    rw [hw104] at hcov
    obtain ⟨_, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
    have hu_ok := allBelow_at hr hu_lt
    dsimp only at hu_ok
    rw [hs_bit, Bool.not_true, Bool.false_or, ← hm_eq, beq_false_of_ne hexc, Bool.false_or] at hu_ok
    obtain ⟨r0, hr0_lo, hr0_hi, hr0_chk⟩ := anyRange_iff.mp hu_ok
    simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr0_chk
    have hle910 : dagOff9Bulk 9 ≤ dagOff9Bulk 10 := hmono_bulk 9 10 (by decide) (by decide)
    exact exactAt_row_of_trimmed_dag (k := 9) (T := 133) (len := 110) (by decide) hmono_bulk
      hm.1.1.1.1.2 dag9Bulk_ok hs1 hs0 hx0 hx hm133_match hr0_lo (by change r0 < dagOff9Bulk 10; omega)
      hr0_chk.1.1 hr0_chk.1.2 hr0_chk.2

/-- Positive `k = 10` cutoff (`exactAt_ten_oneHundredFortyTwo`): `ExactAt 10 2 142`. -/
theorem exactAt_ten_oneHundredFortyTwo : ExactAt 10 2 142 := by
  have hm := dagOff_depth10_mono_raw
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_iff] at hm
  have hmono10 : ∀ a b, a ≤ b → b ≤ 11 → dagOff10 a ≤ dagOff10 b :=
    fun a b hab hb => mono_of_step (f := dagOff10)
      (fun _ hi => Nat.ble_eq.mp (allBelow_at (f := fun r => Nat.ble (dagOff10 r) (dagOff10 (r + 1))) hm.1.2 hi)) hab hb
  have hrc := root_layer_counts_depth10
  intro wall s x hs1 hs0 hx0 hx
  let b := s (-1)
  obtain ⟨m142, ⟨idx, hlo, hhi, hcov⟩, hm142_match⟩ := fwdLayer10_complete wall b (by decide : 89 ≤ 142) (by decide : 142 ≤ 142)
  have h110_eq : min (142 + 2) 110 = 110 := rfl
  rw [h110_eq] at hm142_match
  change idx < layerOff10 143 at hhi
  have hj_lt : idx - layerOff10 142 < 13 := by omega
  have hr := checkRootGroup10_of_lt hj_lt
  unfold checkRootGroup10 at hr
  rw [show layerOff10 142 + (idx - layerOff10 142) = idx by omega] at hr
  have hw104 : min (142 + 2) 110 - 6 = 104 := rfl
  rw [hw104] at hcov
  obtain ⟨_, hu_lt, hs_bit, hm_eq, _⟩ := decomp_of_sw6_cover hcov
  have hu_ok := allBelow_at hr hu_lt
  dsimp only at hu_ok
  rw [hs_bit, Bool.not_true, Bool.false_or, ← hm_eq] at hu_ok
  obtain ⟨r0, hr0_lo, hr0_hi, hr0_chk⟩ := anyRange_iff.mp hu_ok
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hr0_chk
  have hle1011 : dagOff10 10 ≤ dagOff10 11 := hmono10 10 11 (by decide) (by decide)
  exact exactAt_row_of_trimmed_dag (k := 10) (T := 142) (len := 110) (by decide) hmono10
    hm.2 dag10_ok hs1 hs0 hx0 hx hm142_match hr0_lo (by change r0 < dagOff10 11; omega)
    hr0_chk.1.1 hr0_chk.1.2 hr0_chk.2

/-! ## Sharpness witnesses (`¬ ExactAt 9 2 132`, `¬ ExactAt 10 2 141`) -/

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

/-- Sharp `k = 9` cutoff pair `(133, 134)` (`exactAt_nine_oneHundredThirtyThree_sharp`). -/
theorem exactAt_nine_oneHundredThirtyThree_sharp :
    ExactAt 9 2 133 ∧ ExactAt 9 1 134 ∧ ¬ ExactAt 9 2 132 ∧ ¬ ExactAt 9 1 133 := by
  have hn : ¬ ExactAt 9 2 132 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0x21491060e84743514d3cc726e01b)
      [(false, true), (true, false), (true, false), (false, true), (false, false),
       (false, false), (false, false), (false, false), (false, false)]
      rfl (by decide) (by decide +kernel)
  exact ⟨exactAt_nine_oneHundredThirtyThree,
         exactAt_of_two exactAt_nine_oneHundredThirtyThree (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Sharp `k = 10` cutoff pair `(142, 143)` (`exactAt_ten_oneHundredFortyTwo_sharp`). -/
theorem exactAt_ten_oneHundredFortyTwo_sharp :
    ExactAt 10 2 142 ∧ ExactAt 10 1 143 ∧ ¬ ExactAt 10 2 141 ∧ ¬ ExactAt 10 1 142 := by
  have hn : ¬ ExactAt 10 2 141 :=
    not_exactAt_of_evalBadBit_local (wallMask := 0x1a22359302c20c6701a63a21c8c46316701b)
      [(false, false), (false, false), (false, false), (false, true), (true, false),
       (true, false), (false, true), (false, true), (false, true), (false, true)]
      rfl (by decide) (by decide +kernel)
  exact ⟨exactAt_ten_oneHundredFortyTwo,
         exactAt_of_two exactAt_ten_oneHundredFortyTwo (by decide) (by decide) (by decide),
         hn, fun hc => hn (exactAt_two_of_one (by decide) hc)⟩

/-- Combined sharp cutoffs for nine and ten inverse ticks (`k = 9, 10`). -/
theorem exactAt_nine_and_ten_sharp :
    (ExactAt 9 2 133 ∧ ExactAt 9 1 134 ∧ ¬ ExactAt 9 2 132 ∧ ¬ ExactAt 9 1 133) ∧
    (ExactAt 10 2 142 ∧ ExactAt 10 1 143 ∧ ¬ ExactAt 10 2 141 ∧ ¬ ExactAt 10 1 142) :=
  ⟨exactAt_nine_oneHundredThirtyThree_sharp, exactAt_ten_oneHundredFortyTwo_sharp⟩

/-! ## Downstream corollaries: `TargetAt`, recurrent ancestor edges, parent-band histories & width-3 cycles -/

/-- All-age `TargetAt 9 134` and `TargetAt 10 143` (`targetAt_nine_and_ten`). -/
theorem targetAt_nine_and_ten : TargetAt 9 134 ∧ TargetAt 10 143 :=
  ⟨targetAt_of_exactAt (by decide) exactAt_nine_oneHundredThirtyThree,
   targetAt_of_exactAt (by decide) exactAt_ten_oneHundredFortyTwo⟩

/-- 9- and 10-step full-line ancestor edges of every recurrent black-edged row (`recurrent_ancestors_edge_nine_and_ten`). -/
theorem recurrent_ancestors_edge_nine_and_ten (y z : Int → Bool) (edgePos : Int)
    (black : y edgePos = true) (white : ∀ p, p < edgePos → y p = false)
    (recur : RecurrentAt y edgePos) :
    (evol z 9 = y → z (edgePos + 9) = true ∧ ∀ p, p < edgePos + 9 → z p = false) ∧
    (evol z 10 = y → z (edgePos + 10) = true ∧ ∀ p, p < edgePos + 10 → z p = false) :=
  ⟨fun h9 => ancestor_edge_of_exactAt_gen exactAt_nine_oneHundredThirtyThree y z edgePos black white recur h9,
   fun h10 => ancestor_edge_of_exactAt_gen exactAt_ten_oneHundredFortyTwo y z edgePos black white recur h10⟩

/-- 8- and 9-step autonomous left-diagonal histories of driven parent bands (`parent_band_history_eight_and_nine`). -/
theorem parent_band_history_eight_and_nine :
    (∀ {w t : Nat}, 133 ≤ t → w + 8 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 8) ∧
    (∀ {w t : Nat}, 142 ≤ t → w + 9 ≤ t → ∀ (wall : Nat → Bool) (s z : Int → Bool),
      s (-2) = true → (∀ p, p < -2 → s p = false) → (∀ p, p < 0 → stepLine z p = L wall s t p) →
      ∃ v < 2 ^ w, bandK z (-1 - (t : Int)) w = rowAt w v 9) :=
  ⟨fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 9 133 t (by decide) ht exactAt_nine_oneHundredThirtyThree)
      hroom wall s z hb hw hp,
   fun {_ t} ht hroom wall s z hb hw hp =>
    parent_band_history (exactAt_zero_and_age_mono.2 10 142 t (by decide) ht exactAt_ten_oneHundredFortyTwo)
      hroom wall s z hb hw hp⟩

/-- Width-3 parent-band periodicity on every recurrent cycle from age 133 (`parent_band_width_three_on_cycle_from_133`). -/
theorem parent_band_width_three_on_cycle_from_133 {t : Nat} (ht : 133 ≤ t)
    (wall : Nat → Bool) (s z : Int → Bool) (black : s (-2) = true)
    (white : ∀ p, p < -2 → s p = false)
    (parent : ∀ p, p < 0 → stepLine z p = L wall s t p) :
    ∃ q, 0 < q ∧ rowAt 3 (bandK z (-1 - (t : Int)) 3) q = bandK z (-1 - (t : Int)) 3 :=
  parent_band_on_cycle (n := 8) (w := 3)
    (exactAt_zero_and_age_mono.2 9 133 t (by decide) ht exactAt_nine_oneHundredThirtyThree)
    (by omega) (by decide) wall s z black white parent

end Ruliology.CellularAutomata.Rule30DrivenLeftDepthTen
