module

public import Ruliology.CellularAutomata.Rule30Certificates.OrderSevenWalshDual
public import Ruliology.CellularAutomata.Rule30OrderSixWalsh

/-!
# Arbitrary-offset Walsh coboundary obstructions and exact zero-column classification

Extends `Rule30OrderSixWalsh` with four universal components using the seventeen interior dual
certificates of `Rule30Certificates.OrderSevenWalshDual`. `Rule30Prize.Problem2` remains open.

- Spectral Farkas-Parseval reduction (`no_coboundary_le_width_of_spectral_dual`): lifts a spectral
  dual witness at width `m0` to exclude nonzero-scale one-step coboundaries at every width
  `m ≤ m0`.
- Arbitrary spatial offset impossibility: algebraic edge proofs exclude all offsets outside or at
  the right edge (`no_shifted_coboundary_outside_or_right_edge`) and at the penultimate edge for
  orders `d ≥ 3` (`no_shifted_coboundary_penultimate_edge`), combining with the seventeen interior
  spectral duals of `Rule30Certificates.OrderSevenWalshDual` to rule out every spatial offset
  `s0 : Int` at width `m ≤ 2 * d - 2` for `2 ≤ d ≤ 5`
  (`no_any_offset_coboundary_le_width_up_to_order_five`).
- Exact characterization of monomial zero columns (`pairGap3_iff_zero_walsh_column`): a nonempty
  strictly increasing site list `R` in `[0, m)` yields a zero Walsh column below weight `R.length`
  if and only if `PairGap3 R` holds.
- Non-monomial binomial-cluster syzygies (`ClusterBlock`, `ClusterGap3`): separating singletons,
  adjacent pairs, and the binomial cluster `z_p z_{p+2} + z_p z_{p+1} z_{p+2}` by gaps of at least
  `3` preserves Walsh order under one Rule 30 step and induces zero columns and gauge invariance
  (`clusterGap3_step_order_preserved`, `clusterGap3_zero_walsh_column`,
  `clusterGap3_coboundary_gauge_invariance`).
-/

@[expose] public section

set_option Elab.async false
set_option autoImplicit false

namespace Ruliology.CellularAutomata.Rule30OrderSevenWalshDual

open Rule30Jen Rule30Prize Rule30Realization
open Rule30CurtisHedlundShift (stepCfg)
open Rule30FixedWalsh (spin)
open Rule30OneStepWalshBarriers
open Rule30OrderSixWalsh

/-! ## 1. Spectral Farkas-Parseval engine -/

private theorem vec_add_mid_swap {k : Nat} (a b c d : Vec k) :
    Vec.add (Vec.add a b) (Vec.add c d) = Vec.add (Vec.add a c) (Vec.add b d) := by
  induction k with
  | zero => cases a; cases b; cases c; cases d; simp only [Vec.add]; congr 1; omega
  | succ _ ih => cases a; cases b; cases c; cases d; simp only [Vec.add, ih]

private theorem fwht_add {w : Nat} (u v : Vec w) :
    Vec.fwht (Vec.add u v) = Vec.add (Vec.fwht u) (Vec.fwht v) := by
  have hsub_add : ∀ {k : Nat} (a b c d : Vec k),
      Vec.sub (Vec.add a b) (Vec.add c d) = Vec.add (Vec.sub a c) (Vec.sub b d) := by
    intro k a b c d; induction k with
    | zero => cases a; cases b; cases c; cases d; simp only [Vec.add, Vec.sub]; congr 1; omega
    | succ _ ihk => cases a; cases b; cases c; cases d; simp only [Vec.add, Vec.sub, ihk]
  induction w with
  | zero => cases u; cases v; rfl
  | succ w ih =>
    cases u with | node ul ur =>
    cases v with | node vl vr =>
    simp only [Vec.add, Vec.fwht, ih]
    exact congr (congrArg Vec.node (vec_add_mid_swap ..)) (hsub_add ..)

private theorem fwht_sub {w : Nat} (u v : Vec w) :
    Vec.fwht (Vec.sub u v) = Vec.sub (Vec.fwht u) (Vec.fwht v) := by
  have h1 : ∀ {k : Nat} (a b c d : Vec k),
      Vec.add (Vec.sub a b) (Vec.sub c d) = Vec.sub (Vec.add a c) (Vec.add b d) := by
    intro k a b c d; induction k with
    | zero => cases a; cases b; cases c; cases d; simp only [Vec.add, Vec.sub]; congr 1; omega
    | succ _ ihk => cases a; cases b; cases c; cases d; simp only [Vec.add, Vec.sub, ihk]
  have h2 : ∀ {k : Nat} (a b c d : Vec k),
      Vec.sub (Vec.sub a b) (Vec.sub c d) = Vec.sub (Vec.sub a c) (Vec.sub b d) := by
    intro k a b c d; induction k with
    | zero => cases a; cases b; cases c; cases d; simp only [Vec.sub]; congr 1; omega
    | succ _ ihk => cases a; cases b; cases c; cases d; simp only [Vec.sub, ihk]
  induction w with
  | zero => cases u; cases v; rfl
  | succ w ih =>
    cases u with | node ul ur =>
    cases v with | node vl vr =>
    simp only [Vec.sub, Vec.fwht, ih]
    exact congr (congrArg Vec.node (h1 ..)) (h2 ..)

private theorem fwht_involutive {w : Nat} (v : Vec w) :
    Vec.fwht (Vec.fwht v) = vecScale ((2 : Int) ^ w) v := by
  induction w with
  | zero => cases v; simp [Vec.fwht, vecScale]
  | succ w ih =>
    cases v with | node l r =>
    simp only [Vec.fwht, fwht_add, fwht_sub, ih, vecScale]
    have h1 : ∀ {k : Nat} (a b : Vec k),
        Vec.add (Vec.add a b) (Vec.sub a b) = vecScale 2 a := by
      intro k a b; induction k with
      | zero => cases a; cases b; simp only [Vec.add, Vec.sub, vecScale]; congr 1; omega
      | succ _ ihk => cases a; cases b; simp only [Vec.add, Vec.sub, vecScale, ihk]
    have h2 : ∀ {k : Nat} (a b : Vec k),
        Vec.sub (Vec.add a b) (Vec.sub a b) = vecScale 2 b := by
      intro k a b; induction k with
      | zero => cases a; cases b; simp only [Vec.add, Vec.sub, vecScale]; congr 1; omega
      | succ _ ihk => cases a; cases b; simp only [Vec.add, Vec.sub, vecScale, ihk]
    have hsc : ∀ {k : Nat} (x y : Int) (u : Vec k),
        vecScale x (vecScale y u) = vecScale (x * y) u := by
      intro k x y u; induction k with
      | zero => cases u; simp only [vecScale]; congr 1; grind
      | succ _ ihk => cases u; simp only [vecScale, ihk]
    rw [h1, h2, hsc, hsc]
    congr 1 <;> (rw [Int.pow_succ]; congr 1; grind)

private theorem allHighZero_vecScale (d : Nat) {w : Nat} (k : Int) (v : Vec w)
    (hv : allHighZero d v = true) : allHighZero d (vecScale k v) = true := by
  induction d generalizing w with
  | zero =>
    induction w with
    | zero => cases v; simp only [allHighZero, beq_iff_eq] at hv; simp [allHighZero, vecScale, hv]
    | succ _ ihw =>
      cases v; simp only [allHighZero, Bool.and_eq_true, vecScale] at hv ⊢
      exact ⟨ihw _ hv.1, ihw _ hv.2⟩
  | succ d ihd =>
    induction w with
    | zero => cases v; rfl
    | succ w ihw =>
      cases v; simp only [allHighZero, Bool.and_eq_true, vecScale] at hv ⊢
      exact ⟨ihw _ hv.1, ihd _ hv.2⟩

private theorem allHighZero_fwht_fwht {w d : Nat} (spec : Vec w)
    (h : allHighZero d spec = true) : allHighZero d (Vec.fwht (Vec.fwht spec)) = true := by
  rw [fwht_involutive]
  exact allHighZero_vecScale d _ spec h

private theorem treeDot_fwht_symm {w : Nat} (u v : Vec w) :
    treeDot (Vec.fwht u) v = treeDot u (Vec.fwht v) := by
  induction w with
  | zero => cases u; cases v; simp [Vec.fwht, treeDot]
  | succ w ih =>
    cases u with | node ul ur =>
    cases v with | node vl vr =>
    simp only [Vec.fwht, treeDot, treeDot_add_left, treeDot_sub_left,
      treeDot_add_right, treeDot_sub_right, ih]
    grind

private theorem treeDot_spinIdxVec_scale {w idx0 : Nat} (S : Int) (u : Vec w) :
    treeDot u (spinIdxVec S w idx0) = S * treeDot u (spinIdxVec 1 w idx0) := by
  induction w generalizing idx0 with
  | zero => cases u; simp [spinIdxVec, treeDot]; grind
  | succ w ih =>
    cases u with | node l r =>
    cases idx0 with
    | zero =>
      have hc : ∀ {k : Nat} (x : Vec k) (c : Int),
          treeDot x (constVec k (S * c)) = S * treeDot x (constVec k c) := by
        intro k x c; induction k with
        | zero => cases x; simp only [constVec, treeDot]; grind
        | succ _ ihk => cases x; simp only [constVec, treeDot, ihk]; grind
      simp only [spinIdxVec, treeDot, show -S = S * (-1) by omega]
      rw [show constVec w S = constVec w (S * 1) by simp, hc l 1, hc r (-1)]
      grind
    | succ idx =>
      simp only [spinIdxVec, padLeft, treeDot, ih]
      grind

private def zeroUnitVec : (w : Nat) → Vec w
  | 0 => .leaf 1
  | w + 1 => .node (zeroUnitVec w) (constVec w 0)

private def unitVec : (w : Nat) → Nat → Vec w
  | 0, _ => .leaf 1
  | w + 1, 0 => .node (constVec w 0) (zeroUnitVec w)
  | w + 1, idx + 1 => .node (unitVec w idx) (constVec w 0)

private theorem treeDot_zeroUnitVec {w : Nat} (u : Vec w) :
    treeDot u (zeroUnitVec w) = zeroMaskLeaf u := by
  induction w with
  | zero => cases u; simp [zeroUnitVec, zeroMaskLeaf, treeDot]
  | succ w ih =>
    cases u with | node l r =>
    have hz : treeDot r (constVec w 0) = 0 := by
      clear l ih; induction w with
      | zero => cases r; simp [constVec, treeDot]
      | succ _ ihk => cases r; simp [constVec, treeDot, ihk]
    simp only [zeroUnitVec, zeroMaskLeaf, treeDot, ih, hz, Int.add_zero]

private theorem treeDot_unitVec {w idx0 : Nat} (u : Vec w) :
    treeDot u (unitVec w idx0) = unitMaskLeaf u idx0 := by
  have hz_all : ∀ {k : Nat} (v : Vec k), treeDot v (constVec k 0) = 0 := by
    intro k v; induction k with
    | zero => cases v; simp [constVec, treeDot]
    | succ _ ihk => cases v; simp [constVec, treeDot, ihk]
  induction w generalizing idx0 with
  | zero => cases u; simp [unitVec, unitMaskLeaf, treeDot]
  | succ w ih =>
    cases u
    cases idx0 with
    | zero => simp [unitVec, unitMaskLeaf, treeDot, hz_all, treeDot_zeroUnitVec]
    | succ idx => simp [unitVec, unitMaskLeaf, treeDot, hz_all, ih]

private theorem fwht_constVec (w : Nat) (c : Int) :
    Vec.fwht (constVec w c) = vecScale ((2 : Int) ^ w * c) (zeroUnitVec w) := by
  have hsc_add : ∀ {k : Nat} (x : Int) (u : Vec k),
      Vec.add (vecScale x u) (vecScale x u) = vecScale (2 * x) u := by
    intro k x u; induction k with
    | zero => cases u; simp only [Vec.add, vecScale]; congr 1; grind
    | succ _ ihk => cases u; simp only [Vec.add, vecScale, ihk]
  have hsub_self : ∀ {k : Nat} (u : Vec k), Vec.sub u u = constVec k 0 := by
    intro k u; induction k with
    | zero => cases u; simp only [Vec.sub, constVec]; congr 1; omega
    | succ _ ihk => cases u; simp only [Vec.sub, constVec, ihk]
  have hsc_zero : ∀ {k : Nat} (x : Int), vecScale x (constVec k 0) = constVec k 0 := by
    intro k x; induction k with
    | zero => simp [vecScale, constVec]
    | succ _ ihk => simp [vecScale, constVec, ihk]
  induction w with
  | zero => simp [constVec, Vec.fwht, vecScale, zeroUnitVec]
  | succ w ih =>
    simp only [constVec, Vec.fwht, ih, hsc_add, hsub_self, zeroUnitVec, vecScale, hsc_zero]
    congr 1
    rw [Int.pow_succ]; congr 1; grind

private theorem fwht_spinIdxVec (w idx0 : Nat) (hidx : idx0 < w) :
    Vec.fwht (spinIdxVec 1 w idx0) = vecScale ((2 : Int) ^ w) (unitVec w idx0) := by
  have hadd_neg : ∀ {k : Nat} (u : Vec k),
      Vec.add u (vecScale (-1) u) = constVec k 0 := by
    intro k u; induction k with
    | zero => cases u; simp only [Vec.add, vecScale, constVec]; congr 1; grind
    | succ _ ihk => cases u; simp only [Vec.add, vecScale, constVec, ihk]
  have hsub_neg : ∀ {k : Nat} (u : Vec k),
      Vec.sub u (vecScale (-1) u) = vecScale 2 u := by
    intro k u; induction k with
    | zero => cases u; simp only [Vec.sub, vecScale]; congr 1; grind
    | succ _ ihk => cases u; simp only [Vec.sub, vecScale, ihk]
  have hsc_sc : ∀ {k : Nat} (x y : Int) (u : Vec k),
      vecScale x (vecScale y u) = vecScale (x * y) u := by
    intro k x y u; induction k with
    | zero => cases u; simp only [vecScale]; congr 1; grind
    | succ _ ihk => cases u; simp only [vecScale, ihk]
  have hsc_zero : ∀ {k : Nat} (x : Int), vecScale x (constVec k 0) = constVec k 0 := by
    intro k x; induction k with
    | zero => simp [vecScale, constVec]
    | succ _ ihk => simp [vecScale, constVec, ihk]
  have hsc_add : ∀ {k : Nat} (x : Int) (u : Vec k),
      Vec.add (vecScale x u) (vecScale x u) = vecScale (2 * x) u := by
    intro k x u; induction k with
    | zero => cases u; simp only [Vec.add, vecScale]; congr 1; grind
    | succ _ ihk => cases u; simp only [Vec.add, vecScale, ihk]
  have hsub_self : ∀ {k : Nat} (u : Vec k), Vec.sub u u = constVec k 0 := by
    intro k u; induction k with
    | zero => cases u; simp only [Vec.sub, constVec]; congr 1; omega
    | succ _ ihk => cases u; simp only [Vec.sub, constVec, ihk]
  induction w generalizing idx0 with
  | zero => omega
  | succ w ih =>
    cases idx0 with
    | zero =>
      simp only [spinIdxVec, Vec.fwht, fwht_constVec, Int.mul_one, Int.mul_neg]
      rw [show (-(2 : Int) ^ w) = (-1) * (2 : Int) ^ w by grind, ← hsc_sc,
          hadd_neg, hsub_neg, hsc_sc, unitVec, vecScale, hsc_zero]
      congr 1; rw [Int.pow_succ]; congr 1; grind
    | succ idx =>
      simp only [spinIdxVec, padLeft, Vec.fwht, ih idx (by omega),
        hsc_add, hsub_self, unitVec, vecScale, hsc_zero]
      congr 1; rw [Int.pow_succ]; congr 1; grind

private theorem treeDot_vecScale_right {w : Nat} (k : Int) (u v : Vec w) :
    treeDot u (vecScale k v) = k * treeDot u v := by
  induction w with
  | zero => cases u; cases v; simp only [vecScale, treeDot]; grind
  | succ w ih => cases u; cases v; simp only [vecScale, treeDot, ih]; grind

private theorem treeDot_fwht_spinIdxVec {w idx0 : Nat} (hidx : idx0 < w) (u : Vec w) :
    treeDot (Vec.fwht u) (spinIdxVec 1 w idx0) = (2 : Int) ^ w * unitMaskLeaf u idx0 := by
  rw [treeDot_fwht_symm, fwht_spinIdxVec w idx0 hidx, treeDot_vecScale_right, treeDot_unitVec]

private theorem spinIdxVec_padRight (S : Int) {w idx0 : Nat} (hidx : idx0 < w) :
    padRight (spinIdxVec S w idx0) = spinIdxVec S (w + 1) idx0 := by
  induction w generalizing idx0 with
  | zero => omega
  | succ w ih =>
    cases idx0 with
    | zero =>
      have hc : ∀ (k : Nat) (c : Int), padRight (constVec k c) = constVec (k + 1) c := by
        intro k c; induction k with
        | zero => rfl
        | succ _ ihk => simp [padRight, constVec, ihk]
      simp [spinIdxVec, padRight, hc]
    | succ idx =>
      simp only [spinIdxVec, padLeft, padRight, ih (Nat.lt_of_succ_lt_succ hidx)]

/-- One-step coboundary observable with single-site spin placed at index `idx0` inside `[-1, m]`. -/
def shiftedCoboundaryVec (S : Int) (idx0 : Nat) {m : Nat} (psi : Vec m) : Vec (m + 2) :=
  Vec.sub (Vec.add (spinIdxVec S (m + 2) idx0) (pullStep psi)) (padLeft (padRight psi))

private theorem eval_spinIdxVec (S : Int) {w idx0 : Nat} (hidx : idx0 < w) (row : Int → Bool) (off : Int) :
    Vec.eval (spinIdxVec S w idx0) row off = S * spin (row (off + (idx0 : Int))) := by
  induction w generalizing idx0 off with
  | zero => omega
  | succ w ih =>
    cases idx0 with
    | zero =>
      simp only [spinIdxVec, Vec.eval, spin, Int.natCast_zero, Int.add_zero]
      cases row off <;> simp [eval_constVec]
    | succ idx =>
      simp only [spinIdxVec, padLeft, Vec.eval]
      cases row off <;> (
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (Nat.lt_of_succ_lt_succ hidx) (off + 1)]
        rw [show off + 1 + (idx : Int) = off + ((idx + 1 : Nat) : Int) by omega])

private theorem shiftedCoboundaryVec_one {m : Nat} (S : Int) (psi : Vec m) :
    shiftedCoboundaryVec S 1 psi = coboundaryVec S psi := by
  simp [shiftedCoboundaryVec, coboundaryVec, spinIdxVec, spin0Vec, padLeft]

private theorem shiftedCoboundaryVec_padRight {m idx0 : Nat} (S : Int) (hidx : idx0 < m + 2)
    (psi : Vec m) :
    shiftedCoboundaryVec S idx0 (padRight psi) = padRight (shiftedCoboundaryVec S idx0 psi) := by
  rw [shiftedCoboundaryVec, shiftedCoboundaryVec, pullStep_padRight, ← spinIdxVec_padRight S hidx]
  rw [show padLeft (padRight (padRight psi)) = padRight (padLeft (padRight psi)) from rfl]
  rw [add_padRight, sub_padRight]

private theorem allLowZero_shifted_iterPadRight {m idx0 d : Nat} (k : Nat) (S : Int)
    (hidx : idx0 < m + 2) (psi : Vec m)
    (h : allLowZero d (Vec.fwht (shiftedCoboundaryVec S idx0 psi)) = true) :
    allLowZero d (Vec.fwht (shiftedCoboundaryVec S idx0 (iterPadRight k psi))) = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change allLowZero d (Vec.fwht (shiftedCoboundaryVec S idx0 (padRight (iterPadRight k psi)))) = true
    rw [shiftedCoboundaryVec_padRight S (by omega), fwht_padRight]
    exact allLowZero_padRight2 d _ ih

/-- Spectral Farkas-Parseval impossibility criterion with width monotonicity: a spectral-space
dual witness at width `m` whose high-weight entries (`≥ d`) vanish, whose FWHT lies in the
kernel of `adjPullStep - adjPad`, and whose unit-mask entry at `idx0` is nonzero rules out
order-`d` one-step coboundaries at every width `m' ≤ m` containing `idx0`. -/
theorem no_coboundary_le_width_of_spectral_dual {m m' d idx0 : Nat} (hle : m' ≤ m)
    (hidx : idx0 < m' + 2) (specDual : Vec (m + 2))
    (hhigh : allHighZero d specDual = true)
    (hadj : adjPullStep (Vec.fwht specDual) = adjPad (Vec.fwht specDual))
    (hunit : unitMaskLeaf specDual idx0 ≠ 0)
    (S : Int) (hS : S ≠ 0) (psi : Vec m') :
    ∃ mask : Int → Bool, maskWeight (m' + 2) mask (-1) < d ∧
      walshInner (shiftedCoboundaryVec S idx0 psi) mask (-1) ≠ 0 := by
  apply Classical.byContradiction
  intro hnone
  have hvan' : ∀ mask : Int → Bool, maskWeight (m' + 2) mask (-1) < d →
      walshInner (shiftedCoboundaryVec S idx0 psi) mask (-1) = 0 := fun mask hw =>
    Classical.byContradiction (fun hne => hnone ⟨mask, hw, hne⟩)
  have hall' : allLowZero d (Vec.fwht (shiftedCoboundaryVec S idx0 psi)) = true :=
    allLowZero_of_eval_zero d _ (-1) (fun mask hw => by
      rw [eval_fwht_eq_walshInner]; exact hvan' mask hw)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hall := allLowZero_shifted_iterPadRight k S hidx psi hall'
  have hzero_fw := treeDot_eq_zero_of_high_low d (Vec.fwht (Vec.fwht specDual))
    (Vec.fwht (shiftedCoboundaryVec S idx0 (iterPadRight k psi)))
    (allHighZero_fwht_fwht specDual hhigh) hall
  rw [treeDot_fwht] at hzero_fw
  have hzero : treeDot (Vec.fwht specDual) (shiftedCoboundaryVec S idx0 (iterPadRight k psi)) = 0 := by
    have hp : (0 : Int) < (2 : Int) ^ (m' + k + 2) := Int.pow_pos (by decide)
    rcases Int.mul_eq_zero.mp hzero_fw with h1 | h2
    · omega
    · exact h2
  rw [shiftedCoboundaryVec, treeDot_sub_right, treeDot_add_right,
      treeDot_spinIdxVec_scale, treeDot_pullStep, treeDot_pad, hadj] at hzero
  have hSdot : S * treeDot (Vec.fwht specDual) (spinIdxVec 1 (m' + k + 2) idx0) = 0 := by omega
  rcases Int.mul_eq_zero.mp hSdot with hS0 | hd0
  · exact hS hS0
  · rw [treeDot_fwht_spinIdxVec (by omega) specDual] at hd0
    have hp : (0 : Int) < (2 : Int) ^ (m' + k + 2) := Int.pow_pos (by decide)
    rcases Int.mul_eq_zero.mp hd0 with h1 | h2
    · omega
    · exact hunit h2

/-! ## 2. Arbitrary spatial offset impossibility -/

/-- One-step coboundary observable `S * spin (row 0) + psi (stepCfg row) - psi row` with potential
`psi` placed on `[s0, s0 + m - 1]`. -/
def shiftedCoboundary (S : Int) (s0 : Int) {m : Nat} (psi : Vec m) (row : Int → Bool) : Int :=
  S * spin (row 0) + Vec.eval psi (stepCfg row) s0 - Vec.eval psi row s0

/-- Left endpoint of the support window containing `{0}` and `[s0 - 1, s0 + m]`. -/
def obsLo (s0 : Int) : Int := min 0 (s0 - 1)

/-- Width of the support window containing `{0}` and `[s0 - 1, s0 + m]`. -/
def obsWidth (s0 : Int) (m : Nat) : Nat :=
  (max 1 (s0 + (m : Int) + 1) - min 0 (s0 - 1)).toNat

/-- Unnormalized Walsh-Fourier sum of `f` against `mask` over the window `[off, off + w)`. -/
def walshObsSum (f : (Int → Bool) → Int) (mask : Int → Bool) : Nat → Int → Int
  | 0, _ => f (fun _ => false)
  | k + 1, off =>
    walshObsSum (fun r => f (fun p => if p = off then false else r p)) mask k (off + 1) +
      (if mask off then -1 else 1) *
        walshObsSum (fun r => f (fun p => if p = off then true else r p)) mask k (off + 1)

private theorem walshObsSum_congr (f1 f2 : (Int → Bool) → Int) (mask : Int → Bool) (w : Nat)
    (off : Int) (h : ∀ r, f1 r = f2 r) :
    walshObsSum f1 mask w off = walshObsSum f2 mask w off := by
  induction w generalizing off f1 f2 with
  | zero => exact h _
  | succ w ih =>
    simp only [walshObsSum]
    rw [ih _ _ (off + 1) (fun _ => h _), ih _ _ (off + 1) (fun _ => h _)]

private theorem walshInner_eq_walshObsSum {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner v mask off = walshObsSum (fun r => Vec.eval v r off) mask w off := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih =>
    cases v with | node l r =>
    simp only [walshInner, walshObsSum]
    congr 1
    · rw [ih l (off + 1)]
      exact walshObsSum_congr _ _ mask w (off + 1) (fun row => by
        simp only [Vec.eval, ↓reduceIte, Bool.false_eq_true]
        exact eval_congr l row _ (off + 1) (fun p h1 _ => by simp; omega))
    · congr 1
      rw [ih r (off + 1)]
      exact walshObsSum_congr _ _ mask w (off + 1) (fun row => by
        simp only [Vec.eval, ↓reduceIte]
        exact eval_congr r row _ (off + 1) (fun p h1 _ => by simp; omega))

private theorem walshObsSum_add (f g : (Int → Bool) → Int) (mask : Int → Bool) (w : Nat)
    (off : Int) :
    walshObsSum (fun r => f r + g r) mask w off =
      walshObsSum f mask w off + walshObsSum g mask w off := by
  induction w generalizing off f g with
  | zero => rfl
  | succ w ih => simp only [walshObsSum, ih]; cases mask off <;> grind

private theorem walshObsSum_sub (f g : (Int → Bool) → Int) (mask : Int → Bool) (w : Nat)
    (off : Int) :
    walshObsSum (fun r => f r - g r) mask w off =
      walshObsSum f mask w off - walshObsSum g mask w off := by
  induction w generalizing off f g with
  | zero => rfl
  | succ w ih => simp only [walshObsSum, ih]; cases mask off <;> grind

private theorem walshObsSum_const_mul (c : Int) (f : (Int → Bool) → Int) (mask : Int → Bool)
    (w : Nat) (off : Int) :
    walshObsSum (fun r => c * f r) mask w off = c * walshObsSum f mask w off := by
  induction w generalizing off f with
  | zero => rfl
  | succ w ih => simp only [walshObsSum, ih]; cases mask off <;> grind

private theorem walshObsSum_flip_zero (f : (Int → Bool) → Int) (q : Int) (mask : Int → Bool)
    (w : Nat) (off : Int) (hq : off ≤ q ∧ q < off + w) (hm : mask q = true)
    (hinv : ∀ (r : Int → Bool), f (fun p => if p = q then false else r p) =
                                f (fun p => if p = q then true else r p)) :
    walshObsSum f mask w off = 0 := by
  induction w generalizing f off with
  | zero => omega
  | succ w ih =>
    simp only [walshObsSum]
    by_cases h : off = q
    · subst h
      rw [hm]; simp only [↓reduceIte]
      have heq := walshObsSum_congr
        (fun (r : Int → Bool) => f (fun p => if p = off then false else r p))
        (fun (r : Int → Bool) => f (fun p => if p = off then true else r p))
        mask w (off + 1) hinv
      omega
    · have hbranch : ∀ b : Bool,
          walshObsSum (fun (r : Int → Bool) => f (fun p => if p = off then b else r p)) mask w (off + 1) = 0 := by
        intro b
        exact ih (fun (r : Int → Bool) => f (fun p => if p = off then b else r p)) (off + 1) (by omega)
          (fun (r : Int → Bool) => by
            have hswap : ∀ c : Bool,
                (fun p => if p = off then b else if p = q then c else r p) =
                (fun p => if p = q then c else if p = off then b else r p) := by
              intro c; funext p; by_cases hp1 : p = off
              · subst hp1; simp [h]
              · simp [hp1]
            rw [hswap false, hswap true]
            exact hinv _)
      rw [hbranch false, hbranch true]
      cases mask off <;> simp

private theorem walshObsSum_spin_unit (q : Int) (mask : Int → Bool) (w : Nat) (off : Int)
    (hq : off ≤ q ∧ q < off + w) (hm : ∀ p, off ≤ p → p < off + w → mask p = decide (p = q)) :
    walshObsSum (fun r => spin (r q)) mask w off = (2 : Int) ^ w := by
  induction w generalizing off with
  | zero => omega
  | succ w ih =>
    simp only [walshObsSum]
    by_cases h : off = q
    · subst h
      have hmo : mask off = true := by rw [hm off (by omega) (by omega)]; simp
      have hrest_f : ∀ (k : Nat) (o : Int) (c : Int),
          (∀ p, o ≤ p → p < o + k → mask p = false) →
          walshObsSum (fun _ => c) mask k o = (2 : Int) ^ k * c := by
        intro k o c hf; induction k generalizing o with
        | zero => simp [walshObsSum]
        | succ k ihk =>
          simp only [walshObsSum, hf o (by omega) (by omega), Bool.false_eq_true, ↓reduceIte,
            ihk (o + 1) (fun p h1 h2 => hf p (by omega) (by omega)), Int.pow_succ]
          grind
      have h0 : walshObsSum (fun r => spin (if off = off then false else r off)) mask w (off + 1) =
          (2 : Int) ^ w * 1 := by
        have := hrest_f w (off + 1) 1 (fun p h1 h2 => by rw [hm p (by omega) (by omega)]; simp; omega)
        simpa [spin] using this
      have h1 : walshObsSum (fun r => spin (if off = off then true else r off)) mask w (off + 1) =
          (2 : Int) ^ w * (-1) := by
        have := hrest_f w (off + 1) (-1) (fun p h1 h2 => by rw [hm p (by omega) (by omega)]; simp; omega)
        simpa [spin] using this
      rw [hmo]; simp only [↓reduceIte, Int.pow_succ]; grind
    · have hmo : mask off = false := by rw [hm off (by omega) (by omega)]; simp [h]
      have hcf : ∀ b : Bool,
          walshObsSum (fun r => spin (if q = off then b else r q)) mask w (off + 1) = (2 : Int) ^ w := by
        intro b
        rw [walshObsSum_congr _ (fun r => spin (r q)) mask w (off + 1) (fun r => by
          rw [ite_eq_right (Ne.symm h)])]
        exact ih (off + 1) (by omega) (fun p h1 h2 => hm p (by omega) (by omega))
      rw [hmo]; simp only [Bool.false_eq_true, ↓reduceIte, hcf false, hcf true, Int.pow_succ]; grind

private theorem eval_shiftedCoboundaryVec (S : Int) (idx0 : Nat) {m : Nat} (psi : Vec m)
    (hidx : idx0 < m + 2) (row : Int → Bool) :
    Vec.eval (shiftedCoboundaryVec S idx0 psi) row (-1) =
      S * spin (row (-1 + (idx0 : Int))) + Vec.eval psi (stepCfg row) 0 - Vec.eval psi row 0 := by
  have hev := eval_coboundaryVec S psi row
  have hsub : ∀ {w : Nat} (u v : Vec w) (r : Int → Bool) (o : Int),
      Vec.eval (Vec.sub u v) r o = Vec.eval u r o - Vec.eval v r o := by
    intro w u v r o; induction w generalizing o with
    | zero => cases u; cases v; rfl
    | succ _ ih => cases u; cases v; simp only [Vec.sub, Vec.eval]; cases r o <;> exact ih ..
  have hadd : ∀ {w : Nat} (u v : Vec w) (r : Int → Bool) (o : Int),
      Vec.eval (Vec.add u v) r o = Vec.eval u r o + Vec.eval v r o := by
    intro w u v r o; induction w generalizing o with
    | zero => cases u; cases v; rfl
    | succ _ ih => cases u; cases v; simp only [Vec.add, Vec.eval]; cases r o <;> exact ih ..
  have h0 : Vec.eval (shiftedCoboundaryVec S idx0 psi) row (-1) -
      Vec.eval (coboundaryVec S psi) row (-1) =
      Vec.eval (spinIdxVec S (m + 2) idx0) row (-1) - Vec.eval (spin0Vec S m) row (-1) := by
    simp only [shiftedCoboundaryVec, coboundaryVec, hsub, hadd]; omega
  rw [hev, eval_spinIdxVec S hidx] at h0
  have hs0 : Vec.eval (spin0Vec S m) row (-1) = S * spin (row 0) := by
    have := eval_spinIdxVec S (by omega : 1 < m + 2) row (-1)
    have heq_sp : spinIdxVec S (m + 2) 1 = spin0Vec S m := by simp [spinIdxVec, spin0Vec, padLeft]
    rw [heq_sp] at this
    simpa using this
  rw [hs0] at h0
  omega

private theorem walshObsSum_translate (f : (Int → Bool) → Int) (mask : Int → Bool) (sh : Int)
    (w : Nat) (off : Int) :
    walshObsSum (fun r => f (fun p => r (p + sh))) (fun q => mask (q - sh)) w (off + sh) =
      walshObsSum f mask w off := by
  induction w generalizing f off with
  | zero => rfl
  | succ w ih =>
    simp only [walshObsSum, show off + sh - sh = off by omega, show off + sh + 1 = (off + 1) + sh by omega]
    have hbr : ∀ b : Bool,
        (fun (r : Int → Bool) => f (fun p => if p + sh = off + sh then b else r (p + sh))) =
        (fun (r : Int → Bool) => (fun (r' : Int → Bool) => f (fun p => if p = off then b else r' p)) (fun p => r (p + sh))) := by
      intro b; funext r; congr 1; funext p
      by_cases hp : p = off
      · subst hp; simp
      · have hne : p + sh ≠ off + sh := by omega
        simp [hp, hne]
    rw [hbr false, hbr true,
        ih (fun (r' : Int → Bool) => f (fun p => if p = off then false else r' p)) (off + 1),
        ih (fun (r' : Int → Bool) => f (fun p => if p = off then true else r' p)) (off + 1)]

private theorem maskWeight_translate (mask : Int → Bool) (sh : Int) (w : Nat) (off : Int) :
    maskWeight w (fun q => mask (q - sh)) (off + sh) = maskWeight w mask off := by
  induction w generalizing off with
  | zero => rfl
  | succ w ih =>
    simp only [maskWeight, show off + sh - sh = off by omega,
      show off + sh + 1 = (off + 1) + sh by omega, ih (off + 1)]

private theorem eval_psi_shift {m : Nat} (psi : Vec m) (r : Int → Bool) (sh off : Int) :
    Vec.eval psi (fun p => r (p + sh)) off = Vec.eval psi r (off + sh) := by
  induction m generalizing off with
  | zero => cases psi; rfl
  | succ _ ih =>
    cases psi; simp only [Vec.eval]
    cases r (off + sh) <;> simpa [show off + 1 + sh = off + sh + 1 by omega] using ih _ (off + 1)

private theorem stepCfg_shift (r : Int → Bool) (sh p : Int) :
    stepCfg (fun q => r (q + sh)) p = stepCfg r (p + sh) := by
  simp only [stepCfg, show p - 1 + sh = p + sh - 1 by omega, show p + 1 + sh = p + sh + 1 by omega]

private theorem walshObsSum_shifted_eq {m idx0 : Nat} (S : Int) (s0 : Int) (psi : Vec m)
    (hidx0 : (idx0 : Int) = 1 - s0) (hidx : idx0 < m + 2) (mask : Int → Bool) :
    walshObsSum (shiftedCoboundary S s0 psi) (fun q => mask (q - s0)) (m + 2) (s0 - 1) =
      walshInner (shiftedCoboundaryVec S idx0 psi) mask (-1) := by
  have hfn : shiftedCoboundary S s0 psi =
      fun r => Vec.eval (shiftedCoboundaryVec S idx0 psi) (fun p => r (p + s0)) (-1) := by
    funext r
    rw [eval_shiftedCoboundaryVec S idx0 psi hidx, eval_psi_shift psi r s0 0]
    have hstep : Vec.eval psi (stepCfg (fun p => r (p + s0))) 0 = Vec.eval psi (stepCfg r) s0 := by
      have hsc : stepCfg (fun p => r (p + s0)) = fun p => stepCfg r (p + s0) :=
        funext (stepCfg_shift r s0)
      rw [hsc, eval_psi_shift]; simp
    rw [hstep]
    simp only [shiftedCoboundary, show (0 : Int) + s0 = s0 by omega,
      show -1 + (idx0 : Int) + s0 = 0 by omega]
  rw [hfn, walshInner_eq_walshObsSum]
  have hso : s0 - 1 = (-1 : Int) + s0 := by omega
  rw [hso]
  exact walshObsSum_translate (fun r => Vec.eval (shiftedCoboundaryVec S idx0 psi) r (-1))
    mask s0 (m + 2) (-1)

private theorem walshInner_pullStep_rightmost_zero :
    (m : Nat) → (psi : Vec (m + 1)) →
    walshInner (pullStep psi) (fun p => decide (p = ((m + 1 : Nat) : Int))) (-1) = 0 := by
  intro m psi
  have hsum : ∀ (k : Nat) (v : Vec (k + 1)) (off : Int),
      walshInner (pullStepAux v false false) (fun p => decide (p = off + (k : Int))) off +
      walshInner (pullStepAux v false true) (fun p => decide (p = off + (k : Int))) off +
      walshInner (pullStepAux v true false) (fun p => decide (p = off + (k : Int))) off +
      walshInner (pullStepAux v true true) (fun p => decide (p = off + (k : Int))) off = 0 := by
    intro k v off
    induction k generalizing off with
    | zero =>
      cases v with | node l r =>
      cases l with | leaf x =>
      cases r with | leaf y =>
      simp [pullStepAux, rule, walshInner]
      omega
    | succ k ih =>
      cases v with | node l r =>
      have hne : ¬ (off = off + ((k : Int) + 1)) := by omega
      have hfn : (fun p : Int => decide (p = off + ((k : Int) + 1))) =
          (fun p : Int => decide (p = (off + 1) + (k : Int))) := by
        have heq : off + ((k : Int) + 1) = (off + 1) + (k : Int) := by omega
        rw [heq]
      simp [pullStepAux, walshInner, rule, hne]
      rw [hfn]
      have hl := ih l (off + 1)
      have hr := ih r (off + 1)
      omega
  have h0 : ¬ ((-1 : Int) = ((m + 1 : Nat) : Int)) := by omega
  have h1 : ¬ ((0 : Int) = ((m + 1 : Nat) : Int)) := by omega
  simp only [pullStep, walshInner, h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte,
    Int.one_mul, show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega]
  have hs := hsum m psi 1
  rw [show (1 : Int) + (m : Int) = ((m + 1 : Nat) : Int) by omega] at hs
  omega

private theorem walshInner_padRight_true {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask (off + w) = true) :
    walshInner (padRight v) mask off = 0 := by
  induction w generalizing off with
  | zero =>
    cases v with | leaf x =>
    simp only [padRight, walshInner]
    have h0 : mask off = true := by simpa using h
    rw [h0]; simp; omega
  | succ w ih =>
    cases v; simp only [padRight, walshInner]
    have h' : mask (off + 1 + w) = true := by
      have : off + 1 + w = off + (w + 1) := by omega
      rwa [this]
    rw [ih _ (off + 1) h', ih _ (off + 1) h']
    cases mask off <;> simp

private theorem maskWeight_unit_zero (q off : Int) (w : Nat) (hq : off ≤ q ∧ q < off + w) :
    maskWeight w (fun p => decide (p = q)) off = 1 := by
  induction w generalizing off with
  | zero => omega
  | succ w ih =>
    simp only [maskWeight]
    by_cases h : off = q
    · subst h
      have hz : ∀ (k : Nat) (o : Int), off < o → maskWeight k (fun p => decide (p = off)) o = 0 := by
        intro k o ho; induction k generalizing o with
        | zero => rfl
        | succ k ihk =>
          simp only [maskWeight, show ¬ (o = off) by omega, decide_false, Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add, ihk (o + 1) (by omega)]
      simp [hz w (off + 1) (by omega)]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (off + 1) (by omega)

/-- For every width `m`, nonzero scale `S`, potential `psi : Vec m`, and offset `s0` satisfying
`2 ≤ s0` or `s0 ≤ -m`, the weight-1 Walsh coefficient at site `0` of `shiftedCoboundary S s0 psi`
is nonzero. -/
theorem no_shifted_coboundary_outside_or_right_edge (m : Nat) (s0 : Int)
    (hs : 2 ≤ s0 ∨ s0 ≤ -(m : Int)) (S : Int) (hS : S ≠ 0) (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (obsWidth s0 m) mask (obsLo s0) = 1 ∧
      walshObsSum (shiftedCoboundary S s0 psi) mask (obsWidth s0 m) (obsLo s0) ≠ 0 := by
  let mask0 : Int → Bool := fun p => decide (p = 0)
  refine ⟨mask0, maskWeight_unit_zero 0 (obsLo s0) (obsWidth s0 m) (by
    unfold obsLo obsWidth; omega), ?_⟩
  by_cases hright : s0 = -(m : Int)
  · subst hright
    cases m with
    | zero =>
      cases psi with | leaf c =>
      have hfn : shiftedCoboundary S 0 (.leaf c) = fun r => S * spin (r 0) := by
        funext r; simp [shiftedCoboundary, Vec.eval]
      rw [Int.natCast_zero, Int.neg_zero, hfn, walshObsSum_const_mul,
          walshObsSum_spin_unit 0 mask0 (obsWidth 0 0) (obsLo 0)
            (by unfold obsLo obsWidth; omega) (fun _ _ _ => rfl)]
      have hp : (0 : Int) < (2 : Int) ^ obsWidth 0 0 := Int.pow_pos (by decide)
      intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2; exact hS h1; omega
    | succ m' =>
      have hlo : obsLo (-((m' + 1 : Nat) : Int)) = -((m' + 1 : Nat) : Int) - 1 := by
        unfold obsLo; omega
      have hwd : obsWidth (-((m' + 1 : Nat) : Int)) (m' + 1) = m' + 3 := by
        unfold obsWidth; omega
      rw [hlo, hwd]
      have hshift_eq : walshObsSum (shiftedCoboundary S (-((m' + 1 : Nat) : Int)) psi) mask0
          (m' + 3) (-((m' + 1 : Nat) : Int) - 1) =
          walshInner (shiftedCoboundaryVec S (m' + 2) psi)
            (fun p => decide (p = ((m' + 1 : Nat) : Int))) (-1) := by
        have hm_eq : mask0 = fun q => decide (q - (-((m' + 1 : Nat) : Int)) = ((m' + 1 : Nat) : Int)) := by
          funext q; simp only [mask0]
          by_cases hq : q = 0
          · have hq2 : q - (-((m' + 1 : Nat) : Int)) = ((m' + 1 : Nat) : Int) := by omega
            rw [decide_eq_true hq, decide_eq_true hq2]
          · have hq2 : q - (-((m' + 1 : Nat) : Int)) ≠ ((m' + 1 : Nat) : Int) := by omega
            rw [decide_eq_false hq, decide_eq_false hq2]
        rw [hm_eq]
        exact walshObsSum_shifted_eq (idx0 := m' + 2) S (-((m' + 1 : Nat) : Int)) psi (by omega) (by omega)
          (fun p => decide (p = ((m' + 1 : Nat) : Int)))
      rw [hshift_eq, shiftedCoboundaryVec, walshInner_sub, walshInner_add,
          walshInner_pullStep_rightmost_zero m' psi, Int.add_zero]
      have hpad0 : walshInner (padLeft (padRight psi))
          (fun p => decide (p = ((m' + 1 : Nat) : Int))) (-1) = 0 := by
        simp only [padLeft, walshInner, show ¬ ((-1 : Int) = ((m' + 1 : Nat) : Int)) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte, Int.one_mul, show (-1 : Int) + 1 = 0 by omega]
        rw [walshInner_padRight_true psi _ 0 (by simp)]
        omega
      rw [hpad0, Int.sub_zero, walshInner_eq_walshObsSum]
      have hsp_eq : (fun r => Vec.eval (spinIdxVec S (m' + 3) (m' + 2)) r (-1)) =
          (fun r => S * spin (r ((m' + 1 : Nat) : Int))) := by
        funext r; rw [eval_spinIdxVec S (by omega)]; rw [show (-1 : Int) + ((m' + 2 : Nat) : Int) = ((m' + 1 : Nat) : Int) by omega]
      rw [hsp_eq, walshObsSum_const_mul,
          walshObsSum_spin_unit ((m' + 1 : Nat) : Int) _ (m' + 3) (-1) (by omega) (fun _ _ _ => rfl)]
      have hp : (0 : Int) < (2 : Int) ^ (m' + 3) := Int.pow_pos (by decide)
      intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2; exact hS h1; omega
  · have hout : 2 ≤ s0 ∨ s0 + (m : Int) + 1 ≤ 0 := by omega
    have hdiff_inv : ∀ r : Int → Bool,
        Vec.eval psi (stepCfg (fun p => if p = 0 then false else r p)) s0 -
          Vec.eval psi (fun p => if p = 0 then false else r p) s0 =
        Vec.eval psi (stepCfg (fun p => if p = 0 then true else r p)) s0 -
          Vec.eval psi (fun p => if p = 0 then true else r p) s0 := by
      intro r
      have hev_p := eval_congr psi
        (fun p => if p = 0 then false else r p) (fun p => if p = 0 then true else r p) s0
        (fun p h1 h2 => by
          have hp0 : p ≠ 0 := by omega
          simp [hp0])
      have hev_s := eval_congr psi
        (stepCfg (fun p => if p = 0 then false else r p))
        (stepCfg (fun p => if p = 0 then true else r p)) s0
        (fun p h1 h2 => by
          simp only [stepCfg]
          have hn1 : p - 1 ≠ 0 := by omega
          have hn2 : p ≠ 0 := by omega
          have hn3 : p + 1 ≠ 0 := by omega
          simp [hn1, hn2, hn3])
      omega
    have hfn : shiftedCoboundary S s0 psi =
        fun r => S * spin (r 0) + (Vec.eval psi (stepCfg r) s0 - Vec.eval psi r s0) := by
      funext r; unfold shiftedCoboundary; omega
    rw [hfn, walshObsSum_add,
        walshObsSum_flip_zero (fun r => Vec.eval psi (stepCfg r) s0 - Vec.eval psi r s0) 0 mask0
          (obsWidth s0 m) (obsLo s0) (by unfold obsLo obsWidth; omega) rfl hdiff_inv, Int.add_zero,
        walshObsSum_const_mul, walshObsSum_spin_unit 0 mask0 (obsWidth s0 m) (obsLo s0)
          (by unfold obsLo obsWidth; omega) (fun _ _ _ => rfl)]
    have hp : (0 : Int) < (2 : Int) ^ obsWidth s0 m := Int.pow_pos (by decide)
    intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2; exact hS h1; omega

/-- At the penultimate right-edge offset `s0 = 1 - m` (`m ≥ 1`), the two masks `{0}` (weight `1`)
and `{-1, 1}` (weight `2`) satisfy a fixed nonzero linear relation, ruling out all orders `d ≥ 3`
for every width `m ≥ 1` and nonzero scale `S`. -/
theorem no_shifted_coboundary_penultimate_edge (m d : Nat) (hm : 1 ≤ m) (hd : 3 ≤ d)
    (S : Int) (hS : S ≠ 0) (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (obsWidth (1 - (m : Int)) m) mask (obsLo (1 - (m : Int))) < d ∧
      walshObsSum (shiftedCoboundary S (1 - (m : Int)) psi) mask
        (obsWidth (1 - (m : Int)) m) (obsLo (1 - (m : Int))) ≠ 0 := by
  cases m with
  | zero => omega
  | succ k =>
    let s0 : Int := 1 - ((k + 1 : Nat) : Int)
    let m1 : Int → Bool := fun p => decide (p = (k : Int))
    let m2 : Int → Bool := fun p => decide (p = (k : Int) - 1) || decide (p = ((k + 1 : Nat) : Int))
    have hlo : obsLo s0 = s0 - 1 := by unfold obsLo; omega
    have hwd : obsWidth s0 (k + 1) = k + 3 := by unfold obsWidth; omega
    have hquad_eq : ∀ (j : Nat) (u : Vec (j + 3)) (off : Int),
        (walshInner (pullStepAux u false false) (fun p => decide (p = off + (j : Int) + 1)) off +
         walshInner (pullStepAux u false true) (fun p => decide (p = off + (j : Int) + 1)) off +
         walshInner (pullStepAux u true false) (fun p => decide (p = off + (j : Int) + 1)) off +
         walshInner (pullStepAux u true true) (fun p => decide (p = off + (j : Int) + 1)) off) +
        2 * (walshInner (pullStepAux u false false)
               (fun p => decide (p = off + (j : Int)) || decide (p = off + (j : Int) + 2)) off +
             walshInner (pullStepAux u false true)
               (fun p => decide (p = off + (j : Int)) || decide (p = off + (j : Int) + 2)) off +
             walshInner (pullStepAux u true false)
               (fun p => decide (p = off + (j : Int)) || decide (p = off + (j : Int) + 2)) off +
             walshInner (pullStepAux u true true)
               (fun p => decide (p = off + (j : Int)) || decide (p = off + (j : Int) + 2)) off) =
        2 * (walshInner (padRight u) (fun p => decide (p = off + (j : Int) + 1)) (off - 1) +
             2 * walshInner (padRight u)
               (fun p => decide (p = off + (j : Int)) || decide (p = off + (j : Int) + 2)) (off - 1)) := by
      intro j; induction j with
      | zero =>
        intro u off
        cases u with | node l r =>
        cases l with | node ll lr =>
        cases r with | node rl rr =>
        cases ll with | node a0 a1 =>
        cases lr with | node a2 a3 =>
        cases rl with | node a4 a5 =>
        cases rr with | node a6 a7 =>
        cases a0; cases a1; cases a2; cases a3; cases a4; cases a5; cases a6; cases a7
        have hn1 : ¬ (off = off + 1) := by omega
        have hn2 : ¬ (off = off + 2) := by omega
        have hn3 : ¬ (off + 1 = off + 2) := by omega
        simp [pullStepAux, padRight, rule, walshInner, hn1, hn2, hn3,
          show off - 1 + 1 = off by omega,
          show off + 1 + 1 = off + 2 by omega,
          show ¬ (off - 1 = off + 1) by omega, show ¬ (off - 1 = off) by omega,
          show ¬ (off - 1 = off + 2) by omega,
          show ¬ (off + 2 = off + 1) by omega,
          show ¬ (off + 1 = off) by omega, show ¬ (off + 2 = off) by omega]
        omega
      | succ j ih =>
        intro u off
        cases u with | node l r =>
        have hbeq : ∀ (x y : Int), x = y → (fun p : Int => decide (p = x)) = (fun p : Int => decide (p = y)) :=
          fun _ _ h => by subst h; rfl
        have hf1 : (fun p : Int => decide (p = off + ((j : Int) + 1) + 1)) =
            (fun p : Int => decide (p = (off + 1) + (j : Int) + 1)) :=
          hbeq _ _ (by omega)
        have hf2 : (fun p : Int =>
              decide (p = off + ((j : Int) + 1)) || decide (p = off + ((j : Int) + 1) + 2)) =
            (fun p : Int =>
              decide (p = (off + 1) + (j : Int)) || decide (p = (off + 1) + (j : Int) + 2)) := by
          have ha : off + ((j : Int) + 1) = (off + 1) + (j : Int) := by omega
          rw [ha]
        have hne01 : ¬ (off - 1 = off + ((j : Int) + 1) + 1) := by omega
        have hne02 : ¬ (off - 1 = off + ((j : Int) + 1)) := by omega
        have hne03 : ¬ (off - 1 = off + ((j : Int) + 1) + 2) := by omega
        have hne1 : ¬ (off = off + ((j : Int) + 1) + 1) := by omega
        have hne2 : ¬ (off = off + ((j : Int) + 1)) := by omega
        have hne3 : ¬ (off = off + ((j : Int) + 1) + 2) := by omega
        simp [pullStepAux, padRight, rule, walshInner, hne01, hne02, hne03, hne1, hne2, hne3,
          show off - 1 + 1 = off by omega]
        rw [hf1, hf2]
        have hl := ih l (off + 1)
        have hr := ih r (off + 1)
        rw [show off + 1 - 1 = off by omega] at hl hr
        omega
    have hpull_eq :
        walshInner (pullStep psi) m1 (-1) + 2 * walshInner (pullStep psi) m2 (-1) =
        walshInner (padLeft (padRight psi)) m1 (-1) +
          2 * walshInner (padLeft (padRight psi)) m2 (-1) := by
      cases k with
      | zero =>
        cases psi with | node l r =>
        cases l; cases r
        simp [pullStep, pullStepAux, padLeft, padRight, rule, walshInner, m1, m2]
        omega
      | succ k1 =>
        cases k1 with
        | zero =>
          cases psi with | node l r =>
          cases l with | node a b =>
          cases r with | node c d =>
          cases a; cases b; cases c; cases d
          simp [pullStep, pullStepAux, padLeft, padRight, rule, walshInner, m1, m2]
          omega
        | succ j =>
          have h1 : m1 (-1) = false := by simp [m1]; omega
          have h2 : m1 0 = false := by simp [m1]; omega
          have h3 : m2 (-1) = false := by simp [m2]; omega
          have h4 : m2 0 = false := by simp [m2]; omega
          have hf1 : m1 = fun p => decide (p = (1 : Int) + (j : Int) + 1) := by
            show (fun p => decide (p = ((j + 2 : Nat) : Int))) = _
            rw [show ((j + 2 : Nat) : Int) = (1 : Int) + (j : Int) + 1 by omega]
          have hf2 : m2 = fun p => decide (p = (1 : Int) + (j : Int)) ||
              decide (p = (1 : Int) + (j : Int) + 2) := by
            show (fun p => decide (p = ((j + 2 : Nat) : Int) - 1) ||
                decide (p = ((j + 2 + 1 : Nat) : Int))) = _
            rw [show ((j + 2 : Nat) : Int) - 1 = (1 : Int) + (j : Int) by omega,
                show ((j + 2 + 1 : Nat) : Int) = (1 : Int) + (j : Int) + 2 by omega]
          simp [pullStep, padLeft, walshInner, h1, h2, h3, h4]
          rw [hf1, hf2]
          have hq := hquad_eq j psi 1
          rw [show (1 : Int) - 1 = 0 by omega] at hq
          omega
    have hsp1 : walshInner (spinIdxVec S (k + 3) (k + 1)) m1 (-1) = S * (2 : Int) ^ (k + 3) := by
      rw [walshInner_eq_walshObsSum]
      have hfn : (fun r => Vec.eval (spinIdxVec S (k + 3) (k + 1)) r (-1)) =
          (fun r => S * spin (r (k : Int))) := by
        funext r; rw [eval_spinIdxVec S (by omega)]; rw [show (-1 : Int) + ((k + 1 : Nat) : Int) = (k : Int) by omega]
      rw [hfn, walshObsSum_const_mul,
          walshObsSum_spin_unit (k : Int) m1 (k + 3) (-1) (by omega) (fun _ _ _ => rfl)]
    have hsp2 : walshInner (spinIdxVec S (k + 3) (k + 1)) m2 (-1) = 0 := by
      rw [walshInner_eq_walshObsSum]
      have hfn : (fun r => Vec.eval (spinIdxVec S (k + 3) (k + 1)) r (-1)) =
          (fun r => S * spin (r (k : Int))) := by
        funext r; rw [eval_spinIdxVec S (by omega)]; rw [show (-1 : Int) + ((k + 1 : Nat) : Int) = (k : Int) by omega]
      rw [hfn, walshObsSum_const_mul]
      have hz := walshObsSum_flip_zero (fun r => spin (r (k : Int))) ((k + 1 : Nat) : Int) m2
        (k + 3) (-1) (by omega) (by simp [m2]) (fun (r : Int → Bool) => by
          have hne : ¬ ((k : Int) = (k : Int) + 1) := by omega
          simp [hne])
      rw [hz, Int.mul_zero]
    have hcomb : walshInner (shiftedCoboundaryVec S (k + 1) psi) m1 (-1) +
        2 * walshInner (shiftedCoboundaryVec S (k + 1) psi) m2 (-1) = S * (2 : Int) ^ (k + 3) := by
      simp only [shiftedCoboundaryVec, walshInner_sub, walshInner_add]
      rw [hsp1, hsp2]; omega
    have hnz : walshInner (shiftedCoboundaryVec S (k + 1) psi) m1 (-1) ≠ 0 ∨
        walshInner (shiftedCoboundaryVec S (k + 1) psi) m2 (-1) ≠ 0 := by
      by_cases h1 : walshInner (shiftedCoboundaryVec S (k + 1) psi) m1 (-1) = 0
      · right; intro h2; rw [h1, h2] at hcomb
        have hp : (0 : Int) < (2 : Int) ^ (k + 3) := Int.pow_pos (by decide)
        simp only [Int.mul_zero, Int.add_zero] at hcomb
        rcases Int.mul_eq_zero.mp hcomb.symm with hs0 | hp0; exact hS hs0; omega
      · exact Or.inl h1
    rcases hnz with hne1 | hne2
    · refine ⟨fun q => m1 (q - s0), ?_, ?_⟩
      · rw [hlo, hwd, show s0 - 1 = (-1 : Int) + s0 by omega, maskWeight_translate]
        change maskWeight (k + 3) m1 (-1) < d
        rw [show maskWeight (k + 3) m1 (-1) = 1 from maskWeight_unit_zero (k : Int) (-1) (k + 3) (by omega)]
        omega
      · rw [hlo, hwd, walshObsSum_shifted_eq (idx0 := k + 1) S s0 psi (by omega) (by omega) m1]; exact hne1
    · refine ⟨fun q => m2 (q - s0), ?_, ?_⟩
      · rw [hlo, hwd, show s0 - 1 = (-1 : Int) + s0 by omega, maskWeight_translate]
        have hw2 : maskWeight (k + 3) m2 (-1) ≤ 2 := by
          have hle_or : ∀ (a b : Int) (w : Nat) (o : Int),
              maskWeight w (fun p => decide (p = a) || decide (p = b)) o ≤
                maskWeight w (fun p => decide (p = a)) o + maskWeight w (fun p => decide (p = b)) o := by
            intro a b w; induction w with
            | zero => intro _; simp [maskWeight]
            | succ w ih =>
              intro o; simp only [maskWeight]
              have := ih (o + 1)
              have hb1 := Bool.eq_false_or_eq_true (decide (o = a))
              have hb2 := Bool.eq_false_or_eq_true (decide (o = b))
              rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2] <;> omega
          have hw2_le := hle_or ((k : Int) - 1) ((k + 1 : Nat) : Int) (k + 3) (-1)
          have ha := maskWeight_unit_zero ((k : Int) - 1) (-1) (k + 3) (by omega)
          have hb := maskWeight_unit_zero ((k + 1 : Nat) : Int) (-1) (k + 3) (by omega)
          exact Nat.le_trans hw2_le (by rw [ha, hb]; decide)
        exact Nat.lt_of_le_of_lt hw2 (by omega)
      · rw [hlo, hwd, walshObsSum_shifted_eq (idx0 := k + 1) S s0 psi (by omega) (by omega) m2]; exact hne2

/-- For every order `2 ≤ d ≤ 5`, potential width `m ≤ 2 * d - 2`, arbitrary spatial offset
`s0 : Int`, nonzero scale `S`, and potential `psi : Vec m`, some Walsh coefficient of Hamming
weight below `d` of `shiftedCoboundary S s0 psi` is nonzero. -/
theorem no_any_offset_coboundary_le_width_up_to_order_five (d m : Nat) (hd1 : 2 ≤ d) (hd2 : d ≤ 5)
    (hm : m ≤ 2 * d - 2) (s0 : Int) (S : Int) (hS : S ≠ 0) (psi : Vec m) :
    ∃ mask : Int → Bool, maskWeight (obsWidth s0 m) mask (obsLo s0) < d ∧
      walshObsSum (shiftedCoboundary S s0 psi) mask (obsWidth s0 m) (obsLo s0) ≠ 0 := by
  by_cases hout : 2 ≤ s0 ∨ s0 ≤ -(m : Int)
  · obtain ⟨mask, hw, hne⟩ := no_shifted_coboundary_outside_or_right_edge m s0 hout S hS psi
    exact ⟨mask, by omega, hne⟩
  · have hlo : obsLo s0 = s0 - 1 := by unfold obsLo; omega
    have hwd : obsWidth s0 m = m + 2 := by unfold obsWidth; omega
    obtain ⟨idx0, hidx0⟩ : ∃ idx0 : Nat, (idx0 : Int) = 1 - s0 := ⟨(1 - s0).toNat, by omega⟩
    have hidx : idx0 < m + 2 := by omega
    have htrans : ∀ (mask : Int → Bool),
        walshObsSum (shiftedCoboundary S s0 psi) (fun p => mask (p - s0)) (obsWidth s0 m) (obsLo s0) =
          walshInner (shiftedCoboundaryVec S idx0 psi) mask (-1) := by
      intro mask
      rw [hlo, hwd]
      exact walshObsSum_shifted_eq (idx0 := idx0) S s0 psi hidx0 hidx mask
    have huse : ∀ (m_d : Nat) (hm_d : m_d + 2 = 2 * d) (spec : Vec (m_d + 2)),
        checkSmallSpecDual d m_d idx0 spec = true →
        m ≤ m_d →
        ∃ mask : Int → Bool, maskWeight (obsWidth s0 m) mask (obsLo s0) < d ∧
          walshObsSum (shiftedCoboundary S s0 psi) mask (obsWidth s0 m) (obsLo s0) ≠ 0 := by
      intro m_d _ spec hok hm_le
      simp only [checkSmallSpecDual, Bool.and_eq_true, bne_iff_ne] at hok
      have hadj : adjPullStep (Vec.fwht spec) = adjPad (Vec.fwht spec) := by
        have hsub := hok.2
        have hgen : ∀ {w : Nat} (a b : Vec w), isZeroVec (Vec.sub a b) = true → a = b := by
          intro w a b hz; induction w with
          | zero => cases a; cases b; simp [Vec.sub, isZeroVec] at hz; congr; omega
          | succ _ ih =>
            cases a; cases b; simp only [Vec.sub, isZeroVec, Bool.and_eq_true] at hz
            rw [ih _ _ hz.1, ih _ _ hz.2]
        exact hgen _ _ hsub
      obtain ⟨mask, hw, hne⟩ := no_coboundary_le_width_of_spectral_dual hm_le hidx spec
        hok.1.1 hadj hok.1.2 S hS psi
      refine ⟨fun p => mask (p - s0), ?_, by rw [htrans]; exact hne⟩
      rw [hlo, hwd, show s0 - 1 = (-1 : Int) + s0 by omega, maskWeight_translate]
      exact hw
    have hzero_case : s0 = 0 →
        ∃ mask : Int → Bool, maskWeight (obsWidth s0 m) mask (obsLo s0) < d ∧
          walshObsSum (shiftedCoboundary S s0 psi) mask (obsWidth s0 m) (obsLo s0) ≠ 0 := by
      intro hs0; subst hs0
      have hlo0 : obsLo 0 = -1 := by unfold obsLo; omega
      have hwd0 : obsWidth 0 m = m + 2 := by unfold obsWidth; omega
      rw [hlo0, hwd0]
      have hfn : shiftedCoboundary S 0 psi = fun r => Vec.eval (coboundaryVec S psi) r (-1) := by
        funext r; rw [eval_coboundaryVec]; rfl
      rw [hfn]
      have hdispatch : ∃ mask : Int → Bool, maskWeight (m + 2) mask (-1) < d ∧
          walshInner (coboundaryVec S psi) mask (-1) ≠ 0 := by
        rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl | rfl
        · exact no_order_two_coboundary_width_le_two hm S hS psi
        · exact no_order_three_coboundary_width_le_four hm S hS psi
        · exact no_order_four_coboundary_width_le_six hm S hS psi
        · exact no_order_five_coboundary_width_le_eight hm S hS psi
      obtain ⟨mask, hw, hne⟩ := hdispatch
      exact ⟨mask, hw, by rwa [← walshInner_eq_walshObsSum]⟩
    by_cases hs0 : s0 = 0
    · exact hzero_case hs0
    · by_cases hpen : 1 ≤ m ∧ 3 ≤ d ∧ s0 = 1 - (m : Int)
      · obtain ⟨hm1, hd3, hsr⟩ := hpen; subst hsr
        exact no_shifted_coboundary_penultimate_edge m d hm1 hd3 S hS psi
      · clear hzero_case htrans hlo hwd hidx
        have hidx_ne1 : idx0 ≠ 1 := by
          intro h1
          have h := hidx0; rw [h1] at h
          exact hs0 (by change (1 : Int) = 1 - s0 at h; omega)
        have hidx_m : idx0 ≤ m := Int.ofNat_le.mp (by rw [hidx0]; omega)
        have hidx_d : d = 2 ∧ idx0 ≤ 2 ∨ 3 ≤ d ∧ idx0 ≤ 2 * d - 3 := by
          by_cases hd2' : d = 2
          · exact Or.inl ⟨hd2', Nat.le_trans hidx_m (by rw [hd2'] at hm; exact hm)⟩
          · refine Or.inr ⟨by omega, ?_⟩
            by_cases hm0 : m = 0
            · omega
            · have hsne : s0 ≠ 1 - (m : Int) := fun h => hpen ⟨by omega, by omega, h⟩
              have hlt : idx0 ≤ m - 1 := Int.ofNat_le.mp (by rw [hidx0]; omega)
              omega
        clear hidx0 hout hs0 hpen
        rcases hidx_d with ⟨rfl, hle⟩ | ⟨hd3, hle⟩
        · rcases (by omega : idx0 = 0 ∨ idx0 = 2) with rfl | rfl
          · exact huse 2 rfl specDual_d2_i0 specDual_d2_i0_ok hm
          · exact huse 2 rfl specDual_d2_i2 specDual_d2_i2_ok hm
        · rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5) with rfl | rfl | rfl
          · rcases (by omega : idx0 = 0 ∨ idx0 = 2 ∨ idx0 = 3) with rfl | rfl | rfl
            · exact huse 4 rfl specDual_d3_i0 specDual_d3_i0_ok hm
            · exact huse 4 rfl specDual_d3_i2 specDual_d3_i2_ok hm
            · exact huse 4 rfl specDual_d3_i3 specDual_d3_i3_ok hm
          · rcases (by omega : idx0 = 0 ∨ idx0 = 2 ∨ idx0 = 3 ∨ idx0 = 4 ∨ idx0 = 5) with
              rfl | rfl | rfl | rfl | rfl
            · exact huse 6 rfl specDual_d4_i0 specDual_d4_i0_ok hm
            · exact huse 6 rfl specDual_d4_i2 specDual_d4_i2_ok hm
            · exact huse 6 rfl specDual_d4_i3 specDual_d4_i3_ok hm
            · exact huse 6 rfl specDual_d4_i4 specDual_d4_i4_ok hm
            · exact huse 6 rfl specDual_d4_i5 specDual_d4_i5_ok hm
          · rcases (by omega : idx0 = 0 ∨ idx0 = 2 ∨ idx0 = 3 ∨ idx0 = 4 ∨ idx0 = 5 ∨ idx0 = 6 ∨ idx0 = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact huse 8 rfl specDual_d5_i0 specDual_d5_i0_ok hm
            · exact huse 8 rfl specDual_d5_i2 specDual_d5_i2_ok hm
            · exact huse 8 rfl specDual_d5_i3 specDual_d5_i3_ok hm
            · exact huse 8 rfl specDual_d5_i4 specDual_d5_i4_ok hm
            · exact huse 8 rfl specDual_d5_i5 specDual_d5_i5_ok hm
            · exact huse 8 rfl specDual_d5_i6 specDual_d5_i6_ok hm
            · exact huse 8 rfl specDual_d5_i7 specDual_d5_i7_ok hm

/-! ## 3. Exact characterization of monomial zero columns (`PairGap3` converse) -/

private def symDiffSorted : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys =>
    if x < y then x :: symDiffSorted xs (y :: ys)
    else if y < x then y :: symDiffSorted (x :: xs) ys
    else symDiffSorted xs ys

private def mulWalshNorm (P Q : WalshPoly) : WalshPoly :=
  P.flatMap (fun a => Q.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2)))

private def fullStepPoly : List Int → WalshPoly
  | [] => [(1, [])]
  | p :: rest => mulWalshNorm (stepFactor0 p) (fullStepPoly rest)

private def polyCoeff (P : WalshPoly) (M : List Int) : Int :=
  (P.filter (fun t => t.2 == M)).foldr (fun t acc => t.1 + acc) 0

private def contigRun (p : Int) : Nat → List Int
  | 0 => []
  | r + 1 => p :: contigRun (p + 1) r

private theorem strictlyIncreasing_tail {a : Int} {rest : List Int}
    (hinc : StrictlyIncreasing (a :: rest)) : StrictlyIncreasing rest := by
  cases rest with
  | nil => trivial
  | cons _ _ => exact hinc.2

private theorem spinProd_upd_not_mem (s : List Int) (row : Int → Bool) (q : Int) (b : Bool)
    (hq : q ∉ s) : spinProd s (fun x => if x = q then b else row x) = spinProd s row := by
  induction s with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hq
    change spin (if a = q then b else row a) * spinProd rest (fun x => if x = q then b else row x) =
      spin (row a) * spinProd rest row
    rw [ite_eq_right (Ne.symm hq.1), ih hq.2]

private theorem spinProd_upd_mem (s : List Int) (row : Int → Bool) (q : Int) (b : Bool)
    (hinc : StrictlyIncreasing s) (hm : q ∈ s) :
    spinProd s (fun x => if x = q then b else row x) = spin b * spinProd (s.erase q) row := by
  induction s with
  | nil => cases hm
  | cons a rest ih =>
    have hna : a ∉ rest := fun hin => by have := strictlyIncreasing_head_lt hinc a hin; omega
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · rw [List.erase_cons_head]
      change spin (if q = q then b else row q) * spinProd rest (fun x => if x = q then b else row x) =
        spin b * spinProd rest row
      rw [ite_eq_left rfl, spinProd_upd_not_mem rest row q b hna]
    · have hne : a ≠ q := fun heq => hna (heq ▸ hm')
      rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hne)]
      change spin (if a = q then b else row a) * spinProd rest (fun x => if x = q then b else row x) =
        spin b * (spin (row a) * spinProd (rest.erase q) row)
      rw [ite_eq_right hne, ih (strictlyIncreasing_tail hinc) hm']
      grind

private theorem walshObsSum_flip_spinProd (s : List Int) (p : Int) (mask : Int → Bool)
    (w : Nat) (off : Int) (hmem : p ∈ s) (hnd : StrictlyIncreasing s)
    (hp : off ≤ p ∧ p < off + w) (hmask : mask p = false) :
    walshObsSum (fun r => spinProd s r) mask w off = 0 := by
  induction w generalizing off s with
  | zero => omega
  | succ w ih =>
    simp only [walshObsSum]
    by_cases h : off = p
    · subst h
      have hcg : ∀ (k : Nat) (o : Int) (f1 f2 : (Int → Bool) → Int),
          (∀ r, f1 r = -f2 r) → walshObsSum f1 mask k o = -walshObsSum f2 mask k o := by
        intro k o f1 f2 hf; induction k generalizing o f1 f2 with
        | zero => exact hf _
        | succ _ ihk => simp only [walshObsSum, ihk (o + 1) _ _ (fun _ => hf _)]; cases mask o <;> grind
      rw [hmask]; simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      have hneg := hcg w (off + 1)
        (fun r => spinProd s (fun x => if x = off then false else r x))
        (fun r => spinProd s (fun x => if x = off then true else r x))
        (fun r => by rw [spinProd_upd_mem s r off false hnd hmem, spinProd_upd_mem s r off true hnd hmem]; simp [spin])
      omega
    · have h0 := ih s (off + 1) hmem hnd (by omega)
      have hbr : ∀ b : Bool,
          walshObsSum (fun r => spinProd s (fun x => if x = off then b else r x)) mask w (off + 1) = 0 := by
        intro b
        by_cases hmo : off ∈ s
        · have heq : (fun r => spinProd s (fun x => if x = off then b else r x)) =
              (fun r => spin b * spinProd (s.erase off) r) := funext (fun r => spinProd_upd_mem s r off b hnd hmo)
          rw [heq, walshObsSum_const_mul,
              ih (s.erase off) (off + 1) ((List.mem_erase_of_ne (Ne.symm h)).mpr hmem)
                (strictlyIncreasing_erase hnd off) (by omega), Int.mul_zero]
        · have heq : (fun r => spinProd s (fun x => if x = off then b else r x)) =
              (fun r => spinProd s r) := funext (fun r => spinProd_upd_not_mem s r off b hmo)
          rw [heq, h0]
      rw [hbr false, hbr true]
      cases mask off <;> simp

private theorem walshObsSum_match_spinProd (s : List Int) (w : Nat) (off : Int)
    (hinc : StrictlyIncreasing s) (hbd : ∀ p ∈ s, off ≤ p ∧ p < off + w) :
    walshObsSum (fun r => spinProd s r) (fun p => decide (p ∈ s)) w off = (2 : Int) ^ w := by
  induction w generalizing off s with
  | zero =>
    cases s with
    | nil => simp [walshObsSum, spinProd]
    | cons p _ => have := hbd p (by simp); omega
  | succ w ih =>
    simp only [walshObsSum]
    by_cases hmem : off ∈ s
    · have hme : ∀ (r : Int → Bool) (b : Bool),
          spinProd s (fun x => if x = off then b else r x) = spin b * spinProd (s.erase off) r :=
        fun r b => spinProd_upd_mem s r off b hinc hmem
      have hmk_eq : walshObsSum (fun r => spinProd (s.erase off) r) (fun p => decide (p ∈ s)) w (off + 1) =
          walshObsSum (fun r => spinProd (s.erase off) r) (fun p => decide (p ∈ s.erase off)) w (off + 1) := by
        have hcgm : ∀ (k : Nat) (o : Int) (m1 m2 : Int → Bool) (f : (Int → Bool) → Int),
            (∀ p, o ≤ p → p < o + k → m1 p = m2 p) →
            walshObsSum f m1 k o = walshObsSum f m2 k o := by
          intro k; induction k with
          | zero => intro _ _ _ _ _; rfl
          | succ k ihk =>
            intro o m1 m2 f hm
            simp only [walshObsSum, hm o (by omega) (by omega),
              ihk (o + 1) m1 m2 _ (fun p h1 h2 => hm p (by omega) (by omega))]
        exact hcgm w (off + 1) _ _ _ (fun p h1 _ => by
          have hne : p ≠ off := by omega
          simp [List.mem_erase_of_ne hne])
      have hsub := ih (s.erase off) (off + 1) (strictlyIncreasing_erase hinc off) (fun q hq => by
        have hqm := List.mem_of_mem_erase hq
        have hne : q ≠ off := fun heq => not_mem_erase_of_strictlyIncreasing hinc off (heq ▸ hq)
        have := hbd q hqm; omega)
      rw [show (fun r => spinProd s (fun x => if x = off then false else r x)) =
            (fun r => 1 * spinProd (s.erase off) r) from funext (fun r => hme r false),
          show (fun r => spinProd s (fun x => if x = off then true else r x)) =
            (fun r => (-1) * spinProd (s.erase off) r) from funext (fun r => hme r true),
          walshObsSum_const_mul, walshObsSum_const_mul, hmk_eq, hsub, Int.pow_succ]
      simp only [hmem, decide_true, ↓reduceIte]; omega
    · have hbr : ∀ b : Bool,
          (fun r => spinProd s (fun x => if x = off then b else r x)) = (fun r => spinProd s r) :=
        fun b => funext (fun r => spinProd_upd_not_mem s r off b hmem)
      rw [hbr false, hbr true,
          ih s (off + 1) hinc (fun q hq => by
            have := hbd q hq; have : q ≠ off := fun heq => hmem (heq ▸ hq); omega), Int.pow_succ]
      simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem mem_symDiffSorted_and_inc (a b : List Int)
    (ha : StrictlyIncreasing a) (hb : StrictlyIncreasing b) :
    StrictlyIncreasing (symDiffSorted a b) ∧
    (∀ x : Int, x ∈ symDiffSorted a b ↔ (x ∈ a ∧ x ∉ b) ∨ (x ∈ b ∧ x ∉ a)) := by
  have hlen : ∀ (n : Nat) (xs ys : List Int), xs.length + ys.length = n →
      StrictlyIncreasing xs → StrictlyIncreasing ys →
      StrictlyIncreasing (symDiffSorted xs ys) ∧
      (∀ x : Int, x ∈ symDiffSorted xs ys ↔ (x ∈ xs ∧ x ∉ ys) ∨ (x ∈ ys ∧ x ∉ xs)) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ys htot hxs hys
      cases xs with
      | nil =>
        refine ⟨by simpa [symDiffSorted] using hys, fun x => by simp [symDiffSorted]⟩
      | cons x xt =>
        cases ys with
        | nil =>
          refine ⟨by simpa [symDiffSorted] using hxs, fun z => by simp [symDiffSorted]⟩
        | cons y yt =>
          simp only [symDiffSorted]
          by_cases hxy : x < y
          · simp only [hxy, ↓reduceIte]
            obtain ⟨hi, hm⟩ := ih (xt.length + (y :: yt).length) (by simp at htot ⊢; omega)
              xt (y :: yt) rfl (strictlyIncreasing_tail hxs) hys
            have hx_not_y : ¬ (x = y ∨ x ∈ yt) := by
              rintro (rfl | hin')
              · omega
              · have := strictlyIncreasing_head_lt hys x hin'; omega
            have hhead : ∀ z ∈ symDiffSorted xt (y :: yt), x < z := by
              intro z hz; rcases (hm z).mp hz with ⟨h1, _⟩ | ⟨h2, _⟩
              · exact strictlyIncreasing_head_lt hxs z h1
              · simp only [List.mem_cons] at h2
                rcases h2 with rfl | h2'
                · exact hxy
                · exact Int.lt_trans hxy (strictlyIncreasing_head_lt hys z h2')
            refine ⟨by cases hsd : symDiffSorted xt (y :: yt) with
              | nil => trivial
              | cons c cs => exact ⟨hhead c (by rw [hsd]; simp), by rw [← hsd]; exact hi⟩,
              fun z => by
                simp only [List.mem_cons, hm]
                constructor
                · rintro (hz | (⟨h1, h2⟩ | ⟨h1, h2⟩))
                  · subst hz; exact Or.inl ⟨Or.inl rfl, hx_not_y⟩
                  · exact Or.inl ⟨Or.inr h1, h2⟩
                  · exact Or.inr ⟨h1, fun hc => by
                      rcases hc with rfl | hc'
                      · exact hx_not_y h1
                      · exact h2 hc'⟩
                · rintro (⟨hz | h1, h2⟩ | ⟨h1, h2⟩)
                  · exact Or.inl hz
                  · exact Or.inr (Or.inl ⟨h1, h2⟩)
                  · exact Or.inr (Or.inr ⟨h1, fun hc => h2 (Or.inr hc)⟩)⟩
          · by_cases hyx : y < x
            · simp only [hxy, hyx, ↓reduceIte]
              obtain ⟨hi, hm⟩ := ih ((x :: xt).length + yt.length) (by simp at htot ⊢; omega)
                (x :: xt) yt rfl hxs (strictlyIncreasing_tail hys)
              have hy_not_x : ¬ (y = x ∨ y ∈ xt) := by
                rintro (rfl | hin')
                · omega
                · have := strictlyIncreasing_head_lt hxs y hin'; omega
              have hhead : ∀ z ∈ symDiffSorted (x :: xt) yt, y < z := by
                intro z hz; rcases (hm z).mp hz with ⟨h1, _⟩ | ⟨h2, _⟩
                · simp only [List.mem_cons] at h1
                  rcases h1 with rfl | h1'
                  · exact hyx
                  · exact Int.lt_trans hyx (strictlyIncreasing_head_lt hxs z h1')
                · exact strictlyIncreasing_head_lt hys z h2
              refine ⟨by cases hsd : symDiffSorted (x :: xt) yt with
                | nil => trivial
                | cons c cs => exact ⟨hhead c (by rw [hsd]; simp), by rw [← hsd]; exact hi⟩,
                fun z => by
                  simp only [List.mem_cons, hm]
                  constructor
                  · rintro (hz | (⟨h1, h2⟩ | ⟨h1, h2⟩))
                    · subst hz; exact Or.inr ⟨Or.inl rfl, hy_not_x⟩
                    · exact Or.inl ⟨h1, fun hc => by
                        rcases hc with rfl | hc'
                        · exact hy_not_x h1
                        · exact h2 hc'⟩
                    · exact Or.inr ⟨Or.inr h1, h2⟩
                  · rintro (⟨h1, h2⟩ | ⟨hz | h1, h2⟩)
                    · exact Or.inr (Or.inl ⟨h1, fun hc => h2 (Or.inr hc)⟩)
                    · exact Or.inl hz
                    · exact Or.inr (Or.inr ⟨h1, h2⟩)⟩
            · have heq : x = y := by omega
              subst heq
              simp only [hxy, ↓reduceIte]
              obtain ⟨hi, hm⟩ := ih (xt.length + yt.length) (by simp at htot ⊢; omega)
                xt yt rfl (strictlyIncreasing_tail hxs) (strictlyIncreasing_tail hys)
              refine ⟨hi, fun z => by
                simp only [List.mem_cons, hm]
                have hnx : x ∉ xt := fun hin => by have := strictlyIncreasing_head_lt hxs x hin; omega
                have hny : x ∉ yt := fun hin => by have := strictlyIncreasing_head_lt hys x hin; omega
                constructor
                · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact Or.inl ⟨Or.inr h1, fun hc => by rcases hc with rfl | hc'; exact hnx h1; exact h2 hc'⟩
                  · exact Or.inr ⟨Or.inr h1, fun hc => by rcases hc with rfl | hc'; exact hny h1; exact h2 hc'⟩
                · rintro (⟨rfl | h1, h2⟩ | ⟨rfl | h1, h2⟩)
                  · exact False.elim (h2 (Or.inl rfl))
                  · exact Or.inl ⟨h1, fun hc => h2 (Or.inr hc)⟩
                  · exact False.elim (h2 (Or.inl rfl))
                  · exact Or.inr ⟨h1, fun hc => h2 (Or.inr hc)⟩⟩
  exact hlen (a.length + b.length) a b rfl ha hb

private theorem eq_of_strictlyIncreasing_mem_iff {a b : List Int}
    (ha : StrictlyIncreasing a) (hb : StrictlyIncreasing b)
    (hm : ∀ x : Int, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y _ => have := (hm y).mpr (by simp); simp at this
  | cons x xs ih =>
    cases b with
    | nil => have := (hm x).mp (by simp); simp at this
    | cons y ys =>
      have hxy : x = y := by
        have hx : x ∈ y :: ys := (hm x).mp (by simp)
        have hy : y ∈ x :: xs := (hm y).mpr (by simp)
        simp only [List.mem_cons] at hx hy
        rcases hx with rfl | hx'
        · rfl
        · rcases hy with rfl | hy'
          · rfl
          · have := strictlyIncreasing_head_lt hb x hx'
            have := strictlyIncreasing_head_lt ha y hy'
            omega
      subst hxy
      have hnx : x ∉ xs := fun hin => by have := strictlyIncreasing_head_lt ha x hin; omega
      have hny : x ∉ ys := fun hin => by have := strictlyIncreasing_head_lt hb x hin; omega
      congr 1
      apply ih (strictlyIncreasing_tail ha) (strictlyIncreasing_tail hb)
      intro z
      constructor
      · intro hz; have h1 := (hm z).mp (by simp [hz]); simp only [List.mem_cons] at h1
        rcases h1 with rfl | h1'; exact False.elim (hnx hz); exact h1'
      · intro hz; have h1 := (hm z).mpr (by simp [hz]); simp only [List.mem_cons] at h1
        rcases h1 with rfl | h1'; exact False.elim (hny hz); exact h1'

private theorem symDiffSorted_eq_iff {a b c : List Int}
    (ha : StrictlyIncreasing a) (hb : StrictlyIncreasing b) (hc : StrictlyIncreasing c) :
    symDiffSorted a b = c ↔ b = symDiffSorted a c := by
  obtain ⟨hi1, hm1⟩ := mem_symDiffSorted_and_inc a b ha hb
  obtain ⟨hi2, hm2⟩ := mem_symDiffSorted_and_inc a c ha hc
  constructor
  · intro h; apply eq_of_strictlyIncreasing_mem_iff hb hi2; intro x
    have := hm1 x; rw [h] at this; rw [hm2 x]; grind
  · intro h; apply eq_of_strictlyIncreasing_mem_iff hi1 hc; intro x
    have := hm2 x; rw [← h] at this; rw [hm1 x]; grind

private theorem spinProd_symDiffSorted (a b : List Int) (row : Int → Bool)
    (ha : StrictlyIncreasing a) (hb : StrictlyIncreasing b) :
    spinProd (symDiffSorted a b) row = spinProd a row * spinProd b row := by
  have hlen : ∀ (n : Nat) (xs ys : List Int), xs.length + ys.length = n →
      StrictlyIncreasing xs → StrictlyIncreasing ys →
      spinProd (symDiffSorted xs ys) row = spinProd xs row * spinProd ys row := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs ys htot hxs hys
      cases xs with
      | nil => simp [symDiffSorted, spinProd]
      | cons x xt =>
        cases ys with
        | nil => simp [symDiffSorted, spinProd]
        | cons y yt =>
          simp only [symDiffSorted]
          by_cases hxy : x < y
          · simp only [hxy, ↓reduceIte, spinProd, List.foldr_cons]
            have h := ih (xt.length + (y :: yt).length) (by simp at htot ⊢; omega)
              xt (y :: yt) rfl (strictlyIncreasing_tail hxs) hys
            simp only [spinProd, List.foldr_cons] at h; rw [h]; grind
          · by_cases hyx : y < x
            · simp only [hxy, hyx, ↓reduceIte, spinProd, List.foldr_cons]
              have h := ih ((x :: xt).length + yt.length) (by simp at htot ⊢; omega)
                (x :: xt) yt rfl hxs (strictlyIncreasing_tail hys)
              simp only [spinProd, List.foldr_cons] at h; rw [h]; grind
            · have heq : x = y := by omega
              subst heq
              simp only [hxy, ↓reduceIte]
              have h := ih (xt.length + yt.length) (by simp at htot ⊢; omega)
                xt yt rfl (strictlyIncreasing_tail hxs) (strictlyIncreasing_tail hys)
              simp only [spinProd, List.foldr_cons] at h ⊢
              rw [h]
              have hsq : spin (row x) * spin (row x) = 1 := by cases row x <;> decide
              grind
  exact hlen (a.length + b.length) a b rfl ha hb

private theorem eval_mulWalshNorm (P Q : WalshPoly) (row : Int → Bool)
    (hP : ∀ t ∈ P, StrictlyIncreasing t.2) (hQ : ∀ t ∈ Q, StrictlyIncreasing t.2) :
    WalshPoly.eval (mulWalshNorm P Q) row = WalshPoly.eval P row * WalshPoly.eval Q row := by
  induction P with
  | nil => simp [mulWalshNorm, WalshPoly.eval]
  | cons a rest ih =>
    simp only [mulWalshNorm, List.flatMap_cons, eval_walshPoly_append]
    change WalshPoly.eval (Q.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2))) row +
        WalshPoly.eval (mulWalshNorm rest Q) row =
      (a.1 * spinProd a.2 row + WalshPoly.eval rest row) * WalshPoly.eval Q row
    rw [ih (fun t ht => hP t (by simp [ht]))]
    have hmap : ∀ R : WalshPoly, (∀ t ∈ R, StrictlyIncreasing t.2) →
        WalshPoly.eval (R.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2))) row =
          a.1 * spinProd a.2 row * WalshPoly.eval R row := by
      intro R; induction R with
      | nil => intro _; simp [WalshPoly.eval]
      | cons b qs ihq =>
        intro hR; simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ihq ⊢
        rw [ihq (fun t ht => hR t (by simp [ht])),
            spinProd_symDiffSorted a.2 b.2 row (hP a (by simp)) (hR b (by simp))]
        grind
    rw [hmap Q hQ]; grind

private theorem polyCoeff_append (P Q : WalshPoly) (M : List Int) :
    polyCoeff (P ++ Q) M = polyCoeff P M + polyCoeff Q M := by
  induction P with
  | nil => simp [polyCoeff]
  | cons t rs ih =>
    simp only [polyCoeff, List.cons_append, List.filter_cons] at ih ⊢
    cases t.2 == M <;> simp <;> grind

private theorem polyCoeff_mulWalshNorm_term (c : Int) (A : List Int) (Q : WalshPoly) (M : List Int)
    (hA : StrictlyIncreasing A) (hQ : ∀ t ∈ Q, StrictlyIncreasing t.2) (hM : StrictlyIncreasing M) :
    polyCoeff (Q.map (fun b => (c * b.1, symDiffSorted A b.2))) M =
      c * polyCoeff Q (symDiffSorted A M) := by
  induction Q with
  | nil => simp [polyCoeff]
  | cons b rs ih =>
    have hb : StrictlyIncreasing b.2 := hQ b (by simp)
    have hiff : (symDiffSorted A b.2 == M) = (b.2 == symDiffSorted A M) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact symDiffSorted_eq_iff hA hb hM
    simp only [polyCoeff, List.map_cons, List.filter_cons, hiff] at ih ⊢
    have hflt : (rs.map (fun b => (c * b.1, symDiffSorted A b.2))).filter (fun t => t.2 == M) =
        (rs.filter (fun t => t.2 == symDiffSorted A M)).map (fun b => (c * b.1, symDiffSorted A b.2)) := by
      have hQrs : ∀ t ∈ rs, StrictlyIncreasing t.2 := fun t ht => hQ t (by simp [ht])
      clear hb hiff ih hQ
      induction rs with
      | nil => rfl
      | cons x xs ihx =>
        have hx := hQrs x (by simp)
        have hix : (symDiffSorted A x.2 == M) = (x.2 == symDiffSorted A M) :=
          Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact symDiffSorted_eq_iff hA hx hM)
        simp only [List.map_cons, List.filter_cons, hix]
        cases x.2 == symDiffSorted A M <;> simp [ihx (fun t ht => hQrs t (by simp [ht]))]
    have hfold : ∀ (L : WalshPoly),
        (L.map (fun b => (c * b.1, symDiffSorted A b.2))).foldr (fun t acc => t.1 + acc) 0 =
        c * L.foldr (fun t acc => t.1 + acc) 0 := by
      intro L; induction L with
      | nil => simp
      | cons t ts iht => simp only [List.map_cons, List.foldr_cons, iht]; grind
    rw [hflt]
    cases b.2 == symDiffSorted A M <;> simp [hfold] <;> grind

private theorem polyCoeff_mulWalshNorm_stepFactor0 (p : Int) (Q : WalshPoly) (M : List Int)
    (hQ : ∀ t ∈ Q, StrictlyIncreasing t.2) (hM : StrictlyIncreasing M) :
    polyCoeff (mulWalshNorm (stepFactor0 p) Q) M =
      -polyCoeff Q (symDiffSorted [p - 1] M) +
      polyCoeff Q (symDiffSorted [p - 1, p] M) +
      polyCoeff Q (symDiffSorted [p - 1, p + 1] M) +
      polyCoeff Q (symDiffSorted [p - 1, p, p + 1] M) := by
  simp only [mulWalshNorm, stepFactor0, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    polyCoeff_append]
  rw [polyCoeff_mulWalshNorm_term (-1) [p - 1] Q M trivial hQ hM,
      polyCoeff_mulWalshNorm_term 1 [p - 1, p] Q M (by simp [StrictlyIncreasing]; omega) hQ hM,
      polyCoeff_mulWalshNorm_term 1 [p - 1, p + 1] Q M (by simp [StrictlyIncreasing]; omega) hQ hM,
      polyCoeff_mulWalshNorm_term 1 [p - 1, p, p + 1] Q M (by simp [StrictlyIncreasing]; omega) hQ hM]
  grind

private theorem polyCoeff_eq_zero_of_not_mem (Q : WalshPoly) (M : List Int)
    (h : ∀ t ∈ Q, t.2 ≠ M) : polyCoeff Q M = 0 := by
  induction Q with
  | nil => rfl
  | cons t rs ih =>
    have hne : (t.2 == M) = false := beq_eq_false_iff_ne.mpr (h t (by simp))
    simp only [polyCoeff, List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun u hu => h u (by simp [hu]))

private theorem fullStepPoly_spec (R : List Int) (hinc : StrictlyIncreasing R) :
    (∀ t ∈ fullStepPoly R, StrictlyIncreasing t.2 ∧
      (∀ p, R.head? = some p → (p - 1) ∈ t.2 ∧ ∀ r ∈ t.2, p - 1 ≤ r) ∧
      (∀ r ∈ t.2, ∃ s ∈ R, r ≤ s + 1)) ∧
    (∀ row : Int → Bool,
      WalshPoly.eval (fullStepPoly R) row = (2 : Int) ^ R.length * spinProd R (stepCfg row)) := by
  induction R with
  | nil =>
    refine ⟨fun t ht => by
        simp [fullStepPoly] at ht; subst ht
        exact ⟨trivial, (fun _ hp => nomatch hp), (fun _ hr => nomatch hr)⟩,
      fun row => by simp [fullStepPoly, WalshPoly.eval, spinProd]⟩
  | cons p rest ih =>
    obtain ⟨hspec, heval⟩ := ih (strictlyIncreasing_tail hinc)
    have hsf_inc : ∀ t ∈ stepFactor0 p, StrictlyIncreasing t.2 ∧ (p - 1) ∈ t.2 ∧
        ∀ r ∈ t.2, p - 1 ≤ r ∧ r ≤ p + 1 := by
      intro t ht; simp only [stepFactor0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      all_goals refine ⟨by simp [StrictlyIncreasing]; try omega, by simp, fun r hr => by simp at hr; omega⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [fullStepPoly, mulWalshNorm, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      obtain ⟨ha_inc, ha_m1, ha_bd⟩ := hsf_inc a ha
      obtain ⟨hb_inc, hb_lo, hb_hi⟩ := hspec b hb
      obtain ⟨hsd_inc, hsd_mem⟩ := mem_symDiffSorted_and_inc a.2 b.2 ha_inc hb_inc
      refine ⟨hsd_inc, ?_, ?_⟩
      · intro p' hp'
        simp at hp'; subst hp'
        refine ⟨(hsd_mem (p - 1)).mpr (Or.inl ⟨ha_m1, fun hin => ?_⟩), fun r hr => ?_⟩
        · cases rest with
          | nil => obtain ⟨s, hs, _⟩ := hb_hi (p - 1) hin; cases hs
          | cons q qs =>
            have hle := (hb_lo q rfl).2 (p - 1) hin
            have := hinc.1; omega
        · rcases (hsd_mem r).mp hr with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (ha_bd r h1).1
          · cases rest with
            | nil => obtain ⟨s, hs, _⟩ := hb_hi r h2; cases hs
            | cons q qs =>
              have hle := (hb_lo q rfl).2 r h2
              have := hinc.1; omega
      · intro r hr
        rcases (hsd_mem r).mp hr with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact ⟨p, by simp, (ha_bd r h1).2⟩
        · obtain ⟨s, hs, hrs⟩ := hb_hi r h2; exact ⟨s, by simp [hs], hrs⟩
    · intro row
      have hbd_step : ∀ x ∈ stepFactor0 p, StrictlyIncreasing x.2 := fun x hx => (hsf_inc x hx).1
      rw [fullStepPoly, eval_mulWalshNorm _ _ row hbd_step (fun t ht => (hspec t ht).1),
          heval row]
      have hsf_ev : WalshPoly.eval (stepFactor0 p) row = 2 * spin (stepCfg row p) := by
        simp only [stepFactor0, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil,
          stepCfg, rule, spin]
        by_cases h1 : row (p - 1) = true <;> by_cases h2 : row p = true <;>
          by_cases h3 : row (p + 1) = true <;> simp [h1, h2, h3]
      rw [hsf_ev]; simp only [List.length_cons, spinProd, List.foldr_cons, Int.pow_succ]; grind

private theorem fullStepPoly_append (R1 R2 : List Int) (h1 : StrictlyIncreasing R1)
    (h2 : StrictlyIncreasing R2) (hlt : ∀ a ∈ R1, ∀ b ∈ R2, a < b) :
    ∀ row : Int → Bool,
      WalshPoly.eval (fullStepPoly (R1 ++ R2)) row =
        WalshPoly.eval (mulWalshNorm (fullStepPoly R1) (fullStepPoly R2)) row := by
  intro row
  have hsp : spinProd (R1 ++ R2) (stepCfg row) = spinProd R1 (stepCfg row) * spinProd R2 (stepCfg row) := by
    induction R1 with
    | nil => simp [spinProd]
    | cons a rs ih =>
      simp only [List.cons_append, spinProd, List.foldr_cons] at ih ⊢
      rw [ih (strictlyIncreasing_tail h1) (fun x hx b hb => hlt x (by simp [hx]) b hb)]; grind
  have h12 : StrictlyIncreasing (R1 ++ R2) := strictlyIncreasing_append h1 h2 hlt
  rw [(fullStepPoly_spec (R1 ++ R2) h12).2,
      eval_mulWalshNorm _ _ row (fun t ht => (fullStepPoly_spec R1 h1).1 t ht |>.1)
        (fun t ht => (fullStepPoly_spec R2 h2).1 t ht |>.1),
      (fullStepPoly_spec R1 h1).2, (fullStepPoly_spec R2 h2).2,
      hsp, List.length_append, Int.pow_add]
  grind

private theorem walshObsSum_zero (mask : Int → Bool) (k : Nat) (o : Int) :
    walshObsSum (fun _ => 0) mask k o = 0 := by
  induction k generalizing o with
  | zero => rfl
  | succ _ ihk => simp only [walshObsSum, ihk]; cases mask o <;> simp

private theorem polyCoeff_eq_of_eval_eq (P Q : WalshPoly) (M : List Int) (w : Nat) (off : Int)
    (hP : ∀ t ∈ P, StrictlyIncreasing t.2 ∧ ∀ p ∈ t.2, off ≤ p ∧ p < off + w)
    (hQ : ∀ t ∈ Q, StrictlyIncreasing t.2 ∧ ∀ p ∈ t.2, off ≤ p ∧ p < off + w)
    (hM : StrictlyIncreasing M) (hMb : ∀ p ∈ M, off ≤ p ∧ p < off + w)
    (hev : ∀ row : Int → Bool, WalshPoly.eval P row = WalshPoly.eval Q row) :
    polyCoeff P M = polyCoeff Q M := by
  have hws : ∀ (S : WalshPoly), (∀ t ∈ S, StrictlyIncreasing t.2 ∧ ∀ p ∈ t.2, off ≤ p ∧ p < off + w) →
      walshObsSum (fun r => WalshPoly.eval S r) (fun p => decide (p ∈ M)) w off =
        (2 : Int) ^ w * polyCoeff S M := by
    intro S; induction S with
    | nil =>
      intro _
      simp [WalshPoly.eval, polyCoeff, walshObsSum_zero]
    | cons t rs ih =>
      intro hS
      obtain ⟨ht_inc, ht_bd⟩ := hS t (by simp)
      change walshObsSum (fun r => t.1 * spinProd t.2 r + WalshPoly.eval rs r) _ w off = _
      rw [walshObsSum_add, walshObsSum_const_mul, ih (fun u hu => hS u (by simp [hu]))]
      by_cases heq : t.2 = M
      · subst heq
        rw [walshObsSum_match_spinProd t.2 w off ht_inc ht_bd]
        simp only [polyCoeff, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.foldr_cons]; grind
      · have hzero : walshObsSum (fun r => spinProd t.2 r) (fun p => decide (p ∈ M)) w off = 0 := by
          by_cases hsub : ∀ x ∈ t.2, x ∈ M
          · have hnot : ∃ q ∈ M, q ∉ t.2 := Classical.byContradiction (fun hall =>
              heq (eq_of_strictlyIncreasing_mem_iff ht_inc hM (fun x =>
                ⟨hsub x, fun hx => Classical.byContradiction (fun hn => hall ⟨x, hx, hn⟩)⟩)))
            obtain ⟨q, hqM, hqt⟩ := hnot
            exact walshObsSum_flip_zero (fun r => spinProd t.2 r) q _ w off (hMb q hqM)
              (by simp [hqM]) (fun r => by rw [spinProd_upd_not_mem t.2 r q false hqt, spinProd_upd_not_mem t.2 r q true hqt])
          · have hex : ∃ p ∈ t.2, p ∉ M := Classical.byContradiction (fun hall =>
              hsub (fun x hx => Classical.byContradiction (fun hn => hall ⟨x, hx, hn⟩)))
            obtain ⟨p, hpt, hpM⟩ := hex
            exact walshObsSum_flip_spinProd t.2 p _ w off hpt ht_inc (ht_bd p hpt) (by simp [hpM])
        rw [hzero, Int.mul_zero, Int.zero_add]
        simp only [polyCoeff, List.filter_cons, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
  have h1 := hws P hP
  have h2 := hws Q hQ
  rw [show (fun r => WalshPoly.eval P r) = (fun r => WalshPoly.eval Q r) from funext hev] at h1
  have hpow : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
  rw [h1] at h2
  have hdiff : (2 : Int) ^ w * (polyCoeff P M - polyCoeff Q M) = 0 := by grind
  rcases Int.mul_eq_zero.mp hdiff with hp | hd; omega; omega

private theorem contigRun_inc (p : Int) (r : Nat) : StrictlyIncreasing (contigRun p r) := by
  induction r generalizing p with
  | zero => trivial
  | succ r ih =>
    cases r with
    | zero => trivial
    | succ r' => exact ⟨by omega, ih (p + 1)⟩

private theorem contigRun_length (p : Int) (r : Nat) : (contigRun p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp [contigRun, ih]

private theorem contigRun_mem_iff (p : Int) (r : Nat) (x : Int) :
    x ∈ contigRun p r ↔ p ≤ x ∧ x < p + (r : Int) := by
  induction r generalizing p with
  | zero => simp [contigRun]
  | succ r ih =>
    simp only [contigRun, List.mem_cons, ih]; omega

private theorem contigRun_head (p : Int) (r : Nat) (hr : 1 ≤ r) :
    (contigRun p r).head? = some p := by
  cases r with | zero => omega | succ _ => rfl

private theorem run1_coeffs (p : Int) :
    polyCoeff (fullStepPoly (contigRun p 1)) [p - 1] = -1 ∧
    polyCoeff (fullStepPoly (contigRun p 1)) [p - 1, p] = 1 ∧
    polyCoeff (fullStepPoly (contigRun p 1)) [p - 1, p + 1] = 1 ∧
    polyCoeff (fullStepPoly (contigRun p 1)) [p - 1, p, p + 1] = 1 := by
  have hfp : fullStepPoly (contigRun p 1) = stepFactor0 p := by
    change mulWalshNorm (stepFactor0 p) [(1, [])] = stepFactor0 p
    simp [mulWalshNorm, stepFactor0, symDiffSorted]
  rw [hfp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [polyCoeff, stepFactor0, List.filter_cons, List.filter_nil]
    rw [beq_self_eq_true, beq_eq_false_iff_ne.mpr (by intro h; simp at h),
        beq_eq_false_iff_ne.mpr (by intro h; simp at h),
        beq_eq_false_iff_ne.mpr (by intro h; simp at h)]
    rfl
  · simp only [polyCoeff, stepFactor0, List.filter_cons, List.filter_nil]
    rw [beq_eq_false_iff_ne.mpr (by intro h; simp at h), beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (by intro h; simp at h; omega),
        beq_eq_false_iff_ne.mpr (by intro h; simp at h)]
    rfl
  · simp only [polyCoeff, stepFactor0, List.filter_cons, List.filter_nil]
    rw [beq_eq_false_iff_ne.mpr (by intro h; simp at h),
        beq_eq_false_iff_ne.mpr (by intro h; simp at h; omega), beq_self_eq_true,
        beq_eq_false_iff_ne.mpr (by intro h; simp at h)]
    rfl
  · simp only [polyCoeff, stepFactor0, List.filter_cons, List.filter_nil]
    rw [beq_eq_false_iff_ne.mpr (by intro h; simp at h),
        beq_eq_false_iff_ne.mpr (by intro h; simp at h),
        beq_eq_false_iff_ne.mpr (by intro h; simp at h), beq_self_eq_true]
    rfl

private theorem run_AC_BD_sq (r : Nat) (hr : 1 ≤ r) (p : Int) :
    (polyCoeff (fullStepPoly (contigRun p r)) [p - 1]) ^ 2 +
      (polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p]) ^ 2 = (2 : Int) ^ r ∧
    (polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p + (r : Int)]) ^ 2 +
      (polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p, p + (r : Int)]) ^ 2 = (2 : Int) ^ r := by
  induction r generalizing p with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      obtain ⟨hA1, hC1, hB1, hD1⟩ := run1_coeffs p
      have heq_p : p + ((0 + 1 : Nat) : Int) = p + 1 := by omega
      rw [heq_p, hA1, hC1, hB1, hD1]; decide
    | succ k =>
      let r' := k + 1
      have hQ_spec := (fullStepPoly_spec (contigRun (p + 1) r') (contigRun_inc (p + 1) r')).1
      have hQ_inc : ∀ t ∈ fullStepPoly (contigRun (p + 1) r'), StrictlyIncreasing t.2 :=
        fun t ht => (hQ_spec t ht).1
      have hQ_has_p : ∀ t ∈ fullStepPoly (contigRun (p + 1) r'), p ∈ t.2 := fun t ht => by
        have := ((hQ_spec t ht).2.1 (p + 1) (contigRun_head (p + 1) r' (by omega))).1
        simpa [show p + 1 - 1 = p by omega] using this
      have hrec : ∀ M : List Int, StrictlyIncreasing M →
          polyCoeff (fullStepPoly (contigRun p (r' + 1))) M =
            -polyCoeff (fullStepPoly (contigRun (p + 1) r')) (symDiffSorted [p - 1] M) +
            polyCoeff (fullStepPoly (contigRun (p + 1) r')) (symDiffSorted [p - 1, p] M) +
            polyCoeff (fullStepPoly (contigRun (p + 1) r')) (symDiffSorted [p - 1, p + 1] M) +
            polyCoeff (fullStepPoly (contigRun (p + 1) r')) (symDiffSorted [p - 1, p, p + 1] M) :=
        fun M hM => polyCoeff_mulWalshNorm_stepFactor0 p _ M hQ_inc hM
      have hi2 : ∀ (a b : Int), a < b → StrictlyIncreasing [a, b] := fun _ _ h => ⟨h, trivial⟩
      have hi3 : ∀ (a b c : Int), a < b → b < c → StrictlyIncreasing [a, b, c] :=
        fun _ _ _ h1 h2 => ⟨h1, h2, trivial⟩
      have hsd_eq : ∀ (a b c : List Int),
          StrictlyIncreasing a → StrictlyIncreasing b → StrictlyIncreasing c →
          (∀ z : Int, ((z ∈ a ∧ z ∉ b) ∨ (z ∈ b ∧ z ∉ a)) ↔ z ∈ c) →
          symDiffSorted a b = c := fun a b c ha hb hc hm =>
        eq_of_strictlyIncreasing_mem_iff (mem_symDiffSorted_and_inc a b ha hb).1 hc
          (fun z => (mem_symDiffSorted_and_inc a b ha hb).2 z |>.trans (hm z))
      let e : Int := p + ((r' + 1 : Nat) : Int)
      have hA := hrec [p - 1] trivial
      have hC := hrec [p - 1, p] (hi2 _ _ (by omega))
      have hB := hrec [p - 1, e] (hi2 _ _ (by omega))
      have hD := hrec [p - 1, p, e] (hi3 _ _ _ (by omega) (by omega))
      have hsd1 : symDiffSorted [p - 1] [p - 1] = [] := by simp [symDiffSorted]
      have hsd2 : symDiffSorted [p - 1, p] [p - 1] = [p] :=
        hsd_eq _ _ _ (hi2 _ _ (by omega)) trivial trivial (fun z => by simp; omega)
      have hsd3 : symDiffSorted [p - 1, p + 1] [p - 1] = [p + 1] :=
        hsd_eq _ _ _ (hi2 _ _ (by omega)) trivial trivial (fun z => by simp; omega)
      have hsd4 : symDiffSorted [p - 1, p, p + 1] [p - 1] = [p, p + 1] :=
        hsd_eq _ _ _ (hi3 _ _ _ (by omega) (by omega)) trivial (hi2 _ _ (by omega)) (fun z => by simp; omega)
      have hsd5 : symDiffSorted [p - 1] [p - 1, p] = [p] :=
        hsd_eq _ _ _ trivial (hi2 _ _ (by omega)) trivial (fun z => by simp; omega)
      have hsd6 : symDiffSorted [p - 1, p] [p - 1, p] = [] := by simp [symDiffSorted]
      have hsd7 : symDiffSorted [p - 1, p + 1] [p - 1, p] = [p, p + 1] :=
        hsd_eq _ _ _ (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (fun z => by simp; omega)
      have hsd8 : symDiffSorted [p - 1, p, p + 1] [p - 1, p] = [p + 1] := by simp [symDiffSorted]
      have hsd9 : symDiffSorted [p - 1] [p - 1, e] = [e] := by simp [symDiffSorted]
      have hsd10 : symDiffSorted [p - 1, p] [p - 1, e] = [p, e] :=
        hsd_eq _ _ _ (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (fun z => by simp [e]; omega)
      have hsd11 : symDiffSorted [p - 1, p + 1] [p - 1, e] = [p + 1, e] :=
        hsd_eq _ _ _ (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (fun z => by simp [e]; omega)
      have hsd12 : symDiffSorted [p - 1, p, p + 1] [p - 1, e] = [p, p + 1, e] :=
        hsd_eq _ _ _ (hi3 _ _ _ (by omega) (by omega)) (hi2 _ _ (by omega)) (hi3 _ _ _ (by omega) (by omega)) (fun z => by simp [e]; omega)
      have hsd13 : symDiffSorted [p - 1] [p - 1, p, e] = [p, e] := by simp [symDiffSorted]
      have hsd14 : symDiffSorted [p - 1, p] [p - 1, p, e] = [e] := by simp [symDiffSorted]
      have hsd15 : symDiffSorted [p - 1, p + 1] [p - 1, p, e] = [p, p + 1, e] :=
        hsd_eq _ _ _ (hi2 _ _ (by omega)) (hi3 _ _ _ (by omega) (by omega)) (hi3 _ _ _ (by omega) (by omega)) (fun z => by simp [e]; omega)
      have hsd16 : symDiffSorted [p - 1, p, p + 1] [p - 1, p, e] = [p + 1, e] :=
        hsd_eq _ _ _ (hi3 _ _ _ (by omega) (by omega)) (hi3 _ _ _ (by omega) (by omega)) (hi2 _ _ (by omega)) (fun z => by simp [e]; omega)
      have hz_nil : polyCoeff (fullStepPoly (contigRun (p + 1) r')) [] = 0 :=
        polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; cases this)
      have hz_p1 : polyCoeff (fullStepPoly (contigRun (p + 1) r')) [p + 1] = 0 :=
        polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; simp at this; omega)
      have hz_e : polyCoeff (fullStepPoly (contigRun (p + 1) r')) [e] = 0 :=
        polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; simp [e] at this; omega)
      have hz_p1e : polyCoeff (fullStepPoly (contigRun (p + 1) r')) [p + 1, e] = 0 :=
        polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; simp [e] at this; omega)
      rw [hsd1, hsd2, hsd3, hsd4, hz_nil, hz_p1] at hA
      rw [hsd5, hsd6, hsd7, hsd8, hz_nil, hz_p1] at hC
      rw [hsd9, hsd10, hsd11, hsd12, hz_e, hz_p1e] at hB
      rw [hsd13, hsd14, hsd15, hsd16, hz_e, hz_p1e] at hD
      obtain ⟨ihAC, ihBD⟩ := ih (by omega) (p + 1)
      have heq_p : (p + 1) - 1 = p := by omega
      have heq_e : (p + 1) + (r' : Int) = e := by simp [e]; omega
      rw [heq_p] at ihAC ihBD
      rw [heq_e] at ihBD
      change _ ∧ (polyCoeff _ [p - 1, e]) ^ 2 + (polyCoeff _ [p - 1, p, e]) ^ 2 = _
      rw [hA, hC, hB, hD]
      constructor <;> (rw [Int.pow_succ]; grind)

private theorem run2_coeffs_AB (p : Int) :
    polyCoeff (fullStepPoly (contigRun p 2)) [p - 1] = 0 ∧
    polyCoeff (fullStepPoly (contigRun p 2)) [p - 1, p + 2] = 2 := by
  have hQ_spec := (fullStepPoly_spec (contigRun (p + 1) 1) (contigRun_inc (p + 1) 1)).1
  have hQ_inc : ∀ t ∈ fullStepPoly (contigRun (p + 1) 1), StrictlyIncreasing t.2 :=
    fun t ht => (hQ_spec t ht).1
  have hQ_has_p : ∀ t ∈ fullStepPoly (contigRun (p + 1) 1), p ∈ t.2 := fun t ht => by
    have := ((hQ_spec t ht).2.1 (p + 1) rfl).1
    simpa [show p + 1 - 1 = p by omega] using this
  have hi2 : ∀ (a b : Int), a < b → StrictlyIncreasing [a, b] := fun _ _ h => ⟨h, trivial⟩
  have hi3 : ∀ (a b c : Int), a < b → b < c → StrictlyIncreasing [a, b, c] :=
    fun _ _ _ h1 h2 => ⟨h1, h2, trivial⟩
  have hsd_eq : ∀ (a b c : List Int),
      StrictlyIncreasing a → StrictlyIncreasing b → StrictlyIncreasing c →
      (∀ z : Int, ((z ∈ a ∧ z ∉ b) ∨ (z ∈ b ∧ z ∉ a)) ↔ z ∈ c) →
      symDiffSorted a b = c := fun a b c ha hb hc hm =>
    eq_of_strictlyIncreasing_mem_iff (mem_symDiffSorted_and_inc a b ha hb).1 hc
      (fun z => (mem_symDiffSorted_and_inc a b ha hb).2 z |>.trans (hm z))
  have hA := polyCoeff_mulWalshNorm_stepFactor0 p (fullStepPoly (contigRun (p + 1) 1)) [p - 1] hQ_inc trivial
  have hB := polyCoeff_mulWalshNorm_stepFactor0 p (fullStepPoly (contigRun (p + 1) 1)) [p - 1, p + 2] hQ_inc (hi2 _ _ (by omega))
  rw [show symDiffSorted [p - 1] [p - 1] = [] by simp [symDiffSorted],
      hsd_eq [p - 1, p] [p - 1] [p] (hi2 _ _ (by omega)) trivial trivial (fun z => by simp; omega),
      hsd_eq [p - 1, p + 1] [p - 1] [p + 1] (hi2 _ _ (by omega)) trivial trivial (fun z => by simp; omega),
      hsd_eq [p - 1, p, p + 1] [p - 1] [p, p + 1] (hi3 _ _ _ (by omega) (by omega)) trivial (hi2 _ _ (by omega)) (fun z => by simp; omega)] at hA
  rw [show symDiffSorted [p - 1] [p - 1, p + 2] = [p + 2] by simp [symDiffSorted],
      hsd_eq [p - 1, p] [p - 1, p + 2] [p, p + 2] (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (fun z => by simp; omega),
      hsd_eq [p - 1, p + 1] [p - 1, p + 2] [p + 1, p + 2] (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (hi2 _ _ (by omega)) (fun z => by simp; omega),
      hsd_eq [p - 1, p, p + 1] [p - 1, p + 2] [p, p + 1, p + 2] (hi3 _ _ _ (by omega) (by omega)) (hi2 _ _ (by omega)) (hi3 _ _ _ (by omega) (by omega)) (fun z => by simp; omega)] at hB
  have hz_nil : polyCoeff (fullStepPoly (contigRun (p + 1) 1)) [] = 0 :=
    polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; cases this)
  have hz_p1 : polyCoeff (fullStepPoly (contigRun (p + 1) 1)) [p + 1] = 0 :=
    polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; simp at this; omega)
  have hz_p2 : polyCoeff (fullStepPoly (contigRun (p + 1) 1)) [p + 2] = 0 :=
    polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; simp at this; omega)
  have hz_p12 : polyCoeff (fullStepPoly (contigRun (p + 1) 1)) [p + 1, p + 2] = 0 :=
    polyCoeff_eq_zero_of_not_mem _ _ (fun t ht h => by have := hQ_has_p t ht; rw [h] at this; simp at this; omega)
  obtain ⟨hA1, hC1, hB1, hD1⟩ := run1_coeffs (p + 1)
  rw [show (p + 1) - 1 = p by omega] at hA1 hC1 hB1 hD1
  rw [show (p + 1) + 1 = p + 2 by omega] at hB1 hD1
  change polyCoeff (mulWalshNorm (stepFactor0 p) (fullStepPoly (contigRun (p + 1) 1))) [p - 1] = 0 ∧
    polyCoeff (mulWalshNorm (stepFactor0 p) (fullStepPoly (contigRun (p + 1) 1))) [p - 1, p + 2] = 2
  rw [hA, hB, hz_nil, hz_p1, hz_p2, hz_p12, hA1, hC1, hB1, hD1]
  omega

private theorem polyCoeff_mulWalshNorm_split (P Q : WalshPoly) (cut : Int)
    (M1 M2 M : List Int)
    (hP : ∀ t ∈ P, StrictlyIncreasing t.2 ∧ ∀ x ∈ t.2, x ≤ cut)
    (hQ : ∀ t ∈ Q, StrictlyIncreasing t.2 ∧ ∀ y ∈ t.2, cut ≤ y)
    (hM1 : StrictlyIncreasing M1 ∧ ∀ x ∈ M1, x < cut)
    (hM2 : StrictlyIncreasing M2 ∧ ∀ y ∈ M2, cut < y)
    (hcase : (M = M1 ++ M2 ∧ (∀ t ∈ Q, cut ∉ t.2)) ∨
             (M = M1 ++ M2 ∧ (∀ t ∈ Q, cut ∈ t.2))) :
    polyCoeff (mulWalshNorm P Q) M =
      if (∀ t ∈ Q, cut ∉ t.2)
      then polyCoeff P M1 * polyCoeff Q M2
      else polyCoeff P (M1 ++ [cut]) * polyCoeff Q (cut :: M2) := by
  have hM_inc : StrictlyIncreasing M := by
    have heqM : M = M1 ++ M2 := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    rw [heqM]
    exact strictlyIncreasing_append hM1.1 hM2.1 (fun a ha b hb => Int.lt_trans (hM1.2 a ha) (hM2.2 b hb))
  have hpair : ∀ (a b : List Int),
      StrictlyIncreasing a → (∀ x ∈ a, x ≤ cut) →
      StrictlyIncreasing b → (∀ y ∈ b, cut ≤ y) →
      ((symDiffSorted a b = M1 ++ M2) ↔
        ((cut ∈ b → a = M1 ++ [cut] ∧ b = cut :: M2) ∧
         (cut ∉ b → a = M1 ∧ b = M2))) := by
    intro a b ha hba hb hbb
    obtain ⟨hsd_i, hsd_m⟩ := mem_symDiffSorted_and_inc a b ha hb
    have hM12_i : StrictlyIncreasing (M1 ++ M2) :=
      strictlyIncreasing_append hM1.1 hM2.1 (fun x hx y hy => Int.lt_trans (hM1.2 x hx) (hM2.2 y hy))
    constructor
    · intro heq
      have hcut_not_M : cut ∉ M1 ++ M2 := by
        intro hin; rcases List.mem_append.mp hin with h1 | h2
        · have := hM1.2 cut h1; omega
        · have := hM2.2 cut h2; omega
      have hiff : ∀ z : Int, ((z ∈ a ∧ z ∉ b) ∨ (z ∈ b ∧ z ∉ a)) ↔ z ∈ M1 ∨ z ∈ M2 := by
        intro z; rw [← hsd_m z, heq, List.mem_append]
      constructor
      · intro hcb
        have hca : cut ∈ a := Classical.byContradiction (fun hn => hcut_not_M (heq ▸ (hsd_m cut).mpr (Or.inr ⟨hcb, hn⟩)))
        refine ⟨eq_of_strictlyIncreasing_mem_iff ha
          (strictlyIncreasing_append hM1.1 trivial (fun x hx y hy => by simp at hy; subst hy; exact hM1.2 x hx))
          (fun z => ?_),
          eq_of_strictlyIncreasing_mem_iff hb
          (by cases M2 with | nil => trivial | cons y ys => exact ⟨hM2.2 y (by simp), hM2.1⟩)
          (fun z => ?_)⟩
        · simp only [List.mem_append, List.mem_singleton]
          by_cases hz : z = cut
          · subst hz; simp [hca]
          · constructor
            · intro hza; have hz_lt : z < cut := by have := hba z hza; omega
              have hnzb : z ∉ b := fun hzb => by have := hbb z hzb; omega
              rcases (hiff z).mp (Or.inl ⟨hza, hnzb⟩) with h1 | h2
              · exact Or.inl h1
              · have := hM2.2 z h2; omega
            · rintro (h1 | rfl)
              · have hz_lt := hM1.2 z h1
                have hnzb : z ∉ b := fun hzb => by have := hbb z hzb; omega
                rcases (hiff z).mpr (Or.inl h1) with ⟨hza, _⟩ | ⟨hzb, _⟩
                · exact hza
                · exact False.elim (hnzb hzb)
              · exact False.elim (hz rfl)
        · simp only [List.mem_cons]
          by_cases hz : z = cut
          · subst hz; simp [hcb]
          · constructor
            · intro hzb; have hz_gt : cut < z := by have := hbb z hzb; omega
              have hnza : z ∉ a := fun hza => by have := hba z hza; omega
              rcases (hiff z).mp (Or.inr ⟨hzb, hnza⟩) with h1 | h2
              · have := hM1.2 z h1; omega
              · exact Or.inr h2
            · rintro (rfl | h2)
              · exact False.elim (hz rfl)
              · have hz_gt := hM2.2 z h2
                have hnza : z ∉ a := fun hza => by have := hba z hza; omega
                rcases (hiff z).mpr (Or.inr h2) with ⟨hza, _⟩ | ⟨hzb, _⟩
                · exact False.elim (hnza hza)
                · exact hzb
      · intro hncb
        have hnca : cut ∉ a := fun hca => hcut_not_M (heq ▸ (hsd_m cut).mpr (Or.inl ⟨hca, hncb⟩))
        refine ⟨eq_of_strictlyIncreasing_mem_iff ha hM1.1 (fun z => ?_),
                eq_of_strictlyIncreasing_mem_iff hb hM2.1 (fun z => ?_)⟩
        · constructor
          · intro hza; have hz_lt : z < cut := by have := hba z hza; have : z ≠ cut := fun h => hnca (h ▸ hza); omega
            have hnzb : z ∉ b := fun hzb => by have := hbb z hzb; omega
            rcases (hiff z).mp (Or.inl ⟨hza, hnzb⟩) with h1 | h2
            · exact h1
            · have := hM2.2 z h2; omega
          · intro h1; have hz_lt := hM1.2 z h1
            have hnzb : z ∉ b := fun hzb => by have := hbb z hzb; omega
            rcases (hiff z).mpr (Or.inl h1) with ⟨hza, _⟩ | ⟨hzb, _⟩
            · exact hza
            · exact False.elim (hnzb hzb)
        · constructor
          · intro hzb; have hz_gt : cut < z := by have := hbb z hzb; have : z ≠ cut := fun h => hncb (h ▸ hzb); omega
            have hnza : z ∉ a := fun hza => by have := hba z hza; omega
            rcases (hiff z).mp (Or.inr ⟨hzb, hnza⟩) with h1 | h2
            · have := hM1.2 z h1; omega
            · exact h2
          · intro h2; have hz_gt := hM2.2 z h2
            have hnza : z ∉ a := fun hza => by have := hba z hza; omega
            rcases (hiff z).mpr (Or.inr h2) with ⟨hza, _⟩ | ⟨hzb, _⟩
            · exact False.elim (hnza hza)
            · exact hzb
    · intro ⟨hin, hout⟩
      apply eq_of_strictlyIncreasing_mem_iff hsd_i hM12_i
      intro z; rw [hsd_m z, List.mem_append]
      by_cases hcb : cut ∈ b
      · obtain ⟨rfl, rfl⟩ := hin hcb
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (⟨h1 | rfl, h2⟩ | ⟨rfl | h1, h2⟩)
          · exact Or.inl h1
          · exact False.elim (h2 (Or.inl rfl))
          · exact False.elim (h2 (Or.inr rfl))
          · exact Or.inr h1
        · rintro (h1 | h2)
          · exact Or.inl ⟨Or.inl h1, fun hc => by
              rcases hc with rfl | hc'
              · have := hM1.2 z h1; omega
              · have := hM1.2 z h1; have := hM2.2 z hc'; omega⟩
          · exact Or.inr ⟨Or.inr h2, fun hc => by
              rcases hc with hc' | rfl
              · have := hM1.2 z hc'; have := hM2.2 z h2; omega
              · have := hM2.2 z h2; omega⟩
      · obtain ⟨rfl, rfl⟩ := hout hcb
        constructor
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact Or.inl h1
          · exact Or.inr h2
        · rintro (h1 | h2)
          · exact Or.inl ⟨h1, fun hc => by have := hM1.2 z h1; have := hM2.2 z hc; omega⟩
          · exact Or.inr ⟨h2, fun hc => by have := hM1.2 z hc; have := hM2.2 z h2; omega⟩
  have heqM : M = M1 ++ M2 := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  subst heqM
  by_cases hno : ∀ t ∈ Q, cut ∉ t.2
  · rw [ite_eq_left hno]
    have hmul : ∀ P' : WalshPoly, (∀ t ∈ P', StrictlyIncreasing t.2 ∧ ∀ x ∈ t.2, x ≤ cut) →
        polyCoeff (mulWalshNorm P' Q) (M1 ++ M2) = polyCoeff P' M1 * polyCoeff Q M2 := by
      intro P'; induction P' with
      | nil => intro _; simp [mulWalshNorm, polyCoeff]
      | cons a rs ih =>
        intro hP'
        obtain ⟨ha_i, ha_b⟩ := hP' a (by simp)
        have hih := ih (fun t ht => hP' t (by simp [ht]))
        change polyCoeff (Q.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2)) ++ mulWalshNorm rs Q) (M1 ++ M2) = _
        rw [polyCoeff_append, hih]
        have hmap : ∀ Q' : WalshPoly, (∀ t ∈ Q', StrictlyIncreasing t.2 ∧ (∀ y ∈ t.2, cut ≤ y) ∧ cut ∉ t.2) →
            polyCoeff (Q'.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2))) (M1 ++ M2) =
              if a.2 = M1 then a.1 * polyCoeff Q' M2 else 0 := by
          intro Q'; induction Q' with
          | nil => intro _; by_cases ha : a.2 = M1 <;> simp [polyCoeff, ha]
          | cons b qs ihq =>
            intro hQ'; obtain ⟨hb_i, hb_b, hb_nc⟩ := hQ' b (by simp)
            have hiff := hpair a.2 b.2 ha_i ha_b hb_i hb_b
            have hbeq : (symDiffSorted a.2 b.2 == M1 ++ M2) = ((a.2 == M1) && (b.2 == M2)) := by
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Bool.and_eq_true, hiff]
              exact ⟨fun ⟨_, ho⟩ => ho hb_nc, fun h => ⟨fun hc => False.elim (hb_nc hc), fun _ => h⟩⟩
            have hih := ihq (fun t ht => hQ' t (by simp [ht]))
            simp only [polyCoeff, List.map_cons, List.filter_cons, hbeq] at hih ⊢
            by_cases ha1 : a.2 = M1
            · simp only [ha1, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hih ⊢
              cases hb2 : b.2 == M2 <;> simp [hih] <;> grind
            · simp only [ha1, beq_eq_false_iff_ne.mpr ha1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hih ⊢
              exact hih
        rw [hmap Q (fun t ht => ⟨(hQ t ht).1, (hQ t ht).2, hno t ht⟩)]
        simp only [polyCoeff, List.filter_cons]
        by_cases ha1 : a.2 = M1
        · simp only [ha1, beq_self_eq_true, ↓reduceIte, List.foldr_cons]; grind
        · simp only [ha1, beq_eq_false_iff_ne.mpr ha1, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact hmul P hP
  · have hyes : ∀ t ∈ Q, cut ∈ t.2 := by
      rcases hcase with ⟨_, hn⟩ | ⟨_, hy⟩
      · exact False.elim (hno hn)
      · exact hy
    rw [ite_eq_right hno]
    have hmul : ∀ P' : WalshPoly, (∀ t ∈ P', StrictlyIncreasing t.2 ∧ ∀ x ∈ t.2, x ≤ cut) →
        polyCoeff (mulWalshNorm P' Q) (M1 ++ M2) = polyCoeff P' (M1 ++ [cut]) * polyCoeff Q (cut :: M2) := by
      intro P'; induction P' with
      | nil => intro _; simp [mulWalshNorm, polyCoeff]
      | cons a rs ih =>
        intro hP'
        obtain ⟨ha_i, ha_b⟩ := hP' a (by simp)
        have hih := ih (fun t ht => hP' t (by simp [ht]))
        change polyCoeff (Q.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2)) ++ mulWalshNorm rs Q) (M1 ++ M2) = _
        rw [polyCoeff_append, hih]
        have hmap : ∀ Q' : WalshPoly, (∀ t ∈ Q', StrictlyIncreasing t.2 ∧ (∀ y ∈ t.2, cut ≤ y) ∧ cut ∈ t.2) →
            polyCoeff (Q'.map (fun b => (a.1 * b.1, symDiffSorted a.2 b.2))) (M1 ++ M2) =
              if a.2 = M1 ++ [cut] then a.1 * polyCoeff Q' (cut :: M2) else 0 := by
          intro Q'; induction Q' with
          | nil => intro _; by_cases ha : a.2 = M1 ++ [cut] <;> simp [polyCoeff, ha]
          | cons b qs ihq =>
            intro hQ'; obtain ⟨hb_i, hb_b, hb_c⟩ := hQ' b (by simp)
            have hiff := hpair a.2 b.2 ha_i ha_b hb_i hb_b
            have hbeq : (symDiffSorted a.2 b.2 == M1 ++ M2) = ((a.2 == M1 ++ [cut]) && (b.2 == cut :: M2)) := by
              apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, Bool.and_eq_true, hiff]
              exact ⟨fun ⟨hi, _⟩ => hi hb_c, fun h => ⟨fun _ => h, fun hn => False.elim (hn hb_c)⟩⟩
            have hih := ihq (fun t ht => hQ' t (by simp [ht]))
            simp only [polyCoeff, List.map_cons, List.filter_cons, hbeq] at hih ⊢
            by_cases ha1 : a.2 = M1 ++ [cut]
            · simp only [ha1, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hih ⊢
              cases hb2 : b.2 == cut :: M2 <;> simp [hih] <;> grind
            · simp only [ha1, beq_eq_false_iff_ne.mpr ha1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hih ⊢
              exact hih
        rw [hmap Q (fun t ht => ⟨(hQ t ht).1, (hQ t ht).2, hyes t ht⟩)]
        simp only [polyCoeff, List.filter_cons]
        by_cases ha1 : a.2 = M1 ++ [cut]
        · simp only [ha1, beq_self_eq_true, ↓reduceIte, List.foldr_cons]; grind
        · simp only [ha1, beq_eq_false_iff_ne.mpr ha1, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact hmul P hP

private theorem split_left_run (R : List Int) (hne : R ≠ []) (hinc : StrictlyIncreasing R) :
    ∃ (p : Int) (r : Nat) (rest : List Int),
      1 ≤ r ∧ R = contigRun p r ++ rest ∧
      StrictlyIncreasing rest ∧
      (∀ q rs, rest = q :: rs → p + (r : Int) + 1 ≤ q) := by
  induction R with
  | nil => exact False.elim (hne rfl)
  | cons p xs ih =>
    cases xs with
    | nil =>
      exact ⟨p, 1, [], by omega, rfl, trivial, fun _ _ h => by cases h⟩
    | cons q ys =>
      by_cases hconsec : q = p + 1
      · subst hconsec
        obtain ⟨p', r', rest, hr', heq, hri, hgap⟩ := ih (by simp) (strictlyIncreasing_tail hinc)
        have hp' : p' = p + 1 := by
          cases r' with
          | zero => omega
          | succ _ => simp [contigRun] at heq; exact heq.1.symm
        subst hp'
        refine ⟨p, r' + 1, rest, by omega, by simp [contigRun, heq], hri, fun q' rs h => ?_⟩
        have := hgap q' rs h; omega
      · refine ⟨p, 1, q :: ys, by omega, rfl, strictlyIncreasing_tail hinc, fun q' rs h => ?_⟩
        simp at h; obtain ⟨rfl, _⟩ := h; have := hinc.1; omega

private theorem exists_nonzero_step_mask_aux (n : Nat) :
    ∀ (R : List Int), R.length = n → R ≠ [] → StrictlyIncreasing R →
    ∃ (M : List Int) (p : Int),
      R.head? = some p ∧ StrictlyIncreasing M ∧ (p - 1) ∈ M ∧
      (∀ q ∈ M, p - 1 ≤ q) ∧
      (∀ q ∈ M, ∃ s ∈ R, p - 1 ≤ q ∧ q ≤ s + 1) ∧
      M.length ≤ R.length ∧
      polyCoeff (fullStepPoly R) M ≠ 0 ∧
      (¬ PairGap3 R → M.length < R.length) := by
  refine Nat.strongRecOn n <| fun n ih R hlen hne hinc => by
    obtain ⟨p, r, rest, hr1, hReq, hri, hgap⟩ := split_left_run R hne hinc
    have hheadR : R.head? = some p := by
      rw [hReq]; cases r with | zero => omega | succ _ => rfl
    have hlenR : R.length = r + rest.length := by
      rw [hReq, List.length_append, contigRun_length]
    obtain ⟨hAC, hBD⟩ := run_AC_BD_sq r hr1 p
    have hpow_pos : (0 : Int) < (2 : Int) ^ r := Int.pow_pos (by decide)
    have hAC_nz : polyCoeff (fullStepPoly (contigRun p r)) [p - 1] ≠ 0 ∨
        polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p] ≠ 0 := by
      by_cases h1 : polyCoeff (fullStepPoly (contigRun p r)) [p - 1] = 0
      · right; intro h2; rw [h1, h2] at hAC; simp at hAC; omega
      · exact Or.inl h1
    have hBD_nz : polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p + (r : Int)] ≠ 0 ∨
        polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p, p + (r : Int)] ≠ 0 := by
      by_cases h1 : polyCoeff (fullStepPoly (contigRun p r)) [p - 1, p + (r : Int)] = 0
      · right; intro h2; rw [h1, h2] at hBD; simp at hBD; omega
      · exact Or.inl h1
    have hP_bd : ∀ t ∈ fullStepPoly (contigRun p r),
        StrictlyIncreasing t.2 ∧ ∀ x ∈ t.2, p - 1 ≤ x ∧ x ≤ p + (r : Int) := by
      intro t ht
      obtain ⟨hi, hlo, hhi⟩ := (fullStepPoly_spec (contigRun p r) (contigRun_inc p r)).1 t ht
      refine ⟨hi, fun x hx => ⟨(hlo p (contigRun_head p r hr1)).2 x hx, ?_⟩⟩
      obtain ⟨s, hs, hxs⟩ := hhi x hx
      have := (contigRun_mem_iff p r s).mp hs; omega
    cases hrest : rest with
    | nil =>
      rw [hrest, List.append_nil] at hReq
      have hrun_eq : R = contigRun p r := hReq
      have hlen_eq : R.length = r := by rw [hrun_eq, contigRun_length]
      cases r with
      | zero => omega
      | succ r1 =>
        cases r1 with
        | zero =>
          have hR1 : R = [p] := by simpa [contigRun] using hrun_eq
          refine ⟨[p - 1], p, hheadR, trivial, by simp,
            fun q hq => by simp at hq; omega,
            fun q hq => ⟨p, by simp [hR1], by simp at hq; omega⟩,
            by simp [hlen_eq], ?_, fun hnp => False.elim (hnp (by rw [hR1]; exact .single p))⟩
          rw [hrun_eq, (run1_coeffs p).1]; decide
        | succ r2 =>
          cases r2 with
          | zero =>
            have hR2 : R = [p, p + 1] := by simpa [contigRun] using hrun_eq
            have hA0 : polyCoeff (fullStepPoly (contigRun p 2)) [p - 1] = 0 := (run2_coeffs_AB p).1
            have hC_nz : polyCoeff (fullStepPoly (contigRun p 2)) [p - 1, p] ≠ 0 := by
              rcases hAC_nz with h1 | h2; exact False.elim (h1 hA0); exact h2
            refine ⟨[p - 1, p], p, hheadR, by simp [StrictlyIncreasing]; omega, by simp,
              fun q hq => by simp at hq; omega,
              fun q hq => ⟨p + 1, by simp [hR2], by simp at hq; omega⟩,
              by simp [hlen_eq], by rw [hrun_eq]; exact hC_nz,
              fun hnp => False.elim (hnp (by rw [hR2]; exact .pair p))⟩
          | succ r3 =>
            rcases hAC_nz with hA_nz | hC_nz
            · refine ⟨[p - 1], p, hheadR, trivial, by simp,
                fun q hq => by simp at hq; omega,
                fun q hq => ⟨p, by rw [hrun_eq]; exact (contigRun_mem_iff p (r3 + 3) p).mpr (by omega), by simp at hq; omega⟩,
                by simp [hlen_eq], by rw [hrun_eq]; exact hA_nz, fun _ => by simp [hlen_eq]⟩
            · refine ⟨[p - 1, p], p, hheadR, by simp [StrictlyIncreasing]; omega, by simp,
                fun q hq => by simp at hq; omega,
                fun q hq => ⟨p, by rw [hrun_eq]; exact (contigRun_mem_iff p (r3 + 3) p).mpr (by omega), by simp at hq; omega⟩,
                by simp [hlen_eq], by rw [hrun_eq]; exact hC_nz, fun _ => by simp [hlen_eq]⟩
    | cons q rs =>
      have hq_ge : p + (r : Int) + 1 ≤ q := hgap q rs hrest
      have hrest_inc : StrictlyIncreasing (q :: rs) := by rwa [← hrest]
      obtain ⟨M2, q', hq', hM2_inc, hM2_m, hM2_min, hM2_bd, hM2_len, hM2_nz, hM2_strict⟩ :=
        ih (q :: rs).length (by rw [← hlen, hlenR, hrest]; omega) (q :: rs) rfl (by simp) hrest_inc
      simp at hq'; subst hq'
      have hlt_12 : ∀ a ∈ contigRun p r, ∀ b ∈ q :: rs, a < b := by
        intro a ha b hb
        have := (contigRun_mem_iff p r a).mp ha
        have hb_ge : q ≤ b := by
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb'
          · omega
          · have := strictlyIncreasing_head_lt hrest_inc b hb'; omega
        omega
      have hQ_spec := (fullStepPoly_spec (q :: rs) hrest_inc).1
      have hQ_bd : ∀ t ∈ fullStepPoly (q :: rs), StrictlyIncreasing t.2 ∧ ∀ y ∈ t.2, q - 1 ≤ y :=
        fun t ht => ⟨(hQ_spec t ht).1, ((hQ_spec t ht).2.1 q rfl).2⟩
      have hcoeff_ev : ∀ M : List Int, StrictlyIncreasing M →
          polyCoeff (fullStepPoly R) M =
            polyCoeff (mulWalshNorm (fullStepPoly (contigRun p r)) (fullStepPoly (q :: rs))) M := by
        intro M hM
        rw [hReq, hrest]
        have hmx_R : ∃ hi : Int, (∀ s ∈ contigRun p r ++ q :: rs, s ≤ hi) ∧
            (∀ t ∈ fullStepPoly (contigRun p r ++ q :: rs), ∀ x ∈ t.2, p - 1 ≤ x ∧ x ≤ hi + 1) := by
          have hlast : ∀ (L : List Int), L ≠ [] → ∃ hi ∈ L, ∀ x ∈ L, x ≤ hi := by
            intro L; induction L with
            | nil => intro h; exact False.elim (h rfl)
            | cons a as iha =>
              intro _; cases as with
              | nil => exact ⟨a, by simp, fun x hx => by simp at hx; omega⟩
              | cons b bs =>
                obtain ⟨hi, hhi, hle⟩ := iha (by simp)
                by_cases h : a ≤ hi
                · exact ⟨hi, by simp [hhi], fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'; exact h; exact hle x hx'⟩
                · exact ⟨a, by simp, fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'; omega; have := hle x hx'; omega⟩
          obtain ⟨hi, _, hle⟩ := hlast (contigRun p r ++ q :: rs) (by simp)
          refine ⟨hi, hle, fun t ht x hx => ?_⟩
          have hsp := (fullStepPoly_spec _ (strictlyIncreasing_append (contigRun_inc p r) hrest_inc hlt_12)).1 t ht
          have hhd : (contigRun p r ++ q :: rs).head? = some p := by
            cases r with | zero => omega | succ _ => rfl
          refine ⟨(hsp.2.1 p hhd).2 x hx, ?_⟩
          obtain ⟨s, hs, hxs⟩ := hsp.2.2 x hx
          have := hle s hs; omega
        obtain ⟨hi, hle, hbd1⟩ := hmx_R
        let offW : Int := min (p - 1) (M.foldr min (p - 1))
        let hiW : Int := max (hi + 1) (M.foldr max (hi + 1))
        let wW : Nat := (hiW - offW + 1).toNat
        have hM_in : ∀ x ∈ M, offW ≤ x ∧ x < offW + (wW : Int) := by
          intro x hx
          have hmin_le : ∀ (L : List Int) (d : Int), x ∈ L → L.foldr min d ≤ x := by
            intro L d; induction L with
            | nil => intro h; cases h
            | cons a as iha =>
              intro h; simp only [List.mem_cons, List.foldr_cons] at h ⊢
              rcases h with rfl | h'; omega; have := iha h'; omega
          have hmax_ge : ∀ (L : List Int) (d : Int), x ∈ L → x ≤ L.foldr max d := by
            intro L d; induction L with
            | nil => intro h; cases h
            | cons a as iha =>
              intro h; simp only [List.mem_cons, List.foldr_cons] at h ⊢
              rcases h with rfl | h'; omega; have := iha h'; omega
          have := hmin_le M (p - 1) hx; have := hmax_ge M (hi + 1) hx; omega
        have hmul_in : ∀ t ∈ mulWalshNorm (fullStepPoly (contigRun p r)) (fullStepPoly (q :: rs)),
            StrictlyIncreasing t.2 ∧ ∀ x ∈ t.2, offW ≤ x ∧ x < offW + (wW : Int) := by
          intro t ht; simp only [mulWalshNorm, List.mem_flatMap, List.mem_map] at ht
          obtain ⟨a, ha, b, hb, rfl⟩ := ht
          obtain ⟨ha_i, ha_b⟩ := hP_bd a ha
          obtain ⟨hb_i, hb_l⟩ := hQ_bd b hb
          obtain ⟨hsd_i, hsd_m⟩ := mem_symDiffSorted_and_inc a.2 b.2 ha_i hb_i
          refine ⟨hsd_i, fun x hx => ?_⟩
          rcases (hsd_m x).mp hx with ⟨h1, _⟩ | ⟨h2, _⟩
          · have := ha_b x h1
            have hpr : p ≤ hi := hle p (List.mem_append.mpr (Or.inl ((contigRun_mem_iff p r p).mpr (by omega))))
            have hrr : p + (r : Int) - 1 ≤ hi :=
              hle (p + (r : Int) - 1) (List.mem_append.mpr (Or.inl ((contigRun_mem_iff p r _).mpr (by omega))))
            omega
          · have h1 := hb_l x h2
            obtain ⟨s, hs, hxs⟩ := (hQ_spec b hb).2.2 x h2
            have := hle s (by simp [hs]); omega
        exact polyCoeff_eq_of_eval_eq _ _ M wW offW
          (fun t ht => ⟨(fullStepPoly_spec _ (strictlyIncreasing_append (contigRun_inc p r) hrest_inc hlt_12)).1 t ht |>.1,
            fun x hx => by have := hbd1 t ht x hx; omega⟩)
          hmul_in hM hM_in
          (fullStepPoly_append (contigRun p r) (q :: rs) (contigRun_inc p r) hrest_inc hlt_12)
      by_cases htouch : q = p + (r : Int) + 1
      · -- Overlap at the single site cut := p + r = q - 1!
        let cut : Int := p + (r : Int)
        have hcut_eq : q - 1 = cut := by omega
        have hM2_cons : ∃ M2', M2 = cut :: M2' ∧ StrictlyIncreasing M2' ∧ ∀ y ∈ M2', cut < y := by
          have hcm : cut ∈ M2 := by rwa [← hcut_eq]
          cases M2 with
          | nil => cases hcm
          | cons a as =>
            have ha_ge : cut ≤ a := by
              have := hM2_min a (by simp); omega
            have ha_eq : a = cut := by
              rcases List.mem_cons.mp hcm with rfl | hin
              · rfl
              · have := strictlyIncreasing_head_lt hM2_inc cut hin; omega
            subst ha_eq
            exact ⟨as, rfl, strictlyIncreasing_tail hM2_inc, fun y hy => strictlyIncreasing_head_lt hM2_inc y hy⟩
        obtain ⟨M2', rfl, hM2'_i, hM2'_gt⟩ := hM2_cons
        have hQ_has_cut : ∀ t ∈ fullStepPoly (q :: rs), cut ∈ t.2 :=
          fun t ht => hcut_eq ▸ ((hQ_spec t ht).2.1 q rfl).1
        have hsplit : ∀ (M1 : List Int), StrictlyIncreasing M1 → (∀ x ∈ M1, x < cut) →
            polyCoeff (fullStepPoly R) (M1 ++ M2') =
              polyCoeff (fullStepPoly (contigRun p r)) (M1 ++ [cut]) *
                polyCoeff (fullStepPoly (q :: rs)) (cut :: M2') := by
          intro M1 hM1_i hM1_lt
          have hM_i := strictlyIncreasing_append hM1_i hM2'_i
            (fun x hx y hy => Int.lt_trans (hM1_lt x hx) (hM2'_gt y hy))
          rw [hcoeff_ev (M1 ++ M2') hM_i]
          have hsp := polyCoeff_mulWalshNorm_split (fullStepPoly (contigRun p r))
            (fullStepPoly (q :: rs)) cut M1 M2' (M1 ++ M2')
            (fun t ht => ⟨(hP_bd t ht).1, fun x hx => (hP_bd t ht).2 x hx |>.2⟩)
            (fun t ht => ⟨(hQ_bd t ht).1, fun y hy => hcut_eq ▸ (hQ_bd t ht).2 y hy⟩)
            ⟨hM1_i, hM1_lt⟩ ⟨hM2'_i, hM2'_gt⟩ (Or.inr ⟨rfl, hQ_has_cut⟩)
          have hnot_all : ¬ (∀ t ∈ fullStepPoly (q :: rs), cut ∉ t.2) := by
            intro hn
            have hz := polyCoeff_eq_zero_of_not_mem (fullStepPoly (q :: rs)) (cut :: M2')
              (fun t ht heq => hn t ht (by rw [heq]; simp))
            exact hM2_nz hz
          rw [ite_eq_right hnot_all] at hsp
          exact hsp
        have huse_M1 : ∀ (M1 : List Int), StrictlyIncreasing M1 → (p - 1) ∈ M1 →
            (∀ x ∈ M1, p - 1 ≤ x ∧ x ≤ p) → M1.length ≤ 2 →
            M1.length ≤ r →
            polyCoeff (fullStepPoly (contigRun p r)) (M1 ++ [cut]) ≠ 0 →
            ∃ (M : List Int) (p' : Int),
              R.head? = some p' ∧ StrictlyIncreasing M ∧ (p' - 1) ∈ M ∧
              (∀ y ∈ M, p' - 1 ≤ y) ∧
              (∀ y ∈ M, ∃ s ∈ R, p' - 1 ≤ y ∧ y ≤ s + 1) ∧
              M.length ≤ R.length ∧
              polyCoeff (fullStepPoly R) M ≠ 0 ∧
              (¬ PairGap3 R → M.length < R.length) := by
          intro M1 hM1_i hM1_m hM1_b hM1_le2 hM1_ler hM1_nz
          refine ⟨M1 ++ M2', p, hheadR,
            strictlyIncreasing_append hM1_i hM2'_i
              (fun x hx y hy => by have := (hM1_b x hx).2; have := hM2'_gt y hy; omega),
            List.mem_append.mpr (Or.inl hM1_m), ?_, ?_, ?_, ?_, ?_⟩
          · intro y hy; rcases List.mem_append.mp hy with h1 | h2
            · exact (hM1_b y h1).1
            · have := hM2'_gt y h2; omega
          · intro y hy
            rcases List.mem_append.mp hy with h1 | h2
            · refine ⟨p, by rw [hReq]; exact List.mem_append.mpr (Or.inl ((contigRun_mem_iff p r p).mpr (by omega))),
                (hM1_b y h1).1, by have := (hM1_b y h1).2; omega⟩
            · obtain ⟨s, hs, h1, h2'⟩ := hM2_bd y (by simp [h2])
              exact ⟨s, by rw [hReq, hrest]; exact List.mem_append.mpr (Or.inr hs), by have := hM2'_gt y h2; omega, h2'⟩
          · simp only [List.length_append, List.length_cons, hlenR, hrest] at hM2_len ⊢; omega
          · rw [hsplit M1 hM1_i (fun x hx => by have := (hM1_b x hx).2; omega)]
            intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2
            · exact hM1_nz h1
            · exact hM2_nz h2
          · intro _
            simp only [List.length_append, List.length_cons, hlenR, hrest] at hM2_len ⊢
            omega
        by_cases hB1 : r = 1
        · subst hB1
          have hB_nz : polyCoeff (fullStepPoly (contigRun p 1)) [p - 1, p + 1] ≠ 0 := by
            rw [(run1_coeffs p).2.2.1]; decide
          exact huse_M1 [p - 1] trivial (by simp) (fun x hx => by simp at hx; omega) (by simp) (by simp) (by simpa [cut] using hB_nz)
        · by_cases hB2 : r = 2
          · subst hB2
            have hB2_nz : polyCoeff (fullStepPoly (contigRun p 2)) [p - 1, p + 2] ≠ 0 := by
              rw [(run2_coeffs_AB p).2]; decide
            exact huse_M1 [p - 1] trivial (by simp) (fun x hx => by simp at hx; omega) (by simp) (by omega) (by simpa [cut] using hB2_nz)
          · rcases hBD_nz with hB_nz | hD_nz
            · exact huse_M1 [p - 1] trivial (by simp) (fun x hx => by simp at hx; omega) (by simp) (by simp; omega) hB_nz
            · exact huse_M1 [p - 1, p] (by simp [StrictlyIncreasing]; omega) (by simp)
                (fun x hx => by simp at hx; omega) (by simp) (by simp; omega) hD_nz
      · -- Disjoint gap >= 2 between run and rest: ZERO overlap at cut := p + r!
        have hgap2 : p + (r : Int) + 2 ≤ q := by omega
        let cut : Int := p + (r : Int)
        have hQ_nocut : ∀ t ∈ fullStepPoly (q :: rs), cut ∉ t.2 :=
          fun t ht hin => by have := (hQ_bd t ht).2 cut hin; omega
        have hsplit : ∀ (M1 : List Int), StrictlyIncreasing M1 → (∀ x ∈ M1, x < cut) →
            polyCoeff (fullStepPoly R) (M1 ++ M2) =
              polyCoeff (fullStepPoly (contigRun p r)) M1 * polyCoeff (fullStepPoly (q :: rs)) M2 := by
          intro M1 hM1_i hM1_lt
          have hM2_gt : ∀ y ∈ M2, cut < y := fun y hy => by
            obtain ⟨_, _, h1, _⟩ := hM2_bd y hy; omega
          have hM_i := strictlyIncreasing_append hM1_i hM2_inc
            (fun x hx y hy => Int.lt_trans (hM1_lt x hx) (hM2_gt y hy))
          rw [hcoeff_ev (M1 ++ M2) hM_i]
          have hsp := polyCoeff_mulWalshNorm_split (fullStepPoly (contigRun p r))
            (fullStepPoly (q :: rs)) cut M1 M2 (M1 ++ M2)
            (fun t ht => ⟨(hP_bd t ht).1, fun x hx => (hP_bd t ht).2 x hx |>.2⟩)
            (fun t ht => ⟨(hQ_bd t ht).1, fun y hy => by have := (hQ_bd t ht).2 y hy; omega⟩)
            ⟨hM1_i, hM1_lt⟩ ⟨hM2_inc, hM2_gt⟩ (Or.inl ⟨rfl, hQ_nocut⟩)
          rw [ite_eq_left hQ_nocut] at hsp
          exact hsp
        have huse_M1 : ∀ (M1 : List Int), StrictlyIncreasing M1 → (p - 1) ∈ M1 →
            (∀ x ∈ M1, p - 1 ≤ x ∧ x ≤ p) → M1.length ≤ r →
            polyCoeff (fullStepPoly (contigRun p r)) M1 ≠ 0 →
            ((¬ PairGap3 R → M1.length < r ∨ ¬ PairGap3 (q :: rs))) →
            ∃ (M : List Int) (p' : Int),
              R.head? = some p' ∧ StrictlyIncreasing M ∧ (p' - 1) ∈ M ∧
              (∀ y ∈ M, p' - 1 ≤ y) ∧
              (∀ y ∈ M, ∃ s ∈ R, p' - 1 ≤ y ∧ y ≤ s + 1) ∧
              M.length ≤ R.length ∧
              polyCoeff (fullStepPoly R) M ≠ 0 ∧
              (¬ PairGap3 R → M.length < R.length) := by
          intro M1 hM1_i hM1_m hM1_b hM1_ler hM1_nz hstr
          have hM2_gt : ∀ y ∈ M2, cut < y := fun y hy => by
            obtain ⟨_, _, h1, _⟩ := hM2_bd y hy; omega
          refine ⟨M1 ++ M2, p, hheadR,
            strictlyIncreasing_append hM1_i hM2_inc
              (fun x hx y hy => by have := (hM1_b x hx).2; have := hM2_gt y hy; omega),
            List.mem_append.mpr (Or.inl hM1_m), ?_, ?_, ?_, ?_, ?_⟩
          · intro y hy; rcases List.mem_append.mp hy with h1 | h2
            · exact (hM1_b y h1).1
            · have := hM2_gt y h2; omega
          · intro y hy
            rcases List.mem_append.mp hy with h1 | h2
            · refine ⟨p, by rw [hReq]; exact List.mem_append.mpr (Or.inl ((contigRun_mem_iff p r p).mpr (by omega))),
                (hM1_b y h1).1, by have := (hM1_b y h1).2; omega⟩
            · obtain ⟨s, hs, h1, h2'⟩ := hM2_bd y h2
              exact ⟨s, by rw [hReq, hrest]; exact List.mem_append.mpr (Or.inr hs), by have := hM2_gt y h2; omega, h2'⟩
          · simp only [List.length_append, hlenR, hrest]; omega
          · rw [hsplit M1 hM1_i (fun x hx => by have := (hM1_b x hx).2; omega)]
            intro h0; rcases Int.mul_eq_zero.mp h0 with h1 | h2
            · exact hM1_nz h1
            · exact hM2_nz h2
          · intro hnp
            simp only [List.length_append, hlenR, hrest]
            rcases hstr hnp with hlt1 | hnp2
            · omega
            · have := hM2_strict hnp2; omega
        by_cases hR1 : r = 1
        · subst hR1
          have hA1 : polyCoeff (fullStepPoly (contigRun p 1)) [p - 1] ≠ 0 := by
            rw [(run1_coeffs p).1]; decide
          exact huse_M1 [p - 1] trivial (by simp) (fun x hx => by simp at hx; omega) (by simp) hA1
            (fun hnp => Or.inr (fun hg2 => hnp (by rw [hReq, hrest]; exact .consSingle p q rs (by omega) hg2)))
        · by_cases hR2 : r = 2
          · subst hR2
            have hA0 : polyCoeff (fullStepPoly (contigRun p 2)) [p - 1] = 0 := (run2_coeffs_AB p).1
            have hC2 : polyCoeff (fullStepPoly (contigRun p 2)) [p - 1, p] ≠ 0 := by
              rcases hAC_nz with h1 | h2; exact False.elim (h1 hA0); exact h2
            exact huse_M1 [p - 1, p] (by simp [StrictlyIncreasing]; omega) (by simp)
              (fun x hx => by simp at hx; omega) (by simp) hC2
              (fun hnp => Or.inr (fun hg2 => hnp (by rw [hReq, hrest]; exact .consPair p q rs (by omega) hg2)))
          · rcases hAC_nz with hA_nz | hC_nz
            · exact huse_M1 [p - 1] trivial (by simp) (fun x hx => by simp at hx; omega) (by simp; omega) hA_nz
                (fun _ => Or.inl (by simp; omega))
            · exact huse_M1 [p - 1, p] (by simp [StrictlyIncreasing]; omega) (by simp)
                (fun x hx => by simp at hx; omega) (by simp; omega) hC_nz
                (fun _ => Or.inl (by simp; omega))

private theorem exists_nonzero_step_mask (R : List Int) (hne : R ≠ [])
    (hinc : StrictlyIncreasing R) :
    ∃ (M : List Int) (p : Int),
      R.head? = some p ∧ StrictlyIncreasing M ∧ (p - 1) ∈ M ∧
      (∀ q ∈ M, p - 1 ≤ q) ∧
      (∀ q ∈ M, ∃ s ∈ R, p - 1 ≤ q ∧ q ≤ s + 1) ∧
      M.length ≤ R.length ∧
      polyCoeff (fullStepPoly R) M ≠ 0 ∧
      (¬ PairGap3 R → M.length < R.length) :=
  exists_nonzero_step_mask_aux R.length R rfl hne hinc

/-- Exact classification of monomial zero columns: a nonempty strictly increasing site list `R`
inside `[0, m)` produces a zero Walsh column across all coefficients of Hamming weight below
`R.length` if and only if `PairGap3 R` holds. -/
theorem pairGap3_iff_zero_walsh_column {m : Nat} {R : List Int} (hne : R ≠ [])
    (hinc : StrictlyIncreasing R) (hbd : ∀ p ∈ R, 0 ≤ p ∧ p < (m : Int)) :
    (∀ mask : Int → Bool, maskWeight (m + 2) mask (-1) < R.length →
      walshInner (coboundaryVec 0 (spinProdVec m R)) mask (-1) = 0) ↔ PairGap3 R := by
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hnp
    obtain ⟨M, p, hheadR, hM_inc, hM_p, _, hM_bd, _, hM_nz, hM_strict⟩ :=
      exists_nonzero_step_mask R hne hinc
    have hM_lt : M.length < R.length := hM_strict hnp
    have hM_dom : ∀ q ∈ M, (-1 : Int) ≤ q ∧ q < (-1 : Int) + (m + 2 : Nat) := by
      intro q hq
      obtain ⟨s, hs, h1, h2⟩ := hM_bd q hq
      have hp_bd : 0 ≤ p ∧ p < (m : Int) := by
        cases hR : R with
        | nil => exact False.elim (hne hR)
        | cons a _ => simp [hR] at hheadR; subst hheadR; exact hbd a (by simp [hR])
      have := hbd s hs; omega
    let mask : Int → Bool := fun x => decide (x ∈ M)
    have hwt : maskWeight (m + 2) mask (-1) ≤ M.length := by
      have hgen : ∀ (w : Nat) (o : Int) (L : List Int), StrictlyIncreasing L →
          maskWeight w (fun x => decide (x ∈ L)) o ≤ L.length := by
        intro w; induction w with
        | zero => intro _ _ _; simp [maskWeight]
        | succ w ihw =>
          intro o L hLi; simp only [maskWeight]
          by_cases hm : o ∈ L
          · have hcg : maskWeight w (fun x => decide (x ∈ L)) (o + 1) =
                maskWeight w (fun x => decide (x ∈ L.erase o)) (o + 1) := by
              have hc : ∀ (k : Nat) (o' : Int), o < o' →
                  maskWeight k (fun x => decide (x ∈ L)) o' =
                  maskWeight k (fun x => decide (x ∈ L.erase o)) o' := by
                intro k o' ho'; induction k generalizing o' with
                | zero => rfl
                | succ _ ihk =>
                  have hne_o : o' ≠ o := by omega
                  simp only [maskWeight, List.mem_erase_of_ne hne_o, ihk (o' + 1) (by omega)]
              exact hc w (o + 1) (by omega)
            have hle := ihw (o + 1) (L.erase o) (strictlyIncreasing_erase hLi o)
            have hlen_e : (L.erase o).length + 1 = L.length := by
              have := List.length_erase_of_mem hm; have := List.length_pos_of_mem hm; omega
            rw [ite_eq_left (by simp [hm]), hcg]; omega
          · rw [ite_eq_right (by simp [hm])]
            exact Nat.le_trans (Nat.zero_add _ ▸ ihw (o + 1) L hLi) (Nat.le_refl _)
      exact hgen (m + 2) (-1) M hM_inc
    have hzero := hall mask (Nat.lt_of_le_of_lt hwt hM_lt)
    have hscaled : (2 : Int) ^ R.length *
        walshInner (coboundaryVec 0 (spinProdVec m R)) mask (-1) = 0 := by
      rw [hzero, Int.mul_zero]
    rw [walshInner_eq_walshObsSum, ← walshObsSum_const_mul] at hscaled
    have hpm_not_R : p - 1 ∉ R := by
      cases hR : R with
      | nil => exact False.elim (hne hR)
      | cons a as =>
        simp [hR] at hheadR; subst hheadR
        intro hin; simp only [List.mem_cons] at hin
        rcases hin with h | h'
        · omega
        · have := strictlyIncreasing_head_lt (hR ▸ hinc) (a - 1) h'; omega
    have hsub_zero : walshObsSum (fun r => spinProd R r) mask (m + 2) (-1) = 0 :=
      walshObsSum_flip_zero (fun r => spinProd R r) (p - 1) mask (m + 2) (-1)
        (hM_dom (p - 1) hM_p) (by simp [mask, hM_p])
        (fun r => by rw [spinProd_upd_not_mem R r (p - 1) false hpm_not_R,
                         spinProd_upd_not_mem R r (p - 1) true hpm_not_R])
    have hev_sp : ∀ row : Int → Bool, Vec.eval (spinProdVec m R) row 0 = spinProd R row := by
      intro row
      have hev_m : ∀ {w : Nat} (u v : Vec w) (o : Int),
          Vec.eval (vecMul u v) row o = Vec.eval u row o * Vec.eval v row o := by
        intro w u v o; induction w generalizing o with
        | zero => cases u; cases v; rfl
        | succ _ ih => cases u; cases v; simp only [vecMul, Vec.eval]; cases row o <;> exact ih ..
      have hev_s : ∀ (w : Nat) (o q : Int), o ≤ q ∧ q < o + w →
          Vec.eval (singleSpinAt w o q) row o = spin (row q) := by
        intro w o q hq; induction w generalizing o with
        | zero => omega
        | succ w ih =>
          simp only [singleSpinAt]
          by_cases h : o = q
          · subst h; simp only [↓reduceIte, Vec.eval, spin]; cases row o <;> simp [eval_constVec]
          · simp only [h, ↓reduceIte, Vec.eval]; cases row o <;> exact ih (o + 1) (by omega)
      have hgen : ∀ (L : List Int), (∀ q ∈ L, 0 ≤ q ∧ q < (m : Int)) →
          Vec.eval (spinProdVecAt m 0 L) row 0 = spinProd L row := by
        intro L; induction L with
        | nil => intro _; simp [spinProdVecAt, eval_constVec, spinProd]
        | cons q qs ih =>
          intro hL; simp only [spinProdVecAt, hev_m, hev_s m 0 q (by have := hL q (by simp); omega),
            ih (fun x hx => hL x (by simp [hx])), spinProd, List.foldr_cons]
      exact hgen R hbd
    have hfun : (fun r => (2 : Int) ^ R.length * Vec.eval (coboundaryVec 0 (spinProdVec m R)) r (-1)) =
        (fun r => WalshPoly.eval (fullStepPoly R) r - (2 : Int) ^ R.length * spinProd R r) := by
      funext r
      rw [eval_coboundaryVec, Int.zero_mul, Int.zero_add,
          hev_sp (stepCfg r), hev_sp r, (fullStepPoly_spec R hinc).2 r]
      grind
    rw [hfun, walshObsSum_sub, walshObsSum_const_mul, hsub_zero, Int.mul_zero, Int.sub_zero] at hscaled
    have hfp_dom : ∀ t ∈ fullStepPoly R, StrictlyIncreasing t.2 ∧
        ∀ x ∈ t.2, (-1 : Int) ≤ x ∧ x < (-1 : Int) + (m + 2 : Nat) := by
      intro t ht
      obtain ⟨hi, hlo, hhi⟩ := (fullStepPoly_spec R hinc).1 t ht
      refine ⟨hi, fun x hx => ?_⟩
      have hp_bd : 0 ≤ p := by
        cases hR : R with
        | nil => exact False.elim (hne hR)
        | cons a _ => simp [hR] at hheadR; subst hheadR; exact (hbd a (by simp [hR])).1
      have := (hlo p hheadR).2 x hx
      obtain ⟨s, hs, hxs⟩ := hhi x hx
      have := hbd s hs; omega
    have hmatch : walshObsSum (fun r => WalshPoly.eval (fullStepPoly R) r) mask (m + 2) (-1) =
        (2 : Int) ^ (m + 2) * polyCoeff (fullStepPoly R) M := by
      have hws : ∀ (S : WalshPoly), (∀ t ∈ S, StrictlyIncreasing t.2 ∧
          ∀ x ∈ t.2, (-1 : Int) ≤ x ∧ x < (-1 : Int) + (m + 2 : Nat)) →
          walshObsSum (fun r => WalshPoly.eval S r) mask (m + 2) (-1) =
            (2 : Int) ^ (m + 2) * polyCoeff S M := by
        intro S; induction S with
        | nil =>
          intro _
          have hz : ∀ (k : Nat) (o : Int), walshObsSum (fun _ => 0) mask k o = 0 := by
            intro k o; induction k generalizing o with
            | zero => rfl
            | succ _ ihk => simp only [walshObsSum, ihk]; cases mask o <;> grind
          simp [WalshPoly.eval, polyCoeff, hz]
        | cons t rs ih =>
          intro hS; obtain ⟨ht_i, ht_b⟩ := hS t (by simp)
          change walshObsSum (fun r => t.1 * spinProd t.2 r + WalshPoly.eval rs r) mask (m + 2) (-1) = _
          rw [walshObsSum_add, walshObsSum_const_mul, ih (fun u hu => hS u (by simp [hu]))]
          by_cases heq : t.2 = M
          · subst heq; rw [walshObsSum_match_spinProd t.2 (m + 2) (-1) ht_i ht_b]
            simp only [polyCoeff, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.foldr_cons]; grind
          · have hz : walshObsSum (fun r => spinProd t.2 r) mask (m + 2) (-1) = 0 := by
              by_cases hsub : ∀ x ∈ t.2, x ∈ M
              · have hnot : ∃ q ∈ M, q ∉ t.2 := Classical.byContradiction (fun hall =>
                  heq (eq_of_strictlyIncreasing_mem_iff ht_i hM_inc (fun x =>
                    ⟨hsub x, fun hx => Classical.byContradiction (fun hn => hall ⟨x, hx, hn⟩)⟩)))
                obtain ⟨q, hqM, hqt⟩ := hnot
                exact walshObsSum_flip_zero (fun r => spinProd t.2 r) q mask (m + 2) (-1)
                  (hM_dom q hqM) (by simp [mask, hqM])
                  (fun r => by rw [spinProd_upd_not_mem t.2 r q false hqt, spinProd_upd_not_mem t.2 r q true hqt])
              · have hex : ∃ q ∈ t.2, q ∉ M := Classical.byContradiction (fun hall =>
                  hsub (fun x hx => Classical.byContradiction (fun hn => hall ⟨x, hx, hn⟩)))
                obtain ⟨q, hqt, hqM⟩ := hex
                exact walshObsSum_flip_spinProd t.2 q mask (m + 2) (-1) hqt ht_i (ht_b q hqt) (by simp [mask, hqM])
            rw [hz, Int.mul_zero, Int.zero_add]
            simp only [polyCoeff, List.filter_cons, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
      exact hws (fullStepPoly R) hfp_dom
    rw [hmatch] at hscaled
    have hpow : (0 : Int) < (2 : Int) ^ (m + 2) := Int.pow_pos (by decide)
    rcases Int.mul_eq_zero.mp hscaled with h1 | h2
    · omega
    · exact hM_nz h2
  · intro hg mask hw
    exact pairGap3_zero_walsh_column hg hbd mask hw

/-! ## 4. Non-monomial binomial-cluster syzygies (`ClusterGap3`) -/

/-- Elementary building block for non-monomial Walsh order-preserving potentials:
a singleton `z_p`, an adjacent pair `z_p z_{p+1}`, or the binomial cluster
`z_p z_{p+2} + z_p z_{p+1} z_{p+2}`. -/
inductive ClusterBlock
  | single (p : Int)
  | pair (p : Int)
  | binom3 (p : Int)

/-- Leftmost active site of a `ClusterBlock`. -/
def ClusterBlock.leftSite : ClusterBlock → Int
  | .single p => p
  | .pair p => p
  | .binom3 p => p

/-- Rightmost active site of a `ClusterBlock`. -/
def ClusterBlock.rightSite : ClusterBlock → Int
  | .single p => p
  | .pair p => p + 1
  | .binom3 p => p + 2

/-- Guaranteed Walsh order contribution of a `ClusterBlock`. -/
def ClusterBlock.order : ClusterBlock → Nat
  | .single _ => 1
  | .pair _ => 2
  | .binom3 _ => 2

/-- Nonempty list of `ClusterBlock`s separated by inter-block gaps of at least `3`. -/
inductive ClusterGap3 : List ClusterBlock → Prop
  | one (b : ClusterBlock) : ClusterGap3 [b]
  | cons (b c : ClusterBlock) (rest : List ClusterBlock)
      (hgap : b.rightSite + 3 ≤ c.leftSite) (hrest : ClusterGap3 (c :: rest)) :
      ClusterGap3 (b :: c :: rest)

/-- Total guaranteed Walsh order of a list of `ClusterBlock`s. -/
def clusterOrder : List ClusterBlock → Nat
  | [] => 0
  | b :: rest => b.order + clusterOrder rest

/-- Evaluate a single `ClusterBlock` on configuration `row`. -/
def clusterBlockEval (b : ClusterBlock) (row : Int → Bool) : Int :=
  match b with
  | .single p => spinProd [p] row
  | .pair p => spinProd [p, p + 1] row
  | .binom3 p => spinProd [p, p + 2] row + spinProd [p, p + 1, p + 2] row

/-- Evaluate the product of a list of `ClusterBlock`s on configuration `row`. -/
def clusterEval (B : List ClusterBlock) (row : Int → Bool) : Int :=
  B.foldr (fun b acc => clusterBlockEval b row * acc) 1

/-- `Vec m` tree representing a single `ClusterBlock` on `[0, m)`. -/
def clusterBlockVec (m : Nat) : ClusterBlock → Vec m
  | .single p => spinProdVec m [p]
  | .pair p => spinProdVec m [p, p + 1]
  | .binom3 p => Vec.add (spinProdVec m [p, p + 2]) (spinProdVec m [p, p + 1, p + 2])

/-- `Vec m` tree representing `clusterEval B` on `[0, m)`. -/
def clusterVec (m : Nat) : List ClusterBlock → Vec m
  | [] => constVec m 1
  | b :: rest => vecMul (clusterBlockVec m b) (clusterVec m rest)

/-- Eight-term pure weight-`≥ 2` Walsh expansion of
`2 * ((z_p z_{p+2} + z_p z_{p+1} z_{p+2}) ∘ stepCfg)`. -/
def binom3StepFactor0 (p : Int) : WalshPoly :=
  [(1, [p - 1, p + 1]), (-1, [p - 1, p, p + 1]),
   (-1, [p - 1, p + 1, p + 2]), (1, [p - 1, p, p + 1, p + 2]),
   (1, [p - 1, p + 3]), (1, [p - 1, p, p + 1, p + 3]),
   (1, [p - 1, p + 2, p + 3]), (1, [p - 1, p, p + 1, p + 2, p + 3])]

/-- Base Walsh polynomial of a single `ClusterBlock`. -/
def clusterBlockBasePoly : ClusterBlock → WalshPoly
  | .single p => [(1, [p])]
  | .pair p => [(1, [p, p + 1])]
  | .binom3 p => [(1, [p, p + 2]), (1, [p, p + 1, p + 2])]

/-- Unnormalized one-step Walsh polynomial of a single `ClusterBlock`. -/
def clusterBlockStepPoly : ClusterBlock → WalshPoly
  | .single p => stepFactor0 p
  | .pair p => pairStepFactor0 p
  | .binom3 p => binom3StepFactor0 p

/-- Product of `clusterBlockBasePoly` factors across a `ClusterGap3` list. -/
def clusterBasePoly : List ClusterBlock → WalshPoly
  | [] => [(1, [])]
  | b :: rest => mulPoly (clusterBlockBasePoly b) (clusterBasePoly rest)

/-- Product of `clusterBlockStepPoly` factors across a `ClusterGap3` list. -/
def clusterStepPoly : List ClusterBlock → WalshPoly
  | [] => [(1, [])]
  | b :: rest => mulPoly (clusterBlockStepPoly b) (clusterStepPoly rest)

/-- Unnormalized Walsh expansion of `2 ^ B.length * (clusterEval B ∘ stepCfg - clusterEval B)`. -/
def clusterDiffPoly (B : List ClusterBlock) : WalshPoly :=
  clusterStepPoly B ++ (clusterBasePoly B).map (fun t => (-((2 : Int) ^ B.length) * t.1, t.2))

private theorem eval_binom3StepFactor0 (p : Int) (row : Int → Bool) :
    WalshPoly.eval (binom3StepFactor0 p) row =
      2 * (spinProd [p, p + 2] (stepCfg row) + spinProd [p, p + 1, p + 2] (stepCfg row)) := by
  simp only [binom3StepFactor0, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil,
    stepCfg, rule, spin]
  by_cases h0 : row (p - 1) = true <;> by_cases h1 : row p = true <;>
    by_cases h2 : row (p + 1) = true <;> by_cases h3 : row (p + 2) = true <;>
    by_cases h4 : row (p + 3) = true <;> simp [h0, h1, h2, h3, h4] <;> grind

private theorem eval_clusterBlockBasePoly (b : ClusterBlock) (row : Int → Bool) :
    WalshPoly.eval (clusterBlockBasePoly b) row = clusterBlockEval b row := by
  cases b <;> simp [clusterBlockBasePoly, clusterBlockEval, WalshPoly.eval]

private theorem eval_clusterBlockStepPoly (b : ClusterBlock) (row : Int → Bool) :
    WalshPoly.eval (clusterBlockStepPoly b) row = 2 * clusterBlockEval b (stepCfg row) := by
  cases b with
  | single p =>
    simp only [clusterBlockStepPoly, clusterBlockEval, spinProd, List.foldr_cons, List.foldr_nil,
      Int.mul_one, stepFactor0, WalshPoly.eval, stepCfg, rule, spin]
    by_cases h1 : row (p - 1) = true <;> by_cases h2 : row p = true <;>
      by_cases h3 : row (p + 1) = true <;> simp [h1, h2, h3]
  | pair p =>
    have h := (adjacent_pair_step_decomposition (p - 1)).2 row
    rw [show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega] at h
    rw [clusterBlockStepPoly, pairStepFactor0, clusterBlockEval, spinProd]
    simp only [List.foldr_cons, List.foldr_nil, Int.mul_one]
    grind
  | binom3 p =>
    exact eval_binom3StepFactor0 p row

private theorem clusterBlock_specs (b : ClusterBlock) :
    (∀ t ∈ clusterBlockBasePoly b, StrictlyIncreasing t.2 ∧ b.order ≤ t.2.length ∧
      ∀ r ∈ t.2, b.leftSite ≤ r ∧ r ≤ b.rightSite) ∧
    (∀ t ∈ clusterBlockStepPoly b, StrictlyIncreasing t.2 ∧ b.order ≤ t.2.length ∧
      ∀ r ∈ t.2, b.leftSite - 1 ≤ r ∧ r ≤ b.rightSite + 1) := by
  cases b with
  | single p =>
    refine ⟨?_, ?_⟩
    · intro t ht; simp [clusterBlockBasePoly] at ht; subst ht
      exact ⟨trivial, by simp [ClusterBlock.order], fun r hr => by simp at hr; simp [ClusterBlock.leftSite, ClusterBlock.rightSite]; omega⟩
    · intro t ht
      simp only [clusterBlockStepPoly, stepFactor0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      all_goals exact ⟨by simp [StrictlyIncreasing]; try omega, by simp [ClusterBlock.order],
        fun r hr => by simp at hr; simp [ClusterBlock.leftSite, ClusterBlock.rightSite]; omega⟩
  | pair p =>
    refine ⟨?_, ?_⟩
    · intro t ht; simp [clusterBlockBasePoly] at ht; subst ht
      exact ⟨by simp [StrictlyIncreasing]; omega, by simp [ClusterBlock.order],
        fun r hr => by simp at hr; simp [ClusterBlock.leftSite, ClusterBlock.rightSite]; omega⟩
    · intro t ht
      simp only [clusterBlockStepPoly, pairStepFactor0, adjacentPairStepPoly, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      all_goals exact ⟨by simp [StrictlyIncreasing]; try omega, by simp [ClusterBlock.order],
        fun r hr => by simp at hr; simp [ClusterBlock.leftSite, ClusterBlock.rightSite]; omega⟩
  | binom3 p =>
    refine ⟨?_, ?_⟩
    · intro t ht
      simp only [clusterBlockBasePoly, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      all_goals exact ⟨by simp [StrictlyIncreasing]; try omega, by simp [ClusterBlock.order],
        fun r hr => by simp at hr; simp [ClusterBlock.leftSite, ClusterBlock.rightSite]; omega⟩
    · intro t ht
      simp only [clusterBlockStepPoly, binom3StepFactor0, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨by simp [StrictlyIncreasing]; try omega, by simp [ClusterBlock.order],
        fun r hr => by simp at hr; simp [ClusterBlock.leftSite, ClusterBlock.rightSite]; omega⟩

private theorem clusterPolys_spec {B : List ClusterBlock} (hg : ClusterGap3 B) :
    (∀ t ∈ clusterBasePoly B, StrictlyIncreasing t.2 ∧ clusterOrder B ≤ t.2.length ∧
      (∀ b, B.head? = some b → ∀ r ∈ t.2, b.leftSite ≤ r) ∧
      (∀ r ∈ t.2, ∃ b ∈ B, r ≤ b.rightSite)) ∧
    (∀ t ∈ clusterStepPoly B, StrictlyIncreasing t.2 ∧ clusterOrder B ≤ t.2.length ∧
      (∀ b, B.head? = some b → ∀ r ∈ t.2, b.leftSite - 1 ≤ r) ∧
      (∀ r ∈ t.2, ∃ b ∈ B, r ≤ b.rightSite + 1)) ∧
    (∀ row : Int → Bool, WalshPoly.eval (clusterBasePoly B) row = clusterEval B row) ∧
    (∀ row : Int → Bool,
      WalshPoly.eval (clusterStepPoly B) row = (2 : Int) ^ B.length * clusterEval B (stepCfg row)) := by
  induction hg with
  | one b =>
    obtain ⟨hb1, hb2⟩ := clusterBlock_specs b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht; simp [clusterBasePoly, mulPoly] at ht; obtain ⟨h1, h2, h3⟩ := hb1 t (by simpa using ht)
      exact ⟨h1, by simpa [clusterOrder] using h2,
        fun b' hb' r hr => by simp at hb'; subst hb'; exact (h3 r hr).1,
        fun r hr => ⟨b, by simp, (h3 r hr).2⟩⟩
    · intro t ht; simp [clusterStepPoly, mulPoly] at ht; obtain ⟨h1, h2, h3⟩ := hb2 t (by simpa using ht)
      exact ⟨h1, by simpa [clusterOrder] using h2,
        fun b' hb' r hr => by simp at hb'; subst hb'; exact (h3 r hr).1,
        fun r hr => ⟨b, by simp, (h3 r hr).2⟩⟩
    · intro row; rw [clusterBasePoly, eval_mulPoly, eval_clusterBlockBasePoly]
      simp [clusterBasePoly, WalshPoly.eval, clusterEval, spinProd]
    · intro row; rw [clusterStepPoly, eval_mulPoly, eval_clusterBlockStepPoly]
      simp [clusterStepPoly, WalshPoly.eval, clusterEval, spinProd]
  | cons b c rest hgap _ ih =>
    obtain ⟨hb1, hb2⟩ := clusterBlock_specs b
    obtain ⟨hr1, hr2, he1, he2⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      change t ∈ mulPoly (clusterBlockBasePoly b) (clusterBasePoly (c :: rest)) at ht
      simp only [mulPoly, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨a, ha, e, he, rfl⟩ := ht
      obtain ⟨ha_inc, ha_len, ha_bd⟩ := hb1 a ha
      obtain ⟨he_inc, he_len, he_lo, he_hi⟩ := hr1 e he
      have he_lo' := he_lo c rfl
      refine ⟨strictlyIncreasing_append ha_inc he_inc
          (fun x hx y hy => by have := (ha_bd x hx).2; have := he_lo' y hy; omega),
        by simp only [List.length_append, clusterOrder] at he_len ⊢; omega,
        fun b' hb' r hr => by
          simp at hb'; subst hb'
          rcases List.mem_append.mp hr with h1 | h2
          · exact (ha_bd r h1).1
          · have := he_lo' r h2
            have hlr : b.leftSite ≤ b.rightSite := by cases b <;> dsimp [ClusterBlock.leftSite, ClusterBlock.rightSite] <;> omega
            omega,
        fun r hr => by
          rcases List.mem_append.mp hr with h1 | h2
          · exact ⟨b, by simp, (ha_bd r h1).2⟩
          · obtain ⟨b', hb', hrb⟩ := he_hi r h2; exact ⟨b', by simp [hb'], hrb⟩⟩
    · intro t ht
      change t ∈ mulPoly (clusterBlockStepPoly b) (clusterStepPoly (c :: rest)) at ht
      simp only [mulPoly, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨a, ha, e, he, rfl⟩ := ht
      obtain ⟨ha_inc, ha_len, ha_bd⟩ := hb2 a ha
      obtain ⟨he_inc, he_len, he_lo, he_hi⟩ := hr2 e he
      have he_lo' := he_lo c rfl
      refine ⟨strictlyIncreasing_append ha_inc he_inc
          (fun x hx y hy => by have := (ha_bd x hx).2; have := he_lo' y hy; omega),
        by simp only [List.length_append, clusterOrder] at he_len ⊢; omega,
        fun b' hb' r hr => by
          simp at hb'; subst hb'
          rcases List.mem_append.mp hr with h1 | h2
          · exact (ha_bd r h1).1
          · have := he_lo' r h2
            have hlr : b.leftSite ≤ b.rightSite := by cases b <;> dsimp [ClusterBlock.leftSite, ClusterBlock.rightSite] <;> omega
            omega,
        fun r hr => by
          rcases List.mem_append.mp hr with h1 | h2
          · exact ⟨b, by simp, (ha_bd r h1).2⟩
          · obtain ⟨b', hb', hrb⟩ := he_hi r h2; exact ⟨b', by simp [hb'], hrb⟩⟩
    · intro row
      rw [clusterBasePoly, eval_mulPoly, eval_clusterBlockBasePoly, he1]
      simp [clusterEval]
    · intro row
      rw [clusterStepPoly, eval_mulPoly, eval_clusterBlockStepPoly, he2]
      simp only [clusterEval, List.foldr_cons, List.length_cons, Int.pow_succ]
      grind

/-- For every `ClusterGap3` block list `B` supported inside `[0, m)`, the scaled one-step
difference `2 ^ B.length * (clusterEval B ∘ stepCfg - clusterEval B)` equals `clusterDiffPoly B`,
whose monomials are all strictly increasing of weight at least `clusterOrder B` and lie inside
`[-1, m + 1)`. -/
theorem clusterGap3_step_order_preserved {m : Nat} {B : List ClusterBlock} (hg : ClusterGap3 B)
    (hbd : ∀ b ∈ B, 0 ≤ b.leftSite ∧ b.rightSite < (m : Int)) :
    PureOrderAtLeast (clusterOrder B) (clusterDiffPoly B) ∧
    (∀ t ∈ clusterDiffPoly B, ∀ r ∈ t.2, (-1 : Int) ≤ r ∧ r < (-1 : Int) + (m + 2 : Nat)) ∧
    ∀ row : Int → Bool,
      (2 : Int) ^ B.length * (clusterEval B (stepCfg row) - clusterEval B row) =
        WalshPoly.eval (clusterDiffPoly B) row := by
  obtain ⟨hr1, hr2, he1, he2⟩ := clusterPolys_spec hg
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp only [clusterDiffPoly, List.mem_append, List.mem_map] at ht
    rcases ht with h1 | ⟨u, hu, rfl⟩
    · exact ⟨(hr2 t h1).1, (hr2 t h1).2.1⟩
    · exact ⟨(hr1 u hu).1, (hr1 u hu).2.1⟩
  · intro t ht r hr
    simp only [clusterDiffPoly, List.mem_append, List.mem_map] at ht
    rcases ht with h1 | ⟨u, hu, rfl⟩
    · obtain ⟨_, _, hlo, hhi⟩ := hr2 t h1
      have hrl : -1 ≤ r := by
        cases hB : B with
        | nil => rw [hB] at hg; cases hg
        | cons b rest =>
          have hb := hbd b (by simp [hB])
          have := hlo b (by simp [hB]) r hr; omega
      obtain ⟨b, hb, hrb⟩ := hhi r hr
      have := hbd b hb; omega
    · obtain ⟨_, _, hlo, hhi⟩ := hr1 u hu
      have hrl : -1 ≤ r := by
        cases hB : B with
        | nil => rw [hB] at hg; cases hg
        | cons b rest =>
          have hb := hbd b (by simp [hB])
          have := hlo b (by simp [hB]) r hr; omega
      obtain ⟨b, hb, hrb⟩ := hhi r hr
      have := hbd b hb; omega
  · intro row
    have hmap : ∀ P : WalshPoly, ∀ c : Int,
        WalshPoly.eval (P.map (fun t => (c * t.1, t.2))) row = c * WalshPoly.eval P row := by
      intro P c; induction P with
      | nil => simp [WalshPoly.eval]
      | cons t rs ih =>
        simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ih ⊢; rw [ih]; grind
    rw [clusterDiffPoly, eval_walshPoly_append, he2, hmap, he1]
    grind

private theorem eval_clusterVec {m : Nat} (B : List ClusterBlock) (row : Int → Bool)
    (hbd : ∀ b ∈ B, 0 ≤ b.leftSite ∧ b.rightSite < (m : Int)) :
    Vec.eval (clusterVec m B) row 0 = clusterEval B row := by
  have hev_mul : ∀ {w : Nat} (u v : Vec w) (r : Int → Bool) (o : Int),
      Vec.eval (vecMul u v) r o = Vec.eval u r o * Vec.eval v r o := by
    intro w u v r o; induction w generalizing o with
    | zero => cases u; cases v; rfl
    | succ _ ih => cases u; cases v; simp only [vecMul, Vec.eval]; cases r o <;> exact ih ..
  have hev_add : ∀ {w : Nat} (u v : Vec w) (r : Int → Bool) (o : Int),
      Vec.eval (Vec.add u v) r o = Vec.eval u r o + Vec.eval v r o := by
    intro w u v r o; induction w generalizing o with
    | zero => cases u; cases v; rfl
    | succ _ ih => cases u; cases v; simp only [Vec.add, Vec.eval]; cases r o <;> exact ih ..
  have hev_sp : ∀ (R : List Int), (∀ p ∈ R, 0 ≤ p ∧ p < (m : Int)) →
      Vec.eval (spinProdVec m R) row 0 = spinProd R row := by
    intro R hR
    have hev_s : ∀ (w : Nat) (o p : Int), o ≤ p ∧ p < o + w →
        Vec.eval (singleSpinAt w o p) row o = spin (row p) := by
      intro w o p hp; induction w generalizing o with
      | zero => omega
      | succ w ih =>
        simp only [singleSpinAt]
        by_cases h : o = p
        · subst h; simp only [↓reduceIte, Vec.eval, spin]; cases row o <;> simp [eval_constVec]
        · simp only [h, ↓reduceIte, Vec.eval]; cases row o <;> exact ih (o + 1) (by omega)
    induction R with
    | nil => simp [spinProdVec, spinProdVecAt, eval_constVec, spinProd]
    | cons p rs ih =>
      change Vec.eval (vecMul (singleSpinAt m 0 p) (spinProdVecAt m 0 rs)) row 0 = _
      rw [hev_mul, hev_s m 0 p (by have := hR p (by simp); omega)]
      simp only [spinProd, List.foldr_cons]
      congr 1; exact ih (fun q hq => hR q (by simp [hq]))
  induction B with
  | nil => simp [clusterVec, eval_constVec, clusterEval]
  | cons b rest ih =>
    have hb := hbd b (by simp)
    rw [clusterVec, hev_mul, ih (fun c hc => hbd c (by simp [hc]))]
    simp only [clusterEval, List.foldr_cons]
    congr 1
    cases b with
    | single p =>
      exact hev_sp [p] (fun q hq => by simp at hq; simp [ClusterBlock.leftSite, ClusterBlock.rightSite] at hb; omega)
    | pair p =>
      exact hev_sp [p, p + 1] (fun q hq => by simp at hq; simp [ClusterBlock.leftSite, ClusterBlock.rightSite] at hb; omega)
    | binom3 p =>
      rw [clusterBlockVec, hev_add,
          hev_sp [p, p + 2] (fun q hq => by simp at hq; simp [ClusterBlock.leftSite, ClusterBlock.rightSite] at hb; omega),
          hev_sp [p, p + 1, p + 2] (fun q hq => by simp at hq; simp [ClusterBlock.leftSite, ClusterBlock.rightSite] at hb; omega)]
      rfl

/-- Every `ClusterGap3` potential `clusterVec m B` supported inside `[0, m)` produces a zero
Walsh column across all coefficients of Hamming weight below `clusterOrder B`. -/
theorem clusterGap3_zero_walsh_column {m : Nat} {B : List ClusterBlock} (hg : ClusterGap3 B)
    (hbd : ∀ b ∈ B, 0 ≤ b.leftSite ∧ b.rightSite < (m : Int)) (mask : Int → Bool)
    (hw : maskWeight (m + 2) mask (-1) < clusterOrder B) :
    walshInner (coboundaryVec 0 (clusterVec m B)) mask (-1) = 0 := by
  obtain ⟨hpure, hdom, heval⟩ := clusterGap3_step_order_preserved hg hbd
  have hscaled : (2 : Int) ^ B.length *
      walshInner (coboundaryVec 0 (clusterVec m B)) mask (-1) = 0 := by
    rw [walshInner_eq_walshObsSum, ← walshObsSum_const_mul]
    have hfun : (fun r => (2 : Int) ^ B.length *
          Vec.eval (coboundaryVec 0 (clusterVec m B)) r (-1)) =
        (fun r => WalshPoly.eval (clusterDiffPoly B) r) := by
      funext r
      rw [eval_coboundaryVec, Int.zero_mul, Int.zero_add,
          eval_clusterVec B (stepCfg r) hbd, eval_clusterVec B r hbd, heval r]
    rw [hfun]
    have hzero_poly : ∀ P : WalshPoly,
        (∀ t ∈ P, walshObsSum (fun r => spinProd t.2 r) mask (m + 2) (-1) = 0) →
        walshObsSum (fun r => WalshPoly.eval P r) mask (m + 2) (-1) = 0 := by
      intro P; induction P with
      | nil =>
        intro _
        have hz : ∀ (k : Nat) (o : Int), walshObsSum (fun _ => 0) mask k o = 0 := by
          intro k o; induction k generalizing o with
          | zero => rfl
          | succ _ ihk => simp only [walshObsSum, ihk]; cases mask o <;> grind
        exact hz (m + 2) (-1)
      | cons t rs ih =>
        intro hp
        change walshObsSum (fun r => t.1 * spinProd t.2 r + WalshPoly.eval rs r) mask (m + 2) (-1) = 0
        rw [walshObsSum_add, walshObsSum_const_mul, hp t (by simp), Int.mul_zero, Int.zero_add,
            ih (fun u hu => hp u (by simp [hu]))]
    apply hzero_poly
    intro t ht
    obtain ⟨hinc, hlen⟩ := hpure t ht
    have htb := hdom t ht
    have hlt_len : maskWeight (m + 2) mask (-1) < t.2.length := Nat.lt_of_lt_of_le hw hlen
    have hmem_unmasked : ∀ (w : Nat) (s : List Int) (o : Int),
        StrictlyIncreasing s → (∀ p ∈ s, o ≤ p ∧ p < o + w) → maskWeight w mask o < s.length →
        ∃ p ∈ s, mask p = false := by
      intro w; induction w with
      | zero =>
        intro s o _ hs hlt; cases s with
        | nil => simp [maskWeight] at hlt
        | cons p _ => have := hs p (by simp); omega
      | succ w ih =>
        intro s o hi hs hlt
        simp only [maskWeight] at hlt
        have hhead_lt : ∀ {a : Int} {rs : List Int}, StrictlyIncreasing (a :: rs) → ∀ x ∈ rs, a < x := by
          intro a rs; induction rs generalizing a with
          | nil => intro _ x hx; cases hx
          | cons b bs ihb =>
            intro hir x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hir.1
            · exact Int.lt_trans hir.1 (ihb hir.2 x hx')
        by_cases hmem : o ∈ s
        · cases hm : mask o
          · exact ⟨o, hmem, hm⟩
          · have hinc_e : StrictlyIncreasing (s.erase o) := by
              clear hlt hm hmem hs; induction s with
              | nil => trivial
              | cons a rs ihr =>
                by_cases ha : a = o
                · subst ha; rw [List.erase_cons_head]; cases rs with | nil => trivial | cons _ _ => exact hi.2
                · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using ha)]
                  cases hre : rs.erase o with
                  | nil => trivial
                  | cons c cs =>
                    have hri : StrictlyIncreasing rs := by cases rs with | nil => trivial | cons _ _ => exact hi.2
                    exact ⟨hhead_lt hi c (List.mem_of_mem_erase (by rw [hre]; simp)), by rw [← hre]; exact ihr hri⟩
            have hno_o : o ∉ s.erase o := by
              have hgen_no : ∀ (L : List Int), StrictlyIncreasing L → o ∉ L.erase o := by
                intro L; induction L with
                | nil => intro _; simp
                | cons a rs ihr =>
                  intro hLi
                  by_cases ha : a = o
                  · rw [ha, List.erase_cons_head]; intro hin
                    have := hhead_lt (by rwa [ha] at hLi) o hin; omega
                  · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using ha)]
                    intro hin; simp only [List.mem_cons] at hin
                    rcases hin with heq | hin'
                    · exact ha heq.symm
                    · exact ihr (by cases rs with | nil => trivial | cons _ _ => exact hLi.2) hin'
              exact hgen_no s hi
            have hlen_e : (s.erase o).length + 1 = s.length := by
              have := List.length_erase_of_mem hmem; have := List.length_pos_of_mem hmem; omega
            simp only [hm, ↓reduceIte] at hlt
            obtain ⟨p, hp, hpm⟩ := ih (s.erase o) (o + 1) hinc_e
              (fun q hq => by
                have hqm := List.mem_of_mem_erase hq
                have hne : q ≠ o := fun heq => hno_o (heq ▸ hq)
                have := hs q hqm; omega)
              (by omega)
            exact ⟨p, List.mem_of_mem_erase hp, hpm⟩
        · have hlt' : maskWeight w mask (o + 1) < s.length := by
            cases hm : mask o <;> simp [hm] at hlt <;> omega
          exact ih s (o + 1) hi (fun q hq => by
            have := hs q hq; have : q ≠ o := fun heq => hmem (heq ▸ hq); omega) hlt'
    obtain ⟨p, hpm, hmask⟩ := hmem_unmasked (m + 2) t.2 (-1) hinc htb hlt_len
    exact walshObsSum_flip_spinProd t.2 p mask (m + 2) (-1) hpm hinc (htb p hpm) hmask
  have hp : (0 : Int) < (2 : Int) ^ B.length := Int.pow_pos (by decide)
  rcases Int.mul_eq_zero.mp hscaled with h1 | h2; omega; exact h2

/-- Adding any integer multiple of a `ClusterGap3` potential `clusterVec m B` supported inside
`[0, m)` leaves every Walsh coefficient of `coboundaryVec S psi` of weight below
`clusterOrder B` unchanged. -/
theorem clusterGap3_coboundary_gauge_invariance {m : Nat} {B : List ClusterBlock}
    (hg : ClusterGap3 B) (hbd : ∀ b ∈ B, 0 ≤ b.leftSite ∧ b.rightSite < (m : Int))
    (S k : Int) (psi : Vec m) (mask : Int → Bool)
    (hw : maskWeight (m + 2) mask (-1) < clusterOrder B) :
    walshInner (coboundaryVec S (Vec.add psi (vecScale k (clusterVec m B)))) mask (-1) =
      walshInner (coboundaryVec S psi) mask (-1) := by
  have hdecomp : coboundaryVec S (Vec.add psi (vecScale k (clusterVec m B))) =
      Vec.add (coboundaryVec S psi) (vecScale k (coboundaryVec 0 (clusterVec m B))) := by
    have hps_add : ∀ {j : Nat} (u v : Vec j),
        pullStep (Vec.add u v) = Vec.add (pullStep u) (pullStep v) := by
      intro j u v
      have haux : ∀ {l : Nat} (x y : Vec l) (a b : Bool),
          pullStepAux (Vec.add x y) a b = Vec.add (pullStepAux x a b) (pullStepAux y a b) := by
        intro l x y a b; induction l generalizing a b with
        | zero => cases x; cases y; rfl
        | succ _ ih => cases x; cases y; simp only [Vec.add, pullStepAux]; cases rule a b false <;> cases rule a b true <;> simp [ih]
      simp [pullStep, Vec.add, haux]
    have hps_sc : ∀ {j : Nat} (u : Vec j),
        pullStep (vecScale k u) = vecScale k (pullStep u) := by
      intro j u
      have haux : ∀ {l : Nat} (x : Vec l) (a b : Bool),
          pullStepAux (vecScale k x) a b = vecScale k (pullStepAux x a b) := by
        intro l x a b; induction l generalizing a b with
        | zero => cases x; rfl
        | succ _ ih => cases x; simp only [vecScale, pullStepAux]; cases rule a b false <;> cases rule a b true <;> simp [ih]
      simp [pullStep, vecScale, haux]
    have hpr_add : ∀ {j : Nat} (u v : Vec j), padRight (Vec.add u v) = Vec.add (padRight u) (padRight v) :=
      fun u v => (add_padRight u v).symm
    have hpr_sc : ∀ {j : Nat} (u : Vec j), padRight (vecScale k u) = vecScale k (padRight u) := by
      intro j u; induction j with
      | zero => cases u; rfl
      | succ _ ih => cases u; simp [padRight, vecScale, ih]
    simp only [coboundaryVec, hps_add, hps_sc, hpr_add, hpr_sc]
    have hpl_add : ∀ {w : Nat} (u v : Vec w), padLeft (Vec.add u v) = Vec.add (padLeft u) (padLeft v) :=
      fun _ _ => rfl
    have hpl_sc : ∀ {w : Nat} (u : Vec w), padLeft (vecScale k u) = vecScale k (padLeft u) :=
      fun _ => rfl
    rw [hpl_add, hpl_sc, show spin0Vec 0 m = constVec (m + 2) 0 by simp [spin0Vec, padLeft, constVec]]
    have hgen : ∀ {w : Nat} (a b c d e : Vec w),
        Vec.sub (Vec.add a (Vec.add b (vecScale k c))) (Vec.add d (vecScale k e)) =
        Vec.add (Vec.sub (Vec.add a b) d) (vecScale k (Vec.sub (Vec.add (constVec w 0) c) e)) := by
      intro w a b c d e; induction w with
      | zero => cases a; cases b; cases c; cases d; cases e; simp only [Vec.add, Vec.sub, vecScale, constVec]; grind
      | succ _ ih => cases a; cases b; cases c; cases d; cases e; simp only [Vec.add, Vec.sub, vecScale, constVec, ih]
    exact hgen ..
  have hwi_sc : ∀ {w : Nat} (v : Vec w) (o : Int),
      walshInner (vecScale k v) mask o = k * walshInner v mask o := by
    intro w v o; induction w generalizing o with
    | zero => cases v; rfl
    | succ _ ih => cases v; simp only [vecScale, walshInner, ih]; cases mask o <;> grind
  rw [hdecomp, walshInner_add, hwi_sc,
      clusterGap3_zero_walsh_column hg hbd mask hw, Int.mul_zero, Int.add_zero]

end Ruliology.CellularAutomata.Rule30OrderSevenWalshDual
