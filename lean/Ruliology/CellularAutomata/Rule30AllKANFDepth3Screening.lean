module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30TopCoefficient
public import Ruliology.CellularAutomata.Rule30AlgebraicDegree
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate
public import Ruliology.CellularAutomata.Rule30RightTipScreenedAnfAndLagDegree
public import Ruliology.CellularAutomata.Rule30QuadraticLeftAdditiveControls
public import Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive

/-!
# Rule 30 on finite boxes, boundary screening and a test across 128 quiescent rules

The finite-box result specializes the screened parity theorem
`Rule30RightTipScreenedAnfAndLagDegree.topCoeffLR_all_eq_true` to `k = B + 1`.
A lagged center difference has the same top coefficient because the earlier term
has even weight. A separate screening law applies to arbitrary exterior cells.
At `B = 4`, the two tests together distinguish Rule 30 among quiescent elementary rules.

1. `finite_box_gB1_anf_deg_and_odd_weight`: on the finite-support box `[-B, +B]` with `x_{-B} = xL`,
   `x_{+B} = 1`, and `x_j = 0` for `|j| > B` (`boxBase B xL`), for every `B ≥ 2` and `xL : Bool`,
   the `(B + 1)`-step center cell `evol · (B + 1) 0` on the `2 * B - 1` interior sites
   `-(B - 1), ..., B - 1` (`coneVarsDesc ((B : Int) - 1) (2 * B - 1)`) has non-vanishing maximal-degree
   ANF coefficient (`subcubeXorSum = true`, hence exact ANF degree `2 * B - 1`), odd Hamming weight
   (`subcubeWeight % 2 = 1`), and signed bias satisfying `|subcubeSignedBias| % 4 = 2 ≠ 0`.
2. `finite_box_lagMask_all_p_anf_deg_and_nonbalance`: on the same finite-support box `[-B, +B]`,
   for every `B ≥ 2`, every lag `1 ≤ p ≤ B + 1`, and `xL : Bool`, the lag-`p` center difference
   `evol · (B + 1) 0 ^^ evol · (B + 1 - p) 0` has non-vanishing maximal-degree ANF coefficient
   (`subcubeXorSum = true`, exact ANF degree `2 * B - 1`), odd Hamming weight, and signed bias
   satisfying `|subcubeSignedBias| % 4 = 2 ≠ 0`.
3. `local_boundary_2d_screening`: under the four-cell local right-boundary hypothesis
   `r0 (B - 2) = 1`, `r0 B = 1`, `r0 (B + 1) = r0 (B + 2) = 0` with no left-boundary restriction,
   changing `x_{B - 1}` from white to black leaves `evol · t y` invariant for all `t ≥ 2` and `y ≤ B - t`, obeys the
   exact diagonal perturbation formula `diagZeroProd r0 B t` along `y = B + 1 - t`, leaves
   `evol · t (B + 2 - t)` completely invariant (forcing it black whenever the `B + 1 - t`
   perturbation is alive), and in particular screens the center cell at `t = B + 2` for every `B : Nat`.
4. `eca128_unique_rule30`: among all 128 quiescent elementary cellular automata (`rl = 2 * k`,
   `k : Fin 128`), Rule 30 (`ecaEvol 30 = evol`) is the unique rule satisfying both the `B = 4`
   odd-weight test at `t = 5` for both left endpoints and the `t = 6` screening test on rows
   supported in `[-4, 4]` with sites `-4`, `2` and `4` black, toggling site `3`.

These are structural theorems on finite light-cone functions and bi-infinite Rule 30 evolutions
and do not settle Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllKANFDepth3Screening

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30WedgeParity
  (upd upd_other psum psum_xor psum_indep)
open Ruliology.CellularAutomata.Rule30TopCoefficient (cons psum_first)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell subcubeXorSum subcubeXorSum_congr)
open Ruliology.CellularAutomata.Rule30AlgebraicDegree
  (coneVarsDesc rule30_exact_anf_degree_all_n)
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate
  (right_corner_indep right_corner_indep' distinct_coneVarsDesc coneVarsDesc_length')
open Ruliology.CellularAutomata.Rule30RightTipScreenedAnfAndLagDegree
  (F30 embedRow withRight2 topCoeffLR_all_eq_true)
open Ruliology.CellularAutomata.Rule30QuadraticLeftPermutive (evolve)
open Ruliology.CellularAutomata.Rule30QuadraticLeftAdditiveControls
  (ecaRuleBit four_rule_doubling_equivalence)

/-! ### Section 1: Public observables on `[-B, +B]`, 2D screening product, and ECA evolution -/

/-- Base configuration on `[-B, +B]` with `x_{-B} = xL`, `x_{+B} = true`, and all other
cells white (both the interior `-(B - 1), ..., B - 1` and the exterior `|p| > B`). -/
def boxBase (B : Nat) (xL : Bool) (p : Int) : Bool :=
  if p = -(B : Int) then xL else decide (p = (B : Int))

/-- Hamming weight `∑ [f x = true]` over all `2 ^ vars.length` assignments of `vars` around `base`. -/
def subcubeWeight (base : Int → Bool) : List Int → ((Int → Bool) → Bool) → Nat
  | [], f => if f base then 1 else 0
  | v :: vs, f =>
      subcubeWeight (setCell base v false) vs f + subcubeWeight (setCell base v true) vs f

/-- Signed bias `∑ (-1)^{f x} = 2 ^ vars.length - 2 * subcubeWeight base vars f` over `Int`. -/
def subcubeSignedBias (base : Int → Bool) (vars : List Int) (f : (Int → Bool) → Bool) : Int :=
  ((2 ^ vars.length : Nat) : Int) - 2 * (subcubeWeight base vars f : Int)

/-- Diagonal zero-product `∏_{k=2}^{t-1} (!evol r0 k (B - k))` governing perturbation survival
along the diagonal `y = B + 1 - t` under local right-boundary screening. -/
def diagZeroProd (r0 : Int → Bool) (B : Int) : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | t + 1 => !(evol r0 t (B - (t : Int))) && diagZeroProd r0 B t

/-- Elementary cellular automaton evolution for rule number rl. -/
abbrev ecaEvol (rl : Nat) := evolve (ecaRuleBit rl)

/-! ### Section 2: Private bridge between `subcubeXorSum`, `psum`, and right-tip-fixed steps -/

private theorem subcubeXorSum_eq_weight_mod2 (base : Int → Bool) (vars : List Int)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum base vars f = (subcubeWeight base vars f % 2 == 1) := by
  induction vars generalizing base with
  | nil =>
    simp only [subcubeXorSum, subcubeWeight]
    cases f base <;> rfl
  | cons v vs ih =>
    simp only [subcubeXorSum, subcubeWeight]
    rw [ih (setCell base v false), ih (setCell base v true)]
    cases Nat.mod_two_eq_zero_or_one (subcubeWeight (setCell base v false) vs f) with
    | inl h1 =>
      cases Nat.mod_two_eq_zero_or_one (subcubeWeight (setCell base v true) vs f) with
      | inl h2 => simp [Nat.add_mod, h1, h2]
      | inr h2 => simp [Nat.add_mod, h1, h2]
    | inr h1 =>
      cases Nat.mod_two_eq_zero_or_one (subcubeWeight (setCell base v true) vs f) with
      | inl h2 => simp [Nat.add_mod, h1, h2]
      | inr h2 => simp [Nat.add_mod, h1, h2]

private theorem subcube_odd_weight_bias_mod4 (base : Int → Bool) (vars : List Int)
    (hlen : 2 ≤ vars.length) (f : (Int → Bool) → Bool)
    (hodd : subcubeXorSum base vars f = true) :
    subcubeWeight base vars f % 2 = 1 ∧
    (subcubeSignedBias base vars f).natAbs % 4 = 2 ∧
    subcubeSignedBias base vars f ≠ 0 := by
  have hw : subcubeWeight base vars f % 2 = 1 := by
    rw [subcubeXorSum_eq_weight_mod2] at hodd
    simp only [beq_iff_eq] at hodd
    exact hodd
  have h4 : 4 ∣ 2 ^ vars.length := by
    have : vars.length = (vars.length - 2) + 2 := by omega
    rw [this, Nat.pow_add]
    exact ⟨2 ^ (vars.length - 2), by omega⟩
  obtain ⟨q, hq⟩ := h4
  have hbias : subcubeSignedBias base vars f = (4 * q : Int) - 2 * (subcubeWeight base vars f : Int) := by
    simp only [subcubeSignedBias]
    rw [hq]
    omega
  refine ⟨hw, ?_, ?_⟩ <;> omega

private def embedWindow (base : Int → Bool) (lo : Int) (m : Nat) (u : Nat → Bool) (p : Int) : Bool :=
  if lo ≤ p ∧ p < lo + (m : Int) then u (p - lo).toNat else base p

private theorem subcubeXorSum_coneVarsDesc_eq_psum (a : Int) (m : Nat) (base : Int → Bool)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum base (coneVarsDesc a m) f =
      psum 0 m (fun u => f (embedWindow base (a - (m : Int) + 1) m u)) := by
  induction m generalizing base with
  | zero =>
    simp only [coneVarsDesc, subcubeXorSum, psum]
    congr 1
    funext p
    simp only [embedWindow]
    have hnot : ¬ (a - ((0 : Nat) : Int) + 1 ≤ p ∧ p < a - ((0 : Nat) : Int) + 1 + ((0 : Nat) : Int)) := by
      omega
    rw [ite_eq_right hnot]
  | succ m ih =>
    simp only [coneVarsDesc, subcubeXorSum]
    rw [psum_first m, ih (setCell base (a - (m : Int)) false), ih (setCell base (a - (m : Int)) true)]
    have hstep : ∀ (b : Bool) (w : Nat → Bool),
        embedWindow (setCell base (a - (m : Int)) b) (a - (m : Int) + 1) m w =
        embedWindow base (a - ((m + 1 : Nat) : Int) + 1) (m + 1) (cons b w) := by
      intro b w
      funext p
      simp only [embedWindow]
      by_cases h0 : p = a - (m : Int)
      · subst h0
        have hL : ¬ (a - (m : Int) + 1 ≤ a - (m : Int) ∧ a - (m : Int) < a - (m : Int) + 1 + (m : Int)) := by
          omega
        have hR : a - ((m + 1 : Nat) : Int) + 1 ≤ a - (m : Int) ∧
            a - (m : Int) < a - ((m + 1 : Nat) : Int) + 1 + ((m + 1 : Nat) : Int) := by
          omega
        rw [ite_eq_right hL, ite_eq_left hR]
        have hzero : (a - (m : Int) - (a - ((m + 1 : Nat) : Int) + 1)).toNat = 0 := by omega
        rw [hzero]
        simp [setCell, cons]
      · by_cases h1 : a - (m : Int) + 1 ≤ p ∧ p < a - (m : Int) + 1 + (m : Int)
        · have hR : a - ((m + 1 : Nat) : Int) + 1 ≤ p ∧
              p < a - ((m + 1 : Nat) : Int) + 1 + ((m + 1 : Nat) : Int) := by
            omega
          rw [ite_eq_left h1, ite_eq_left hR]
          have hsucc : (p - (a - ((m + 1 : Nat) : Int) + 1)).toNat =
              (p - (a - (m : Int) + 1)).toNat + 1 := by omega
          rw [hsucc]; rfl
        · have hR : ¬ (a - ((m + 1 : Nat) : Int) + 1 ≤ p ∧
              p < a - ((m + 1 : Nat) : Int) + 1 + ((m + 1 : Nat) : Int)) := by
            omega
          rw [ite_eq_right h1, ite_eq_right hR]
          simp [setCell, h0]
    congr 1
    · congr 1; funext w; rw [hstep false w]
    · congr 1; funext w; rw [hstep true w]

private theorem box_gB1_eq_rightTip (B : Nat) (hB : 2 ≤ B) (xL : Bool) (u : Nat → Bool) :
    evol (embedWindow (boxBase B xL) (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1) (2 * B - 1) u)
      (B + 1) 0 =
    F30 (B + 1) (cons false (cons xL (withRight2 (2 * (B + 1) - 3) true u))) := by
  unfold F30
  apply right_corner_indep' B _ _ 0
  · simp only [Int.zero_add, embedWindow]
    have hnot : ¬ (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ (B : Int) ∧
        (B : Int) < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int)) := by
      omega
    rw [ite_eq_right hnot]
    simp only [boxBase]
    rw [ite_eq_right (by omega)]
    rfl
  · intro q h1 h2
    simp only [embedWindow, embedRow]
    have hpos : 0 ≤ q + ((B + 1 : Nat) : Int) := by omega
    rw [ite_eq_left hpos]
    by_cases hqm1 : q = -((B + 1 : Nat) : Int)
    · subst hqm1
      have hnot : ¬ (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ -((B + 1 : Nat) : Int) ∧
          -((B + 1 : Nat) : Int) < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int)) := by
        omega
      rw [ite_eq_right hnot]
      have hidx : (-((B + 1 : Nat) : Int) + ((B + 1 : Nat) : Int)).toNat = 0 := by omega
      rw [hidx]
      simp only [boxBase, cons]
      rw [ite_eq_right (by omega)]
      exact decide_eq_false (by omega)
    · by_cases hqL : q = -(B : Int)
      · subst hqL
        have hnot : ¬ (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ -(B : Int) ∧
            -(B : Int) < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int)) := by
          omega
        rw [ite_eq_right hnot]
        have hidx : (-(B : Int) + ((B + 1 : Nat) : Int)).toNat = 1 := by omega
        rw [hidx]
        simp [boxBase, cons]
      · by_cases hqR : q = (B : Int)
        · subst hqR
          have hnot : ¬ (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ (B : Int) ∧
              (B : Int) < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int)) := by
            omega
          rw [ite_eq_right hnot]
          have hidx : ((B : Int) + ((B + 1 : Nat) : Int)).toNat = (2 * (B + 1) - 3) + 2 := by omega
          rw [hidx]
          simp only [boxBase, cons]
          rw [ite_eq_right (by omega)]
          simp [withRight2, upd]
        · have hin : ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ q ∧
              q < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int) := by
            omega
          rw [ite_eq_left hin]
          have hidx : (q + ((B + 1 : Nat) : Int)).toNat =
              (q - (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1)).toNat + 2 := by omega
          rw [hidx]
          simp only [cons]
          rw [withRight2, upd_other _ (by omega) _, upd_other _ (by omega) _]

private theorem psum_box_gB1_eq_true (B : Nat) (hB : 2 ≤ B) (xL : Bool) :
    psum 0 (2 * B - 1)
      (fun u => evol (embedWindow (boxBase B xL) (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1)
        (2 * B - 1) u) (B + 1) 0) = true := by
  have hfun : (fun u => evol (embedWindow (boxBase B xL) (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1)
        (2 * B - 1) u) (B + 1) 0) =
      (fun u => F30 (B + 1) (cons false (cons xL (withRight2 (2 * (B + 1) - 3) true u)))) :=
    funext (box_gB1_eq_rightTip B hB xL)
  rw [hfun]
  have hlen : 2 * B - 1 = 2 * (B + 1) - 3 := by omega
  rw [hlen]
  exact topCoeffLR_all_eq_true (B + 1) (by omega) false xL true

private theorem psum_box_earlier_eq_false (B p : Nat) (hB : 2 ≤ B) (hp1 : 1 ≤ p) (hp2 : p ≤ B + 1)
    (xL : Bool) :
    psum 0 (2 * B - 1)
      (fun u => evol (embedWindow (boxBase B xL) (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1)
        (2 * B - 1) u) (B + 1 - p) 0) = false := by
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    have ht : B + 1 - 1 = B := by omega
    rw [ht]
    apply psum_indep 0 (2 * B - 1) (2 * B - 2) _ (Nat.zero_le _) (by omega)
    intro u b
    apply right_corner_indep B _ _ 0
    · simp only [Int.zero_add, embedWindow]
      have hnot : ¬ (((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ (B : Int) ∧
          (B : Int) < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int)) := by
        omega
      rw [ite_eq_right hnot]
      simp only [boxBase]
      rw [ite_eq_right (by omega)]
      rfl
    · intro q h1 h2 hne
      simp only [embedWindow]
      by_cases hin : ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 ≤ q ∧
          q < ((B : Int) - 1) - ((2 * B - 1 : Nat) : Int) + 1 + ((2 * B - 1 : Nat) : Int)
      · rw [ite_eq_left hin, ite_eq_left hin]
        exact upd_other u (by omega) b
      · rw [ite_eq_right hin, ite_eq_right hin]
  · rw [← subcubeXorSum_coneVarsDesc_eq_psum ((B : Int) - 1) (2 * B - 1) (boxBase B xL)
        (fun x => evol x (B + 1 - p) 0)]
    have hd := distinct_coneVarsDesc ((B : Int) - 1) (2 * B - 1)
    have hlen : (coneVarsDesc ((B : Int) - 1) (2 * B - 1)).length = 2 * B - 1 :=
      coneVarsDesc_length' _ _
    have ht_le : B + 1 - p ≤ B - 1 := by omega
    generalize B + 1 - p = t at ht_le ⊢
    cases t with
    | zero => exact rule30_exact_anf_degree_all_n.1.2 (boxBase B xL) _ hd (by omega)
    | succ t =>
      cases t with
      | zero => exact rule30_exact_anf_degree_all_n.2.1.2 (boxBase B xL) _ hd (by omega)
      | succ t =>
        exact (rule30_exact_anf_degree_all_n.2.2 (t + 2) (by omega)).2.2.2
          (boxBase B xL) _ hd (by omega)

/-! ### Section 3: Private 2D local-screening induction and ECA-128 computational bridge -/

private theorem local_screening_2d_aux (B : Int) (r0 r1 : Int → Bool)
    (hdiff : ∀ y : Int, y ≠ B - 1 → r0 y = r1 y)
    (hm2 : r0 (B - 2) = true) (hm1_0 : r0 (B - 1) = false) (hm1_1 : r1 (B - 1) = true)
    (h0 : r0 B = true) (hp1 : r0 (B + 1) = false) (hp2 : r0 (B + 2) = false) :
    ∀ t : Nat, 2 ≤ t →
      (∀ y : Int, y ≤ B - (t : Int) → evol r0 t y = evol r1 t y) ∧
      xor (evol r0 t (B + 1 - (t : Int))) (evol r1 t (B + 1 - (t : Int))) =
        diagZeroProd r0 B t ∧
      evol r0 t (B + 2 - (t : Int)) = evol r1 t (B + 2 - (t : Int)) ∧
      (xor (evol r0 t (B + 1 - (t : Int))) (evol r1 t (B + 1 - (t : Int))) = true →
        evol r0 t (B + 2 - (t : Int)) = true) := by
  have hr1_m2 : r1 (B - 2) = true := by rw [← hdiff (B - 2) (by omega), hm2]
  have hr1_0 : r1 B = true := by rw [← hdiff B (by omega), h0]
  have hr1_p1 : r1 (B + 1) = false := by rw [← hdiff (B + 1) (by omega), hp1]
  have hr1_p2 : r1 (B + 2) = false := by rw [← hdiff (B + 2) (by omega), hp2]
  have ht1_le : ∀ y : Int, y ≤ B - 1 → evol r0 1 y = evol r1 1 y := by
    intro y hy
    simp only [evol]
    by_cases hy1 : y = B - 1
    · subst hy1
      rw [show B - 1 - 1 = B - 2 by omega, show B - 1 + 1 = B by omega,
          hm2, hr1_m2, h0, hr1_0]; simp [rule]
    · by_cases hy2 : y = B - 2
      · subst hy2
        rw [show B - 2 + 1 = B - 1 by omega, hdiff (B - 2 - 1) (by omega), hm2, hr1_m2]
        simp [rule]
      · rw [hdiff (y - 1) (by omega), hdiff y (by omega), hdiff (y + 1) (by omega)]
  have ht1_m1 : evol r0 1 (B - 1) = false := by
    simp only [evol, show B - 1 - 1 = B - 2 by omega, show B - 1 + 1 = B by omega,
      hm2, h0, hm1_0]; rfl
  have ht1_0_0 : evol r0 1 B = true := by
    simp only [evol, hm1_0, h0, hp1]; rfl
  have ht1_0_1 : evol r1 1 B = false := by
    simp only [evol, hm1_1, hr1_0, hr1_p1]; rfl
  have ht1_p1_0 : evol r0 1 (B + 1) = true := by
    simp only [evol, show B + 1 - 1 = B by omega, show B + 1 + 1 = B + 2 by omega,
      h0, hp1, hp2]; rfl
  have ht1_p1_1 : evol r1 1 (B + 1) = true := by
    simp only [evol, show B + 1 - 1 = B by omega, show B + 1 + 1 = B + 2 by omega,
      hr1_0, hr1_p1, hr1_p2]; rfl
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases t with
      | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro y hy
          show rule (evol r0 1 (y - 1)) (evol r0 1 y) (evol r0 1 (y + 1)) =
               rule (evol r1 1 (y - 1)) (evol r1 1 y) (evol r1 1 (y + 1))
          rw [ht1_le (y - 1) (by omega), ht1_le y (by omega), ht1_le (y + 1) (by omega)]
        · show xor (rule (evol r0 1 (B + 1 - (2 : Nat) - 1)) (evol r0 1 (B + 1 - (2 : Nat)))
                      (evol r0 1 (B + 1 - (2 : Nat) + 1)))
                   (rule (evol r1 1 (B + 1 - (2 : Nat) - 1)) (evol r1 1 (B + 1 - (2 : Nat)))
                      (evol r1 1 (B + 1 - (2 : Nat) + 1))) = true
          rw [show B + 1 - (2 : Nat) - 1 = B - 2 by omega,
              show B + 1 - (2 : Nat) + 1 = B by omega,
              show B + 1 - (2 : Nat) = B - 1 by omega,
              ht1_le (B - 2) (by omega), ← ht1_le (B - 1) (by omega),
              ht1_m1, ht1_0_0, ht1_0_1]
          cases evol r1 1 (B - 2) <;> rfl
        · show rule (evol r0 1 (B + 2 - (2 : Nat) - 1)) (evol r0 1 (B + 2 - (2 : Nat)))
                 (evol r0 1 (B + 2 - (2 : Nat) + 1)) =
               rule (evol r1 1 (B + 2 - (2 : Nat) - 1)) (evol r1 1 (B + 2 - (2 : Nat)))
                 (evol r1 1 (B + 2 - (2 : Nat) + 1))
          rw [show B + 2 - (2 : Nat) - 1 = B - 1 by omega,
              show B + 2 - (2 : Nat) + 1 = B + 1 by omega,
              show B + 2 - (2 : Nat) = B by omega,
              ← ht1_le (B - 1) (by omega), ht1_m1, ht1_0_0, ht1_0_1, ht1_p1_0, ht1_p1_1]
          rfl
        · intro _
          show rule (evol r0 1 (B + 2 - (2 : Nat) - 1)) (evol r0 1 (B + 2 - (2 : Nat)))
                 (evol r0 1 (B + 2 - (2 : Nat) + 1)) = true
          rw [show B + 2 - (2 : Nat) - 1 = B - 1 by omega,
              show B + 2 - (2 : Nat) + 1 = B + 1 by omega,
              show B + 2 - (2 : Nat) = B by omega, ht1_m1, ht1_0_0, ht1_p1_0]
          rfl
      | succ t =>
        obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
        have h1 : ∀ y : Int, y ≤ B - ((t + 3 : Nat) : Int) →
            evol r0 (t + 3) y = evol r1 (t + 3) y := by
          intro y hy
          show rule (evol r0 (t + 2) (y - 1)) (evol r0 (t + 2) y) (evol r0 (t + 2) (y + 1)) =
               rule (evol r1 (t + 2) (y - 1)) (evol r1 (t + 2) y) (evol r1 (t + 2) (y + 1))
          rw [ih1 (y - 1) (by omega), ih1 y (by omega), ih1 (y + 1) (by omega)]
        have h2 : xor (evol r0 (t + 3) (B + 1 - ((t + 3 : Nat) : Int)))
                      (evol r1 (t + 3) (B + 1 - ((t + 3 : Nat) : Int))) =
                  diagZeroProd r0 B (t + 3) := by
          show xor (rule (evol r0 (t + 2) (B + 1 - ((t + 3 : Nat) : Int) - 1))
                         (evol r0 (t + 2) (B + 1 - ((t + 3 : Nat) : Int)))
                         (evol r0 (t + 2) (B + 1 - ((t + 3 : Nat) : Int) + 1)))
                   (rule (evol r1 (t + 2) (B + 1 - ((t + 3 : Nat) : Int) - 1))
                         (evol r1 (t + 2) (B + 1 - ((t + 3 : Nat) : Int)))
                         (evol r1 (t + 2) (B + 1 - ((t + 3 : Nat) : Int) + 1))) = _
          simp only [diagZeroProd]
          have eL : B + 1 - ((t + 3 : Nat) : Int) - 1 = B - ((t + 2 : Nat) : Int) - 1 := by omega
          have eC : B + 1 - ((t + 3 : Nat) : Int) = B - ((t + 2 : Nat) : Int) := by omega
          have eR : B + 1 - ((t + 3 : Nat) : Int) + 1 = B + 1 - ((t + 2 : Nat) : Int) := by omega
          have hL : evol r0 (t + 2) (B - ((t + 2 : Nat) : Int) - 1) =
                    evol r1 (t + 2) (B - ((t + 2 : Nat) : Int) - 1) := ih1 _ (by omega)
          have hC : evol r0 (t + 2) (B - ((t + 2 : Nat) : Int)) =
                    evol r1 (t + 2) (B - ((t + 2 : Nat) : Int)) := ih1 _ (by omega)
          rw [eL, eR, eC, hL, hC, ← ih2]
          cases evol r1 (t + 2) (B - ((t + 2 : Nat) : Int) - 1) <;>
            cases evol r1 (t + 2) (B - ((t + 2 : Nat) : Int)) <;>
            cases evol r0 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)) <;>
            cases evol r1 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)) <;> rfl
        have h3 : evol r0 (t + 3) (B + 2 - ((t + 3 : Nat) : Int)) =
                  evol r1 (t + 3) (B + 2 - ((t + 3 : Nat) : Int)) := by
          show rule (evol r0 (t + 2) (B + 2 - ((t + 3 : Nat) : Int) - 1))
                    (evol r0 (t + 2) (B + 2 - ((t + 3 : Nat) : Int)))
                    (evol r0 (t + 2) (B + 2 - ((t + 3 : Nat) : Int) + 1)) =
               rule (evol r1 (t + 2) (B + 2 - ((t + 3 : Nat) : Int) - 1))
                    (evol r1 (t + 2) (B + 2 - ((t + 3 : Nat) : Int)))
                    (evol r1 (t + 2) (B + 2 - ((t + 3 : Nat) : Int) + 1))
          have eL : B + 2 - ((t + 3 : Nat) : Int) - 1 = B - ((t + 2 : Nat) : Int) := by omega
          have eC : B + 2 - ((t + 3 : Nat) : Int) = B + 1 - ((t + 2 : Nat) : Int) := by omega
          have eR : B + 2 - ((t + 3 : Nat) : Int) + 1 = B + 2 - ((t + 2 : Nat) : Int) := by omega
          rw [eL, eR, eC, ih1 (B - ((t + 2 : Nat) : Int)) (by omega), ih3]
          cases hd : xor (evol r0 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)))
                         (evol r1 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)))
          · have heq : evol r0 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)) =
                       evol r1 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)) := by
              cases hA : evol r0 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)) <;>
                cases hB : evol r1 (t + 2) (B + 1 - ((t + 2 : Nat) : Int)) <;> simp_all
            rw [heq]
          · have ht2 := ih4 hd
            rw [← ih3, ht2]; simp [rule]
        have h4 : xor (evol r0 (t + 3) (B + 1 - ((t + 3 : Nat) : Int)))
                      (evol r1 (t + 3) (B + 1 - ((t + 3 : Nat) : Int))) = true →
                  evol r0 (t + 3) (B + 2 - ((t + 3 : Nat) : Int)) = true := by
          intro hxor
          rw [h2] at hxor
          simp only [diagZeroProd, Bool.and_eq_true, Bool.not_eq_true'] at hxor
          obtain ⟨hzero, hdiag⟩ := hxor
          rw [← ih2] at hdiag
          have ht2 := ih4 hdiag
          show rule (evol r0 (t + 2) (B + 2 - ((t + 3 : Nat) : Int) - 1))
                    (evol r0 (t + 2) (B + 2 - ((t + 3 : Nat) : Int)))
                    (evol r0 (t + 2) (B + 2 - ((t + 3 : Nat) : Int) + 1)) = true
          have eL : B + 2 - ((t + 3 : Nat) : Int) - 1 = B - ((t + 2 : Nat) : Int) := by omega
          have eC : B + 2 - ((t + 3 : Nat) : Int) = B + 1 - ((t + 2 : Nat) : Int) := by omega
          have eR : B + 2 - ((t + 3 : Nat) : Int) + 1 = B + 2 - ((t + 2 : Nat) : Int) := by omega
          rw [eL, eR, eC, hzero, ht2]; simp [rule]
        exact ⟨h1, h2, h3, h4⟩

@[inline] private def evalBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool → Bool → Bool → Bool
  | false, false, false => b0
  | false, false, true  => b1
  | false, true,  false => b2
  | false, true,  true  => b3
  | true,  false, false => b4
  | true,  false, true  => b5
  | true,  true,  false => b6
  | true,  true,  true  => b7

private def evalRule (rl : Nat) : Bool → Bool → Bool → Bool :=
  evalBits (rl.testBit 0) (rl.testBit 1) (rl.testBit 2) (rl.testBit 3)
    (rl.testBit 4) (rl.testBit 5) (rl.testBit 6) (rl.testBit 7)

private theorem evalRule_eq_ecaRuleBit (rl : Nat) (l c r : Bool) :
    evalRule rl l c r = ecaRuleBit rl l c r := by
  cases l <;> cases c <;> cases r <;> rfl

private theorem ecaEvol_30_eq_evol (x : Int → Bool) :
    ∀ (t : Nat) (p : Int), ecaEvol 30 x t p = evol x t p
  | 0, _ => rfl
  | t + 1, p => by
    simp only [ecaEvol, evolve, evol]
    have h : ∀ l c r, ecaRuleBit 30 l c r = rule l c r :=
      fun l c r => (four_rule_doubling_equivalence.1 .r30 l c r).symm
    rw [h]
    change rule (ecaEvol 30 x t (p - 1)) (ecaEvol 30 x t p) (ecaEvol 30 x t (p + 1)) = _
    rw [ ecaEvol_30_eq_evol x t (p - 1),
        ecaEvol_30_eq_evol x t p, ecaEvol_30_eq_evol x t (p + 1)]

private def evalCone5 (ev : Bool → Bool → Bool → Bool)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bool) : Bool :=
  let a0 := ev x0 x1 x2; let a1 := ev x1 x2 x3; let a2 := ev x2 x3 x4
  let a3 := ev x3 x4 x5; let a4 := ev x4 x5 x6; let a5 := ev x5 x6 x7
  let a6 := ev x6 x7 x8; let a7 := ev x7 x8 x9; let a8 := ev x8 x9 x10
  let b0 := ev a0 a1 a2; let b1 := ev a1 a2 a3; let b2 := ev a2 a3 a4
  let b3 := ev a3 a4 a5; let b4 := ev a4 a5 a6; let b5 := ev a5 a6 a7
  let b6 := ev a6 a7 a8
  let c0 := ev b0 b1 b2; let c1 := ev b1 b2 b3; let c2 := ev b2 b3 b4
  let c3 := ev b3 b4 b5; let c4 := ev b4 b5 b6
  let d0 := ev c0 c1 c2; let d1 := ev c1 c2 c3; let d2 := ev c2 c3 c4
  ev d0 d1 d2

private def evalCone6 (ev : Bool → Bool → Bool → Bool)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Bool) : Bool :=
  evalCone5 ev
    (ev x0 x1 x2) (ev x1 x2 x3) (ev x2 x3 x4) (ev x3 x4 x5)
    (ev x4 x5 x6) (ev x5 x6 x7) (ev x6 x7 x8) (ev x7 x8 x9)
    (ev x8 x9 x10) (ev x9 x10 x11) (ev x10 x11 x12)

private theorem ecaEvol_succ_first (rl : Nat) (x : Int → Bool) :
    ∀ (t : Nat) (c : Int), ecaEvol rl x (t + 1) c = ecaEvol rl (ecaEvol rl x 1) t c
  | 0, _ => rfl
  | t + 1, c => by
    show ecaRuleBit rl (ecaEvol rl x (t + 1) (c - 1)) (ecaEvol rl x (t + 1) c) (ecaEvol rl x (t + 1) (c + 1)) =
      ecaRuleBit rl (ecaEvol rl (ecaEvol rl x 1) t (c - 1)) (ecaEvol rl (ecaEvol rl x 1) t c)
        (ecaEvol rl (ecaEvol rl x 1) t (c + 1))
    rw [ecaEvol_succ_first rl x t (c - 1), ecaEvol_succ_first rl x t c, ecaEvol_succ_first rl x t (c + 1)]

private theorem evalCone5_eq_ecaEvol (rl : Nat) (x : Int → Bool) :
    evalCone5 (evalRule rl) (x (-5)) (x (-4)) (x (-3)) (x (-2)) (x (-1))
      (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = ecaEvol rl x 5 0 := by
  simp [evalCone5, ecaEvol, evolve, evalRule_eq_ecaRuleBit]

private theorem evalCone6_eq_ecaEvol (rl : Nat) (x : Int → Bool) :
    evalCone6 (evalRule rl) (x (-6)) (x (-5)) (x (-4)) (x (-3)) (x (-2)) (x (-1))
      (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) = ecaEvol rl x 6 0 := by
  rw [ecaEvol_succ_first rl x 5 0, ← evalCone5_eq_ecaEvol rl (ecaEvol rl x 1)]
  simp [evalCone6, ecaEvol, evolve, evalRule_eq_ecaRuleBit]

private def ecaA1_B4 (rl : Nat) : Bool :=
  let ev := evalRule rl
  let f (xL x0 x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
    evalCone5 ev false xL x0 x1 x2 x3 x4 x5 x6 true false
  let s1 (xL x0 x1 x2 x3 x4 x5 : Bool) : Bool :=
    xor (f xL x0 x1 x2 x3 x4 x5 false) (f xL x0 x1 x2 x3 x4 x5 true)
  let s2 (xL x0 x1 x2 x3 x4 : Bool) : Bool :=
    xor (s1 xL x0 x1 x2 x3 x4 false) (s1 xL x0 x1 x2 x3 x4 true)
  let s3 (xL x0 x1 x2 x3 : Bool) : Bool :=
    xor (s2 xL x0 x1 x2 x3 false) (s2 xL x0 x1 x2 x3 true)
  let s4 (xL x0 x1 x2 : Bool) : Bool :=
    xor (s3 xL x0 x1 x2 false) (s3 xL x0 x1 x2 true)
  let s5 (xL x0 x1 : Bool) : Bool :=
    xor (s4 xL x0 x1 false) (s4 xL x0 x1 true)
  let s6 (xL x0 : Bool) : Bool :=
    xor (s5 xL x0 false) (s5 xL x0 true)
  let s7 (xL : Bool) : Bool :=
    xor (s6 xL false) (s6 xL true)
  s7 false && s7 true

private def ecaA2_B4 (rl : Nat) : Bool :=
  let ev := evalRule rl
  let chk (x0 x1 x2 x3 x4 : Bool) : Bool :=
    evalCone6 ev false false true x0 x1 x2 x3 x4 true false true false false ==
    evalCone6 ev false false true x0 x1 x2 x3 x4 true true true false false
  let c1 (x0 x1 x2 x3 : Bool) : Bool := chk x0 x1 x2 x3 false && chk x0 x1 x2 x3 true
  let c2 (x0 x1 x2 : Bool) : Bool := c1 x0 x1 x2 false && c1 x0 x1 x2 true
  let c3 (x0 x1 : Bool) : Bool := c2 x0 x1 false && c2 x0 x1 true
  let c4 (x0 : Bool) : Bool := c3 x0 false && c3 x0 true
  c4 false && c4 true

private theorem psum_one_eq (f : Bool → Bool) :
    psum 0 1 (fun u => f (u 0)) = xor (f false) (f true) := by
  rw [psum_first 0]
  rfl

private theorem ecaA1_B4_iff (rl : Nat) :
    ecaA1_B4 rl = true ↔
      ∀ xL : Bool,
        subcubeXorSum (boxBase 4 xL) (coneVarsDesc 3 7) (fun x => ecaEvol rl x 5 0) = true := by
  have hsum : ∀ xL : Bool,
      subcubeXorSum (boxBase 4 xL) (coneVarsDesc 3 7) (fun x => ecaEvol rl x 5 0) =
      let ev := evalRule rl
      let f (x0 x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
        evalCone5 ev false xL x0 x1 x2 x3 x4 x5 x6 true false
      let s1 (x0 x1 x2 x3 x4 x5 : Bool) := xor (f x0 x1 x2 x3 x4 x5 false) (f x0 x1 x2 x3 x4 x5 true)
      let s2 (x0 x1 x2 x3 x4 : Bool) := xor (s1 x0 x1 x2 x3 x4 false) (s1 x0 x1 x2 x3 x4 true)
      let s3 (x0 x1 x2 x3 : Bool) := xor (s2 x0 x1 x2 x3 false) (s2 x0 x1 x2 x3 true)
      let s4 (x0 x1 x2 : Bool) := xor (s3 x0 x1 x2 false) (s3 x0 x1 x2 true)
      let s5 (x0 x1 : Bool) := xor (s4 x0 x1 false) (s4 x0 x1 true)
      let s6 (x0 : Bool) := xor (s5 x0 false) (s5 x0 true)
      xor (s6 false) (s6 true) := by
    intro xL
    rw [subcubeXorSum_coneVarsDesc_eq_psum]
    have hfun : (fun u => ecaEvol rl (embedWindow (boxBase 4 xL) (3 - (7 : Nat) + 1) 7 u) 5 0) =
        (fun u => evalCone5 (evalRule rl) false xL (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) true false) := by
      funext u
      rw [← evalCone5_eq_ecaEvol rl]
      simp [embedWindow, boxBase]
    rw [hfun]
    let f (x0 x1 x2 x3 x4 x5 x6 : Bool) : Bool :=
      evalCone5 (evalRule rl) false xL x0 x1 x2 x3 x4 x5 x6 true false
    have h1 : ∀ a0 a1 a2 a3 a4 a5,
        psum 0 1 (fun u => f a0 a1 a2 a3 a4 a5 (u 0)) =
        xor (f a0 a1 a2 a3 a4 a5 false) (f a0 a1 a2 a3 a4 a5 true) :=
      fun a0 a1 a2 a3 a4 a5 => psum_one_eq (f a0 a1 a2 a3 a4 a5)
    have h2 : ∀ a0 a1 a2 a3 a4,
        psum 0 2 (fun u => f a0 a1 a2 a3 a4 (u 0) (u 1)) =
        xor (xor (f a0 a1 a2 a3 a4 false false) (f a0 a1 a2 a3 a4 false true))
            (xor (f a0 a1 a2 a3 a4 true false) (f a0 a1 a2 a3 a4 true true)) := by
      intro a0 a1 a2 a3 a4
      rw [psum_first 1]
      show xor (psum 0 1 (fun u => f a0 a1 a2 a3 a4 false (u 0)))
               (psum 0 1 (fun u => f a0 a1 a2 a3 a4 true (u 0))) = _
      rw [h1, h1]
    have h3 : ∀ a0 a1 a2 a3,
        psum 0 3 (fun u => f a0 a1 a2 a3 (u 0) (u 1) (u 2)) =
        xor (psum 0 2 (fun u => f a0 a1 a2 a3 false (u 0) (u 1)))
            (psum 0 2 (fun u => f a0 a1 a2 a3 true (u 0) (u 1))) :=
      fun a0 a1 a2 a3 => psum_first 2 _
    have h4 : ∀ a0 a1 a2,
        psum 0 4 (fun u => f a0 a1 a2 (u 0) (u 1) (u 2) (u 3)) =
        xor (psum 0 3 (fun u => f a0 a1 a2 false (u 0) (u 1) (u 2)))
            (psum 0 3 (fun u => f a0 a1 a2 true (u 0) (u 1) (u 2))) :=
      fun a0 a1 a2 => psum_first 3 _
    have h5 : ∀ a0 a1,
        psum 0 5 (fun u => f a0 a1 (u 0) (u 1) (u 2) (u 3) (u 4)) =
        xor (psum 0 4 (fun u => f a0 a1 false (u 0) (u 1) (u 2) (u 3)))
            (psum 0 4 (fun u => f a0 a1 true (u 0) (u 1) (u 2) (u 3))) :=
      fun a0 a1 => psum_first 4 _
    have h6 : ∀ a0,
        psum 0 6 (fun u => f a0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)) =
        xor (psum 0 5 (fun u => f a0 false (u 0) (u 1) (u 2) (u 3) (u 4)))
            (psum 0 5 (fun u => f a0 true (u 0) (u 1) (u 2) (u 3) (u 4))) :=
      fun a0 => psum_first 5 _
    have h7 : psum 0 7 (fun u => f (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6)) =
        xor (psum 0 6 (fun u => f false (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)))
            (psum 0 6 (fun u => f true (u 0) (u 1) (u 2) (u 3) (u 4) (u 5))) :=
      psum_first 6 _
    rw [h7, h6, h6, h5, h5, h5, h5, h4, h4, h4, h4, h4, h4, h4, h4]
    simp only [h3, h2]
    rfl
  simp only [ecaA1_B4, Bool.and_eq_true, hsum]
  constructor
  · intro ⟨hF, hT⟩ xL
    cases xL
    · exact hF
    · exact hT
  · intro h
    exact ⟨h false, h true⟩

private theorem ecaA2_B4_iff (rl : Nat) :
    ecaA2_B4 rl = true ↔
      ∀ r : Int → Bool,
        (∀ p : Int, p < -4 ∨ 4 < p → r p = false) →
        r (-4) = true → r 2 = true → r 4 = true →
        ecaEvol rl (setCell r 3 false) 6 0 = ecaEvol rl (setCell r 3 true) 6 0 := by
  let chk (x0 x1 x2 x3 x4 : Bool) : Bool :=
    evalCone6 (evalRule rl) false false true x0 x1 x2 x3 x4 true false true false false ==
    evalCone6 (evalRule rl) false false true x0 x1 x2 x3 x4 true true true false false
  have hflat : ecaA2_B4 rl = true ↔ ∀ x0 x1 x2 x3 x4 : Bool, chk x0 x1 x2 x3 x4 = true := by
    simp only [ecaA2_B4, chk, Bool.and_eq_true]
    constructor
    · intro h x0 x1 x2 x3 x4
      cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp_all
    · intro h
      refine ⟨⟨⟨⟨⟨h false false false false false, h false false false false true⟩,
                  ⟨h false false false true false, h false false false true true⟩⟩,
                ⟨⟨h false false true false false, h false false true false true⟩,
                  ⟨h false false true true false, h false false true true true⟩⟩⟩,
              ⟨⟨⟨h false true false false false, h false true false false true⟩,
                  ⟨h false true false true false, h false true false true true⟩⟩,
                ⟨⟨h false true true false false, h false true true false true⟩,
                  ⟨h false true true true false, h false true true true true⟩⟩⟩⟩,
            ⟨⟨⟨⟨h true false false false false, h true false false false true⟩,
                  ⟨h true false false true false, h true false false true true⟩⟩,
                ⟨⟨h true false true false false, h true false true false true⟩,
                  ⟨h true false true true false, h true false true true true⟩⟩⟩,
              ⟨⟨⟨h true true false false false, h true true false false true⟩,
                  ⟨h true true false true false, h true true false true true⟩⟩,
                ⟨⟨h true true true false false, h true true true false true⟩,
                  ⟨h true true true true false, h true true true true true⟩⟩⟩⟩⟩
  rw [hflat]
  constructor
  · intro h r hout hm4 h2 h4
    rw [← evalCone6_eq_ecaEvol rl (setCell r 3 false), ← evalCone6_eq_ecaEvol rl (setCell r 3 true)]
    have hm6 := hout (-6) (by omega)
    have hm5 := hout (-5) (by omega)
    have hp5 := hout 5 (by omega)
    have hp6 := hout 6 (by omega)
    have hspec := h (r (-3)) (r (-2)) (r (-1)) (r 0) (r 1)
    simp only [chk, beq_iff_eq] at hspec
    simpa [setCell, hm6, hm5, hm4, h2, h4, hp5, hp6] using hspec
  · intro h x0 x1 x2 x3 x4
    let r : Int → Bool := fun p =>
      if p = -4 then true
      else if p = -3 then x0
      else if p = -2 then x1
      else if p = -1 then x2
      else if p = 0 then x3
      else if p = 1 then x4
      else if p = 2 then true
      else if p = 4 then true
      else false
    have hspec := h r (fun p hp => by
      simp [r, show p ≠ -4 by omega, show p ≠ -3 by omega, show p ≠ -2 by omega,
            show p ≠ -1 by omega, show p ≠ 0 by omega, show p ≠ 1 by omega,
            show p ≠ 2 by omega, show p ≠ 4 by omega]) rfl rfl rfl
    rw [← evalCone6_eq_ecaEvol rl (setCell r 3 false),
        ← evalCone6_eq_ecaEvol rl (setCell r 3 true)] at hspec
    simp only [chk, beq_iff_eq]
    simpa [r, setCell] using hspec

private def ecaChunkOk (q : Nat) : Bool :=
  let rec go (r : Nat) : Bool :=
    match r with
    | 0 => true
    | r + 1 =>
      let rl := 2 * (8 * q + r)
      ((ecaA2_B4 rl && ecaA1_B4 rl) == (rl == 30)) && go r
  go 8

private theorem ecaChunkOk_spec (q : Nat) (hq : ecaChunkOk q = true) (r : Nat) (hr : r < 8) :
    (ecaA2_B4 (2 * (8 * q + r)) && ecaA1_B4 (2 * (8 * q + r))) = (2 * (8 * q + r) == 30) := by
  have haux : ∀ n : Nat, (ecaChunkOk.go q n = true) → ∀ r, r < n →
      (ecaA2_B4 (2 * (8 * q + r)) && ecaA1_B4 (2 * (8 * q + r))) = (2 * (8 * q + r) == 30) := by
    intro n
    induction n with
    | zero => intro _ r hr; omega
    | succ n ih =>
      intro hn r hr
      simp only [ecaChunkOk.go, Bool.and_eq_true, beq_iff_eq] at hn
      by_cases hlast : r = n
      · subst hlast; exact hn.1
      · exact ih hn.2 r (by omega)
  exact haux 8 hq r hr

/-! ### Section 4: Public headline theorems -/

/-- On the finite-support box `[-B, +B]` with `x_{-B} = xL`, `x_{+B} = true`, and `x_j = false`
for `|j| > B` (`boxBase B xL`), for every `B ≥ 2` and `xL : Bool`, the `(B + 1)`-step center cell
`evol · (B + 1) 0` on the `2 * B - 1` interior sites `-(B - 1), ..., B - 1` has non-vanishing
maximal-degree ANF coefficient (`subcubeXorSum = true`), odd Hamming weight
(`subcubeWeight % 2 = 1`), and signed bias satisfying `|subcubeSignedBias| % 4 = 2 ≠ 0`. -/
theorem finite_box_gB1_anf_deg_and_odd_weight (B : Nat) (hB : 2 ≤ B) (xL : Bool) :
    subcubeXorSum (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => evol x (B + 1) 0) = true ∧
    subcubeWeight (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => evol x (B + 1) 0) % 2 = 1 ∧
    (subcubeSignedBias (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => evol x (B + 1) 0)).natAbs % 4 = 2 ∧
    subcubeSignedBias (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => evol x (B + 1) 0) ≠ 0 := by
  have hxs : subcubeXorSum (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => evol x (B + 1) 0) = true := by
    rw [subcubeXorSum_coneVarsDesc_eq_psum]
    exact psum_box_gB1_eq_true B hB xL
  have hlen : 2 ≤ (coneVarsDesc ((B : Int) - 1) (2 * B - 1)).length := by
    rw [coneVarsDesc_length']; omega
  exact ⟨hxs, subcube_odd_weight_bias_mod4 _ _ hlen _ hxs⟩

/-- On the finite-support box `[-B, +B]` (`boxBase B xL`), for every `B ≥ 2`, every lag `p` with
`1 ≤ p` and `p ≤ B + 1`, and `xL : Bool`, the lag-`p` center difference
`evol · (B + 1) 0 ^^ evol · (B + 1 - p) 0` on the `2 * B - 1` interior sites `-(B - 1), ..., B - 1`
has non-vanishing maximal-degree ANF coefficient (`subcubeXorSum = true`), odd Hamming weight
(`subcubeWeight % 2 = 1`), and signed bias satisfying `|subcubeSignedBias| % 4 = 2 ≠ 0`. -/
theorem finite_box_lagMask_all_p_anf_deg_and_nonbalance (B p : Nat) (hB : 2 ≤ B)
    (hp1 : 1 ≤ p) (hp2 : p ≤ B + 1) (xL : Bool) :
    subcubeXorSum (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => xor (evol x (B + 1) 0) (evol x (B + 1 - p) 0)) = true ∧
    subcubeWeight (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => xor (evol x (B + 1) 0) (evol x (B + 1 - p) 0)) % 2 = 1 ∧
    (subcubeSignedBias (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => xor (evol x (B + 1) 0) (evol x (B + 1 - p) 0))).natAbs % 4 = 2 ∧
    subcubeSignedBias (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => xor (evol x (B + 1) 0) (evol x (B + 1 - p) 0)) ≠ 0 := by
  have hxs : subcubeXorSum (boxBase B xL) (coneVarsDesc ((B : Int) - 1) (2 * B - 1))
      (fun x => xor (evol x (B + 1) 0) (evol x (B + 1 - p) 0)) = true := by
    rw [subcubeXorSum_coneVarsDesc_eq_psum, psum_xor 0,
        psum_box_gB1_eq_true B hB xL, psum_box_earlier_eq_false B p hB hp1 hp2 xL]
    rfl
  have hlen : 2 ≤ (coneVarsDesc ((B : Int) - 1) (2 * B - 1)).length := by
    rw [coneVarsDesc_length']; omega
  exact ⟨hxs, subcube_odd_weight_bias_mod4 _ _ hlen _ hxs⟩

/-- Requiring only the four-cell local right-boundary condition `r0 (B - 2) = true`, `r0 B = true`,
`r0 (B + 1) = false`, `r0 (B + 2) = false` (with arbitrary left and right exteriors), for any two
rows `r0, r1 : Int → Bool` agreeing everywhere except `r0 (B - 1) = false`, `r1 (B - 1) = true`,
and every `t ≥ 2`: `evol r0 t y = evol r1 t y` for all `y ≤ B - t`; the perturbation along
`y = B + 1 - t` equals `diagZeroProd r0 B t`; `evol r0 t (B + 2 - t) = evol r1 t (B + 2 - t)`;
and whenever the `B + 1 - t` perturbation is `true`, `evol r0 t (B + 2 - t) = true`. Specializing
to `B : Nat` and `t = B + 2` yields complete center screening `evol r0 (B + 2) 0 = evol r1 (B + 2) 0`. -/
theorem local_boundary_2d_screening :
    (∀ (B : Int) (r0 r1 : Int → Bool),
      (∀ y : Int, y ≠ B - 1 → r0 y = r1 y) →
      r0 (B - 2) = true → r0 (B - 1) = false → r1 (B - 1) = true →
      r0 B = true → r0 (B + 1) = false → r0 (B + 2) = false →
      ∀ t : Nat, 2 ≤ t →
        (∀ y : Int, y ≤ B - (t : Int) → evol r0 t y = evol r1 t y) ∧
        xor (evol r0 t (B + 1 - (t : Int))) (evol r1 t (B + 1 - (t : Int))) =
          diagZeroProd r0 B t ∧
        evol r0 t (B + 2 - (t : Int)) = evol r1 t (B + 2 - (t : Int)) ∧
        (xor (evol r0 t (B + 1 - (t : Int))) (evol r1 t (B + 1 - (t : Int))) = true →
          evol r0 t (B + 2 - (t : Int)) = true)) ∧
    (∀ (B : Nat) (r0 r1 : Int → Bool),
      (∀ y : Int, y ≠ (B : Int) - 1 → r0 y = r1 y) →
      r0 ((B : Int) - 2) = true → r0 ((B : Int) - 1) = false → r1 ((B : Int) - 1) = true →
      r0 (B : Int) = true → r0 ((B : Int) + 1) = false → r0 ((B : Int) + 2) = false →
      evol r0 (B + 2) 0 = evol r1 (B + 2) 0) := by
  refine ⟨fun B r0 r1 hdiff hm2 hm1_0 hm1_1 h0 hp1 hp2 t ht =>
      local_screening_2d_aux B r0 r1 hdiff hm2 hm1_0 hm1_1 h0 hp1 hp2 t ht,
    fun B r0 r1 hdiff hm2 hm1_0 hm1_1 h0 hp1 hp2 => ?_⟩
  have h := (local_screening_2d_aux (B : Int) r0 r1 hdiff hm2 hm1_0 hm1_1 h0 hp1 hp2 (B + 2) (by omega)).2.2.1
  have hz : (B : Int) + 2 - ((B + 2 : Nat) : Int) = 0 := by omega
  rw [hz] at h
  exact h

/-- Rule 30 (`ecaEvol 30 = evol`) is the unique quiescent elementary cellular automaton among all
128 quiescent rules (`rl = 2 * k`, `k : Fin 128`) that satisfies both the `B = 4` finite-box
odd-weight condition at `t = 5` (for both `xL : Bool`) and the `B = 4` center-screening condition
at `t = 6` (flipping `x_3` with `x_{-4} = x_2 = x_4 = true` and `x_j = false` for `|j| > 4`). -/
theorem eca128_unique_rule30 :
    (∀ (x : Int → Bool) (t : Nat) (p : Int), ecaEvol 30 x t p = evol x t p) ∧
    (∀ k : Fin 128,
      ((∀ xL : Bool,
          subcubeXorSum (boxBase 4 xL) (coneVarsDesc 3 7) (fun x => ecaEvol (2 * k.val) x 5 0) = true) ∧
       (∀ r : Int → Bool,
          (∀ p : Int, p < -4 ∨ 4 < p → r p = false) →
          r (-4) = true → r 2 = true → r 4 = true →
          ecaEvol (2 * k.val) (setCell r 3 false) 6 0 =
            ecaEvol (2 * k.val) (setCell r 3 true) 6 0)) ↔
      2 * k.val = 30) := by
  refine ⟨fun x t p => ecaEvol_30_eq_evol x t p, ?_⟩
  have h0 : ecaChunkOk 0 = true := by decide
  have h1 : ecaChunkOk 1 = true := by decide
  have h2 : ecaChunkOk 2 = true := by decide
  have h3 : ecaChunkOk 3 = true := by decide
  have h4 : ecaChunkOk 4 = true := by decide
  have h5 : ecaChunkOk 5 = true := by decide
  have h6 : ecaChunkOk 6 = true := by decide
  have h7 : ecaChunkOk 7 = true := by decide
  have h8 : ecaChunkOk 8 = true := by decide
  have h9 : ecaChunkOk 9 = true := by decide
  have h10 : ecaChunkOk 10 = true := by decide
  have h11 : ecaChunkOk 11 = true := by decide
  have h12 : ecaChunkOk 12 = true := by decide
  have h13 : ecaChunkOk 13 = true := by decide
  have h14 : ecaChunkOk 14 = true := by decide
  have h15 : ecaChunkOk 15 = true := by decide
  intro ⟨k, hk⟩
  have hq : ecaChunkOk (k / 8) = true := by
    have hlt : k / 8 < 16 := by omega
    match h : k / 8 with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
    | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
    | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
    | n + 16 => omega
  have hspec := ecaChunkOk_spec (k / 8) hq (k % 8) (by omega)
  have hdecomp : 8 * (k / 8) + k % 8 = k := by omega
  rw [hdecomp] at hspec
  rw [← ecaA1_B4_iff (2 * k), ← ecaA2_B4_iff (2 * k)]
  constructor
  · intro ⟨hA1, hA2⟩
    have hboth : (ecaA2_B4 (2 * k) && ecaA1_B4 (2 * k)) = true := by rw [hA1, hA2]; rfl
    rw [hspec, beq_iff_eq] at hboth
    exact hboth
  · intro heq
    have hboth : (ecaA2_B4 (2 * k) && ecaA1_B4 (2 * k)) = true := by
      rw [hspec, beq_iff_eq]; exact heq
    rw [Bool.and_eq_true] at hboth
    exact ⟨hboth.2, hboth.1⟩

end Ruliology.CellularAutomata.Rule30AllKANFDepth3Screening
