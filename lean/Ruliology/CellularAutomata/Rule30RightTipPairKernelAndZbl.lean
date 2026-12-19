module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Second-left-edge Möbius derivative, all-horizon right-tip pair kernels, and ZBL antidiagonal Gray-code laws

Three structural theorems for Rule 30 on `Rule30Realization.evol`, `Rule30Jen.cell`, and
`Rule30ZeroBoundary.zrow`, with no periodicity assumptions:

1. **Universal second-left-edge Möbius derivative** (`evol_second_left_edge_deriv`):
   For every horizon `h ≥ 2` and every base configuration `z : Int → Bool`, the second-order
   subcube XOR derivative (`Rule30LinearComplexity.subcubeXorSum`) of `evol · h 0` with respect to
   the two near-left-edge sites `-(h - 1)` and `-(h - 2)` is identically constant:
   `subcubeXorSum z [-(h - 1), -(h - 2)] (fun x => evol x h 0) = (h % 2 == 1)`.
2. **All-horizon right-tip pair-flip kernels** (`right_tail_111_two_step_pair_kernel`,
   `singleSeed_odd_age_right_tip_pair_kernel`, `right_tail_010001_two_step_pair_kernel`,
   `singleSeed_t0_4mod8_right_tip_pair_kernel`):
   - For any right-finite row `z` ending in `111` at `[t - 2 .. t]`, flipping `t - 1` vs flipping
     the right tip `t` (`Rule30CurtisHedlundShift.flipSite`) agrees on every site `x ≤ t + h - 2`
     at every future horizon `h : Nat`. Specializing to the single-seed row `cell t₀` at any odd
     age `t₀ = 2 * k + 3` yields the identical center column forever.
   - For any right-finite row `z` ending in `010001` at `[t - 5 .. t]`, flipping `t - 2` vs
     flipping `t` agrees on every site `x ≤ t + 2 * (h / 2) - 4` at every future horizon `h : Nat`.
     Specializing to the single-seed row `cell t₀` at any age `t₀ = 8 * k + 4` yields the identical
     center column forever.
3. **Zero-boundary-left antidiagonal Gray-code laws** (`zrow_antidiag_gray_inv`,
   `zbl_vertical_rise_parity`, `zrow_vertical_rise_parity`, `zbl_integer_run_balance`,
   `zrow_integer_run_balance`):
   Encoding the anti-diagonal `r ↦ zrow L (M - 1 - r) (r + 1)` of any finitely supported
   `Rule30ZeroBoundary.zrow L` (`∀ k, B₀ < k → L k = false`) as a natural number
   `zrowAntiDiag L B₀ M`, for every `M ≥ max 1 B₀`:
   - `grayCode (A (M + 1)) = A M ||| (2 * A (M - 1))`, equivalently
     `A (M + 1) = grayInv (A M ||| (2 * A (M - 1)))`, with column-`-1` readout
     `zrow L M 1 = (A (M + 1) % 2 == 1) = pop2 (A M ||| (2 * A (M - 1)))`;
   - Exact submask dominance, bilinear submask parity, and shift-free vertical-rise parity
     `(X₂ % 2 == 1) = pop2 (X₁ &&& (X₁ ^^^ X₀))`;
   - Exact integer run-balance law relating `popcount`, `11`-bond count `bonds1`, and `grayCode`.

## Relation to existing modules

- **`Rule30AlgebraicDegree`** (`rule30_exact_anf_degree_all_n`, `leftPerm_subcube_vanish_of_ge_two_mul`),
  **`Rule30TopCoefficient`**, and **`Rule30LinearComplexity`** (`evol_full_cone_parity_vanish_and_corner_boost`):
  establish that `evol · h 0` has exact ANF degree `2h - 1`, vanishing `≥ 2h` subcube parities,
  and vanishing full-cone parity; `evol_second_left_edge_deriv` complements these by evaluating the
  exact second-order near-left-edge derivative on `Rule30LinearComplexity.subcubeXorSum`.
- **`Rule30ZeroBoundary`**: defines `zrow` and its zero-wall dynamics; here we express its
  anti-diagonals via binary Gray code, its inverse, shift-free vertical-rise parity, and integer
  run balance (defining lightweight local `bitWeight` to avoid pulling heavy unrelated imports such
  as `Rule30PeriodThreeArithmeticH` or `Rule30ZeroCoastBridge`).
- **`Rule30CurtisHedlundShift`** (`flipSite`), **`Rule30Diagonals`** (`cell_eq_false_of_gt`,
  `R_zero`, `R_one_succ`, `R_step`), and **`Rule30LightCone`** (`evol_flip_leftmost`): reused
  directly; here we prove two infinite-horizon pair-flip cancellation kernels on `111` and `010001`
  right tails and all single-seed ages `2k + 3` and `8k + 4`.

## What is not claimed

No direct bearing on Rule 30 Prize Problems 1, 2, or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightTipPairKernelAndZbl
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule cell)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Diagonals (R cell_eq_false_of_gt R_zero R_one_succ R_step)
open Ruliology.CellularAutomata.Rule30LightCone (evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30ZeroBoundary (zrow zrow_wall zrow_succ zrow_zero_of_pos)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (flipSite)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell subcubeXorSum)
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate (evol_cone evol_succ_first)

/-! ## Section 1: Universal second-left-edge Möbius derivative -/

private theorem flipSite_comm (z : Int → Bool) (p q : Int) :
    flipSite p (flipSite q z) = flipSite q (flipSite p z) := by
  funext y; unfold flipSite
  by_cases h1 : y = p <;> by_cases h2 : y = q <;> simp_all

private theorem subcubeXorSum_cons_flip (z : Int → Bool) (v : Int) (vs : List Int)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum z (v :: vs) f =
      xor (subcubeXorSum z vs f) (subcubeXorSum (flipSite v z) vs f) := by
  conv => lhs; unfold subcubeXorSum
  by_cases hz : z v = false
  · have h0 : setCell z v false = z := by
      funext q; unfold setCell; by_cases hq : q = v <;> simp [hq, hz]
    have h1 : setCell z v true = flipSite v z := by
      funext q; unfold setCell flipSite; by_cases hq : q = v <;> simp [hq, hz]
    rw [h0, h1]
  · have hzt : z v = true := by cases h : z v <;> simp_all
    have h0 : setCell z v false = flipSite v z := by
      funext q; unfold setCell flipSite; by_cases hq : q = v <;> simp [hq, hzt]
    have h1 : setCell z v true = z := by
      funext q; unfold setCell; by_cases hq : q = v <;> simp [hq, hzt]
    rw [h0, h1, Bool.xor_comm]

private theorem evol_left_corner_flip (h : Nat) (x : Int → Bool) (p : Int) :
    evol (flipSite (p - (h : Int)) x) h p = !(evol x h p) :=
  evol_flip_leftmost h p
    (fun q hq _ => by unfold flipSite; rw [ite_eq_right (by omega)])
    (by simp [flipSite])

/-- First-order derivative of `evol · h' 0` at `-(h' - 1)`. -/
def leftEdgeD (h' : Nat) (r : Int → Bool) : Bool :=
  subcubeXorSum r [-((h' - 1 : Nat) : Int)] (fun u => evol u h' 0)

private theorem leftEdgeD_eq_flip (h' : Nat) (r : Int → Bool) :
    leftEdgeD h' r = xor (evol r h' 0) (evol (flipSite (-((h' - 1 : Nat) : Int)) r) h' 0) := by
  unfold leftEdgeD
  rw [subcubeXorSum_cons_flip]
  rfl

private theorem leftEdgeD_kill_left (h' : Nat) (hh' : 1 ≤ h') (u : Int → Bool) :
    xor (evol u h' 0) (evol (flipSite (-((h' - 1 : Nat) : Int)) u) h' 0) =
    xor (evol (setCell u (-(h' : Int)) false) h' 0)
        (evol (flipSite (-((h' - 1 : Nat) : Int)) (setCell u (-(h' : Int)) false)) h' 0) := by
  by_cases hu : u (-(h' : Int)) = false
  · have heq : setCell u (-(h' : Int)) false = u := by
      funext y; unfold setCell; by_cases hy : y = -(h' : Int) <;> simp [hy, hu]
    rw [heq]
  · have hut : u (-(h' : Int)) = true := by cases h : u (-(h' : Int)) <;> simp_all
    have hfl : setCell u (-(h' : Int)) false = flipSite (0 - (h' : Int)) u := by
      funext y; unfold setCell flipSite; rw [Int.zero_sub]
      by_cases hy : y = -(h' : Int) <;> simp [hy, hut]
    have hfl2 : flipSite (-((h' - 1 : Nat) : Int)) (setCell u (-(h' : Int)) false) =
        flipSite (0 - (h' : Int)) (flipSite (-((h' - 1 : Nat) : Int)) u) := by
      funext y; unfold setCell flipSite; rw [Int.zero_sub]
      by_cases h1 : y = -((h' - 1 : Nat) : Int)
      · subst h1
        have hne : -((h' - 1 : Nat) : Int) ≠ -(h' : Int) := by omega
        simp [hne]
      · by_cases h2 : y = -(h' : Int)
        · subst h2; simp [h1, hut]
        · simp [h1, h2]
    rw [hfl2, hfl, evol_left_corner_flip h' u 0,
        evol_left_corner_flip h' (flipSite (-((h' - 1 : Nat) : Int)) u) 0]
    cases evol u h' 0 <;> cases evol (flipSite (-((h' - 1 : Nat) : Int)) u) h' 0 <;> rfl

private theorem leftEdgeD_cone_indep (h' : Nat) (hh' : 2 ≤ h') (r1 r2 : Int → Bool)
    (hc : ∀ y : Int, -((h' - 2 : Nat) : Int) ≤ y → y ≤ (h' : Int) → r1 y = r2 y) :
    leftEdgeD h' r1 = leftEdgeD h' r2 := by
  rw [leftEdgeD_eq_flip, leftEdgeD_eq_flip]
  have hnorm : ∀ r : Int → Bool,
      xor (evol r h' 0) (evol (flipSite (-((h' - 1 : Nat) : Int)) r) h' 0) =
      xor (evol (setCell (setCell r (-(h' : Int)) false) (-((h' - 1 : Nat) : Int)) false) h' 0)
          (evol (setCell (setCell r (-(h' : Int)) false) (-((h' - 1 : Nat) : Int)) true) h' 0) := by
    intro r
    rw [leftEdgeD_kill_left h' (by omega) r]
    let u0 := setCell r (-(h' : Int)) false
    by_cases h1 : u0 (-((h' - 1 : Nat) : Int)) = false
    · have ha : setCell u0 (-((h' - 1 : Nat) : Int)) false = u0 := by
        funext y; unfold setCell; by_cases hy : y = -((h' - 1 : Nat) : Int) <;> simp [hy, h1]
      have hb : setCell u0 (-((h' - 1 : Nat) : Int)) true = flipSite (-((h' - 1 : Nat) : Int)) u0 := by
        funext y; unfold setCell flipSite; by_cases hy : y = -((h' - 1 : Nat) : Int) <;> simp [hy, h1]
      rw [ha, hb]
    · have h1t : u0 (-((h' - 1 : Nat) : Int)) = true := by cases h : u0 (-((h' - 1 : Nat) : Int)) <;> simp_all
      have ha : setCell u0 (-((h' - 1 : Nat) : Int)) true = u0 := by
        funext y; unfold setCell; by_cases hy : y = -((h' - 1 : Nat) : Int) <;> simp [hy, h1t]
      have hb : setCell u0 (-((h' - 1 : Nat) : Int)) false = flipSite (-((h' - 1 : Nat) : Int)) u0 := by
        funext y; unfold setCell flipSite; by_cases hy : y = -((h' - 1 : Nat) : Int) <;> simp [hy, h1t]
      rw [ha, hb, Bool.xor_comm]
  rw [hnorm r1, hnorm r2]
  congr 1
  · apply evol_cone h' _ _ 0
    intro y hy1 hy2; unfold setCell
    by_cases h1 : y = -((h' - 1 : Nat) : Int)
    · simp [h1]
    · by_cases h2 : y = -(h' : Int)
      · simp [h2]
      · simp [h1, h2, hc y (by omega) (by omega)]
  · apply evol_cone h' _ _ 0
    intro y hy1 hy2; unfold setCell
    by_cases h1 : y = -((h' - 1 : Nat) : Int)
    · simp [h1]
    · by_cases h2 : y = -(h' : Int)
      · simp [h2]
      · simp [h1, h2, hc y (by omega) (by omega)]

private theorem evol_deriv_m1 (h : Nat) (hh : 2 ≤ h) (x : Int → Bool) :
    xor (evol x h 0) (evol (flipSite (-((h - 1 : Nat) : Int)) x) h 0) =
      xor (!(x (-((h - 2 : Nat) : Int)))) (leftEdgeD (h - 1) (evol x 1)) := by
  cases h with
  | zero => omega
  | succ h' =>
    have hh' : 1 ≤ h' := by omega
    have hdecomp : ∀ u : Int → Bool,
        evol u (h' + 1) 0 =
          xor (evol u 1 (-(h' : Int))) (evol (setCell (evol u 1) (-(h' : Int)) false) h' 0) := by
      intro u
      rw [evol_succ_first u h' 0]
      by_cases hb : evol u 1 (-(h' : Int)) = false
      · have heq : setCell (evol u 1) (-(h' : Int)) false = evol u 1 := by
          funext y; unfold setCell; by_cases hy : y = -(h' : Int) <;> simp [hy, hb]
        rw [hb, heq, Bool.false_xor]
      · have hbt : evol u 1 (-(h' : Int)) = true := by cases h : evol u 1 (-(h' : Int)) <;> simp_all
        have hfl : setCell (evol u 1) (-(h' : Int)) false = flipSite (0 - (h' : Int)) (evol u 1) := by
          funext y; unfold setCell flipSite; rw [Int.zero_sub]
          by_cases hy : y = -(h' : Int) <;> simp [hy, hbt]
        rw [hbt, hfl, evol_left_corner_flip h' (evol u 1) 0, Bool.true_xor, Bool.not_not]
    have hp1 : -((h' + 1 - 1 : Nat) : Int) = -(h' : Int) := by omega
    have hp2 : -((h' + 1 - 2 : Nat) : Int) = -((h' - 1 : Nat) : Int) := by omega
    rw [hp1, hp2, hdecomp x, hdecomp (flipSite (-(h' : Int)) x)]
    have hstep_head : xor (evol x 1 (-(h' : Int))) (evol (flipSite (-(h' : Int)) x) 1 (-(h' : Int))) =
        !(x (-((h' - 1 : Nat) : Int))) := by
      show xor (rule (x (-(h' : Int) - 1)) (x (-(h' : Int))) (x (-(h' : Int) + 1)))
               (rule (flipSite (-(h' : Int)) x (-(h' : Int) - 1))
                     (flipSite (-(h' : Int)) x (-(h' : Int)))
                     (flipSite (-(h' : Int)) x (-(h' : Int) + 1))) =
           !(x (-((h' - 1 : Nat) : Int)))
      unfold flipSite rule
      simp only [show -(h' : Int) - 1 ≠ -(h' : Int) by omega,
                 show -(h' : Int) + 1 = -((h' - 1 : Nat) : Int) by omega,
                 show -((h' - 1 : Nat) : Int) ≠ -(h' : Int) by omega, ↓reduceIte]
      cases x (-(h' : Int) - 1) <;> cases x (-(h' : Int)) <;> cases x (-((h' - 1 : Nat) : Int)) <;> rfl
    have hfl1 : evol (setCell (evol (flipSite (-(h' : Int)) x) 1) (-(h' : Int)) false) h' 0 =
        evol (flipSite (-((h' - 1 : Nat) : Int)) (setCell (evol x 1) (-(h' : Int)) false)) h' 0 := by
      apply evol_cone h' _ _ 0
      intro y hy1 hy2
      unfold setCell flipSite
      by_cases hy0 : y = -(h' : Int)
      · simp [hy0, show -(h' : Int) ≠ -((h' - 1 : Nat) : Int) by omega]
      · by_cases hy_m1 : y = -((h' - 1 : Nat) : Int)
        · subst hy_m1
          simp only [hy0, ↓reduceIte]
          show rule (if -((h' - 1 : Nat) : Int) - 1 = -(h' : Int) then !(x _) else x _)
                    (if -((h' - 1 : Nat) : Int) = -(h' : Int) then !(x _) else x _)
                    (if -((h' - 1 : Nat) : Int) + 1 = -(h' : Int) then !(x _) else x _) =
               !(rule (x _) (x _) (x _))
          simp only [show -((h' - 1 : Nat) : Int) - 1 = -(h' : Int) by omega,
                     show -((h' - 1 : Nat) : Int) ≠ -(h' : Int) by omega,
                     show -((h' - 1 : Nat) : Int) + 1 ≠ -(h' : Int) by omega, ↓reduceIte]
          unfold rule
          cases x (-(h' : Int)) <;>
            cases (x (-((h' - 1 : Nat) : Int)) || x (-((h' - 1 : Nat) : Int) + 1)) <;> rfl
        · simp only [hy0, hy_m1, ↓reduceIte]
          show rule (if y - 1 = -(h' : Int) then !(x _) else x _)
                    (if y = -(h' : Int) then !(x _) else x _)
                    (if y + 1 = -(h' : Int) then !(x _) else x _) =
               rule (x (y - 1)) (x y) (x (y + 1))
          simp only [show y - 1 ≠ -(h' : Int) by omega, hy0,
                     show y + 1 ≠ -(h' : Int) by omega, ↓reduceIte]
    have hkill : xor (evol (setCell (evol x 1) (-(h' : Int)) false) h' 0)
                     (evol (flipSite (-((h' - 1 : Nat) : Int)) (setCell (evol x 1) (-(h' : Int)) false)) h' 0) =
                 leftEdgeD h' (evol x 1) := by
      rw [leftEdgeD_eq_flip]
      exact (leftEdgeD_kill_left h' hh' (evol x 1)).symm
    rw [hfl1]
    have hrearr : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [hrearr, hstep_head, hkill, show h' + 1 - 1 = h' by omega]

/-- **Universal second-left-edge Möbius derivative:**
    For every horizon `h ≥ 2` and every initial configuration `z : Int → Bool`,
    `subcubeXorSum z [-(h - 1), -(h - 2)] (fun x => evol x h 0) = (h % 2 == 1)`. -/
theorem evol_second_left_edge_deriv (h : Nat) (hh : 2 ≤ h) (z : Int → Bool) :
    subcubeXorSum z [-((h - 1 : Nat) : Int), -((h - 2 : Nat) : Int)] (fun x => evol x h 0) =
      (h % 2 == 1) := by
  induction h generalizing z with
  | zero => omega
  | succ h' ih =>
    by_cases h2 : h' = 1
    · subst h2
      rw [subcubeXorSum_cons_flip, subcubeXorSum_cons_flip, subcubeXorSum_cons_flip]
      simp only [subcubeXorSum, show (-((1 + 1 - 1 : Nat) : Int)) = -1 by omega,
                 show (-((1 + 1 - 2 : Nat) : Int)) = 0 by omega]
      show xor (xor (rule (rule (z (-2)) (z (-1)) (z 0)) (rule (z (-1)) (z 0) (z 1)) (rule (z 0) (z 1) (z 2)))
                    (rule (rule (flipSite 0 z (-2)) (flipSite 0 z (-1)) (flipSite 0 z 0))
                          (rule (flipSite 0 z (-1)) (flipSite 0 z 0) (flipSite 0 z 1))
                          (rule (flipSite 0 z 0) (flipSite 0 z 1) (flipSite 0 z 2))))
               (xor (rule (rule (flipSite (-1) z (-2)) (flipSite (-1) z (-1)) (flipSite (-1) z 0))
                          (rule (flipSite (-1) z (-1)) (flipSite (-1) z 0) (flipSite (-1) z 1))
                          (rule (flipSite (-1) z 0) (flipSite (-1) z 1) (flipSite (-1) z 2)))
                    (rule (rule (flipSite 0 (flipSite (-1) z) (-2)) (flipSite 0 (flipSite (-1) z) (-1)) (flipSite 0 (flipSite (-1) z) 0))
                          (rule (flipSite 0 (flipSite (-1) z) (-1)) (flipSite 0 (flipSite (-1) z) 0) (flipSite 0 (flipSite (-1) z) 1))
                          (rule (flipSite 0 (flipSite (-1) z) 0) (flipSite 0 (flipSite (-1) z) 1) (flipSite 0 (flipSite (-1) z) 2)))) = false
      unfold flipSite rule
      cases z (-2) <;> cases z (-1) <;> cases z 0 <;> cases z 1 <;> cases z 2 <;> decide
    · have hh' : 2 ≤ h' := by omega
      have hswap :
          subcubeXorSum z [-((h' + 1 - 1 : Nat) : Int), -((h' + 1 - 2 : Nat) : Int)] (fun x => evol x (h' + 1) 0) =
          xor (xor (evol z (h' + 1) 0) (evol (flipSite (-((h' + 1 - 1 : Nat) : Int)) z) (h' + 1) 0))
              (xor (evol (flipSite (-((h' + 1 - 2 : Nat) : Int)) z) (h' + 1) 0)
                   (evol (flipSite (-((h' + 1 - 1 : Nat) : Int)) (flipSite (-((h' + 1 - 2 : Nat) : Int)) z)) (h' + 1) 0)) := by
        rw [subcubeXorSum_cons_flip, subcubeXorSum_cons_flip, subcubeXorSum_cons_flip]
        simp only [subcubeXorSum]
        rw [flipSite_comm z (-((h' + 1 - 1 : Nat) : Int)) (-((h' + 1 - 2 : Nat) : Int))]
        cases evol z (h' + 1) 0 <;>
          cases evol (flipSite (-((h' + 1 - 2 : Nat) : Int)) z) (h' + 1) 0 <;>
          cases evol (flipSite (-((h' + 1 - 1 : Nat) : Int)) z) (h' + 1) 0 <;>
          cases evol (flipSite (-((h' + 1 - 2 : Nat) : Int)) (flipSite (-((h' + 1 - 1 : Nat) : Int)) z)) (h' + 1) 0 <;> rfl
      rw [hswap, evol_deriv_m1 (h' + 1) (by omega) z,
          evol_deriv_m1 (h' + 1) (by omega) (flipSite (-((h' + 1 - 2 : Nat) : Int)) z)]
      have hrearr : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
        intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      rw [hrearr]
      have hlin : xor (!(z (-((h' + 1 - 2 : Nat) : Int))))
                      (!(flipSite (-((h' + 1 - 2 : Nat) : Int)) z (-((h' + 1 - 2 : Nat) : Int)))) = true := by
        unfold flipSite; simp
      have hd_eq : leftEdgeD h' (evol (flipSite (-((h' + 1 - 2 : Nat) : Int)) z) 1) =
          leftEdgeD h' (flipSite (-((h' - 2 : Nat) : Int)) (evol z 1)) := by
        apply leftEdgeD_cone_indep h' hh'
        intro y hy1 hy2
        by_cases hy : y = -((h' - 2 : Nat) : Int)
        · subst hy
          show rule (flipSite (-((h' + 1 - 2 : Nat) : Int)) z (-((h' - 2 : Nat) : Int) - 1))
                    (flipSite (-((h' + 1 - 2 : Nat) : Int)) z (-((h' - 2 : Nat) : Int)))
                    (flipSite (-((h' + 1 - 2 : Nat) : Int)) z (-((h' - 2 : Nat) : Int) + 1)) =
               flipSite (-((h' - 2 : Nat) : Int)) (evol z 1) (-((h' - 2 : Nat) : Int))
          unfold flipSite
          simp only [show -((h' - 2 : Nat) : Int) - 1 = -((h' + 1 - 2 : Nat) : Int) by omega,
                     show -((h' - 2 : Nat) : Int) ≠ -((h' + 1 - 2 : Nat) : Int) by omega,
                     show -((h' - 2 : Nat) : Int) + 1 ≠ -((h' + 1 - 2 : Nat) : Int) by omega, ↓reduceIte]
          show rule (!(z (-((h' + 1 - 2 : Nat) : Int)))) (z _) (z _) =
               !(rule (z (-((h' - 2 : Nat) : Int) - 1)) (z _) (z _))
          rw [show -((h' - 2 : Nat) : Int) - 1 = -((h' + 1 - 2 : Nat) : Int) by omega]
          unfold rule
          cases z (-((h' + 1 - 2 : Nat) : Int)) <;>
            cases (z (-((h' - 2 : Nat) : Int)) || z (-((h' - 2 : Nat) : Int) + 1)) <;> rfl
        · show rule (flipSite (-((h' + 1 - 2 : Nat) : Int)) z (y - 1))
                    (flipSite (-((h' + 1 - 2 : Nat) : Int)) z y)
                    (flipSite (-((h' + 1 - 2 : Nat) : Int)) z (y + 1)) =
               flipSite (-((h' - 2 : Nat) : Int)) (evol z 1) y
          unfold flipSite
          simp only [hy, show y - 1 ≠ -((h' + 1 - 2 : Nat) : Int) by omega,
                     show y ≠ -((h' + 1 - 2 : Nat) : Int) by omega,
                     show y + 1 ≠ -((h' + 1 - 2 : Nat) : Int) by omega, ↓reduceIte]
          rfl
      have hih : xor (leftEdgeD h' (evol z 1))
                     (leftEdgeD h' (flipSite (-((h' - 2 : Nat) : Int)) (evol z 1))) = (h' % 2 == 1) := by
        have hthis := ih hh' (evol z 1)
        rw [subcubeXorSum_cons_flip, subcubeXorSum_cons_flip, subcubeXorSum_cons_flip] at hthis
        simp only [subcubeXorSum] at hthis
        rw [leftEdgeD_eq_flip, leftEdgeD_eq_flip]
        rw [flipSite_comm (evol z 1) (-((h' - 1 : Nat) : Int)) (-((h' - 2 : Nat) : Int))]
        rw [← hthis]
        cases evol (evol z 1) h' 0 <;>
          cases evol (flipSite (-((h' - 2 : Nat) : Int)) (evol z 1)) h' 0 <;>
          cases evol (flipSite (-((h' - 1 : Nat) : Int)) (evol z 1)) h' 0 <;>
          cases evol (flipSite (-((h' - 2 : Nat) : Int)) (flipSite (-((h' - 1 : Nat) : Int)) (evol z 1))) h' 0 <;> rfl
      rw [hlin, show h' + 1 - 1 = h' by omega, hd_eq, hih]
      by_cases hm : h' % 2 = 0
      · have h1 : (h' + 1) % 2 = 1 := by omega
        simp [hm, h1]
      · have h1 : h' % 2 = 1 := by omega
        have h2' : (h' + 1) % 2 = 0 := by omega
        simp [h1, h2']

/-! ## Section 2: All-horizon right-tip pair-flip kernels (`111` and `010001` tails) -/

/-- **General right-tail `111` pair-flip kernel:**
    For every configuration `z : Int → Bool` ending in `111` at `[t - 2 .. t]` with `z x = false`
    for all `x > t`, flipping `t - 1` vs flipping `t` agrees on every site `x ≤ t + h - 2` for
    every future horizon `h : Nat`. -/
theorem right_tail_111_two_step_pair_kernel (z : Int → Bool) (t : Int)
    (ht2 : z (t - 2) = true) (ht1 : z (t - 1) = true) (ht0 : z t = true)
    (hgt : ∀ x : Int, t < x → z x = false) :
    ∀ h : Nat, ∀ x : Int, x ≤ t + (h : Int) - 2 →
      evol (flipSite (t - 1) z) h x = evol (flipSite t z) h x := by
  let A : Nat → Int → Bool := evol (flipSite (t - 1) z)
  let B : Nat → Int → Bool := evol (flipSite t z)
  have hbase :
      (∀ x : Int, x ≤ t → A 1 x = B 1 x) ∧
      A 1 (t - 1) = false ∧ A 1 t = true ∧
      A 1 (t + 1) = true ∧ B 1 (t + 1) = false ∧
      (∀ x : Int, t + 1 < x → A 1 x = false ∧ B 1 x = false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      show rule (flipSite (t - 1) z (x - 1)) (flipSite (t - 1) z x) (flipSite (t - 1) z (x + 1)) =
           rule (flipSite t z (x - 1)) (flipSite t z x) (flipSite t z (x + 1))
      unfold flipSite rule
      by_cases hx3 : x ≤ t - 3
      · simp [show x - 1 ≠ t - 1 by omega, show x - 1 ≠ t by omega,
              show x ≠ t - 1 by omega, show x ≠ t by omega,
              show x + 1 ≠ t - 1 by omega, show x + 1 ≠ t by omega]
      · by_cases hx2 : x = t - 2
        · subst hx2
          simp [show t - 2 - 1 ≠ t - 1 by omega, show t - 2 - 1 ≠ t by omega,
                show t - 2 ≠ t - 1 by omega, show t - 2 ≠ t by omega,
                show t - 2 + 1 = t - 1 by omega, ht2]
        · by_cases hx1 : x = t - 1
          · subst hx1
            simp [show t - 1 - 1 ≠ t - 1 by omega, show t - 1 - 1 ≠ t by omega,
                  show t - 1 ≠ t by omega, show t - 1 + 1 = t by omega,
                  show t ≠ t - 1 by omega, ht0, ht1]
          · have hx0 : x = t := by omega
            rw [hx0]
            simp [show t - 1 ≠ t by omega, show t ≠ t - 1 by omega,
                  show t + 1 ≠ t - 1 by omega, show t + 1 ≠ t by omega,
                  ht0, ht1, hgt (t + 1) (by omega)]
    · show rule (flipSite (t - 1) z (t - 1 - 1)) (flipSite (t - 1) z (t - 1)) (flipSite (t - 1) z (t - 1 + 1)) = false
      unfold flipSite rule
      simp [show t - 1 - 1 = t - 2 by omega, show t - 2 ≠ t - 1 by omega,
            show t - 1 + 1 = t by omega, show t ≠ t - 1 by omega, ht0, ht1, ht2]
    · show rule (flipSite (t - 1) z (t - 1)) (flipSite (t - 1) z t) (flipSite (t - 1) z (t + 1)) = true
      unfold flipSite rule
      simp [show t ≠ t - 1 by omega, show t + 1 ≠ t - 1 by omega, ht0, ht1, hgt (t + 1) (by omega)]
    · show rule (flipSite (t - 1) z (t + 1 - 1)) (flipSite (t - 1) z (t + 1)) (flipSite (t - 1) z (t + 1 + 1)) = true
      unfold flipSite rule
      simp [show t + 1 - 1 = t by omega, show t ≠ t - 1 by omega,
            show t + 1 ≠ t - 1 by omega, show t + 1 + 1 ≠ t - 1 by omega,
            ht0, hgt (t + 1) (by omega), hgt (t + 1 + 1) (by omega)]
    · show rule (flipSite t z (t + 1 - 1)) (flipSite t z (t + 1)) (flipSite t z (t + 1 + 1)) = false
      unfold flipSite rule
      simp [show t + 1 - 1 = t by omega, show t + 1 ≠ t by omega, show t + 1 + 1 ≠ t by omega,
            ht0, hgt (t + 1) (by omega), hgt (t + 1 + 1) (by omega)]
    · intro x hx; constructor
      · show rule (flipSite (t - 1) z (x - 1)) (flipSite (t - 1) z x) (flipSite (t - 1) z (x + 1)) = false
        unfold flipSite rule
        simp [show x - 1 ≠ t - 1 by omega, show x ≠ t - 1 by omega, show x + 1 ≠ t - 1 by omega,
              hgt (x - 1) (by omega), hgt x (by omega), hgt (x + 1) (by omega)]
      · show rule (flipSite t z (x - 1)) (flipSite t z x) (flipSite t z (x + 1)) = false
        unfold flipSite rule
        simp [show x - 1 ≠ t by omega, show x ≠ t by omega, show x + 1 ≠ t by omega,
              hgt (x - 1) (by omega), hgt x (by omega), hgt (x + 1) (by omega)]
  have hstep2 : ∀ j : Nat,
      let h1 := 2 * j + 1
      let s := t + (h1 : Int)
      (∀ x : Int, x ≤ s - 1 → A h1 x = B h1 x) ∧
      A h1 (s - 2) = false ∧ A h1 (s - 1) = true ∧ A h1 s = true ∧ B h1 s = false ∧
      (∀ x : Int, s < x → A h1 x = false ∧ B h1 x = false) := by
    intro j
    induction j with
    | zero =>
      dsimp only
      rw [show t + ((2 * 0 + 1 : Nat) : Int) = t + 1 by omega,
          show t + 1 - 1 = t by omega, show t + 1 - 2 = t - 1 by omega]
      exact hbase
    | succ j' ih =>
      dsimp only at ih ⊢
      obtain ⟨heq, ha2, ha1, ha0, hb0, hgt0⟩ := ih
      let h1 := 2 * j' + 1
      let s := t + (h1 : Int)
      have hb1 : B h1 (s - 1) = true := by rw [← heq (s - 1) (by omega)]; exact ha1
      have hmid_eq : ∀ x : Int, x ≤ s - 1 → A (h1 + 1) x = B (h1 + 1) x := by
        intro x hx
        show rule (A h1 (x - 1)) (A h1 x) (A h1 (x + 1)) =
             rule (B h1 (x - 1)) (B h1 x) (B h1 (x + 1))
        by_cases hxm : x ≤ s - 2
        · rw [heq (x - 1) (by omega), heq x (by omega), heq (x + 1) (by omega)]
        · have hx1 : x = s - 1 := by omega
          subst hx1
          unfold rule
          rw [heq (s - 1 - 1) (by omega), ha1, hb1, Bool.true_or, Bool.true_or]
      have hmid_Asm1 : A (h1 + 1) (s - 1) = true := by
        show rule (A h1 (s - 1 - 1)) (A h1 (s - 1)) (A h1 (s - 1 + 1)) = true
        rw [show s - 1 - 1 = s - 2 by omega, ha2, ha1]; rfl
      have hmid_Bsm1 : B (h1 + 1) (s - 1) = true := by
        rw [← hmid_eq (s - 1) (by omega)]; exact hmid_Asm1
      have hmid_As : A (h1 + 1) s = false := by
        show rule (A h1 (s - 1)) (A h1 s) (A h1 (s + 1)) = false
        rw [ha1, ha0, (hgt0 (s + 1) (by omega)).1]; rfl
      have hmid_Bs : B (h1 + 1) s = true := by
        show rule (B h1 (s - 1)) (B h1 s) (B h1 (s + 1)) = true
        rw [hb1, hb0, (hgt0 (s + 1) (by omega)).2]; rfl
      have hmid_As1 : A (h1 + 1) (s + 1) = true := by
        show rule (A h1 (s + 1 - 1)) (A h1 (s + 1)) (A h1 (s + 1 + 1)) = true
        rw [show s + 1 - 1 = s by omega, ha0, (hgt0 (s + 1) (by omega)).1, (hgt0 (s + 1 + 1) (by omega)).1]; rfl
      have hmid_Bs1 : B (h1 + 1) (s + 1) = false := by
        show rule (B h1 (s + 1 - 1)) (B h1 (s + 1)) (B h1 (s + 1 + 1)) = false
        rw [show s + 1 - 1 = s by omega, hb0, (hgt0 (s + 1) (by omega)).2, (hgt0 (s + 1 + 1) (by omega)).2]; rfl
      have hmid_gt : ∀ x : Int, s + 1 < x → A (h1 + 1) x = false ∧ B (h1 + 1) x = false := by
        intro x hx; constructor
        · show rule (A h1 (x - 1)) (A h1 x) (A h1 (x + 1)) = false
          rw [(hgt0 (x - 1) (by omega)).1, (hgt0 x (by omega)).1, (hgt0 (x + 1) (by omega)).1]; rfl
        · show rule (B h1 (x - 1)) (B h1 x) (B h1 (x + 1)) = false
          rw [(hgt0 (x - 1) (by omega)).2, (hgt0 x (by omega)).2, (hgt0 (x + 1) (by omega)).2]; rfl
      have hh2 : 2 * (j' + 1) + 1 = (h1 + 1) + 1 := by omega
      have hs2 : t + ((2 * (j' + 1) + 1 : Nat) : Int) = s + 2 := by omega
      rw [hs2, hh2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        show rule (A (h1 + 1) (x - 1)) (A (h1 + 1) x) (A (h1 + 1) (x + 1)) =
             rule (B (h1 + 1) (x - 1)) (B (h1 + 1) x) (B (h1 + 1) (x + 1))
        by_cases hxm : x ≤ s - 2
        · rw [hmid_eq (x - 1) (by omega), hmid_eq x (by omega), hmid_eq (x + 1) (by omega)]
        · by_cases hx1 : x = s - 1
          · subst hx1
            unfold rule
            rw [hmid_eq (s - 1 - 1) (by omega), hmid_Asm1, hmid_Bsm1, Bool.true_or, Bool.true_or]
          · by_cases hx0 : x = s
            · subst hx0
              rw [hmid_Asm1, hmid_Bsm1, hmid_As, hmid_Bs, hmid_As1, hmid_Bs1]; rfl
            · have hxp1 : x = s + 1 := by omega
              subst hxp1
              rw [show s + 1 - 1 = s by omega, hmid_As, hmid_Bs, hmid_As1, hmid_Bs1,
                  (hmid_gt (s + 1 + 1) (by omega)).1, (hmid_gt (s + 1 + 1) (by omega)).2]; rfl
      · show rule (A (h1 + 1) (s + 2 - 2 - 1)) (A (h1 + 1) (s + 2 - 2)) (A (h1 + 1) (s + 2 - 2 + 1)) = false
        rw [show s + 2 - 2 - 1 = s - 1 by omega, show s + 2 - 2 = s by omega,
            hmid_Asm1, hmid_As, hmid_As1]; rfl
      · show rule (A (h1 + 1) (s + 2 - 1 - 1)) (A (h1 + 1) (s + 2 - 1)) (A (h1 + 1) (s + 2 - 1 + 1)) = true
        rw [show s + 2 - 1 - 1 = s by omega, show s + 2 - 1 = s + 1 by omega,
            hmid_As, hmid_As1, (hmid_gt (s + 1 + 1) (by omega)).1]; rfl
      · show rule (A (h1 + 1) (s + 2 - 1)) (A (h1 + 1) (s + 2)) (A (h1 + 1) (s + 2 + 1)) = true
        rw [show s + 2 - 1 = s + 1 by omega, hmid_As1,
            (hmid_gt (s + 2) (by omega)).1, (hmid_gt (s + 2 + 1) (by omega)).1]; rfl
      · show rule (B (h1 + 1) (s + 2 - 1)) (B (h1 + 1) (s + 2)) (B (h1 + 1) (s + 2 + 1)) = false
        rw [show s + 2 - 1 = s + 1 by omega, hmid_Bs1,
            (hmid_gt (s + 2) (by omega)).2, (hmid_gt (s + 2 + 1) (by omega)).2]; rfl
      · intro x hx; constructor
        · show rule (A (h1 + 1) (x - 1)) (A (h1 + 1) x) (A (h1 + 1) (x + 1)) = false
          rw [(hmid_gt (x - 1) (by omega)).1, (hmid_gt x (by omega)).1, (hmid_gt (x + 1) (by omega)).1]; rfl
        · show rule (B (h1 + 1) (x - 1)) (B (h1 + 1) x) (B (h1 + 1) (x + 1)) = false
          rw [(hmid_gt (x - 1) (by omega)).2, (hmid_gt x (by omega)).2, (hmid_gt (x + 1) (by omega)).2]; rfl
  intro h x hx
  cases h with
  | zero =>
    show flipSite (t - 1) z x = flipSite t z x
    unfold flipSite
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ h' =>
    by_cases hpar : h' % 2 = 0
    · have hk : h' + 1 = 2 * (h' / 2) + 1 := by omega
      have h1 := (hstep2 (h' / 2)).1 x (by omega)
      simpa [← hk] using h1
    · have hk : h' = 2 * (h' / 2) + 1 := by omega
      have ⟨heq, _, ha1, _, _, _⟩ := hstep2 (h' / 2)
      have hb1 : B (2 * (h' / 2) + 1) (t + ((2 * (h' / 2) + 1 : Nat) : Int) - 1) = true := by
        rw [← heq _ (by omega)]; exact ha1
      rw [hk]
      show rule (A (2 * (h' / 2) + 1) (x - 1)) (A (2 * (h' / 2) + 1) x) (A (2 * (h' / 2) + 1) (x + 1)) =
           rule (B (2 * (h' / 2) + 1) (x - 1)) (B (2 * (h' / 2) + 1) x) (B (2 * (h' / 2) + 1) (x + 1))
      by_cases hxm : x ≤ t + ((2 * (h' / 2) + 1 : Nat) : Int) - 2
      · rw [heq (x - 1) (by omega), heq x (by omega), heq (x + 1) (by omega)]
      · have hx1 : x = t + ((2 * (h' / 2) + 1 : Nat) : Int) - 1 := by omega
        subst hx1
        unfold rule
        rw [heq _ (by omega), ha1, hb1, Bool.true_or, Bool.true_or]

/-- **General right-tail `010001` pair-flip kernel:**
    For every configuration `z : Int → Bool` ending in `010001` at `[t - 5 .. t]` with `z x = false`
    for all `x > t`, flipping `t - 2` vs flipping `t` agrees on every site
    `x ≤ t + 2 * (h / 2) - 4` for every future horizon `h : Nat`. -/
theorem right_tail_010001_two_step_pair_kernel (z : Int → Bool) (t : Int)
    (ht5 : z (t - 5) = false) (ht4 : z (t - 4) = true) (ht3 : z (t - 3) = false)
    (ht2 : z (t - 2) = false) (ht1 : z (t - 1) = false) (ht0 : z t = true)
    (hgt : ∀ x : Int, t < x → z x = false) :
    ∀ h : Nat, ∀ x : Int, x ≤ t + ((2 * (h / 2) : Nat) : Int) - 4 →
      evol (flipSite (t - 2) z) h x = evol (flipSite t z) h x := by
  let A : Nat → Int → Bool := evol (flipSite (t - 2) z)
  let B : Nat → Int → Bool := evol (flipSite t z)
  have hinv : ∀ m : Nat,
      let s := t + ((2 * m : Nat) : Int)
      (∀ x : Int, x ≤ s - 3 → A (2 * m) x = B (2 * m) x) ∧
      A (2 * m) (s - 5) = false ∧ A (2 * m) (s - 4) = true ∧ A (2 * m) (s - 3) = false ∧
      A (2 * m) (s - 2) = true ∧ A (2 * m) (s - 1) = false ∧ A (2 * m) s = true ∧
      B (2 * m) (s - 2) = false ∧ B (2 * m) (s - 1) = false ∧ B (2 * m) s = false ∧
      (∀ x : Int, s < x → A (2 * m) x = false ∧ B (2 * m) x = false) := by
    intro m
    induction m with
    | zero =>
      dsimp only
      rw [show t + ((2 * 0 : Nat) : Int) = t by omega]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        show flipSite (t - 2) z x = flipSite t z x
        unfold flipSite; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · show flipSite (t - 2) z (t - 5) = false
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht5
      · show flipSite (t - 2) z (t - 4) = true
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht4
      · show flipSite (t - 2) z (t - 3) = false
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht3
      · show flipSite (t - 2) z (t - 2) = true
        unfold flipSite; rw [ite_eq_left rfl, ht2]; rfl
      · show flipSite (t - 2) z (t - 1) = false
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht1
      · show flipSite (t - 2) z t = true
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht0
      · show flipSite t z (t - 2) = false
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht2
      · show flipSite t z (t - 1) = false
        unfold flipSite; rw [ite_eq_right (by omega)]; exact ht1
      · show flipSite t z t = false
        unfold flipSite; rw [ite_eq_left rfl, ht0]; rfl
      · intro x hx; constructor
        · show flipSite (t - 2) z x = false
          unfold flipSite; rw [ite_eq_right (by omega)]; exact hgt x hx
        · show flipSite t z x = false
          unfold flipSite; rw [ite_eq_right (by omega)]; exact hgt x hx
    | succ m' ih =>
      dsimp only at ih ⊢
      obtain ⟨heq, ha5, ha4, ha3, ha2, ha1, ha0, hb2, hb1, hb0, hgt0⟩ := ih
      let s := t + ((2 * m' : Nat) : Int)
      have hb5 : B (2 * m') (s - 5) = false := by rw [← heq (s - 5) (by omega)]; exact ha5
      have hb4 : B (2 * m') (s - 4) = true := by rw [← heq (s - 4) (by omega)]; exact ha4
      have hb3 : B (2 * m') (s - 3) = false := by rw [← heq (s - 3) (by omega)]; exact ha3
      have hm_eq : ∀ x : Int, x ≤ s - 4 → A (2 * m' + 1) x = B (2 * m' + 1) x := by
        intro x hx
        show rule (A (2 * m') (x - 1)) (A (2 * m') x) (A (2 * m') (x + 1)) =
             rule (B (2 * m') (x - 1)) (B (2 * m') x) (B (2 * m') (x + 1))
        rw [heq (x - 1) (by omega), heq x (by omega), heq (x + 1) (by omega)]
      have hm_A4 : A (2 * m' + 1) (s - 4) = true := by
        show rule (A (2 * m') (s - 4 - 1)) (A (2 * m') (s - 4)) (A (2 * m') (s - 4 + 1)) = true
        rw [show s - 4 - 1 = s - 5 by omega, show s - 4 + 1 = s - 3 by omega, ha5, ha4, ha3]; rfl
      have hm_B4 : B (2 * m' + 1) (s - 4) = true := by rw [← hm_eq (s - 4) (by omega)]; exact hm_A4
      have hm_A3 : A (2 * m' + 1) (s - 3) = false := by
        show rule (A (2 * m') (s - 3 - 1)) (A (2 * m') (s - 3)) (A (2 * m') (s - 3 + 1)) = false
        rw [show s - 3 - 1 = s - 4 by omega, show s - 3 + 1 = s - 2 by omega, ha4, ha3, ha2]; rfl
      have hm_B3 : B (2 * m' + 1) (s - 3) = true := by
        show rule (B (2 * m') (s - 3 - 1)) (B (2 * m') (s - 3)) (B (2 * m') (s - 3 + 1)) = true
        rw [show s - 3 - 1 = s - 4 by omega, show s - 3 + 1 = s - 2 by omega, hb4, hb3, hb2]; rfl
      have hm_A2 : A (2 * m' + 1) (s - 2) = true := by
        show rule (A (2 * m') (s - 2 - 1)) (A (2 * m') (s - 2)) (A (2 * m') (s - 2 + 1)) = true
        rw [show s - 2 - 1 = s - 3 by omega, show s - 2 + 1 = s - 1 by omega, ha3, ha2, ha1]; rfl
      have hm_B2 : B (2 * m' + 1) (s - 2) = false := by
        show rule (B (2 * m') (s - 2 - 1)) (B (2 * m') (s - 2)) (B (2 * m') (s - 2 + 1)) = false
        rw [show s - 2 - 1 = s - 3 by omega, show s - 2 + 1 = s - 1 by omega, hb3, hb2, hb1]; rfl
      have hm_A1 : A (2 * m' + 1) (s - 1) = false := by
        show rule (A (2 * m') (s - 1 - 1)) (A (2 * m') (s - 1)) (A (2 * m') (s - 1 + 1)) = false
        rw [show s - 1 - 1 = s - 2 by omega, show s - 1 + 1 = s by omega, ha2, ha1, ha0]; rfl
      have hm_B1 : B (2 * m' + 1) (s - 1) = false := by
        show rule (B (2 * m') (s - 1 - 1)) (B (2 * m') (s - 1)) (B (2 * m') (s - 1 + 1)) = false
        rw [show s - 1 - 1 = s - 2 by omega, show s - 1 + 1 = s by omega, hb2, hb1, hb0]; rfl
      have hm_A0 : A (2 * m' + 1) s = true := by
        show rule (A (2 * m') (s - 1)) (A (2 * m') s) (A (2 * m') (s + 1)) = true
        rw [ha1, ha0, (hgt0 (s + 1) (by omega)).1]; rfl
      have hm_B0 : B (2 * m' + 1) s = false := by
        show rule (B (2 * m') (s - 1)) (B (2 * m') s) (B (2 * m') (s + 1)) = false
        rw [hb1, hb0, (hgt0 (s + 1) (by omega)).2]; rfl
      have hm_Ap1 : A (2 * m' + 1) (s + 1) = true := by
        show rule (A (2 * m') (s + 1 - 1)) (A (2 * m') (s + 1)) (A (2 * m') (s + 1 + 1)) = true
        rw [show s + 1 - 1 = s by omega, ha0, (hgt0 (s + 1) (by omega)).1, (hgt0 (s + 1 + 1) (by omega)).1]; rfl
      have hm_Bp1 : B (2 * m' + 1) (s + 1) = false := by
        show rule (B (2 * m') (s + 1 - 1)) (B (2 * m') (s + 1)) (B (2 * m') (s + 1 + 1)) = false
        rw [show s + 1 - 1 = s by omega, hb0, (hgt0 (s + 1) (by omega)).2, (hgt0 (s + 1 + 1) (by omega)).2]; rfl
      have hm_gt : ∀ x : Int, s + 1 < x → A (2 * m' + 1) x = false ∧ B (2 * m' + 1) x = false := by
        intro x hx; constructor
        · show rule (A (2 * m') (x - 1)) (A (2 * m') x) (A (2 * m') (x + 1)) = false
          rw [(hgt0 (x - 1) (by omega)).1, (hgt0 x (by omega)).1, (hgt0 (x + 1) (by omega)).1]; rfl
        · show rule (B (2 * m') (x - 1)) (B (2 * m') x) (B (2 * m') (x + 1)) = false
          rw [(hgt0 (x - 1) (by omega)).2, (hgt0 x (by omega)).2, (hgt0 (x + 1) (by omega)).2]; rfl
      have hs2 : t + ((2 * (m' + 1) : Nat) : Int) = s + 2 := by omega
      have hn2 : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
      rw [hs2, hn2]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        show rule (A (2 * m' + 1) (x - 1)) (A (2 * m' + 1) x) (A (2 * m' + 1) (x + 1)) =
             rule (B (2 * m' + 1) (x - 1)) (B (2 * m' + 1) x) (B (2 * m' + 1) (x + 1))
        by_cases h5 : x ≤ s - 5
        · rw [hm_eq (x - 1) (by omega), hm_eq x (by omega), hm_eq (x + 1) (by omega)]
        · by_cases h4 : x = s - 4
          · subst h4; unfold rule; rw [hm_eq (s - 4 - 1) (by omega), hm_A4, hm_B4, Bool.true_or, Bool.true_or]
          · by_cases h3 : x = s - 3
            · subst h3; rw [show s - 3 - 1 = s - 4 by omega, show s - 3 + 1 = s - 2 by omega,
                            hm_A4, hm_B4, hm_A3, hm_B3, hm_A2, hm_B2]; rfl
            · by_cases h2 : x = s - 2
              · subst h2; rw [show s - 2 - 1 = s - 3 by omega, show s - 2 + 1 = s - 1 by omega,
                              hm_A3, hm_B3, hm_A2, hm_B2, hm_A1, hm_B1]; rfl
              · have h1 : x = s - 1 := by omega
                subst h1; rw [show s - 1 - 1 = s - 2 by omega, show s - 1 + 1 = s by omega,
                              hm_A2, hm_B2, hm_A1, hm_B1, hm_A0, hm_B0]; rfl
      · show rule (A (2 * m' + 1) (s + 2 - 5 - 1)) (A (2 * m' + 1) (s + 2 - 5)) (A (2 * m' + 1) (s + 2 - 5 + 1)) = false
        rw [show s + 2 - 5 - 1 = s - 4 by omega, show s + 2 - 5 = s - 3 by omega,
            show s - 3 + 1 = s - 2 by omega, hm_A4, hm_A3, hm_A2]; rfl
      · show rule (A (2 * m' + 1) (s + 2 - 4 - 1)) (A (2 * m' + 1) (s + 2 - 4)) (A (2 * m' + 1) (s + 2 - 4 + 1)) = true
        rw [show s + 2 - 4 - 1 = s - 3 by omega, show s + 2 - 4 = s - 2 by omega,
            show s - 2 + 1 = s - 1 by omega, hm_A3, hm_A2, hm_A1]; rfl
      · show rule (A (2 * m' + 1) (s + 2 - 3 - 1)) (A (2 * m' + 1) (s + 2 - 3)) (A (2 * m' + 1) (s + 2 - 3 + 1)) = false
        rw [show s + 2 - 3 - 1 = s - 2 by omega, show s + 2 - 3 = s - 1 by omega,
            show s - 1 + 1 = s by omega, hm_A2, hm_A1, hm_A0]; rfl
      · show rule (A (2 * m' + 1) (s + 2 - 2 - 1)) (A (2 * m' + 1) (s + 2 - 2)) (A (2 * m' + 1) (s + 2 - 2 + 1)) = true
        rw [show s + 2 - 2 - 1 = s - 1 by omega, show s + 2 - 2 = s by omega,
            hm_A1, hm_A0, hm_Ap1]; rfl
      · show rule (A (2 * m' + 1) (s + 2 - 1 - 1)) (A (2 * m' + 1) (s + 2 - 1)) (A (2 * m' + 1) (s + 2 - 1 + 1)) = false
        rw [show s + 2 - 1 - 1 = s by omega, show s + 2 - 1 = s + 1 by omega,
            hm_A0, hm_Ap1, (hm_gt (s + 1 + 1) (by omega)).1]; rfl
      · show rule (A (2 * m' + 1) (s + 2 - 1)) (A (2 * m' + 1) (s + 2)) (A (2 * m' + 1) (s + 2 + 1)) = true
        rw [show s + 2 - 1 = s + 1 by omega, hm_Ap1,
            (hm_gt (s + 2) (by omega)).1, (hm_gt (s + 2 + 1) (by omega)).1]; rfl
      · show rule (B (2 * m' + 1) (s + 2 - 2 - 1)) (B (2 * m' + 1) (s + 2 - 2)) (B (2 * m' + 1) (s + 2 - 2 + 1)) = false
        rw [show s + 2 - 2 - 1 = s - 1 by omega, show s + 2 - 2 = s by omega,
            hm_B1, hm_B0, hm_Bp1]; rfl
      · show rule (B (2 * m' + 1) (s + 2 - 1 - 1)) (B (2 * m' + 1) (s + 2 - 1)) (B (2 * m' + 1) (s + 2 - 1 + 1)) = false
        rw [show s + 2 - 1 - 1 = s by omega, show s + 2 - 1 = s + 1 by omega,
            hm_B0, hm_Bp1, (hm_gt (s + 1 + 1) (by omega)).2]; rfl
      · show rule (B (2 * m' + 1) (s + 2 - 1)) (B (2 * m' + 1) (s + 2)) (B (2 * m' + 1) (s + 2 + 1)) = false
        rw [show s + 2 - 1 = s + 1 by omega, hm_Bp1,
            (hm_gt (s + 2) (by omega)).2, (hm_gt (s + 2 + 1) (by omega)).2]; rfl
      · intro x hx; constructor
        · show rule (A (2 * m' + 1) (x - 1)) (A (2 * m' + 1) x) (A (2 * m' + 1) (x + 1)) = false
          rw [(hm_gt (x - 1) (by omega)).1, (hm_gt x (by omega)).1, (hm_gt (x + 1) (by omega)).1]; rfl
        · show rule (B (2 * m' + 1) (x - 1)) (B (2 * m' + 1) x) (B (2 * m' + 1) (x + 1)) = false
          rw [(hm_gt (x - 1) (by omega)).2, (hm_gt x (by omega)).2, (hm_gt (x + 1) (by omega)).2]; rfl
  intro h x hx
  by_cases hpar : h % 2 = 0
  · have h2 : 2 * (h / 2) = h := by omega
    have h1 := (hinv (h / 2)).1 x (by omega)
    rwa [h2] at h1
  · have heq : h = 2 * (h / 2) + 1 := by omega
    rw [heq]
    show rule (A (2 * (h / 2)) (x - 1)) (A (2 * (h / 2)) x) (A (2 * (h / 2)) (x + 1)) =
         rule (B (2 * (h / 2)) (x - 1)) (B (2 * (h / 2)) x) (B (2 * (h / 2)) (x + 1))
    have hprev := (hinv (h / 2)).1
    rw [hprev (x - 1) (by omega), hprev x (by omega), hprev (x + 1) (by omega)]

private def rightEdgeE4 (r : Nat) : Bool :=
  match r % 8 with
  | 0 => true | 1 => true | 2 => false | 3 => true
  | 4 => false | 5 => false | 6 => true | _ => false

private def rightEdgeE5 (r : Nat) : Bool :=
  match r % 8 with
  | 0 => false | 1 => true | 2 => false | 3 => true
  | 4 => false | 5 => false | 6 => false | _ => true

private theorem cell_right_diag1 : ∀ t, 1 ≤ t → cell t ((t : Int) - 1) = (t % 2 == 1) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t' ih =>
    intro ht
    cases t' with
    | zero => decide
    | succ t'' =>
      have hstep : cell (t'' + 2) (((t'' + 2 : Nat) : Int) - 1) =
          !(cell (t'' + 1) (((t'' + 1 : Nat) : Int) - 1)) := by
        have h1 := R_one_succ (t'' + 1)
        simp only [R] at h1
        rw [show ((t'' + 2 : Nat) : Int) - 1 = (((t'' + 1 + 1 : Nat) : Int) - (1 : Nat)) by omega,
            show ((t'' + 1 : Nat) : Int) - 1 = (((t'' + 1 : Nat) : Int) - (1 : Nat)) by omega]
        exact h1
      rw [hstep, ih (by omega)]
      have hmod : (t'' + 2) % 2 = ((t'' + 1) % 2 + 1) % 2 := by omega
      rw [hmod]
      have hr : (t'' + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      generalize (t'' + 1) % 2 = r at hr ⊢
      match r with | 0 | 1 => rfl | n + 2 => omega

private theorem cell_right_diag2 : ∀ t, 2 ≤ t → cell t ((t : Int) - 2) = (t % 2 == 1) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t' ih =>
    intro ht
    by_cases h2 : t' = 1
    · subst h2; decide
    · have hstep : cell (t' + 1) (((t' + 1 : Nat) : Int) - 2) =
          xor (cell t' ((t' : Int) - 2)) (R 1 t' || R 0 t') := by
        simpa [R] using R_step 0 t'
      rw [hstep, R_zero t', Bool.or_true, Bool.xor_true, ih (by omega)]
      have hmod : (t' + 1) % 2 = (t' % 2 + 1) % 2 := by omega
      rw [hmod]
      have hr : t' % 2 < 2 := Nat.mod_lt _ (by decide)
      generalize t' % 2 = r at hr ⊢
      match r with | 0 | 1 => rfl | n + 2 => omega

private theorem cell_right_edge_E0_to_E5_period8 (d : Nat) :
    let t : Nat := d + 4
    cell t (t : Int) = true ∧
    cell t ((t : Int) - 1) = (d % 2 == 1) ∧
    cell t ((t : Int) - 2) = (d % 2 == 1) ∧
    cell t ((t : Int) - 3) = decide (2 ≤ d % 4) ∧
    cell t ((t : Int) - 4) = rightEdgeE4 d ∧
    cell t ((t : Int) - 5) = rightEdgeE5 d := by
  induction d with
  | zero => decide
  | succ d' ih =>
    dsimp only at ih ⊢
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih
    have hstep : ∀ x : Int, cell (d' + 1 + 4) x =
        rule (cell (d' + 4) (x - 1)) (cell (d' + 4) x) (cell (d' + 4) (x + 1)) := fun x => by
      rw [show d' + 1 + 4 = (d' + 4) + 1 by omega]; rfl
    have hz1 : cell (d' + 4) (((d' + 4 : Nat) : Int) + 1) = false := cell_eq_false_of_gt (d' + 4) _ (by omega)
    have hz2 : cell (d' + 4) (((d' + 4 : Nat) : Int) + 2) = false := cell_eq_false_of_gt (d' + 4) _ (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep, show ((d' + 1 + 4 : Nat) : Int) - 1 = ((d' + 4 : Nat) : Int) by omega,
          show ((d' + 1 + 4 : Nat) : Int) = ((d' + 4 : Nat) : Int) + 1 by omega,
          show ((d' + 4 : Nat) : Int) + 1 + 1 = ((d' + 4 : Nat) : Int) + 2 by omega, h0, hz1, hz2]; rfl
    · rw [hstep, show ((d' + 1 + 4 : Nat) : Int) - 1 - 1 = ((d' + 4 : Nat) : Int) - 1 by omega,
          show ((d' + 1 + 4 : Nat) : Int) - 1 = ((d' + 4 : Nat) : Int) by omega, h1, h0, hz1]
      have hmod : (d' + 1) % 2 = (d' % 2 + 1) % 2 := Nat.add_mod d' 1 2
      rw [hmod]; have hr : d' % 2 < 2 := Nat.mod_lt d' (by decide)
      generalize d' % 2 = r at hr ⊢
      match r with | 0 | 1 => rfl | n + 2 => omega
    · rw [hstep, show ((d' + 1 + 4 : Nat) : Int) - 2 - 1 = ((d' + 4 : Nat) : Int) - 2 by omega,
          show ((d' + 1 + 4 : Nat) : Int) - 2 = ((d' + 4 : Nat) : Int) - 1 by omega,
          show ((d' + 4 : Nat) : Int) - 1 + 1 = ((d' + 4 : Nat) : Int) by omega, h2, h1, h0]
      have hmod : (d' + 1) % 2 = (d' % 2 + 1) % 2 := Nat.add_mod d' 1 2
      rw [hmod]; have hr : d' % 2 < 2 := Nat.mod_lt d' (by decide)
      generalize d' % 2 = r at hr ⊢
      match r with | 0 | 1 => rfl | n + 2 => omega
    · rw [hstep, show ((d' + 1 + 4 : Nat) : Int) - 3 - 1 = ((d' + 4 : Nat) : Int) - 3 by omega,
          show ((d' + 1 + 4 : Nat) : Int) - 3 = ((d' + 4 : Nat) : Int) - 2 by omega,
          show ((d' + 4 : Nat) : Int) - 2 + 1 = ((d' + 4 : Nat) : Int) - 1 by omega, h3, h2, h1]
      have hmod4 : (d' + 1) % 4 = (d' % 4 + 1) % 4 := Nat.add_mod d' 1 4
      have hmod2 : d' % 2 = (d' % 4) % 2 := by omega
      rw [hmod4, hmod2]; have hr : d' % 4 < 4 := Nat.mod_lt d' (by decide)
      generalize d' % 4 = r at hr ⊢
      match r with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega
    · rw [hstep, show ((d' + 1 + 4 : Nat) : Int) - 4 - 1 = ((d' + 4 : Nat) : Int) - 4 by omega,
          show ((d' + 1 + 4 : Nat) : Int) - 4 = ((d' + 4 : Nat) : Int) - 3 by omega,
          show ((d' + 4 : Nat) : Int) - 3 + 1 = ((d' + 4 : Nat) : Int) - 2 by omega, h4, h3, h2]
      unfold rightEdgeE4
      have hmod8 : (d' + 1) % 8 = (d' % 8 + 1) % 8 := Nat.add_mod d' 1 8
      have hmod4 : d' % 4 = (d' % 8) % 4 := by omega
      have hmod2 : d' % 2 = (d' % 8) % 2 := by omega
      rw [hmod8, hmod4, hmod2]; have hr : d' % 8 < 8 := Nat.mod_lt d' (by decide)
      generalize d' % 8 = r at hr ⊢
      match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | n + 8 => omega
    · rw [hstep, show ((d' + 1 + 4 : Nat) : Int) - 5 - 1 = ((d' + 4 : Nat) : Int) - 5 by omega,
          show ((d' + 1 + 4 : Nat) : Int) - 5 = ((d' + 4 : Nat) : Int) - 4 by omega,
          show ((d' + 4 : Nat) : Int) - 4 + 1 = ((d' + 4 : Nat) : Int) - 3 by omega, h5, h4, h3]
      unfold rightEdgeE5 rightEdgeE4
      have hmod8 : (d' + 1) % 8 = (d' % 8 + 1) % 8 := Nat.add_mod d' 1 8
      have hmod4 : d' % 4 = (d' % 8) % 4 := by omega
      rw [hmod8, hmod4]; have hr : d' % 8 < 8 := Nat.mod_lt d' (by decide)
      generalize d' % 8 = r at hr ⊢
      match r with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | n + 8 => omega

/-- **Odd-age single-seed right-tip pair-flip kernel:**
    For every `k h : Nat`, setting `t₀ := 2 * k + 3`, flipping `t₀ - 1` vs flipping the right tip
    `t₀` in `Rule30Jen.cell t₀` yields the exact same center column at every future age `h`. -/
theorem singleSeed_odd_age_right_tip_pair_kernel (k h : Nat) :
    let t0 : Nat := 2 * k + 3
    evol (flipSite ((t0 : Int) - 1) (cell t0)) h 0 =
    evol (flipSite (t0 : Int) (cell t0)) h 0 := by
  dsimp only
  let t0 : Nat := 2 * k + 3
  have hr0 : cell t0 (t0 : Int) = true := by simpa [R] using R_zero t0
  have hr1 : cell t0 ((t0 : Int) - 1) = true := by rw [cell_right_diag1 t0 (by omega)]; simp [t0]
  have hr2 : cell t0 ((t0 : Int) - 2) = true := by rw [cell_right_diag2 t0 (by omega)]; simp [t0]
  exact right_tail_111_two_step_pair_kernel (cell t0) (t0 : Int) hr2 hr1 hr0
    (cell_eq_false_of_gt t0) h 0 (by omega)

/-- **`4 (mod 8)` single-seed right-tip pair-flip kernel:**
    For every `k h : Nat`, setting `t₀ := 8 * k + 4`, flipping `t₀ - 2` vs flipping the right tip
    `t₀` in `Rule30Jen.cell t₀` yields the exact same center column at every future age `h`. -/
theorem singleSeed_t0_4mod8_right_tip_pair_kernel (k h : Nat) :
    let t0 : Nat := 8 * k + 4
    evol (flipSite ((t0 : Int) - 2) (cell t0)) h 0 =
    evol (flipSite (t0 : Int) (cell t0)) h 0 := by
  dsimp only
  have hE := cell_right_edge_E0_to_E5_period8 (8 * k)
  dsimp only at hE
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hE
  have h0' : (8 * k) % 2 = 0 := by omega
  have h4' : (8 * k) % 4 = 0 := by omega
  have h8' : (8 * k) % 8 = 0 := by omega
  simp only [h0', h4', rightEdgeE4, rightEdgeE5, h8'] at h1 h2 h3 h4 h5
  exact right_tail_010001_two_step_pair_kernel (cell (8 * k + 4)) ((8 * k + 4 : Nat) : Int)
    h5 h4 h3 h2 h1 h0 (cell_eq_false_of_gt (8 * k + 4)) h 0 (by omega)

/-! ## Section 3: Zero-boundary-left antidiagonal Gray-code, vertical-rise, and run-balance laws -/

/-- Binary Gray code `G(x) = x ^^^ (x >>> 1)`. -/
def grayCode (x : Nat) : Nat := x ^^^ (x >>> 1)

/-- Fuel-bounded Gray-code inverse `G⁻¹(b) = ⨁_{k ≥ 0} (b >>> k)`. -/
def grayInvFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, b => if b = 0 then 0 else b ^^^ grayInvFuel fuel (b >>> 1)

/-- Exact inverse of `grayCode`. -/
def grayInv (b : Nat) : Nat := grayInvFuel (b + 1) b

/-- Fuel-bounded binary Hamming weight. -/
def bitWeightFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else (if x % 2 == 1 then 1 else 0) + bitWeightFuel fuel (x / 2)

/-- Exact binary Hamming weight (`popcount`) of `x : Nat`. -/
def bitWeight (x : Nat) : Nat := bitWeightFuel (x + 1) x

/-- Parity of the binary Hamming weight of `x`. -/
def pop2 (x : Nat) : Bool := (bitWeight x % 2 == 1)

/-- Number of adjacent `11` bit pairs in `x : Nat`. -/
def bonds1 (x : Nat) : Nat := bitWeight (x &&& (x >>> 1))

private theorem bitWeightFuel_zero (fuel : Nat) : bitWeightFuel fuel 0 = 0 := by
  induction fuel with
  | zero => rfl
  | succ f _ => simp [bitWeightFuel]

private theorem bitWeightFuel_ge (x : Nat) :
    ∀ f1 f2, x < f1 → x < f2 → bitWeightFuel f1 x = bitWeightFuel f2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        unfold bitWeightFuel
        by_cases hx0 : x = 0
        · subst hx0; simp
        · rw [ite_eq_right hx0, ite_eq_right hx0]
          congr 1; exact ih (x / 2) (by omega) f1' f2' (by omega) (by omega)

private theorem bitWeight_zero : bitWeight 0 = 0 := rfl

private theorem bitWeight_eq_rec (x : Nat) (hx : 0 < x) :
    bitWeight x = (if x % 2 == 1 then 1 else 0) + bitWeight (x / 2) := by
  have hxne : x ≠ 0 := by omega
  change (if x = 0 then 0 else (if x % 2 == 1 then 1 else 0) + bitWeightFuel x (x / 2)) =
         (if x % 2 == 1 then 1 else 0) + bitWeightFuel (x / 2 + 1) (x / 2)
  rw [ite_eq_right hxne]
  congr 1
  exact bitWeightFuel_ge (x / 2) x (x / 2 + 1) (by omega) (by omega)

private theorem grayInvFuel_zero (fuel : Nat) : grayInvFuel fuel 0 = 0 := by
  induction fuel with
  | zero => rfl
  | succ f _ => simp [grayInvFuel]

private theorem grayInvFuel_ge (b : Nat) :
    ∀ f1 f2, b < f1 → b < f2 → grayInvFuel f1 b = grayInvFuel f2 b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro f1 f2 hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        unfold grayInvFuel
        by_cases hb0 : b = 0
        · subst hb0; simp
        · rw [ite_eq_right hb0, ite_eq_right hb0]
          congr 1
          have hsh : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
          rw [hsh]; exact ih (b / 2) (by omega) f1' f2' (by omega) (by omega)

private theorem grayInv_eq_rec (b : Nat) (hb : 0 < b) :
    grayInv b = b ^^^ grayInv (b >>> 1) := by
  have hbne : b ≠ 0 := by omega
  change (if b = 0 then 0 else b ^^^ grayInvFuel b (b >>> 1)) =
         b ^^^ grayInvFuel (b >>> 1 + 1) (b >>> 1)
  rw [ite_eq_right hbne]
  congr 1
  have hsh : b >>> 1 = b / 2 := Nat.shiftRight_eq_div_pow b 1
  rw [hsh]; exact grayInvFuel_ge (b / 2) b (b / 2 + 1) (by omega) (by omega)

private theorem grayCode_pos {x : Nat} (hx0 : x ≠ 0) : 0 < grayCode x := by
  refine Nat.pos_of_ne_zero fun h0 => hx0 ?_
  have hlt : x >>> 1 < x := by rw [Nat.shiftRight_eq_div_pow]; omega
  have heq : x = x >>> 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h0
    simp only [grayCode, Nat.testBit_xor, Nat.zero_testBit] at hk
    cases h1 : x.testBit k <;> cases h2 : (x >>> 1).testBit k <;> simp_all
  omega

private theorem grayInv_grayCode (x : Nat) : grayInv (grayCode x) = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hg_pos : 0 < grayCode x := grayCode_pos hx0
      rw [grayInv_eq_rec _ hg_pos]
      have hsh : grayCode x >>> 1 = grayCode (x >>> 1) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [grayCode, Nat.testBit_shiftRight, Nat.testBit_xor]
      rw [hsh, ih (x >>> 1) (by rw [Nat.shiftRight_eq_div_pow]; omega)]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [grayCode, Nat.testBit_xor]
      cases x.testBit k <;> cases (x >>> 1).testBit k <;> rfl

private theorem testBit_zero_eq (x : Nat) : x.testBit 0 = (x % 2 == 1) := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.testBit_zero, h]

private theorem mod2_add_beq (a b : Nat) :
    ((a + b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2 <;>
    rw [hab, ha, hb] <;> rfl

private theorem bit0_eq_pop2_grayCode (x : Nat) : (x % 2 == 1) = pop2 (grayCode x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hg_pos : 0 < grayCode x := grayCode_pos hx0
      unfold pop2
      rw [bitWeight_eq_rec _ hg_pos]
      have hdiv : grayCode x / 2 = grayCode (x / 2) := by
        rw [← Nat.shiftRight_eq_div_pow (grayCode x) 1, ← Nat.shiftRight_eq_div_pow x 1]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [grayCode, Nat.testBit_shiftRight, Nat.testBit_xor]
      rw [hdiv]
      have hsub := ih (x / 2) (by omega)
      unfold pop2 at hsub
      have hg0 : (grayCode x % 2 == 1) = xor (x % 2 == 1) ((x / 2) % 2 == 1) := by
        rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq]
        unfold grayCode
        rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_zero, show (1 : Nat) = 0 + 1 by rfl, Nat.testBit_succ]
      rw [hg0, mod2_add_beq, ← hsub]
      cases (x % 2 == 1) <;> cases ((x / 2) % 2 == 1) <;> simp

/-- Encode the anti-diagonal `r ↦ zrow L (M - 1 - r) (r + 1)` of `Rule30ZeroBoundary.zrow L`
    into a natural number `zrowAntiDiag L B₀ M`. -/
def zrowAntiDiag (L : Nat → Bool) (B0 M : Nat) : Nat :=
  (List.range ((M + B0) / 2)).foldl
    (fun acc r => if r + 1 ≤ M && zrow L (M - 1 - r) (r + 1) then acc + 2 ^ r else acc) 0

private theorem zrow_vanish_of_bound {L : Nat → Bool} {B0 : Nat} (hL : ∀ k, B0 < k → L k = false) :
    ∀ t k, B0 + t < k → zrow L t k = false
  | 0, k, hk => by
    cases k with
    | zero => exact zrow_wall L 0
    | succ k' => rw [zrow_zero_of_pos L (by omega)]; exact hL (k' + 1) (by omega)
  | t + 1, k, hk => by
    cases k with
    | zero => exact zrow_wall L (t + 1)
    | succ k' =>
      rw [zrow_succ, zrow_vanish_of_bound hL t (k' + 2) (by omega),
          zrow_vanish_of_bound hL t (k' + 1) (by omega),
          zrow_vanish_of_bound hL t k' (by omega)]; rfl

private theorem foldl_bits_testBit (f : Nat → Bool) (K r : Nat) :
    ((List.range K).foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0).testBit r =
      (decide (r < K) && f r) := by
  induction K with
  | zero => simp
  | succ K' ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlt : (List.range K').foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0 < 2 ^ K' := by
      clear ih
      induction K' with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
        split <;> omega
    by_cases hfK : f K' = true
    · simp only [hfK, ↓reduceIte]
      have hor : ((List.range K').foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0) + 2 ^ K' =
          ((List.range K').foldl (fun acc j => if f j then acc + 2 ^ j else acc) 0) ||| 2 ^ K' :=
        (Nat.or_two_pow_eq_add_of_lt hlt).symm
      rw [hor, Nat.testBit_or, ih, Nat.testBit_two_pow]
      by_cases hrK : r = K'
      · subst hrK; simp [hfK]
      · by_cases hlt' : r < K'
        · simp [hlt', show r < K' + 1 by omega, show K' ≠ r by omega]
        · simp [hlt', show ¬ (r < K' + 1) by omega, show K' ≠ r by omega]
    · have hff : f K' = false := by cases h : f K' <;> simp_all
      simp only [hff, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hrK : r = K'
      · subst hrK; simp [hff]
      · by_cases hlt' : r < K'
        · simp [hlt', show r < K' + 1 by omega]
        · simp [hlt', show ¬ (r < K' + 1) by omega]

private theorem zrowAntiDiag_testBit {L : Nat → Bool} {B0 : Nat} (hL : ∀ k, B0 < k → L k = false)
    (M r : Nat) :
    (zrowAntiDiag L B0 M).testBit r = (if r + 1 ≤ M then zrow L (M - 1 - r) (r + 1) else false) := by
  unfold zrowAntiDiag
  rw [foldl_bits_testBit]
  by_cases hr : r < (M + B0) / 2
  · simp only [hr, decide_true, Bool.true_and]
    by_cases hrm : r + 1 ≤ M <;> simp [hrm]
  · simp only [hr, decide_false, Bool.false_and]
    by_cases hrm : r + 1 ≤ M
    · simp only [hrm, ↓reduceIte]
      exact (zrow_vanish_of_bound hL (M - 1 - r) (r + 1) (by omega)).symm
    · simp [hrm]

/-- **ZBL antidiagonal Gray-code recurrence & inverse:**
    For any finitely supported start `L` (`∀ k, B₀ < k → L k = false`) and every `M ≥ max 1 B₀`:
    1. `grayCode (zrowAntiDiag L B₀ (M + 1)) = (zrowAntiDiag L B₀ M ||| (2 * zrowAntiDiag L B₀ (M - 1)))`;
    2. `zrowAntiDiag L B₀ (M + 1) = grayInv (zrowAntiDiag L B₀ M ||| (2 * zrowAntiDiag L B₀ (M - 1)))`;
    3. `zrow L M 1 = (zrowAntiDiag L B₀ (M + 1) % 2 == 1)`;
    4. `zrow L M 1 = pop2 (zrowAntiDiag L B₀ M ||| (2 * zrowAntiDiag L B₀ (M - 1)))`. -/
theorem zrow_antidiag_gray_inv {L : Nat → Bool} {B0 : Nat}
    (hL : ∀ k, B0 < k → L k = false) (M : Nat) (hM1 : 1 ≤ M) (hMB : B0 ≤ M) :
    grayCode (zrowAntiDiag L B0 (M + 1)) = (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) ∧
    zrowAntiDiag L B0 (M + 1) = grayInv (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) ∧
    zrow L M 1 = (zrowAntiDiag L B0 (M + 1) % 2 == 1) ∧
    zrow L M 1 = pop2 (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) := by
  have hgray : grayCode (zrowAntiDiag L B0 (M + 1)) =
      (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) := by
    apply Nat.eq_of_testBit_eq
    intro r
    simp only [grayCode, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or,
               zrowAntiDiag_testBit hL]
    have hmul2 : ∀ x, (2 * x).testBit r = (if r = 0 then false else x.testBit (r - 1)) := by
      intro x
      cases r with
      | zero => simp [Nat.testBit_zero]
      | succ r' =>
        rw [Nat.mul_comm, show x * 2 = x <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one], Nat.testBit_shiftLeft]
        simp
    rw [hmul2, zrowAntiDiag_testBit hL]
    cases r with
    | zero =>
      simp only [show 0 + 1 ≤ M + 1 by omega, show 0 + 1 ≤ M by omega, ↓reduceIte, Bool.or_false]
      have hloc := zrow_succ L (M - 1) 0
      rw [show M - 1 + 1 = M by omega, zrow_wall L (M - 1)] at hloc
      simp only [show 1 + 1 ≤ M + 1 by omega, ↓reduceIte]
      rw [show M + 1 - 1 - 0 = M by omega, show M + 1 - 1 - 1 = M - 1 by omega,
          show M - 1 - 0 = M - 1 by omega, hloc, Bool.or_false]
      cases zrow L (M - 1) 2 <;> cases zrow L (M - 1) 1 <;> rfl
    | succ r' =>
      simp only [show r' + 1 ≠ 0 by omega, ↓reduceIte, show r' + 1 - 1 = r' by omega]
      by_cases hle : r' + 1 ≤ M
      · have hle1 : r' + 1 + 1 ≤ M + 1 := by omega
        by_cases hle3 : r' + 2 ≤ M
        · simp only [hle1, show r' + 1 + 1 ≤ M by omega, show r' + 1 ≤ M - 1 by omega,
                     show 1 + (r' + 1) + 1 ≤ M + 1 by omega, ↓reduceIte]
          have hloc := zrow_succ L (M - 1 - (r' + 1)) (r' + 1)
          rw [show M + 1 - 1 - (r' + 1) = M - 1 - (r' + 1) + 1 by omega,
              show M + 1 - 1 - (1 + (r' + 1)) = M - 1 - (r' + 1) by omega,
              show M - 1 - 1 - r' = M - 1 - (r' + 1) by omega,
              show r' + 1 + 1 = r' + 2 by omega,
              show 1 + (r' + 1) + 1 = r' + 2 + 1 by omega, hloc]
          cases zrow L (M - 1 - (r' + 1)) (r' + 2 + 1) <;>
            cases (zrow L (M - 1 - (r' + 1)) (r' + 2) || zrow L (M - 1 - (r' + 1)) (r' + 1)) <;> rfl
        · simp only [hle1, show ¬ (1 + (r' + 1) + 1 ≤ M + 1) by omega,
                     show ¬ (r' + 1 + 1 ≤ M) by omega, show ¬ (r' + 1 ≤ M - 1) by omega, ↓reduceIte]
          have hvan : zrow L (M + 1 - 1 - (r' + 1)) (r' + 1 + 1) = false :=
            zrow_vanish_of_bound hL _ _ (by omega)
          rw [hvan]; rfl
      · simp only [show ¬ (r' + 1 + 1 ≤ M + 1) by omega, show ¬ (1 + (r' + 1) + 1 ≤ M + 1) by omega,
                   show ¬ (r' + 1 + 1 ≤ M) by omega, show ¬ (r' + 1 ≤ M - 1) by omega, ↓reduceIte]
        rfl
  have hinv : zrowAntiDiag L B0 (M + 1) =
      grayInv (zrowAntiDiag L B0 M ||| (2 * zrowAntiDiag L B0 (M - 1))) := by
    rw [← hgray, grayInv_grayCode]
  have hbit0 : zrow L M 1 = (zrowAntiDiag L B0 (M + 1) % 2 == 1) := by
    have ht := zrowAntiDiag_testBit hL (M + 1) 0
    simp only [show 0 + 1 ≤ M + 1 by omega, ↓reduceIte, show M + 1 - 1 - 0 = M by omega] at ht
    rw [testBit_zero_eq] at ht
    exact ht.symm
  refine ⟨hgray, hinv, hbit0, ?_⟩
  rw [hbit0, bit0_eq_pop2_grayCode, hgray]

private theorem pop2_xor (a b : Nat) : pop2 (a ^^^ b) = xor (pop2 a) (pop2 b) := by
  have hsum : ∀ n, ∀ a b, a + b ≤ n → pop2 (a ^^^ b) = xor (pop2 a) (pop2 b) := by
    intro n
    induction n with
    | zero =>
      intro a b h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ n' ih =>
      intro a b h
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; rfl
      · have hstep : ∀ x : Nat, pop2 x = xor (x % 2 == 1) (pop2 (x / 2)) := by
          intro x
          by_cases hx : x = 0
          · subst hx; rfl
          · unfold pop2; rw [bitWeight_eq_rec x (by omega), mod2_add_beq]
            cases (x % 2 == 1) <;> simp
        rw [hstep (a ^^^ b), hstep a, hstep b]
        have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1]
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_shiftRight, Nat.testBit_xor]
        have hbit : ((a ^^^ b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
          rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq, Nat.testBit_xor]
        rw [hdiv, hbit, ih (a / 2) (b / 2) (by omega)]
        cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> cases pop2 (a / 2) <;> cases pop2 (b / 2) <;> rfl
  exact hsum (a + b) a b (Nat.le_refl _)

private theorem bitWeight_or_add_and (a b : Nat) :
    bitWeight (a ||| b) + bitWeight (a &&& b) = bitWeight a + bitWeight b := by
  have hsum : ∀ n, ∀ a b, a + b ≤ n → bitWeight (a ||| b) + bitWeight (a &&& b) = bitWeight a + bitWeight b := by
    intro n
    induction n with
    | zero =>
      intro a b h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    | succ n' ih =>
      intro a b h
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; rfl
      · have hstep : ∀ x : Nat, bitWeight x = (if x % 2 == 1 then 1 else 0) + bitWeight (x / 2) := by
          intro x
          by_cases hx : x = 0
          · subst hx; rfl
          · exact bitWeight_eq_rec x (by omega)
        rw [hstep (a ||| b), hstep (a &&& b), hstep a, hstep b]
        have hd_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1]
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_shiftRight, Nat.testBit_or]
        have hd_and : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1]
          apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_shiftRight, Nat.testBit_and]
        have hb_or : ((a ||| b) % 2 == 1) = ((a % 2 == 1) || (b % 2 == 1)) := by
          rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq, Nat.testBit_or]
        have hb_and : ((a &&& b) % 2 == 1) = ((a % 2 == 1) && (b % 2 == 1)) := by
          rw [← testBit_zero_eq, ← testBit_zero_eq, ← testBit_zero_eq, Nat.testBit_and]
        rw [hd_or, hd_and, hb_or, hb_and]
        have hih := ih (a / 2) (b / 2) (by omega)
        cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> simp <;> omega
  exact hsum (a + b) a b (Nat.le_refl _)

private theorem bitWeight_mul2 (x : Nat) : bitWeight (2 * x) = bitWeight x := by
  by_cases hx : x = 0
  · subst hx; rfl
  · rw [bitWeight_eq_rec (2 * x) (by omega)]
    simp [show (2 * x) % 2 = 0 by omega, show (2 * x) / 2 = x by omega]

/-- **Shift-free vertical-rise parity law:**
    For any `Xp X0 X1 X2 : Nat` satisfying `grayCode X1 = (X0 ||| (2 * Xp))` and
    `grayCode X2 = (X1 ||| (2 * X0))`:
    1. Submask dominance: `X0 &&& grayCode X1 = X0` and `(2 * Xp) &&& grayCode X1 = 2 * Xp`;
    2. Bilinear submask parity: `pop2 X0 = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1)))`;
    3. Shift-free vertical-rise parity: `(X2 % 2 == 1) = pop2 (X1 &&& (X1 ^^^ X0))`. -/
theorem zbl_vertical_rise_parity (Xp X0 X1 X2 : Nat)
    (h1 : grayCode X1 = (X0 ||| (2 * Xp)))
    (h2 : grayCode X2 = (X1 ||| (2 * X0))) :
    (X0 &&& grayCode X1 = X0) ∧
    ((2 * Xp) &&& grayCode X1 = 2 * Xp) ∧
    (pop2 X0 = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1)))) ∧
    ((X2 % 2 == 1) = pop2 (X1 &&& (X1 ^^^ X0))) := by
  have hsub1 : X0 &&& grayCode X1 = X0 := by
    rw [h1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]; cases X0.testBit k <;> cases (2 * Xp).testBit k <;> rfl
  have hsub2 : (2 * Xp) &&& grayCode X1 = 2 * Xp := by
    rw [h1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]; cases X0.testBit k <;> cases (2 * Xp).testBit k <;> rfl
  have hbilin : pop2 X0 = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1))) := by
    have hdist : X0 &&& grayCode X1 = (X0 &&& X1) ^^^ (X0 &&& (X1 >>> 1)) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [grayCode, Nat.testBit_and, Nat.testBit_xor]
      cases X0.testBit k <;> cases X1.testBit k <;> cases (X1 >>> 1).testBit k <;> rfl
    calc pop2 X0 = pop2 (X0 &&& grayCode X1) := by rw [hsub1]
      _ = pop2 ((X0 &&& X1) ^^^ (X0 &&& (X1 >>> 1))) := by rw [hdist]
      _ = xor (pop2 (X0 &&& X1)) (pop2 (X0 &&& (X1 >>> 1))) := pop2_xor _ _
  have hrise : (X2 % 2 == 1) = pop2 (X1 &&& (X1 ^^^ X0)) := by
    rw [bit0_eq_pop2_grayCode, h2]
    have hor_xor : (X1 ||| (2 * X0)) = (X1 ^^^ (2 * X0)) ^^^ (X1 &&& (2 * X0)) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      cases X1.testBit k <;> cases (2 * X0).testBit k <;> rfl
    have hsh_eq : pop2 (X1 &&& (2 * X0)) = pop2 (X0 &&& (X1 >>> 1)) := by
      have heq : X1 &&& (2 * X0) = 2 * (X0 &&& (X1 >>> 1)) := by
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k' =>
          have h2k : ∀ u, (2 * u).testBit (k' + 1) = u.testBit k' := fun u => by
            rw [Nat.mul_comm, show u * 2 = u <<< 1 by rw [Nat.shiftLeft_eq, Nat.pow_one], Nat.testBit_shiftLeft]; simp
          simp only [Nat.testBit_and, h2k, Nat.testBit_shiftRight]
          rw [show 1 + k' = k' + 1 by omega, Bool.and_comm]
      rw [heq]; unfold pop2; rw [bitWeight_mul2]
    have h2x0 : pop2 (2 * X0) = pop2 X0 := by unfold pop2; rw [bitWeight_mul2]
    have hand_sub : X1 ^^^ (X0 &&& X1) = X1 &&& (X1 ^^^ X0) := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor, Nat.testBit_and]
      cases X1.testBit k <;> cases X0.testBit k <;> rfl
    rw [hor_xor, pop2_xor, pop2_xor, h2x0, hsh_eq, hbilin, ← hand_sub, pop2_xor]
    cases pop2 X1 <;> cases pop2 (X0 &&& X1) <;> cases pop2 (X0 &&& (X1 >>> 1)) <;> rfl
  exact ⟨hsub1, hsub2, hbilin, hrise⟩

/-- **Physical `Rule30ZeroBoundary.zrow` shift-free vertical-rise parity:**
    For every finitely supported start `L` (`∀ k, B₀ < k → L k = false`) and every `M ≥ max 1 B₀`,
    column `-1` at time `M + 1` is given without any bit-shift by
    `zrow L (M + 1) 1 = pop2 (A (M + 1) &&& (A (M + 1) ^^^ A M))`. -/
theorem zrow_vertical_rise_parity {L : Nat → Bool} {B0 : Nat}
    (hL : ∀ k, B0 < k → L k = false) (M : Nat) (hM1 : 1 ≤ M) (hMB : B0 ≤ M) :
    zrow L (M + 1) 1 =
      pop2 (zrowAntiDiag L B0 (M + 1) &&& (zrowAntiDiag L B0 (M + 1) ^^^ zrowAntiDiag L B0 M)) := by
  have h1 := zrow_antidiag_gray_inv hL M hM1 hMB
  have h2 := zrow_antidiag_gray_inv hL (M + 1) (by omega) (by omega)
  have hv := zbl_vertical_rise_parity
    (zrowAntiDiag L B0 (M - 1)) (zrowAntiDiag L B0 M)
    (zrowAntiDiag L B0 (M + 1)) (zrowAntiDiag L B0 (M + 2))
    h1.1 (by simpa using h2.1)
  rw [h2.2.2.1, hv.2.2.2]

/-- **Universal exact integer run-balance law:**
    1. For every `X : Nat`, `bonds1 X ≤ bitWeight X` and
       `bitWeight (grayCode X) + (if X % 2 == 1 then 1 else 0) = 2 * (bitWeight X - bonds1 X)`.
    2. Whenever `grayCode X2 = (X1 ||| (2 * X0))`,
       `2 * (bitWeight X2 - bonds1 X2) = (if X2 % 2 == 1 then 1 else 0) + bitWeight X1 + bitWeight X0 - bitWeight (X1 &&& (2 * X0))`. -/
theorem zbl_integer_run_balance :
    (∀ X : Nat, bonds1 X ≤ bitWeight X ∧
      bitWeight (grayCode X) + (if X % 2 == 1 then 1 else 0) = 2 * (bitWeight X - bonds1 X)) ∧
    (∀ X0 X1 X2 : Nat, grayCode X2 = (X1 ||| (2 * X0)) →
      2 * (bitWeight X2 - bonds1 X2) =
        (if X2 % 2 == 1 then 1 else 0) + bitWeight X1 + bitWeight X0 - bitWeight (X1 &&& (2 * X0))) := by
  have h1 : ∀ X : Nat, bonds1 X ≤ bitWeight X ∧
      bitWeight (grayCode X) + (if X % 2 == 1 then 1 else 0) = 2 * (bitWeight X - bonds1 X) := by
    intro X
    have hxor_and : ∀ a b : Nat, bitWeight (a ^^^ b) + 2 * bitWeight (a &&& b) = bitWeight a + bitWeight b := by
      intro a b
      have hw1 := bitWeight_or_add_and a b
      have hw2 : bitWeight (a ||| b) = bitWeight (a ^^^ b) + bitWeight (a &&& b) := by
        have hor : (a ||| b) = (a ^^^ b) ||| (a &&& b) := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
          cases a.testBit k <;> cases b.testBit k <;> rfl
        have hdisj : (a ^^^ b) &&& (a &&& b) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases a.testBit k <;> cases b.testBit k <;> rfl
        have hwa := bitWeight_or_add_and (a ^^^ b) (a &&& b)
        rw [← hor, hdisj, bitWeight_zero, Nat.add_zero] at hwa
        exact hwa
      omega
    have hsh : bitWeight (X >>> 1) + (if X % 2 == 1 then 1 else 0) = bitWeight X := by
      rw [Nat.shiftRight_eq_div_pow X 1, Nat.pow_one]
      by_cases hX : X = 0
      · subst hX; rfl
      · rw [bitWeight_eq_rec X (by omega)]; omega
    have hmain := hxor_and X (X >>> 1)
    unfold grayCode bonds1
    omega
  refine ⟨h1, fun X0 X1 X2 h2 => ?_⟩
  have ⟨_, hbal⟩ := h1 X2
  have hor := bitWeight_or_add_and X1 (2 * X0)
  rw [← h2, bitWeight_mul2] at hor
  omega

/-- **Physical `Rule30ZeroBoundary.zrow` antidiagonal integer run-balance law:**
    For every finitely supported start `L` (`∀ k, B₀ < k → L k = false`) and every `M ≥ max 1 B₀`,
    letting `A m := zrowAntiDiag L B₀ m`,
    `2 * (bitWeight (A (M + 1)) - bonds1 (A (M + 1))) = (if zrow L M 1 then 1 else 0) + bitWeight (A M) + bitWeight (A (M - 1)) - bitWeight (A M &&& (2 * A (M - 1)))`. -/
theorem zrow_integer_run_balance {L : Nat → Bool} {B0 : Nat}
    (hL : ∀ k, B0 < k → L k = false) (M : Nat) (hM1 : 1 ≤ M) (hMB : B0 ≤ M) :
    2 * (bitWeight (zrowAntiDiag L B0 (M + 1)) - bonds1 (zrowAntiDiag L B0 (M + 1))) =
      (if zrow L M 1 then 1 else 0) + bitWeight (zrowAntiDiag L B0 M) +
      bitWeight (zrowAntiDiag L B0 (M - 1)) -
      bitWeight (zrowAntiDiag L B0 M &&& (2 * zrowAntiDiag L B0 (M - 1))) := by
  have hinv := zrow_antidiag_gray_inv hL M hM1 hMB
  have hbal := zbl_integer_run_balance.2
    (zrowAntiDiag L B0 (M - 1)) (zrowAntiDiag L B0 M) (zrowAntiDiag L B0 (M + 1)) hinv.1
  rw [← hinv.2.2.1] at hbal
  exact hbal

end Ruliology.CellularAutomata.Rule30RightTipPairKernelAndZbl
