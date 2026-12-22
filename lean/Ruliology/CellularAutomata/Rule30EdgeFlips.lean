module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate
public import Ruliology.CellularAutomata.Rule30Orbit.Forecast

/-!
# Edge flips: the second left-edge derivative and the right-tail relations

What flipping cells near either edge of a row does to the later rows of Rule 30
(`Rule30Realization.evol`, `Rule30CurtisHedlundShift.flipSite`).

1. **Left edge** (`evol_second_left_edge_deriv`). For every age `h ≥ 2` and every row `z`, the
   second-order XOR derivative (`Rule30LinearComplexity.subcubeXorSum`) of `evol · h 0` at the
   sites `-(h - 1)` and `-(h - 2)` is the constant `h % 2 == 1`.
2. **Right tails.** For rows white beyond the cells shown:
   - on a row ending `01` at `[s - 1, s]`, blackening `s + 1` changes no site
     `x ≤ s + 2 ⌊h/2⌋` at age `h` (`right_tail_01_flip`);
   - on a row ending `11` at `[s, s + 1]`, flipping both `s + 1` and `s + 2` changes no site
     `x ≤ s + 2 ⌈h/2⌉` at age `h` (`right_tail_11_pair_flip`).

   One step turns each situation into the other, so a single induction proves both. The pair
   kernels on `111` tails (`right_tail_111_two_step_pair_kernel`) and on `010001` tails
   (`right_tail_010001_two_step_pair_kernel`) follow, and so do their single-seed cases at the
   odd ages `2 k + 3` and the ages `8 k + 4`.
3. **The single seed.** At every even age `t₀ = 2 k` the single-seed row ends `01` at
   `[t₀ - 1, t₀]`, so blackening the white cell `t₀ + 1` leaves every later centre cell unchanged
   (`singleSeed_even_age_center_unchanged`). The pair kernels compare two perturbed rows; this
   compares a perturbed row with the seed's own orbit.

## Relation to existing modules

- `Rule30AlgebraicDegree` (`rule30_exact_anf_degree_all_n`,
  `leftPerm_subcube_vanish_of_ge_two_mul`), `Rule30TopCoefficient` and `Rule30LinearComplexity`
  (`evol_full_cone_parity_vanish_and_corner_boost`) give the algebraic degree of `evol · h 0` and its vanishing subcube parities;
  `evol_second_left_edge_deriv` evaluates the second-order derivative at the two sites next to the
  left edge.
- `Rule30DrivenRightCode.outputs_eq_iff_code_eq` decides exactly when two right halves give equal
  outputs under every driver: when their two-bit codes are equal. The cells left of a tail are
  arbitrary here, so each tail relation is an explicit case of equal codes.
- `Rule30Diagonals` (`R_zero`, `cell_eq_false_of_gt`), `Rule30RightPeriods` (`R_one_eq`,
  `R_two_eq_one`), `Rule30LightCone` (`evol_flip_leftmost`) and `Rule30Orbit.Forecast`
  (`Erase.later`) are used directly.

## What is not claimed

No direct bearing on Rule 30 Prize Problems 1, 2, or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EdgeFlips
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule cell)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Diagonals (R cell_eq_false_of_gt R_zero)
open Ruliology.CellularAutomata.Rule30RightPeriods (R_one_eq R_two_eq_one)
open Ruliology.CellularAutomata.Rule30LightCone (evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (flipSite)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell subcubeXorSum)
open Ruliology.CellularAutomata.Rule30EvasivenessCertificate (evol_cone evol_succ_first)

/-! ## Left edge: the second-order derivative -/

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

/-! ## Right tails: two relations and their kernels -/

private theorem flip_at {p y : Int} (z : Int → Bool) (h : y = p) : flipSite p z y = !z y := by
  simp [flipSite, h]

private theorem flip_ne {p y : Int} (z : Int → Bool) (h : y ≠ p) : flipSite p z y = z y := by
  simp [flipSite, h]

private theorem evol_one (z : Int → Bool) (x : Int) :
    evol z 1 x = rule (z (x - 1)) (z x) (z (x + 1)) := rfl

/-- One step from a row ending `01` at `[s - 1, s]`, with and without the cell `s + 1`
blackened: the two rows end `11` at `[s, s + 1]` and differ exactly at `s + 1` and `s + 2`. -/
private theorem step_after_01 (z : Int → Bool) (s : Int) (h1 : z (s - 1) = false)
    (h0 : z s = true) (hgt : ∀ x, s < x → z x = false) :
    evol (flipSite (s + 1) z) 1 = flipSite (s + 1) (flipSite (s + 2) (evol z 1)) ∧
    evol z 1 s = true ∧ evol z 1 (s + 1) = true ∧ ∀ x, s + 1 < x → evol z 1 x = false := by
  have h1' : ∀ y, y = s - 1 → z y = false := fun y hy => hy ▸ h1
  have h0' : ∀ y, y = s → z y = true := fun y hy => hy ▸ h0
  refine ⟨funext fun x => ?_, ?_, ?_, fun x hx => ?_⟩
  · rcases (by omega : x ≤ s - 1 ∨ x = s ∨ x = s + 1 ∨ x = s + 2 ∨ s + 3 ≤ x) with hx|hx|hx|hx|hx
    all_goals simp (disch := omega) only [evol_one, flip_at, flip_ne, h1', h0', hgt, rule]
    all_goals simp
  · simp (disch := omega) only [evol_one, h1', h0', hgt, rule]; simp
  · simp (disch := omega) only [evol_one, h0', hgt, rule]; simp
  · simp (disch := omega) only [evol_one, hgt, rule]; simp

/-- One step from a row ending `11` at `[s, s + 1]`, against the row with `s + 1` and `s + 2`
flipped: the two rows end `01` at `[s + 1, s + 2]` and differ exactly at `s + 3`. -/
private theorem step_after_11 (z : Int → Bool) (s : Int) (h0 : z s = true)
    (h1 : z (s + 1) = true) (hgt : ∀ x, s + 1 < x → z x = false) :
    evol (flipSite (s + 1) (flipSite (s + 2) z)) 1 = flipSite (s + 3) (evol z 1) ∧
    evol z 1 (s + 1) = false ∧ evol z 1 (s + 2) = true ∧ ∀ x, s + 2 < x → evol z 1 x = false := by
  have h0' : ∀ y, y = s → z y = true := fun y hy => hy ▸ h0
  have h1' : ∀ y, y = s + 1 → z y = true := fun y hy => hy ▸ h1
  refine ⟨funext fun x => ?_, ?_, ?_, fun x hx => ?_⟩
  · rcases (by omega : x ≤ s - 1 ∨ x = s ∨ x = s + 1 ∨ x = s + 2 ∨ x = s + 3 ∨ s + 4 ≤ x) with
      hx|hx|hx|hx|hx|hx
    all_goals simp (disch := omega) only [evol_one, flip_at, flip_ne, h1', h0', hgt, rule]
    all_goals simp
  · simp (disch := omega) only [evol_one, h1', h0', hgt, rule]; simp
  · simp (disch := omega) only [evol_one, h1', hgt, rule]; simp
  · simp (disch := omega) only [evol_one, hgt, rule]; simp

/-- The two tail relations, by one induction on the age: one step turns each situation into the
other (`step_after_01`, `step_after_11`), and the ranges `s + 2 ⌊h/2⌋` and `s + 2 ⌈h/2⌉` match
under that exchange. -/
private theorem tail_relations (h : Nat) :
    (∀ (z : Int → Bool) (s : Int), z (s - 1) = false → z s = true → (∀ x, s < x → z x = false) →
      ∀ x, x ≤ s + ((2 * (h / 2) : Nat) : Int) → evol (flipSite (s + 1) z) h x = evol z h x) ∧
    (∀ (z : Int → Bool) (s : Int), z s = true → z (s + 1) = true →
      (∀ x, s + 1 < x → z x = false) → ∀ x, x ≤ s + ((2 * ((h + 1) / 2) : Nat) : Int) →
        evol (flipSite (s + 1) (flipSite (s + 2) z)) h x = evol z h x) := by
  induction h with
  | zero =>
    refine ⟨fun z s _ _ _ x hx => flip_ne z (by omega), fun z s _ _ _ x hx => ?_⟩
    show flipSite (s + 1) (flipSite (s + 2) z) x = z x
    rw [flip_ne _ (by omega), flip_ne _ (by omega)]
  | succ h ih =>
    refine ⟨fun z s h1 h0 hgt x hx => ?_, fun z s h0 h1 hgt x hx => ?_⟩
    · obtain ⟨he, ha, hb, hc⟩ := step_after_01 z s h1 h0 hgt
      rw [evol_succ_first, evol_succ_first, he]
      exact ih.2 (evol z 1) s ha hb hc x (by omega)
    · obtain ⟨he, ha, hb, hc⟩ := step_after_11 z s h0 h1 hgt
      rw [evol_succ_first, evol_succ_first, he, show s + 3 = (s + 2) + 1 by omega]
      exact ih.1 (evol z 1) (s + 2) (by rw [show s + 2 - 1 = s + 1 by omega]; exact ha) hb hc x
        (by omega)

/-- **First tail relation.** On a row ending `01` at `[s - 1, s]` and white beyond `s`,
blackening the white cell `s + 1` changes no site `x ≤ s + 2 ⌊h/2⌋` at age `h`. -/
theorem right_tail_01_flip (z : Int → Bool) (s : Int) (h1 : z (s - 1) = false) (h0 : z s = true)
    (hgt : ∀ x, s < x → z x = false) (h : Nat) (x : Int)
    (hx : x ≤ s + ((2 * (h / 2) : Nat) : Int)) :
    evol (flipSite (s + 1) z) h x = evol z h x :=
  (tail_relations h).1 z s h1 h0 hgt x hx

/-- **Second tail relation.** On a row ending `11` at `[s, s + 1]` and white beyond `s + 1`,
flipping both `s + 1` and `s + 2` (so that the row ends `101`) changes no site
`x ≤ s + 2 ⌈h/2⌉` at age `h`. -/
theorem right_tail_11_pair_flip (z : Int → Bool) (s : Int) (h0 : z s = true)
    (h1 : z (s + 1) = true) (hgt : ∀ x, s + 1 < x → z x = false) (h : Nat) (x : Int)
    (hx : x ≤ s + ((2 * ((h + 1) / 2) : Nat) : Int)) :
    evol (flipSite (s + 1) (flipSite (s + 2) z)) h x = evol z h x :=
  (tail_relations h).2 z s h0 h1 hgt x hx

/-- **Right-tail `111` pair kernel.** On a row ending `111` at `[t - 2, t]` and white beyond `t`,
flipping `t - 1` and flipping `t` give the same sites `x ≤ t + h - 2` at every age `h`. After one
step the two rows end `011` and `010` at `[t - 1, t + 1]`, which is the first tail relation with
`s = t`. -/
theorem right_tail_111_two_step_pair_kernel (z : Int → Bool) (t : Int)
    (ht2 : z (t - 2) = true) (ht1 : z (t - 1) = true) (ht0 : z t = true)
    (hgt : ∀ x : Int, t < x → z x = false) :
    ∀ h : Nat, ∀ x : Int, x ≤ t + (h : Int) - 2 →
      evol (flipSite (t - 1) z) h x = evol (flipSite t z) h x := by
  have h2' : ∀ y, y = t - 2 → z y = true := fun y hy => hy ▸ ht2
  have h1' : ∀ y, y = t - 1 → z y = true := fun y hy => hy ▸ ht1
  have h0' : ∀ y, y = t → z y = true := fun y hy => hy ▸ ht0
  intro h x hx
  cases h with
  | zero =>
    show flipSite (t - 1) z x = flipSite t z x
    rw [flip_ne _ (by omega), flip_ne _ (by omega)]
  | succ h =>
    have hstep : evol (flipSite (t - 1) z) 1 = flipSite (t + 1) (evol (flipSite t z) 1) := by
      funext y
      rcases (by omega : y ≤ t - 3 ∨ y = t - 2 ∨ y = t - 1 ∨ y = t ∨ y = t + 1 ∨ t + 2 ≤ y) with
        hy|hy|hy|hy|hy|hy
      all_goals simp (disch := omega) only [evol_one, flip_at, flip_ne, h2', h1', h0', hgt, rule]
      all_goals simp
    have hB1 : evol (flipSite t z) 1 (t - 1) = false := by
      simp (disch := omega) only [evol_one, flip_at, flip_ne, h2', h1', h0', rule]; simp
    have hB0 : evol (flipSite t z) 1 t = true := by
      simp (disch := omega) only [evol_one, flip_at, flip_ne, h1', h0', hgt, rule]; simp
    have hBgt : ∀ y, t < y → evol (flipSite t z) 1 y = false := fun y hy => by
      rcases (by omega : y = t + 1 ∨ t + 2 ≤ y) with hy' | hy'
      all_goals simp (disch := omega) only [evol_one, flip_at, flip_ne, h0', hgt, rule]
      all_goals simp
    rw [evol_succ_first, evol_succ_first, hstep]
    exact (tail_relations h).1 _ t hB1 hB0 hBgt x (by omega)

private theorem flip_chain_010001 (z : Int → Bool) (t : Int) :
    flipSite (t - 2) z =
      flipSite (t - 1) (flipSite t (flipSite (t - 1)
        (flipSite (t - 3) (flipSite (t - 2) (flipSite (t - 3) (flipSite t z)))))) := by
  funext y
  rcases (by omega : y = t ∨ y = t - 1 ∨ y = t - 2 ∨ y = t - 3 ∨
      (y ≠ t ∧ y ≠ t - 1 ∧ y ≠ t - 2 ∧ y ≠ t - 3)) with hy|hy|hy|hy|hy
  all_goals simp (disch := omega) only [flip_at, flip_ne, Bool.not_not]

/-- Evaluate, at one site, a row obtained from `z` by `flipSite`s, from the site's position. -/
local macro "row_simp" : tactic =>
  `(tactic| first
    | omega
    | simp +zetaDelta (disch := omega) only [flip_at, flip_ne, Bool.not_not, Bool.not_true,
        Bool.not_false, *])

/-- **Right-tail `010001` pair kernel.** On a row ending `010001` at `[t - 5, t]` and white beyond
`t`, flipping `t - 2` and flipping `t` give the same sites `x ≤ t + 2 ⌊h/2⌋ - 4` at every age `h`.
The two rows end `010101` and `010000`, and the chain
`010000 ~ 011000 ~ 010100 ~ 010110 ~ 010101` alternates the two tail relations. -/
theorem right_tail_010001_two_step_pair_kernel (z : Int → Bool) (t : Int)
    (ht5 : z (t - 5) = false) (ht4 : z (t - 4) = true) (ht3 : z (t - 3) = false)
    (ht2 : z (t - 2) = false) (ht1 : z (t - 1) = false) (ht0 : z t = true)
    (hgt : ∀ x : Int, t < x → z x = false) :
    ∀ h : Nat, ∀ x : Int, x ≤ t + ((2 * (h / 2) : Nat) : Int) - 4 →
      evol (flipSite (t - 2) z) h x = evol (flipSite t z) h x := by
  have h5' : ∀ y, y = t - 5 → z y = false := fun y hy => hy ▸ ht5
  have h4' : ∀ y, y = t - 4 → z y = true := fun y hy => hy ▸ ht4
  have h3' : ∀ y, y = t - 3 → z y = false := fun y hy => hy ▸ ht3
  have h2' : ∀ y, y = t - 2 → z y = false := fun y hy => hy ▸ ht2
  have h1' : ∀ y, y = t - 1 → z y = false := fun y hy => hy ▸ ht1
  have h0' : ∀ y, y = t → z y = true := fun y hy => hy ▸ ht0
  intro h x hx
  obtain ⟨P0, Q0⟩ := tail_relations h
  have P : ∀ (w : Int → Bool) (s p : Int), p = s + 1 → w (s - 1) = false → w s = true →
      (∀ y, s < y → w y = false) → x ≤ s + ((2 * (h / 2) : Nat) : Int) →
        evol (flipSite p w) h x = evol w h x :=
    fun w s p hp a b c d => hp ▸ P0 w s a b c x d
  have Q : ∀ (w : Int → Bool) (s p q : Int), p = s + 1 → q = s + 2 → w s = true →
      w (s + 1) = true → (∀ y, s + 1 < y → w y = false) →
        x ≤ s + ((2 * ((h + 1) / 2) : Nat) : Int) →
          evol (flipSite p (flipSite q w)) h x = evol w h x :=
    fun w s p q hp hq a b c d => hp ▸ hq ▸ Q0 w s a b c x d
  -- 010000 ~ 011000 ~ 010100 ~ 010110 ~ 010101 on `[t - 5, t]`
  let u0 := flipSite t z
  let u1 := flipSite (t - 3) u0
  let u2 := flipSite (t - 3) (flipSite (t - 2) u1)
  let u3 := flipSite (t - 1) u2
  let u4 := flipSite (t - 1) (flipSite t u3)
  have r1 : evol u1 h x = evol u0 h x :=
    P u0 (t - 4) (t - 3) (by omega) (by row_simp) (by row_simp)
      (fun y hy => by
        rcases (by omega : y = t - 3 ∨ y = t - 2 ∨ y = t - 1 ∨ y = t ∨ t < y) with
          hy'|hy'|hy'|hy'|hy' <;> row_simp) (by omega)
  have r2 : evol u2 h x = evol u1 h x :=
    Q u1 (t - 4) (t - 3) (t - 2) (by omega) (by omega) (by row_simp) (by row_simp)
      (fun y hy => by
        rcases (by omega : y = t - 3 ∨ y = t - 2 ∨ y = t - 1 ∨ y = t ∨ t < y) with
          hy'|hy'|hy'|hy'|hy' <;> row_simp) (by omega)
  have r3 : evol u3 h x = evol u2 h x :=
    P u2 (t - 2) (t - 1) (by omega) (by row_simp) (by row_simp)
      (fun y hy => by
        rcases (by omega : y = t - 3 ∨ y = t - 2 ∨ y = t - 1 ∨ y = t ∨ t < y) with
          hy'|hy'|hy'|hy'|hy' <;> row_simp) (by omega)
  have r4 : evol u4 h x = evol u3 h x :=
    Q u3 (t - 2) (t - 1) t (by omega) (by omega) (by row_simp) (by row_simp)
      (fun y hy => by
        rcases (by omega : y = t - 3 ∨ y = t - 2 ∨ y = t - 1 ∨ y = t ∨ t < y) with
          hy'|hy'|hy'|hy'|hy' <;> row_simp) (by omega)
  rw [flip_chain_010001 z t]
  exact r4.trans (r3.trans (r2.trans r1))

private def rightEdgeE4 (r : Nat) : Bool :=
  match r % 8 with
  | 0 => true | 1 => true | 2 => false | 3 => true
  | 4 => false | 5 => false | 6 => true | _ => false

private def rightEdgeE5 (r : Nat) : Bool :=
  match r % 8 with
  | 0 => false | 1 => true | 2 => false | 3 => true
  | 4 => false | 5 => false | 6 => false | _ => true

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

/-- **Odd-age single-seed pair kernel.** At every odd age `t₀ = 2 k + 3`, flipping `t₀ - 1` and
flipping the right tip `t₀` of the single-seed row give the same centre column at every later age. -/
theorem singleSeed_odd_age_right_tip_pair_kernel (k h : Nat) :
    let t0 : Nat := 2 * k + 3
    evol (flipSite ((t0 : Int) - 1) (cell t0)) h 0 =
    evol (flipSite (t0 : Int) (cell t0)) h 0 := by
  dsimp only
  let t0 : Nat := 2 * k + 3
  have hR1 : R 1 t0 = true := by
    rw [R_one_eq, show t0 % 2 = 1 by omega]; rfl
  have hr0 : cell t0 (t0 : Int) = true := by simpa [R] using R_zero t0
  have hr1 : cell t0 ((t0 : Int) - 1) = true := by simpa [R] using hR1
  have hr2 : cell t0 ((t0 : Int) - 2) = true := by
    have := R_two_eq_one t0; rw [hR1] at this; simpa [R] using this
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

/-- **Blackening past the right edge of an even row.** At every even age `t₀ = 2 k` the
single-seed row ends `01` at `[t₀ - 1, t₀]`, so blackening the white cell `t₀ + 1` changes no
site `x ≤ t₀ + 2 ⌊h/2⌋` at any later age `h`. -/
theorem singleSeed_even_age_blacken_right (k h : Nat) :
    let t0 : Nat := 2 * k
    ∀ x : Int, x ≤ (t0 : Int) + ((2 * (h / 2) : Nat) : Int) →
      evol (flipSite ((t0 : Int) + 1) (cell t0)) h x = evol (cell t0) h x := by
  intro t0 x hx
  have hr1 : cell t0 ((t0 : Int) - 1) = false := by
    have := R_one_eq t0; simp only [R] at this; rw [show ((t0 : Int) - 1) = (t0 : Int) - (1 : Nat) by omega, this]
    simp [t0]
  have hr0 : cell t0 (t0 : Int) = true := by simpa [R] using R_zero t0
  exact (tail_relations h).1 (cell t0) (t0 : Int) hr1 hr0 (cell_eq_false_of_gt t0) x hx

/-- **The centre column ignores the cell past an even row's edge.** At every even age `t₀ = 2 k`,
blackening the white cell `t₀ + 1` of the single-seed row leaves the whole later centre column
unchanged: the perturbed row still gives `cell (t₀ + h) 0` at every age `h`. -/
theorem singleSeed_even_age_center_unchanged (k h : Nat) :
    evol (flipSite ((2 * k : Nat) + 1 : Int) (cell (2 * k))) h 0 = cell (2 * k + h) 0 := by
  rw [singleSeed_even_age_blacken_right k h 0 (by omega), Ruliology.CellularAutomata.Rule30Orbit.Erase.later]

end Ruliology.CellularAutomata.Rule30EdgeFlips
