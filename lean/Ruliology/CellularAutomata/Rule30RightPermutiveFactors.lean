module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30LinearComplexity

/-!
# All-width exclusion of right-permutive and bipermutive Boolean factors of Rule 30

All-width (`w ≥ 2`), all-lag (`k ≥ 1`) exclusion of right-permutive and bipermutive Boolean
sliding-block observations of `Rule30Realization.evol`, built directly on
`Rule30Realization.evol`, `Rule30LightCone` (`evol_window`, `evol_const_false`, `evol_flip_leftmost`),
`Rule30CurtisHedlundShift` (`flipSite`, `shiftCfg`, `OriginLocal`), and
`Rule30LinearComplexity.setCell`.

Relation to existing kit modules: `Rule30OverlappingFactors.left_closing` already excludes
(for any update `G`, local or non-local) any nonconstant observation with a right-asymptotic
`0^∞`-fiber witness (`∀ i ≥ b, x i = false`), and `Rule30ElementaryFactors.no_right_permutive`
excludes right-permutive updates `U` on the image. Here the observation map itself is
right-permutive (`piRP w g x i = xor (g (x_i, …, x_{i+w-2})) (x_{i+w-1})`) or bipermutive
(`piBiperm w P x i = xor (xor (x_i) (P (x_{i+1}, …, x_{i+w-2}))) (x_{i+w-1})`) with arbitrary
(linear or nonlinear) `g` and `P`, and the new results cover:

1. Non-right-asymptotic `0^∞`-fiber witnesses (arbitrary, even non-local `G`):
   - `rightPermutive_no_factor_of_zero_fiber`: any nonzero `0^∞`-fiber configuration (with no
     right-asymptotic assumption) rules out every update `G` (even non-local) for all `w ≥ 2`,
     `k ≥ 1`.
   - `bipermutive_no_factor`: every bipermutive observation `piBiperm w P` (which is already
     left-closing and thus invisible to `left_closing`) admits a two-sided nonzero `0^∞`-fiber
     witness and therefore admits no update `G` (even non-local) for any `w ≥ 2`, `k ≥ 1`.
   - `rightPermutive_unit_pulse_one_not_factor`: whenever `g(0^{w-1}) = false` and
     `g(1, 0^{w-2}) = true`, a finite-state shift-register orbit produces a periodic
     (non-right-asymptotic) nonzero `0^∞`-fiber witness, excluding every (even non-local) `G`
     for all `w ≥ 2`, `k ≥ 1`.
2. All minimal-span right-permutive observations against any local update `G`:
   - `rightPermutive_not_local_factor`: for every `w ≥ 2`, every `k ≥ 1`, every minimal-span
     `g`, and every local update `G` (`Rule30CurtisHedlundShift.OriginLocal r G`, whether
     permutive or not, including the `g(1, 0^{w-2}) = false` case where no `0^∞`-fiber witness
     is built), `¬ (∀ x, piRP w g (evol x k) = G (piRP w g x))`.

No bearing on Rule 30 Prize Problems 1, 2, or 3 is claimed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightPermutiveFactors

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30LightCone (evol_window evol_const_false evol_flip_leftmost)
open Rule30CurtisHedlundShift (flipSite shiftCfg OriginLocal)
open Rule30LinearComplexity (setCell)

/-! ## Section 1: Core Definitions -/

/-- Right-permutive Boolean sliding-block observation of width `w ≥ 2`:
`(piRP w g x)_i = g(x_i, …, x_{i+w-2}) ⊕ x_{i+w-1}`. -/
def piRP (w : Nat) (g : (Fin (w - 1) → Bool) → Bool) (x : Int → Bool) (i : Int) : Bool :=
  xor (g (fun j => x (i + (j.1 : Int)))) (x (i + ((w - 1 : Nat) : Int)))

/-- Bipermutive Boolean sliding-block observation of width `w ≥ 2`:
`(piBiperm w P x)_i = x_i ⊕ P(x_{i+1}, …, x_{i+w-2}) ⊕ x_{i+w-1}`. -/
def piBiperm (w : Nat) (P : (Fin (w - 2) → Bool) → Bool) (x : Int → Bool) (i : Int) : Bool :=
  xor (xor (x i) (P (fun j => x (i + 1 + (j.1 : Int))))) (x (i + ((w - 1 : Nat) : Int)))

/-- Minimal-span condition for a width-`w` right-permutive observation: `w ≥ 2` and `g`
depends essentially on its leftmost coordinate `0`. -/
def MinimalSpanRP (w : Nat) (g : (Fin (w - 1) → Bool) → Bool) : Prop :=
  2 ≤ w ∧
  ∃ u : Fin (w - 2) → Bool,
    g (fun j => if h : j.1 = 0 then false else u ⟨j.1 - 1, by omega⟩) ≠
    g (fun j => if h : j.1 = 0 then true else u ⟨j.1 - 1, by omega⟩)

/-- Internal finite reading interval `[lo, hi]` used during asymmetric window shrinking. -/
private def readsInterval (lo hi : Int) (Psi : (Int → Bool) → Bool) : Prop :=
  ∀ z1 z2 : Int → Bool, (∀ i : Int, lo ≤ i → i ≤ hi → z1 i = z2 i) → Psi z1 = Psi z2

/-- Pointwise Boolean complement on configurations (internal normalization helper). -/
private def notCfg (z : Int → Bool) (i : Int) : Bool := !(z i)

/-- The unit-pulse prefix `(1, 0, …, 0) : Fin (w - 1) → Bool`. -/
def unitPulseVec (w : Nat) : Fin (w - 1) → Bool :=
  fun j => j.1 == 0

/-! ## Section 2: Private Light-Cone, Blocking, and Right-Extension Helpers -/

private def e0 : Int → Bool := fun i => i == 0

private theorem evol_e0_left (k : Nat) :
    (∀ i : Int, i < -(k : Int) → evol e0 k i = false) ∧
    evol e0 k (-(k : Int)) = true := by
  induction k with
  | zero =>
    constructor
    · intro i hi; unfold evol e0; simp [show i ≠ 0 by omega]
    · unfold evol e0; rfl
  | succ k ih =>
    obtain ⟨hleft, hdiag⟩ := ih
    constructor
    · intro i hi
      simp only [evol, rule]
      rw [hleft (i - 1) (by omega), hleft i (by omega), hleft (i + 1) (by omega)]; rfl
    · simp only [evol, rule]
      rw [hleft (-((k + 1 : Nat) : Int) - 1) (by omega),
          hleft (-((k + 1 : Nat) : Int)) (by omega),
          show -((k + 1 : Nat) : Int) + 1 = -(k : Int) by omega, hdiag]; rfl

private theorem evol_left_blocked (y₀ yL : Int → Bool)
    (hagree : ∀ i : Int, i ≤ -1 → y₀ i = yL i) (hwall : yL (-1) = true) :
    ∀ (k : Nat), 1 ≤ k → ∀ i : Int, i ≤ -(k : Int) → evol y₀ k i = evol yL k i := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k' with
  | zero =>
    intro i hi
    simp only [evol, rule]
    by_cases hlt : i ≤ -2
    · rw [hagree (i - 1) (by omega), hagree i (by omega), hagree (i + 1) (by omega)]
    · have hieq : i = -1 := by omega
      subst hieq
      rw [hagree (-1 - 1) (by omega), hagree (-1) (by omega), hwall, Bool.true_or, Bool.true_or]
  | succ k' ih =>
    intro i hi
    change rule (evol y₀ (k' + 1) (i - 1)) (evol y₀ (k' + 1) i) (evol y₀ (k' + 1) (i + 1)) =
      rule (evol yL (k' + 1) (i - 1)) (evol yL (k' + 1) i) (evol yL (k' + 1) (i + 1))
    rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]

private def extendRight (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (yL tgt : Int → Bool) : Nat → Bool
  | 0 => xor (g (fun j => yL (-((w - 1 : Nat) : Int) + (j.1 : Int)))) (tgt (-((w - 1 : Nat) : Int)))
  | k + 1 =>
    let i : Int := ((k + 1 : Nat) : Int) - ((w - 1 : Nat) : Int)
    let prev (j : Fin (w - 1)) : Bool :=
      let pos : Int := i + (j.1 : Int)
      if _h : pos < 0 then yL pos
      else extendRight w hw g yL tgt pos.toNat
    xor (g prev) (tgt i)
termination_by n => n
decreasing_by
  simp_wf
  have _ := j.isLt
  omega

private def y0Of (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (yL tgt : Int → Bool) (i : Int) : Bool :=
  if i < 0 then yL i else extendRight w hw g yL tgt i.toNat

private theorem y0Of_neg (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (yL tgt : Int → Bool) (i : Int) (hi : i < 0) :
    y0Of w hw g yL tgt i = yL i := by
  unfold y0Of; simp [hi]

private theorem y0Of_pi_eq_right (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (yL tgt : Int → Bool) (i : Int) (hright : i + ((w - 1 : Nat) : Int) ≥ 0) :
    piRP w g (y0Of w hw g yL tgt) i = tgt i := by
  let y₀ := y0Of w hw g yL tgt
  let n := (i + ((w - 1 : Nat) : Int)).toNat
  have hn_eq : (n : Int) = i + ((w - 1 : Nat) : Int) := by omega
  have hy0_n : y₀ (i + ((w - 1 : Nat) : Int)) =
      xor (g (fun j => y₀ (i + (j.1 : Int)))) (tgt i) := by
    dsimp only [y₀]; unfold y0Of
    simp only [show ¬ (i + ((w - 1 : Nat) : Int) < 0) by omega, ↓reduceIte]
    change extendRight w hw g yL tgt n = _
    rcases hn : n with _ | k
    · rw [extendRight.eq_1]
      have hi0 : i = -((w - 1 : Nat) : Int) := by omega
      rw [hi0]
      congr 2
      funext j
      exact (y0Of_neg w hw g yL tgt _ (by omega)).symm
    · rw [extendRight.eq_2]
      have hik : i = ((k + 1 : Nat) : Int) - ((w - 1 : Nat) : Int) := by omega
      rw [hik]
      congr 2
  unfold piRP
  dsimp only [y₀] at hy0_n
  rw [hy0_n]
  cases g (fun j => y0Of w hw g yL tgt (i + (j.1 : Int))) <;> cases tgt i <;> rfl

private theorem y0Of_pi_eq (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (yL : Int → Bool) (hyL : piRP w g yL = piRP w g (fun _ => false)) :
    piRP w g (y0Of w hw g yL (piRP w g e0)) = piRP w g e0 := by
  let tgt := piRP w g e0
  let y₀ := y0Of w hw g yL tgt
  funext i
  by_cases hleft : i + ((w - 1 : Nat) : Int) < 0
  · have heq1 : piRP w g y₀ i = piRP w g yL i := by
      unfold piRP
      have harg : (fun j : Fin (w - 1) => y₀ (i + (j.1 : Int))) =
          (fun j : Fin (w - 1) => yL (i + (j.1 : Int))) := by
        funext j; exact y0Of_neg w hw g yL tgt _ (by omega)
      rw [harg]
      dsimp only [y₀]
      rw [y0Of_neg w hw g yL tgt _ hleft]
    have heq2 : piRP w g e0 i = piRP w g (fun _ => false) i := by
      unfold piRP
      have harg : (fun j : Fin (w - 1) => e0 (i + (j.1 : Int))) =
          (fun _ : Fin (w - 1) => false) := by
        funext j; unfold e0; simp [show i + (j.1 : Int) ≠ 0 by omega]
      have hlast : e0 (i + ((w - 1 : Nat) : Int)) = false := by
        unfold e0; simp [show i + ((w - 1 : Nat) : Int) ≠ 0 by omega]
      rw [harg, hlast]
    rw [heq1, hyL, ← heq2]
  · exact y0Of_pi_eq_right w hw g yL tgt i (by omega)

/-! ## Section 3: Arbitrary (Even Non-Local) Update Obstructions -/

private theorem rightPermutive_fails_fiber_invariance_of_zero_fiber
    (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool) (k : Nat) (hk : 1 ≤ k)
    (ySeed : Int → Bool) (hySeed_fib : piRP w g ySeed = piRP w g (fun _ => false))
    (i₀ : Int) (hySeed_nz : ySeed i₀ = true) :
    ∃ x y : Int → Bool,
      piRP w g x = piRP w g y ∧
      piRP w g (evol x k) ≠ piRP w g (evol y k) := by
  let yL : Int → Bool := shiftCfg (i₀ + 1) ySeed
  have hyL_wall : yL (-1) = true := by
    dsimp only [yL, shiftCfg]; rw [show (-1 : Int) + (i₀ + 1) = i₀ by omega]; exact hySeed_nz
  have hyL_fib : piRP w g yL = piRP w g (fun _ => false) := by
    funext i
    have h := congrFun hySeed_fib (i + (i₀ + 1))
    unfold piRP at h ⊢
    dsimp only [yL, shiftCfg]
    have harg : (fun j : Fin (w - 1) => ySeed (i + (j.1 : Int) + (i₀ + 1))) =
        (fun j : Fin (w - 1) => ySeed (i + (i₀ + 1) + (j.1 : Int))) := by
      funext j; congr 1; omega
    rw [harg, show i + ((w - 1 : Nat) : Int) + (i₀ + 1) = i + (i₀ + 1) + ((w - 1 : Nat) : Int) by omega]
    exact h
  let site : Int := -(k : Int) - ((w - 1 : Nat) : Int)
  by_cases hbr : piRP w g (evol yL k) site = piRP w g (fun _ => false) site
  · let y₀ := y0Of w hw g yL (piRP w g e0)
    refine ⟨y₀, e0, y0Of_pi_eq w hw g yL hyL_fib, ?_⟩
    intro heq
    have hsite := congrFun heq site
    have hblock := evol_left_blocked y₀ yL (fun i hi => y0Of_neg w hw g yL _ i (by omega)) hyL_wall k hk
    have hlhs : piRP w g (evol y₀ k) site = piRP w g (evol yL k) site := by
      unfold piRP
      have harg : (fun j : Fin (w - 1) => evol y₀ k (site + (j.1 : Int))) =
          (fun j : Fin (w - 1) => evol yL k (site + (j.1 : Int))) := by
        funext j; exact hblock _ (by omega)
      rw [harg, hblock _ (by omega)]
    have he0 := evol_e0_left k
    have hrhs : piRP w g (evol e0 k) site = !(piRP w g (fun _ => false) site) := by
      unfold piRP
      have harg : (fun j : Fin (w - 1) => evol e0 k (site + (j.1 : Int))) =
          (fun _ : Fin (w - 1) => false) := by
        funext j; exact he0.1 _ (by omega)
      rw [harg, show site + ((w - 1 : Nat) : Int) = -(k : Int) by omega, he0.2]
      cases g (fun _ => false) <;> rfl
    rw [hlhs, hbr, hrhs] at hsite
    revert hsite
    cases piRP w g (fun _ => false) site <;> intro h <;> cases h
  · refine ⟨yL, fun _ => false, hyL_fib, ?_⟩
    intro heq
    have hsite := congrFun heq site
    have hzero : evol (fun _ => false) k = (fun _ => false) := funext (evol_const_false k)
    rw [hzero] at hsite
    exact hbr hsite

/-- For every `w ≥ 2`, every `g`, every lag `k ≥ 1`, and every update
`G : (Int → Bool) → (Int → Bool)` (even non-local), if `piRP w g` has any nonzero configuration
in the `0^∞`-fiber then `¬ (∀ x, piRP w g (evol x k) = G (piRP w g x))`. -/
theorem rightPermutive_no_factor_of_zero_fiber
    (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool) (k : Nat) (hk : 1 ≤ k)
    (ySeed : Int → Bool) (hySeed_fib : piRP w g ySeed = piRP w g (fun _ => false))
    (i₀ : Int) (hySeed_nz : ySeed i₀ = true)
    (G : (Int → Bool) → (Int → Bool)) :
    ¬ (∀ x : Int → Bool, piRP w g (evol x k) = G (piRP w g x)) := by
  intro hG
  obtain ⟨x, y, hxy, hne⟩ :=
    rightPermutive_fails_fiber_invariance_of_zero_fiber w hw g k hk ySeed hySeed_fib i₀ hySeed_nz
  rw [hG x, hG y, hxy] at hne
  exact hne rfl

private def bipermToRight (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) :
    (Fin (w - 1) → Bool) → Bool :=
  fun v => xor (v ⟨0, by omega⟩) (P (fun j => v ⟨j.1 + 1, by omega⟩))

private theorem piBiperm_eq_piRP (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) :
    piBiperm w P = piRP w (bipermToRight w hw P) := by
  funext x i
  unfold piBiperm piRP bipermToRight
  congr 2
  · simp
  · congr 1; funext j; congr 1; dsimp only; omega

private def bipermYLPos (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) : Nat → Bool :=
  extendRight w hw (bipermToRight w hw P) (fun i => i == -1) (piBiperm w P (fun _ => false))

private def bipermYLNeg (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) : Nat → Bool
  | d =>
    let c0 : Bool := P (fun _ => false)
    let i : Int := -(w : Int) - (d : Int)
    let mid (j : Fin (w - 2)) : Bool :=
      let pos : Int := i + 1 + (j.1 : Int)
      if _h : pos < -((w - 1 : Nat) : Int) then bipermYLNeg w hw P ((-(w : Int) - pos).toNat)
      else pos == -1
    let rightPos : Int := i + ((w - 1 : Nat) : Int)
    let rightBit : Bool :=
      if _h : rightPos < -((w - 1 : Nat) : Int) then bipermYLNeg w hw P ((-(w : Int) - rightPos).toNat)
      else rightPos == -1
    xor (xor c0 (P mid)) rightBit
termination_by d => d
decreasing_by
  all_goals omega

private def bipermYL (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) (i : Int) : Bool :=
  if i ≥ 0 then bipermYLPos w hw P i.toNat
  else if i ≥ -((w - 1 : Nat) : Int) then i == -1
  else bipermYLNeg w hw P ((-(w : Int) - i).toNat)

private theorem bipermYL_neg_eq (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool)
    (i : Int) (hi : i < 0) (hi2 : i ≥ -((w - 1 : Nat) : Int)) :
    bipermYL w hw P i = (i == -1) := by
  unfold bipermYL
  simp [show ¬ (i ≥ 0) by omega, hi2]

private theorem bipermYL_fib (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) :
    piBiperm w P (bipermYL w hw P) = piBiperm w P (fun _ => false) := by
  let yL := bipermYL w hw P
  let c0 := P (fun _ => false)
  have hzero : ∀ i, piBiperm w P (fun _ => false) i = c0 := by
    intro i; unfold piBiperm; simp [c0]
  funext i
  rw [hzero i]
  by_cases hright : i + ((w - 1 : Nat) : Int) ≥ 0
  · let yR := y0Of w hw (bipermToRight w hw P) (fun z => z == -1) (piBiperm w P (fun _ => false))
    have hge : ∀ x : Int, x ≥ -((w - 1 : Nat) : Int) → yL x = yR x := by
      intro x hx
      dsimp only [yL, yR]; unfold bipermYL y0Of bipermYLPos
      by_cases hx0 : x < 0
      · simp [show ¬ (x ≥ 0) by omega, hx, hx0]
      · simp [show x ≥ 0 by omega, hx0]
    have hpi : piBiperm w P yL i = piRP w (bipermToRight w hw P) yR i := by
      rw [piBiperm_eq_piRP w hw P]
      unfold piRP
      have harg : (fun j : Fin (w - 1) => yL (i + (j.1 : Int))) =
          (fun j : Fin (w - 1) => yR (i + (j.1 : Int))) := by
        funext j; exact hge _ (by omega)
      rw [harg, hge _ (by omega)]
    rw [hpi, y0Of_pi_eq_right w hw (bipermToRight w hw P) (fun z => z == -1)
      (piBiperm w P (fun _ => false)) i hright, hzero i]
  · let d := (-(w : Int) - i).toNat
    have hd_eq : i = -(w : Int) - (d : Int) := by omega
    have hyL_i : yL i = bipermYLNeg w hw P d := by
      dsimp only [yL]; unfold bipermYL
      simp [show ¬ (i ≥ 0) by omega, show ¬ (i ≥ -((w - 1 : Nat) : Int)) by omega, d]
    have hgo : bipermYLNeg w hw P d =
        xor (xor c0 (P (fun j => yL (i + 1 + (j.1 : Int))))) (yL (i + ((w - 1 : Nat) : Int))) := by
      rw [bipermYLNeg.eq_1]
      dsimp only
      rw [← hd_eq]
      congr 1
      · congr 1; congr 1; funext j
        dsimp only [yL]; unfold bipermYL
        by_cases hlt : i + 1 + (j.1 : Int) < -((w - 1 : Nat) : Int)
        · simp only [hlt, ↓reduceDIte, show ¬ (i + 1 + (j.1 : Int) ≥ 0) by omega,
            show ¬ (i + 1 + (j.1 : Int) ≥ -((w - 1 : Nat) : Int)) by omega, ↓reduceIte]
        · simp only [hlt, ↓reduceDIte, show ¬ (i + 1 + (j.1 : Int) ≥ 0) by omega,
            show i + 1 + (j.1 : Int) ≥ -((w - 1 : Nat) : Int) by omega, ↓reduceIte]
      · dsimp only [yL]; unfold bipermYL
        by_cases hlt : i + ((w - 1 : Nat) : Int) < -((w - 1 : Nat) : Int)
        · simp only [hlt, ↓reduceDIte, show ¬ (i + ((w - 1 : Nat) : Int) ≥ 0) by omega,
            show ¬ (i + ((w - 1 : Nat) : Int) ≥ -((w - 1 : Nat) : Int)) by omega, ↓reduceIte]
        · simp only [hlt, ↓reduceDIte, show ¬ (i + ((w - 1 : Nat) : Int) ≥ 0) by omega,
            show i + ((w - 1 : Nat) : Int) ≥ -((w - 1 : Nat) : Int) by omega, ↓reduceIte]
    unfold piBiperm
    dsimp only [yL] at hyL_i hgo
    rw [hyL_i, hgo]
    cases c0 <;> cases P (fun j => bipermYL w hw P (i + 1 + (j.1 : Int))) <;>
      cases bipermYL w hw P (i + ((w - 1 : Nat) : Int)) <;> rfl

/-- For every `w ≥ 2`, every (linear or nonlinear) `P : (Fin (w - 2) → Bool) → Bool`, every lag
`k ≥ 1`, and every update `G : (Int → Bool) → (Int → Bool)` (even non-local),
`¬ (∀ x, piBiperm w P (evol x k) = G (piBiperm w P x))`. -/
theorem bipermutive_no_factor
    (w : Nat) (hw : 2 ≤ w) (P : (Fin (w - 2) → Bool) → Bool) (k : Nat) (hk : 1 ≤ k)
    (G : (Int → Bool) → (Int → Bool)) :
    ¬ (∀ x : Int → Bool, piBiperm w P (evol x k) = G (piBiperm w P x)) := by
  rw [piBiperm_eq_piRP w hw P]
  have hyL_fib : piRP w (bipermToRight w hw P) (bipermYL w hw P) =
      piRP w (bipermToRight w hw P) (fun _ => false) := by
    rw [← piBiperm_eq_piRP w hw P]; exact bipermYL_fib w hw P
  have hyL_nz : bipermYL w hw P (-1) = true := by
    rw [bipermYL_neg_eq w hw P (-1) (by omega) (by omega)]; rfl
  exact rightPermutive_no_factor_of_zero_fiber w hw (bipermToRight w hw P) k hk
    (bipermYL w hw P) hyL_fib (-1) hyL_nz G

/-! ## Section 4: Rightward Solver, No Local Left-Inverse, and Window Localization -/

private def solveRight (w : Nat) (g : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) : Nat → Int → Bool
  | 0 => base
  | n + 1 =>
    let prev := solveRight w g u p base n
    let idx := p + (n : Int)
    let pos := idx + ((w - 1 : Nat) : Int)
    let val := xor (u idx) (g (fun j => prev (idx + (j.1 : Int))))
    fun i => if i = pos then val else prev i

private theorem solveRight_lt (w : Nat) (g : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) (n : Nat) :
    ∀ i : Int, i < p + ((w - 1 : Nat) : Int) → solveRight w g u p base n i = base i := by
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    change (if i = p + (n : Int) + ((w - 1 : Nat) : Int) then _ else solveRight w g u p base n i) = base i
    have hne : i ≠ p + (n : Int) + ((w - 1 : Nat) : Int) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    exact ih i hi

private theorem solveRight_pi (w : Nat) (_hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (u : Int → Bool) (p : Int) (base : Int → Bool) (n : Nat) :
    ∀ i : Int, p ≤ i → i < p + (n : Int) → piRP w g (solveRight w g u p base n) i = u i := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    intro i hi1 hi2
    by_cases hlast : i = p + (n : Int)
    · subst hlast
      unfold piRP solveRight; dsimp only
      simp only [↓reduceIte]
      have harg : (fun j : Fin (w - 1) =>
          if p + (n : Int) + (j.1 : Int) = p + (n : Int) + ((w - 1 : Nat) : Int) then
            xor (u (p + (n : Int))) (g (fun j => solveRight w g u p base n (p + (n : Int) + (j.1 : Int))))
          else solveRight w g u p base n (p + (n : Int) + (j.1 : Int))) =
          (fun j : Fin (w - 1) => solveRight w g u p base n (p + (n : Int) + (j.1 : Int))) := by
        funext j
        have hne : p + (n : Int) + (j.1 : Int) ≠ p + (n : Int) + ((w - 1 : Nat) : Int) := by omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
      rw [harg]
      cases u (p + (n : Int)) <;>
      cases g (fun j => solveRight w g u p base n (p + (n : Int) + (j.1 : Int))) <;> rfl
    · have hi_prev : i < p + (n : Int) := by omega
      have heq_below : ∀ j : Int, j < p + (n : Int) + ((w - 1 : Nat) : Int) →
          solveRight w g u p base (n + 1) j = solveRight w g u p base n j := by
        intro j hj
        change (if j = p + (n : Int) + ((w - 1 : Nat) : Int) then _ else solveRight w g u p base n j) =
          solveRight w g u p base n j
        have hne : j ≠ p + (n : Int) + ((w - 1 : Nat) : Int) := by omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hne)
      unfold piRP
      rw [heq_below _ (by omega)]
      have harg : (fun j : Fin (w - 1) => solveRight w g u p base (n + 1) (i + (j.1 : Int))) =
          (fun j : Fin (w - 1) => solveRight w g u p base n (i + (j.1 : Int))) := by
        funext j; exact heq_below _ (by omega)
      rw [harg]
      exact ih i hi1 hi_prev

private theorem rp_flip_single_output
    (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (z : Int → Bool) (lo hi j : Int) (hlo : lo ≤ j) (hhi : j ≤ hi) :
    ∃ x0 x1 : Int → Bool,
      (∀ i : Int, i < j + ((w - 1 : Nat) : Int) → x0 i = x1 i) ∧
      (∀ i : Int, lo ≤ i → i ≤ hi → i ≠ j → piRP w g x0 i = z i ∧ piRP w g x1 i = z i) ∧
      piRP w g x0 j = false ∧ piRP w g x1 j = true := by
  let xbase := solveRight w g z lo (fun _ => false) (hi - lo + 1).toNat
  have hxbase_pi : ∀ i : Int, lo ≤ i → i ≤ hi → piRP w g xbase i = z i := fun i h1 h2 =>
    solveRight_pi w hw g z lo (fun _ => false) (hi - lo + 1).toNat i h1 (by omega)
  let mkX (c : Bool) : Int → Bool :=
    let base' := fun i => if i = j + ((w - 1 : Nat) : Int) then
        xor c (g (fun m => xbase (j + (m.1 : Int))))
      else xbase i
    solveRight w g z (j + 1) base' (hi - j).toNat
  refine ⟨mkX false, mkX true, ?_, ?_, ?_, ?_⟩
  · intro i hi_lt
    dsimp only [mkX]
    rw [solveRight_lt w g z (j + 1) _ _ i (by omega), solveRight_lt w g z (j + 1) _ _ i (by omega)]
    have hne : i ≠ j + ((w - 1 : Nat) : Int) := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hne)]
  · intro i h1 h2 hne
    by_cases hlt : i < j
    · have hsame : ∀ c : Bool, piRP w g (mkX c) i = piRP w g xbase i := by
        intro c; unfold piRP; dsimp only [mkX]
        rw [solveRight_lt w g z (j + 1) _ _ _ (by omega)]
        have hne1 : i + ((w - 1 : Nat) : Int) ≠ j + ((w - 1 : Nat) : Int) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne1)]
        congr 1; congr 1; funext m
        rw [solveRight_lt w g z (j + 1) _ _ _ (by omega)]
        have hne2 : i + (m.1 : Int) ≠ j + ((w - 1 : Nat) : Int) := by omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hne2)
      rw [hsame false, hsame true, hxbase_pi i h1 h2]; exact ⟨rfl, rfl⟩
    · have hgt : j + 1 ≤ i := by omega
      exact ⟨solveRight_pi w hw g z (j + 1) _ _ i hgt (by omega),
             solveRight_pi w hw g z (j + 1) _ _ i hgt (by omega)⟩
  · unfold piRP; dsimp only [mkX]
    rw [solveRight_lt w g z (j + 1) _ _ _ (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have harg : (fun m : Fin (w - 1) =>
        solveRight w g z (j + 1) (fun i => if i = j + ((w - 1 : Nat) : Int) then
          xor false (g (fun m => xbase (j + (m.1 : Int)))) else xbase i) (hi - j).toNat (j + (m.1 : Int))) =
        (fun m : Fin (w - 1) => xbase (j + (m.1 : Int))) := by
      funext m; rw [solveRight_lt w g z (j + 1) _ _ _ (by omega)]
      have hne : j + (m.1 : Int) ≠ j + ((w - 1 : Nat) : Int) := by omega
      exact ite_eq_right_iff.mpr (fun h => absurd h hne)
    rw [harg]; cases g (fun m => xbase (j + (m.1 : Int))) <;> rfl
  · unfold piRP; dsimp only [mkX]
    rw [solveRight_lt w g z (j + 1) _ _ _ (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have harg : (fun m : Fin (w - 1) =>
        solveRight w g z (j + 1) (fun i => if i = j + ((w - 1 : Nat) : Int) then
          xor true (g (fun m => xbase (j + (m.1 : Int)))) else xbase i) (hi - j).toNat (j + (m.1 : Int))) =
        (fun m : Fin (w - 1) => xbase (j + (m.1 : Int))) := by
      funext m; rw [solveRight_lt w g z (j + 1) _ _ _ (by omega)]
      have hne : j + (m.1 : Int) ≠ j + ((w - 1 : Nat) : Int) := by omega
      exact ite_eq_right_iff.mpr (fun h => absurd h hne)
    rw [harg]; cases g (fun m => xbase (j + (m.1 : Int))) <;> rfl

private theorem rp_flip_left_edge
    (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (u : Fin (w - 2) → Bool)
    (hu : g (fun j => if h : j.1 = 0 then false else u ⟨j.1 - 1, by omega⟩) ≠
          g (fun j => if h : j.1 = 0 then true else u ⟨j.1 - 1, by omega⟩))
    (z : Int → Bool) (p hi : Int) (hphi : p ≤ hi) :
    ∃ x0 x1 : Int → Bool,
      (∀ i : Int, p < i → x0 i = x1 i) ∧
      (∀ i : Int, p < i → i ≤ hi → piRP w g x0 i = z i ∧ piRP w g x1 i = z i) ∧
      piRP w g x0 p ≠ piRP w g x1 p := by
  let base (c : Bool) (i : Int) : Bool :=
    if i = p then c
    else if h : p + 1 ≤ i ∧ i < p + 1 + ((w - 2 : Nat) : Int) then u ⟨(i - (p + 1)).toNat, by omega⟩
    else false
  let x0 := solveRight w g z (p + 1) (base false) (hi - p).toNat
  let x1 := solveRight w g z (p + 1) (base true) (hi - p).toNat
  have hagree_gt : ∀ n : Nat, ∀ i : Int, p < i →
      solveRight w g z (p + 1) (base false) n i = solveRight w g z (p + 1) (base true) n i := by
    intro n
    induction n with
    | zero =>
      intro i hi'; simp only [solveRight, base, show i ≠ p by omega, ↓reduceIte]
    | succ n ih =>
      intro i hi'
      unfold solveRight; dsimp only
      have harg : (fun j : Fin (w - 1) => solveRight w g z (p + 1) (base false) n (p + 1 + (n : Int) + (j.1 : Int))) =
          (fun j : Fin (w - 1) => solveRight w g z (p + 1) (base true) n (p + 1 + (n : Int) + (j.1 : Int))) := by
        funext j; exact ih _ (by omega)
      rw [harg]
      by_cases hpos : i = p + 1 + (n : Int) + ((w - 1 : Nat) : Int)
      · simp [hpos]
      · simp only [hpos, ↓reduceIte]; exact ih i hi'
  refine ⟨x0, x1, hagree_gt (hi - p).toNat, ?_, ?_⟩
  · intro i h1 h2
    exact ⟨solveRight_pi w hw g z (p + 1) (base false) (hi - p).toNat i (by omega) (by omega),
           solveRight_pi w hw g z (p + 1) (base true) (hi - p).toNat i (by omega) (by omega)⟩
  · unfold piRP; dsimp only [x0, x1]
    have hlast_eq : solveRight w g z (p + 1) (base false) (hi - p).toNat (p + ((w - 1 : Nat) : Int)) =
        solveRight w g z (p + 1) (base true) (hi - p).toNat (p + ((w - 1 : Nat) : Int)) :=
      hagree_gt (hi - p).toNat _ (by omega)
    rw [hlast_eq]
    have harg : ∀ c : Bool,
        (fun j : Fin (w - 1) => solveRight w g z (p + 1) (base c) (hi - p).toNat (p + (j.1 : Int))) =
        (fun j : Fin (w - 1) => if h : j.1 = 0 then c else u ⟨j.1 - 1, by omega⟩) := by
      intro c; funext j
      rw [solveRight_lt w g z (p + 1) (base c) _ _ (by omega)]
      dsimp only [base]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        have hpeq : p + ((0 : Nat) : Int) = p := by omega
        exact ite_eq_left_iff.mpr (fun h => absurd hpeq h)
      · simp only [hj0, ↓reduceDIte]
        have hne : p + (j.1 : Int) ≠ p := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hmid : p + 1 ≤ p + (j.1 : Int) ∧ p + (j.1 : Int) < p + 1 + ((w - 2 : Nat) : Int) := by omega
        simp only [hmid, and_self, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
    rw [harg false, harg true]
    intro heq; apply hu
    cases ha : g (fun j => if h : j.1 = 0 then false else u ⟨j.1 - 1, by omega⟩) <;>
    cases hb : g (fun j => if h : j.1 = 0 then true else u ⟨j.1 - 1, by omega⟩) <;>
    cases hc : solveRight w g z (p + 1) (base true) (hi - p).toNat (p + ((w - 1 : Nat) : Int)) <;>
    rw [ha, hb, hc] at heq <;> simp_all

private theorem rightPermutive_window_localization
    (w k : Nat) (_hk : 1 ≤ k) (g : (Fin (w - 1) → Bool) → Bool) (hMS : MinimalSpanRP w g)
    (r : Nat) (G : (Int → Bool) → (Int → Bool)) (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piRP w g (evol x k) = G (piRP w g x)) :
    OriginLocal k G := by
  rcases hMS with ⟨hw, u, hu⟩
  have hFac0 : ∀ x : Int → Bool, piRP w g (evol x k) 0 = G (piRP w g x) 0 :=
    fun x => congrFun (hFac x) 0
  let L0 := max r k
  let R0 := max r k
  have hWin0 : readsInterval (-(L0 : Int)) (R0 : Int) (fun z => G z 0) := fun z1 z2 hag =>
    hLoc z1 z2 (fun i h1 h2 => hag i (by omega) (by omega))
  have hRedR : ∀ d : Nat, readsInterval (-(L0 : Int)) ((k + d : Nat) : Int) (fun z => G z 0) →
      readsInterval (-(L0 : Int)) (k : Int) (fun z => G z 0) := by
    intro d
    induction d with
    | zero => intro h; simpa using h
    | succ d ih =>
      intro hd
      apply ih
      intro z1 z2 hag
      let j : Int := ((k + d + 1 : Nat) : Int)
      obtain ⟨x0, x1, hxlt, hpi_ne, hpi0, hpi1⟩ :=
        rp_flip_single_output w hw g z1 (-(L0 : Int)) j j (by omega) (Int.le_refl j)
      have hLHS : piRP w g (evol x0 k) 0 = piRP w g (evol x1 k) 0 := by
        unfold piRP; simp only [Int.zero_add]
        have hc : ∀ p : Int, 0 ≤ p → p ≤ ((w - 1 : Nat) : Int) → evol x0 k p = evol x1 k p :=
          fun p h1 h2 => evol_window (fun q _ hq2 => hxlt q (by omega))
        rw [hc ((w - 1 : Nat) : Int) (by omega) (Int.le_refl _)]
        congr 1; congr 1; funext m; exact hc (m.1 : Int) (by omega) (by omega)
      have hG01 : G (piRP w g x0) 0 = G (piRP w g x1) 0 := by rw [← hFac0 x0, ← hFac0 x1, hLHS]
      have hEqOf : ∀ z : Int → Bool, (∀ i : Int, -(L0 : Int) ≤ i → i ≤ ((k + d : Nat) : Int) → z i = z1 i) →
          G z 0 = G (piRP w g x0) 0 := by
        intro z hz
        cases hzj : z j
        · exact hd z (piRP w g x0) (fun i h1 h2 => by
            by_cases hi : i = j
            · subst hi; rw [hzj, hpi0]
            · rw [hz i h1 (by omega), (hpi_ne i h1 h2 hi).1])
        · rw [hG01]
          exact hd z (piRP w g x1) (fun i h1 h2 => by
            by_cases hi : i = j
            · subst hi; rw [hzj, hpi1]
            · rw [hz i h1 (by omega), (hpi_ne i h1 h2 hi).2])
      dsimp only
      rw [hEqOf z1 (fun _ _ _ => rfl), hEqOf z2 (fun i h1 h2 => (hag i h1 h2).symm)]
  have hWinR : readsInterval (-(L0 : Int)) (k : Int) (fun z => G z 0) :=
    hRedR (R0 - k) (by rwa [show k + (R0 - k) = R0 by omega])
  have hRedL : ∀ d : Nat, readsInterval (-((k + d : Nat) : Int)) (k : Int) (fun z => G z 0) →
      readsInterval (-(k : Int)) (k : Int) (fun z => G z 0) := by
    intro d
    induction d with
    | zero => intro h; simpa using h
    | succ d ih =>
      intro hd
      apply ih
      intro z1 z2 hag
      let p : Int := -((k + d + 1 : Nat) : Int)
      obtain ⟨x0, x1, hxgt, hpi_gt, hpi_ne⟩ :=
        rp_flip_left_edge w hw g u hu z1 p (k : Int) (by omega)
      have hLHS : piRP w g (evol x0 k) 0 = piRP w g (evol x1 k) 0 := by
        unfold piRP; simp only [Int.zero_add]
        have hc : ∀ q : Int, 0 ≤ q → q ≤ ((w - 1 : Nat) : Int) → evol x0 k q = evol x1 k q :=
          fun q h1 h2 => evol_window (fun r hr1 _ => hxgt r (by omega))
        rw [hc ((w - 1 : Nat) : Int) (by omega) (Int.le_refl _)]
        congr 1; congr 1; funext m; exact hc (m.1 : Int) (by omega) (by omega)
      have hG01 : G (piRP w g x0) 0 = G (piRP w g x1) 0 := by rw [← hFac0 x0, ← hFac0 x1, hLHS]
      have hEqOf : ∀ z : Int → Bool, (∀ i : Int, -((k + d : Nat) : Int) ≤ i → i ≤ (k : Int) → z i = z1 i) →
          G z 0 = G (piRP w g x0) 0 := by
        intro z hz
        by_cases hmatch0 : z p = piRP w g x0 p
        · exact hd z (piRP w g x0) (fun i h1 h2 => by
            by_cases hi : i = p
            · subst hi; exact hmatch0
            · rw [hz i (by omega) h2, (hpi_gt i (by omega) h2).1])
        · rw [hG01]
          exact hd z (piRP w g x1) (fun i h1 h2 => by
            by_cases hi : i = p
            · subst hi
              cases ha : z p <;> cases hb : piRP w g x0 p <;> cases hc : piRP w g x1 p <;>
              rw [ha, hb] at hmatch0 <;> rw [hb, hc] at hpi_ne <;> simp_all
            · rw [hz i (by omega) h2, (hpi_gt i (by omega) h2).2])
      dsimp only
      rw [hEqOf z1 (fun _ _ _ => rfl), hEqOf z2 (fun i h1 h2 => (hag i h1 h2).symm)]
  exact hRedL (L0 - k) (by rwa [show k + (L0 - k) = L0 by omega])

/-! ## Section 5: Complement Equivalence and Complete All-Width, All-Lag Exclusion -/

private theorem rightPermutive_complement_equiv
    (w k : Nat) (g : (Fin (w - 1) → Bool) → Bool)
    (G : (Int → Bool) → (Int → Bool)) (r : Nat) :
    let g' : (Fin (w - 1) → Bool) → Bool := fun v => !(g v)
    let G' : (Int → Bool) → (Int → Bool) := fun z => notCfg (G (notCfg z))
    (MinimalSpanRP w g → MinimalSpanRP w g') ∧
    ((∀ x, piRP w g (evol x k) = G (piRP w g x)) →
      (∀ x, piRP w g' (evol x k) = G' (piRP w g' x))) ∧
    (OriginLocal r G → OriginLocal r G') := by
  intro g' G'
  have hpi_not : ∀ x : Int → Bool, piRP w g' x = notCfg (piRP w g x) := by
    intro x; funext i
    simp only [piRP, g', notCfg]
    cases g (fun j => x (i + (j.1 : Int))) <;> cases x (i + ((w - 1 : Nat) : Int)) <;> rfl
  have hnot_inv : ∀ z : Int → Bool, notCfg (notCfg z) = z := by
    intro z; funext i; simp only [notCfg]; cases z i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hw, u, hu⟩
    refine ⟨hw, u, ?_⟩
    dsimp only [g']
    intro heq
    apply hu
    cases h1 : g (fun j => if h : j.1 = 0 then false else u ⟨j.1 - 1, by omega⟩) <;>
    cases h2 : g (fun j => if h : j.1 = 0 then true else u ⟨j.1 - 1, by omega⟩) <;>
      rw [h1, h2] at heq <;> simp_all
  · intro hFac x
    rw [hpi_not (evol x k), hpi_not x]
    dsimp only [G']
    rw [hnot_inv, hFac x]
  · intro hWin z1 z2 hag
    dsimp only [G', notCfg]
    congr 1
    exact hWin (notCfg z1) (notCfg z2) (fun i h1 h2 => by
      dsimp only [notCfg]; rw [hag i h1 h2])

private theorem pigeonhole_nat (N : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ N → f i < N) :
    ∃ p q, p < q ∧ q ≤ N ∧ f p = f q := by
  induction N generalizing f with
  | zero =>
    have h0 := hf 0 (Nat.le_refl 0)
    omega
  | succ N ih =>
    by_cases hex : ∃ p, p ≤ N ∧ f p = N
    · rcases hex with ⟨p, hpN, hfp⟩
      by_cases hex2 : ∃ q, q ≤ N + 1 ∧ q ≠ p ∧ f q = N
      · rcases hex2 with ⟨q, hqN, hqp, hfq⟩
        by_cases hlt : p < q
        · exact ⟨p, q, hlt, hqN, by rw [hfp, hfq]⟩
        · exact ⟨q, p, by omega, by omega, by rw [hfq, hfp]⟩
      · have hfN1 : f (N + 1) < N := by
          have h1 := hf (N + 1) (Nat.le_refl (N + 1))
          have hne : f (N + 1) ≠ N := fun heq => hex2 ⟨N + 1, Nat.le_refl _, by omega, heq⟩
          omega
        let f' : Nat → Nat := fun i => if i = p then f (N + 1) else f i
        have hf' : ∀ i, i ≤ N → f' i < N := by
          intro i hi
          dsimp only [f']
          by_cases hip : i = p
          · simp only [hip, ↓reduceIte]; exact hfN1
          · simp only [hip, ↓reduceIte]
            have h1 := hf i (by omega)
            have hne : f i ≠ N := fun heq => hex2 ⟨i, by omega, hip, heq⟩
            omega
        obtain ⟨a, b, hab, hbN, hfab⟩ := ih f' hf'
        by_cases hap : a = p
        · subst hap
          have hbp : b ≠ a := by omega
          dsimp only [f'] at hfab
          simp only [↓reduceIte, hbp] at hfab
          exact ⟨b, N + 1, by omega, Nat.le_refl _, hfab.symm⟩
        · by_cases hbp : b = p
          · subst hbp
            dsimp only [f'] at hfab
            simp only [hap, ↓reduceIte] at hfab
            exact ⟨a, N + 1, by omega, Nat.le_refl _, hfab⟩
          · dsimp only [f'] at hfab
            simp only [hap, hbp, ↓reduceIte] at hfab
            exact ⟨a, b, hab, by omega, hfab⟩
    · have hfN : ∀ i, i ≤ N → f i < N := by
        intro i hi
        have h1 := hf i (by omega)
        have hne : f i ≠ N := fun heq => hex ⟨i, hi, heq⟩
        omega
      obtain ⟨p, q, hpq, hqN, hfpq⟩ := ih f hfN
      exact ⟨p, q, hpq, by omega, hfpq⟩

private def encFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, v => (if v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + 2 * encFin n (fun j => v ⟨j.1 + 1, by omega⟩)

private theorem encFin_lt (n : Nat) (v : Fin n → Bool) : encFin n v < 2 ^ n := by
  induction n with
  | zero => simp [encFin]
  | succ n ih =>
    simp only [encFin, Nat.pow_succ]
    have h := ih (fun j => v ⟨j.1 + 1, by omega⟩)
    cases v ⟨0, Nat.zero_lt_succ n⟩ <;> simp <;> omega

private theorem encFin_inj (n : Nat) (u v : Fin n → Bool) (h : encFin n u = encFin n v) : u = v := by
  induction n with
  | zero => funext j; exact Fin.elim0 j
  | succ n ih =>
    simp only [encFin] at h
    have h0 : u ⟨0, Nat.zero_lt_succ n⟩ = v ⟨0, Nat.zero_lt_succ n⟩ := by
      cases hu : u ⟨0, Nat.zero_lt_succ n⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ n⟩ <;>
        rw [hu, hv] at h <;> simp at h <;> omega
    have htail_eq : encFin n (fun j => u ⟨j.1 + 1, by omega⟩) = encFin n (fun j => v ⟨j.1 + 1, by omega⟩) := by
      rw [h0] at h; omega
    have htail := ih (fun j => u ⟨j.1 + 1, by omega⟩) (fun j => v ⟨j.1 + 1, by omega⟩) htail_eq
    funext ⟨idx, hidx⟩
    cases idx with
    | zero => exact h0
    | succ m => exact congrFun htail ⟨m, by omega⟩

private def S0 (w : Nat) (g : (Fin (w - 1) → Bool) → Bool) (a : Fin (w - 1) → Bool) :
    Fin (w - 1) → Bool :=
  fun ⟨j, _hj⟩ => if h : j + 1 < w - 1 then a ⟨j + 1, h⟩ else g a

private def iterS0 (w : Nat) (g : (Fin (w - 1) → Bool) → Bool) :
    Nat → (Fin (w - 1) → Bool) → (Fin (w - 1) → Bool)
  | 0, a => a
  | t + 1, a => S0 w g (iterS0 w g t a)

private theorem iterS0_add (w : Nat) (g : (Fin (w - 1) → Bool) → Bool) (t1 t2 : Nat)
    (a : Fin (w - 1) → Bool) :
    iterS0 w g (t1 + t2) a = iterS0 w g t2 (iterS0 w g t1 a) := by
  induction t2 with
  | zero => rfl
  | succ t2 ih =>
    have h : t1 + (t2 + 1) = (t1 + t2) + 1 := by omega
    rw [h, iterS0, ih, iterS0]

private def idxMod (L : Nat) (i : Int) : Nat :=
  ((i % (L : Int) + (L : Int)) % (L : Int)).toNat

private theorem idxMod_succ {L : Nat} (hL : 0 < L) (i : Int) :
    (idxMod L i + 1) % L = idxMod L (i + 1) := by
  dsimp only [idxMod]
  have h1 : 0 ≤ (i % (L : Int) + (L : Int)) % (L : Int) := Int.emod_nonneg _ (by omega)
  have h2 : 0 ≤ ((i + 1) % (L : Int) + (L : Int)) % (L : Int) := Int.emod_nonneg _ (by omega)
  have hmod : ((i % (L : Int) + (L : Int)) % (L : Int) + 1) % (L : Int) =
      ((i + 1) % (L : Int) + (L : Int)) % (L : Int) := by
    have hL1 : (i % (L : Int) + (L : Int)) % (L : Int) = i % (L : Int) := by
      rw [Int.add_emod_right, Int.emod_emod]
    have hL2 : ((i + 1) % (L : Int) + (L : Int)) % (L : Int) = (i + 1) % (L : Int) := by
      rw [Int.add_emod_right, Int.emod_emod]
    rw [hL1, hL2, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hcast : (((((i % (L : Int) + (L : Int)) % (L : Int)).toNat + 1) % L : Nat) : Int) =
      ((i % (L : Int) + (L : Int)) % (L : Int) + 1) % (L : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg h1]
    rfl
  rw [hmod] at hcast
  have hcast2 : ((((i + 1) % (L : Int) + (L : Int)) % (L : Int)).toNat : Int) =
      ((i + 1) % (L : Int) + (L : Int)) % (L : Int) := Int.toNat_of_nonneg h2
  omega

/-- For every `w ≥ 2`, every `k ≥ 1`, every `g` with `g(0^{w-1}) = false` and
`g(1, 0^{w-2}) = true`, and every (even non-local) `G : (Int → Bool) → (Int → Bool)`,
`¬ (∀ x, piRP w g (evol x k) = G (piRP w g x))`. -/
theorem rightPermutive_unit_pulse_one_not_factor
    (w : Nat) (hw : 2 ≤ w) (g : (Fin (w - 1) → Bool) → Bool)
    (hg0 : g (fun _ => false) = false)
    (hg1 : g (unitPulseVec w) = true)
    (k : Nat) (hk : 1 ≤ k)
    (G : (Int → Bool) → (Int → Bool)) :
    ¬ (∀ x : Int → Bool, piRP w g (evol x k) = G (piRP w g x)) := by
  have hnz_step : ∀ a : Fin (w - 1) → Bool, (∃ j, a j = true) → ∃ j, S0 w g a j = true := by
    intro a ⟨j, hj⟩
    by_cases hex : ∃ m : Fin (w - 1), 1 ≤ m.1 ∧ a m = true
    · rcases hex with ⟨m, hm1, hma⟩
      refine ⟨⟨m.1 - 1, by omega⟩, ?_⟩
      simp only [S0]
      have hlt : m.1 - 1 + 1 < w - 1 := by omega
      simp only [hlt, dite_true]
      have hfin : (⟨m.1 - 1 + 1, hlt⟩ : Fin (w - 1)) = m := Fin.ext (by dsimp only; omega)
      rw [hfin]; exact hma
    · have ha_eq : a = unitPulseVec w := by
        funext ⟨idx, hidx⟩
        dsimp only [unitPulseVec]
        cases idx with
        | zero =>
          simp only [beq_self_eq_true]
          cases h0F : a ⟨0, hidx⟩
          · exfalso
            by_cases hj_pos : 1 ≤ j.1
            · exact hex ⟨j, hj_pos, hj⟩
            · have hjeq : j = ⟨0, hidx⟩ := Fin.ext (by dsimp only; omega)
              rw [hjeq, h0F] at hj; exact Bool.false_ne_true hj
          · rfl
        | succ m =>
          have hne : (m + 1 == 0) = false := beq_false_of_ne (by omega)
          rw [hne]
          cases hval : a ⟨m + 1, hidx⟩
          · rfl
          · exact absurd ⟨⟨m + 1, hidx⟩, by dsimp only; omega, hval⟩ hex
      refine ⟨⟨w - 2, by omega⟩, ?_⟩
      simp only [S0]
      have hnot : ¬ (w - 2 + 1 < w - 1) := by omega
      simp only [hnot, dite_false, ha_eq, hg1]
  let u0 := unitPulseVec w
  have hu0_nz : ∃ j, u0 j = true := ⟨⟨0, by omega⟩, by simp [u0, unitPulseVec]⟩
  have horb_nz : ∀ t : Nat, ∃ j, iterS0 w g t u0 j = true := by
    intro t
    induction t with
    | zero => exact hu0_nz
    | succ t ih => exact hnz_step _ ih
  obtain ⟨p, q, hpq, _, hfpq⟩ :=
    pigeonhole_nat (2 ^ (w - 1)) (fun t => encFin (w - 1) (iterS0 w g t u0))
      (fun t _ => encFin_lt (w - 1) _)
  have heq_pq : iterS0 w g p u0 = iterS0 w g q u0 := encFin_inj (w - 1) _ _ hfpq
  let L := q - p
  have hL : 0 < L := by omega
  have hper_step : ∀ t : Nat, iterS0 w g (p + t + L) u0 = iterS0 w g (p + t) u0 := by
    intro t
    have h1 : p + t + L = q + t := by omega
    rw [h1, iterS0_add, iterS0_add, ← heq_pq]
  have hper_mul : ∀ m t : Nat, iterS0 w g (p + t + m * L) u0 = iterS0 w g (p + t) u0 := by
    intro m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have h1 : p + t + (m + 1) * L = p + (t + m * L) + L := by rw [Nat.succ_mul]; omega
      rw [h1, hper_step]
      have h2 : p + (t + m * L) = p + t + m * L := by omega
      rw [h2, ih]
  have hper_mod : ∀ n : Nat, iterS0 w g (p + n) u0 = iterS0 w g (p + n % L) u0 := by
    intro n
    have hdiv : p + n = p + (n % L) + (n / L) * L := by
      have h := Nat.div_add_mod n L
      rw [Nat.mul_comm] at h
      omega
    rw [hdiv, hper_mul]
  let orb (i : Int) : Fin (w - 1) → Bool := iterS0 w g (p + idxMod L i) u0
  have horb_shift : ∀ i : Int, orb (i + 1) = S0 w g (orb i) := by
    intro i
    dsimp only [orb]
    rw [← idxMod_succ hL i, ← hper_mod (idxMod L i + 1)]
    have h1 : p + (idxMod L i + 1) = (p + idxMod L i) + 1 := by omega
    rw [h1, iterS0]
  let yL (i : Int) : Bool := orb i ⟨0, by omega⟩
  have hyL_block : ∀ (d : Nat) (hd : d < w - 1) (i : Int), yL (i + (d : Int)) = orb i ⟨d, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd i; simp [yL]
    | succ d ih =>
      intro hd i
      have h1 : i + ((d + 1 : Nat) : Int) = (i + 1) + (d : Int) := by omega
      rw [h1, ih (by omega) (i + 1), horb_shift i]
      simp only [S0]
      have hlt : d + 1 < w - 1 := hd
      simp only [hlt, dite_true]
  have hyL_right : ∀ i : Int, yL (i + ((w - 1 : Nat) : Int)) = g (orb i) := by
    intro i
    have h1 : i + ((w - 1 : Nat) : Int) = (i + 1) + ((w - 2 : Nat) : Int) := by omega
    rw [h1, hyL_block (w - 2) (by omega) (i + 1), horb_shift i]
    simp only [S0]
    have hnot : ¬ (w - 2 + 1 < w - 1) := by omega
    simp only [hnot, dite_false]
  have hyL_fib : piRP w g yL = piRP w g (fun _ => false) := by
    funext i
    simp only [piRP]
    have harg : (fun j : Fin (w - 1) => yL (i + (j.1 : Int))) = orb i := by
      funext j; exact hyL_block j.1 j.2 i
    rw [harg, hyL_right i, hg0]
    cases g (orb i) <;> rfl
  obtain ⟨j0, hj0⟩ := horb_nz p
  have hyL_nz : yL (j0.1 : Int) = true := by
    have h0 : idxMod L 0 = 0 := by simp [idxMod]
    have horb0 : orb 0 = iterS0 w g p u0 := by simp [orb, h0]
    have h := hyL_block j0.1 j0.2 0
    simp only [Int.zero_add, horb0] at h
    rw [h]; exact hj0
  exact rightPermutive_no_factor_of_zero_fiber w hw g k hk yL hyL_fib (j0.1 : Int) hyL_nz G

private def diagGate : Nat → Int → (Int → Bool) → Bool
  | 0, _, _ => true
  | k' + 1, q, x => diagGate k' q x && !(evol x k' (q - 1 - (k' : Int)))

private theorem flipSite_left_diag_xor (k : Nat) (q : Int) (x : Int → Bool) :
    (xor (evol x k (q - (k : Int))) (evol (flipSite q x) k (q - (k : Int))) = diagGate k q x) ∧
    (∀ i, i < q - (k : Int) → evol (flipSite q x) k i = evol x k i) := by
  induction k with
  | zero =>
    constructor
    · simp only [evol, diagGate, flipSite]
      have h0 : q - ((0 : Nat) : Int) = q := by omega
      rw [h0]
      simp only [↓reduceIte]
      cases x q <;> rfl
    · intro i hi
      simp only [evol, flipSite]
      have hne : i ≠ q := by omega
      simp [hne]
  | succ k ih =>
    rcases ih with ⟨hxor, hleft⟩
    constructor
    · simp only [evol, rule, diagGate]
      have hm1 : q - ((k + 1 : Nat) : Int) - 1 < q - (k : Int) := by omega
      have h0 : q - ((k + 1 : Nat) : Int) < q - (k : Int) := by omega
      have hp1 : q - ((k + 1 : Nat) : Int) + 1 = q - (k : Int) := by omega
      have hmid : q - ((k + 1 : Nat) : Int) = q - 1 - (k : Int) := by omega
      rw [hleft _ hm1, hleft _ h0, hp1, hmid]
      cases ha : evol x k (q - 1 - (k : Int) - 1) <;>
      cases hb : evol x k (q - 1 - (k : Int)) <;>
      cases hc : evol x k (q - (k : Int)) <;>
      cases hd : evol (flipSite q x) k (q - (k : Int)) <;>
        rw [hc, hd] at hxor <;> simp_all
    · intro i hi
      simp only [evol, rule]
      rw [hleft (i - 1) (by omega), hleft i (by omega), hleft (i + 1) (by omega)]

private theorem diagGate_window (w : Nat) (hw : 2 ≤ w) (k : Nat) (x y : Int → Bool)
    (hag : ∀ i, (w : Int) - (k : Int) ≤ i → i ≤ (k : Int) + (w : Int) - 2 → x i = y i) :
    diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x =
    diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) y := by
  suffices h : ∀ r, r ≤ k →
      diagGate r ((k : Int) + ((w - 1 : Nat) : Int)) x =
      diagGate r ((k : Int) + ((w - 1 : Nat) : Int)) y from h k (Nat.le_refl k)
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    simp only [diagGate]
    rw [ih (by omega)]
    congr 2
    exact evol_window (fun q hq1 hq2 => hag q (by omega) (by omega))

private theorem diagGate_zeroCfg (k : Nat) (q : Int) :
    diagGate k q (fun _ => false) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [diagGate, ih, evol_const_false]

private theorem diagGate_eq_false_of_hit {k r : Nat} (hr : r < k) (q : Int) (x : Int → Bool)
    (hhit : evol x r (q - 1 - (r : Int)) = true) :
    diagGate k q x = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [diagGate]
    by_cases hreq : r = k
    · subst hreq; rw [hhit]; simp
    · rw [ih (by omega)]; simp

private theorem rightPermutive_unit_pulse_zero_not_local_factor
    (w k : Nat) (hk : 1 ≤ k) (g : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanRP w g)
    (hg0 : g (fun _ => false) = false)
    (hg1 : g (unitPulseVec w) = false)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G) :
    ¬ (∀ x : Int → Bool, piRP w g (evol x k) = G (piRP w g x)) := by
  intro hFac
  rcases hMS with ⟨hw, u, hu⟩
  by_cases hw2 : w = 2
  · subst hw2
    apply hu
    have hF : (fun j : Fin 1 => if h : j.1 = 0 then false else u ⟨j.1 - 1, by omega⟩) = (fun _ => false) := by
      funext ⟨j, hj⟩
      have hj0 : j = 0 := by omega
      subst hj0; rfl
    have hT : (fun j : Fin 1 => if h : j.1 = 0 then true else u ⟨j.1 - 1, by omega⟩) = unitPulseVec 2 := by
      funext ⟨j, hj⟩
      have hj0 : j = 0 := by omega
      subst hj0; simp [unitPulseVec]
    rw [hF, hT, hg0, hg1]
  · have hw3 : 3 ≤ w := by omega
    have hWinK : OriginLocal k G :=
      rightPermutive_window_localization w k hk g ⟨hw, u, hu⟩ r G hLoc hFac
    have hFac0 : ∀ x, piRP w g (evol x k) 0 = G (piRP w g x) 0 := fun x => congrFun (hFac x) 0
    let fk (z : Int → Bool) : Bool := xor (G (setCell z (k : Int) false) 0) (G (setCell z (k : Int) true) 0)
    have hfk_win0 : readsInterval (-(k : Int)) ((k : Int) - 1) fk := by
      intro z1 z2 hag; dsimp only [fk]
      have hs : ∀ c : Bool, G (setCell z1 (k : Int) c) 0 = G (setCell z2 (k : Int) c) 0 := fun c =>
        hWinK _ _ (fun i h1 h2 => by
          dsimp only [setCell]; by_cases hi : i = (k : Int)
          · simp [hi]
          · simp only [hi, ↓reduceIte]; exact hag i h1 (by omega))
      rw [hs false, hs true]
    have hfk_eq : ∀ x : Int → Bool, fk (piRP w g x) = diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x := by
      intro x
      let q : Int := (k : Int) + ((w - 1 : Nat) : Int)
      let x' := flipSite q x
      have hltq : ∀ j : Int, j < q → x' j = x j := fun j hj => by
        dsimp only [x', flipSite]
        have hne : j ≠ q := by omega
        simp only [hne, ↓reduceIte]
      have hpi_lt : ∀ i : Int, i < (k : Int) → piRP w g x' i = piRP w g x i := by
        intro i hi; unfold piRP
        rw [hltq _ (by omega)]
        congr 1; congr 1; funext m; exact hltq _ (by omega)
      have hpi_k : piRP w g x' (k : Int) = !(piRP w g x (k : Int)) := by
        unfold piRP
        have harg : (fun m : Fin (w - 1) => x' ((k : Int) + (m.1 : Int))) =
            (fun m : Fin (w - 1) => x ((k : Int) + (m.1 : Int))) := by
          funext m; exact hltq _ (by omega)
        rw [harg]
        have hq : x' q = !(x q) := by dsimp only [x', flipSite]; simp
        rw [hq]
        cases g (fun m => x ((k : Int) + (m.1 : Int))) <;> cases x q <;> rfl
      have hfk_val : fk (piRP w g x) = xor (G (piRP w g x) 0) (G (piRP w g x') 0) := by
        dsimp only [fk]
        cases hc : piRP w g x (k : Int)
        · have h1 : G (setCell (piRP w g x) (k : Int) false) 0 = G (piRP w g x) 0 :=
            hWinK _ _ (fun i _ _ => by
              dsimp only [setCell]
              by_cases hi : i = (k : Int)
              · subst hi; simp [hc]
              · simp only [hi, ↓reduceIte])
          have h2 : G (setCell (piRP w g x) (k : Int) true) 0 = G (piRP w g x') 0 :=
            hWinK _ _ (fun i _ h2 => by
              dsimp only [setCell]; by_cases hi : i = (k : Int)
              · subst hi; simp [hpi_k, hc]
              · simp only [hi, ↓reduceIte]; exact (hpi_lt i (by omega)).symm)
          rw [h1, h2]
        · have h1 : G (setCell (piRP w g x) (k : Int) true) 0 = G (piRP w g x) 0 :=
            hWinK _ _ (fun i _ _ => by
              dsimp only [setCell]
              by_cases hi : i = (k : Int)
              · subst hi; simp [hc]
              · simp only [hi, ↓reduceIte])
          have h2 : G (setCell (piRP w g x) (k : Int) false) 0 = G (piRP w g x') 0 :=
            hWinK _ _ (fun i _ h2 => by
              dsimp only [setCell]; by_cases hi : i = (k : Int)
              · subst hi; simp [hpi_k, hc]
              · simp only [hi, ↓reduceIte]; exact (hpi_lt i (by omega)).symm)
          rw [h1, h2, Bool.xor_comm]
      rw [hfk_val, ← hFac0 x, ← hFac0 x']
      obtain ⟨hxor, hleft⟩ := flipSite_left_diag_xor k q x
      have hqsub : q - (k : Int) = ((w - 1 : Nat) : Int) := by omega
      rw [hqsub] at hxor hleft
      unfold piRP
      have harg : (fun m : Fin (w - 1) => evol x' k (0 + (m.1 : Int))) =
          (fun m : Fin (w - 1) => evol x k (0 + (m.1 : Int))) := by
        funext m; exact hleft _ (by omega)
      rw [harg, Int.zero_add, ← hxor]
      cases g (fun m => evol x k (0 + (m.1 : Int))) <;>
      cases evol x k ((w - 1 : Nat) : Int) <;>
      cases evol x' k ((w - 1 : Nat) : Int) <;> rfl
    have hred_step : ∀ m : Int, m ≤ (k : Int) - 1 → m < (w : Int) - (k : Int) →
        readsInterval m ((k : Int) - 1) fk → readsInterval (m + 1) ((k : Int) - 1) fk := by
      intro m hm1 hm2 hWinM z1 z2 hag
      obtain ⟨x0, x1, hxgt, hpi_gt, hne_m⟩ :=
        rp_flip_left_edge w hw g u hu z1 m ((k : Int) - 1) hm1
      have hD_eq : diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x0 =
          diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x1 :=
        diagGate_window w hw k x0 x1 (fun i hi1 _ => hxgt i (by omega))
      have hfk01 : fk (piRP w g x0) = fk (piRP w g x1) := by
        rw [hfk_eq x0, hfk_eq x1, hD_eq]
      have hmatch : ∀ z : Int → Bool,
          (∀ i, m + 1 ≤ i → i ≤ (k : Int) - 1 → z i = z1 i) →
          fk z = fk (piRP w g x0) := by
        intro z hz
        by_cases hzm : z m = piRP w g x0 m
        · exact hWinM z (piRP w g x0) (fun i hi1 hi2 => by
            by_cases him : i = m
            · subst him; exact hzm
            · rw [hz i (by omega) hi2, (hpi_gt i (by omega) hi2).1])
        · have hzm1 : z m = piRP w g x1 m := by
            cases h1 : z m <;> cases h2 : piRP w g x0 m <;> cases h3 : piRP w g x1 m <;>
              simp_all
          rw [hfk01]
          exact hWinM z (piRP w g x1) (fun i hi1 hi2 => by
            by_cases him : i = m
            · subst him; exact hzm1
            · rw [hz i (by omega) hi2, (hpi_gt i (by omega) hi2).2])
      rw [hmatch z1 (fun _ _ _ => rfl), hmatch z2 (fun i hi1 hi2 => (hag i hi1 hi2).symm)]
    let M : Int := min (k : Int) ((w : Int) - (k : Int))
    have hWinM : readsInterval M ((k : Int) - 1) fk := by
      suffices h : ∀ d : Nat, -(k : Int) + (d : Int) ≤ M →
          readsInterval (-(k : Int) + (d : Int)) ((k : Int) - 1) fk by
        have hstep := h (M - -(k : Int)).toNat (by omega)
        have heq : -(k : Int) + ((M - -(k : Int)).toNat : Int) = M := by omega
        rwa [heq] at hstep
      intro d
      induction d with
      | zero => intro _; simpa using hfk_win0
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep := hred_step (-(k : Int) + (d : Int)) (by dsimp only [M] at hd; omega)
          (by dsimp only [M] at hd; omega) hprev
        have heq : -(k : Int) + (d : Int) + 1 = -(k : Int) + ((d + 1 : Nat) : Int) := by omega
        rwa [heq] at hstep
    by_cases h2k : 2 * k ≤ w
    · have hMeq : M = (k : Int) := by dsimp only [M]; omega
      rw [hMeq] at hWinM
      have hconst : fk (piRP w g (fun _ => false)) = fk (piRP w g (fun _ => true)) :=
        hWinM _ _ (fun i h1 h2 => by omega)
      rw [hfk_eq, hfk_eq, diagGate_zeroCfg] at hconst
      have hone_F : diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) (fun _ => true) = false :=
        diagGate_eq_false_of_hit (r := 0) (by omega) _ (fun _ => true) rfl
      rw [hone_F] at hconst
      exact Bool.noConfusion hconst
    · have hMeq : M = (w : Int) - (k : Int) := by dsimp only [M]; omega
      rw [hMeq] at hWinM
      let p : Int := (w : Int) - (k : Int)
      let x0 : Int → Bool := fun _ => false
      let x1 : Int → Bool := flipSite p x0
      have hpi_agree : ∀ j, p ≤ j → j ≤ (k : Int) - 1 → piRP w g x1 j = piRP w g x0 j := by
        intro j hj1 _
        unfold piRP
        have hright_F : x1 (j + ((w - 1 : Nat) : Int)) = false := by
          dsimp only [x1, x0, flipSite]; have hne : j + ((w - 1 : Nat) : Int) ≠ p := by omega
          simp only [hne, ↓reduceIte]
        rw [hright_F]
        have hx0_r : x0 (j + ((w - 1 : Nat) : Int)) = false := rfl
        rw [hx0_r]
        by_cases hjp : j = p
        · subst hjp
          have harg1 : (fun r : Fin (w - 1) => x1 (p + (r.1 : Int))) = unitPulseVec w := by
            funext ⟨r, hr⟩
            dsimp only [x1, x0, flipSite, unitPulseVec]
            cases r with
            | zero => simp
            | succ r' =>
              have hne : p + ((r' + 1 : Nat) : Int) ≠ p := by omega
              have hne0 : (r' + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hne, hne0, ↓reduceIte]
          rw [harg1, hg1]
          have harg0 : (fun r : Fin (w - 1) => x0 (p + (r.1 : Int))) = (fun _ => false) := rfl
          rw [harg0, hg0]
        · have harg1 : (fun r : Fin (w - 1) => x1 (j + (r.1 : Int))) = (fun _ => false) := by
            funext ⟨r, hr⟩
            dsimp only [x1, x0, flipSite]
            have hne : j + (r : Int) ≠ p := by omega
            simp only [hne, ↓reduceIte]
          rw [harg1]
      have hD_eq : diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x1 =
          diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x0 := by
        rw [← hfk_eq x1, ← hfk_eq x0]
        exact hWinM (piRP w g x1) (piRP w g x0) hpi_agree
      rw [diagGate_zeroCfg] at hD_eq
      have hhit : evol x1 (k - 1) (((k : Int) + ((w - 1 : Nat) : Int)) - 1 - ((k - 1 : Nat) : Int)) = true := by
        have hsite : ((k : Int) + ((w - 1 : Nat) : Int)) - 1 - ((k - 1 : Nat) : Int) = p + ((k - 1 : Nat) : Int) := by
          dsimp only [p]; omega
        rw [hsite]
        have hre : evol x1 (k - 1) (p + ((k - 1 : Nat) : Int)) = !(evol x0 (k - 1) (p + ((k - 1 : Nat) : Int))) :=
          evol_flip_leftmost (k - 1) (p + ((k - 1 : Nat) : Int))
            (fun q hq1 _ => by
              dsimp only [x1, flipSite]
              have hne : q ≠ p := by omega
              simp only [hne, ↓reduceIte])
            (by
              dsimp only [x1, flipSite]
              have heq : p + ((k - 1 : Nat) : Int) - ((k - 1 : Nat) : Int) = p := by omega
              rw [heq]; simp)
        rw [hre, evol_const_false]
        rfl
      have hD1_F : diagGate k ((k : Int) + ((w - 1 : Nat) : Int)) x1 = false :=
        diagGate_eq_false_of_hit (r := k - 1) (by omega) _ x1 hhit
      rw [hD1_F] at hD_eq
      exact Bool.false_ne_true hD_eq

/-- For every `w ≥ 2`, every lag `k ≥ 1`, every minimal-span right-permutive observation
`piRP w g`, and every local update `G` satisfying `Rule30CurtisHedlundShift.OriginLocal r G`,
`¬ (∀ x, piRP w g (evol x k) = G (piRP w g x))`. -/
theorem rightPermutive_not_local_factor
    (w k : Nat) (hk : 1 ≤ k) (g : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanRP w g)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G) :
    ¬ (∀ x : Int → Bool, piRP w g (evol x k) = G (piRP w g x)) := by
  have hnorm : ∀ (g0 : (Fin (w - 1) → Bool) → Bool) (G0 : (Int → Bool) → (Int → Bool)),
      MinimalSpanRP w g0 → g0 (fun _ => false) = false →
      OriginLocal r G0 →
      ¬ (∀ x, piRP w g0 (evol x k) = G0 (piRP w g0 x)) := by
    intro g0 G0 hMS0 hg0 hLoc0
    cases hg1 : g0 (unitPulseVec w)
    · exact rightPermutive_unit_pulse_zero_not_local_factor w k hk g0 hMS0 hg0 hg1 r G0 hLoc0
    · exact rightPermutive_unit_pulse_one_not_factor w hMS0.1 g0 hg0 hg1 k hk G0
  cases hg0 : g (fun _ => false)
  · exact hnorm g G hMS hg0 hLoc
  · intro hFac
    have ⟨hMS', hFac', hLoc'⟩ := rightPermutive_complement_equiv w k g G r
    have hg0' : (fun v => !(g v)) (fun _ => false) = false := by simp [hg0]
    exact hnorm (fun v => !(g v)) (fun z => notCfg (G (notCfg z)))
      (hMS' hMS) hg0' (hLoc' hLoc) (hFac' hFac)

end Ruliology.CellularAutomata.Rule30RightPermutiveFactors
