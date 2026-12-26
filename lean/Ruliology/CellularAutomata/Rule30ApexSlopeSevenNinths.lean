module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30LinearComplexity

/-!
# Slope-7/9 upper bound on the algebraic immunity of the Rule 30 light-cone apex

Studies the algebraic immunity of the `(2 * N + 1)`-variable Boolean light-cone apex
`F_N(r) := evol r N 0` (`Rule30Realization.evol`, which matches the single-seed center column
`cell N 0` on `Rule30Realization.seed` by `Rule30Realization.evol_seed`). Whereas
`Rule30AlgebraicDegree` proves exact algebraic normal form degree `2 * N - 1` for every `N ≥ 2`
using the same `Rule30LinearComplexity.subcubeXorSum` formalism, this module constructs explicit
literal-cube annihilators of degree at most `(7 * N) / 9 + 3` for every `N ≥ 1`, improving on
the generic `N + 1` ceiling from `N ≥ 9` (`AI(F_9) ≤ 8`) for the residue-class bound and from
`N ≥ 10` for the closed-form bound.

The dynamical step reuses `Rule30FiniteBlackRuns.nine_black` (related to the speed-2/9
alternating-crystal invasion of `Rule30MultiStrainHealing.evol_altZ_shield_and_two_ninths_invasion`)
together with `Rule30ZeroBoundaryBarriers.evol_restart`, `Rule30LightCone.evol_window`, and
`Rule30LightCone.evol_flip_leftmost`. The alternating-stripe affine collapse matches the
length-`N` / codimension-`(N + 1)` alternating-diode monochromatic subcube of
`Rule30ConeCertificates.alternating_diode_monochromatic_subcube` (`coneApex N u = xor b0 (decide (N % 2 = 1))`)
on `1 ≤ N ≤ 8` and strictly sharpens it to length `(7 * N) / 9 + slopeC (N % 9) - 1`
(codimension `(7 * N) / 9 + slopeC (N % 9)`) for all `N ≥ 9`:

1. `altStripe_apex_affine_collapse`: for every `N ≥ 1`, fixing the alternating stripe
   `AltStripeEnd1 (-N + 1) ((7 * N) / 9 + slopeC (N % 9) - 1)` immediately right of `-N`
   collapses `evol r N 0` to `xor (r (-N)) (decide (N % 2 = 1))`.
2. `rule30_apex_ai_slope_seven_ninths`: multiplying the stripe indicator by the complementary
   left-tip literal produces a nonzero cone-local annihilator (`Rule30CurtisHedlundShift.OriginLocal`)
   establishing `HasAILe N ((7 * N) / 9 + slopeC (N % 9)) (fun r => evol r N 0)` for all `N ≥ 1`,
   where `slopeC 0 = 1`, `slopeC 1..4 = 2`, and `slopeC 5..8 = 3`, hence `≤ (7 * N) / 9 + 3` for
   all `N ≥ 1` and `≤ 7 * k + 1` at `N = 9 * k` for every `k ≥ 1`.
3. `apex_ai_ge_two`: for every `N ≥ 1`, `¬ HasAILe N 1 (fun r => evol r N 0)`, and at `N = 1`,
   `HasAILe 1 2 (fun r => evol r 1 0)`, certifying non-vacuity of the degree and annihilator
   predicates for all `N ≥ 1` and sharpness of the bound at `N = 1`.

These results concern the `(2 * N + 1)`-variable Boolean map `r ↦ evol r N 0` over arbitrary
initial rows; Rule 30 Prize Problem 3 (Turing-time complexity of the single-seed center column)
remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ApexSlopeSevenNinths
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (evol_restart)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30FiniteBlackRuns (nine_black)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (OriginLocal flipSite)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell subcubeXorSum)

/-! ## Section 1: Cone ANF Degree, Algebraic Immunity, and Alternating Stripes -/

/-- A Boolean function on `Int → Bool` has ANF degree at most `d` on the light cone `[-N .. N]`
when it depends only on `[-N .. N]` (`OriginLocal N`) and every subcube XOR sum over more than
`d` distinct coordinates in `[-N .. N]` vanishes. -/
def HasDegLe (N d : Nat) (f : (Int → Bool) → Bool) : Prop :=
  OriginLocal N (fun r _ => f r) ∧
  ∀ (base : Int → Bool) (vars : List Int),
    vars.Nodup → (∀ v ∈ vars, -(N : Int) ≤ v ∧ v ≤ (N : Int)) → d < vars.length →
    subcubeXorSum base vars f = false

/-- A nonzero Boolean function `g` on `[-N .. N]` of ANF degree at most `d` annihilating `f`. -/
def IsAnnihilator (N d : Nat) (f g : (Int → Bool) → Bool) : Prop :=
  HasDegLe N d g ∧ (∃ r : Int → Bool, g r = true) ∧ ∀ r : Int → Bool, (f r && g r) = false

/-- Cryptographic algebraic immunity upper bound `AI(f) ≤ d` on the `(2 * N + 1)`-cell cone:
either `f` or `!f` admits a nonzero annihilator of ANF degree at most `d` on `[-N .. N]`. -/
def HasAILe (N d : Nat) (f : (Int → Bool) → Bool) : Prop :=
  ∃ g : (Int → Bool) → Bool, IsAnnihilator N d f g ∨ IsAnnihilator N d (fun r => !(f r)) g

/-- Alternating `(01)`-stripe of length `L` on `[start .. start + L - 1]`; for `L ≥ 1`, it ends
in `true` at `start + L - 1` (vacuously `True` at `L = 0`). -/
def AltStripeEnd1 (start : Int) (L : Nat) (r : Int → Bool) : Prop :=
  ∀ j : Nat, j < L → r (start + (j : Int)) = decide ((L - 1 - j) % 2 = 0)

/-- Residue-class additive offset `C_r` for `r = N % 9`:
`1` at `r = 0`, `2` for `1 ≤ r ≤ 4`, and `3` for `r ≥ 5`. -/
def slopeC (r : Nat) : Nat :=
  if r = 0 then 1 else if r ≤ 4 then 2 else 3

/-! ## Section 2: Private Subcube XOR Sum and Degree Algebra -/

private def coneDeriv (v : Int) (f : (Int → Bool) → Bool) (r : Int → Bool) : Bool :=
  xor (f r) (f (flipSite v r))

private theorem ai_flipSite_invol (v : Int) (r : Int → Bool) :
    flipSite v (flipSite v r) = r := by
  funext i; unfold flipSite; by_cases h : i = v <;> simp [h]

private theorem ai_flipSite_comm (u v : Int) (r : Int → Bool) :
    flipSite v (flipSite u r) = flipSite u (flipSite v r) := by
  funext i; unfold flipSite
  by_cases h1 : i = u
  · by_cases h2 : i = v
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
  · by_cases h2 : i = v
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem ai_setCell_self (base : Int → Bool) (v : Int) :
    setCell base v (base v) = base := by
  funext i; unfold setCell; by_cases h : i = v <;> simp [h]

private theorem ai_setCell_not_self (base : Int → Bool) (v : Int) :
    setCell base v (!(base v)) = flipSite v base := by
  funext i; unfold setCell flipSite; by_cases h : i = v <;> simp [h]

private theorem ai_subcubeXorSum_cons_flip (base : Int → Bool) (v : Int) (vs : List Int)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum base (v :: vs) f =
      xor (subcubeXorSum base vs f) (subcubeXorSum (flipSite v base) vs f) := by
  change xor (subcubeXorSum (setCell base v false) vs f)
             (subcubeXorSum (setCell base v true) vs f) = _
  cases hbv : base v
  · have h0 : setCell base v false = base := by rw [← hbv]; exact ai_setCell_self base v
    have h1 : setCell base v true = flipSite v base := by
      have : true = !(base v) := by simp [hbv]
      rw [this]; exact ai_setCell_not_self base v
    rw [h0, h1]
  · have h1 : setCell base v true = base := by rw [← hbv]; exact ai_setCell_self base v
    have h0 : setCell base v false = flipSite v base := by
      have : false = !(base v) := by simp [hbv]
      rw [this]; exact ai_setCell_not_self base v
    rw [h0, h1, Bool.xor_comm]

private theorem ai_subcubeXorSum_congr (base : Int → Bool) (vars : List Int)
    (f g : (Int → Bool) → Bool) (h : ∀ r, f r = g r) :
    subcubeXorSum base vars f = subcubeXorSum base vars g := by
  induction vars generalizing base with
  | nil => exact h base
  | cons v vs ih => simp only [ai_subcubeXorSum_cons_flip, ih]

private theorem ai_subcubeXorSum_xor (base : Int → Bool) (vars : List Int)
    (f g : (Int → Bool) → Bool) :
    subcubeXorSum base vars (fun r => xor (f r) (g r)) =
      xor (subcubeXorSum base vars f) (subcubeXorSum base vars g) := by
  induction vars generalizing base with
  | nil => rfl
  | cons v vs ih =>
    simp only [ai_subcubeXorSum_cons_flip, ih]
    cases subcubeXorSum base vs f <;> cases subcubeXorSum base vs g <;>
    cases subcubeXorSum (flipSite v base) vs f <;> cases subcubeXorSum (flipSite v base) vs g <;> rfl

private theorem ai_subcubeXorSum_false (base : Int → Bool) (vars : List Int) :
    subcubeXorSum base vars (fun _ => false) = false := by
  induction vars generalizing base with
  | nil => rfl
  | cons w ws ih => simp only [ai_subcubeXorSum_cons_flip, ih]; rfl

private theorem ai_subcubeXorSum_const (base : Int → Bool) (vars : List Int) (c : Bool)
    (h : 0 < vars.length) : subcubeXorSum base vars (fun _ => c) = false := by
  cases vars with
  | nil => simp at h
  | cons v vs =>
    clear h
    have h1 : ∀ b1 b2 : Int → Bool,
        subcubeXorSum b1 vs (fun _ => c) = subcubeXorSum b2 vs (fun _ => c) := by
      induction vs with
      | nil => intro _ _; rfl
      | cons w ws ih =>
        intro b1 b2
        simp only [ai_subcubeXorSum_cons_flip, ih b1 b2, ih (flipSite w b1) (flipSite w b2)]
    simp only [ai_subcubeXorSum_cons_flip, h1 (flipSite v base) base]
    cases subcubeXorSum base vs (fun _ => c) <;> rfl

private theorem ai_subcubeXorSum_flip (base : Int → Bool) (v : Int) (vs : List Int)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum (flipSite v base) vs f = subcubeXorSum base vs (fun r => f (flipSite v r)) := by
  induction vs generalizing base with
  | nil => rfl
  | cons w ws ih => simp only [ai_subcubeXorSum_cons_flip, ih, ai_flipSite_comm v w base]

private theorem ai_subcubeXorSum_deriv (base : Int → Bool) (v : Int) (vs : List Int)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum base (v :: vs) f = subcubeXorSum base vs (coneDeriv v f) := by
  rw [ai_subcubeXorSum_cons_flip, ai_subcubeXorSum_flip, ← ai_subcubeXorSum_xor]; rfl

private theorem ai_subcubeXorSum_swap (base : Int → Bool) (u v : Int) (vs : List Int)
    (f : (Int → Bool) → Bool) :
    subcubeXorSum base (u :: v :: vs) f = subcubeXorSum base (v :: u :: vs) f := by
  simp only [ai_subcubeXorSum_cons_flip, ai_flipSite_comm u v base]
  cases subcubeXorSum base vs f <;> cases subcubeXorSum (flipSite v base) vs f <;>
  cases subcubeXorSum (flipSite u base) vs f <;>
  cases subcubeXorSum (flipSite u (flipSite v base)) vs f <;> rfl

private theorem ai_subcubeXorSum_mem_pull (v : Int) (vars : List Int)
    (hnd : vars.Nodup) (hmem : v ∈ vars) (f : (Int → Bool) → Bool) :
    ∃ rest : List Int, rest.Nodup ∧ vars.length = rest.length + 1 ∧
      (∀ w ∈ rest, w ∈ vars ∧ w ≠ v) ∧
      ∀ base : Int → Bool, subcubeXorSum base vars f = subcubeXorSum base (v :: rest) f := by
  induction vars with
  | nil => cases hmem
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    by_cases huv : u = v
    · subst huv
      refine ⟨us, hnd.2, rfl, fun w hw => ⟨List.mem_cons_of_mem u hw, fun heq => hnd.1 (heq ▸ hw)⟩, fun _ => rfl⟩
    · have hmem' : v ∈ us := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact False.elim (huv rfl)
        · exact h
      obtain ⟨rest, hrest_nd, hlen, hsub, hsum⟩ := ih hnd.2 hmem'
      refine ⟨u :: rest, List.nodup_cons.mpr ⟨fun hu => hnd.1 (hsub u hu).1, hrest_nd⟩,
        by simp [hlen], fun w hw => ?_, fun base => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | h
        · exact ⟨List.mem_cons_self .., huv⟩
        · exact ⟨List.mem_cons_of_mem u (hsub w h).1, (hsub w h).2⟩
      · rw [ai_subcubeXorSum_cons_flip, hsum base, hsum (flipSite u base),
            ← ai_subcubeXorSum_cons_flip, ai_subcubeXorSum_swap base u v rest f]

private theorem ai_subcubeXorSum_indep (base : Int → Bool) (v : Int) (vs : List Int)
    (f : (Int → Bool) → Bool) (hind : ∀ r, f (flipSite v r) = f r) :
    subcubeXorSum base (v :: vs) f = false := by
  rw [ai_subcubeXorSum_deriv]
  have hz : ∀ r, coneDeriv v f r = false := fun r => by
    unfold coneDeriv; rw [hind r]; cases f r <;> rfl
  rw [ai_subcubeXorSum_congr base vs _ _ hz]
  exact ai_subcubeXorSum_false base vs

private theorem ai_hasDegLe_mono {N d1 d2 : Nat} {f : (Int → Bool) → Bool}
    (h12 : d1 ≤ d2) (hf : HasDegLe N d1 f) : HasDegLe N d2 f :=
  ⟨hf.1, fun base vars hnd hin hlen => hf.2 base vars hnd hin (by omega)⟩

private theorem ai_hasDegLe_const (N : Nat) (c : Bool) : HasDegLe N 0 (fun _ => c) :=
  ⟨fun _ _ _ => rfl, fun base vars _ _ hlen => ai_subcubeXorSum_const base vars c hlen⟩

private theorem ai_hasDegLe_xor {N d : Nat} {f g : (Int → Bool) → Bool}
    (hf : HasDegLe N d f) (hg : HasDegLe N d g) : HasDegLe N d (fun r => xor (f r) (g r)) :=
  ⟨fun r1 r2 h => by
     have h1 : f r1 = f r2 := hf.1 r1 r2 h
     have h2 : g r1 = g r2 := hg.1 r1 r2 h
     dsimp only; rw [h1, h2],
   fun base vars hnd hin hlen => by
     rw [ai_subcubeXorSum_xor, hf.2 base vars hnd hin hlen, hg.2 base vars hnd hin hlen]; rfl⟩

private theorem ai_hasDegLe_flip {N d : Nat} (v : Int) {f : (Int → Bool) → Bool}
    (hf : HasDegLe N d f) : HasDegLe N d (fun r => f (flipSite v r)) := by
  refine ⟨fun r1 r2 h => hf.1 _ _ (fun i h1 h2 => by unfold flipSite; rw [h i h1 h2]),
    fun base vars hnd hin hlen => ?_⟩
  rw [← ai_subcubeXorSum_flip]; exact hf.2 (flipSite v base) vars hnd hin hlen

private theorem ai_hasDegLe_deriv {N d : Nat} (v : Int) (hv : -(N : Int) ≤ v ∧ v ≤ (N : Int))
    {f : (Int → Bool) → Bool} (hf : HasDegLe N (d + 1) f) : HasDegLe N d (coneDeriv v f) := by
  refine ⟨fun r1 r2 h => by
    have h1 : f r1 = f r2 := hf.1 r1 r2 h
    have h2 : f (flipSite v r1) = f (flipSite v r2) := (ai_hasDegLe_flip v hf).1 r1 r2 h
    dsimp only [coneDeriv]; rw [h1, h2],
    fun base vars hnd hin hlen => ?_⟩
  by_cases hmem : v ∈ vars
  · obtain ⟨rest, _, _, _, hpull⟩ := ai_subcubeXorSum_mem_pull v vars hnd hmem (coneDeriv v f)
    rw [hpull base]
    apply ai_subcubeXorSum_indep
    intro r; unfold coneDeriv; rw [ai_flipSite_invol]; cases f r <;> cases f (flipSite v r) <;> rfl
  · rw [← ai_subcubeXorSum_deriv]
    exact hf.2 base (v :: vars) (List.nodup_cons.mpr ⟨hmem, hnd⟩)
      (fun w hw => by rcases List.mem_cons.mp hw with rfl | h; exact hv; exact hin w h)
      (by simp; omega)

private theorem ai_hasDegLe_zero_const {N : Nat} {f : (Int → Bool) → Bool} (hf : HasDegLe N 0 f) :
    ∀ r1 r2 : Int → Bool, f r1 = f r2 := by
  have hflip : ∀ (r : Int → Bool) (v : Int), -(N : Int) ≤ v ∧ v ≤ (N : Int) →
      f (flipSite v r) = f r := by
    intro r v hv
    have h0 := hf.2 r [v] (by simp) (fun w hw => by simp at hw; subst hw; exact hv) (by simp)
    rw [ai_subcubeXorSum_cons_flip] at h0
    simp only [subcubeXorSum] at h0
    cases h1 : f r <;> cases h2 : f (flipSite v r) <;> simp [h1, h2] at h0 ⊢
  have hstep : ∀ (k : Nat) (r1 r2 : Int → Bool),
      (∀ i : Int, -(N : Int) + (k : Int) ≤ i → i ≤ (N : Int) → r1 i = r2 i) → f r1 = f r2 := by
    intro k; induction k with
    | zero => intro r1 r2 h; exact hf.1 r1 r2 (fun i h1 h2 => h i (by omega) h2)
    | succ k ih =>
      intro r1 r2 h
      let v : Int := -(N : Int) + (k : Int)
      by_cases hle : v ≤ (N : Int)
      · by_cases heq : r1 v = r2 v
        · exact ih r1 r2 (fun i h1 h2 => if hi : i = v then by subst hi; exact heq else h i (by omega) h2)
        · rw [← hflip r1 v ⟨by omega, hle⟩]
          apply ih (flipSite v r1) r2; intro i h1 h2; unfold flipSite
          by_cases hi : i = v
          · subst hi; simp; cases h1v : r1 v <;> cases h2v : r2 v <;> simp [h1v, h2v] at heq ⊢
          · simp [hi]; exact h i (by omega) h2
      · exact ih r1 r2 (fun i h1 h2 => h i (by omega) h2)
  intro r1 r2; exact hstep (2 * N + 1) r1 r2 (fun i h1 h2 => by omega)

private theorem ai_hasDegLe_mul {N d1 d2 : Nat} {f g : (Int → Bool) → Bool}
    (hf : HasDegLe N d1 f) (hg : HasDegLe N d2 g) :
    HasDegLe N (d1 + d2) (fun r => f r && g r) := by
  have hcone : OriginLocal N (fun r _ => f r && g r) :=
    fun r1 r2 h => by
      have h1 : f r1 = f r2 := hf.1 r1 r2 h
      have h2 : g r1 = g r2 := hg.1 r1 r2 h
      dsimp only; rw [h1, h2]
  refine ⟨hcone, ?_⟩
  have hmain : ∀ (s : Nat) (d1 d2 : Nat) (f g : (Int → Bool) → Bool),
      d1 + d2 = s → HasDegLe N d1 f → HasDegLe N d2 g →
      ∀ (base : Int → Bool) (vars : List Int),
        vars.Nodup → (∀ v ∈ vars, -(N : Int) ≤ v ∧ v ≤ (N : Int)) → s < vars.length →
        subcubeXorSum base vars (fun r => f r && g r) = false := by
    intro s; induction s with
    | zero =>
      intro d1 d2 f g hs hf hg base vars _ _ hlen
      have hd1 : d1 = 0 := by omega
      have hd2 : d2 = 0 := by omega
      subst hd1; subst hd2
      have hconst : ∀ r, (f r && g r) = (f base && g base) :=
        fun r => by rw [ai_hasDegLe_zero_const hf r base, ai_hasDegLe_zero_const hg r base]
      rw [ai_subcubeXorSum_congr base vars _ _ hconst]
      exact ai_subcubeXorSum_const base vars (f base && g base) hlen
    | succ s ih =>
      intro d1 d2 f g hs hf hg base vars hnd hin hlen
      cases vars with
      | nil => simp at hlen
      | cons v vs =>
        rw [List.nodup_cons] at hnd
        have hv : -(N : Int) ≤ v ∧ v ≤ (N : Int) := hin v (List.mem_cons_self ..)
        have hvs : ∀ w ∈ vs, -(N : Int) ≤ w ∧ w ≤ (N : Int) :=
          fun w hw => hin w (List.mem_cons_of_mem v hw)
        rw [ai_subcubeXorSum_deriv]
        have hleib : ∀ r, coneDeriv v (fun r => f r && g r) r =
            xor (coneDeriv v f r && g r) (f (flipSite v r) && coneDeriv v g r) := by
          intro r; unfold coneDeriv; dsimp only
          cases f r <;> cases g r <;> cases f (flipSite v r) <;> cases g (flipSite v r) <;> rfl
        rw [ai_subcubeXorSum_congr base vs _ _ hleib, ai_subcubeXorSum_xor]
        have ht1 : subcubeXorSum base vs (fun r => coneDeriv v f r && g r) = false := by
          cases d1 with
          | zero =>
            have h0 : ∀ r, (coneDeriv v f r && g r) = false := fun r => by
              unfold coneDeriv; rw [ai_hasDegLe_zero_const hf (flipSite v r) r]; cases f r <;> rfl
            rw [ai_subcubeXorSum_congr base vs _ _ h0]; exact ai_subcubeXorSum_false base vs
          | succ d1' =>
            exact ih d1' d2 (coneDeriv v f) g (by omega) (ai_hasDegLe_deriv v hv hf) hg base vs hnd.2 hvs
              (by simp at hlen; omega)
        have ht2 : subcubeXorSum base vs (fun r => f (flipSite v r) && coneDeriv v g r) = false := by
          cases d2 with
          | zero =>
            have h0 : ∀ r, (f (flipSite v r) && coneDeriv v g r) = false := fun r => by
              unfold coneDeriv; rw [ai_hasDegLe_zero_const hg (flipSite v r) r]; cases g r <;> simp
            rw [ai_subcubeXorSum_congr base vs _ _ h0]; exact ai_subcubeXorSum_false base vs
          | succ d2' =>
            exact ih d1 d2' (fun r => f (flipSite v r)) (coneDeriv v g) (by omega)
              (ai_hasDegLe_flip v hf) (ai_hasDegLe_deriv v hv hg) base vs hnd.2 hvs
              (by simp at hlen; omega)
        rw [ht1, ht2]; rfl
  exact hmain (d1 + d2) d1 d2 f g rfl hf hg

private theorem ai_hasDegLe_coord (N : Nat) (j : Int) (hj : -(N : Int) ≤ j ∧ j ≤ (N : Int)) :
    HasDegLe N 1 (fun r : Int → Bool => r j) := by
  refine ⟨fun r1 r2 h => h j hj.1 hj.2, fun base vars hnd _ hlen => ?_⟩
  cases vars with
  | nil => simp at hlen
  | cons v vs =>
    cases vs with
    | nil => simp at hlen
    | cons w ws =>
      rw [List.nodup_cons] at hnd
      have hne : v ≠ w := fun heq => hnd.1 (heq ▸ List.mem_cons_self ..)
      by_cases hv : v = j
      · subst hv
        rw [ai_subcubeXorSum_swap]
        apply ai_subcubeXorSum_indep
        intro r; unfold flipSite; simp only [show v ≠ w from hne, ↓reduceIte]
      · apply ai_subcubeXorSum_indep
        intro r; unfold flipSite; simp only [show j ≠ v from fun h => hv h.symm, ↓reduceIte]

private theorem ai_hasDegLe_literal (N : Nat) (j : Int) (c : Bool)
    (hj : -(N : Int) ≤ j ∧ j ≤ (N : Int)) :
    HasDegLe N 1 (fun r : Int → Bool => xor (r j) (!c)) :=
  ai_hasDegLe_xor (ai_hasDegLe_coord N j hj) (ai_hasDegLe_mono (by omega) (ai_hasDegLe_const N (!c)))

/-! ## Section 3: Alternating-Stripe Compression via `Rule30FiniteBlackRuns.nine_black` -/

private theorem stripe_stationarity (c : Bool) : rule (!c) c (!c) = c := by
  cases c <;> rfl

private theorem stripe_left_tip_transport (a c : Bool) : rule a c (!c) = !a := by
  cases a <;> cases c <;> rfl

private theorem stripe_right_shrink_one (r1 : Bool) : rule false true r1 = true := by
  cases r1 <;> rfl

private theorem altStripe_one_step (start : Int) (L : Nat) (hL : 2 ≤ L) (r : Int → Bool)
    (hs : AltStripeEnd1 start L r) :
    evol r 1 start = !(r (start - 1)) ∧ AltStripeEnd1 (start + 1) (L - 1) (evol r 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [evol]
    have h0 := hs 0 (by omega)
    have h1 := hs 1 (by omega)
    rw [show start + ((0 : Nat) : Int) = start by omega] at h0
    rw [show start + ((1 : Nat) : Int) = start + 1 by omega] at h1
    rw [h0, h1]
    have hne : decide ((L - 1 - 1) % 2 = 0) = !(decide ((L - 1 - 0) % 2 = 0)) := by
      by_cases hp : (L - 1) % 2 = 0
      · simp [hp, show (L - 1 - 1) % 2 = 1 by omega]
      · simp [show (L - 1) % 2 = 1 by omega, show (L - 1 - 1) % 2 = 0 by omega]
    rw [hne, stripe_left_tip_transport]
  · simp only [evol]
    by_cases hlast : j = L - 2
    · subst hlast
      have hm1 := hs (L - 2) (by omega)
      have h0 := hs (L - 1) (by omega)
      rw [show start + 1 + ((L - 2 : Nat) : Int) - 1 = start + ((L - 2 : Nat) : Int) by omega,
          show start + 1 + ((L - 2 : Nat) : Int) = start + ((L - 1 : Nat) : Int) by omega,
          hm1, h0]
      simp only [show L - 1 - (L - 2) = 1 by omega, show L - 1 - (L - 1) = 0 by omega,
                 show L - 1 - 1 - (L - 2) = 0 by omega]
      exact stripe_right_shrink_one _
    · have hm1 := hs j (by omega)
      have h0 := hs (j + 1) (by omega)
      have hp1 := hs (j + 2) (by omega)
      rw [show start + 1 + (j : Int) - 1 = start + (j : Int) by omega,
          show start + 1 + (j : Int) + 1 = start + ((j + 2 : Nat) : Int) by omega,
          show start + 1 + (j : Int) = start + ((j + 1 : Nat) : Int) by omega,
          hm1, h0, hp1]
      have hpar : decide ((L - 1 - (j + 1)) % 2 = 0) = decide ((L - 1 - 1 - j) % 2 = 0) := by
        rw [show L - 1 - (j + 1) = L - 1 - 1 - j by omega]
      have hne1 : decide ((L - 1 - j) % 2 = 0) = !(decide ((L - 1 - (j + 1)) % 2 = 0)) := by
        by_cases hp : (L - 1 - (j + 1)) % 2 = 0
        · simp [hp, show (L - 1 - j) % 2 = 1 by omega]
        · simp [show (L - 1 - (j + 1)) % 2 = 1 by omega, show (L - 1 - j) % 2 = 0 by omega]
      have hne2 : decide ((L - 1 - (j + 2)) % 2 = 0) = !(decide ((L - 1 - (j + 1)) % 2 = 0)) := by
        by_cases hp : (L - 1 - (j + 1)) % 2 = 0
        · simp [hp, show (L - 1 - (j + 2)) % 2 = 1 by omega]
        · simp [show (L - 1 - (j + 1)) % 2 = 1 by omega, show (L - 1 - (j + 2)) % 2 = 0 by omega]
      rw [hne1, hne2, stripe_stationarity, hpar]

private theorem stripe_terminal_full (r_rem : Nat) (r : Int → Bool)
    (hs : AltStripeEnd1 (-(r_rem : Int) + 1) r_rem r) :
    evol r r_rem 0 = xor (r (-(r_rem : Int))) (decide (r_rem % 2 = 1)) := by
  induction r_rem generalizing r with
  | zero => simp [evol]
  | succ r_rem ih =>
    cases r_rem with
    | zero =>
      simp only [evol]
      have h0 := hs 0 (by omega)
      simp only [show -((1 : Nat) : Int) + 1 + ((0 : Nat) : Int) = 0 by omega] at h0
      rw [show (0 : Int) - 1 = -((1 : Nat) : Int) by omega, h0]
      cases r (-((1 : Nat) : Int)) <;> cases r ((0 : Int) + 1) <;> rfl
    | succ r' =>
      have h1 := altStripe_one_step (-((r' + 2 : Nat) : Int) + 1) (r' + 2) (by omega) r hs
      have hst : -((r' + 2 : Nat) : Int) + 1 + 1 = -((r' + 1 : Nat) : Int) + 1 := by omega
      have h12 : AltStripeEnd1 (-((r' + 1 : Nat) : Int) + 1) (r' + 1) (evol r 1) := by
        have := h1.2; rw [hst] at this; exact this
      have hih := ih (evol r 1) h12
      have hap : evol r (r' + 2) 0 = evol (evol r 1) (r' + 1) 0 := by
        rw [show r' + 2 = 1 + (r' + 1) by omega]; exact (evol_restart r 1 (r' + 1) 0).symm
      rw [hap, hih]
      have htip : evol r 1 (-((r' + 1 : Nat) : Int)) = !(r (-((r' + 2 : Nat) : Int))) := by
        have h1' := h1.1
        rw [show -((r' + 2 : Nat) : Int) + 1 = -((r' + 1 : Nat) : Int) by omega,
            show -((r' + 1 : Nat) : Int) - 1 = -((r' + 2 : Nat) : Int) by omega] at h1'
        exact h1'
      rw [htip]
      by_cases hp : (r' + 1) % 2 = 0
      · simp [hp, show (r' + 2) % 2 = 1 by omega]; cases r (-((r' + 2 : Nat) : Int)) <;> rfl
      · simp [show (r' + 1) % 2 = 1 by omega, show (r' + 2) % 2 = 0 by omega]
        cases r (-((r' + 2 : Nat) : Int)) <;> rfl

private theorem altStripe_nine_step (start : Int) (L : Nat) (hL : 10 ≤ L) (r : Int → Bool)
    (hs : AltStripeEnd1 start L r) :
    evol r 9 (start + 8) = !(r (start - 1)) ∧ AltStripeEnd1 (start + 9) (L - 7) (evol r 9) := by
  have hsteps : ∀ t : Nat, t ≤ 9 →
      evol r t (start - 1 + (t : Int)) = xor (r (start - 1)) (decide (t % 2 = 1)) ∧
      AltStripeEnd1 (start + (t : Int)) (L - t) (evol r t) := by
    intro t; induction t with
    | zero => intro _; simpa [evol] using hs
    | succ t ih =>
      intro ht
      obtain ⟨ihtip, ihs⟩ := ih (by omega)
      have h1 := altStripe_one_step (start + (t : Int)) (L - t) (by omega) (evol r t) ihs
      have hev1 : evol r (t + 1) = evol (evol r t) 1 :=
        funext (fun i => (evol_restart r t 1 i).symm)
      rw [hev1]
      refine ⟨?_, ?_⟩
      · have htip := h1.1
        rw [show start - 1 + ((t + 1 : Nat) : Int) = start + (t : Int) by omega, htip,
            show start + (t : Int) - 1 = start - 1 + (t : Int) by omega, ihtip]
        by_cases hp : t % 2 = 0
        · simp [hp, show (t + 1) % 2 = 1 by omega]
        · simp [show t % 2 = 1 by omega, show (t + 1) % 2 = 0 by omega]
      · have h2 := h1.2
        rw [show start + (t : Int) + 1 = start + ((t + 1 : Nat) : Int) by omega,
            show L - t - 1 = L - (t + 1) by omega] at h2
        exact h2
  obtain ⟨htip9, hs9⟩ := hsteps 9 (Nat.le_refl 9)
  have htip : evol r 9 (start + 8) = !(r (start - 1)) := by
    rw [show start - 1 + ((9 : Nat) : Int) = start + 8 by omega] at htip9
    simpa using htip9
  let R : Int := start + (L : Int) - 1
  have hcolR : ∀ s : Nat, s < 9 → evol r (0 + s) R = true := by
    intro s hs9lt
    have hst := (hsteps s (by omega)).2 (L - s - 1) (by omega)
    rw [show start + (s : Int) + ((L - s - 1 : Nat) : Int) = R by dsimp only [R]; omega,
        show L - s - 1 - (L - s - 1) = 0 by omega] at hst
    simpa using hst
  have hinv := nine_black r 0 R hcolR
  refine ⟨htip, fun j hj => ?_⟩
  by_cases hj_int : j < L - 9
  · have h := hs9 j hj_int
    rw [show start + 9 + (j : Int) = start + ((9 : Nat) : Int) + (j : Int) by omega, h]
    by_cases hp : (L - 9 - 1 - j) % 2 = 0
    · simp [hp, show (L - 7 - 1 - j) % 2 = 0 by omega]
    · simp [show (L - 9 - 1 - j) % 2 = 1 by omega, show (L - 7 - 1 - j) % 2 = 1 by omega]
  · by_cases hj1 : j = L - 9
    · subst hj1
      rw [show start + 9 + ((L - 9 : Nat) : Int) = R + 1 by dsimp only [R]; omega]
      simpa [show (L - 7 - 1 - (L - 9)) % 2 = 1 by omega] using hinv.1
    · have hj2 : j = L - 8 := by omega
      subst hj2
      rw [show start + 9 + ((L - 8 : Nat) : Int) = R + 2 by dsimp only [R]; omega]
      simpa [show (L - 7 - 1 - (L - 8)) % 2 = 0 by omega] using hinv.2

private theorem stripe_terminal_r9_r10_r11 :
    (∀ r : Int → Bool, AltStripeEnd1 (-8) 7 r → evol r 9 0 = !(r (-9))) ∧
    (∀ r : Int → Bool, AltStripeEnd1 (-9) 8 r → evol r 10 0 = r (-10)) ∧
    (∀ r : Int → Bool, AltStripeEnd1 (-10) 9 r → evol r 11 0 = !(r (-11))) := by
  have hr9 : ∀ r : Int → Bool, AltStripeEnd1 (-8) 7 r → evol r 9 0 = !(r (-9)) := by
    have hr9_false : ∀ r : Int → Bool, r (-9) = false → AltStripeEnd1 (-8) 7 r →
        evol r 9 0 = true := by
      intro r hr9f hs
      let r' : Int → Bool := fun i => if i = -11 then false else if i = -10 then true else r i
      have hwin : evol r' 9 0 = evol r 9 0 :=
        evol_window (fun q h1 h2 => by dsimp only [r']; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      have hs10 : AltStripeEnd1 (-11) 10 r' := by
        intro j hj
        dsimp only [r']
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hj1 : j = 1
          · subst hj1; simp
          · by_cases hj2 : j = 2
            · subst hj2; simp [hr9f]
            · have hne11 : (-11 : Int) + (j : Int) ≠ -11 := by omega
              have hne10 : (-11 : Int) + (j : Int) ≠ -10 := by omega
              rw [ite_eq_right hne11, ite_eq_right hne10]
              have hst := hs (j - 3) (by omega)
              rw [show (-8 : Int) + ((j - 3 : Nat) : Int) = -11 + (j : Int) by omega] at hst
              rw [hst]
              rw [show 7 - 1 - (j - 3) = 10 - 1 - j by omega]
      have hstep9 := (altStripe_nine_step (-11) 10 (by omega) r' hs10).2 2 (by omega)
      rw [show (-11 : Int) + 9 + ((2 : Nat) : Int) = 0 by omega] at hstep9
      rw [← hwin]
      simpa using hstep9
    intro r hs
    cases h9 : r (-9)
    · exact hr9_false r h9 hs
    · have hfl : evol (flipSite (-9) r) 9 0 = !(evol r 9 0) :=
        evol_flip_leftmost 9 0
          (fun q h1 _ => by unfold flipSite; rw [ite_eq_right (by omega)])
          (by unfold flipSite; simp)
      have hst' : AltStripeEnd1 (-8) 7 (flipSite (-9) r) := fun j hj => by
        unfold flipSite
        have hne : (-8 : Int) + (j : Int) ≠ -9 := by omega
        simp only [hne, ↓reduceIte]; exact hs j hj
      have hrf : flipSite (-9) r (-9) = false := by unfold flipSite; simp [h9]
      have ht := hr9_false (flipSite (-9) r) hrf hst'
      rw [hfl] at ht
      cases hv : evol r 9 0 <;> simp [hv] at ht ⊢
  have hr10 : ∀ r : Int → Bool, AltStripeEnd1 (-9) 8 r → evol r 10 0 = r (-10) := by
    intro r hs
    have h1 := altStripe_one_step (-9) 8 (by omega) r hs
    have hap : evol r 10 0 = evol (evol r 1) 9 0 := (evol_restart r 1 9 0).symm
    rw [hap, hr9 (evol r 1) (by simpa using h1.2)]
    have htip : evol r 1 (-9) = !(r (-10)) := by simpa using h1.1
    rw [htip]; cases r (-10) <;> rfl
  have hr11 : ∀ r : Int → Bool, AltStripeEnd1 (-10) 9 r → evol r 11 0 = !(r (-11)) := by
    intro r hs
    have h1 := altStripe_one_step (-10) 9 (by omega) r hs
    have hap : evol r 11 0 = evol (evol r 1) 10 0 := (evol_restart r 1 10 0).symm
    rw [hap, hr10 (evol r 1) (by simpa using h1.2)]
    simpa using h1.1
  exact ⟨hr9, hr10, hr11⟩

private theorem altStripe_k_cycles (k r_rem L_end : Nat) (hLend : 3 ≤ L_end) (r : Int → Bool)
    (hs : AltStripeEnd1 (-((9 * k + r_rem : Nat) : Int) + 1) (7 * k + L_end) r) :
    evol r (9 * k) (-(r_rem : Int)) = xor (r (-((9 * k + r_rem : Nat) : Int))) (decide (k % 2 = 1)) ∧
    AltStripeEnd1 (-(r_rem : Int) + 1) L_end (evol r (9 * k)) := by
  induction k generalizing r with
  | zero => simpa [evol] using hs
  | succ k ih =>
    have h9 := altStripe_nine_step (-((9 * (k + 1) + r_rem : Nat) : Int) + 1)
      (7 * (k + 1) + L_end) (by omega) r hs
    have hs' : AltStripeEnd1 (-((9 * k + r_rem : Nat) : Int) + 1) (7 * k + L_end) (evol r 9) := by
      have h1 := h9.2
      rw [show -((9 * (k + 1) + r_rem : Nat) : Int) + 1 + 9 =
            -((9 * k + r_rem : Nat) : Int) + 1 by omega,
          show 7 * (k + 1) + L_end - 7 = 7 * k + L_end by omega] at h1
      exact h1
    obtain ⟨ihtip, ihs⟩ := ih (evol r 9) hs'
    have hev : evol r (9 * (k + 1)) = evol (evol r 9) (9 * k) :=
      funext (fun i => by rw [show 9 * (k + 1) = 9 + 9 * k by omega]; exact (evol_restart r 9 (9 * k) i).symm)
    rw [hev]
    refine ⟨?_, ihs⟩
    rw [ihtip]
    have htip9 := h9.1
    rw [show -((9 * (k + 1) + r_rem : Nat) : Int) + 1 + 8 = -((9 * k + r_rem : Nat) : Int) by omega,
        show -((9 * (k + 1) + r_rem : Nat) : Int) + 1 - 1 =
          -((9 * (k + 1) + r_rem : Nat) : Int) by omega] at htip9
    rw [htip9]
    by_cases hp : k % 2 = 0
    · simp [hp, show (k + 1) % 2 = 1 by omega]
    · simp [show k % 2 = 1 by omega, show (k + 1) % 2 = 0 by omega]

private def altStripeInd (start : Int) (L : Nat) : Nat → (Int → Bool) → Bool
  | 0, _ => true
  | j + 1, r =>
      altStripeInd start L j r && xor (r (start + (j : Int))) (!(decide ((L - 1 - j) % 2 = 0)))

private theorem altStripeInd_deg (N : Nat) (start : Int) (L k : Nat)
    (hin : ∀ j < k, -(N : Int) ≤ start + (j : Int) ∧ start + (j : Int) ≤ (N : Int)) :
    HasDegLe N k (altStripeInd start L k) := by
  induction k with
  | zero => exact ai_hasDegLe_const N true
  | succ k ih =>
    exact ai_hasDegLe_mul (ih (fun j hj => hin j (by omega)))
      (ai_hasDegLe_literal N (start + (k : Int)) (decide ((L - 1 - k) % 2 = 0)) (hin k (by omega)))

private theorem altStripeInd_sound (start : Int) (L : Nat) (r : Int → Bool)
    (h : altStripeInd start L L r = true) : AltStripeEnd1 start L r := by
  have hgen : ∀ k : Nat, altStripeInd start L k r = true →
      ∀ j < k, r (start + (j : Int)) = decide ((L - 1 - j) % 2 = 0) := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      unfold altStripeInd at hk
      have hp : altStripeInd start L k r = true ∧
          xor (r (start + (k : Int))) (!(decide ((L - 1 - k) % 2 = 0))) = true := by
        cases h1 : altStripeInd start L k r <;>
        cases h2 : xor (r (start + (k : Int))) (!(decide ((L - 1 - k) % 2 = 0))) <;>
          simp [h1, h2] at hk ⊢
      by_cases hjk : j < k
      · exact ih hp.1 j hjk
      · have heq : j = k := by omega
        subst heq
        cases hrv : r (start + (j : Int)) <;> cases hdv : decide ((L - 1 - j) % 2 = 0) <;>
          simp [hrv, hdv] at hp ⊢
  exact hgen L h

private theorem altStripeInd_on_pattern (start : Int) (L : Nat) (r : Int → Bool)
    (h : AltStripeEnd1 start L r) : altStripeInd start L L r = true := by
  have hgen : ∀ k ≤ L, altStripeInd start L k r = true := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      unfold altStripeInd
      rw [ih (by omega), h k (by omega)]
      cases decide ((L - 1 - k) % 2 = 0) <;> rfl
  exact hgen L (Nat.le_refl L)

private theorem hasAILe_of_altStripe_collapse (N L0 : Nat) (b : Bool) (hL0 : L0 ≤ 2 * N)
    (hcol : ∀ r : Int → Bool, AltStripeEnd1 (-(N : Int) + 1) L0 r →
      evol r N 0 = xor (r (-(N : Int))) b) :
    HasAILe N (1 + L0) (fun r => evol r N 0) := by
  let g : (Int → Bool) → Bool :=
    fun r => xor (r (-(N : Int))) (!b) && altStripeInd (-(N : Int) + 1) L0 L0 r
  refine ⟨g, Or.inl ⟨?_, ?_, ?_⟩⟩
  · have h1 : HasDegLe N 1 (fun r => xor (r (-(N : Int))) (!b)) :=
      ai_hasDegLe_xor (ai_hasDegLe_coord N (-(N : Int)) ⟨by omega, by omega⟩)
        (ai_hasDegLe_mono (by omega) (ai_hasDegLe_const N (!b)))
    have h2 : HasDegLe N L0 (altStripeInd (-(N : Int) + 1) L0 L0) :=
      altStripeInd_deg N (-(N : Int) + 1) L0 L0 (fun j hj => ⟨by omega, by omega⟩)
    exact ai_hasDegLe_mul h1 h2
  · let r0 : Int → Bool := fun i =>
      if i = -(N : Int) then b
      else if -(N : Int) + 1 ≤ i ∧ i ≤ -(N : Int) + (L0 : Int) then
        decide ((L0 - 1 - Int.toNat (i - (-(N : Int) + 1))) % 2 = 0)
      else false
    refine ⟨r0, ?_⟩
    have htip : xor (r0 (-(N : Int))) (!b) = true := by dsimp only [r0]; simp
    have hst : altStripeInd (-(N : Int) + 1) L0 L0 r0 = true := by
      apply altStripeInd_on_pattern
      intro j hj; dsimp only [r0]
      have h1 : -(N : Int) + 1 + (j : Int) ≠ -(N : Int) := by omega
      have h2 : -(N : Int) + 1 ≤ -(N : Int) + 1 + (j : Int) := by omega
      have h3 : -(N : Int) + 1 + (j : Int) ≤ -(N : Int) + (L0 : Int) := by omega
      have h4 : Int.toNat (-(N : Int) + 1 + (j : Int) - (-(N : Int) + 1)) = j := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte, and_self]
    dsimp only [g]; rw [htip, hst]; rfl
  · intro r
    cases hg : g r
    · simp
    · dsimp only [g] at hg
      have hp : xor (r (-(N : Int))) (!b) = true ∧
          altStripeInd (-(N : Int) + 1) L0 L0 r = true := by
        cases h1 : xor (r (-(N : Int))) (!b) <;>
        cases h2 : altStripeInd (-(N : Int) + 1) L0 L0 r <;>
          simp [h1, h2] at hg ⊢
      have hst := altStripeInd_sound (-(N : Int) + 1) L0 r hp.2
      dsimp only
      rw [hcol r hst]
      cases hr : r (-(N : Int)) <;> cases b <;> simp [hr] at hp ⊢

/-! ## Section 4: Affine Collapse and Slope-7/9 Algebraic Immunity Upper Bound -/

/-- Alternating-stripe affine collapse of the Rule 30 light-cone apex: for every `N ≥ 1` and
every configuration `r` satisfying `AltStripeEnd1 (-N + 1) ((7 * N) / 9 + slopeC (N % 9) - 1) r`,
`evol r N 0 = xor (r (-N)) (decide (N % 2 = 1))`. -/
theorem altStripe_apex_affine_collapse (N : Nat) (hN : 1 ≤ N) (r : Int → Bool)
    (hs : AltStripeEnd1 (-(N : Int) + 1) ((7 * N) / 9 + slopeC (N % 9) - 1) r) :
    evol r N 0 = xor (r (-(N : Int))) (decide (N % 2 = 1)) := by
  by_cases hlt9 : N < 9
  · have hlen : (7 * N) / 9 + slopeC (N % 9) - 1 = N := by
      have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hlen] at hs
    exact stripe_terminal_full N r hs
  · by_cases hr012 : N % 9 ≤ 2
    · let k := N / 9 - 1
      let r_rem := N % 9 + 9
      let L_end := N % 9 + 7
      have hN_eq : N = 9 * k + r_rem := by dsimp only [k, r_rem]; omega
      let L0 := 7 * k + L_end
      have hlen : (7 * N) / 9 + slopeC (N % 9) - 1 = L0 := by
        dsimp only [L0, k, L_end]; unfold slopeC
        by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
      rw [hlen] at hs
      have hcyc := altStripe_k_cycles k r_rem L_end (by dsimp only [L_end]; omega) r
        (by rwa [← hN_eq])
      have hap : evol r N 0 = evol (evol r (9 * k)) r_rem 0 := by
        rw [show N = 9 * k + r_rem by omega]; exact (evol_restart r (9 * k) r_rem 0).symm
      rw [hap]
      have hrem_cases : N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 2 := by omega
      rcases hrem_cases with hr0 | hr1 | hr2
      · have hr9 : r_rem = 9 := by dsimp only [r_rem]; omega
        have hL7 : L_end = 7 := by dsimp only [L_end]; omega
        have ht := stripe_terminal_r9_r10_r11.1 (evol r (9 * k)) (by simpa [hr9, hL7] using hcyc.2)
        rw [hr9, ht, show (-(9 : Int)) = -(r_rem : Int) by omega, hcyc.1, ← hN_eq]
        by_cases hk : k % 2 = 0
        · simp [hk, show N % 2 = 1 by omega]
        · simp [show k % 2 = 1 by omega, show N % 2 = 0 by omega]
      · have hr10 : r_rem = 10 := by dsimp only [r_rem]; omega
        have hL8 : L_end = 8 := by dsimp only [L_end]; omega
        have ht := stripe_terminal_r9_r10_r11.2.1 (evol r (9 * k)) (by simpa [hr10, hL8] using hcyc.2)
        rw [hr10, ht, show (-(10 : Int)) = -(r_rem : Int) by omega, hcyc.1, ← hN_eq]
        by_cases hk : k % 2 = 0
        · simp [hk, show N % 2 = 0 by omega]
        · simp [show k % 2 = 1 by omega, show N % 2 = 1 by omega]
      · have hr11 : r_rem = 11 := by dsimp only [r_rem]; omega
        have hL9 : L_end = 9 := by dsimp only [L_end]; omega
        have ht := stripe_terminal_r9_r10_r11.2.2 (evol r (9 * k)) (by simpa [hr11, hL9] using hcyc.2)
        rw [hr11, ht, show (-(11 : Int)) = -(r_rem : Int) by omega, hcyc.1, ← hN_eq]
        by_cases hk : k % 2 = 0
        · simp [hk, show N % 2 = 1 by omega]
        · simp [show k % 2 = 1 by omega, show N % 2 = 0 by omega]
    · let k := N / 9
      let r_rem := N % 9
      have hN_eq : N = 9 * k + r_rem := by dsimp only [k, r_rem]; omega
      let L0 := 7 * k + r_rem
      have hlen : (7 * N) / 9 + slopeC (N % 9) - 1 = L0 := by
        dsimp only [L0, k, r_rem]; unfold slopeC
        by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
      rw [hlen] at hs
      have hcyc := altStripe_k_cycles k r_rem r_rem (by dsimp only [r_rem]; omega) r
        (by rwa [← hN_eq])
      have hap : evol r N 0 = evol (evol r (9 * k)) r_rem 0 := by
        rw [show N = 9 * k + r_rem by omega]; exact (evol_restart r (9 * k) r_rem 0).symm
      rw [hap, stripe_terminal_full r_rem (evol r (9 * k)) hcyc.2, hcyc.1, ← hN_eq]
      by_cases hk : k % 2 = 0 <;> by_cases hr : r_rem % 2 = 0
      · simp [hk, hr, show N % 2 = 0 by omega]
      · simp [hk, show r_rem % 2 = 1 by omega, show N % 2 = 1 by omega]
      · simp [show k % 2 = 1 by omega, hr, show N % 2 = 1 by omega]
      · simp [show k % 2 = 1 by omega, show r_rem % 2 = 1 by omega, show N % 2 = 0 by omega]

/-- Slope-7/9 upper bound on the algebraic immunity of the Rule 30 light-cone apex `evol · N 0`:
for every `N ≥ 1`, `HasAILe N ((7 * N) / 9 + slopeC (N % 9)) (fun r => evol r N 0)` and
`HasAILe N ((7 * N) / 9 + 3) (fun r => evol r N 0)`, and for every `k ≥ 1`,
`HasAILe (9 * k) (7 * k + 1) (fun r => evol r (9 * k) 0)`. -/
theorem rule30_apex_ai_slope_seven_ninths :
    (∀ N : Nat, 1 ≤ N → HasAILe N ((7 * N) / 9 + slopeC (N % 9)) (fun r => evol r N 0)) ∧
    (∀ N : Nat, 1 ≤ N → HasAILe N ((7 * N) / 9 + 3) (fun r => evol r N 0)) ∧
    (∀ k : Nat, 1 ≤ k → HasAILe (9 * k) (7 * k + 1) (fun r => evol r (9 * k) 0)) := by
  have hmain : ∀ N : Nat, 1 ≤ N →
      HasAILe N ((7 * N) / 9 + slopeC (N % 9)) (fun r => evol r N 0) := by
    intro N hN
    let L0 := (7 * N) / 9 + slopeC (N % 9) - 1
    have hpos : 1 ≤ (7 * N) / 9 + slopeC (N % 9) := by
      unfold slopeC; by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
    have hL0_le : L0 ≤ 2 * N := by
      dsimp only [L0]; unfold slopeC
      by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
    have hdeg_eq : 1 + L0 = (7 * N) / 9 + slopeC (N % 9) := by dsimp only [L0]; omega
    rw [← hdeg_eq]
    exact hasAILe_of_altStripe_collapse N L0 (decide (N % 2 = 1)) hL0_le
      (altStripe_apex_affine_collapse N hN)
  refine ⟨hmain, fun N hN => ?_, fun k hk => ?_⟩
  · have hle3 : (7 * N) / 9 + slopeC (N % 9) ≤ (7 * N) / 9 + 3 := by
      unfold slopeC; by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4]
    obtain ⟨g, hg | hg⟩ := hmain N hN
    · exact ⟨g, Or.inl ⟨ai_hasDegLe_mono hle3 hg.1, hg.2⟩⟩
    · exact ⟨g, Or.inr ⟨ai_hasDegLe_mono hle3 hg.1, hg.2⟩⟩
  · have h := hmain (9 * k) (by omega)
    have hmod : (9 * k) % 9 = 0 := by omega
    have hdiv : (7 * (9 * k)) / 9 + slopeC ((9 * k) % 9) = 7 * k + 1 := by
      rw [hmod]; unfold slopeC; simp; omega
    rwa [hdiv] at h

/-! ## Section 5: All-N Lower Bound `AI >= 2` and Sharpness at `N = 1` -/

private theorem ai_evol_all_false : ∀ (t : Nat) (p : Int), evol (fun _ => false) t p = false
  | 0, _ => rfl
  | t + 1, p => by
    simp only [evol, ai_evol_all_false t (p - 1), ai_evol_all_false t p, ai_evol_all_false t (p + 1)]
    rfl

private theorem ai_evol_right_pair_true : ∀ (k : Nat) (m : Int) (y : Int → Bool),
    (∀ q : Int, q < m - 1 → y q = false) → (y (m - 1) || y m) = true →
    evol y (k + 1) (m - 1 - (k : Int)) = true
  | 0, m, y, hzero, hor => by
    simp only [evol, Int.ofNat_zero, Int.sub_zero]
    rw [hzero (m - 1 - 1) (by omega), show m - 1 + 1 = m by omega]
    cases h1 : y (m - 1) <;> cases h2 : y m <;> simp [rule, h1, h2] at hor ⊢
  | k + 1, m, y, hzero, hor => by
    have hstep : evol y (k + 2) (m - 1 - ((k + 1 : Nat) : Int)) =
        evol (evol y 1) (k + 1) ((m - 1) - 1 - (k : Int)) := by
      rw [show k + 2 = 1 + (k + 1) by omega,
          show m - 1 - ((k + 1 : Nat) : Int) = (m - 1) - 1 - (k : Int) by omega]
      exact (evol_restart y 1 (k + 1) _).symm
    rw [hstep]
    apply ai_evol_right_pair_true k (m - 1) (evol y 1)
    · intro q hq
      simp only [evol, hzero (q - 1) (by omega), hzero q (by omega), hzero (q + 1) (by omega)]
      rfl
    · have hm1 : evol y 1 (m - 1) = true := by
        simp only [evol, hzero (m - 1 - 1) (by omega), show m - 1 + 1 = m by omega]
        cases h1 : y (m - 1) <;> cases h2 : y m <;> simp [rule, h1, h2] at hor ⊢
      rw [hm1, Bool.or_true]

private theorem ai_subcube_right_pair_true (N : Nat) (hN : 1 ≤ N) :
    subcubeXorSum (fun _ => false) [(N : Int) - 1, (N : Int)] (fun r => evol r N 0) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h00 : evol (setCell (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) false)
      ((k + 1 : Nat) : Int) false) (k + 1) 0 = false := by
    have hfn : setCell (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) false)
        ((k + 1 : Nat) : Int) false = fun _ => false := by
      funext q; unfold setCell; by_cases h1 : q = ((k + 1 : Nat) : Int) <;>
        by_cases h2 : q = ((k + 1 : Nat) : Int) - 1 <;> simp [h1, h2]
    rw [hfn, ai_evol_all_false]
  have hnz : ∀ (a b : Bool), (a || b) = true →
      evol (setCell (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) a)
        ((k + 1 : Nat) : Int) b) (k + 1) 0 = true := by
    intro a b hab
    have h := ai_evol_right_pair_true k ((k + 1 : Nat) : Int)
      (setCell (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) a) ((k + 1 : Nat) : Int) b)
      (fun q hq => by unfold setCell; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      (by
        have h1 : setCell (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) a)
            ((k + 1 : Nat) : Int) b (((k + 1 : Nat) : Int) - 1) = a := by
          unfold setCell; rw [ite_eq_right (by omega), ite_eq_left rfl]
        have h2 : setCell (setCell (fun _ => false) (((k + 1 : Nat) : Int) - 1) a)
            ((k + 1 : Nat) : Int) b ((k + 1 : Nat) : Int) = b := by
          unfold setCell; rw [ite_eq_left rfl]
        rw [h1, h2]; exact hab)
    rwa [show ((k + 1 : Nat) : Int) - 1 - (k : Int) = 0 by omega] at h
  simp only [subcubeXorSum]
  rw [h00, hnz false true rfl, hnz true false rfl, hnz true true rfl]
  rfl

private theorem ai_not_hasAILe_one (N : Nat) (hN : 1 ≤ N) :
    ¬ HasAILe N 1 (fun r => evol r N 0) := by
  rintro ⟨g, h⟩
  have hdeg : HasDegLe N 1 g := h.elim (fun h1 => h1.1) (fun h2 => h2.1)
  have hnz : ∃ r : Int → Bool, g r = true := h.elim (fun h1 => h1.2.1) (fun h2 => h2.2.1)
  have hderiv0 : HasDegLe N 0 (coneDeriv (-(N : Int)) g) :=
    ai_hasDegLe_deriv (-(N : Int)) ⟨by omega, by omega⟩ hdeg
  have hconst : ∀ r : Int → Bool,
      coneDeriv (-(N : Int)) g r = coneDeriv (-(N : Int)) g (fun _ => false) :=
    fun r => ai_hasDegLe_zero_const hderiv0 r (fun _ => false)
  have hflipF : ∀ r : Int → Bool, evol (flipSite (-(N : Int)) r) N 0 = !(evol r N 0) := fun r =>
    evol_flip_leftmost N 0
      (fun q h1 _ => by unfold flipSite; rw [ite_eq_right (by omega)])
      (by unfold flipSite; simp)
  cases hc : coneDeriv (-(N : Int)) g (fun _ => false)
  · have hginv : ∀ r : Int → Bool, g (flipSite (-(N : Int)) r) = g r := by
      intro r
      have hr := hconst r; rw [hc] at hr; unfold coneDeriv at hr
      cases hg1 : g r <;> cases hg2 : g (flipSite (-(N : Int)) r) <;> simp [hg1, hg2] at hr ⊢
    obtain ⟨r0, hr0⟩ := hnz
    have hr0' : g (flipSite (-(N : Int)) r0) = true := by rw [hginv r0, hr0]
    rcases h with hpos | hneg
    · have ha1 := hpos.2.2 r0
      have ha2 := hpos.2.2 (flipSite (-(N : Int)) r0)
      dsimp only at ha1 ha2
      rw [hr0, Bool.and_true] at ha1
      rw [hr0', Bool.and_true, hflipF r0, ha1] at ha2
      cases ha2
    · have ha1 := hneg.2.2 r0
      have ha2 := hneg.2.2 (flipSite (-(N : Int)) r0)
      dsimp only at ha1 ha2
      rw [hr0, Bool.and_true] at ha1
      rw [hr0', Bool.and_true, hflipF r0] at ha2
      cases hf : evol r0 N 0 <;> simp [hf] at ha1 ha2
  · have hgflip : ∀ r : Int → Bool, g (flipSite (-(N : Int)) r) = !(g r) := by
      intro r
      have hr := hconst r; rw [hc] at hr; unfold coneDeriv at hr
      cases hg1 : g r <;> cases hg2 : g (flipSite (-(N : Int)) r) <;> simp [hg1, hg2] at hr ⊢
    have hnodup : ([(N : Int) - 1, (N : Int)] : List Int).Nodup := by
      rw [List.nodup_cons]; refine ⟨by simp; omega, by simp⟩
    have hin : ∀ v ∈ ([(N : Int) - 1, (N : Int)] : List Int), -(N : Int) ≤ v ∧ v ≤ (N : Int) := by
      intro v hv; simp at hv; rcases hv with rfl | rfl <;> omega
    have hg0 : subcubeXorSum (fun _ => false) [(N : Int) - 1, (N : Int)] g = false :=
      hdeg.2 (fun _ => false) [(N : Int) - 1, (N : Int)] hnodup hin (by simp)
    have htrue := ai_subcube_right_pair_true N hN
    rcases h with hpos | hneg
    · have heq : ∀ r : Int → Bool, evol r N 0 = xor (g r) true := by
        intro r
        cases hgr : g r
        · have ha := hpos.2.2 (flipSite (-(N : Int)) r)
          dsimp only at ha
          rw [hgflip r, hgr, Bool.not_false, Bool.and_true, hflipF r] at ha
          cases hf : evol r N 0 <;> simp [hf] at ha ⊢
        · have ha := hpos.2.2 r
          dsimp only at ha
          rw [hgr, Bool.and_true] at ha
          rw [ha]; rfl
      rw [ai_subcubeXorSum_congr _ _ _ _ heq, ai_subcubeXorSum_xor, hg0,
          ai_subcubeXorSum_const _ _ true (by simp)] at htrue
      cases htrue
    · have heq : ∀ r : Int → Bool, evol r N 0 = g r := by
        intro r
        cases hgr : g r
        · have ha := hneg.2.2 (flipSite (-(N : Int)) r)
          dsimp only at ha
          rw [hgflip r, hgr, Bool.not_false, Bool.and_true, hflipF r] at ha
          cases hf : evol r N 0 <;> simp [hf] at ha ⊢
        · have ha := hneg.2.2 r
          dsimp only at ha
          rw [hgr, Bool.and_true] at ha
          cases hf : evol r N 0 <;> simp [hf] at ha ⊢
      rw [ai_subcubeXorSum_congr _ _ _ _ heq, hg0] at htrue
      cases htrue

/-- Universal algebraic immunity lower bound `AI >= 2` and sharpness at `N = 1`:
for every `N ≥ 1`, `¬ HasAILe N 1 (fun r => evol r N 0)`, and at `N = 1`,
`HasAILe 1 2 (fun r => evol r 1 0)`. -/
theorem apex_ai_ge_two :
    (∀ N : Nat, 1 ≤ N → ¬ HasAILe N 1 (fun r => evol r N 0)) ∧
    HasAILe 1 2 (fun r => evol r 1 0) :=
  ⟨ai_not_hasAILe_one, hasAILe_of_altStripe_collapse 1 1 true (by omega) (stripe_terminal_full 1)⟩

end Ruliology.CellularAutomata.Rule30ApexSlopeSevenNinths
