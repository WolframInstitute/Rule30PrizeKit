module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30LinearComplexity

/-!
# Slope-7/9 upper bound on the algebraic immunity of the Rule 30 light-cone apex

Studies the algebraic immunity of the `(2 * N + 1)`-variable Boolean light-cone apex
`fun r => evol r N 0` (`Rule30Realization.evol`, which satisfies `evol seed N 0 = center N`
by `Rule30Realization.evol_seed` and `Rule30Prize.center`). Whereas `Rule30AlgebraicDegree`
establishes exact algebraic normal form degree `2 * N - 1` for every `N ≥ 2` using the same
`Rule30LinearComplexity.subcubeXorSum` formalism, this module constructs explicit literal-cube
annihilators of degree at most `(7 * N) / 9 + 3` for every `N ≥ 1`.

1. `stripe_right_invasion_nine_steps`: any 10-cell alternating block `[0, 1]^5` on
   `[R - 9 .. R]` invades two cells to the right in 9 Rule 30 steps, producing `[1, 0, 1]` at
   `[R, R + 1, R + 2]` uniformly over all 2048 exterior bit assignments on `[R + 1 .. R + 11]`.
2. `altStripe_apex_affine_collapse`: iterating the 9-step invasion cycle with terminal base
   reductions shows that for every `N ≥ 1`, fixing an alternating stripe `AltStripeEnd1` of
   length `(7 * N) / 9 + slopeC (N % 9) - 1` immediately right of `-N` collapses `evol r N 0`
   to an affine function `xor (r (-N)) b` of the leftmost input cell alone.
3. `rule30_apex_ai_slope_seven_ninths`: multiplying the stripe indicator by the complementary
   left-tip literal yields a nonzero annihilator on the light cone (`Rule30CurtisHedlundShift.OriginLocal`)
   showing `HasAILe N ((7 * N) / 9 + slopeC (N % 9)) (fun r => evol r N 0)` for all `N ≥ 1`,
   where `slopeC 0 = 1`, `slopeC 1..4 = 2`, and `slopeC 5..8 = 3` (hence `≤ (7 * N) / 9 + 3`
   for all `N ≥ 1`, and `≤ 7 * k + 1` at `N = 9 * k` for `k ≥ 1`).
4. `apex_one_exact_ai_two`: at `N = 1`, `HasAILe 1 2 (fun r => evol r 1 0)` holds while
   `¬ HasAILe 1 1 (fun r => evol r 1 0)`, confirming non-vacuity of the degree and annihilator
   predicates and sharpness of the bound at `N = 1`.

These results concern the `(2 * N + 1)`-variable Boolean map `r ↦ evol r N 0` over arbitrary
initial rows; Rule 30 Prize Problem 3 (Turing-time complexity of `Rule30Prize.center N`) remains
open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ApexSlopeSevenNinths
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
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

/-- Alternating `(01)`-stripe of length `L` ending in `true` at `start + L - 1`. -/
def AltStripeEnd1 (start : Int) (L : Nat) (r : Int → Bool) : Prop :=
  ∀ j : Nat, j < L → r (start + (j : Int)) = decide ((L - 1 - j) % 2 = 0)

/-- Minimal residue-class additive constant `C_r` for `r = N % 9`:
`1` at `r = 0`, `2` for `1 ≤ r ≤ 4`, and `3` for `r ≥ 5`. -/
def slopeC (r : Nat) : Nat :=
  if r = 0 then 1 else if r ≤ 4 then 2 else 3

/-! ## Section 2: Private Subcube XOR Sum and Degree Algebra -/

private def coneDeriv (v : Int) (f : (Int → Bool) → Bool) (r : Int → Bool) : Bool :=
  xor (f r) (f (flipSite v r))

private theorem ai_evol_add (t1 t2 : Nat) (r : Int → Bool) (i : Int) :
    evol r (t1 + t2) i = evol (evol r t2) t1 i := by
  induction t1 generalizing i with
  | zero => simp [evol]
  | succ t1 ih =>
    rw [show t1 + 1 + t2 = (t1 + t2) + 1 by omega]
    unfold evol
    rw [ih (i - 1), ih i, ih (i + 1)]

private theorem ai_evol_cone (t : Nat) (r1 r2 : Int → Bool) (i : Int)
    (h : ∀ j : Int, i - (t : Int) ≤ j → j ≤ i + (t : Int) → r1 j = r2 j) :
    evol r1 t i = evol r2 t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    unfold evol
    rw [ih (i - 1) (fun j h1 h2 => h j (by omega) (by omega)),
        ih i (fun j h1 h2 => h j (by omega) (by omega)),
        ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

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

/-! ## Section 3: 9-Step Rightward Invasion of Alternating Stripes -/

private theorem stripe_stationarity (c : Bool) : rule (!c) c (!c) = c := by
  cases c <;> rfl

private theorem stripe_left_tip_transport (a c : Bool) : rule a c (!c) = !a := by
  cases a <;> cases c <;> rfl

private theorem stripe_right_shrink_one (r1 : Bool) : rule false true r1 = true := by
  cases r1 <;> rfl

private def stripeStepBits (m : Nat) : Nat :=
  m ^^^ ((m >>> 1) ||| (m >>> 2))

private def stripeIterStepBits : Nat → Nat → Nat
  | 0, m => m
  | t + 1, m => stripeIterStepBits t (stripeStepBits m)

private theorem testBit_stripeStepBits (m k : Nat) :
    (stripeStepBits m).testBit k = rule (m.testBit k) (m.testBit (k + 1)) (m.testBit (k + 2)) := by
  unfold stripeStepBits
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, rule]
  rw [show 1 + k = k + 1 by omega, show 2 + k = k + 2 by omega]

private theorem evol_eq_stripeIterStepBits (t : Nat) (r : Int → Bool) (base : Int) (m k : Nat)
    (hagree : ∀ j : Nat, j ≤ k + 2 * t → r (base + (j : Int)) = m.testBit j) :
    evol r t (base + (t : Int) + (k : Int)) = (stripeIterStepBits t m).testBit k := by
  induction t generalizing r base m k with
  | zero => simpa [evol, stripeIterStepBits] using hagree k (by omega)
  | succ t ih =>
    have hstep_agree : ∀ j : Nat, j ≤ k + 2 * t →
        evol r 1 (base + 1 + (j : Int)) = (stripeStepBits m).testBit j := by
      intro j hj
      simp only [evol]
      rw [show base + 1 + (j : Int) - 1 = base + (j : Int) by omega,
          show base + 1 + (j : Int) + 1 = base + ((j + 2 : Nat) : Int) by omega,
          show base + 1 + (j : Int) = base + ((j + 1 : Nat) : Int) by omega,
          hagree j (by omega), hagree (j + 1) (by omega), hagree (j + 2) (by omega),
          testBit_stripeStepBits]
    have hev : evol r (t + 1) (base + ((t + 1 : Nat) : Int) + (k : Int)) =
               evol (evol r 1) t ((base + 1) + (t : Int) + (k : Int)) := by
      rw [show base + ((t + 1 : Nat) : Int) + (k : Int) = (base + 1) + (t : Int) + (k : Int) by omega,
          ai_evol_add t 1 r]
    rw [hev, stripeIterStepBits]
    exact ih (evol r 1) (base + 1) (stripeStepBits m) k hstep_agree

private def inv9PrefixMask : Nat := 682

private def checkInv9All : Bool :=
  (List.range 2048).all fun ext =>
    let res := stripeIterStepBits 9 (inv9PrefixMask + ext * 1024)
    res.testBit 0 && !(res.testBit 1) && res.testBit 2

private theorem checkInv9All_true : checkInv9All = true := by decide +kernel

private def stripeRowMask (r : Int → Bool) (base : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => (if r base then 1 else 0) + 2 * stripeRowMask r (base + 1) n

private theorem testBit_stripeRowMask (r : Int → Bool) (base : Int) (n j : Nat) (hj : j < n) :
    (stripeRowMask r base n).testBit j = r (base + (j : Int)) := by
  induction n generalizing base j with
  | zero => omega
  | succ n ih =>
    unfold stripeRowMask
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Int.ofNat_zero, Int.add_zero]
      cases r base <;> simp
    | succ j' =>
      have hdiv : ((if r base then 1 else 0) + 2 * stripeRowMask r (base + 1) n) / 2 =
          stripeRowMask r (base + 1) n := by
        cases r base <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih (base + 1) j' (by omega),
          show base + 1 + (j' : Int) = base + ((j' + 1 : Nat) : Int) by omega]

private theorem stripeRowMask_lt (r : Int → Bool) (base : Int) (n : Nat) :
    stripeRowMask r base n < 2 ^ n := by
  induction n generalizing base with
  | zero => simp [stripeRowMask]
  | succ n ih =>
    unfold stripeRowMask
    have h1 := ih (base + 1)
    rw [Nat.pow_succ]
    cases r base <;> simp <;> omega

/-- Nine-step rightward invasion of an alternating `(01)^5` stripe: if sites `[R - 9 .. R]` equal
`[0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`, then after 9 Rule 30 steps sites `[R, R + 1, R + 2]` equal
`[1, 0, 1]` for every exterior configuration on `[R + 1 .. R + 11]`. -/
theorem stripe_right_invasion_nine_steps (r : Int → Bool) (R : Int)
    (hstripe : ∀ j : Nat, j < 10 → r (R - 9 + (j : Int)) = decide (j % 2 = 1)) :
    evol r 9 R = true ∧ evol r 9 (R + 1) = false ∧ evol r 9 (R + 2) = true := by
  let ext := stripeRowMask r (R + 1) 11
  have hext_lt : ext < 2048 := by simpa using stripeRowMask_lt r (R + 1) 11
  let m := inv9PrefixMask + ext * 1024
  have hagree : ∀ j : Nat, j ≤ 20 → r (R - 9 + (j : Int)) = m.testBit j := by
    intro j hj
    dsimp only [m]
    have hlow : ∀ k < 10, (inv9PrefixMask + ext * 1024).testBit k = inv9PrefixMask.testBit k := by
      intro k hk
      have hdiv : (inv9PrefixMask + ext * 1024) / 2 ^ k =
          inv9PrefixMask / 2 ^ k + ext * 2 ^ (10 - k) := by
        have h10 : 1024 = 2 ^ k * 2 ^ (10 - k) := by
          rw [← Nat.pow_add, show k + (10 - k) = 10 by omega]
        rw [h10, ← Nat.mul_assoc, Nat.mul_comm ext (2 ^ k), Nat.mul_assoc,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have hev : (ext * 2 ^ (10 - k)) % 2 = 0 := by
        rw [show 10 - k = (10 - k - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_mod_left _ 2
      have hmod : (inv9PrefixMask / 2 ^ k + ext * 2 ^ (10 - k)) % 2 =
          (inv9PrefixMask / 2 ^ k) % 2 := by omega
      simp [hmod]
    have hhi : ∀ k : Nat, 10 ≤ k →
        (inv9PrefixMask + ext * 1024).testBit k = ext.testBit (k - 10) := by
      intro k hk
      have hdiv : (inv9PrefixMask + ext * 1024) / 2 ^ k = ext / 2 ^ (k - 10) := by
        have hk10 : 2 ^ k = 1024 * 2 ^ (k - 10) := by
          rw [show (1024 : Nat) = 2 ^ 10 by rfl, ← Nat.pow_add, show 10 + (k - 10) = k by omega]
        rw [hk10, ← Nat.div_div_eq_div_mul]
        have h1 : (inv9PrefixMask + ext * 1024) / 1024 = ext := by unfold inv9PrefixMask; omega
        rw [h1]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    by_cases hj10 : j < 10
    · rw [hstripe j hj10, hlow j hj10]
      have htab : ∀ k : Fin 10, decide (k.val % 2 = 1) = inv9PrefixMask.testBit k.val := by decide
      exact htab ⟨j, hj10⟩
    · rw [hhi j (by omega)]
      have htb := testBit_stripeRowMask r (R + 1) 11 (j - 10) (by omega)
      rw [show R + 1 + ((j - 10 : Nat) : Int) = R - 9 + (j : Int) by omega] at htb
      exact htb.symm
  have hall := checkInv9All_true
  unfold checkInv9All at hall
  rw [List.all_eq_true] at hall
  have hres := hall ext (List.mem_range.mpr hext_lt)
  have h0 : (stripeIterStepBits 9 m).testBit 0 = true := by
    cases hb0 : (stripeIterStepBits 9 m).testBit 0 <;> simp [m, hb0] at hres ⊢
  have h1 : (stripeIterStepBits 9 m).testBit 1 = false := by
    cases hb1 : (stripeIterStepBits 9 m).testBit 1 <;> simp [m, h0, hb1] at hres ⊢
  have h2 : (stripeIterStepBits 9 m).testBit 2 = true := by
    cases hb2 : (stripeIterStepBits 9 m).testBit 2 <;> simp [m, h0, h1, hb2] at hres ⊢
  have e0 := evol_eq_stripeIterStepBits 9 r (R - 9) m 0 (fun j hj => hagree j (by omega))
  have e1 := evol_eq_stripeIterStepBits 9 r (R - 9) m 1 (fun j hj => hagree j (by omega))
  have e2 := evol_eq_stripeIterStepBits 9 r (R - 9) m 2 (fun j hj => hagree j (by omega))
  rw [show R - 9 + ((9 : Nat) : Int) + ((0 : Nat) : Int) = R by omega, h0] at e0
  rw [show R - 9 + ((9 : Nat) : Int) + ((1 : Nat) : Int) = R + 1 by omega, h1] at e1
  rw [show R - 9 + ((9 : Nat) : Int) + ((2 : Nat) : Int) = R + 2 by omega, h2] at e2
  exact ⟨e0, e1, e2⟩

/-! ## Section 4: Inductive Compression, Affine Collapse, and Slope-7/9 AI Upper Bound -/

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
        rw [show r' + 2 = (r' + 1) + 1 by omega, ai_evol_add]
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

private def term9PrefixMask : Nat := 170

private def checkTerm9All : Bool :=
  (List.range 2048).all fun ext =>
    (stripeIterStepBits 9 (term9PrefixMask + ext * 256)).testBit 0

private theorem checkTerm9All_true : checkTerm9All = true := by decide +kernel

private theorem ai_evol_flip_left (t : Nat) (r : Int → Bool) (i : Int) :
    evol (flipSite (i - (t : Int)) r) t i = !(evol r t i) := by
  induction t generalizing i with
  | zero => unfold evol flipSite; simp
  | succ t ih =>
    unfold evol
    have hL : evol (flipSite (i - ((t + 1 : Nat) : Int)) r) t (i - 1) = !(evol r t (i - 1)) := by
      rw [show i - ((t + 1 : Nat) : Int) = (i - 1) - (t : Int) by omega]; exact ih (i - 1)
    have hM : evol (flipSite (i - ((t + 1 : Nat) : Int)) r) t i = evol r t i := by
      apply ai_evol_cone; intro j h1 h2; unfold flipSite
      have hne : j ≠ i - ((t + 1 : Nat) : Int) := by omega
      simp only [hne, ↓reduceIte]
    have hR : evol (flipSite (i - ((t + 1 : Nat) : Int)) r) t (i + 1) = evol r t (i + 1) := by
      apply ai_evol_cone; intro j h1 h2; unfold flipSite
      have hne : j ≠ i - ((t + 1 : Nat) : Int) := by omega
      simp only [hne, ↓reduceIte]
    rw [hL, hM, hR]; cases evol r t (i - 1) <;> cases evol r t i <;> cases evol r t (i + 1) <;> rfl

private theorem stripe_terminal_r9_r10_r11 :
    (∀ r : Int → Bool, AltStripeEnd1 (-8) 7 r → evol r 9 0 = !(r (-9))) ∧
    (∀ r : Int → Bool, AltStripeEnd1 (-9) 8 r → evol r 10 0 = r (-10)) ∧
    (∀ r : Int → Bool, AltStripeEnd1 (-10) 9 r → evol r 11 0 = !(r (-11))) := by
  have hr9 : ∀ r : Int → Bool, AltStripeEnd1 (-8) 7 r → evol r 9 0 = !(r (-9)) := by
    have hr9_false : ∀ r : Int → Bool, r (-9) = false → AltStripeEnd1 (-8) 7 r →
        evol r 9 0 = true := by
      intro r hr9f hs
      let ext := stripeRowMask r (-1) 11
      have hext_lt : ext < 2048 := by simpa using stripeRowMask_lt r (-1) 11
      let m := term9PrefixMask + ext * 256
      have hagree : ∀ j : Nat, j ≤ 18 → r (-9 + (j : Int)) = m.testBit j := by
        intro j hj
        dsimp only [m]
        have hlow : ∀ k < 8, (term9PrefixMask + ext * 256).testBit k =
            term9PrefixMask.testBit k := by
          intro k hk
          have hdiv : (term9PrefixMask + ext * 256) / 2 ^ k =
              term9PrefixMask / 2 ^ k + ext * 2 ^ (8 - k) := by
            have h8 : 256 = 2 ^ k * 2 ^ (8 - k) := by
              rw [← Nat.pow_add, show k + (8 - k) = 8 by omega]
            rw [h8, ← Nat.mul_assoc, Nat.mul_comm ext (2 ^ k), Nat.mul_assoc,
                Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          have hev : (ext * 2 ^ (8 - k)) % 2 = 0 := by
            rw [show 8 - k = (8 - k - 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
            exact Nat.mul_mod_left _ 2
          have hmod : (term9PrefixMask / 2 ^ k + ext * 2 ^ (8 - k)) % 2 =
              (term9PrefixMask / 2 ^ k) % 2 := by omega
          simp [hmod]
        have hhi : ∀ k : Nat, 8 ≤ k →
            (term9PrefixMask + ext * 256).testBit k = ext.testBit (k - 8) := by
          intro k hk
          have hdiv : (term9PrefixMask + ext * 256) / 2 ^ k = ext / 2 ^ (k - 8) := by
            have hk8 : 2 ^ k = 256 * 2 ^ (k - 8) := by
              rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_add, show 8 + (k - 8) = k by omega]
            rw [hk8, ← Nat.div_div_eq_div_mul]
            have h1 : (term9PrefixMask + ext * 256) / 256 = ext := by unfold term9PrefixMask; omega
            rw [h1]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        by_cases hj0 : j = 0
        · subst hj0; rw [hlow 0 (by omega)]; simp [hr9f, term9PrefixMask]
        · by_cases hj8 : j < 8
          · have hst := hs (j - 1) (by omega)
            rw [show (-8 : Int) + ((j - 1 : Nat) : Int) = -9 + (j : Int) by omega] at hst
            rw [hst, hlow j hj8]
            have htab : ∀ k : Fin 7, decide ((7 - 1 - k.val) % 2 = 0) =
                term9PrefixMask.testBit (k.val + 1) := by decide
            have := htab ⟨j - 1, by omega⟩
            rwa [show j - 1 + 1 = j by omega] at this
          · rw [hhi j (by omega)]
            have htb := testBit_stripeRowMask r (-1) 11 (j - 8) (by omega)
            rw [show (-1 : Int) + ((j - 8 : Nat) : Int) = -9 + (j : Int) by omega] at htb
            exact htb.symm
      have hall := checkTerm9All_true
      unfold checkTerm9All at hall
      rw [List.all_eq_true] at hall
      have hres := hall ext (List.mem_range.mpr hext_lt)
      have ev := evol_eq_stripeIterStepBits 9 r (-9) m 0 (fun j hj => hagree j (by omega))
      rw [show (-9 : Int) + ((9 : Nat) : Int) + ((0 : Nat) : Int) = 0 by omega] at ev
      exact ev.trans hres
    intro r hs
    cases h9 : r (-9)
    · exact hr9_false r h9 hs
    · have hfl := ai_evol_flip_left 9 r 0
      rw [show (0 : Int) - ((9 : Nat) : Int) = -9 by omega] at hfl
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
    have hap : evol r 10 0 = evol (evol r 1) 9 0 := by
      rw [show (10 : Nat) = 9 + 1 by rfl, ai_evol_add]
    rw [hap, hr9 (evol r 1) (by simpa using h1.2)]
    have htip : evol r 1 (-9) = !(r (-10)) := by simpa using h1.1
    rw [htip]; cases r (-10) <;> rfl
  have hr11 : ∀ r : Int → Bool, AltStripeEnd1 (-10) 9 r → evol r 11 0 = !(r (-11)) := by
    intro r hs
    have h1 := altStripe_one_step (-10) 9 (by omega) r hs
    have hap : evol r 11 0 = evol (evol r 1) 10 0 := by
      rw [show (11 : Nat) = 10 + 1 by rfl, ai_evol_add]
    rw [hap, hr10 (evol r 1) (by simpa using h1.2)]
    simpa using h1.1
  exact ⟨hr9, hr10, hr11⟩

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
        funext (fun i => by rw [show t + 1 = 1 + t by omega, ai_evol_add])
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
  have hinv := stripe_right_invasion_nine_steps r R (fun j hj => by
    have hst := hs (L - 10 + j) (by omega)
    rw [show start + ((L - 10 + j : Nat) : Int) = R - 9 + (j : Int) by dsimp only [R]; omega] at hst
    rw [hst]
    by_cases hp : j % 2 = 0
    · simp [hp, show (L - 1 - (L - 10 + j)) % 2 = 1 by omega]
    · simp [show j % 2 = 1 by omega, show (L - 1 - (L - 10 + j)) % 2 = 0 by omega])
  refine ⟨htip, fun j hj => ?_⟩
  by_cases hj_int : j < L - 9
  · have h := hs9 j hj_int
    rw [show start + 9 + (j : Int) = start + ((9 : Nat) : Int) + (j : Int) by omega, h]
    by_cases hp : (L - 9 - 1 - j) % 2 = 0
    · simp [hp, show (L - 7 - 1 - j) % 2 = 0 by omega]
    · simp [show (L - 9 - 1 - j) % 2 = 1 by omega, show (L - 7 - 1 - j) % 2 = 1 by omega]
  · by_cases hj1 : j = L - 9
    · subst hj1
      rw [show start + 9 + ((L - 9 : Nat) : Int) = R + 1 by dsimp only [R]; omega, hinv.2.1]
      simp [show (L - 7 - 1 - (L - 9)) % 2 = 1 by omega]
    · have hj2 : j = L - 8 := by omega
      subst hj2
      rw [show start + 9 + ((L - 8 : Nat) : Int) = R + 2 by dsimp only [R]; omega, hinv.2.2]
      simp [show (L - 7 - 1 - (L - 8)) % 2 = 0 by omega]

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
      funext (fun i => by rw [show 9 * (k + 1) = 9 * k + 9 by omega, ai_evol_add])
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

/-- Alternating-stripe affine collapse of the Rule 30 light-cone apex: for every `N ≥ 1`, there
exists a Boolean bias `b` such that fixing the alternating stripe `AltStripeEnd1 (-N + 1)` of
length `(7 * N) / 9 + slopeC (N % 9) - 1` collapses `evol r N 0` to `xor (r (-N)) b`. -/
theorem altStripe_apex_affine_collapse (N : Nat) (hN : 1 ≤ N) :
    ∃ b : Bool, ∀ r : Int → Bool,
      AltStripeEnd1 (-(N : Int) + 1) ((7 * N) / 9 + slopeC (N % 9) - 1) r →
      evol r N 0 = xor (r (-(N : Int))) b := by
  by_cases hlt9 : N < 9
  · have hlen : (7 * N) / 9 + slopeC (N % 9) - 1 = N := by
      have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hlen]
    exact ⟨decide (N % 2 = 1), stripe_terminal_full N⟩
  · by_cases hr012 : N % 9 ≤ 2
    · let k := N / 9 - 1
      let r_rem := N % 9 + 9
      let L_end := N % 9 + 7
      have hN_eq : N = 9 * k + r_rem := by dsimp only [k, r_rem]; omega
      let L0 := 7 * k + L_end
      have hlen : (7 * N) / 9 + slopeC (N % 9) - 1 = L0 := by
        dsimp only [L0, k, L_end]; unfold slopeC
        by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
      rw [hlen]
      refine ⟨xor (decide (L_end % 2 = 1)) (decide (k % 2 = 1)), fun r hs => ?_⟩
      have hcyc := altStripe_k_cycles k r_rem L_end (by dsimp only [L_end]; omega) r
        (by rwa [← hN_eq])
      have hap : evol r N 0 = evol (evol r (9 * k)) r_rem 0 := by
        rw [show N = r_rem + 9 * k by omega, ai_evol_add]
      rw [hap]
      have hrem_cases : N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 2 := by omega
      rcases hrem_cases with hr0 | hr1 | hr2
      · have hr9 : r_rem = 9 := by dsimp only [r_rem]; omega
        have hL7 : L_end = 7 := by dsimp only [L_end]; omega
        have ht := stripe_terminal_r9_r10_r11.1 (evol r (9 * k)) (by simpa [hr9, hL7] using hcyc.2)
        rw [hr9, ht, show (-(9 : Int)) = -(r_rem : Int) by omega, hcyc.1, ← hN_eq, hL7]
        cases r (-(N : Int)) <;> cases decide (k % 2 = 1) <;> rfl
      · have hr10 : r_rem = 10 := by dsimp only [r_rem]; omega
        have hL8 : L_end = 8 := by dsimp only [L_end]; omega
        have ht := stripe_terminal_r9_r10_r11.2.1 (evol r (9 * k)) (by simpa [hr10, hL8] using hcyc.2)
        rw [hr10, ht, show (-(10 : Int)) = -(r_rem : Int) by omega, hcyc.1, ← hN_eq, hL8]
        cases r (-(N : Int)) <;> cases decide (k % 2 = 1) <;> rfl
      · have hr11 : r_rem = 11 := by dsimp only [r_rem]; omega
        have hL9 : L_end = 9 := by dsimp only [L_end]; omega
        have ht := stripe_terminal_r9_r10_r11.2.2 (evol r (9 * k)) (by simpa [hr11, hL9] using hcyc.2)
        rw [hr11, ht, show (-(11 : Int)) = -(r_rem : Int) by omega, hcyc.1, ← hN_eq, hL9]
        cases r (-(N : Int)) <;> cases decide (k % 2 = 1) <;> rfl
    · let k := N / 9
      let r_rem := N % 9
      have hN_eq : N = 9 * k + r_rem := by dsimp only [k, r_rem]; omega
      let L0 := 7 * k + r_rem
      have hlen : (7 * N) / 9 + slopeC (N % 9) - 1 = L0 := by
        dsimp only [L0, k, r_rem]; unfold slopeC
        by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
      rw [hlen]
      refine ⟨xor (decide (r_rem % 2 = 1)) (decide (k % 2 = 1)), fun r hs => ?_⟩
      have hcyc := altStripe_k_cycles k r_rem r_rem (by dsimp only [r_rem]; omega) r
        (by rwa [← hN_eq])
      have hap : evol r N 0 = evol (evol r (9 * k)) r_rem 0 := by
        rw [show N = r_rem + 9 * k by omega, ai_evol_add]
      rw [hap, stripe_terminal_full r_rem (evol r (9 * k)) hcyc.2, hcyc.1, ← hN_eq]
      cases r (-(N : Int)) <;> cases decide (r_rem % 2 = 1) <;> cases decide (k % 2 = 1) <;> rfl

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
    obtain ⟨b, hcol⟩ := altStripe_apex_affine_collapse N hN
    let L0 := (7 * N) / 9 + slopeC (N % 9) - 1
    have hpos : 1 ≤ (7 * N) / 9 + slopeC (N % 9) := by
      unfold slopeC; by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
    have hL0_le : L0 ≤ 2 * N := by
      dsimp only [L0]; unfold slopeC
      by_cases h0 : N % 9 = 0 <;> by_cases h4 : N % 9 ≤ 4 <;> simp [h0, h4] <;> omega
    have hdeg_eq : 1 + L0 = (7 * N) / 9 + slopeC (N % 9) := by dsimp only [L0]; omega
    rw [← hdeg_eq]
    exact hasAILe_of_altStripe_collapse N L0 b hL0_le hcol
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

/-! ## Section 5: Exactness and Non-Vacuity Calibration at N = 1 -/

private def mkCone3 (a b c : Bool) (i : Int) : Bool :=
  if i = -1 then a else if i = 0 then b else if i = 1 then c else false

private theorem no_deg1_annihilator_rule30_bool
    (v000 v001 v010 v011 v100 v101 v110 v111 : Bool)
    (h12 : xor (xor v000 v010) (xor v100 v110) = false)
    (h13 : xor (xor v000 v001) (xor v100 v101) = false)
    (h23 : xor (xor v000 v001) (xor v010 v011) = false)
    (h123 : xor (xor (xor v000 v001) (xor v010 v011))
                (xor (xor v100 v101) (xor v110 v111)) = false)
    (hnz : (v000 || v001 || v010 || v011 || v100 || v101 || v110 || v111) = true)
    (hann :
      ((rule false false false && v000) = false ∧ (rule false false true && v001) = false ∧
       (rule false true false && v010) = false ∧ (rule false true true && v011) = false ∧
       (rule true false false && v100) = false ∧ (rule true false true && v101) = false ∧
       (rule true true false && v110) = false ∧ (rule true true true && v111) = false) ∨
      ((!(rule false false false) && v000) = false ∧ (!(rule false false true) && v001) = false ∧
       (!(rule false true false) && v010) = false ∧ (!(rule false true true) && v011) = false ∧
       (!(rule true false false) && v100) = false ∧ (!(rule true false true) && v101) = false ∧
       (!(rule true true false) && v110) = false ∧ (!(rule true true true) && v111) = false)) :
    False := by
  have hv110 : v110 = xor (xor v000 v010) v100 := by
    revert h12; cases v000 <;> cases v010 <;> cases v100 <;> cases v110 <;> decide
  have hv101 : v101 = xor (xor v000 v001) v100 := by
    revert h13; cases v000 <;> cases v001 <;> cases v100 <;> cases v101 <;> decide
  have hv011 : v011 = xor (xor v000 v001) v010 := by
    revert h23; cases v000 <;> cases v001 <;> cases v010 <;> cases v011 <;> decide
  subst hv110; subst hv101; subst hv011
  have hv111 : v111 = xor (xor v001 v010) v100 := by
    revert h123; cases v000 <;> cases v001 <;> cases v010 <;> cases v100 <;> cases v111 <;> decide
  subst hv111
  revert hnz hann
  cases v000 <;> cases v001 <;> cases v010 <;> cases v100 <;> decide

private theorem not_hasAILe_one_one : ¬ HasAILe 1 1 (fun r => evol r 1 0) := by
  rintro ⟨g, h⟩
  have hdeg : HasDegLe 1 1 g := h.elim (fun h1 => h1.1) (fun h2 => h2.1)
  have hnz : ∃ r : Int → Bool, g r = true := h.elim (fun h1 => h1.2.1) (fun h2 => h2.2.1)
  have hloc : OriginLocal 1 (fun r _ => g r) := hdeg.1
  have hmk : ∀ r : Int → Bool, g r = g (mkCone3 (r (-1)) (r 0) (r 1)) := fun r =>
    hloc r (mkCone3 (r (-1)) (r 0) (r 1)) (fun j hj1 hj2 => by
      have hcases : j = -1 ∨ j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl | rfl <;> rfl)
  have hev1 : ∀ a b c : Bool, evol (mkCone3 a b c) 1 0 = rule a b c := fun a b c => by
    simp [evol, mkCone3]
  have h12 : xor (xor (g (mkCone3 false false false)) (g (mkCone3 false true false)))
                 (xor (g (mkCone3 true false false)) (g (mkCone3 true true false))) = false := by
    have hs := hdeg.2 (mkCone3 false false false) [-1, 0] (by decide)
      (fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega) (by decide)
    simp only [subcubeXorSum] at hs
    have e00 : g (setCell (setCell (mkCone3 false false false) (-1) false) 0 false) =
        g (mkCone3 false false false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e01 : g (setCell (setCell (mkCone3 false false false) (-1) false) 0 true) =
        g (mkCone3 false true false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e10 : g (setCell (setCell (mkCone3 false false false) (-1) true) 0 false) =
        g (mkCone3 true false false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e11 : g (setCell (setCell (mkCone3 false false false) (-1) true) 0 true) =
        g (mkCone3 true true false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    rwa [e00, e01, e10, e11] at hs
  have h13 : xor (xor (g (mkCone3 false false false)) (g (mkCone3 false false true)))
                 (xor (g (mkCone3 true false false)) (g (mkCone3 true false true))) = false := by
    have hs := hdeg.2 (mkCone3 false false false) [-1, 1] (by decide)
      (fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega) (by decide)
    simp only [subcubeXorSum] at hs
    have e00 : g (setCell (setCell (mkCone3 false false false) (-1) false) 1 false) =
        g (mkCone3 false false false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e01 : g (setCell (setCell (mkCone3 false false false) (-1) false) 1 true) =
        g (mkCone3 false false true) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e10 : g (setCell (setCell (mkCone3 false false false) (-1) true) 1 false) =
        g (mkCone3 true false false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e11 : g (setCell (setCell (mkCone3 false false false) (-1) true) 1 true) =
        g (mkCone3 true false true) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    rwa [e00, e01, e10, e11] at hs
  have h23 : xor (xor (g (mkCone3 false false false)) (g (mkCone3 false false true)))
                 (xor (g (mkCone3 false true false)) (g (mkCone3 false true true))) = false := by
    have hs := hdeg.2 (mkCone3 false false false) [0, 1] (by decide)
      (fun v hv => by simp at hv; rcases hv with rfl | rfl <;> omega) (by decide)
    simp only [subcubeXorSum] at hs
    have e00 : g (setCell (setCell (mkCone3 false false false) 0 false) 1 false) =
        g (mkCone3 false false false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e01 : g (setCell (setCell (mkCone3 false false false) 0 false) 1 true) =
        g (mkCone3 false false true) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e10 : g (setCell (setCell (mkCone3 false false false) 0 true) 1 false) =
        g (mkCone3 false true false) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    have e11 : g (setCell (setCell (mkCone3 false false false) 0 true) 1 true) =
        g (mkCone3 false true true) :=
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    rwa [e00, e01, e10, e11] at hs
  have h123 : xor (xor (xor (g (mkCone3 false false false)) (g (mkCone3 false false true)))
                       (xor (g (mkCone3 false true false)) (g (mkCone3 false true true))))
                  (xor (xor (g (mkCone3 true false false)) (g (mkCone3 true false true)))
                       (xor (g (mkCone3 true true false)) (g (mkCone3 true true true)))) = false := by
    have hs := hdeg.2 (mkCone3 false false false) [-1, 0, 1] (by decide)
      (fun v hv => by simp at hv; rcases hv with rfl | rfl | rfl <;> omega) (by decide)
    simp only [subcubeXorSum] at hs
    have eq3 : ∀ a b c : Bool,
        g (setCell (setCell (setCell (mkCone3 false false false) (-1) a) 0 b) 1 c) =
        g (mkCone3 a b c) := fun a b c =>
      hloc _ _ (fun j h1 h2 => by have : j = -1 ∨ j = 0 ∨ j = 1 := by omega
                                  rcases this with rfl | rfl | rfl <;> rfl)
    rwa [eq3 false false false, eq3 false false true, eq3 false true false, eq3 false true true,
         eq3 true false false, eq3 true false true, eq3 true true false, eq3 true true true] at hs
  have hnz_or : (g (mkCone3 false false false) || g (mkCone3 false false true) ||
                 g (mkCone3 false true false) || g (mkCone3 false true true) ||
                 g (mkCone3 true false false) || g (mkCone3 true false true) ||
                 g (mkCone3 true true false) || g (mkCone3 true true true)) = true := by
    obtain ⟨r, hr⟩ := hnz
    rw [hmk r] at hr
    cases h1 : r (-1) <;> cases h2 : r 0 <;> cases h3 : r 1 <;> rw [h1, h2, h3] at hr <;> simp [hr]
  have hann :
      ((rule false false false && g (mkCone3 false false false)) = false ∧
       (rule false false true && g (mkCone3 false false true)) = false ∧
       (rule false true false && g (mkCone3 false true false)) = false ∧
       (rule false true true && g (mkCone3 false true true)) = false ∧
       (rule true false false && g (mkCone3 true false false)) = false ∧
       (rule true false true && g (mkCone3 true false true)) = false ∧
       (rule true true false && g (mkCone3 true true false)) = false ∧
       (rule true true true && g (mkCone3 true true true)) = false) ∨
      ((!(rule false false false) && g (mkCone3 false false false)) = false ∧
       (!(rule false false true) && g (mkCone3 false false true)) = false ∧
       (!(rule false true false) && g (mkCone3 false true false)) = false ∧
       (!(rule false true true) && g (mkCone3 false true true)) = false ∧
       (!(rule true false false) && g (mkCone3 true false false)) = false ∧
       (!(rule true false true) && g (mkCone3 true false true)) = false ∧
       (!(rule true true false) && g (mkCone3 true true false)) = false ∧
       (!(rule true true true) && g (mkCone3 true true true)) = false) := by
    rcases h with hpos | hneg
    · left
      have ha : ∀ a b c : Bool, (rule a b c && g (mkCone3 a b c)) = false := fun a b c => by
        have h1 := hpos.2.2 (mkCone3 a b c); dsimp only at h1; rwa [hev1] at h1
      exact ⟨ha false false false, ha false false true, ha false true false, ha false true true,
             ha true false false, ha true false true, ha true true false, ha true true true⟩
    · right
      have ha : ∀ a b c : Bool, (!(rule a b c) && g (mkCone3 a b c)) = false := fun a b c => by
        have h1 := hneg.2.2 (mkCone3 a b c); dsimp only at h1; rwa [hev1] at h1
      exact ⟨ha false false false, ha false false true, ha false true false, ha false true true,
             ha true false false, ha true false true, ha true true false, ha true true true⟩
  exact no_deg1_annihilator_rule30_bool _ _ _ _ _ _ _ _ h12 h13 h23 h123 hnz_or hann

/-- Exact algebraic immunity calibration at `N = 1`: `evol · 1 0` admits a nonzero degree-2
annihilator on `[-1 .. 1]` and admits no nonzero degree-1 annihilator of either `evol · 1 0`
or its negation. -/
theorem apex_one_exact_ai_two :
    HasAILe 1 2 (fun r => evol r 1 0) ∧ ¬ HasAILe 1 1 (fun r => evol r 1 0) :=
  ⟨hasAILe_of_altStripe_collapse 1 1 true (by omega) (stripe_terminal_full 1), not_hasAILe_one_one⟩

end Ruliology.CellularAutomata.Rule30ApexSlopeSevenNinths
