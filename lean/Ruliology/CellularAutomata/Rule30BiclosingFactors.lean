module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30OverlappingFactors
public import Ruliology.CellularAutomata.Rule30ElementaryFactors
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift

/-!
# Alternating pullback and deck-map rigidity for right-closing factors of Rule 30

Structural rigidity and exclusion theorems for right-closing unit-stride Boolean sliding-block
observations `P : List Bool → Bool` of Rule 30 satisfying the deterministic factor kernel condition
`Rule30OverlappingFactors.Exact 1 w k d P` (`k ≥ 1`, arbitrary spatial shift `d : Int`, without
assuming locality of the induced target update):

1. `finite_window_alternates_back`: finite-window `T`-step backward rigidity of strictly
   alternating segments under Rule 30 (if `evol y T` alternates on cells `a` through `b` inclusive,
   i.e., `AlternatesOn (evol y T) a b`, then `y i = evol y T i` whenever `a ≤ i` and
   `i + 4 * T ≤ b`), giving a finite-window counterpart to the half-line alternating lemmas
   (`back`, `past`) in `Rule30ElementaryFactors`.
2. `biclosing_deck_fixes_white`: every local shift-commuting deck map `τ` (`OriginLocal r τ`,
   `ShiftCommutes τ`, `∀ x, Same 1 w P x (τ x)`) of a nonconstant `RightClosing` exact factor
   (`w ≥ 2`, `k ≥ 1`) fixes the all-white row: `τ (fun _ => false) = fun _ => false`.
3. `biclosing_complement_invariant_aut_not_factor`: for all widths `w ≥ 2`, lags `k ≥ 1`, shifts
   `d : Int`, and local shift-commuting automorphisms `M` with local shift-commuting inverse
   `MInv`, no `RightClosing` exact factor `P` represented as `P0 ∘ M` can be complement-invariant
   in `P0`.

When the observation `P` is reversible, `biclosing_deck_fixes_white` and
`biclosing_complement_invariant_aut_not_factor` add nothing, because the only map that preserves
the fibers of a reversible observation is the identity.

Relation to existing catalog modules: `Rule30OverlappingFactors.left_closing` proves that every
nonconstant `Exact 1 w k d P` observation (`k ≥ 1`) is left-closing, so under the hypotheses of
the deck-map theorems here, right-closing and biclosing coincide. `RightClosing` is a property of
the observation map `P` itself, whereas `Rule30ElementaryFactors.not_right_closing` concerns the
induced target update on the observed image; neither contains the other.

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BiclosingFactors
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30OverlappingFactors
  (Row strip Same jump Exact Nonconstant left_closing length_strip get_strip strip_eq)
open Ruliology.CellularAutomata.Rule30ElementaryFactors (West)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg ShiftCommutes OriginLocal)

/-! ## Section 1: Right-closing predicate and biclosing window disjointness -/

private def LeftClosing (w : Nat) (P : List Bool → Bool) : Prop :=
  ∀ x y : Row, Same 1 w P x y → (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y

/-- A unit-stride width-`w` rule `P` is right-closing if two rows in the same fiber that agree on
a western half-line (`West x y`) must coincide. -/
def RightClosing (w : Nat) (P : List Bool → Bool) : Prop :=
  ∀ x y : Row, Same 1 w P x y → West x y → x = y

private theorem biclosing_disjoint_windows
    (w : Nat) (hw : 1 ≤ w) (P : List Bool → Bool)
    (hLC : LeftClosing w P) (hRC : RightClosing w P)
    (x y : Row) (hSame : Same 1 w P x y) (hNe : x ≠ y) :
    ∀ m : Int, strip x m (w - 1) ≠ strip y m (w - 1) := by
  intro m hEq
  let z : Row := fun i => if i < m then x i else y i
  have hzx : ∀ i : Int, i < m + ((w - 1 : Nat) : Int) → z i = x i := by
    intro i hi
    dsimp only [z]
    split
    · rfl
    · next hge =>
      have hlen : (i - m).toNat < (strip x m (w - 1)).length := by rw [length_strip]; omega
      have hleny : (i - m).toNat < (strip y m (w - 1)).length := by rw [length_strip]; omega
      have hx := get_strip x m (w - 1) (i - m).toNat hlen
      have hy := get_strip y m (w - 1) (i - m).toNat hleny
      have hget : (strip x m (w - 1))[(i - m).toNat] = (strip y m (w - 1))[(i - m).toNat] := by
        simp only [hEq]
      have h1 : x (m + ((i - m).toNat : Int)) = y (m + ((i - m).toNat : Int)) := by
        rw [← hx, ← hy, hget]
      rw [show m + ((i - m).toNat : Int) = i by omega] at h1
      exact h1.symm
  have hzy : ∀ i : Int, m ≤ i → z i = y i := by
    intro i hi
    dsimp only [z]
    rw [ite_eq_right (by omega)]
  have hSame_zy : Same 1 w P z y := by
    intro k
    have hk1 : k * (1 : Nat) = k := by omega
    rw [hk1]
    by_cases hkm : k < m
    · have hst : strip z k w = strip x k w :=
        strip_eq k w (fun i _ hi => hzx i (by omega))
      rw [hst]
      simpa [hk1] using hSame k
    · have hst : strip z k w = strip y k w :=
        strip_eq k w (fun i hi _ => hzy i (by omega))
      rw [hst]
  have hSame_zx : Same 1 w P z x := fun k => (hSame_zy k).trans (hSame k).symm
  have hEq_zy : z = y := hLC z y hSame_zy ⟨m, hzy⟩
  have hEq_zx : z = x := hRC z x hSame_zx ⟨m - 1, fun i hi => hzx i (by omega)⟩
  exact hNe (hEq_zx.symm.trans hEq_zy)

/-! ## Section 2: Finite-window alternating backward rigidity -/

/-- `x` strictly alternates on the closed interval of cells `[a, b]` (cells `a` through `b`
inclusive): adjacent cells `i` and `i + 1` differ, `x (i + 1) = !(x i)`, for all `a ≤ i < b`. -/
def AlternatesOn (x : Row) (a b : Int) : Prop :=
  ∀ i : Int, a ≤ i → i < b → x (i + 1) = !(x i)

private def altBlock (m : Nat) : Row :=
  fun i => if 0 ≤ i ∧ i < (2 * m : Int) then decide (i % 2 = 1) else false

private theorem alt5_fix (a b c d' e f g : Bool)
    (h0 : rule b c d' = !rule a b c)
    (h1 : rule c d' e = !rule b c d')
    (h2 : rule d' e f = !rule c d' e)
    (h3 : rule e f g = !rule d' e f) :
    b = rule a b c := by
  revert a b c d' e f g
  decide +kernel

private theorem evol_succ_eq (x : Row) (t : Nat) (i : Int) :
    evol x (t + 1) i = rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) := rfl

private theorem finite_window_alternates_back_one (y : Row) (a b : Int)
    (hAlt : AlternatesOn (evol y 1) a b) :
    (∀ i : Int, a ≤ i → i + 4 ≤ b → y i = evol y 1 i) ∧
    AlternatesOn y a (b - 4) := by
  have hfix : ∀ i : Int, a ≤ i → i + 4 ≤ b → y i = evol y 1 i := by
    intro i hi1 hi2
    have h0 := hAlt i (by omega) (by omega)
    have h1 := hAlt (i + 1) (by omega) (by omega)
    have h2 := hAlt (i + 2) (by omega) (by omega)
    have h3 := hAlt (i + 3) (by omega) (by omega)
    have s0 : rule (y i) (y (i + 1)) (y (i + 2)) = !rule (y (i - 1)) (y i) (y (i + 1)) := by
      simpa only [evol_succ_eq, evol,
        show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega] using h0
    have s1 : rule (y (i + 1)) (y (i + 2)) (y (i + 3)) = !rule (y i) (y (i + 1)) (y (i + 2)) := by
      simpa only [evol_succ_eq, evol,
        show i + 1 + 1 = i + 2 by omega, show i + 2 - 1 = i + 1 by omega,
        show i + 2 + 1 = i + 3 by omega, show i + 1 - 1 = i by omega] using h1
    have s2 : rule (y (i + 2)) (y (i + 3)) (y (i + 4)) = !rule (y (i + 1)) (y (i + 2)) (y (i + 3)) := by
      simpa only [evol_succ_eq, evol,
        show i + 2 + 1 = i + 3 by omega, show i + 3 - 1 = i + 2 by omega,
        show i + 3 + 1 = i + 4 by omega, show i + 2 - 1 = i + 1 by omega] using h2
    have s3 : rule (y (i + 3)) (y (i + 4)) (y (i + 5)) = !rule (y (i + 2)) (y (i + 3)) (y (i + 4)) := by
      simpa only [evol_succ_eq, evol,
        show i + 3 + 1 = i + 4 by omega, show i + 4 - 1 = i + 3 by omega,
        show i + 4 + 1 = i + 5 by omega, show i + 3 - 1 = i + 2 by omega] using h3
    exact alt5_fix (y (i - 1)) (y i) (y (i + 1)) (y (i + 2)) (y (i + 3)) (y (i + 4)) (y (i + 5))
      s0 s1 s2 s3
  refine ⟨hfix, ?_⟩
  intro i hi1 hi2
  rw [hfix (i + 1) (by omega) (by omega), hfix i (by omega) (by omega)]
  exact hAlt i (by omega) (by omega)

/-- Finite-window `T`-step backward rigidity of strictly alternating segments under Rule 30:
if `evol y T` strictly alternates on cells `a` through `b` inclusive (`x (i + 1) = !(x i)` for all
`a ≤ i < b`), then `y i = evol y T i` whenever `a ≤ i` and `i + 4 * T ≤ b`. -/
theorem finite_window_alternates_back
    (y : Row) (T : Nat) (a b : Int)
    (hAlt : AlternatesOn (evol y T) a b) :
    ∀ i : Int, a ≤ i → i + 4 * (T : Int) ≤ b → y i = evol y T i := by
  induction T generalizing a b with
  | zero =>
    intro i _ _
    rfl
  | succ T ih =>
    have h1 : evol y (T + 1) = evol (evol y T) 1 := rfl
    rw [h1] at hAlt
    obtain ⟨hfix, hAltT⟩ := finite_window_alternates_back_one (evol y T) a b hAlt
    intro i hi1 hi2
    have hprev := ih a (b - 4) hAltT i (by omega) (by omega)
    have hstep := hfix i (by omega) (by omega)
    exact hprev.trans hstep

/-! ## Section 3: Deck-map fixation of the white row and complement-invariant automorphisms -/

private theorem altBlock_step_interior (m : Nat) (i : Int)
    (h1 : 1 ≤ i) (h2 : i + 1 < (2 * m : Int)) :
    rule (altBlock m (i - 1)) (altBlock m i) (altBlock m (i + 1)) = altBlock m i := by
  have hm : 0 ≤ i - 1 ∧ i - 1 < (2 * m : Int) := by omega
  have h0 : 0 ≤ i ∧ i < (2 * m : Int) := by omega
  have hp : 0 ≤ i + 1 ∧ i + 1 < (2 * m : Int) := by omega
  dsimp only [altBlock]
  rw [ite_eq_left hm, ite_eq_left h0, ite_eq_left hp]
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with hmod0 | hmod1
  · have hm1 : (i - 1) % 2 = 1 := by omega
    have hp1 : (i + 1) % 2 = 1 := by omega
    simp [hmod0, hm1, hp1, rule]
  · have hm0 : (i - 1) % 2 = 0 := by omega
    have hp0 : (i + 1) % 2 = 0 := by omega
    simp [hmod1, hm0, hp0, rule]

private theorem altBlock_evol_interior (m T : Nat) (hTm : T ≤ m) :
    ∀ i : Int, (T : Int) ≤ i → i ≤ (2 * m : Int) - 1 - (T : Int) →
      evol (altBlock m) T i = altBlock m i := by
  induction T with
  | zero => intro i _ _; rfl
  | succ T ih =>
    intro i hi1 hi2
    rw [evol_succ_eq]
    have hL := ih (by omega) (i - 1) (by omega) (by omega)
    have hM := ih (by omega) i (by omega) (by omega)
    have hR := ih (by omega) (i + 1) (by omega) (by omega)
    rw [hL, hM, hR]
    exact altBlock_step_interior m i (by omega) (by omega)

private theorem altBlock_evol_alternates (m T : Nat) (hTm : T ≤ m) :
    AlternatesOn (evol (altBlock m) T) (T : Int) ((2 * m : Int) - 1 - (T : Int)) := by
  intro i hi1 hi2
  rw [altBlock_evol_interior m T hTm (i + 1) (by omega) (by omega),
      altBlock_evol_interior m T hTm i (by omega) (by omega)]
  have h0 : 0 ≤ i ∧ i < (2 * m : Int) := by omega
  have h1 : 0 ≤ i + 1 ∧ i + 1 < (2 * m : Int) := by omega
  dsimp only [altBlock]
  rw [ite_eq_left h0, ite_eq_left h1]
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with hmod0 | hmod1
  · have hp1 : (i + 1) % 2 = 1 := by omega
    simp [hmod0, hp1]
  · have hp0 : (i + 1) % 2 = 0 := by omega
    simp [hmod1, hp0]

private theorem altBlock_evol_east_false (m T : Nat) :
    ∀ i : Int, (2 * m : Int) + (T : Int) ≤ i → evol (altBlock m) T i = false := by
  induction T with
  | zero =>
    intro i hi
    dsimp only [evol, altBlock]
    rw [ite_eq_right (by omega)]
  | succ T ih =>
    intro i hi
    rw [evol_succ_eq, ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    rfl

private theorem biclosing_zero_fiber_impossible
    (w k : Nat) (d : Int) (P : List Bool → Bool)
    (hw : 2 ≤ w) (hk : 1 ≤ k)
    (nc : Nonconstant w P) (hEx : Exact 1 w k d P)
    (hRC : RightClosing w P)
    (m : Nat) (hm : 6 * k + w - 1 ≤ 2 * m)
    (v : Row) (hNe : v ≠ altBlock m) (hSame : Same 1 w P (altBlock m) v)
    (M_east : Int) (hZero : ∀ i : Int, M_east ≤ i → evol v k i = false) :
    False := by
  have hkm : k ≤ m := by omega
  have hSameK : Same 1 w P (jump k d (altBlock m)) (jump k d v) := hEx (altBlock m) v hSame
  let B : Int := max ((2 * m : Int) + (k : Int)) M_east
  have hRightJ : ∀ i : Int, B - d ≤ i →
      jump k d (altBlock m) i = jump k d v i := by
    intro i hi
    dsimp only [jump]
    have h1 : (2 * m : Int) + (k : Int) ≤ i + d := by omega
    have h2 : M_east ≤ i + d := by omega
    rw [altBlock_evol_east_false m k (i + d) h1, hZero (i + d) h2]
  have hEqJump : jump k d (altBlock m) = jump k d v :=
    left_closing (by omega) hk hEx nc hSameK (B - d) hRightJ
  have hEqEvol : evol (altBlock m) k = evol v k := by
    funext i
    have h := congrFun hEqJump (i - d)
    dsimp only [jump] at h
    rw [show i - d + d = i by omega] at h
    exact h
  have hAltV : AlternatesOn (evol v k) (k : Int) ((2 * m : Int) - 1 - (k : Int)) := by
    rw [← hEqEvol]
    exact altBlock_evol_alternates m k hkm
  have hv_back : ∀ i : Int, (k : Int) ≤ i → i + 4 * (k : Int) ≤ (2 * m : Int) - 1 - (k : Int) →
      v i = altBlock m i := by
    intro i hi1 hi2
    have h1 := finite_window_alternates_back v k (k : Int) ((2 * m : Int) - 1 - (k : Int)) hAltV i hi1 hi2
    rw [h1, ← hEqEvol]
    exact altBlock_evol_interior m k hkm i (by omega) (by omega)
  have hStripEq : strip (altBlock m) (k : Int) (w - 1) = strip v (k : Int) (w - 1) :=
    strip_eq (k : Int) (w - 1) (fun i hi1 hi2 => (hv_back i (by omega) (by omega)).symm)
  have hLC : LeftClosing w P := fun x y hS ⟨b, hb⟩ => left_closing (by omega) hk hEx nc hS b hb
  exact biclosing_disjoint_windows w (by omega) P hLC hRC (altBlock m) v hSame hNe.symm (k : Int) hStripEq

private theorem local_at {r : Nat} {F : Row → Row}
    (hLoc : OriginLocal r F) (hShift : ShiftCommutes F)
    (x y : Row) (p : Int)
    (h : ∀ j : Int, p - (r : Int) ≤ j → j ≤ p + (r : Int) → x j = y j) :
    F x p = F y p := by
  have h1 : F x p = F (shiftCfg p x) 0 := by
    have hs := hShift p x 0
    simp only [shiftCfg, Int.zero_add] at hs
    exact hs.symm
  have h2 : F y p = F (shiftCfg p y) 0 := by
    have hs := hShift p y 0
    simp only [shiftCfg, Int.zero_add] at hs
    exact hs.symm
  rw [h1, h2]
  exact hLoc (shiftCfg p x) (shiftCfg p y) (fun j hj1 hj2 => by
    simp only [shiftCfg]
    exact h (j + p) (by omega) (by omega))

private theorem evol_ones_eq_zero (k : Nat) (hk : 1 ≤ k) :
    evol (fun _ => true) k = fun _ => false := by
  cases k with
  | zero => omega
  | succ k' =>
    have h1 : evol (fun _ => true) 1 = fun _ => false := by funext i; rfl
    have h0 : ∀ n : Nat, evol (fun _ => false) n = fun _ => false := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => funext i; rw [evol_succ_eq, ih]; rfl
    rw [show k' + 1 = 1 + k' by omega, ← Rule30FiniteRoots.evol_add, h1, h0 k']

private theorem shift_comm_const (M : Row → Row) (hShift : ShiftCommutes M) (c : Bool) :
    ∀ i : Int, M (fun _ => c) i = M (fun _ => c) 0 := by
  intro i
  have hs := hShift i (fun _ => c) 0
  have hc : shiftCfg i (fun _ => c) = fun _ => c := rfl
  simp only [hc, shiftCfg, Int.zero_add] at hs
  exact hs.symm

/-- Every local shift-commuting deck map `τ` (`OriginLocal r τ`, `ShiftCommutes τ`,
`∀ x, Same 1 w P x (τ x)`) of a nonconstant `RightClosing` exact factor `Exact 1 w k d P`
(`w ≥ 2`, `k ≥ 1`) fixes the all-white row: `τ (fun _ => false) = fun _ => false`.
When `P` is reversible, the only map preserving its fibers is the identity, so this adds nothing. -/
theorem biclosing_deck_fixes_white
    (w k : Nat) (d : Int) (P : List Bool → Bool)
    (hw : 2 ≤ w) (hk : 1 ≤ k)
    (nc : Nonconstant w P) (hEx : Exact 1 w k d P)
    (hRC : RightClosing w P)
    (r : Nat) (τ : Row → Row)
    (hLoc : OriginLocal r τ)
    (hShift : ShiftCommutes τ)
    (hDeck : ∀ x : Row, Same 1 w P x (τ x)) :
    τ (fun _ => false) = fun _ => false := by
  have hconst := shift_comm_const τ hShift false
  cases h0 : τ (fun _ => false) 0 with
  | false =>
    funext i; rw [hconst i, h0]
  | true =>
    exfalso
    have htau1 : τ (fun _ => false) = fun _ => true := by funext i; rw [hconst i, h0]
    let m : Nat := (6 * k + w) / 2 + 1
    have hm : 6 * k + w - 1 ≤ 2 * m := by omega
    let v : Row := τ (altBlock m)
    let B0 : Int := (2 * m : Int) + (r : Int)
    have hv_east : ∀ i : Int, B0 ≤ i → v i = true := by
      intro i hi
      have hloc := local_at hLoc hShift (altBlock m) (fun _ => false) i (fun j hj1 _ => by
        dsimp only [altBlock]; rw [ite_eq_right (by omega)])
      dsimp only [v]; rw [hloc, htau1]
    have hNe : v ≠ altBlock m := by
      intro heq
      have hv_i : v B0 = true := hv_east B0 (Int.le_refl B0)
      have ha_i : altBlock m B0 = false := by dsimp only [altBlock]; rw [ite_eq_right (by omega)]
      have h := congrFun heq B0
      rw [hv_i, ha_i] at h
      cases h
    have hZeroV : ∀ i : Int, B0 + (k : Int) ≤ i → evol v k i = false := by
      intro i hi
      have hcone : evol v k i = evol (fun _ => true) k i :=
        Rule30LightCone.evol_window (fun q hq1 _ => hv_east q (by omega))
      rw [hcone, evol_ones_eq_zero k hk]
    exact biclosing_zero_fiber_impossible w k d P hw hk nc hEx hRC
      m hm v hNe (hDeck (altBlock m)) (B0 + (k : Int)) hZeroV

private theorem strip_map_not (x : Row) (a : Int) (n : Nat) :
    strip (fun i => !(x i)) a n = (strip x a n).map not := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [strip, List.map_cons]
    rw [ih (a + 1)]

/-- For all widths `w ≥ 2`, lags `k ≥ 1`, shifts `d : Int`, and local shift-commuting
automorphisms `M` with local shift-commuting inverse `MInv`, no `RightClosing` exact factor `P`
represented as `P0 ∘ M` can be complement-invariant in `P0`. When `P` is reversible, the only
fiber-preserving map is the identity, so this adds nothing. -/
theorem biclosing_complement_invariant_aut_not_factor
    (w0 w k : Nat) (d : Int) (P0 P : List Bool → Bool)
    (hw : 2 ≤ w) (hk : 1 ≤ k)
    (rM rI : Nat) (M MInv : Row → Row)
    (hLocM : OriginLocal rM M)
    (hShiftM : ShiftCommutes M)
    (hLocI : OriginLocal rI MInv)
    (hShiftI : ShiftCommutes MInv)
    (hLeftInv : ∀ x : Row, MInv (M x) = x)
    (hRightInv : ∀ y : Row, M (MInv y) = y)
    (hCompInv : ∀ u : List Bool, u.length = w0 → P0 (u.map not) = P0 u)
    (hRep : ∀ (x : Row) (i : Int), P (strip x i w) = P0 (strip (M x) i w0))
    (nc : Nonconstant w P)
    (hEx : Exact 1 w k d P)
    (hRC : RightClosing w P) :
    False := by
  let τ : Row → Row := fun x => MInv (fun i => !(M x i))
  have hShiftTau : ShiftCommutes τ := by
    intro s x i
    dsimp only [τ]
    have hnot : (fun j => !(M (shiftCfg s x) j)) = shiftCfg s (fun j => !(M x j)) := by
      funext j; rw [hShiftM s x j]; rfl
    rw [hnot, hShiftI s (fun j => !(M x j)) i]
  have hLocTau : OriginLocal (rI + rM) τ := by
    intro x y hxy
    dsimp only [τ]
    apply hLocI (fun i => !(M x i)) (fun i => !(M y i))
    intro q hq1 hq2
    congr 1
    exact local_at hLocM hShiftM x y q (fun j hj1 hj2 => hxy j (by omega) (by omega))
  have hDeck : ∀ x : Row, Same 1 w P x (τ x) := by
    intro x i
    have hi1 : i * (1 : Nat) = i := by omega
    rw [hi1, hRep x i, hRep (τ x) i]
    have hMtau : M (τ x) = fun j => !(M x j) := hRightInv (fun j => !(M x j))
    rw [hMtau, strip_map_not, hCompInv (strip (M x) i w0) (length_strip (M x) i w0)]
  have hM0_const := shift_comm_const M hShiftM false
  have hM1_const := shift_comm_const M hShiftM true
  have hM01_ne : M (fun _ => false) 0 ≠ M (fun _ => true) 0 := by
    intro heq
    have hrow : M (fun _ => false) = M (fun _ => true) := by
      funext i; rw [hM0_const i, hM1_const i, heq]
    have hinv := congrArg MInv hrow
    rw [hLeftInv, hLeftInv] at hinv
    have h0 := congrFun hinv 0
    cases h0
  have hNotM0 : (fun i => !(M (fun _ => false) i)) = M (fun _ => true) := by
    funext i
    rw [hM0_const i, hM1_const i]
    cases h0 : M (fun _ => false) 0 <;> cases h1 : M (fun _ => true) 0 <;> simp_all
  have hTau0 : τ (fun _ => false) = fun _ => true := by
    change MInv (fun i => !(M (fun _ => false) i)) = fun _ => true
    rw [hNotM0, hLeftInv]
  have hFix := biclosing_deck_fixes_white w k d P hw hk nc hEx hRC
    (rI + rM) τ hLocTau hShiftTau hDeck
  have h0 := congrFun (hTau0.symm.trans hFix) 0
  cases h0

end Ruliology.CellularAutomata.Rule30BiclosingFactors
