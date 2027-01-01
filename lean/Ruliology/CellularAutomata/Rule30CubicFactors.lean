module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30PermutiveFactors
public import Ruliology.CellularAutomata.Rule30QuadraticFactors
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30AlgebraicDegree

/-!
# Cubic reversible factors, sharpness of quadratic left-closing, and left-permutive degree gaps for Rule 30

Structural theory of local Boolean factors of Rule 30 (`Rule30Realization.evol`) beyond
algebraic normal form (ANF) degree two, building on `Rule30QuadraticFactors`,
`Rule30PermutiveFactors`, and `Rule30AlgebraicDegree`:

1. Reversible factor closure (`reversible_is_local_factor`, `reversible_comp_local_factor`):
   every shift-commuting local map `M` with a shift-commuting local left inverse `Minv` is a local
   factor of `evol · k` for every `k`, and composing `M` with any shift-commuting local factor `pi`
   at lag `k` preserves the local factor property.
2. Infinite cubic reversible non-iterate family (`pattRule`, `patt_involutive_shift`,
   `patt_cubic_non_iterate_factor`, `quadratic_left_closing_not_cubic`): for every spacing `s ≥ 1`,
   lag `k ≥ 1`, and `q0 : Bool`, the width-`(3 * s + 1)` rule
   `u ↦ xor (xor (u s) (u 0 && !(u (2 * s)) && u (3 * s))) q0` has minimal span, exact ANF degree
   3 (`HasDegreeAtMost 3` and `¬ HasDegreeAtMostTwo`, equivalent to `¬ HasDegreeAtMost 2` by
   `hasDegreeAtMost_two_iff`), is reversible with local shift-commuting
   inverse `pattInv s q0` (involutive up to shift `2 * s` for `q0 = false`), is not left-permutive,
   is a local factor of `evol · k`, and is not equal to any shifted Rule 30 iterate
   `fun x i => xor (evol x t (i + t)) c`. Taking `s = 1` shows that
   `Rule30QuadraticFactors.quadratic_left_closing_imp_left_permutive` and
   `Rule30QuadraticFactors.quadratic_all_width_all_lag_factor_classification` are sharp at degree 2
   and fail at degree 3.
3. Left-permutive cubic classification and all-degree gap (`evol_two_exact_degree_three`,
   `left_permutive_cubic_factor_classification`, `shifted_iterate_le_two_is_cubic_factor`,
   `left_permutive_degree_factor_classification`, `no_left_permutive_even_degree_ge_four`):
   bridging iterated discrete Boolean derivatives `iterBoolDeriv` with
   `Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n` shows that `evolRule t q0` has exact ANF
   degree `1` at `t = 0`, `2` at `t = 1`, and `2 * t - 1` for every `t ≥ 2` (in particular exact
   degree 3 at `t = 2`). Combining with `Rule30PermutiveFactors.permutive_all_lag_classification`,
   the minimal-span left-permutive local factors of `evol · k` (`k ≥ 1`) of ANF degree at most 3
   are exactly the shifted iterates `xor (evol x t (i + t)) q0` with `t ≤ 2`, and no minimal-span
   left-permutive local factor has exact even ANF degree `d ≥ 4`.

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CubicFactors
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone
  (evol_window evol_const_false evol_flip_leftmost evol_flip_rightmost_iff)
open Ruliology.CellularAutomata.Rule30AffineFactors (PiB MinimalSpan)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg ShiftCommutes OriginLocal)
open Ruliology.CellularAutomata.Rule30PermutiveFactors
  (IsLeftPermutive permutive_all_lag_classification shifted_iterate_is_local_factor)
open Ruliology.CellularAutomata.Rule30QuadraticFactors
  (flipAtFin boolDeriv HasDegreeAtMostTwo flipAtFin_comm boolDeriv_comm)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell DistinctList subcubeXorSum)
open Ruliology.CellularAutomata.Rule30AlgebraicDegree (coneVarsDesc rule30_exact_anf_degree_all_n)

/-! ## Section 1: General ANF degree and discrete Boolean derivatives -/

/-- Iterated discrete Boolean derivative of a width-`w` rule along a list of coordinates. -/
def iterBoolDeriv (w : Nat) : List (Fin w) → ((Fin w → Bool) → Bool) → (Fin w → Bool) → Bool
  | [], Phi => Phi
  | i :: is, Phi => boolDeriv w i (iterBoolDeriv w is Phi)

/-- A width-`w` Boolean rule `Phi` has algebraic normal form (ANF) degree at most `d` if every
`(d + 1)`-order discrete Boolean derivative along distinct coordinates vanishes identically. -/
def HasDegreeAtMost (d w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∀ (coords : List (Fin w)), DistinctList coords → coords.length = d + 1 →
    ∀ u : Fin w → Bool, iterBoolDeriv w coords Phi u = false

/-- The single-coordinate Boolean derivative distributes over XOR. -/
theorem boolDeriv_xor (w : Nat) (i : Fin w) (f g : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    boolDeriv w i (fun v => xor (f v) (g v)) u = xor (boolDeriv w i f u) (boolDeriv w i g u) := by
  unfold boolDeriv
  dsimp only
  cases f u <;> cases g u <;> cases f (flipAtFin w i u) <;> cases g (flipAtFin w i u) <;> rfl

/-- Iterated Boolean derivatives distribute over XOR. -/
theorem iterBoolDeriv_xor (w : Nat) (coords : List (Fin w)) (f g : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    iterBoolDeriv w coords (fun v => xor (f v) (g v)) u =
      xor (iterBoolDeriv w coords f u) (iterBoolDeriv w coords g u) := by
  induction coords generalizing u with
  | nil => rfl
  | cons i is ih =>
    change boolDeriv w i (iterBoolDeriv w is (fun v => xor (f v) (g v))) u = _
    have hfun : iterBoolDeriv w is (fun v => xor (f v) (g v)) =
        fun v => xor (iterBoolDeriv w is f v) (iterBoolDeriv w is g v) :=
      funext ih
    rw [hfun, boolDeriv_xor]
    rfl

/-- Any nonempty iterated Boolean derivative of a constant function is identically `false`. -/
theorem iterBoolDeriv_const (w : Nat) (coords : List (Fin w)) (hne : coords ≠ [])
    (c : Bool) (u : Fin w → Bool) :
    iterBoolDeriv w coords (fun _ => c) u = false := by
  induction coords generalizing u with
  | nil => exact False.elim (hne rfl)
  | cons i is ih =>
    cases is with
    | nil =>
      change xor c c = false
      exact Bool.xor_self c
    | cons j js =>
      have hfun : iterBoolDeriv w (j :: js) (fun _ => c) = fun _ => false :=
        funext (ih (by simp))
      change boolDeriv w i (iterBoolDeriv w (j :: js) (fun _ => c)) u = false
      rw [hfun]
      rfl

/-- XORing with a constant does not change any nonempty iterated Boolean derivative. -/
theorem iterBoolDeriv_xor_const (w : Nat) (coords : List (Fin w)) (hne : coords ≠ [])
    (f : (Fin w → Bool) → Bool) (c : Bool) (u : Fin w → Bool) :
    iterBoolDeriv w coords (fun v => xor (f v) c) u = iterBoolDeriv w coords f u := by
  rw [iterBoolDeriv_xor, iterBoolDeriv_const w coords hne c u, Bool.xor_false]

private theorem iterBoolDeriv_comm_head (w : Nat) (a b : Fin w) (is : List (Fin w))
    (f : (Fin w → Bool) → Bool) (u : Fin w → Bool) :
    iterBoolDeriv w (a :: b :: is) f u = iterBoolDeriv w (b :: a :: is) f u :=
  boolDeriv_comm w a b (iterBoolDeriv w is f) u

/-- If `f` is independent of a coordinate appearing in `coords`, the iterated derivative vanishes. -/
theorem iterBoolDeriv_zero_of_indep (w : Nat) (coords : List (Fin w))
    (f : (Fin w → Bool) → Bool) (k : Fin w) (hk : k ∈ coords)
    (hind : ∀ v, f (flipAtFin w k v) = f v) (u : Fin w → Bool) :
    iterBoolDeriv w coords f u = false := by
  induction coords generalizing u with
  | nil => cases hk
  | cons i is ih =>
    rcases List.mem_cons.mp hk with rfl | hmem
    · have hinner : ∀ v, iterBoolDeriv w is f (flipAtFin w k v) = iterBoolDeriv w is f v := by
        clear u ih hk
        induction is with
        | nil => exact hind
        | cons j js ihj =>
          intro v
          change xor (iterBoolDeriv w js f (flipAtFin w k v))
                     (iterBoolDeriv w js f (flipAtFin w j (flipAtFin w k v))) =
                 xor (iterBoolDeriv w js f v)
                     (iterBoolDeriv w js f (flipAtFin w j v))
          rw [flipAtFin_comm w j k v, ihj v, ihj (flipAtFin w j v)]
      change xor (iterBoolDeriv w is f u) (iterBoolDeriv w is f (flipAtFin w k u)) = false
      rw [hinner u, Bool.xor_self]
    · change xor (iterBoolDeriv w is f u) (iterBoolDeriv w is f (flipAtFin w i u)) = false
      rw [ih hmem u, ih hmem (flipAtFin w i u)]
      rfl

/-- ANF degree bounds are monotone in the degree `d`. -/
theorem hasDegreeAtMost_mono {d d' w : Nat} {Phi : (Fin w → Bool) → Bool}
    (hle : d ≤ d') (hDeg : HasDegreeAtMost d w Phi) :
    HasDegreeAtMost d' w Phi := by
  have hstep : ∀ k : Nat, HasDegreeAtMost k w Phi → HasDegreeAtMost (k + 1) w Phi := by
    intro k hk coords hd hlen u
    cases coords with
    | nil => simp at hlen
    | cons i is =>
      cases hd with
      | cons _ hdis =>
        have his_len : is.length = k + 1 := by simp at hlen; omega
        change xor (iterBoolDeriv w is Phi u) (iterBoolDeriv w is Phi (flipAtFin w i u)) = false
        rw [hk is hdis his_len u, hk is hdis his_len (flipAtFin w i u)]
        rfl
  obtain ⟨m, rfl⟩ : ∃ m : Nat, d' = d + m := ⟨d' - d, by omega⟩
  clear hle
  induction m with
  | zero => exact hDeg
  | succ m ih => exact hstep (d + m) ih

/-- `HasDegreeAtMost 2` coincides with `Rule30QuadraticFactors.HasDegreeAtMostTwo`. -/
theorem hasDegreeAtMost_two_iff (w : Nat) (Phi : (Fin w → Bool) → Bool) :
    HasDegreeAtMost 2 w Phi ↔ HasDegreeAtMostTwo w Phi := by
  constructor
  · intro h i1 i2 i3 h12 h23 u
    have hd : DistinctList [i1, i2, i3] := by
      refine .cons ?_ (.cons ?_ (.cons (by simp) .nil))
      · intro hm
        rcases List.mem_cons.mp hm with h1 | hm2
        · have := congrArg Fin.val h1; omega
        · rcases List.mem_cons.mp hm2 with h2 | hm3
          · have := congrArg Fin.val h2; omega
          · cases hm3
      · intro hm
        rcases List.mem_cons.mp hm with h2 | hm3
        · have := congrArg Fin.val h2; omega
        · cases hm3
    exact h [i1, i2, i3] hd rfl u
  · intro h coords hd hlen u
    rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, hd2⟩
      rcases hd2 with _ | ⟨hb, _⟩
      have hab : a.val ≠ b.val := fun heq => ha (List.mem_cons.mpr (Or.inl (Fin.ext heq)))
      have hac : a.val ≠ c.val := fun heq =>
        ha (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext heq)))))
      have hbc : b.val ≠ c.val := fun heq => hb (List.mem_cons.mpr (Or.inl (Fin.ext heq)))
      have hswap23 : ∀ x y z : Fin w,
          iterBoolDeriv w [x, y, z] Phi u = iterBoolDeriv w [x, z, y] Phi u := by
        intro x y z
        change boolDeriv w x (boolDeriv w y (boolDeriv w z Phi)) u =
               boolDeriv w x (boolDeriv w z (boolDeriv w y Phi)) u
        congr 1; funext v; exact boolDeriv_comm w y z Phi v
      by_cases h1 : a.val < b.val
      · by_cases h2 : b.val < c.val
        · exact h a b c h1 h2 u
        · by_cases h3 : a.val < c.val
          · rw [hswap23 a b c]; exact h a c b h3 (by omega) u
          · rw [hswap23 a b c, iterBoolDeriv_comm_head w a c [b]]
            exact h c a b (by omega) h1 u
      · by_cases h2 : a.val < c.val
        · rw [iterBoolDeriv_comm_head w a b [c]]
          exact h b a c (by omega) h2 u
        · by_cases h3 : b.val < c.val
          · rw [iterBoolDeriv_comm_head w a b [c], hswap23 b a c]
            exact h b c a h3 (by omega) u
          · rw [iterBoolDeriv_comm_head w a b [c], hswap23 b a c, iterBoolDeriv_comm_head w b c [a]]
            exact h c b a (by omega) (by omega) u
    · simp at hlen

/-! ## Section 2: Reversible factor closure -/

private theorem shiftCfg_add (d1 d2 : Int) (x : Int → Bool) :
    shiftCfg d1 (shiftCfg d2 x) = shiftCfg (d1 + d2) x := by
  funext i; unfold shiftCfg; congr 1; omega

private theorem shiftCfg_zero (x : Int → Bool) : shiftCfg 0 x = x := by
  funext i; unfold shiftCfg; simp

private theorem evol_shift_comm (k : Nat) : ShiftCommutes (fun x => evol x k) := by
  intro d x i
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    change rule (evol (shiftCfg d x) k (i - 1))
                (evol (shiftCfg d x) k i)
                (evol (shiftCfg d x) k (i + 1)) =
           rule (evol x k (i + d - 1))
                (evol x k (i + d))
                (evol x k (i + d + 1))
    have h1 := ih (i - 1)
    have h2 := ih i
    have h3 := ih (i + 1)
    dsimp only [shiftCfg] at h1 h2 h3
    rw [h1, h2, h3]
    rw [show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]

private theorem evol_originLocal (k : Nat) : OriginLocal k (fun x => evol x k) := by
  intro x y hag
  exact evol_window (fun q h1 h2 => hag q (by omega) (by omega))

/-- Shift-commutation and radius-`r` locality at the origin imply locality at every site `i`. -/
theorem local_at_site {r : Nat} {F : (Int → Bool) → (Int → Bool)}
    (hSC : ShiftCommutes F) (hLoc : OriginLocal r F)
    {x y : Int → Bool} (i : Int)
    (hag : ∀ j : Int, i - (r : Int) ≤ j → j ≤ i + (r : Int) → x j = y j) :
    F x i = F y i := by
  have hx : F x i = F (shiftCfg i x) 0 := by
    have h := hSC i x 0
    unfold shiftCfg at h
    rw [Int.zero_add] at h
    exact h.symm
  have hy : F y i = F (shiftCfg i y) 0 := by
    have h := hSC i y 0
    unfold shiftCfg at h
    rw [Int.zero_add] at h
    exact h.symm
  rw [hx, hy]
  apply hLoc
  intro j hj1 hj2
  unfold shiftCfg
  exact hag (j + i) (by omega) (by omega)

/-- Composition of two shift-commuting maps commutes with shifts. -/
theorem shiftCommutes_comp {F H : (Int → Bool) → (Int → Bool)}
    (hF : ShiftCommutes F) (hH : ShiftCommutes H) :
    ShiftCommutes (fun x => F (H x)) := by
  intro d x i
  dsimp only
  have hHd : H (shiftCfg d x) = shiftCfg d (H x) := funext (hH d x)
  rw [hHd]
  exact hF d (H x) i

/-- Composition of origin-local maps with a shift-commuting inner map has additive radius. -/
theorem originLocal_comp {rF rH : Nat} {F H : (Int → Bool) → (Int → Bool)}
    (hLocF : OriginLocal rF F) (hSH : ShiftCommutes H) (hLocH : OriginLocal rH H) :
    OriginLocal (rF + rH) (fun x => F (H x)) := by
  intro x y hag
  apply hLocF
  intro j hj1 hj2
  exact local_at_site hSH hLocH j (fun q hq1 hq2 => hag q (by omega) (by omega))

/-- Reversible factor closure: every shift-commuting local map `M` with a shift-commuting local
left inverse `Minv` is a local factor of `evol · k` for every lag `k`, with shift-commuting update
of radius `rM + k + rInv`. -/
theorem reversible_is_local_factor
    (rM rInv k : Nat)
    (M Minv : (Int → Bool) → (Int → Bool))
    (hSCM : ShiftCommutes M) (hLocM : OriginLocal rM M)
    (hSCInv : ShiftCommutes Minv) (hLocInv : OriginLocal rInv Minv)
    (hLeftInv : ∀ x : Int → Bool, Minv (M x) = x) :
    ∃ G : (Int → Bool) → (Int → Bool),
      ShiftCommutes G ∧ OriginLocal (rM + k + rInv) G ∧
      ∀ x : Int → Bool, M (evol x k) = G (M x) := by
  let G : (Int → Bool) → (Int → Bool) := fun y => M (evol (Minv y) k)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact shiftCommutes_comp hSCM (shiftCommutes_comp (evol_shift_comm k) hSCInv)
  · have hInnerSC : ShiftCommutes (fun y => evol (Minv y) k) :=
      shiftCommutes_comp (evol_shift_comm k) hSCInv
    have hInnerLoc : OriginLocal (k + rInv) (fun y => evol (Minv y) k) :=
      originLocal_comp (evol_originLocal k) hSCInv hLocInv
    have hComp := originLocal_comp hLocM hInnerSC hInnerLoc
    rwa [← Nat.add_assoc] at hComp
  · intro x
    dsimp only [G]
    rw [hLeftInv x]

/-- Composition closure under reversible post-processing: if `pi` is a shift-commuting local factor
of `evol · k` under an update `G` (`OriginLocal rG G`), and `M` is a shift-commuting local map
with a shift-commuting local left inverse `Minv`, then `fun x => M (pi x)` is also a local factor
of `evol · k` with shift-commuting update of radius `rM + rG + rInv`. -/
theorem reversible_comp_local_factor
    (rM rInv rG k : Nat)
    (M Minv pi G : (Int → Bool) → (Int → Bool))
    (hSCM : ShiftCommutes M) (hLocM : OriginLocal rM M)
    (hSCInv : ShiftCommutes Minv) (hLocInv : OriginLocal rInv Minv)
    (hLeftInv : ∀ y : Int → Bool, Minv (M y) = y)
    (hSCpi : ShiftCommutes pi)
    (hLocG : OriginLocal rG G)
    (hFac : ∀ x : Int → Bool, pi (evol x k) = G (pi x)) :
    ∃ G' : (Int → Bool) → (Int → Bool),
      ShiftCommutes G' ∧ OriginLocal (rM + rG + rInv) G' ∧
      ∀ x : Int → Bool, M (pi (evol x k)) = G' (M (pi x)) := by
  let Gsh : (Int → Bool) → (Int → Bool) := fun y i => G (shiftCfg i y) 0
  have hSCGsh : ShiftCommutes Gsh := by
    intro d y i
    dsimp only [Gsh, shiftCfg]
    rw [shiftCfg_add]
  have hLocGsh : OriginLocal rG Gsh := by
    intro y1 y2 hag
    dsimp only [Gsh]
    rw [shiftCfg_zero, shiftCfg_zero]
    exact hLocG y1 y2 hag
  have hFacSh : ∀ x : Int → Bool, pi (evol x k) = Gsh (pi x) := by
    intro x
    funext i
    dsimp only [Gsh]
    have h1 : shiftCfg i (pi x) = pi (shiftCfg i x) := (funext (hSCpi i x)).symm
    rw [h1, ← congrFun (hFac (shiftCfg i x)) 0]
    have h2 : evol (shiftCfg i x) k = shiftCfg i (evol x k) := funext (evol_shift_comm k i x)
    rw [h2, hSCpi i (evol x k) 0]
    unfold shiftCfg
    rw [Int.zero_add]
  let G' : (Int → Bool) → (Int → Bool) := fun z => M (Gsh (Minv z))
  refine ⟨G', ?_, ?_, ?_⟩
  · exact shiftCommutes_comp hSCM (shiftCommutes_comp hSCGsh hSCInv)
  · have hInnerSC : ShiftCommutes (fun z => Gsh (Minv z)) :=
      shiftCommutes_comp hSCGsh hSCInv
    have hInnerLoc : OriginLocal (rG + rInv) (fun z => Gsh (Minv z)) :=
      originLocal_comp hLocGsh hSCInv hLocInv
    have hComp := originLocal_comp hLocM hInnerSC hInnerLoc
    rwa [← Nat.add_assoc] at hComp
  · intro x
    dsimp only [G']
    rw [hLeftInv (pi x), ← hFacSh x]

/-! ## Section 3: Infinite Patt cubic reversible non-iterate family and degree-2 sharpness -/

/-- Patt's cubic reversible local rule of spacing `s` on width `3 * s + 1`:
`u ↦ u_s ⊕ (u_0 ∧ ¬u_{2s} ∧ u_{3s}) ⊕ q0`. -/
def pattRule (s : Nat) (q0 : Bool) (u : Fin (3 * s + 1) → Bool) : Bool :=
  xor (xor (u ⟨s, by omega⟩)
           (u ⟨0, by omega⟩ && !(u ⟨2 * s, by omega⟩) && u ⟨3 * s, by omega⟩)) q0

/-- Explicit two-sided local inverse of `PiB 1 (pattRule s q0)`, shifting left by `2 * s` after
removing the Boolean offset `q0`. -/
def pattInv (s : Nat) (q0 : Bool) (y : Int → Bool) (i : Int) : Bool :=
  PiB 1 (pattRule s false) (fun j => xor (y j) q0) (i - (2 * s : Int))

private theorem patt_seven_bit_identity (a b c d e f h : Bool) :
    let y0 := xor b (a && !c && d)
    let y2 := xor d (c && !e && f)
    let y3 := xor e (d && !f && h)
    (y0 && !y2 && y3) = (b && !d && e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases h <;> rfl

/-- For `q0 = false`, `PiB 1 (pattRule s false)` is involutive up to spatial shift `2 * s`. -/
theorem patt_involutive_shift (s : Nat) (x : Int → Bool) (i : Int) :
    PiB 1 (pattRule s false) (PiB 1 (pattRule s false) x) i = x (i + (2 * s : Int)) := by
  have hpi : ∀ (z : Int → Bool) (p : Int),
      PiB 1 (pattRule s false) z p =
        xor (z (p + (s : Int))) (z p && !(z (p + (2 * s : Int))) && z (p + (3 * s : Int))) := by
    intro z p
    unfold PiB pattRule
    simp only [Bool.xor_false]
    congr 1
    · congr 1; omega
    · congr 1
      · congr 1
        · congr 1; omega
        · congr 1; congr 1; omega
      · congr 1; omega
  rw [hpi, hpi, hpi, hpi, hpi]
  have h1 : i + (s : Int) + (s : Int) = i + (2 * s : Int) := by omega
  have h2 : i + (s : Int) + (2 * s : Int) = i + (3 * s : Int) := by omega
  have h3 : i + (s : Int) + (3 * s : Int) = i + (4 * s : Int) := by omega
  have h4 : i + (2 * s : Int) + (s : Int) = i + (3 * s : Int) := by omega
  have h5 : i + (2 * s : Int) + (2 * s : Int) = i + (4 * s : Int) := by omega
  have h6 : i + (2 * s : Int) + (3 * s : Int) = i + (5 * s : Int) := by omega
  have h7 : i + (3 * s : Int) + (s : Int) = i + (4 * s : Int) := by omega
  have h8 : i + (3 * s : Int) + (2 * s : Int) = i + (5 * s : Int) := by omega
  have h9 : i + (3 * s : Int) + (3 * s : Int) = i + (6 * s : Int) := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hid := patt_seven_bit_identity
    (x i) (x (i + (s : Int))) (x (i + (2 * s : Int)))
    (x (i + (3 * s : Int))) (x (i + (4 * s : Int)))
    (x (i + (5 * s : Int))) (x (i + (6 * s : Int)))
  dsimp only at hid
  rw [hid]
  cases x (i + (2 * s : Int)) <;>
    cases (x (i + (s : Int)) && !(x (i + (3 * s : Int))) && x (i + (4 * s : Int))) <;> rfl

/-- The unit-stride sliding-block map `PiB 1 Phi` commutes with spatial shifts. -/
theorem piB_one_shiftCommutes {w : Nat} (Phi : (Fin w → Bool) → Bool) :
    ShiftCommutes (PiB 1 Phi) := by
  intro d x i
  unfold PiB shiftCfg
  congr 1; funext j; congr 1; omega

/-- The unit-stride sliding-block map `PiB 1 Phi` is origin-local with radius `w - 1`. -/
theorem piB_one_originLocal {w : Nat} (Phi : (Fin w → Bool) → Bool) :
    OriginLocal (w - 1) (PiB 1 Phi) := by
  intro x y hag
  unfold PiB
  congr 1; funext j
  exact hag (((1 : Nat) : Int) * 0 + (j.val : Int)) (by omega) (by omega)

private theorem pattInv_shiftCommutes (s : Nat) (q0 : Bool) :
    ShiftCommutes (pattInv s q0) := by
  intro d y i
  unfold pattInv shiftCfg PiB
  congr 1; funext j; dsimp only; congr 1; congr 1; omega

private theorem pattInv_originLocal (s : Nat) (q0 : Bool) :
    OriginLocal (2 * s) (pattInv s q0) := by
  intro y1 y2 hag
  unfold pattInv PiB
  congr 1; funext j
  dsimp only
  have hlt := j.isLt
  rw [hag (((1 : Nat) : Int) * (0 - (2 * s : Int)) + (j.val : Int)) (by omega) (by omega)]

private theorem patt_left_inv (s : Nat) (q0 : Bool) (x : Int → Bool) :
    pattInv s q0 (PiB 1 (pattRule s q0) x) = x := by
  funext i
  unfold pattInv
  have hcancel : (fun j : Int => xor (PiB 1 (pattRule s q0) x j) q0) = PiB 1 (pattRule s false) x := by
    funext j
    unfold PiB pattRule
    cases (xor (x (((1 : Nat) : Int) * j + ((s : Nat) : Int)))
      (x (((1 : Nat) : Int) * j + ((0 : Nat) : Int)) &&
        !(x (((1 : Nat) : Int) * j + ((2 * s : Nat) : Int))) &&
        x (((1 : Nat) : Int) * j + ((3 * s : Nat) : Int)))) <;>
    cases q0 <;> rfl
  rw [hcancel, patt_involutive_shift s x (i - (2 * s : Int))]
  congr 1; omega

private theorem patt_right_inv (s : Nat) (q0 : Bool) (y : Int → Bool) :
    PiB 1 (pattRule s q0) (pattInv s q0 y) = y := by
  funext i
  have hq : PiB 1 (pattRule s q0) (pattInv s q0 y) i =
      xor (PiB 1 (pattRule s false) (pattInv s q0 y) i) q0 := by
    unfold PiB pattRule
    simp only [Bool.xor_false]
  rw [hq]
  have hsh : pattInv s q0 y = shiftCfg (-(2 * s : Int)) (PiB 1 (pattRule s false) (fun j => xor (y j) q0)) := by
    funext j; unfold pattInv shiftCfg; congr 1
  rw [hsh, piB_one_shiftCommutes (pattRule s false) (-(2 * s : Int)) _ i]
  unfold shiftCfg
  rw [patt_involutive_shift s (fun j => xor (y j) q0) (i + -(2 * s : Int))]
  rw [show i + -(2 * s : Int) + (2 * s : Int) = i by omega]
  cases y i <;> cases q0 <;> rfl

private theorem patt_minimalSpan (s : Nat) (hs : 1 ≤ s) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 3 * s + 1) (pattRule s q0) := by
  constructor
  · refine ⟨fun j => decide (j.val = 3 * s),
            fun j => decide (j.val = 0 ∨ j.val = 3 * s),
            fun j hj => by simp [hj], ?_⟩
    unfold pattRule
    simp only [show 0 ≠ 3 * s by omega, show s ≠ 3 * s by omega, show 2 * s ≠ 3 * s by omega,
               show s ≠ 0 by omega, show 2 * s ≠ 0 by omega,
               decide_false, decide_true, or_false, or_true, Bool.not_false, Bool.and_true,
               Bool.false_xor]
    cases q0 <;> decide
  · refine ⟨fun j => decide (j.val = 0),
            fun j => decide (j.val = 0 ∨ j.val = 3 * s),
            fun j hj => by
              have hne : j.val ≠ 3 * s := by omega
              simp [hne], ?_⟩
    unfold pattRule
    simp only [show 0 ≠ 3 * s by omega, show s ≠ 3 * s by omega, show 2 * s ≠ 3 * s by omega,
               show s ≠ 0 by omega, show 2 * s ≠ 0 by omega, show 3 * s ≠ 0 by omega,
               decide_false, decide_true, or_false, or_true, Bool.not_false, Bool.and_true,
               Bool.and_false, Bool.false_xor]
    cases q0 <;> decide

private theorem patt_degree_le_three (s : Nat) (q0 : Bool) :
    HasDegreeAtMost 3 (3 * s + 1) (pattRule s q0) := by
  intro coords hd hlen u
  have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  unfold pattRule
  rw [iterBoolDeriv_xor_const (3 * s + 1) coords hne _ q0 u,
      iterBoolDeriv_xor (3 * s + 1) coords]
  have hlin : iterBoolDeriv (3 * s + 1) coords (fun v => v ⟨s, by omega⟩) u = false := by
    rcases coords with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, _⟩
      have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
      have hpick : ∃ k ∈ (a :: b :: rest), k ≠ ⟨s, by omega⟩ := by
        by_cases has : a = ⟨s, by omega⟩
        · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), fun hb => hab (has.trans hb.symm)⟩
        · exact ⟨a, List.mem_cons_self .., has⟩
      obtain ⟨k, hkmem, hkne⟩ := hpick
      exact iterBoolDeriv_zero_of_indep (3 * s + 1) (a :: b :: rest) _ k hkmem
        (fun v => by unfold flipAtFin; simp [Ne.symm hkne]) u
  have hcub : iterBoolDeriv (3 * s + 1) coords
      (fun v => v ⟨0, by omega⟩ && !(v ⟨2 * s, by omega⟩) && v ⟨3 * s, by omega⟩) u = false := by
    rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, hd2⟩
      rcases hd2 with _ | ⟨hb, hd3⟩
      rcases hd3 with _ | ⟨hc, _⟩
      have hab : a ≠ b := fun h => ha (by simp [h])
      have hac : a ≠ c := fun h => ha (by simp [h])
      have had : a ≠ d := fun h => ha (by simp [h])
      have hbc : b ≠ c := fun h => hb (by simp [h])
      have hbd : b ≠ d := fun h => hb (by simp [h])
      have hcd : c ≠ d := fun h => hc (by simp [h])
      let p0 : Fin (3 * s + 1) := ⟨0, by omega⟩
      let p2 : Fin (3 * s + 1) := ⟨2 * s, by omega⟩
      let p3 : Fin (3 * s + 1) := ⟨3 * s, by omega⟩
      have hout : ∃ k ∈ [a, b, c, d], k ≠ p0 ∧ k ≠ p2 ∧ k ≠ p3 := by
        apply Classical.byContradiction
        intro hno
        have hin : ∀ x ∈ [a, b, c, d], x = p0 ∨ x = p2 ∨ x = p3 := by
          intro x hx
          apply Classical.byContradiction
          intro hnot
          apply hno
          exact ⟨x, hx, fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
                        fun h => hnot (Or.inr (Or.inr h))⟩
        rcases hin a (by simp) with h0 | h0 | h0 <;>
        rcases hin b (by simp) with h1 | h1 | h1 <;>
        rcases hin c (by simp) with h2 | h2 | h2 <;>
        rcases hin d (by simp) with h3 | h3 | h3 <;>
        first | exact hab (h0.trans h1.symm) | exact hac (h0.trans h2.symm) |
                exact had (h0.trans h3.symm) | exact hbc (h1.trans h2.symm) |
                exact hbd (h1.trans h3.symm) | exact hcd (h2.trans h3.symm)
      obtain ⟨k, hk4, hk0, hk2, hk3⟩ := hout
      have hkmem : k ∈ a :: b :: c :: d :: rest := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk4
        rcases hk4 with rfl | rfl | rfl | rfl <;> simp
      exact iterBoolDeriv_zero_of_indep (3 * s + 1) (a :: b :: c :: d :: rest) _ k hkmem
        (fun v => by
          dsimp only [flipAtFin]
          rw [ite_eq_right (Ne.symm hk0), ite_eq_right (Ne.symm hk2), ite_eq_right (Ne.symm hk3)]) u
  rw [hlin, hcub]
  rfl

private theorem patt_not_degree_le_two (s : Nat) (hs : 1 ≤ s) (q0 : Bool) :
    ¬ HasDegreeAtMostTwo (3 * s + 1) (pattRule s q0) := by
  intro hDeg
  let p0 : Fin (3 * s + 1) := ⟨0, by omega⟩
  let ps : Fin (3 * s + 1) := ⟨s, by omega⟩
  let p2 : Fin (3 * s + 1) := ⟨2 * s, by omega⟩
  let p3 : Fin (3 * s + 1) := ⟨3 * s, by omega⟩
  have h0 := hDeg p0 p2 p3 (by dsimp only [p0, p2]; omega) (by dsimp only [p2, p3]; omega) (fun _ => false)
  have hne0s : p0 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp only [p0, ps] at this; omega
  have hne2s : p2 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp only [p2, ps] at this; omega
  have hne3s : p3 ≠ ps := fun h => by have := congrArg Fin.val h; dsimp only [p3, ps] at this; omega
  have hne02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
  have hne03 : p0 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp only [p0, p3] at this; omega
  have hne23 : p2 ≠ p3 := fun h => by have := congrArg Fin.val h; dsimp only [p2, p3] at this; omega
  change iterBoolDeriv (3 * s + 1) [p0, p2, p3] (pattRule s q0) (fun _ => false) = false at h0
  unfold pattRule at h0
  rw [iterBoolDeriv_xor_const (3 * s + 1) [p0, p2, p3] (by simp) _ q0,
      iterBoolDeriv_xor (3 * s + 1) [p0, p2, p3]] at h0
  have hlin : iterBoolDeriv (3 * s + 1) [p0, p2, p3] (fun v => v ps) (fun _ => false) = false :=
    iterBoolDeriv_zero_of_indep (3 * s + 1) [p0, p2, p3] _ p0 (List.mem_cons_self ..)
      (fun v => by unfold flipAtFin; simp [Ne.symm hne0s]) (fun _ => false)
  rw [hlin, Bool.false_xor] at h0
  change boolDeriv (3 * s + 1) p0 (boolDeriv (3 * s + 1) p2 (boolDeriv (3 * s + 1) p3
    (fun v => v p0 && !(v p2) && v p3))) (fun _ => false) = false at h0
  unfold boolDeriv flipAtFin at h0
  simp only [hne02, hne03, hne23, Ne.symm hne02, Ne.symm hne03, Ne.symm hne23,
             ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false,
             Bool.and_true, Bool.xor_false, Bool.false_xor] at h0
  cases h0

private theorem patt_not_leftPermutive (s : Nat) (hs : 1 ≤ s) (q0 : Bool) :
    ¬ IsLeftPermutive (3 * s + 1) (pattRule s q0) := by
  rintro ⟨_, hLP⟩
  let u1 : Fin (3 * s + 1) → Bool := fun _ => false
  let u2 : Fin (3 * s + 1) → Bool := flipAtFin (3 * s + 1) ⟨0, by omega⟩ u1
  have hne := hLP u1 u2
    (fun j hj => by
      dsimp only [u2, flipAtFin]
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
      rw [ite_eq_right hne0])
    (by dsimp only [u1, u2, flipAtFin]; simp)
  apply hne
  dsimp only [pattRule, u1, u2, flipAtFin]
  have hnes : (⟨s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne2 : (⟨2 * s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hne3 : (⟨3 * s, by omega⟩ : Fin (3 * s + 1)) ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  rw [ite_eq_right hnes, ite_eq_right hne2, ite_eq_right hne3]
  simp only [Bool.and_false]

private theorem patt_not_shifted_iterate (s : Nat) (hs : 1 ≤ s) (q0 : Bool)
    (t : Nat) (c : Bool) :
    PiB 1 (pattRule s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c := by
  intro heq
  let x1 : Int → Bool := fun _ => false
  let x2 : Int → Bool := fun j => decide (j = 0)
  have h1 := congrFun (congrFun heq x1) 0
  have h2 := congrFun (congrFun heq x2) 0
  have hp_eq : PiB 1 (pattRule s q0) x1 0 = PiB 1 (pattRule s q0) x2 0 := by
    unfold PiB pattRule x1 x2
    simp only [Int.mul_zero, Int.zero_add,
               show ((s : Nat) : Int) ≠ 0 by omega,
               show ((2 * s : Nat) : Int) ≠ 0 by omega,
               show ((3 * s : Nat) : Int) ≠ 0 by omega,
               decide_false, Bool.and_false]
  rw [h1, h2] at hp_eq
  rw [Int.zero_add] at hp_eq
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) :=
    evol_flip_leftmost t (t : Int)
      (fun q hq1 _ => by dsimp only [x1, x2]; simp [show q ≠ 0 by omega])
      (by dsimp only [x1, x2]; rw [show (t : Int) - (t : Int) = 0 by omega]; rfl)
  rw [hflip] at hp_eq
  cases evol x1 t (t : Int) <;> cases c <;> simp at hp_eq

/-- Infinite family of cubic reversible non-iterate local factors of Rule 30: for every spacing
`s ≥ 1`, lag `k ≥ 1`, and Boolean offset `q0`, `pattRule s q0` on width `3 * s + 1` has minimal
span, exact ANF degree 3 (`HasDegreeAtMost 3` and `¬ HasDegreeAtMostTwo`), is not left-permutive,
is reversible with local two-sided inverse `pattInv s q0`, admits a shift-commuting local update
`G` of radius `5 * s + k` at lag `k`, and is not equal to any shifted Rule 30 iterate. -/
theorem patt_cubic_non_iterate_factor (s k : Nat) (hs : 1 ≤ s) (_hk : 1 ≤ k) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 3 * s + 1) (pattRule s q0) ∧
    HasDegreeAtMost 3 (3 * s + 1) (pattRule s q0) ∧
    ¬ HasDegreeAtMostTwo (3 * s + 1) (pattRule s q0) ∧
    ¬ IsLeftPermutive (3 * s + 1) (pattRule s q0) ∧
    (∀ x : Int → Bool, pattInv s q0 (PiB 1 (pattRule s q0) x) = x) ∧
    (∀ y : Int → Bool, PiB 1 (pattRule s q0) (pattInv s q0 y) = y) ∧
    (∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal (5 * s + k) G ∧
      ∀ x : Int → Bool, PiB 1 (pattRule s q0) (evol x k) = G (PiB 1 (pattRule s q0) x)) ∧
    (∀ (t : Nat) (c : Bool),
      PiB 1 (pattRule s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  have hRev := reversible_is_local_factor (3 * s) (2 * s) k
    (PiB 1 (pattRule s q0)) (pattInv s q0)
    (piB_one_shiftCommutes (pattRule s q0))
    (by simpa using piB_one_originLocal (pattRule s q0))
    (pattInv_shiftCommutes s q0)
    (pattInv_originLocal s q0)
    (patt_left_inv s q0)
  obtain ⟨G, hSCG, hLocG, hFacG⟩ := hRev
  have hRad : 3 * s + k + 2 * s = 5 * s + k := by omega
  rw [hRad] at hLocG
  exact ⟨patt_minimalSpan s hs q0, patt_degree_le_three s q0, patt_not_degree_le_two s hs q0,
         patt_not_leftPermutive s hs q0, patt_left_inv s q0, patt_right_inv s q0,
         ⟨G, hSCG, hLocG, hFacG⟩, patt_not_shifted_iterate s hs q0⟩

/-- Sharpness of `Rule30QuadraticFactors.quadratic_left_closing_imp_left_permutive` and
`Rule30QuadraticFactors.quadratic_all_width_all_lag_factor_classification`: at ANF degree 3
(`s = 1`, width `w = 4`), `pattRule 1 false` has minimal span, is left-closing (in fact injective),
admits a local update at every lag `k ≥ 1`, yet is neither left-permutive nor any shifted Rule 30
iterate. -/
theorem quadratic_left_closing_not_cubic :
    ∃ (w : Nat) (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool),
      MinimalSpan hw Phi ∧
      HasDegreeAtMost 3 w Phi ∧
      ¬ HasDegreeAtMostTwo w Phi ∧
      (∀ x y : Int → Bool, PiB 1 Phi x = PiB 1 Phi y →
        (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) ∧
      ¬ IsLeftPermutive w Phi ∧
      (∀ k : Nat, 1 ≤ k → ∃ (r : Nat) (G : (Int → Bool) → (Int → Bool)),
        OriginLocal r G ∧ ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) ∧
      (∀ (t : Nat) (c : Bool), PiB 1 Phi ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  refine ⟨4, by omega, pattRule 1 false, patt_minimalSpan 1 (by omega) false,
          patt_degree_le_three 1 false, patt_not_degree_le_two 1 (by omega) false,
          ?_, patt_not_leftPermutive 1 (by omega) false, ?_, patt_not_shifted_iterate 1 (by omega) false⟩
  · intro x y hPi _
    have hx := patt_left_inv 1 false x
    have hy := patt_left_inv 1 false y
    rw [← hx, ← hy, hPi]
  · intro k hk
    obtain ⟨_, _, _, _, _, _, ⟨G, _, hLoc, hFac⟩, _⟩ :=
      patt_cubic_non_iterate_factor 1 k (by omega) hk false
    exact ⟨5 * 1 + k, G, hLoc, hFac⟩

/-! ## Section 4: Bridge to `Rule30AlgebraicDegree`, cubic left-permutive classification, and even-degree gap -/

/-- Canonical width-`(2 * t + 1)` Boolean local rule of the shifted `t`-step Rule 30 iterate
`fun x i => xor (evol x t (i + t)) q0`. -/
def evolRule (t : Nat) (q0 : Bool) (u : Fin (2 * t + 1) → Bool) : Bool :=
  xor (evol (fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false) t (t : Int)) q0

private def embedAt (t : Nat) (u : Fin (2 * t + 1) → Bool) (q : Int) : Bool :=
  if h : -(t : Int) ≤ q ∧ q ≤ (t : Int) then u ⟨(q + (t : Int)).toNat, by omega⟩ else false

private theorem evolRule_eq_embedAt (t : Nat) (q0 : Bool) (u : Fin (2 * t + 1) → Bool) :
    evolRule t q0 u = xor (evol (embedAt t u) t 0) q0 := by
  unfold evolRule
  congr 1
  let x : Int → Bool := fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false
  have hsh : embedAt t u = shiftCfg (t : Int) x := by
    funext q
    unfold embedAt shiftCfg x
    by_cases hq : -(t : Int) ≤ q ∧ q ≤ (t : Int)
    · have hq' : 0 ≤ q + (t : Int) ∧ q + (t : Int) < (2 * t + 1 : Int) := by omega
      simp only [hq, hq', and_self, ↓reduceDIte]
    · have hq' : ¬(0 ≤ q + (t : Int) ∧ q + (t : Int) < (2 * t + 1 : Int)) := by omega
      simp only [hq, hq', ↓reduceDIte]
  have hsc := evol_shift_comm t (t : Int) x 0
  dsimp only [shiftCfg] at hsc
  rw [hsh, hsc, Int.zero_add]

private theorem embedAt_setCell_flip (t : Nat) (u : Fin (2 * t + 1) → Bool) (i : Fin (2 * t + 1)) :
    (setCell (embedAt t u) ((i.val : Int) - (t : Int)) false =
      if u i then embedAt t (flipAtFin (2 * t + 1) i u) else embedAt t u) ∧
    (setCell (embedAt t u) ((i.val : Int) - (t : Int)) true =
      if u i then embedAt t u else embedAt t (flipAtFin (2 * t + 1) i u)) := by
  constructor <;> (
    funext q
    unfold setCell embedAt flipAtFin
    by_cases hqi : q = (i.val : Int) - (t : Int)
    · subst hqi
      have hin : -(t : Int) ≤ (i.val : Int) - (t : Int) ∧ (i.val : Int) - (t : Int) ≤ (t : Int) := by omega
      have hidx : (⟨((i.val : Int) - (t : Int) + (t : Int)).toNat, by omega⟩ : Fin (2 * t + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      cases hui : u i <;> simp [hin, hui]
    · have hne_idx : ∀ h : -(t : Int) ≤ q ∧ q ≤ (t : Int),
          (⟨(q + (t : Int)).toNat, by omega⟩ : Fin (2 * t + 1)) ≠ i := fun h heq => by
        have := congrArg Fin.val heq; dsimp only at this; omega
      by_cases hq : -(t : Int) ≤ q ∧ q ≤ (t : Int)
      · cases u i <;> simp [hqi, hq, hne_idx hq]
      · cases u i <;> simp [hqi, hq])

private theorem iterBoolDeriv_eq_subcubeXorSum (t : Nat) (f : (Int → Bool) → Bool)
    (Phi : (Fin (2 * t + 1) → Bool) → Bool) (hPhi : ∀ u, Phi u = f (embedAt t u))
    (coords : List (Fin (2 * t + 1))) (u : Fin (2 * t + 1) → Bool) :
    iterBoolDeriv (2 * t + 1) coords Phi u =
      subcubeXorSum (embedAt t u) (coords.map fun i => (i.val : Int) - (t : Int)) f := by
  induction coords generalizing u with
  | nil => exact hPhi u
  | cons i is ih =>
    change xor (iterBoolDeriv (2 * t + 1) is Phi u)
               (iterBoolDeriv (2 * t + 1) is Phi (flipAtFin (2 * t + 1) i u)) =
           xor (subcubeXorSum (setCell (embedAt t u) ((i.val : Int) - (t : Int)) false)
                  (is.map fun j => (j.val : Int) - (t : Int)) f)
               (subcubeXorSum (setCell (embedAt t u) ((i.val : Int) - (t : Int)) true)
                  (is.map fun j => (j.val : Int) - (t : Int)) f)
    rw [ih u, ih (flipAtFin (2 * t + 1) i u)]
    have ⟨hf, ht⟩ := embedAt_setCell_flip t u i
    rw [hf, ht]
    cases u i
    · simp
    · simp [Bool.xor_comm]

/-- Mapping an injective function preserves `DistinctList`. -/
theorem distinctList_map_inj {α β : Type} (g : α → β)
    (hinj : ∀ a b, g a = g b → a = b) :
    ∀ l : List α, DistinctList l → DistinctList (l.map g)
  | [], .nil => .nil
  | a :: l, .cons ha hl =>
    .cons (fun hm => by
      rcases List.mem_map.mp hm with ⟨b, hb, hgb⟩
      exact ha (hinj b a hgb ▸ hb))
      (distinctList_map_inj g hinj l hl)

private theorem mem_coneVarsDesc_bounds (n : Int) : ∀ (K : Nat) (q : Int),
    q ∈ coneVarsDesc n K → n - (K : Int) + 1 ≤ q ∧ q ≤ n
  | 0, _, hm => by cases hm
  | K + 1, q, hm => by
    rcases List.mem_cons.mp hm with rfl | hrest
    · omega
    · have ⟨h1, h2⟩ := mem_coneVarsDesc_bounds n K q hrest
      omega

private theorem lift_int_list_to_fin (t : Nat) :
    ∀ (vs : List Int), DistinctList vs →
      (∀ q ∈ vs, -(t : Int) ≤ q ∧ q ≤ (t : Int)) →
      ∃ coords : List (Fin (2 * t + 1)),
        DistinctList coords ∧
        coords.length = vs.length ∧
        coords.map (fun i => (i.val : Int) - (t : Int)) = vs
  | [], .nil, _ => ⟨[], .nil, rfl, rfl⟩
  | v :: vs, .cons hv hvs, hb => by
    have hv_b := hb v (List.mem_cons_self ..)
    obtain ⟨cs, hcsd, hcslen, hcsmap⟩ :=
      lift_int_list_to_fin t vs hvs (fun q hq => hb q (List.mem_cons_of_mem v hq))
    let iv : Fin (2 * t + 1) := ⟨(v + (t : Int)).toNat, by omega⟩
    have hiv_map : (iv.val : Int) - (t : Int) = v := by dsimp only [iv]; omega
    have hnin : iv ∉ cs := by
      intro hmem
      apply hv
      rw [← hcsmap]
      exact List.mem_map.mpr ⟨iv, hmem, hiv_map⟩
    exact ⟨iv :: cs, .cons hnin hcsd, by simp [hcslen], by simp [hiv_map, hcsmap]⟩

private theorem embedAt_false (t : Nat) : embedAt t (fun _ => false) = fun _ => false := by
  funext q; unfold embedAt; split <;> rfl

/-- Exact ANF degree of `evolRule t q0` for every `t ≥ 2`: degree at most `2 * t - 1` and not at
most `2 * t - 2`, bridged directly from `Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n`. -/
theorem evol_exact_degree_ge_two (t : Nat) (ht : 2 ≤ t) (q0 : Bool) :
    HasDegreeAtMost (2 * t - 1) (2 * t + 1) (evolRule t q0) ∧
    ¬ HasDegreeAtMost (2 * t - 2) (2 * t + 1) (evolRule t q0) := by
  obtain ⟨hd_c, hlen_c, htrue_c, hvanish⟩ := rule30_exact_anf_degree_all_n.2.2 t ht
  constructor
  · intro coords hd hlen u
    have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hfun : evolRule t q0 = fun v => xor (evolRule t false v) q0 := by
      funext v; rw [evolRule_eq_embedAt, evolRule_eq_embedAt]; simp
    rw [hfun, iterBoolDeriv_xor_const (2 * t + 1) coords hne _ q0 u]
    rw [iterBoolDeriv_eq_subcubeXorSum t (fun y => evol y t 0) (evolRule t false)
          (fun v => by rw [evolRule_eq_embedAt, Bool.xor_false]) coords u]
    have hd_map : DistinctList (coords.map fun i => (i.val : Int) - (t : Int)) :=
      distinctList_map_inj (fun i : Fin (2 * t + 1) => (i.val : Int) - (t : Int))
        (fun a b h => Fin.ext (by omega)) coords hd
    exact hvanish (embedAt t u) _ hd_map (by rw [List.length_map, hlen]; omega)
  · intro hDeg
    have hbounds : ∀ q ∈ coneVarsDesc (t : Int) (2 * t - 1), -(t : Int) ≤ q ∧ q ≤ (t : Int) := by
      intro q hq
      have ⟨h1, h2⟩ := mem_coneVarsDesc_bounds (t : Int) (2 * t - 1) q hq
      omega
    obtain ⟨coords, hcd, hclen, hcmap⟩ := lift_int_list_to_fin t _ hd_c hbounds
    have hclen' : coords.length = (2 * t - 2) + 1 := by omega
    have hne : coords ≠ [] := by intro h; rw [h] at hclen'; simp at hclen'
    have hzero := hDeg coords hcd hclen' (fun _ => false)
    have hfun : evolRule t q0 = fun v => xor (evolRule t false v) q0 := by
      funext v; rw [evolRule_eq_embedAt, evolRule_eq_embedAt]; simp
    rw [hfun, iterBoolDeriv_xor_const (2 * t + 1) coords hne _ q0] at hzero
    rw [iterBoolDeriv_eq_subcubeXorSum t (fun y => evol y t 0) (evolRule t false)
          (fun v => by rw [evolRule_eq_embedAt, Bool.xor_false]) coords (fun _ => false),
        embedAt_false, hcmap, htrue_c] at hzero
    cases hzero

/-- The width-5 two-step Rule 30 iterate `evolRule 2 q0` has exact ANF degree 3. -/
theorem evol_two_exact_degree_three (q0 : Bool) :
    HasDegreeAtMost 3 5 (evolRule 2 q0) ∧ ¬ HasDegreeAtMost 2 5 (evolRule 2 q0) :=
  evol_exact_degree_ge_two 2 (by omega) q0

private theorem evol_zero_exact_degree_one (q0 : Bool) :
    HasDegreeAtMost 1 1 (evolRule 0 q0) ∧ ¬ HasDegreeAtMost 0 1 (evolRule 0 q0) := by
  obtain ⟨htrue, hvanish⟩ := rule30_exact_anf_degree_all_n.1
  constructor
  · intro coords hd hlen u
    have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hfun : evolRule 0 q0 = fun v => xor (evolRule 0 false v) q0 := by
      funext v; rw [evolRule_eq_embedAt, evolRule_eq_embedAt]; simp
    rw [hfun, iterBoolDeriv_xor_const 1 coords hne _ q0 u,
        iterBoolDeriv_eq_subcubeXorSum 0 (fun y => evol y 0 0) (evolRule 0 false)
          (fun v => by rw [evolRule_eq_embedAt, Bool.xor_false]) coords u]
    have hd_map := distinctList_map_inj (fun i : Fin 1 => (i.val : Int) - (0 : Int))
      (fun a b h => Fin.ext (by omega)) coords hd
    exact hvanish (embedAt 0 u) _ hd_map (by rw [List.length_map, hlen]; omega)
  · intro hDeg
    have hzero := hDeg [⟨0, by omega⟩] (.cons (by simp) .nil) rfl (fun _ => false)
    have hfun : evolRule 0 q0 = fun v => xor (evolRule 0 false v) q0 := by
      funext v; rw [evolRule_eq_embedAt, evolRule_eq_embedAt]; simp
    rw [hfun, iterBoolDeriv_xor_const 1 [⟨0, by omega⟩] (by simp) _ q0,
        iterBoolDeriv_eq_subcubeXorSum 0 (fun y => evol y 0 0) (evolRule 0 false)
          (fun v => by rw [evolRule_eq_embedAt, Bool.xor_false]) [⟨0, by omega⟩] (fun _ => false),
        embedAt_false] at hzero
    simp [htrue] at hzero

private theorem evol_one_exact_degree_two (q0 : Bool) :
    HasDegreeAtMost 2 3 (evolRule 1 q0) ∧ ¬ HasDegreeAtMost 1 3 (evolRule 1 q0) := by
  obtain ⟨htrue, hvanish⟩ := rule30_exact_anf_degree_all_n.2.1
  constructor
  · intro coords hd hlen u
    have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hfun : evolRule 1 q0 = fun v => xor (evolRule 1 false v) q0 := by
      funext v; rw [evolRule_eq_embedAt, evolRule_eq_embedAt]; simp
    rw [hfun, iterBoolDeriv_xor_const 3 coords hne _ q0 u,
        iterBoolDeriv_eq_subcubeXorSum 1 (fun y => evol y 1 0) (evolRule 1 false)
          (fun v => by rw [evolRule_eq_embedAt, Bool.xor_false]) coords u]
    have hd_map := distinctList_map_inj (fun i : Fin 3 => (i.val : Int) - (1 : Int))
      (fun a b h => Fin.ext (by omega)) coords hd
    exact hvanish (embedAt 1 u) _ hd_map (by rw [List.length_map, hlen]; omega)
  · intro hDeg
    let c0 : Fin 3 := ⟨1, by omega⟩
    let c1 : Fin 3 := ⟨2, by omega⟩
    have hd : DistinctList [c0, c1] := .cons (by simp [c0, c1]) (.cons (by simp) .nil)
    have hzero := hDeg [c0, c1] hd rfl (fun _ => false)
    have hfun : evolRule 1 q0 = fun v => xor (evolRule 1 false v) q0 := by
      funext v; rw [evolRule_eq_embedAt, evolRule_eq_embedAt]; simp
    rw [hfun, iterBoolDeriv_xor_const 3 [c0, c1] (by simp) _ q0,
        iterBoolDeriv_eq_subcubeXorSum 1 (fun y => evol y 1 0) (evolRule 1 false)
          (fun v => by rw [evolRule_eq_embedAt, Bool.xor_false]) [c0, c1] (fun _ => false),
        embedAt_false] at hzero
    have hmap : ([c0, c1].map fun i : Fin 3 => (i.val : Int) - ((1 : Nat) : Int)) = [0, 1] := by
      simp [c0, c1]
    rw [hmap, htrue] at hzero
    cases hzero

private theorem left_permutive_factor_is_evolRule
    (w k : Nat) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (hLP : IsLeftPermutive w Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ∃ (t : Nat) (q0 : Bool) (hw_eq : w = 2 * t + 1),
      (∀ (x : Int → Bool) (i : Int), PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0) ∧
      (∀ u : Fin (2 * t + 1) → Bool, Phi (fun j => u ⟨j.val, by omega⟩) = evolRule t q0 u) := by
  by_cases hw1 : w = 1
  · subst hw1
    let q0 : Bool := Phi (fun _ => false)
    have hq1 : Phi (fun _ => true) = !q0 := by
      obtain ⟨u1, u2, _, hne⟩ := hMS.1
      have hsub : ∀ u : Fin 1 → Bool, u = (fun _ => false) ∨ u = (fun _ => true) := by
        intro u
        cases hu : u ⟨0, by omega⟩
        · left; funext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj, hu]
        · right; funext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj, hu]
      rcases hsub u1 with rfl | rfl <;> rcases hsub u2 with rfl | rfl
      · exact False.elim (hne rfl)
      · cases h0 : Phi (fun _ => false) <;> cases h1 : Phi (fun _ => true) <;> simp_all [q0]
      · cases h0 : Phi (fun _ => false) <;> cases h1 : Phi (fun _ => true) <;> simp_all [q0]
      · exact False.elim (hne rfl)
    have hPhi_eq : ∀ u : Fin 1 → Bool, Phi u = evolRule 0 q0 u := by
      intro u
      unfold evolRule evol
      have h0in : 0 ≤ ((0 : Nat) : Int) ∧ ((0 : Nat) : Int) < (2 * (0 : Nat) + 1 : Int) := by omega
      rw [dite_eq_left h0in]
      have hidx0 : (⟨((0 : Nat) : Int).toNat, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [hidx0]
      cases hu : u ⟨0, by omega⟩
      · have huf : u = fun _ => false := by
          funext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj, hu]
        rw [huf]; simp [q0]
      · have hut : u = fun _ => true := by
          funext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj, hu]
        rw [hut]; simp [hq1]
    refine ⟨0, q0, rfl, ?_, fun u => hPhi_eq u⟩
    intro x i
    unfold PiB
    rw [hPhi_eq]
    unfold evolRule evol
    have h0in : 0 ≤ ((0 : Nat) : Int) ∧ ((0 : Nat) : Int) < (2 * (0 : Nat) + 1 : Int) := by omega
    rw [dite_eq_left h0in]
    change xor (x (((1 : Nat) : Int) * i + ((0 : Nat) : Int))) q0 = xor (x (i + ((0 : Nat) : Int))) q0
    congr 1; congr 1; omega
  · have hw2 : 2 ≤ w := by omega
    obtain ⟨t, q0, _, hw_eq, hform⟩ :=
      permutive_all_lag_classification w k hw2 hk Phi hMS (Or.inl hLP) r G hLoc hFac
    refine ⟨t, q0, hw_eq, hform, ?_⟩
    intro u
    let x : Int → Bool := fun i =>
      if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false
    have h0 := hform x 0
    have hpi0 : PiB 1 Phi x 0 = Phi (fun j => u ⟨j.val, by omega⟩) := by
      unfold PiB
      congr 1; funext j
      dsimp only [x]
      have hj : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
          ((1 : Nat) : Int) * 0 + (j.val : Int) < (2 * t + 1 : Int) := by omega
      rw [dite_eq_left hj]
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hpi0, Int.zero_add] at h0
    exact h0

/-- All-degree classification of minimal-span left-permutive local Boolean factors of Rule 30:
any such factor of ANF degree at most `d` at lag `k ≥ 1` is `fun x i => xor (evol x t (i + t)) q0`
with `w = 2 * t + 1`, `1 ≤ d` if `t = 0`, `2 ≤ d` if `t = 1`, and `2 * t - 1 ≤ d` if `t ≥ 2`. -/
theorem left_permutive_degree_factor_classification
    (d w k : Nat) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (hLP : IsLeftPermutive w Phi)
    (hDeg : HasDegreeAtMost d w Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ∃ (t : Nat) (q0 : Bool),
      w = 2 * t + 1 ∧
      (t = 0 → 1 ≤ d) ∧
      (t = 1 → 2 ≤ d) ∧
      (2 ≤ t → 2 * t - 1 ≤ d) ∧
      ∀ (x : Int → Bool) (i : Int),
        PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0 := by
  obtain ⟨t, q0, hw_eq, hform, hPhi_eq⟩ :=
    left_permutive_factor_is_evolRule w k hw hk Phi hMS hLP r G hLoc hFac
  subst hw_eq
  have hEq : Phi = evolRule t q0 := funext fun u => hPhi_eq u
  rw [hEq] at hDeg
  refine ⟨t, q0, rfl, ?_, ?_, ?_, hform⟩
  · rintro rfl
    apply Classical.byContradiction
    intro hlt
    have hd0 : d = 0 := by omega
    subst hd0
    exact (evol_zero_exact_degree_one q0).2 hDeg
  · rintro rfl
    apply Classical.byContradiction
    intro hlt
    exact (evol_one_exact_degree_two q0).2 (hasDegreeAtMost_mono (by omega : d ≤ 1) hDeg)
  · intro ht2
    apply Classical.byContradiction
    intro hlt
    exact (evol_exact_degree_ge_two t ht2 q0).2
      (hasDegreeAtMost_mono (by omega : d ≤ 2 * t - 2) hDeg)

/-- Complete all-width (`w ≥ 1`), all-lag (`k ≥ 1`) classification of minimal-span left-permutive
cubic (`HasDegreeAtMost 3`) local Boolean factors of Rule 30: every such factor is a shifted
iterate `fun x i => xor (evol x t (i + t)) q0` with `t ≤ 2` (`w ∈ {1, 3, 5}`). -/
theorem left_permutive_cubic_factor_classification
    (w k : Nat) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (hLP : IsLeftPermutive w Phi)
    (hDeg : HasDegreeAtMost 3 w Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ∃ (t : Nat) (q0 : Bool), t ≤ 2 ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int),
        PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0 := by
  obtain ⟨t, q0, hw_eq, _, _, hge2, hform⟩ :=
    left_permutive_degree_factor_classification 3 w k hw hk Phi hMS hLP hDeg r G hLoc hFac
  have ht2 : t ≤ 2 := by
    by_cases h2 : 2 ≤ t
    · have := hge2 h2; omega
    · omega
  exact ⟨t, q0, ht2, hw_eq, hform⟩

/-- Even-degree gap: no minimal-span left-permutive local Boolean factor of `evol · k` (`k ≥ 1`)
has exact even ANF degree `d ≥ 4`. -/
theorem no_left_permutive_even_degree_ge_four
    (d w k : Nat) (hd : 4 ≤ d) (heven : d % 2 = 0) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (hLP : IsLeftPermutive w Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ¬ (HasDegreeAtMost d w Phi ∧ ¬ HasDegreeAtMost (d - 1) w Phi) := by
  rintro ⟨hDeg, hNotPrev⟩
  obtain ⟨t, q0, hw_eq, hform, hPhi_eq⟩ :=
    left_permutive_factor_is_evolRule w k hw hk Phi hMS hLP r G hLoc hFac
  subst hw_eq
  have hEq : Phi = evolRule t q0 := funext fun u => hPhi_eq u
  rw [hEq] at hDeg hNotPrev
  rcases t with _ | _ | t'
  · exact hNotPrev (hasDegreeAtMost_mono (by omega : 1 ≤ d - 1) (evol_zero_exact_degree_one q0).1)
  · exact hNotPrev (hasDegreeAtMost_mono (by omega : 2 ≤ d - 1) (evol_one_exact_degree_two q0).1)
  · have ht2 : 2 ≤ t' + 2 := by omega
    obtain ⟨hUp, hLow⟩ := evol_exact_degree_ge_two (t' + 2) ht2 q0
    have hle1 : 2 * (t' + 2) - 1 ≤ d := by
      apply Classical.byContradiction
      intro hlt
      exact hLow (hasDegreeAtMost_mono (by omega : d ≤ 2 * (t' + 2) - 2) hDeg)
    have hle2 : d ≤ 2 * (t' + 2) - 1 := by
      apply Classical.byContradiction
      intro hlt
      exact hNotPrev (hasDegreeAtMost_mono (by omega : 2 * (t' + 2) - 1 ≤ d - 1) hUp)
    omega

private theorem evolRule_leftPermutive (t : Nat) (q0 : Bool) :
    IsLeftPermutive (2 * t + 1) (evolRule t q0) := by
  refine ⟨by omega, ?_⟩
  intro v1 v2 htail hdiff0
  unfold evolRule
  let x1 : Int → Bool := fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v1 ⟨i.toNat, by omega⟩ else false
  let x2 : Int → Bool := fun i =>
    if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v2 ⟨i.toNat, by omega⟩ else false
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) := by
    apply evol_flip_leftmost t (t : Int)
    · intro q hq1 hq2
      dsimp only [x1, x2]
      have hin : 0 ≤ q ∧ q < (2 * t + 1 : Int) := by omega
      rw [dite_eq_left hin, dite_eq_left hin]
      exact (htail ⟨q.toNat, by omega⟩ (by dsimp only; omega)).symm
    · dsimp only [x1, x2]
      have h0 : 0 ≤ (t : Int) - (t : Int) ∧ (t : Int) - (t : Int) < (2 * t + 1 : Int) := by omega
      rw [dite_eq_left h0, dite_eq_left h0]
      have hidx : (⟨((t : Int) - (t : Int)).toNat, by omega⟩ : Fin (2 * t + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      cases h1 : v1 ⟨0, by omega⟩ <;> cases h2 : v2 ⟨0, by omega⟩ <;> simp_all
  change xor (evol x1 t (t : Int)) q0 ≠ xor (evol x2 t (t : Int)) q0
  rw [hflip]
  cases evol x1 t (t : Int) <;> cases q0 <;> decide

private theorem evolRule_minimalSpan (t : Nat) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 2 * t + 1) (evolRule t q0) := by
  constructor
  · obtain ⟨_, hLP⟩ := evolRule_leftPermutive t q0
    refine ⟨fun _ => false, flipAtFin (2 * t + 1) ⟨0, by omega⟩ (fun _ => false), ?_, ?_⟩
    · intro j hj
      dsimp only [flipAtFin]
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
      rw [ite_eq_right hne0]
    · exact hLP _ _
        (fun j hj => by
          dsimp only [flipAtFin]
          have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
          rw [ite_eq_right hne0])
        (by dsimp only [flipAtFin]; simp)
  · let v1 : Fin (2 * t + 1) → Bool := fun _ => false
    let v2 : Fin (2 * t + 1) → Bool := flipAtFin (2 * t + 1) ⟨2 * t, by omega⟩ v1
    refine ⟨v1, v2, ?_, ?_⟩
    · intro j hj
      dsimp only [v2, flipAtFin]
      have hne : j ≠ ⟨2 * t, by omega⟩ := fun h => hj (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [ite_eq_right hne]
    · unfold evolRule
      let x1 : Int → Bool := fun i =>
        if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v1 ⟨i.toNat, by omega⟩ else false
      let x2 : Int → Bool := fun i =>
        if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then v2 ⟨i.toNat, by omega⟩ else false
      have hx1 : x1 = fun _ => false := by
        funext i; dsimp only [x1, v1]; split <;> rfl
      have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) := by
        apply (evol_flip_rightmost_iff t (t : Int) ?_ ?_).mpr
        · intro s _
          rw [hx1]
          exact evol_const_false s _
        · intro q hq1 hq2
          dsimp only [x1, x2, v1, v2, flipAtFin]
          have hin : 0 ≤ q ∧ q < (2 * t + 1 : Int) := by omega
          rw [dite_eq_left hin, dite_eq_left hin]
          have hne : (⟨q.toNat, by omega⟩ : Fin (2 * t + 1)) ≠ ⟨2 * t, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne]
        · dsimp only [x1, x2, v1, v2, flipAtFin]
          have hin : 0 ≤ (t : Int) + (t : Int) ∧ (t : Int) + (t : Int) < (2 * t + 1 : Int) := by omega
          rw [dite_eq_left hin, dite_eq_left hin]
          have hidx : (⟨((t : Int) + (t : Int)).toNat, by omega⟩ : Fin (2 * t + 1)) = ⟨2 * t, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simp [hidx]
      change xor (evol x1 t (t : Int)) q0 ≠ xor (evol x2 t (t : Int)) q0
      rw [hflip]
      cases evol x1 t (t : Int) <;> cases q0 <;> decide

private theorem piB_evolRule_eq (t : Nat) (q0 : Bool) (x : Int → Bool) (i : Int) :
    PiB 1 (evolRule t q0) x i = xor (evol x t (i + (t : Int))) q0 := by
  unfold PiB evolRule
  congr 1
  let y : Int → Bool := fun q =>
    if h : 0 ≤ q ∧ q < (2 * t + 1 : Int) then
      x (((1 : Nat) : Int) * i + ((q.toNat : Nat) : Int))
    else false
  have hsh : evol x t (i + (t : Int)) = evol (shiftCfg i x) t (t : Int) := by
    have h := evol_shift_comm t i x (t : Int)
    unfold shiftCfg at h
    rw [show (t : Int) + i = i + (t : Int) by omega] at h
    exact h.symm
  rw [hsh]
  exact evol_window (fun q hq1 hq2 => by
    dsimp only [y, shiftCfg]
    have hin : 0 ≤ q ∧ q < (2 * t + 1 : Int) := by omega
    rw [dite_eq_left hin]
    congr 1; omega)

/-- Converse to `left_permutive_cubic_factor_classification`: for every `t ≤ 2`, lag `k`, and
Boolean offset `q0`, `evolRule t q0` is minimal-span, left-permutive, has ANF degree at most 3,
realizes `fun x i => xor (evol x t (i + t)) q0`, and admits a local update `G` of radius `k`
commuting with `evol · k`. -/
theorem shifted_iterate_le_two_is_cubic_factor (t k : Nat) (ht : t ≤ 2) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 2 * t + 1) (evolRule t q0) ∧
    IsLeftPermutive (2 * t + 1) (evolRule t q0) ∧
    HasDegreeAtMost 3 (2 * t + 1) (evolRule t q0) ∧
    (∀ (x : Int → Bool) (i : Int),
      PiB 1 (evolRule t q0) x i = xor (evol x t (i + (t : Int))) q0) ∧
    (∃ G : (Int → Bool) → (Int → Bool), OriginLocal k G ∧
      ∀ x : Int → Bool, PiB 1 (evolRule t q0) (evol x k) = G (PiB 1 (evolRule t q0) x)) := by
  have hDeg3 : HasDegreeAtMost 3 (2 * t + 1) (evolRule t q0) := by
    rcases t with _ | _ | _ | t'
    · exact hasDegreeAtMost_mono (by omega : 1 ≤ 3) (evol_zero_exact_degree_one q0).1
    · exact hasDegreeAtMost_mono (by omega : 2 ≤ 3) (evol_one_exact_degree_two q0).1
    · exact (evol_two_exact_degree_three q0).1
    · omega
  obtain ⟨G, hLocG, hFacG⟩ := shifted_iterate_is_local_factor t k q0
  refine ⟨evolRule_minimalSpan t q0, evolRule_leftPermutive t q0, hDeg3, piB_evolRule_eq t q0,
          G, hLocG, fun x => ?_⟩
  have h1 : PiB 1 (evolRule t q0) (evol x k) = fun i => xor (evol (evol x k) t (i + (t : Int))) q0 :=
    funext (piB_evolRule_eq t q0 (evol x k))
  have h2 : PiB 1 (evolRule t q0) x = fun i => xor (evol x t (i + (t : Int))) q0 :=
    funext (piB_evolRule_eq t q0 x)
  rw [h1, h2]
  exact hFacG x

end Ruliology.CellularAutomata.Rule30CubicFactors
