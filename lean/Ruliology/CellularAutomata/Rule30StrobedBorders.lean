module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Multi-step left-permutive decomposition, single-phase strobed borders, and masked two-step channels

Establishes five universally quantified results on `m`-step strobed (`t = m * s + r`) and
sub-luminally drifting (`-m < p < m`) borders in Rule 30:

1. Exact `m`-step left-permutive decomposition `evol r0 (t + m) x = xor (evol r0 t (x - m)) (eastResidual m ...)`
   and `2m`-cell locality of `eastResidual m` on `[x - m + 1, x + m]`.
2. Zero-delay westward period transfer for `2m` strobed tracks along a single residue class `m * s + r`.
3. Unconditional aperiodicity of `2m` strobed tracks along `m * s + r` for every initial row
   with a leftmost black cell and every `-m < p < m`.
4. Two-step (`m = 2`) `75%` masked-fourth-column refinement via `twoStepMask4`.
5. Single-column phase-decoupled realizability on `Int` (contrasting width `1` on `Int` with width `2m` on left-bounded rows).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30StrobedBorders

set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization
/-! ### 1. Exact `m`-Step Left-Permutive Decomposition & `2m`-Cell Locality -/

def stepRowFn (row : Int -> Bool) (x : Int) : Bool :=
  rule (row (x - 1)) (row x) (row (x + 1))

def iterStepRow : Nat -> (Int -> Bool) -> Int -> Bool
  | 0, row => row
  | m + 1, row => stepRowFn (iterStepRow m row)

def eastResidual (m : Nat) (row : Int -> Bool) (x : Int) : Bool :=
  iterStepRow m (fun y => if y = x - (m : Int) then false else row y) x

private theorem iterStepRow_evol : forall (m : Nat) (r0 : Int -> Bool) (t : Nat) (x : Int),
    iterStepRow m (evol r0 t) x = evol r0 (t + m) x
  | 0, _, t, _ => by rw [Nat.add_zero]; rfl
  | m + 1, r0, t, x => by
    dsimp only [iterStepRow, stepRowFn]
    rw [iterStepRow_evol m r0 t (x - 1), iterStepRow_evol m r0 t x, iterStepRow_evol m r0 t (x + 1),
        show t + (m + 1) = (t + m) + 1 by omega]
    rfl

private theorem iterStepRow_congr : forall (m : Nat) (f g : Int -> Bool) (x : Int),
    (forall y : Int, x - (m : Int) ≤ y -> y ≤ x + (m : Int) -> f y = g y) ->
    iterStepRow m f x = iterStepRow m g x
  | 0, f, g, x, h => h x (by omega) (by omega)
  | m + 1, f, g, x, h => by
    dsimp only [iterStepRow, stepRowFn]
    rw [iterStepRow_congr m f g (x - 1) (fun y h1 h2 => h y (by omega) (by omega)),
        iterStepRow_congr m f g x (fun y h1 h2 => h y (by omega) (by omega)),
        iterStepRow_congr m f g (x + 1) (fun y h1 h2 => h y (by omega) (by omega))]

private theorem iterStepRow_edge_xor : forall (m : Nat) (f g : Int -> Bool) (x : Int),
    (forall y : Int, x - (m : Int) < y -> y ≤ x + (m : Int) -> f y = g y) ->
    xor (iterStepRow m f x) (iterStepRow m g x) = xor (f (x - (m : Int))) (g (x - (m : Int)))
  | 0, f, g, x, _ => by dsimp only [iterStepRow]; rw [Int.ofNat_zero, Int.sub_zero]
  | m + 1, f, g, x, h => by
    dsimp only [iterStepRow, stepRowFn]
    have hc : iterStepRow m f x = iterStepRow m g x :=
      iterStepRow_congr m f g x (fun y h1 h2 => h y (by omega) (by omega))
    have hr : iterStepRow m f (x + 1) = iterStepRow m g (x + 1) :=
      iterStepRow_congr m f g (x + 1) (fun y h1 h2 => h y (by omega) (by omega))
    have hl : xor (iterStepRow m f (x - 1)) (iterStepRow m g (x - 1)) =
        xor (f (x - 1 - (m : Int))) (g (x - 1 - (m : Int))) :=
      iterStepRow_edge_xor m f g (x - 1) (fun y h1 h2 => h y (by omega) (by omega))
    rw [hc, hr]
    have hrule_xor : forall l1 l2 b c : Bool, xor (rule l1 b c) (rule l2 b c) = xor l1 l2 := by
      intro l1 l2 b c; dsimp only [rule]; cases l1 <;> cases l2 <;> cases b <;> cases c <;> rfl
    rw [hrule_xor, hl, show x - 1 - (m : Int) = x - (((m + 1 : Nat) : Int)) by omega]

private theorem iterStepRow_shift : forall (m : Nat) (row : Int -> Bool) (delta x : Int),
    iterStepRow m (fun y => row (y + delta)) x = iterStepRow m row (x + delta)
  | 0, _, _, _ => rfl
  | m + 1, row, delta, x => by
    dsimp only [iterStepRow, stepRowFn]
    rw [iterStepRow_shift m row delta (x - 1), iterStepRow_shift m row delta x, iterStepRow_shift m row delta (x + 1),
        show x - 1 + delta = (x + delta) - 1 by omega, show x + 1 + delta = (x + delta) + 1 by omega]

private theorem eastResidual_shift (m : Nat) (row : Int -> Bool) (delta x : Int) :
    eastResidual m (fun y => row (y + delta)) x = eastResidual m row (x + delta) := by
  dsimp only [eastResidual]
  let f : Int -> Bool := fun z => if z = (x + delta) - (m : Int) then false else row z
  have hfn : (fun y : Int => if y = x - (m : Int) then false else row (y + delta)) = (fun y : Int => f (y + delta)) := by
    funext y; dsimp only [f]; by_cases hy : y = x - (m : Int)
    · rw [ite_eq_left hy, ite_eq_left (by omega)]
    · rw [ite_eq_right hy, ite_eq_right (by omega)]
  rw [hfn, iterStepRow_shift m f delta x]

/-- Exact `m`-step left-permutive decomposition and `2m`-cell eastern locality: for every `m : Nat`,
`evol r0 (t + m) x = xor (evol r0 t (x - m)) (eastResidual m (evol r0 t) x)` where `eastResidual m`
depends only on `[x - m + 1, x + m]`, yielding the westward strip inversion formula at `x0 - 1`. -/
theorem iter_step_left_permutive_and_east_locality (m : Nat) (r0 : Int -> Bool) :
    (forall (t : Nat) (x : Int),
      evol r0 (t + m) x = xor (evol r0 t (x - (m : Int))) (eastResidual m (evol r0 t) x)) ∧
    (forall (f g : Int -> Bool) (x : Int),
      (forall y : Int, x - (m : Int) + 1 ≤ y -> y ≤ x + (m : Int) -> f y = g y) ->
      eastResidual m f x = eastResidual m g x) ∧
    (forall (t : Nat) (x0 : Int),
      evol r0 t (x0 - 1) =
        xor (evol r0 (t + m) (x0 + (m : Int) - 1)) (eastResidual m (evol r0 t) (x0 + (m : Int) - 1))) := by
  have hdecomp : forall (t : Nat) (x : Int),
      evol r0 (t + m) x = xor (evol r0 t (x - (m : Int))) (eastResidual m (evol r0 t) x) := by
    intro t x
    rw [← iterStepRow_evol m r0 t x]
    let g : Int -> Bool := fun y => if y = x - (m : Int) then false else evol r0 t y
    have hex := iterStepRow_edge_xor m (evol r0 t) g x (fun y h1 _ => by
      dsimp only [g]; exact (ite_eq_right (by omega)).symm)
    have hg_edge : g (x - (m : Int)) = false := by dsimp only [g]; exact ite_eq_left rfl
    change xor (iterStepRow m (evol r0 t) x) (eastResidual m (evol r0 t) x) = _ at hex
    rw [hg_edge, Bool.xor_false] at hex
    have hcancel : forall a b c : Bool, xor a b = c -> a = xor c b := by
      intro a b c h; subst h; cases a <;> cases b <;> rfl
    exact hcancel _ _ _ hex
  refine ⟨hdecomp, fun f g x hall => ?_, fun t x0 => ?_⟩
  · dsimp only [eastResidual]
    refine iterStepRow_congr m _ _ x (fun y h1 h2 => ?_)
    by_cases hy : y = x - (m : Int)
    · rw [ite_eq_left hy, ite_eq_left hy]
    · rw [ite_eq_right hy, ite_eq_right hy]; exact hall y (by omega) h2
  · have hd := hdecomp t (x0 + (m : Int) - 1)
    rw [show x0 + (m : Int) - 1 - (m : Int) = x0 - 1 by omega] at hd
    rw [hd]; cases evol r0 t (x0 - 1) <;> cases eastResidual m (evol r0 t) (x0 + (m : Int) - 1) <;> rfl

/-! ### 2. Single-Phase Strobed & Sub-Luminally Drifting `2m`-Strip Westward Transfer -/

def strobedTrack (r0 : Int -> Bool) (m r : Nat) (p x0 j : Int) (s : Nat) : Bool :=
  evol r0 (m * s + r) (x0 + (s : Int) * p + j)

private theorem natCast_mul_eq : forall a b : Nat, (((a * b : Nat) : Int)) = (a : Int) * (b : Int)
  | 0, _ => by simp
  | a + 1, b => by
    rw [Nat.succ_mul, show (((a * b + b : Nat) : Int)) = (((a * b : Nat) : Int)) + (b : Int) by omega,
        natCast_mul_eq a b, show (((a + 1 : Nat) : Int)) = (a : Int) + 1 by omega, Int.add_mul, Int.one_mul]

private theorem strobed_west_one_transfer (r0 : Int -> Bool) (m r : Nat) (hm : 1 ≤ m)
    (p x0 : Int) (hlo : -(m : Int) < p) (hhi : p < (m : Int)) (s0 P : Nat)
    (hstrip : forall (j : Fin (2 * m)) (s : Nat), s0 ≤ s ->
      strobedTrack r0 m r p x0 (j.val : Int) (s + P) = strobedTrack r0 m r p x0 (j.val : Int) s) :
    forall s : Nat, s0 ≤ s ->
      strobedTrack r0 m r p x0 (-1) (s + P) = strobedTrack r0 m r p x0 (-1) s := by
  intro s hs
  let t1 := m * s + r
  let t2 := m * (s + P) + r
  let X1 := x0 + (s : Int) * p
  let X2 := x0 + (((s + P : Nat) : Int)) * p
  have hinv1 := (iter_step_left_permutive_and_east_locality m r0).2.2 t1 X1
  have hinv2 := (iter_step_left_permutive_and_east_locality m r0).2.2 t2 X2
  dsimp only [strobedTrack]
  rw [show x0 + (((s + P : Nat) : Int)) * p + -1 = X2 - 1 by dsimp only [X2]; omega,
      show x0 + (s : Int) * p + -1 = X1 - 1 by dsimp only [X1]; omega,
      hinv2, hinv1]
  -- 1. Match top cells at `t + m` using `j_top = m - 1 - p` (`0 <= j_top < 2 * m` since `-m < p < m`!):
  let j_top : Nat := ((m : Int) - 1 - p).toNat
  have hj_lt : j_top < 2 * m := by dsimp only [j_top]; omega
  have hj_eq : (j_top : Int) = (m : Int) - 1 - p := Int.toNat_of_nonneg (by omega)
  have htop : evol r0 (t2 + m) (X2 + (m : Int) - 1) = evol r0 (t1 + m) (X1 + (m : Int) - 1) := by
    have ht1m : t1 + m = m * (s + 1) + r := by dsimp only [t1]; rw [Nat.mul_add, Nat.mul_one]; omega
    have ht2m : t2 + m = m * (s + 1 + P) + r := by dsimp only [t2]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hX1m : X1 + (m : Int) - 1 = x0 + (((s + 1 : Nat) : Int)) * p + (j_top : Int) := by
      dsimp only [X1]; rw [hj_eq, show (((s + 1 : Nat) : Int)) = (s : Int) + 1 by omega, Int.add_mul, Int.one_mul]; omega
    have hX2m : X2 + (m : Int) - 1 = x0 + (((s + 1 + P : Nat) : Int)) * p + (j_top : Int) := by
      dsimp only [X2]; rw [hj_eq, show (((s + 1 + P : Nat) : Int)) = (((s + P : Nat) : Int)) + 1 by omega, Int.add_mul, Int.one_mul]; omega
    rw [ht1m, ht2m, hX1m, hX2m]
    exact hstrip ⟨j_top, hj_lt⟩ (s + 1) (by omega)
  -- 2. Match `eastResidual` using shift invariance `delta = X2 - X1` + `2m`-cell locality:
  have heast : eastResidual m (evol r0 t2) (X2 + (m : Int) - 1) = eastResidual m (evol r0 t1) (X1 + (m : Int) - 1) := by
    have hsh := eastResidual_shift m (evol r0 t2) (X2 - X1) (X1 + (m : Int) - 1)
    rw [show (X1 + (m : Int) - 1) + (X2 - X1) = X2 + (m : Int) - 1 by omega] at hsh
    rw [← hsh]
    refine (iter_step_left_permutive_and_east_locality m r0).2.1 _ _ (X1 + (m : Int) - 1) (fun y hy1 hy2 => ?_)
    let j_y : Nat := (y - X1).toNat
    have hjy_lt : j_y < 2 * m := by dsimp only [j_y]; omega
    have hjy_eq : (j_y : Int) = y - X1 := Int.toNat_of_nonneg (by omega)
    have hy2_pos : y + (X2 - X1) = x0 + (((s + P : Nat) : Int)) * p + (j_y : Int) := by dsimp only [X1, X2] at hjy_eq ⊢; omega
    have hy1_pos : y = x0 + (s : Int) * p + (j_y : Int) := by dsimp only [X1] at hjy_eq ⊢; omega
    rw [hy2_pos]; conv => rhs; rw [hy1_pos]
    exact hstrip ⟨j_y, hjy_lt⟩ s hs
  rw [htop, heast]

/-- Zero-delay westward period transfer for single-phase strobed (`t = m * s + r`) and sub-luminally
drifting (`-m < p < m`) `2m`-column strips: if the `2m` tracks `0 <= j < 2m` share macro-period `P`
from `s0`, then every western track `-d` (`d : Nat`) shares macro-period `P` from the same `s0`. -/
theorem strobed_drifting_strip_westward_period_transfer (r0 : Int -> Bool) (m r : Nat) (hm : 1 ≤ m)
    (p x0 : Int) (hlo : -(m : Int) < p) (hhi : p < (m : Int)) (s0 P : Nat)
    (hstrip : forall (j : Fin (2 * m)) (s : Nat), s0 ≤ s ->
      strobedTrack r0 m r p x0 (j.val : Int) (s + P) = strobedTrack r0 m r p x0 (j.val : Int) s) :
    forall (d s : Nat), s0 ≤ s ->
      strobedTrack r0 m r p x0 (-(d : Int)) (s + P) = strobedTrack r0 m r p x0 (-(d : Int)) s := by
  have hall_d : forall (n : Nat) (y0 : Int),
      (forall (j : Fin (2 * m)) (s : Nat), s0 ≤ s ->
        strobedTrack r0 m r p y0 (j.val : Int) (s + P) = strobedTrack r0 m r p y0 (j.val : Int) s) ->
      forall s : Nat, s0 ≤ s ->
        strobedTrack r0 m r p y0 (-(n : Int)) (s + P) = strobedTrack r0 m r p y0 (-(n : Int)) s := by
    intro n; induction n with
    | zero =>
      intro y0 hy s hs
      have h0 := hy ⟨0, by omega⟩ s hs
      simpa [strobedTrack] using h0
    | succ n' ihn =>
      intro y0 hy s hs
      have hm1 := strobed_west_one_transfer r0 m r hm p y0 hlo hhi s0 P hy
      have hy_shift : forall (j : Fin (2 * m)) (s' : Nat), s0 ≤ s' ->
          strobedTrack r0 m r p (y0 - 1) (j.val : Int) (s' + P) = strobedTrack r0 m r p (y0 - 1) (j.val : Int) s' := by
        intro ⟨jv, hjv⟩ s' hs'
        rcases jv with _ | j'
        · have h := hm1 s' hs'
          dsimp only [strobedTrack] at h ⊢
          rw [Int.ofNat_zero]
          rwa [show (y0 - 1) + (((s' + P : Nat) : Int)) * p + 0 = y0 + (((s' + P : Nat) : Int)) * p + -1 by omega,
               show (y0 - 1) + (s' : Int) * p + 0 = y0 + (s' : Int) * p + -1 by omega]
        · have h := hy ⟨j', by omega⟩ s' hs'
          dsimp only [strobedTrack] at h ⊢
          rwa [show (y0 - 1) + (((s' + P : Nat) : Int)) * p + (((j' + 1 : Nat) : Int)) = y0 + (((s' + P : Nat) : Int)) * p + (j' : Int) by omega,
               show (y0 - 1) + (s' : Int) * p + (((j' + 1 : Nat) : Int)) = y0 + (s' : Int) * p + (j' : Int) by omega]
      have hrec := ihn (y0 - 1) hy_shift s hs
      dsimp only [strobedTrack] at hrec ⊢
      rwa [show y0 + (((s + P : Nat) : Int)) * p + -(((n' + 1 : Nat) : Int)) = (y0 - 1) + (((s + P : Nat) : Int)) * p + -(n' : Int) by omega,
           show y0 + (s : Int) * p + -(((n' + 1 : Nat) : Int)) = (y0 - 1) + (s : Int) * p + -(n' : Int) by omega]
  exact fun d s hs => hall_d d x0 hstrip s hs

/-! ### 3. Unconditional Single-Phase Strobed `2m`-Strip Aperiodicity -/

def HasLeftmostBlack (r0 : Int -> Bool) (ell : Int) : Prop :=
  r0 ell = true ∧ forall x : Int, x < ell -> r0 x = false

private theorem evol_west_front {r0 : Int -> Bool} {ell : Int} (h : HasLeftmostBlack r0 ell) :
    forall t : Nat, (forall x : Int, x < ell - (t : Int) -> evol r0 t x = false) ∧
                    evol r0 t (ell - (t : Int)) = true
  | 0 => ⟨fun x hx => h.2 x (by omega), by dsimp only [evol]; rw [Int.ofNat_zero, Int.sub_zero]; exact h.1⟩
  | t + 1 => by
    obtain ⟨hvac, hedge⟩ := evol_west_front h t
    refine ⟨fun x hx => ?_, ?_⟩
    · dsimp only [evol]; rw [hvac (x - 1) (by omega), hvac x (by omega), hvac (x + 1) (by omega)]; rfl
    · dsimp only [evol]
      have hl : evol r0 t (ell - (((t + 1 : Nat) : Int)) - 1) = false := hvac _ (by omega)
      have hc : evol r0 t (ell - (((t + 1 : Nat) : Int))) = false := hvac _ (by omega)
      have hr : evol r0 t (ell - (((t + 1 : Nat) : Int)) + 1) = true := by
        rw [show ell - (((t + 1 : Nat) : Int)) + 1 = ell - (t : Int) by omega]; exact hedge
      rw [hl, hc, hr]; rfl

private theorem periodic_nat_mul {f : Nat -> Bool} {T P : Nat} (hf : forall t, T ≤ t -> f (t + P) = f t) :
    forall (k t : Nat), T ≤ t -> f (t + k * P) = f t
  | 0, t, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, t, ht => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hf (t + k * P) (by omega), periodic_nat_mul hf k t ht]

private theorem common_period_fin : forall (K : Nat) (g : Fin K -> Nat -> Bool),
    (forall j : Fin K, EventuallyPeriodic (g j)) ->
    exists s0 P : Nat, 0 < P ∧ forall (j : Fin K) (s : Nat), s0 ≤ s -> g j (s + P) = g j s
  | 0, _, _ => ⟨0, 1, by omega, fun j => nomatch j⟩
  | K + 1, g, hall => by
    obtain ⟨T0, P0, hP0, hg0⟩ := hall ⟨0, Nat.succ_pos K⟩
    obtain ⟨Tr, Pr, hPr, hgr⟩ := common_period_fin K (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    refine ⟨T0 + Tr, P0 * Pr, Nat.mul_pos hP0 hPr, ?_⟩
    rintro ⟨_ | j', hj⟩ s hs
    · rw [Nat.mul_comm P0 Pr]; exact periodic_nat_mul hg0 Pr s (by omega)
    · exact periodic_nat_mul (hgr ⟨j', Nat.lt_of_succ_lt_succ hj⟩) P0 s (by omega)

/-- Unconditional single-phase strobed `2m`-strip aperiodicity theorem: for every initial row `r0`
with a leftmost black cell `ell`, every stride `m >= 1`, every phase `r : Nat`, every sub-luminal
drift `-m < p < m`, and every `x0 : Int`, not all `2m` strobed tracks `0 <= j < 2m` along
`s |-> m * s + r` can be eventually periodic. -/
theorem strobed_drifting_strip_not_periodic (r0 : Int -> Bool) (ell : Int) (hlb : HasLeftmostBlack r0 ell)
    (m r : Nat) (hm : 1 ≤ m) (p x0 : Int) (hlo : -(m : Int) < p) (hhi : p < (m : Int)) :
    ¬ (forall j : Fin (2 * m), EventuallyPeriodic (strobedTrack r0 m r p x0 (j.val : Int))) := by
  intro hall
  obtain ⟨s0, P, hP, hstrip⟩ := common_period_fin (2 * m) (fun j => strobedTrack r0 m r p x0 (j.val : Int)) hall
  have hwest := strobed_drifting_strip_westward_period_transfer r0 m r hm p x0 hlo hhi s0 P hstrip
  -- Notice `(x0 + s * p) - (ell - (m * s + r)) = x0 + r - ell + s * (p + m)` grows by `>= 1` per step `s`!
  let base : Int := x0 + (r : Int) + (s0 : Int) * (p + (m : Int))
  let pad : Nat := (ell - base).toNat
  let s_star : Nat := s0 + pad
  have hs_ge : s0 ≤ s_star := by dsimp only [s_star]; omega
  have hpos_ge : ell - (((m * (s_star + P) + r : Nat) : Int)) ≤ x0 + (((s_star + P : Nat) : Int)) * p := by
    have hpm1 : 1 ≤ p + (m : Int) := by omega
    have hmul : (((pad + P : Nat) : Int)) * 1 ≤ (((pad + P : Nat) : Int)) * (p + (m : Int)) :=
      Int.mul_le_mul_of_nonneg_left hpm1 (by omega)
    rw [Int.mul_one, Int.mul_add] at hmul
    have hpad : ell - base ≤ (pad : Int) := by dsimp only [pad]; omega
    dsimp only [base] at hpad; rw [Int.mul_add] at hpad
    have hcast_t : (((m * (s_star + P) + r : Nat) : Int)) = (m : Int) * ((s0 : Int) + (((pad + P : Nat) : Int))) + (r : Int) := by
      rw [show (((m * (s_star + P) + r : Nat) : Int)) = (((m * (s_star + P) : Nat) : Int)) + (r : Int) by omega,
          natCast_mul_eq m (s_star + P), show s_star + P = s0 + (pad + P) by dsimp only [s_star]; omega,
          show (((s0 + (pad + P) : Nat) : Int)) = (s0 : Int) + (((pad + P : Nat) : Int)) by omega]
    have hcast_s : (((s_star + P : Nat) : Int)) = (s0 : Int) + (((pad + P : Nat) : Int)) := by dsimp only [s_star]; omega
    rw [hcast_t, hcast_s, Int.mul_add, Int.add_mul, Int.mul_comm (m : Int) (s0 : Int), Int.mul_comm (m : Int) (((pad + P : Nat) : Int))]
    omega
  let d_int : Int := (x0 + (((s_star + P : Nat) : Int)) * p) - (ell - (((m * (s_star + P) + r : Nat) : Int)))
  let d : Nat := d_int.toNat
  have hd_eq : (d : Int) = d_int := Int.toNat_of_nonneg (by dsimp only [d_int]; omega)
  have hper := hwest d s_star hs_ge
  dsimp only [strobedTrack] at hper
  have hcell1 : x0 + (((s_star + P : Nat) : Int)) * p + -(d : Int) = ell - (((m * (s_star + P) + r : Nat) : Int)) := by
    dsimp only [d_int] at hd_eq; omega
  have hcell0_lt : x0 + (s_star : Int) * p + -(d : Int) < ell - (((m * s_star + r : Nat) : Int)) := by
    dsimp only [d_int] at hd_eq
    have hP_pm : 1 ≤ (P : Int) * (p + (m : Int)) := by
      have h1 : (1 : Int) * 1 ≤ (P : Int) * (p + (m : Int)) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      simpa using h1
    rw [Int.mul_add] at hP_pm
    have hc1 : (((m * (s_star + P) + r : Nat) : Int)) = (((m * s_star + r : Nat) : Int)) + (P : Int) * (m : Int) := by
      rw [Nat.mul_add, show m * s_star + m * P + r = (m * s_star + r) + m * P by omega,
          show ((((m * s_star + r) + m * P : Nat) : Int)) = (((m * s_star + r : Nat) : Int)) + (((m * P : Nat) : Int)) by omega,
          natCast_mul_eq m P, Int.mul_comm]
    have hc2 : (((s_star + P : Nat) : Int)) * p = (s_star : Int) * p + (P : Int) * p := by
      rw [show (((s_star + P : Nat) : Int)) = (s_star : Int) + (P : Int) by omega, Int.add_mul]
    rw [hc1, hc2] at hd_eq; omega
  have htr : evol r0 (m * (s_star + P) + r) (x0 + (((s_star + P : Nat) : Int)) * p + -(d : Int)) = true := by
    rw [hcell1]; exact (evol_west_front hlb (m * (s_star + P) + r)).2
  have hfa : evol r0 (m * s_star + r) (x0 + (s_star : Int) * p + -(d : Int)) = false :=
    (evol_west_front hlb (m * s_star + r)).1 _ hcell0_lt
  rw [htr, hfa] at hper; nomatch hper

/-! ### 4. Two-Step (`m = 2`) `75%` Masked-Fourth-Column Strobed Aperiodicity -/

def twoStepMask4 (b c d e : Bool) : Bool :=
  (!d) && (!(xor b c)) && e

/-- Two-step (`m = 2`) `75%` masked-fourth-column border theorem: (1) `evol r0 (t + 2) (x0 + 1)`
reads `evol r0 t (x0 + 3)` solely through `twoStepMask4` (which vanishes on `6` of the `8`
triples `(b, c, d)`), and (2) for every initial row `r0` with a leftmost black cell `ell`,
every phase `r : Nat`, and every `x0 : Int`, the three strobed columns `x0, x0 + 1, x0 + 2`
along `s |-> 2 * s + r` and the masked fourth stream cannot all four be eventually periodic. -/
theorem two_step_strobed_masked_fourth_column_aperiodicity (r0 : Int -> Bool) (ell : Int)
    (hlb : HasLeftmostBlack r0 ell) (r : Nat) (x0 : Int) :
    (forall t : Nat,
      let b := evol r0 t x0; let c := evol r0 t (x0 + 1); let d := evol r0 t (x0 + 2); let e := evol r0 t (x0 + 3)
      evol r0 t (x0 - 1) = xor (evol r0 (t + 2) (x0 + 1))
        (xor (b || c) ((xor b (c || d)) || (xor c (d || twoStepMask4 b c d e))))) ∧
    ¬ (EventuallyPeriodic (fun s => evol r0 (2 * s + r) x0) ∧
       EventuallyPeriodic (fun s => evol r0 (2 * s + r) (x0 + 1)) ∧
       EventuallyPeriodic (fun s => evol r0 (2 * s + r) (x0 + 2)) ∧
       EventuallyPeriodic (fun s => twoStepMask4 (evol r0 (2 * s + r) x0) (evol r0 (2 * s + r) (x0 + 1))
                                                 (evol r0 (2 * s + r) (x0 + 2)) (evol r0 (2 * s + r) (x0 + 3)))) := by
  have halg : forall t : Nat,
      let b := evol r0 t x0; let c := evol r0 t (x0 + 1); let d := evol r0 t (x0 + 2); let e := evol r0 t (x0 + 3)
      evol r0 t (x0 - 1) = xor (evol r0 (t + 2) (x0 + 1))
        (xor (b || c) ((xor b (c || d)) || (xor c (d || twoStepMask4 b c d e)))) := by
    intro t
    change evol r0 t (x0 - 1) = xor (rule (rule (evol r0 t (x0 + 1 - 1 - 1)) (evol r0 t (x0 + 1 - 1)) (evol r0 t (x0 + 1 - 1 + 1)))
                                          (rule (evol r0 t (x0 + 1 - 1)) (evol r0 t (x0 + 1)) (evol r0 t (x0 + 1 + 1)))
                                          (rule (evol r0 t (x0 + 1 + 1 - 1)) (evol r0 t (x0 + 1 + 1)) (evol r0 t (x0 + 1 + 1 + 1)))) _
    rw [show x0 + 1 - 1 - 1 = x0 - 1 by omega, show x0 + 1 - 1 = x0 by omega,
        show x0 + 1 + 1 - 1 = x0 + 1 by omega,
        show x0 + 1 + 1 = x0 + 2 by omega, show x0 + 2 + 1 = x0 + 3 by omega]
    dsimp only [rule, twoStepMask4]
    cases evol r0 t (x0 - 1) <;> cases evol r0 t x0 <;> cases evol r0 t (x0 + 1) <;> cases evol r0 t (x0 + 2) <;> cases evol r0 t (x0 + 3) <;> rfl
  refine ⟨halg, fun ⟨ep0, ep1, ep2, epm⟩ => ?_⟩
  -- Obtain common period `(s0, P)` across `(c0, c1, c2, mask4)`:
  let g4 : Fin 4 -> Nat -> Bool
    | ⟨0, _⟩ => fun s => evol r0 (2 * s + r) x0
    | ⟨1, _⟩ => fun s => evol r0 (2 * s + r) (x0 + 1)
    | ⟨2, _⟩ => fun s => evol r0 (2 * s + r) (x0 + 2)
    | ⟨_ + 3, _⟩ => fun s => twoStepMask4 (evol r0 (2 * s + r) x0) (evol r0 (2 * s + r) (x0 + 1)) (evol r0 (2 * s + r) (x0 + 2)) (evol r0 (2 * s + r) (x0 + 3))
  obtain ⟨s0, P, hP, hg4⟩ := common_period_fin 4 g4 (by
    rintro ⟨_ | _ | _ | _, _⟩
    · exact ep0
    · exact ep1
    · exact ep2
    · exact epm)
  -- Deduce `EventuallyPeriodic (fun s => evol r0 (2 * s + r) (x0 - 1))` directly from `halg`!
  have epm1 : EventuallyPeriodic (fun s => evol r0 (2 * s + r) (x0 - 1)) := by
    refine ⟨s0, P, hP, fun s hs => ?_⟩
    have ha1 := halg (2 * (s + P) + r)
    have ha0 := halg (2 * s + r)
    dsimp only at ha1 ha0
    have htop : evol r0 (2 * (s + P) + r + 2) (x0 + 1) = evol r0 (2 * s + r + 2) (x0 + 1) := by
      have e1 : 2 * (s + P) + r + 2 = 2 * (s + 1 + P) + r := by omega
      have e0 : 2 * s + r + 2 = 2 * (s + 1) + r := by omega
      rw [e1, e0]; exact hg4 ⟨1, by decide⟩ (s + 1) (by omega)
    have hb_eq : evol r0 (2 * (s + P) + r) x0 = evol r0 (2 * s + r) x0 := hg4 ⟨0, by decide⟩ s hs
    have hc_eq : evol r0 (2 * (s + P) + r) (x0 + 1) = evol r0 (2 * s + r) (x0 + 1) := hg4 ⟨1, by decide⟩ s hs
    have hd_eq : evol r0 (2 * (s + P) + r) (x0 + 2) = evol r0 (2 * s + r) (x0 + 2) := hg4 ⟨2, by decide⟩ s hs
    have hm_eq : twoStepMask4 (evol r0 (2 * (s + P) + r) x0) (evol r0 (2 * (s + P) + r) (x0 + 1)) (evol r0 (2 * (s + P) + r) (x0 + 2)) (evol r0 (2 * (s + P) + r) (x0 + 3)) =
                 twoStepMask4 (evol r0 (2 * s + r) x0) (evol r0 (2 * s + r) (x0 + 1)) (evol r0 (2 * s + r) (x0 + 2)) (evol r0 (2 * s + r) (x0 + 3)) :=
      hg4 ⟨3, by decide⟩ s hs
    dsimp only; rw [ha1, ha0, htop, hm_eq, hb_eq, hc_eq, hd_eq]
  -- Now `(x0 - 1, x0, x0 + 1, x0 + 2)` are FOUR UNMASKED PERIODIC STROBED COLUMNS (`m = 2, p = 0`)!
  refine strobed_drifting_strip_not_periodic r0 ell hlb 2 r (by omega) 0 (x0 - 1) (by omega) (by omega) (fun ⟨jv, hjv⟩ => ?_)
  have hzero_p : forall (z : Int), strobedTrack r0 2 r 0 (x0 - 1) z = (fun s => evol r0 (2 * s + r) ((x0 - 1) + z)) := by
    intro z; funext s; dsimp only [strobedTrack]; rw [Int.mul_zero, Int.add_zero]
  rcases jv with _ | _ | _ | _ | j_bad
  · dsimp only; rw [hzero_p, Int.ofNat_zero, Int.add_zero]; exact epm1
  · dsimp only; rw [hzero_p, show (x0 - 1) + (((0 + 1 : Nat) : Int)) = x0 by omega]; exact ep0
  · dsimp only; rw [hzero_p, show (x0 - 1) + (((0 + 1 + 1 : Nat) : Int)) = x0 + 1 by omega]; exact ep1
  · dsimp only; rw [hzero_p, show (x0 - 1) + (((0 + 1 + 1 + 1 : Nat) : Int)) = x0 + 2 by omega]; exact ep2
  · omega

private theorem realize_col_helper (R : Int -> Bool) (c : Nat -> Bool) :
    exists r0 : Int -> Bool, (forall x : Int, 1 ≤ x -> r0 x = R x) ∧ (forall t : Nat, evol r0 t 0 = c t) := by
  obtain ⟨r0, hR, hc, _⟩ := column_realizable_unique R c
  exact ⟨r0, hR, hc⟩

/-! ### 5. Single-Column Phase-Decoupled Realizability on `Int` (`Sharpness of Width > 1`) -/

def isPow2Aux : Nat -> Nat -> Bool
  | 0, n => n == 1
  | fuel + 1, n => if n ≤ 1 then n == 1 else (n % 2 == 0) && isPow2Aux fuel (n / 2)

def isPow2 (n : Nat) : Bool := isPow2Aux n n

private theorem isPow2Aux_ge : forall (fuel n : Nat), n ≤ fuel ->
    (forall k : Nat, n = 2 ^ k -> isPow2Aux fuel n = true) ∧
    (forall k : Nat, 2 ^ k < n -> n < 2 ^ (k + 1) -> isPow2Aux fuel n = false)
  | 0, n, hn => ⟨fun k hk => by have := Nat.two_pow_pos k; omega, fun k h1 _ => by have := Nat.two_pow_pos k; omega⟩
  | fuel + 1, n, hn => by
    refine ⟨fun k hk => ?_, fun k hlo hhi => ?_⟩
    · dsimp only [isPow2Aux]
      rcases k with _ | k'
      · subst hk; rfl
      · have hp : 2 ^ (k' + 1) = 2 ^ k' * 2 := Nat.pow_succ 2 k'
        have hgt1 : ¬ (n ≤ 1) := by have := Nat.two_pow_pos k'; omega
        rw [ite_eq_right hgt1]
        have hev : (n % 2 == 0) = true := beq_iff_eq.mpr (by omega)
        have hdiv : n / 2 = 2 ^ k' := by omega
        rw [hev, Bool.true_and, hdiv]
        exact (isPow2Aux_ge fuel (2 ^ k') (by omega)).1 k' rfl
    · dsimp only [isPow2Aux]
      have hgt1 : ¬ (n ≤ 1) := by have := Nat.two_pow_pos k; omega
      rw [ite_eq_right hgt1]
      by_cases hev : n % 2 = 0
      · rcases k with _ | k'
        · have : 2 ^ 0 = 1 := rfl; have : 2 ^ 1 = 2 := rfl; omega
        · have hp1 : 2 ^ (k' + 1) = 2 ^ k' * 2 := Nat.pow_succ 2 k'
          have hp2 : 2 ^ (k' + 2) = 2 ^ (k' + 1) * 2 := Nat.pow_succ 2 (k' + 1)
          have hevb : (n % 2 == 0) = true := beq_iff_eq.mpr hev
          rw [hevb, Bool.true_and]
          exact (isPow2Aux_ge fuel (n / 2) (by omega)).2 k' (by omega) (by omega)
      · rw [beq_false_of_ne hev, Bool.false_and]

private theorem not_eventuallyPeriodic_isPow2 : ¬ EventuallyPeriodic isPow2 := by
  rintro ⟨T, P, hP, hper⟩
  have hlt_pow : forall x : Nat, x < 2 ^ x := by
    intro x; induction x with | zero => decide | succ x' ih => rw [Nat.pow_succ]; omega
  let k := T + P + 1
  have hk_lt : T + P + 1 < 2 ^ k := hlt_pow k
  have hT_le : T ≤ 2 ^ k := by omega
  have heq := hper (2 ^ k) hT_le
  have htr : isPow2 (2 ^ k) = true := (isPow2Aux_ge (2 ^ k) (2 ^ k) (Nat.le_refl _)).1 k rfl
  have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hfa : isPow2 (2 ^ k + P) = false := (isPow2Aux_ge (2 ^ k + P) (2 ^ k + P) (Nat.le_refl _)).2 k (by omega) (by omega)
  rw [htr, hfa] at heq; nomatch heq

/-- Single-column phase-decoupled realizability on `Int`: (1) `isPow2` is unconditionally not
eventually periodic, and (2) for every stride `m >= 2`, phase `r < m`, on-phase target sequence
`p_on : Nat -> Bool`, non-eventually-periodic sequence `q_off : Nat -> Bool`, and eastern half
`R : Int -> Bool`, there exists an initial row `r0 : Int -> Bool` agreeing with `R` on `p >= 1`
whose center column equals `p_on s` along `s |-> m * s + r` while `fun t => evol r0 t 0` is
not eventually periodic. -/
theorem single_column_phase_decoupled_realizability :
    ¬ EventuallyPeriodic isPow2 ∧
    forall (m r : Nat), 2 ≤ m -> r < m ->
    forall (p_on q_off : Nat -> Bool), ¬ EventuallyPeriodic q_off ->
    forall (R : Int -> Bool), exists r0 : Int -> Bool,
      (forall x : Int, 1 ≤ x -> r0 x = R x) ∧
      (forall s : Nat, evol r0 (m * s + r) 0 = p_on s) ∧
      ¬ EventuallyPeriodic (fun t => evol r0 t 0) := by
  refine ⟨not_eventuallyPeriodic_isPow2, fun m r hm hr p_on q_off hq R => ?_⟩
  let targetCol : Nat -> Bool := fun t => if t % m = r then p_on (t / m) else q_off (t / m)
  obtain ⟨r0, hR_ag, hcol_ag⟩ := realize_col_helper R targetCol
  refine ⟨r0, hR_ag, fun s => ?_, fun hep => hq ?_⟩
  · rw [hcol_ag (m * s + r)]; dsimp only [targetCol]
    have hmod : (m * s + r) % m = r := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hdiv : (m * s + r) / m = s := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [hmod, ite_eq_left rfl, hdiv]
  · obtain ⟨T0, P0, hP0, hper⟩ := hep
    let r_alt : Nat := (r + 1) % m
    have hralt_lt : r_alt < m := Nat.mod_lt _ (by omega)
    have hralt_ne : r_alt ≠ r := by
      by_cases hr1 : r + 1 < m
      · dsimp only [r_alt]; rw [Nat.mod_eq_of_lt hr1]; omega
      · have hrm : r + 1 = m := by omega
        dsimp only [r_alt]; rw [hrm, Nat.mod_self]; omega
    have hq_eq : forall s : Nat, evol r0 (m * s + r_alt) 0 = q_off s := by
      intro s; rw [hcol_ag (m * s + r_alt)]; dsimp only [targetCol]
      have hmod : (m * s + r_alt) % m = r_alt := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hralt_lt]
      have hdiv : (m * s + r_alt) / m = s := by rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hralt_lt, Nat.zero_add]
      rw [hmod, ite_eq_right hralt_ne, hdiv]
    refine ⟨T0, P0, hP0, fun s hs => ?_⟩
    rw [← hq_eq (s + P0), ← hq_eq s]
    have ht_eq : m * (s + P0) + r_alt = (m * s + r_alt) + m * P0 := by rw [Nat.mul_add]; omega
    rw [ht_eq]
    exact periodic_nat_mul (f := fun t => evol r0 t 0) hper m (m * s + r_alt) (by have : 1 * s ≤ m * s := Nat.mul_le_mul_right s (by omega); omega)

end Ruliology.CellularAutomata.Rule30StrobedBorders
