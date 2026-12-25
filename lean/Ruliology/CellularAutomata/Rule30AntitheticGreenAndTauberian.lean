module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Additive null Green's functions, Western-Cone defect equivalences, and Tauberian moment-ray laws for Rule 30 Problem 2

Establishes five exact structural identities and bidirectional (`↔`) characterizations of `Problem2`:

1. Additive null Green's function `spinCellP2 (t + 1) x + spinCellP2 t (x - 1) = 2 * nullDefectP2 t x`
   (`nullDefectP2 = 1_{100} - 1_{000}`) and exact all-time Western-Cone representation
   `2 * blackCount N - N = westEdgeRemP2 N + 2 * westConeChargeP2 N` (`0 <= westEdgeRemP2 N <= 2`,
   `antithetic_null_green_and_western_cone_identity`).
2. Unconditional `Problem2 <-> westConeChargeP2 N = o(N)` equivalence and arbitrary-depth `L`
   lateral staircase cancellation (`problem2_western_cone_and_lateral_staircase_equivalences`).
3. Exact 1-Lipschitz forward/backward Fejer window inequalities, discrete Abel summation
   `moment1SumP2 f N + fejerSumP2 f N = (N - 1) * discP2 f N`, and discrete ODE step
   (`abel_fejer_moment_identities_and_lipschitz_window`).
4. Hardy-Littlewood three-way Tauberian equivalences `Problem2 <-> fejerSumP2 center N = o(N^2)`
   `<-> moment1SumP2 center N = o(N^2)` (`problem2_tauberian_fejer_and_moment_equivalences`).
5. Dyadic-mantissa ray characterization `Problem2 <->` density `1/2` along every odd-mantissa
   ray `k |-> (2 * s + 1) * 2^k` (`problem2_dyadic_mantissa_ray_equivalence`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AntitheticGreenAndTauberian
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)

/-! ### 1. Core Discrepancy Helpers, Lightcone Vacuum Bound, & Additive Null Green's Function -/

private theorem if_true_p2 {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) : (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem if_false_p2 {α : Type} {P : Prop} [Decidable P] (hn : ¬ P) (a b : α) : (if P then a else b) = b := by
  split
  · next h => exact absurd h hn
  · rfl

def onesCountP2 (f : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => onesCountP2 f n + (if f n then 1 else 0)

def spinValP2 (b : Bool) : Int := if b then 1 else -1

def discP2 (f : Nat -> Bool) (n : Nat) : Int := 2 * (onesCountP2 f n : Int) - (n : Int)

def DensityHalfP2 (f : Nat -> Bool) : Prop :=
  forall k : Nat, 0 < k -> exists N : Nat, forall n : Nat, N ≤ n -> k * (discP2 f n).natAbs ≤ n

private theorem blackCount_eq_onesCountP2 : forall n : Nat, blackCount n = onesCountP2 center n
  | 0 => rfl
  | n + 1 => by
    have hsucc : blackCount (n + 1) = blackCount n + ((List.filter center [n]).length) := by
      unfold blackCount; rw [List.range_succ, List.filter_append, List.length_append]
    rw [hsucc, blackCount_eq_onesCountP2 n]; dsimp only [onesCountP2]
    cases hc : center n <;> simp [List.filter, hc]

private theorem problem2_iff_densityHalfP2_center : Problem2 ↔ DensityHalfP2 center := by
  unfold Problem2 DensityHalfP2 discP2
  refine Iff.intro (fun h k hk => ?_) (fun h k hk => ?_)
  · obtain ⟨N, hN⟩ := h k hk; refine ⟨N, fun n hn => ?_⟩; rw [← blackCount_eq_onesCountP2 n]; exact hN n hn
  · obtain ⟨N, hN⟩ := h k hk; refine ⟨N, fun n hn => ?_⟩; rw [blackCount_eq_onesCountP2 n]; exact hN n hn

private theorem discP2_succ (f : Nat -> Bool) (n : Nat) : discP2 f (n + 1) = discP2 f n + spinValP2 (f n) := by
  dsimp only [discP2, onesCountP2, spinValP2]
  cases f n <;> simp <;> omega

private theorem discP2_step_natAbs_le_one (f : Nat -> Bool) (n : Nat) :
    (discP2 f (n + 1) - discP2 f n).natAbs ≤ 1 := by
  rw [discP2_succ]; dsimp only [spinValP2]; cases f n <;> simp <;> omega

private theorem cell_zero_eq_false_of_ne_p2 (x : Int) (hx : x ≠ 0) : cell 0 x = false := by
  first
  | (change (x == 0) = false; exact beq_eq_false_iff_ne.mpr hx)
  | (change decide (x = 0) = false; exact decide_eq_false hx)
  | (change (if x = 0 then true else false) = false; exact if_false_p2 hx true false)
  | simp [cell, hx]

private theorem cell_outside_cone_p2 : forall (t : Nat) (x : Int),
    (x < -(t : Int) ∨ (t : Int) < x) -> cell t x = false
  | 0, x, hout => cell_zero_eq_false_of_ne_p2 x (by omega)
  | t + 1, x, hout => by
    have hc : cell (t + 1) x = rule (cell t (x - 1)) (cell t x) (cell t (x + 1)) := rfl
    rw [hc, cell_outside_cone_p2 t (x - 1) (by omega),
        cell_outside_cone_p2 t x (by omega), cell_outside_cone_p2 t (x + 1) (by omega)]
    rfl

def spinCellP2 (t : Nat) (x : Int) : Int := spinValP2 (cell t x)

def nullDefectP2 (t : Nat) (x : Int) : Int :=
  (if cell t (x - 1) && !cell t x && !cell t (x + 1) then (1 : Int) else 0) -
  (if !cell t (x - 1) && !cell t x && !cell t (x + 1) then (1 : Int) else 0)

def altSignP2 : Nat -> Int
  | 0 => 1
  | m + 1 => - altSignP2 m

def rayDefectSumP2 : Nat -> Int -> Nat -> Int
  | _, _, 0 => 0
  | t, x, m + 1 => nullDefectP2 (t - 1) x - rayDefectSumP2 (t - 1) (x - 1) m

def westConeChargeP2 : Nat -> Int
  | 0 => 0
  | 1 => 0
  | t + 2 => westConeChargeP2 (t + 1) + rayDefectSumP2 (t + 1) 0 ((t + 1) / 2 + 1)

def westEdgeRemP2 : Nat -> Int
  | 0 => 0
  | 1 => 1
  | t + 2 => westEdgeRemP2 (t + 1) - altSignP2 ((t + 1) / 2 + 1)

/-- `+1` where row `t` of the evolution of `x` reads `100` around `p`, `-1` where it reads `000`, and
`0` otherwise. -/
def nullDefect (x : Int → Bool) (t : Nat) (p : Int) : Int :=
  (if evol x t (p - 1) && !evol x t p && !evol x t (p + 1) then (1 : Int) else 0) -
  (if !evol x t (p - 1) && !evol x t p && !evol x t (p + 1) then (1 : Int) else 0)

/-- The alternating sum of `nullDefect` over the `m` cells
`(t - 1, p), (t - 2, p - 1), ..., (t - m, p - m + 1)`, starting with a plus. -/
def rayDefect (x : Int → Bool) : Nat → Int → Nat → Int
  | _, _, 0 => 0
  | t, p, m + 1 => nullDefect x (t - 1) p - rayDefect x (t - 1) (p - 1) m

/-- The additive null Green identity on any row. -/
theorem spin_step (x : Int → Bool) (t : Nat) (p : Int) :
    spinValP2 (evol x (t + 1) p) + spinValP2 (evol x t (p - 1)) = 2 * nullDefect x t p := by
  rw [show evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) from rfl]
  unfold nullDefect
  cases evol x t (p - 1) <;> cases evol x t p <;> cases evol x t (p + 1) <;> decide

/-- The identity iterated `m` steps along a backward ray, on any row. -/
theorem spin_ray (x : Int → Bool) (m t : Nat) (p : Int) (h : m ≤ t) :
    spinValP2 (evol x t p) =
      altSignP2 m * spinValP2 (evol x (t - m) (p - m)) + 2 * rayDefect x t p m := by
  induction m generalizing t p with
  | zero => simp [altSignP2, rayDefect]
  | succ m ih =>
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have one := spin_step x s p
    have rest := ih s (p - 1) (by omega)
    simp only [altSignP2, rayDefect, Nat.add_sub_cancel]
    rw [show s + 1 - (m + 1) = s - m by omega,
      show p - ((m + 1 : Nat) : Int) = p - 1 - (m : Int) by omega, Int.neg_mul]
    omega

theorem nullDefect_natAbs_le_one (x : Int → Bool) (t : Nat) (p : Int) :
    (nullDefect x t p).natAbs ≤ 1 := by
  unfold nullDefect
  cases evol x t (p - 1) <;> cases evol x t p <;> cases evol x t (p + 1) <;> decide

theorem rayDefect_natAbs_le (x : Int → Bool) (m t : Nat) (p : Int) :
    (rayDefect x t p m).natAbs ≤ m := by
  induction m generalizing t p with
  | zero => simp [rayDefect]
  | succ m ih =>
    have one := nullDefect_natAbs_le_one x (t - 1) p
    have rest := ih (t - 1) (p - 1)
    simp only [rayDefect]; omega

/-- On the single seed `nullDefect` is `nullDefectP2`. -/
theorem nullDefect_seed (t : Nat) (p : Int) : nullDefect seed t p = nullDefectP2 t p := by
  simp only [nullDefect, nullDefectP2, evol_seed]

/-- On the single seed `rayDefect` is `rayDefectSumP2`. -/
theorem rayDefect_seed (m t : Nat) (p : Int) : rayDefect seed t p m = rayDefectSumP2 t p m := by
  induction m generalizing t p with
  | zero => rfl
  | succ m ih => simp only [rayDefect, rayDefectSumP2, ih, nullDefect_seed]

theorem altSignP2_natAbs : forall L : Nat, (altSignP2 L).natAbs = 1
  | 0 => rfl
  | L + 1 => by dsimp only [altSignP2]; rw [Int.natAbs_neg]; exact altSignP2_natAbs L

theorem altSignP2_add (m n : Nat) : altSignP2 (m + n) = altSignP2 m * altSignP2 n := by
  induction n with
  | zero => simp [altSignP2]
  | succ n ih => rw [← Nat.add_assoc]; simp only [altSignP2]; rw [ih, Int.mul_neg]

theorem altSignP2_even {m : Nat} (even : m % 2 = 0) : altSignP2 m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + k := ⟨m / 2, by omega⟩
  have one := altSignP2_natAbs k
  rw [altSignP2_add]
  rcases (by omega : altSignP2 k = 1 ∨ altSignP2 k = -1) with h | h <;> rw [h] <;> rfl

theorem altSignP2_odd {m : Nat} (odd : m % 2 = 1) : altSignP2 m = -1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [altSignP2]; rw [altSignP2_even (by omega)]

private theorem spinCell_green_step_p2 (t : Nat) (x : Int) :
    spinCellP2 (t + 1) x + spinCellP2 t (x - 1) = 2 * nullDefectP2 t x := by
  simpa only [spinCellP2, evol_seed, nullDefect_seed] using spin_step seed t x

private theorem spinCell_ray_green_p2 (m t : Nat) (x : Int) (h : m ≤ t) :
    spinCellP2 t x = altSignP2 m * spinCellP2 (t - m) (x - (m : Int)) + 2 * rayDefectSumP2 t x m := by
  simpa only [spinCellP2, evol_seed, rayDefect_seed] using spin_ray seed m t x h

private theorem altSignP2_add_two : forall k : Nat, altSignP2 (k + 2) = altSignP2 k
  | k => by dsimp only [altSignP2]; omega

private theorem westEdgeRemP2_bounds : forall N : Nat, 0 ≤ westEdgeRemP2 N ∧ westEdgeRemP2 N ≤ 2 := by
  have hper4 : forall m : Nat, westEdgeRemP2 (m + 5) = westEdgeRemP2 (m + 1) := by
    intro m
    have hs : forall s : Nat, altSignP2 ((s + 4) / 2 + 1) = altSignP2 (s / 2 + 1) := fun s => by
      rw [show (s + 4) / 2 + 1 = (s / 2 + 1) + 2 by omega]; exact altSignP2_add_two _
    have e1 : westEdgeRemP2 (m + 5) = westEdgeRemP2 (m + 4) - altSignP2 ((m + 4) / 2 + 1) := rfl
    have e2 : westEdgeRemP2 (m + 4) = westEdgeRemP2 (m + 3) - altSignP2 ((m + 3) / 2 + 1) := rfl
    have e3 : westEdgeRemP2 (m + 3) = westEdgeRemP2 (m + 2) - altSignP2 ((m + 2) / 2 + 1) := rfl
    have e4 : westEdgeRemP2 (m + 2) = westEdgeRemP2 (m + 1) - altSignP2 ((m + 1) / 2 + 1) := rfl
    rw [e1, e2, e3, e4, hs m]
    have hpair : altSignP2 ((m + 3) / 2 + 1) + altSignP2 ((m + 1) / 2 + 1) = 0 := by
      rw [show (m + 3) / 2 + 1 = ((m + 1) / 2 + 1) + 1 by omega]; dsimp only [altSignP2]; omega
    have hpair2 : altSignP2 ((m + 2) / 2 + 1) + altSignP2 (m / 2 + 1) = 0 := by
      rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega]; dsimp only [altSignP2]; omega
    omega
  have hbase : forall r : Nat, r ≤ 4 -> 0 ≤ westEdgeRemP2 r ∧ westEdgeRemP2 r ≤ 2 := by
    intro r hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
  intro N
  induction N using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn4 : n ≤ 4
    · exact hbase n hn4
    · rw [show n = (n - 5) + 5 by omega, hper4 (n - 5)]; exact ih (n - 5 + 1) (by omega)

private theorem center_disc_eq_westCone : forall N : Nat,
    discP2 center N = westEdgeRemP2 N + 2 * westConeChargeP2 N
  | 0 => rfl
  | 1 => by
    have hc0 : center 0 = true := by decide
    rw [discP2_succ, hc0]; decide
  | t + 2 => by
    rw [discP2_succ center (t + 1), center_disc_eq_westCone (t + 1)]
    have hray := spinCell_ray_green_p2 ((t + 1) / 2 + 1) (t + 1) 0 (by omega)
    have hout : cell ((t + 1) - ((t + 1) / 2 + 1)) (0 - (((t + 1) / 2 + 1 : Nat) : Int)) = false := by
      apply cell_outside_cone_p2; exact Or.inl (by omega)
    have hsp_out : spinCellP2 ((t + 1) - ((t + 1) / 2 + 1)) (0 - (((t + 1) / 2 + 1 : Nat) : Int)) = -1 := by
      dsimp only [spinCellP2, spinValP2]; rw [hout]; rfl
    rw [hsp_out] at hray
    have hsc : spinValP2 (center (t + 1)) = spinCellP2 (t + 1) 0 := rfl
    have he_rem : westEdgeRemP2 (t + 2) = westEdgeRemP2 (t + 1) - altSignP2 ((t + 1) / 2 + 1) := rfl
    have he_chg : westConeChargeP2 (t + 2) = westConeChargeP2 (t + 1) + rayDefectSumP2 (t + 1) 0 ((t + 1) / 2 + 1) := rfl
    rw [hsc, hray, he_rem, he_chg]; omega

/-- 1-step linear additive null Green's identity, arbitrary-depth backward ray expansion, and
exact all-time single-seed Western-Cone `100 - 000` representation of `2 * blackCount N - N`
(`antithetic_null_green_and_western_cone_identity`). -/
theorem antithetic_null_green_and_western_cone_identity :
    (forall (t : Nat) (x : Int), spinCellP2 (t + 1) x + spinCellP2 t (x - 1) = 2 * nullDefectP2 t x) ∧
    (forall (m t : Nat) (x : Int), m ≤ t ->
      spinCellP2 t x = altSignP2 m * spinCellP2 (t - m) (x - (m : Int)) + 2 * rayDefectSumP2 t x m) ∧
    (forall N : Nat,
      2 * (blackCount N : Int) - (N : Int) = westEdgeRemP2 N + 2 * westConeChargeP2 N ∧
      0 ≤ westEdgeRemP2 N ∧ westEdgeRemP2 N ≤ 2) := by
  refine ⟨spinCell_green_step_p2, spinCell_ray_green_p2, fun N => ⟨?_, westEdgeRemP2_bounds N⟩⟩
  rw [blackCount_eq_onesCountP2 N]; exact center_disc_eq_westCone N

/-! ### 2. Western-Cone Charge Equivalence & Arbitrary-Depth Lateral Staircase Laws (Headline 2) -/

def colDiscP2 (x : Int) (N : Nat) : Int := discP2 (fun t => cell t x) N

def colDefectSumP2 (x : Int) : Nat -> Int
  | 0 => 0
  | n + 1 => colDefectSumP2 x n + nullDefectP2 n x

def lateralStaircaseP2 : Nat -> Int -> Nat -> Int
  | 0, _, _ => 0
  | L + 1, x, N => colDefectSumP2 x N - lateralStaircaseP2 L (x - 1) N

private theorem colDisc_neighbor_sum_exact (x : Int) : forall n : Nat,
    colDiscP2 x (n + 1) + colDiscP2 (x - 1) n = spinCellP2 0 x + 2 * colDefectSumP2 x n
  | 0 => by
    dsimp only [colDiscP2, colDefectSumP2]
    rw [discP2_succ (fun t => cell t x) 0]; dsimp only [discP2, onesCountP2, spinCellP2]; omega
  | n + 1 => by
    have ih := colDisc_neighbor_sum_exact x n
    dsimp only [colDiscP2] at ih ⊢
    rw [discP2_succ (fun t => cell t x) (n + 1), discP2_succ (fun t => cell t (x - 1)) n]
    have hgr := spinCell_green_step_p2 n x
    dsimp only [spinCellP2] at hgr; dsimp only [colDefectSumP2]; omega

private theorem nullDefectP2_natAbs_le_one (t : Nat) (x : Int) : (nullDefectP2 t x).natAbs ≤ 1 :=
  nullDefect_seed t x ▸ nullDefect_natAbs_le_one seed t x

private theorem colDisc_neighbor_bound_p2 (x : Int) (N : Nat) :
    ((colDiscP2 x N + colDiscP2 (x - 1) N) - 2 * colDefectSumP2 x N).natAbs ≤ 4 := by
  cases N with
  | zero => dsimp only [colDiscP2, discP2, onesCountP2, colDefectSumP2]; decide
  | succ n =>
    have hex := colDisc_neighbor_sum_exact x n
    have hst := discP2_step_natAbs_le_one (fun t => cell t (x - 1)) n
    dsimp only [colDiscP2] at hex
    have hdf := nullDefectP2_natAbs_le_one n x
    have hsp0 : (spinCellP2 0 x).natAbs ≤ 1 := by dsimp only [spinCellP2, spinValP2]; cases cell 0 x <;> decide
    dsimp only [colDiscP2, colDefectSumP2]; omega

private theorem lateral_staircase_bound_p2 : forall (L : Nat) (x : Int) (N : Nat),
    ((colDiscP2 x N - altSignP2 L * colDiscP2 (x - (L : Int)) N) - 2 * lateralStaircaseP2 L x N).natAbs ≤ 4 * L
  | 0, x, N => by dsimp only [altSignP2, lateralStaircaseP2]; rw [Int.natCast_zero, Int.sub_zero, Int.one_mul]; omega
  | L + 1, x, N => by
    have h1 := colDisc_neighbor_bound_p2 x N
    have ih := lateral_staircase_bound_p2 L (x - 1) N
    dsimp only [altSignP2, lateralStaircaseP2]
    rw [show x - ((L + 1 : Nat) : Int) = (x - 1) - (L : Int) by omega]
    have hneg : (- altSignP2 L) * colDiscP2 (x - 1 - (L : Int)) N =
        - (altSignP2 L * colDiscP2 (x - 1 - (L : Int)) N) := Int.neg_mul _ _
    rw [hneg]; omega

/-- Unconditional equivalence `Problem2 <-> westConeChargeP2 N = o(N)`, uniform `4 * L` lateral
staircase cancellation across arbitrary depth `L`, and `Problem2`-conditional equivalence between
`DensityHalfP2 (col (-L))` and `o(N)` lateral staircase sublinearity
(`problem2_western_cone_and_lateral_staircase_equivalences`). -/
theorem problem2_western_cone_and_lateral_staircase_equivalences :
    (Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N ->
      k * (westConeChargeP2 N).natAbs ≤ N) ∧
    (forall (L N : Nat),
      ((colDiscP2 0 N - altSignP2 L * colDiscP2 (-(L : Int)) N) - 2 * lateralStaircaseP2 L 0 N).natAbs ≤ 4 * L) ∧
    (Problem2 -> forall L : Nat,
      (DensityHalfP2 (fun t => cell t (-(L : Int))) ↔
        forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N ->
          k * (lateralStaircaseP2 L 0 N).natAbs ≤ N)) := by
  refine ⟨Iff.intro (fun hP2 k hk => ?_) (fun hWC => ?_), fun L N => ?_, fun hP2 L => ?_⟩
  · rw [problem2_iff_densityHalfP2_center] at hP2
    obtain ⟨N1, hN1⟩ := hP2 (4 * k) (by omega)
    refine ⟨max N1 (8 * k), fun N hN => ?_⟩
    have h1 := hN1 N (by omega)
    have heq := center_disc_eq_westCone N
    have ⟨he0, he2⟩ := westEdgeRemP2_bounds N
    have h2 : 2 * (westConeChargeP2 N).natAbs ≤ (discP2 center N).natAbs + 2 := by omega
    have hm := Nat.mul_le_mul_left (4 * k) h2
    have hlhs : (4 * k) * (2 * (westConeChargeP2 N).natAbs) = 8 * (k * (westConeChargeP2 N).natAbs) := by
      calc (4 * k) * (2 * (westConeChargeP2 N).natAbs) = ((4 * k) * 2) * (westConeChargeP2 N).natAbs := (Nat.mul_assoc _ _ _).symm
        _ = (8 * k) * (westConeChargeP2 N).natAbs := by congr 1; omega
        _ = 8 * (k * (westConeChargeP2 N).natAbs) := Nat.mul_assoc 8 k _
    rw [hlhs, Nat.mul_add] at hm; omega
  · rw [problem2_iff_densityHalfP2_center]; intro k hk
    obtain ⟨N1, hN1⟩ := hWC (4 * k) (by omega)
    refine ⟨max N1 (4 * k), fun N hN => ?_⟩
    have h1 := hN1 N (by omega)
    have heq := center_disc_eq_westCone N
    have ⟨he0, he2⟩ := westEdgeRemP2_bounds N
    have h2 : (discP2 center N).natAbs ≤ 2 * (westConeChargeP2 N).natAbs + 2 := by omega
    have hm := Nat.mul_le_mul_left (2 * k) h2
    have hlhs : (2 * k) * (discP2 center N).natAbs = 2 * (k * (discP2 center N).natAbs) := Nat.mul_assoc 2 k _
    have hrhs : (2 * k) * (2 * (westConeChargeP2 N).natAbs) = (4 * k) * (westConeChargeP2 N).natAbs := by
      rw [← Nat.mul_assoc]; congr 1; omega
    rw [hlhs, Nat.mul_add, hrhs] at hm; omega
  · have h := lateral_staircase_bound_p2 L 0 N; rwa [Int.zero_sub] at h
  · rw [problem2_iff_densityHalfP2_center] at hP2
    refine Iff.intro (fun hCol k hk => ?_) (fun hStair k hk => ?_)
    · obtain ⟨N1, hN1⟩ := hP2 (6 * k) (by omega)
      obtain ⟨N2, hN2⟩ := hCol (6 * k) (by omega)
      refine ⟨max (max N1 N2) ((6 * k) * (4 * L)), fun N hN => ?_⟩
      have hc1 := hN1 N (by omega); have hc2 := hN2 N (by omega)
      have hbd := lateral_staircase_bound_p2 L 0 N; rw [Int.zero_sub] at hbd
      have habs_alt : (altSignP2 L * colDiscP2 (-(L : Int)) N).natAbs = (discP2 (fun t => cell t (-(L : Int))) N).natAbs := by
        rw [Int.natAbs_mul, altSignP2_natAbs, Nat.one_mul]; rfl
      have hcd0 : colDiscP2 0 N = discP2 center N := rfl
      have hle2 : 2 * (lateralStaircaseP2 L 0 N).natAbs ≤ (discP2 center N).natAbs + (discP2 (fun t => cell t (-(L : Int))) N).natAbs + 4 * L := by
        rw [← hcd0, ← habs_alt]; omega
      have hm := Nat.mul_le_mul_left (6 * k) hle2
      have hlhs : (6 * k) * (2 * (lateralStaircaseP2 L 0 N).natAbs) = 12 * (k * (lateralStaircaseP2 L 0 N).natAbs) := by
        calc (6 * k) * (2 * (lateralStaircaseP2 L 0 N).natAbs) = ((6 * k) * 2) * (lateralStaircaseP2 L 0 N).natAbs := (Nat.mul_assoc _ _ _).symm
          _ = (12 * k) * (lateralStaircaseP2 L 0 N).natAbs := by congr 1; omega
          _ = 12 * (k * (lateralStaircaseP2 L 0 N).natAbs) := Nat.mul_assoc 12 k _
      rw [hlhs, Nat.mul_add, Nat.mul_add] at hm; omega
    · obtain ⟨N1, hN1⟩ := hP2 (3 * k) (by omega)
      obtain ⟨N2, hN2⟩ := hStair (6 * k) (by omega)
      refine ⟨max (max N1 N2) ((3 * k) * (4 * L)), fun N hN => ?_⟩
      have hc1 := hN1 N (by omega); have hc2 := hN2 N (by omega)
      have hbd := lateral_staircase_bound_p2 L 0 N; rw [Int.zero_sub] at hbd
      have habs_alt : (altSignP2 L * colDiscP2 (-(L : Int)) N).natAbs = (discP2 (fun t => cell t (-(L : Int))) N).natAbs := by
        rw [Int.natAbs_mul, altSignP2_natAbs, Nat.one_mul]; rfl
      have hcd0 : colDiscP2 0 N = discP2 center N := rfl
      have hle1 : (discP2 (fun t => cell t (-(L : Int))) N).natAbs ≤ (discP2 center N).natAbs + 2 * (lateralStaircaseP2 L 0 N).natAbs + 4 * L := by
        rw [← hcd0, ← habs_alt]; omega
      have hm := Nat.mul_le_mul_left (3 * k) hle1
      have hlhs : (3 * k) * (discP2 (fun t => cell t (-(L : Int))) N).natAbs = 3 * (k * (discP2 (fun t => cell t (-(L : Int))) N).natAbs) := Nat.mul_assoc 3 k _
      have hrhs : (3 * k) * (2 * (lateralStaircaseP2 L 0 N).natAbs) = (6 * k) * (lateralStaircaseP2 L 0 N).natAbs := by
        rw [← Nat.mul_assoc]; congr 1; omega
      rw [hlhs, Nat.mul_add, Nat.mul_add, hrhs] at hm; omega

/-! ### 3. Discrete Abel-Fejer-Moment Identities & 1-Lipschitz Window Sandwich (Headline 3) -/

def fejerSumP2 (f : Nat -> Bool) : Nat -> Int
  | 0 => 0
  | n + 1 => fejerSumP2 f n + discP2 f n

def moment1SumP2 (f : Nat -> Bool) : Nat -> Int
  | 0 => 0
  | n + 1 => moment1SumP2 f n + (n : Int) * spinValP2 (f n)

def FejerLittleOP2 (f : Nat -> Bool) : Prop :=
  forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N -> k * (fejerSumP2 f N).natAbs ≤ N * N

def Moment1LittleOP2 (f : Nat -> Bool) : Prop :=
  forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N -> k * (moment1SumP2 f N).natAbs ≤ N * N

private theorem discP2_natAbs_le (f : Nat -> Bool) : forall n : Nat, (discP2 f n).natAbs ≤ n
  | 0 => by dsimp only [discP2, onesCountP2]; decide
  | n + 1 => by
    rw [discP2_succ]; have ih := discP2_natAbs_le f n
    dsimp only [spinValP2]; cases f n <;> simp <;> omega

private theorem discP2_add_bounds (f : Nat -> Bool) (N : Nat) : forall j : Nat,
    discP2 f N - (j : Int) ≤ discP2 f (N + j) ∧ discP2 f (N + j) ≤ discP2 f N + (j : Int)
  | 0 => by rw [Nat.add_zero]; omega
  | j + 1 => by
    have ih := discP2_add_bounds f N j
    have hst := discP2_step_natAbs_le_one f (N + j)
    rw [show N + (j + 1) = (N + j) + 1 by omega]; omega

private theorem fejer_forward_window_lower (f : Nat -> Bool) (N : Nat) : forall H : Nat,
    (H : Int) * discP2 f N - ((H * H : Nat) : Int) ≤ fejerSumP2 f (N + H) - fejerSumP2 f N
  | 0 => by rw [Nat.add_zero]; omega
  | H + 1 => by
    have ih := fejer_forward_window_lower f N H
    have hlip := (discP2_add_bounds f N H).1
    have hf_step : fejerSumP2 f (N + (H + 1)) = fejerSumP2 f (N + H) + discP2 f (N + H) := by
      rw [show N + (H + 1) = (N + H) + 1 by omega]; rfl
    have hmul1 : ((H + 1 : Nat) : Int) * discP2 f N = (H : Int) * discP2 f N + discP2 f N := by
      rw [show ((H + 1 : Nat) : Int) = (H : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    have hsq : ((H * H : Nat) : Int) + (H : Int) ≤ (((H + 1) * (H + 1) : Nat) : Int) := by
      have hnat : H * H + H ≤ (H + 1) * (H + 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [hf_step, hmul1]; omega

private theorem fejer_backward_window_upper_aux (f : Nat -> Bool) (M : Nat) : forall H : Nat,
    fejerSumP2 f (M + H) - fejerSumP2 f M ≤ (H : Int) * discP2 f (M + H) + ((H * H : Nat) : Int)
  | 0 => by rw [Nat.add_zero]; omega
  | H + 1 => by
    have ih := fejer_backward_window_upper_aux f M H
    have hst := discP2_step_natAbs_le_one f (M + H)
    have hf_step : fejerSumP2 f (M + (H + 1)) = fejerSumP2 f (M + H) + discP2 f (M + H) := by
      rw [show M + (H + 1) = (M + H) + 1 by omega]; rfl
    have hd_le : discP2 f (M + H) ≤ discP2 f (M + (H + 1)) + 1 := by
      rw [show M + (H + 1) = (M + H) + 1 by omega]; omega
    have hmul_le : ((H + 1 : Nat) : Int) * discP2 f (M + H) ≤
        ((H + 1 : Nat) : Int) * discP2 f (M + (H + 1)) + ((H + 1 : Nat) : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left hd_le (Int.natCast_nonneg (H + 1))
      rw [Int.mul_add, Int.mul_one] at hm; exact hm
    have hmul_split : (H : Int) * discP2 f (M + H) + discP2 f (M + H) = ((H + 1 : Nat) : Int) * discP2 f (M + H) := by
      rw [show ((H + 1 : Nat) : Int) = (H : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    have hsq : ((H * H : Nat) : Int) + ((H + 1 : Nat) : Int) ≤ (((H + 1) * (H + 1) : Nat) : Int) := by
      have hnat : H * H + (H + 1) ≤ (H + 1) * (H + 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [hf_step]; omega

private theorem abel_moment1_fejer_identity (f : Nat -> Bool) : forall N : Nat,
    moment1SumP2 f N + fejerSumP2 f N = ((N : Int) - 1) * discP2 f N
  | 0 => by dsimp only [moment1SumP2, fejerSumP2, discP2, onesCountP2]; decide
  | n + 1 => by
    have ih := abel_moment1_fejer_identity f n
    dsimp only [moment1SumP2, fejerSumP2]
    have h1 : ((n : Int) - 1) * discP2 f n + discP2 f n = (n : Int) * discP2 f n := by
      rw [Int.sub_mul, Int.one_mul]; omega
    have h2 : (n : Int) * discP2 f n + (n : Int) * spinValP2 (f n) = (n : Int) * discP2 f (n + 1) := by
      rw [← Int.mul_add, ← discP2_succ]
    have h3 : (((n + 1 : Nat) : Int) - 1) = (n : Int) := by omega
    rw [h3, ← h2, ← h1]; omega

private theorem fejer_discrete_ode_step (f : Nat -> Bool) (n : Nat) :
    (n : Int) * fejerSumP2 f (n + 1) - ((n + 1 : Nat) : Int) * fejerSumP2 f n = moment1SumP2 f n + discP2 f n := by
  have hab := abel_moment1_fejer_identity f n
  rw [Int.sub_mul, Int.one_mul] at hab
  dsimp only [fejerSumP2]
  rw [Int.mul_add, show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega, Int.add_mul, Int.one_mul]
  omega

/-- Exact 1-Lipschitz forward/backward Fejer window inequalities, discrete Abel summation identity,
and discrete ODE fraction step (`abel_fejer_moment_identities_and_lipschitz_window`). -/
theorem abel_fejer_moment_identities_and_lipschitz_window (f : Nat -> Bool) :
    (forall (N H : Nat),
      (H : Int) * discP2 f N - ((H * H : Nat) : Int) ≤ fejerSumP2 f (N + H) - fejerSumP2 f N) ∧
    (forall (N H : Nat), H ≤ N ->
      fejerSumP2 f N - fejerSumP2 f (N - H) ≤ (H : Int) * discP2 f N + ((H * H : Nat) : Int)) ∧
    (forall N : Nat, moment1SumP2 f N + fejerSumP2 f N = ((N : Int) - 1) * discP2 f N) ∧
    (forall n : Nat, (n : Int) * fejerSumP2 f (n + 1) - ((n + 1 : Nat) : Int) * fejerSumP2 f n =
      moment1SumP2 f n + discP2 f n) := by
  refine ⟨fejer_forward_window_lower f, fun N H hle => ?_, abel_moment1_fejer_identity f, fejer_discrete_ode_step f⟩
  have h := fejer_backward_window_upper_aux f (N - H) H
  rwa [show N - H + H = N by omega] at h

/-! ### 4. Hardy-Littlewood Tauberian Equivalences: `Problem2 <-> Fejer <-> Moment1` (Headline 4) -/

private theorem tauberian_window_natAbs_p2 (f : Nat -> Bool) {N H : Nat} (hle : H ≤ N) :
    H * (discP2 f N).natAbs ≤
      (fejerSumP2 f N).natAbs + (fejerSumP2 f (N + H)).natAbs + (fejerSumP2 f (N - H)).natAbs + H * H := by
  have hfwd := fejer_forward_window_lower f N H
  have hbwd := (abel_fejer_moment_identities_and_lipschitz_window f).2.1 N H hle
  have habs : ((H : Int) * discP2 f N).natAbs ≤
      (fejerSumP2 f N).natAbs + (fejerSumP2 f (N + H)).natAbs + (fejerSumP2 f (N - H)).natAbs + H * H := by omega
  rwa [Int.natAbs_mul, Int.natAbs_natCast] at habs

private theorem fejer_of_densityHalf_p2 {f : Nat -> Bool} (hd : DensityHalfP2 f) : FejerLittleOP2 f := by
  intro k hk
  obtain ⟨N0, hN0⟩ := hd (2 * k) (by omega)
  let C0 := (2 * k) * (fejerSumP2 f N0).natAbs
  have hind : forall m : Nat, (2 * k) * (fejerSumP2 f (N0 + m)).natAbs ≤ C0 + (N0 + m) * (N0 + m) := by
    intro m; induction m with
    | zero => rw [Nat.add_zero]; dsimp only [C0]; omega
    | succ m' ih =>
      let n := N0 + m'
      change (2 * k) * (fejerSumP2 f n).natAbs ≤ C0 + n * n at ih
      have hf_eq : fejerSumP2 f (N0 + (m' + 1)) = fejerSumP2 f n + discP2 f n := by
        rw [show N0 + (m' + 1) = n + 1 by dsimp only [n]; omega]; rfl
      have htri : (fejerSumP2 f n + discP2 f n).natAbs ≤ (fejerSumP2 f n).natAbs + (discP2 f n).natAbs := by omega
      have hm := Nat.mul_le_mul_left (2 * k) htri; rw [Nat.mul_add] at hm
      have hd_n : (2 * k) * (discP2 f n).natAbs ≤ n := hN0 n (by dsimp only [n]; omega)
      have hsq : n * n + n ≤ (n + 1) * (n + 1) := by rw [Nat.mul_succ, Nat.succ_mul]; omega
      rw [hf_eq, show N0 + (m' + 1) = n + 1 by dsimp only [n]; omega]; omega
  refine ⟨max N0 (C0 + 1), fun N hN => ?_⟩
  have h1 := hind (N - N0)
  rw [show N0 + (N - N0) = N by omega] at h1
  have hN_sq : N ≤ N * N := by
    have hN1 : 1 ≤ N := by omega
    have := Nat.mul_le_mul_left N hN1; rwa [Nat.mul_one] at this
  have hlhs : (2 * k) * (fejerSumP2 f N).natAbs = 2 * (k * (fejerSumP2 f N).natAbs) := Nat.mul_assoc 2 k _
  rw [hlhs] at h1; omega

private theorem densityHalf_of_fejer_p2 {f : Nat -> Bool} (hf : FejerLittleOP2 f) : DensityHalfP2 f := by
  intro k hk
  let q := 4 * k
  have hq_pos : 0 < q := by dsimp only [q]; omega
  obtain ⟨Nf, hNf⟩ := hf (24 * (q * q)) (by have := Nat.mul_pos hq_pos hq_pos; omega)
  refine ⟨max (2 * Nf) q, fun N hN => ?_⟩
  let H := N / q
  have hNq : q ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have hN2f : 2 * Nf ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have hH_pos : 1 ≤ H := by
    dsimp only [H]
    have hdiv := Nat.div_add_mod N q
    have hmod := Nat.mod_lt N hq_pos
    by_cases h0 : N / q = 0
    · rw [h0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
    · exact Nat.pos_of_ne_zero h0
  have hqH_le : q * H ≤ N := Nat.mul_div_le N q
  have h2H_le : 2 * H ≤ N := by
    have : 2 * H ≤ q * H := Nat.mul_le_mul_right H (by dsimp only [q]; omega)
    omega
  have hH_le_N : H ≤ N := by omega
  have hN_lt_2qH : N ≤ 2 * (q * H) := by
    have hdiv := Nat.div_add_mod N q
    have hmod := Nat.mod_lt N hq_pos
    have hq_le_qH : q ≤ q * H := by have := Nat.mul_le_mul_left q hH_pos; rwa [Nat.mul_one] at this
    dsimp only [H] at *; omega
  have hwin := tauberian_window_natAbs_p2 f hH_le_N
  have hc0 : (24 * (q * q)) * (fejerSumP2 f N).natAbs ≤ N * N := hNf N (by omega)
  have hc_sub : (24 * (q * q)) * (fejerSumP2 f (N - H)).natAbs ≤ N * N := by
    have h1 := hNf (N - H) (by omega)
    exact Nat.le_trans h1 (Nat.mul_le_mul (by omega) (by omega))
  have hc_add : (24 * (q * q)) * (fejerSumP2 f (N + H)).natAbs ≤ 4 * (N * N) := by
    have h1 := hNf (N + H) (by omega)
    have h2 : (N + H) * (N + H) ≤ (2 * N) * (2 * N) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (2 * N) * (2 * N) = 4 * (N * N) := by
      calc (2 * N) * (2 * N) = ((2 * N) * 2) * N := (Nat.mul_assoc _ _ _).symm
        _ = (2 * (2 * N)) * N := by rw [Nat.mul_comm (2 * N) 2]
        _ = (4 * N) * N := by rw [← Nat.mul_assoc 2 2 N]
        _ = 4 * (N * N) := Nat.mul_assoc 4 N N
    rw [← h3]; exact Nat.le_trans h1 h2
  have hHH : (24 * (q * q)) * (H * H) ≤ 24 * (N * N) := by
    have hqH_sq : (q * q) * (H * H) = (q * H) * (q * H) := by
      calc (q * q) * (H * H) = q * (q * (H * H)) := Nat.mul_assoc q q (H * H)
        _ = q * ((q * H) * H) := by rw [Nat.mul_assoc q H H]
        _ = q * (H * (q * H)) := by rw [Nat.mul_comm (q * H) H]
        _ = (q * H) * (q * H) := (Nat.mul_assoc q H (q * H)).symm
    rw [Nat.mul_assoc 24 (q * q) (H * H), hqH_sq]
    exact Nat.mul_le_mul_left 24 (Nat.mul_le_mul hqH_le hqH_le)
  have hm_win := Nat.mul_le_mul_left (24 * (q * q)) hwin
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hm_win
  have h30 : (24 * (q * q)) * (H * (discP2 f N).natAbs) ≤ 30 * (N * N) := by omega
  have h60 : 30 * (N * N) ≤ (96 * q * H) * N := by
    calc 30 * (N * N) ≤ 30 * ((2 * (q * H)) * N) := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_right N hN_lt_2qH)
      _ = (30 * (2 * (q * H))) * N := (Nat.mul_assoc _ _ _).symm
      _ = (60 * q * H) * N := by
        congr 1; rw [← Nat.mul_assoc 30 2 (q * H), show 30 * 2 = 60 by rfl, ← Nat.mul_assoc 60 q H]
      _ ≤ (96 * q * H) * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_right H (Nat.mul_le_mul_right q (by decide)))
  have hlhs96 : (24 * (q * q)) * (H * (discP2 f N).natAbs) = (96 * q * H) * (k * (discP2 f N).natAbs) := by
    have h24q : 24 * (q * q) = (96 * q) * k := by
      calc 24 * (q * q) = (24 * q) * q := (Nat.mul_assoc 24 q q).symm
        _ = (24 * q) * (4 * k) := rfl
        _ = ((24 * q) * 4) * k := (Nat.mul_assoc (24 * q) 4 k).symm
        _ = (96 * q) * k := by congr 1; omega
    calc (24 * (q * q)) * (H * (discP2 f N).natAbs)
        = ((96 * q) * k) * (H * (discP2 f N).natAbs) := by rw [h24q]
      _ = (96 * q) * (k * (H * (discP2 f N).natAbs)) := Nat.mul_assoc _ _ _
      _ = (96 * q) * (H * (k * (discP2 f N).natAbs)) := by
        congr 1; rw [← Nat.mul_assoc k H _, Nat.mul_comm k H, Nat.mul_assoc H k _]
      _ = (96 * q * H) * (k * (discP2 f N).natAbs) := (Nat.mul_assoc (96 * q) H _).symm
  rw [hlhs96] at h30
  have hpos96 : 0 < 96 * q * H := Nat.mul_pos (Nat.mul_pos (by decide) hq_pos) (by omega)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h30 h60) hpos96

private theorem moment1_of_densityHalf_p2 {f : Nat -> Bool} (hd : DensityHalfP2 f) : Moment1LittleOP2 f := by
  have hf := fejer_of_densityHalf_p2 hd
  intro k hk
  obtain ⟨N1, hN1⟩ := hd (2 * k) (by omega)
  obtain ⟨N2, hN2⟩ := hf (2 * k) (by omega)
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hab := abel_moment1_fejer_identity f N
  have hN1_ge : 1 ≤ N := by omega
  have hsub : ((N : Int) - 1) = ((N - 1 : Nat) : Int) := by omega
  rw [hsub] at hab
  have htri : (moment1SumP2 f N).natAbs ≤ (((N - 1 : Nat) : Int) * discP2 f N).natAbs + (fejerSumP2 f N).natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_natCast] at htri
  have hleN : (N - 1) * (discP2 f N).natAbs ≤ N * (discP2 f N).natAbs := Nat.mul_le_mul_right _ (by omega)
  have hm := Nat.mul_le_mul_left (2 * k) (Nat.le_trans htri (Nat.add_le_add_right hleN _))
  rw [Nat.mul_add] at hm
  have hd_N : (2 * k) * (N * (discP2 f N).natAbs) ≤ N * N := by
    have h1 := Nat.mul_le_mul_left N (hN1 N (by omega))
    rwa [← Nat.mul_assoc, Nat.mul_comm N (2 * k), Nat.mul_assoc] at h1
  have hf_N : (2 * k) * (fejerSumP2 f N).natAbs ≤ N * N := hN2 N (by omega)
  have hlhs : (2 * k) * (moment1SumP2 f N).natAbs = 2 * (k * (moment1SumP2 f N).natAbs) := Nat.mul_assoc 2 k _
  rw [hlhs] at hm; omega

private theorem fejer_of_moment1_p2 {f : Nat -> Bool} (hm1 : Moment1LittleOP2 f) : FejerLittleOP2 f := by
  intro k hk
  let q := 2 * k
  obtain ⟨N1, hN1⟩ := hm1 (2 * q) (by dsimp only [q]; omega)
  let N0 := max N1 (max (2 * q) 1)
  let C0 := q * (fejerSumP2 f N0).natAbs
  have hstep_rhs : forall n : Nat, N0 ≤ n -> q * (moment1SumP2 f n + discP2 f n).natAbs ≤ n * (n + 1) := by
    intro n hn
    have htri : (moment1SumP2 f n + discP2 f n).natAbs ≤ (moment1SumP2 f n).natAbs + (discP2 f n).natAbs := by omega
    have h1 : (2 * q) * (moment1SumP2 f n).natAbs ≤ n * n := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 : (2 * q) * (discP2 f n).natAbs ≤ n * n := by
      have hd_le := discP2_natAbs_le f n
      have hqn : 2 * q ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
      exact Nat.le_trans (Nat.mul_le_mul hqn hd_le) (Nat.le_refl _)
    have hm := Nat.mul_le_mul_left (2 * q) htri; rw [Nat.mul_add, Nat.mul_assoc 2 q _] at hm
    have hnn1 : n * n ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have hind : forall m : Nat, q * (fejerSumP2 f (N0 + m)).natAbs ≤ (N0 + m) * ((N0 + m) + C0) := by
    intro m; induction m with
    | zero =>
      rw [Nat.add_zero]; dsimp only [C0]
      have hN0_pos : 1 ≤ N0 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      have hle1 : 1 * (q * (fejerSumP2 f N0).natAbs) ≤ N0 * (N0 + q * (fejerSumP2 f N0).natAbs) := Nat.mul_le_mul hN0_pos (by omega)
      rwa [Nat.one_mul] at hle1
    | succ m' ih =>
      let n := N0 + m'
      change q * (fejerSumP2 f n).natAbs ≤ n * (n + C0) at ih
      have hn_ge : N0 ≤ n := by dsimp only [n]; omega
      have hn_pos : 0 < n := by
        have : 1 ≤ N0 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _); omega
      have hode := fejer_discrete_ode_step f n
      have heq_ode : (n : Int) * fejerSumP2 f (n + 1) = ((n + 1 : Nat) : Int) * fejerSumP2 f n + (moment1SumP2 f n + discP2 f n) := by omega
      have habs_ode : ((n : Int) * fejerSumP2 f (n + 1)).natAbs ≤
          (((n + 1 : Nat) : Int) * fejerSumP2 f n).natAbs + (moment1SumP2 f n + discP2 f n).natAbs := by rw [heq_ode]; omega
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs_ode
      have hq_ode := Nat.mul_le_mul_left q habs_ode
      rw [Nat.mul_add, ← Nat.mul_assoc q n _, Nat.mul_comm q n, Nat.mul_assoc n q _,
          ← Nat.mul_assoc q (n + 1) _, Nat.mul_comm q (n + 1), Nat.mul_assoc (n + 1) q _] at hq_ode
      have hr := hstep_rhs n hn_ge
      have hcomb : n * (q * (fejerSumP2 f (n + 1)).natAbs) ≤ n * ((n + 1) * ((n + 1) + C0)) := by
        calc n * (q * (fejerSumP2 f (n + 1)).natAbs)
            ≤ (n + 1) * (q * (fejerSumP2 f n).natAbs) + q * (moment1SumP2 f n + discP2 f n).natAbs := hq_ode
          _ ≤ (n + 1) * (n * (n + C0)) + n * (n + 1) := Nat.add_le_add (Nat.mul_le_mul_left (n + 1) ih) hr
          _ = n * ((n + 1) * (n + C0)) + n * ((n + 1) * 1) := by
            rw [← Nat.mul_assoc (n + 1) n (n + C0), Nat.mul_comm (n + 1) n, Nat.mul_assoc n (n + 1) (n + C0), Nat.mul_one]
          _ = n * ((n + 1) * (n + C0) + (n + 1) * 1) := (Nat.mul_add _ _ _).symm
          _ = n * ((n + 1) * ((n + C0) + 1)) := by rw [← Nat.mul_add]
          _ = n * ((n + 1) * ((n + 1) + C0)) := by rw [show (n + C0) + 1 = (n + 1) + C0 by omega]
      have hcanc := Nat.le_of_mul_le_mul_left hcomb hn_pos
      rwa [show N0 + (m' + 1) = n + 1 by dsimp only [n]; omega]
  refine ⟨max N0 C0, fun N hN => ?_⟩
  have h1 := hind (N - N0)
  rw [show N0 + (N - N0) = N by omega] at h1
  have h2 : N * (N + C0) ≤ 2 * (N * N) := by
    calc N * (N + C0) ≤ N * (N + N) := Nat.mul_le_mul_left N (by omega)
      _ = N * (2 * N) := by rw [Nat.two_mul]
      _ = 2 * (N * N) := by rw [← Nat.mul_assoc, Nat.mul_comm N 2, Nat.mul_assoc]
  have hlhs : q * (fejerSumP2 f N).natAbs = 2 * (k * (fejerSumP2 f N).natAbs) := Nat.mul_assoc 2 k _
  rw [hlhs] at h1; omega

/-- Hardy-Littlewood three-way Tauberian equivalences for arbitrary Boolean sequences and for
`Problem2` (`problem2_tauberian_fejer_and_moment_equivalences`): `Problem2` holds iff the Fejer /
Cesaro `(C, 1)` cumulant `fejerSumP2 center N` is `o(N^2)`, iff the first time-weighted moment
`moment1SumP2 center N` is `o(N^2)`. -/
theorem problem2_tauberian_fejer_and_moment_equivalences :
    (forall f : Nat -> Bool, (DensityHalfP2 f ↔ FejerLittleOP2 f) ∧ (DensityHalfP2 f ↔ Moment1LittleOP2 f)) ∧
    (Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N ->
      k * (fejerSumP2 center N).natAbs ≤ N * N) ∧
    (Problem2 ↔ forall k : Nat, 0 < k -> exists N0 : Nat, forall N : Nat, N0 ≤ N ->
      k * (moment1SumP2 center N).natAbs ≤ N * N) := by
  have hgen : forall f : Nat -> Bool, (DensityHalfP2 f ↔ FejerLittleOP2 f) ∧ (DensityHalfP2 f ↔ Moment1LittleOP2 f) := by
    intro f
    exact ⟨Iff.intro fejer_of_densityHalf_p2 densityHalf_of_fejer_p2,
           Iff.intro moment1_of_densityHalf_p2 (fun hm => densityHalf_of_fejer_p2 (fejer_of_moment1_p2 hm))⟩
  refine ⟨hgen, ?_, ?_⟩
  · exact problem2_iff_densityHalfP2_center.trans (hgen center).1
  · exact problem2_iff_densityHalfP2_center.trans (hgen center).2

/-! ### 5. Odd-Dyadic-Mantissa Ray Characterization of `Problem2` (Headline 5) -/

def OddMantissaRaysHalfP2 (f : Nat -> Bool) : Prop :=
  forall (s m : Nat), 0 < m -> exists K : Nat, forall k : Nat, K ≤ k ->
    m * (discP2 f ((2 * s + 1) * 2 ^ k)).natAbs ≤ (2 * s + 1) * 2 ^ k

def AllMantissaRaysHalfP2 (f : Nat -> Bool) : Prop :=
  forall (q : Nat), 1 ≤ q -> forall (m : Nat), 0 < m -> exists K : Nat, forall k : Nat, K ≤ k ->
    m * (discP2 f (q * 2 ^ k)).natAbs ≤ q * 2 ^ k

private theorem pow2_add_p2 (a : Nat) : forall b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => by rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | b + 1 => by rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ, pow2_add_p2 a b, Nat.mul_assoc]

private theorem id_le_two_pow_p2 : forall r : Nat, r ≤ 2 ^ r
  | 0 => by decide
  | r + 1 => by
    have ih := id_le_two_pow_p2 r
    have h1 : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega

private theorem odd_dyadic_factor_p2 : forall q : Nat, 1 ≤ q -> exists (s a : Nat), q = (2 * s + 1) * 2 ^ a := by
  intro q; induction q using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨n / 2, 0, by rw [Nat.pow_zero, Nat.mul_one]; omega⟩
    · obtain ⟨s, a, ha⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨s, a + 1, ?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← ha]; omega

private theorem dyadic_locate_p2 (B : Nat) : forall n : Nat, 2 ^ B ≤ n ->
    exists d : Nat, 2 ^ (B + d) ≤ n ∧ n < 2 ^ (B + d + 1) := by
  intro n; induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hle
    by_cases hlt : m < 2 ^ (B + 1)
    · exact ⟨0, by rwa [Nat.add_zero], by rwa [Nat.add_zero]⟩
    · have h2B_pos : 1 ≤ 2 ^ B := Nat.pow_pos (by decide)
      have hm_ge2 : 2 * 2 ^ B ≤ m := by rw [Nat.pow_succ, Nat.mul_comm] at hlt; omega
      obtain ⟨d', hd1, hd2⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨d' + 1, ?_, ?_⟩
      · rw [show B + (d' + 1) = (B + d') + 1 by omega, Nat.pow_succ]; omega
      · rw [show B + (d' + 1) + 1 = (B + d' + 1) + 1 by omega, Nat.pow_succ]; omega

private theorem finite_mantissa_uniform_K {f : Nat -> Bool} (hrays : AllMantissaRaysHalfP2 f)
    (m2 : Nat) (hm2 : 0 < m2) : forall (span lo : Nat), 1 ≤ lo ->
    exists K : Nat, forall q : Nat, lo ≤ q -> q < lo + span -> forall k : Nat, K ≤ k ->
      m2 * (discP2 f (q * 2 ^ k)).natAbs ≤ q * 2 ^ k
  | 0, _, _ => ⟨0, fun _ h1 h2 => by omega⟩
  | span + 1, lo, hlo => by
    obtain ⟨K1, hK1⟩ := finite_mantissa_uniform_K hrays m2 hm2 span lo hlo
    obtain ⟨K2, hK2⟩ := hrays (lo + span) (by omega) m2 hm2
    refine ⟨max K1 K2, fun q hq1 hq2 k hk => ?_⟩
    by_cases hlt : q < lo + span
    · exact hK1 q hq1 hlt k (by omega)
    · rw [show q = lo + span by omega]; exact hK2 k (by omega)

private theorem densityHalf_iff_odd_and_all_rays (f : Nat -> Bool) :
    (DensityHalfP2 f ↔ AllMantissaRaysHalfP2 f) ∧ (DensityHalfP2 f ↔ OddMantissaRaysHalfP2 f) := by
  have hd_to_all : DensityHalfP2 f -> AllMantissaRaysHalfP2 f := by
    intro hd q hq m hm
    obtain ⟨N0, hN0⟩ := hd m hm
    refine ⟨N0, fun k hk => ?_⟩
    have hk_pow : N0 ≤ q * 2 ^ k := by
      have h1 : N0 ≤ 2 ^ k := Nat.le_trans hk (id_le_two_pow_p2 k)
      have h2 : 1 * 2 ^ k ≤ q * 2 ^ k := Nat.mul_le_mul_right _ hq
      rw [Nat.one_mul] at h2; omega
    exact hN0 (q * 2 ^ k) hk_pow
  have hall_to_odd : AllMantissaRaysHalfP2 f -> OddMantissaRaysHalfP2 f := fun hall s m hm => hall (2 * s + 1) (by omega) m hm
  have hodd_to_all : OddMantissaRaysHalfP2 f -> AllMantissaRaysHalfP2 f := by
    intro hodd q hq m hm
    obtain ⟨s, a, rfl⟩ := odd_dyadic_factor_p2 q hq
    obtain ⟨K0, hK0⟩ := hodd s m hm
    refine ⟨K0, fun k hk => ?_⟩
    have h1 := hK0 (a + k) (by omega)
    rwa [pow2_add_p2 a k, ← Nat.mul_assoc] at h1
  have hall_to_d : AllMantissaRaysHalfP2 f -> DensityHalfP2 f := by
    intro hall m hm
    let r := 2 * m
    have h2r_pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
    obtain ⟨K, hK⟩ := finite_mantissa_uniform_K hall (2 * m) (by omega) (2 ^ r) (2 ^ r) h2r_pos
    refine ⟨2 ^ (r + K), fun n hn => ?_⟩
    obtain ⟨d, hd1, hd2⟩ := dyadic_locate_p2 (r + K) n hn
    let k := K + d
    have hlo_n : 2 ^ r * 2 ^ k ≤ n := by rw [← pow2_add_p2 r k, show r + k = r + K + d by dsimp only [k]; omega]; exact hd1
    have hhi_n : n < (2 ^ r + 2 ^ r) * 2 ^ k := by
      have heq : 2 ^ (r + K + d + 1) = (2 ^ r + 2 ^ r) * 2 ^ k := by
        rw [show r + K + d + 1 = (r + 1) + k by dsimp only [k]; omega, pow2_add_p2 (r + 1) k, Nat.pow_succ, show 2 ^ r * 2 = 2 ^ r + 2 ^ r by omega]
      rwa [← heq]
    have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    let q := n / (2 ^ k)
    have hdiv := Nat.div_add_mod n (2 ^ k); rw [Nat.mul_comm (2 ^ k) q] at hdiv
    have hmod := Nat.mod_lt n h2k_pos
    have hq_lo : 2 ^ r ≤ q := by
      apply Classical.byContradiction; intro hlt
      have hle1 : (q + 1) * 2 ^ k ≤ 2 ^ r * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hle1; dsimp only [q] at *; omega
    have hq_hi : q < 2 ^ r + 2 ^ r := by
      apply Classical.byContradiction; intro hge
      have hle2 : (2 ^ r + 2 ^ r) * 2 ^ k ≤ q * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      dsimp only [q] at *; omega
    have hray := hK q hq_lo hq_hi k (by dsimp only [k]; omega)
    have hlip := discP2_add_bounds f (q * 2 ^ k) (n - q * 2 ^ k)
    rw [show q * 2 ^ k + (n - q * 2 ^ k) = n by dsimp only [q] at *; omega] at hlip
    have hdiff_abs : (discP2 f n - discP2 f (q * 2 ^ k)).natAbs ≤ 2 ^ k := by dsimp only [q] at *; omega
    have htri : (discP2 f n).natAbs ≤ (discP2 f (q * 2 ^ k)).natAbs + (discP2 f n - discP2 f (q * 2 ^ k)).natAbs := by omega
    have hm_tri := Nat.mul_le_mul_left (2 * m) htri; rw [Nat.mul_add] at hm_tri
    have h2m_2k : (2 * m) * 2 ^ k ≤ n := by
      have hr_le : 2 * m ≤ 2 ^ r := id_le_two_pow_p2 r
      exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ k) hr_le) hlo_n
    have hdiff_scaled : (2 * m) * (discP2 f n - discP2 f (q * 2 ^ k)).natAbs ≤ n :=
      Nat.le_trans (Nat.mul_le_mul_left (2 * m) hdiff_abs) h2m_2k
    have hq2k_le_n : q * 2 ^ k ≤ n := by dsimp only [q] at *; omega
    have hray_n : (2 * m) * (discP2 f (q * 2 ^ k)).natAbs ≤ n := Nat.le_trans hray hq2k_le_n
    have hlhs : (2 * m) * (discP2 f n).natAbs = 2 * (m * (discP2 f n).natAbs) := Nat.mul_assoc 2 m _
    rw [hlhs] at hm_tri; omega
  exact ⟨Iff.intro hd_to_all hall_to_d, Iff.intro (fun hd => hall_to_odd (hd_to_all hd)) (fun ho => hall_to_d (hodd_to_all ho))⟩

/-- Exact dyadic-mantissa ray characterizations of `Problem2`
(`problem2_dyadic_mantissa_ray_equivalence`): unlike pure `2^k` endpoints (`s = 0` alone),
`Problem2` holds iff every positive-mantissa dyadic ray `k |-> q * 2^k` (`q >= 1`) has density
`1/2`, iff every odd-mantissa dyadic ray `k |-> (2 * s + 1) * 2^k` (`s : Nat`) has density `1/2`. -/
theorem problem2_dyadic_mantissa_ray_equivalence :
    (Problem2 ↔ forall (q : Nat), 1 ≤ q -> forall (m : Nat), 0 < m -> exists K : Nat, forall k : Nat, K ≤ k ->
      m * (2 * (blackCount (q * 2 ^ k) : Int) - ((q * 2 ^ k : Nat) : Int)).natAbs ≤ q * 2 ^ k) ∧
    (Problem2 ↔ forall (s m : Nat), 0 < m -> exists K : Nat, forall k : Nat, K ≤ k ->
      m * (2 * (blackCount ((2 * s + 1) * 2 ^ k) : Int) - (((2 * s + 1) * 2 ^ k : Nat) : Int)).natAbs ≤ (2 * s + 1) * 2 ^ k) := by
  have ⟨hall, hodd⟩ := densityHalf_iff_odd_and_all_rays center
  refine ⟨problem2_iff_densityHalfP2_center.trans (hall.trans ?_),
          problem2_iff_densityHalfP2_center.trans (hodd.trans ?_)⟩
  · unfold AllMantissaRaysHalfP2 discP2
    refine Iff.intro (fun h q hq m hm => ?_) (fun h q hq m hm => ?_)
    · obtain ⟨K, hK⟩ := h q hq m hm; refine ⟨K, fun k hk => ?_⟩; rw [blackCount_eq_onesCountP2]; exact hK k hk
    · obtain ⟨K, hK⟩ := h q hq m hm; refine ⟨K, fun k hk => ?_⟩; rw [← blackCount_eq_onesCountP2]; exact hK k hk
  · unfold OddMantissaRaysHalfP2 discP2
    refine Iff.intro (fun h s m hm => ?_) (fun h s m hm => ?_)
    · obtain ⟨K, hK⟩ := h s m hm; refine ⟨K, fun k hk => ?_⟩; rw [blackCount_eq_onesCountP2]; exact hK k hk
    · obtain ⟨K, hK⟩ := h s m hm; refine ⟨K, fun k hk => ?_⟩; rw [← blackCount_eq_onesCountP2]; exact hK k hk

end Ruliology.CellularAutomata.Rule30AntitheticGreenAndTauberian
