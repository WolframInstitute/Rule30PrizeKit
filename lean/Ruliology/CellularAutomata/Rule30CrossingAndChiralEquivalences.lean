module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30ReversalsAndMutations
public import Ruliology.CellularAutomata.Rule30ChiralMoveBounds
public import Ruliology.CellularAutomata.Rule30MutationHorizons

/-!
# Crossing-sequence, chiral move, tape-mutation, and head-turn equivalences for Rule 30 Problem 3

Builds on `Rule30ChiralMoveBounds` and `Rule30MutationHorizons` to establish five one-tape Turing
machine complexity factorizations and bidirectional (`↔`) characterizations for `Problem3`,
`Problem3Verbal`, and `Problem3Robust`:

1. 1D coboundary crossing balance (`-1 <= RightCrossC - LeftCrossC <= 1`), spatial crossing
   conservation (`sumCrossings = LeftStepsC + RightStepsC <= EdgeSpanC * PeakCrossingC`), and
   Hennie runtime product bound (`crossing_conservation_and_hennie_product_bound`).
2. Hennie crossing-width characterizations of `Problem3Robust` and product exclusions under
   `Problem3` and `Problem3Verbal` (`problem3_hennie_crossing_width_equivalences`).
3. Six bidirectional (`↔`) chiral one-sided equivalences characterizing `Problem3`,
   `Problem3Verbal`, and `Problem3Robust` purely via `LeftStepsC` alone and purely via
   `RightStepsC` alone, derived from `Rule30ChiralMoveBounds.linear_runtime_bounds_from_right_and_left_moves`
   (`chiral_one_sided_problem3_equivalences`).
4. Tape-mutation complexity consequences derived from `Rule30MutationHorizons.quadratic_mutation_runtime_upper_bound`:
   `Problem3Robust` holds iff no machine computes `center` with `n^{o(1)}` tape mutations, while
   `Problem3` excludes a global `O(sqrt(n + 1))` tape-mutation bound (`MutationStepsC^2 <= C * (n + 1)`)
   and `Problem3Verbal` excludes an `o(sqrt n)` tape-mutation bound (`problem3_mutation_complexity_equivalences`).
5. Telescoping directional-runway head-turn factorization `LeftStepsC + RightStepsC <= EdgeSpanC * (TurnCountC + 1)`
   and `Problem3Robust` / `Problem3` / `Problem3Verbal` reversal-span equivalences (`problem3_reversal_span_equivalences`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CrossingAndChiralEquivalences
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds (bitLen lt_two_pow_bitLen mul_bitLen_succ_le exists_bitLen_succ_pow_le)
open Ruliology.CellularAutomata.Rule30ReversalsAndMutations (runCfg activeSteps mutationSteps)
open Ruliology.CellularAutomata.Rule30ChiralMoveBounds (isMoveEq moveSteps leftSteps staySteps rightSteps chiral_step_partition_drift_and_stay_bound linear_runtime_bounds_from_right_and_left_moves)
open Ruliology.CellularAutomata.Rule30MutationHorizons (quadratic_mutation_runtime_upper_bound)

/-! ### 1. Sub-Polynomial Closure, Counter Definitions, & Bridges to Kit Counters -/

private theorem pow_mono_cx {a b : Nat} (h : a ≤ b) : forall k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_mono_cx h k) h

private theorem one_le_two_pow_cx : forall m : Nat, 1 ≤ 2 ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => by rw [Nat.pow_succ]; have := one_le_two_pow_cx m; omega

private theorem sq_le_two_pow_cx : forall {s : Nat}, 4 ≤ s -> s * s ≤ 2 ^ s
  | 0, h => nomatch h
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | s + 5, _ => by
    have ih := sq_le_two_pow_cx (s := s + 4) (by omega)
    have hlin : 2 * (s + 4) + 1 ≤ (s + 4) * (s + 4) := by
      have hm : 4 * (s + 4) ≤ (s + 4) * (s + 4) := Nat.mul_le_mul_right (s + 4) (by omega); omega
    have hsq : (s + 5) * (s + 5) = (s + 4) * (s + 4) + (2 * (s + 4) + 1) := by
      rw [show s + 5 = (s + 4) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [hsq, show s + 5 = (s + 4) + 1 by omega, Nat.pow_succ]; omega

private theorem pow_le_two_pow_pred_cx (k : Nat) :
    exists M0 : Nat, forall m : Nat, M0 ≤ m -> m ^ k ≤ 2 ^ (m - 1) := by
  refine ⟨(k + 1) * (k + 6), fun m hm => ?_⟩
  let s := m / (k + 1)
  have hs_ge : k + 6 ≤ s := by
    dsimp only [s]; have hd := Nat.div_le_div_right (c := k + 1) hm
    rwa [Nat.mul_div_right (k + 6) (Nat.succ_pos k)] at hd
  have hm_lt : m < (k + 1) * (s + 1) := by
    have hmod := Nat.mod_lt m (by omega : 0 < k + 1); have hdiv := Nat.div_add_mod m (k + 1)
    dsimp only [s] at *; rw [Nat.mul_add, Nat.mul_one]; omega
  have hks_le : (k + 1) * (s + 1) ≤ s * s := by
    have h1 : (k + 1) * s ≤ (s - 1) * s := Nat.mul_le_mul_right s (by omega)
    have h2 : (s - 1) * s + s = s * s := by
      have hsub := Nat.sub_add_cancel (by omega : 1 ≤ s)
      calc (s - 1) * s + s = (s - 1) * s + 1 * s := by rw [Nat.one_mul]
        _ = (s - 1 + 1) * s := (Nat.add_mul _ _ _).symm
        _ = s * s := by rw [hsub]
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hm_le_pow : m ≤ 2 ^ s := Nat.le_trans (by omega : m ≤ s * s) (sq_le_two_pow_cx (by omega))
  have hpow1 : m ^ k ≤ (2 ^ s) ^ k := pow_mono_cx hm_le_pow k
  rw [← Nat.pow_mul] at hpow1
  have hexp : s * k ≤ m - 1 := by
    have hdiv := Nat.div_add_mod m (k + 1)
    have hmul : (k + 1) * s = s * k + s := by rw [Nat.mul_comm (k + 1) s, Nat.mul_add, Nat.mul_one]
    dsimp only [s] at *; omega
  exact Nat.le_trans hpow1 (Nat.pow_le_pow_right (by decide) hexp)

private theorem subpoly_poly_closure_cx {g h : Nat -> Nat} (C : Nat)
    (hle : forall n : Nat, g n ≤ C * (h n * h n + 1))
    (hsub : forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> h n ^ k ≤ n) :
    forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> g n ^ k ≤ n := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun n hn => by rw [Nat.pow_zero]; exact hn⟩
  · let B := 2 * C + 2
    let Gsmall := C * ((B ^ k) * (B ^ k) + 1)
    obtain ⟨N1, hN1⟩ := hsub (2 * k + 1)
    refine ⟨max N1 (Gsmall ^ k), fun n hn => ?_⟩
    by_cases hBh : B ^ k ≤ h n
    · have hh1 : 1 ≤ h n := by
        have hB1 : 1 ≤ B ^ k := Nat.le_trans (by rw [Nat.one_pow]; exact Nat.le_refl 1) (pow_mono_cx (by dsimp only [B]; omega : 1 ≤ B) k)
        omega
      have h1sq : 1 ≤ h n * h n := Nat.mul_le_mul hh1 hh1
      have hgb : g n ≤ B * (h n ^ 2) := by
        rw [Nat.pow_succ, Nat.pow_one]
        have hadd : h n * h n + 1 ≤ 2 * (h n * h n) := by omega
        have hcm : C * (h n * h n + 1) ≤ B * (h n * h n) := by
          calc C * (h n * h n + 1) ≤ C * (2 * (h n * h n)) := Nat.mul_le_mul_left C hadd
            _ = (2 * C) * (h n * h n) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]
            _ ≤ B * (h n * h n) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
        exact Nat.le_trans (hle n) hcm
      have hgpow : g n ^ k ≤ h n ^ (2 * k + 1) := by
        calc g n ^ k ≤ (B * (h n ^ 2)) ^ k := pow_mono_cx hgb k
          _ = (B ^ k) * ((h n ^ 2) ^ k) := Nat.mul_pow B (h n ^ 2) k
          _ = (B ^ k) * (h n ^ (2 * k)) := by rw [← Nat.pow_mul]
          _ ≤ h n * (h n ^ (2 * k)) := Nat.mul_le_mul_right _ hBh
          _ = h n ^ (2 * k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.le_trans hgpow (hN1 n (by omega))
    · have hlt : h n ≤ B ^ k := by omega
      have hsq : h n * h n ≤ (B ^ k) * (B ^ k) := Nat.mul_le_mul hlt hlt
      have hgs : g n ≤ Gsmall := Nat.le_trans (hle n) (Nat.mul_le_mul_left C (by omega))
      exact Nat.le_trans (pow_mono_cx hgs k) (by omega)

private theorem runCfg_step_end {M : Machine} : forall (t : Nat) (c : Cfg M),
    (match runCfg t c with | .inl b => .inl b | .inr c' => c'.step) = runCfg (t + 1) c
  | 0, c => by dsimp only [runCfg]; cases c.step <;> rfl
  | t + 1, c => by dsimp only [runCfg]; cases c.step with | inl _ => rfl | inr c' => exact runCfg_step_end t c'

private theorem run_eq_runCfg (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by dsimp only [Machine.run]; rw [run_eq_runCfg M n t]; exact runCfg_step_end t (M.init n)

private theorem runCfg_add {M : Machine} : forall (s d : Nat) (c : Cfg M),
    runCfg (s + d) c = match runCfg s c with | .inl b => .inl b | .inr cs => runCfg d cs
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | s + 1, d, c => by
    rw [Nat.succ_add]; dsimp only [runCfg]
    cases c.step with | inl _ => rfl | inr c' => exact runCfg_add s d c'

private theorem step_head_cases_cx {M : Machine} {c c' : Cfg M} (h : c.step = .inr c') :
    (c'.head = c.head - 1 ∨ c'.head = c.head ∨ c'.head = c.head + 1) ∧
    (forall i : Int, i ≠ c.head -> c'.tape i = c.tape i) := by
  unfold Cfg.step at h
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at h; nomatch h
  | inr trip =>
    rcases trip with ⟨p, a, d⟩; rw [hδ] at h; injection h with heq; subst heq
    refine ⟨by cases d <;> dsimp only [Move.apply] <;> omega, fun i hi => ?_⟩
    dsimp only; exact ite_eq_right hi

/-! ### 2. Exact Step Observables, Stationary Cap, & Theorems 1–2 (Hennie Crossing Laws) -/

def haltStepsCx {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 1
    | .inr c' => 1 + haltStepsCx t c'

def leftStepsCx {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => (if c'.head = c.head - 1 then 1 else 0) + leftStepsCx t c'

def rightStepsCx {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => (if c'.head = c.head + 1 then 1 else 0) + rightStepsCx t c'

def endHeadCx {M : Machine} : Nat -> Cfg M -> Int
  | 0, c => c.head
  | t + 1, c => match c.step with
    | .inl _ => c.head
    | .inr c' => endHeadCx t c'

def minHeadCx {M : Machine} : Nat -> Cfg M -> Int
  | 0, c => c.head
  | t + 1, c => match c.step with
    | .inl _ => c.head
    | .inr c' => min c.head (minHeadCx t c')

def maxHeadCx {M : Machine} : Nat -> Cfg M -> Int
  | 0, c => c.head
  | t + 1, c => match c.step with
    | .inl _ => c.head
    | .inr c' => max c.head (maxHeadCx t c')

def edgeSpanCx {M : Machine} (t : Nat) (c : Cfg M) : Nat := (maxHeadCx t c - minHeadCx t c).toNat

def rightCrossCx {M : Machine} (b : Int) : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => (if c.head = b ∧ c'.head = b + 1 then 1 else 0) + rightCrossCx b t c'

def leftCrossCx {M : Machine} (b : Int) : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => (if c.head = b + 1 ∧ c'.head = b then 1 else 0) + leftCrossCx b t c'

def boundaryCrossingsCx {M : Machine} (b : Int) (t : Nat) (c : Cfg M) : Nat :=
  rightCrossCx b t c + leftCrossCx b t c

def sumCrossingsCx {M : Machine} (lo : Int) : Nat -> Nat -> Cfg M -> Nat
  | 0, _, _ => 0
  | w + 1, t, c => boundaryCrossingsCx lo t c + sumCrossingsCx (lo + 1) w t c

def peakCrossingWinCx {M : Machine} (lo : Int) : Nat -> Nat -> Cfg M -> Nat
  | 0, _, _ => 0
  | w + 1, t, c => max (boundaryCrossingsCx lo t c) (peakCrossingWinCx (lo + 1) w t c)

def peakCrossingCx {M : Machine} (t : Nat) (c : Cfg M) : Nat :=
  peakCrossingWinCx (minHeadCx t c) (edgeSpanCx t c) t c

abbrev HaltStepsC (M : Machine) (n t : Nat) : Nat := haltStepsCx t (M.init n)
abbrev LeftStepsC (M : Machine) (n t : Nat) : Nat := leftStepsCx t (M.init n)
abbrev RightStepsC (M : Machine) (n t : Nat) : Nat := rightStepsCx t (M.init n)
abbrev EdgeSpanC (M : Machine) (n t : Nat) : Nat := edgeSpanCx t (M.init n)
abbrev PeakCrossingC (M : Machine) (n t : Nat) : Nat := peakCrossingCx t (M.init n)
abbrev RightCrossC (M : Machine) (n t : Nat) (b : Int) : Nat := rightCrossCx b t (M.init n)
abbrev LeftCrossC (M : Machine) (n t : Nat) (b : Int) : Nat := leftCrossCx b t (M.init n)
abbrev BoundaryCrossingsC (M : Machine) (n t : Nat) (b : Int) : Nat := boundaryCrossingsCx b t (M.init n)

def isMutStepCx {M : Machine} (c : Cfg M) : Bool :=
  match M.δ c.state (c.tape c.head) with
  | .inl _ => false
  | .inr (_, a, _) => decide (a ≠ c.tape c.head)

def mutationStepsCx {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => (if isMutStepCx c then 1 else 0) + mutationStepsCx t c'

abbrev MutationStepsC (M : Machine) (n t : Nat) : Nat := mutationStepsCx t (M.init n)

private theorem leftStepsCx_eq_leftSteps {M : Machine} : forall (t : Nat) (c : Cfg M),
    leftStepsCx t c = leftSteps t c
  | 0, _ => rfl
  | t + 1, c => by
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => simp [leftStepsCx, leftSteps, moveSteps, Cfg.step, hδ]
    | inr trip =>
      rcases trip with ⟨p, a, d⟩
      cases d <;> simp [leftStepsCx, leftSteps, moveSteps, Cfg.step, Move.apply, isMoveEq, hδ, leftStepsCx_eq_leftSteps t] <;> omega

private theorem rightStepsCx_eq_rightSteps {M : Machine} : forall (t : Nat) (c : Cfg M),
    rightStepsCx t c = rightSteps t c
  | 0, _ => rfl
  | t + 1, c => by
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => simp [rightStepsCx, rightSteps, moveSteps, Cfg.step, hδ]
    | inr trip =>
      rcases trip with ⟨p, a, d⟩
      cases d <;> simp [rightStepsCx, rightSteps, moveSteps, Cfg.step, Move.apply, isMoveEq, hδ, rightStepsCx_eq_rightSteps t] <;> omega

private theorem mutationStepsCx_eq_mutationSteps {M : Machine} : forall (t : Nat) (c : Cfg M),
    mutationStepsCx t c = mutationSteps t c
  | 0, _ => rfl
  | t + 1, c => by
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => simp [mutationStepsCx, mutationSteps, Cfg.step, hδ]
    | inr trip =>
      rcases trip with ⟨p, a, d⟩
      simp [mutationStepsCx, mutationSteps, Cfg.step, isMutStepCx, hδ, mutationStepsCx_eq_mutationSteps t]

private theorem haltStepsCx_spec {M : Machine} : forall {T : Nat} {c : Cfg M} {b : Bool},
    runCfg T c = .inl b ->
    haltStepsCx T c ≤ T ∧ runCfg (haltStepsCx T c) c = .inl b ∧ haltStepsCx T c = activeSteps T c + 1
  | 0, _, _, h => nomatch h
  | t + 1, c, b, h => by
    dsimp only [runCfg, haltStepsCx, activeSteps] at h ⊢
    cases hst : c.step with
    | inl b' =>
      rw [hst] at h; dsimp only at h ⊢; injection h with hb; subst hb
      exact ⟨by omega, by dsimp only [runCfg]; rw [hst], rfl⟩
    | inr c' =>
      rw [hst] at h; dsimp only at h ⊢
      obtain ⟨hle, hrun, heq⟩ := haltStepsCx_spec h
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.add_comm 1 _]; dsimp only [runCfg]; rw [hst]; exact hrun

/-- Exact counter agreement bridging `LeftStepsC`, `RightStepsC`, `MutationStepsC`, and `HaltStepsC`
to `Rule30ChiralMoveBounds` (`leftSteps`, `rightSteps`) and `Rule30ReversalsAndMutations`
(`mutationSteps`, `activeSteps`). -/
theorem counter_bridges_to_chiral_and_mutations (M : Machine) (n t : Nat) :
    LeftStepsC M n t = leftSteps t (M.init n) ∧
    RightStepsC M n t = rightSteps t (M.init n) ∧
    MutationStepsC M n t = mutationSteps t (M.init n) ∧
    (forall ans : Bool, M.run n t = .inl ans -> HaltStepsC M n t = activeSteps t (M.init n) + 1) :=
  ⟨leftStepsCx_eq_leftSteps t (M.init n),
   rightStepsCx_eq_rightSteps t (M.init n),
   mutationStepsCx_eq_mutationSteps t (M.init n),
   fun _ hrun => (haltStepsCx_spec (by rwa [run_eq_runCfg] at hrun)).2.2⟩

private theorem haltStepsCx_le_stationary_cap {M : Machine} {T : Nat} {c : Cfg M} {b : Bool}
    (hT : runCfg T c = .inl b) :
    haltStepsCx T c ≤ ((M.q + 1) * (M.s + 3) + 1) * (leftStepsCx T c + rightStepsCx T c + 1) := by
  have hpart := chiral_step_partition_drift_and_stay_bound.1 T c
  have hstay := chiral_step_partition_drift_and_stay_bound.2.2 T c b hT
  rw [← leftStepsCx_eq_leftSteps T c, ← rightStepsCx_eq_rightSteps T c] at hpart hstay
  calc haltStepsCx T c
      = (leftStepsCx T c + rightStepsCx T c + 1) + staySteps T c := by
        rw [(haltStepsCx_spec hT).2.2, hpart]; omega
    _ ≤ (leftStepsCx T c + rightStepsCx T c + 1) * 1 +
        (leftStepsCx T c + rightStepsCx T c + 1) * ((M.q + 1) * (M.s + 3)) := by
        rw [Nat.mul_one]; exact Nat.add_le_add_left hstay _
    _ = (leftStepsCx T c + rightStepsCx T c + 1) * (1 + (M.q + 1) * (M.s + 3)) := (Nat.mul_add _ _ _).symm
    _ = ((M.q + 1) * (M.s + 3) + 1) * (leftStepsCx T c + rightStepsCx T c + 1) := by
        rw [Nat.mul_comm, Nat.add_comm 1 _]

/-! ### 2. 1D Coboundary Crossing Balance & Hennie Crossing-Width Equivalences (Headlines 1 & 2) -/

private theorem coboundary_balance_cx {M : Machine} (b : Int) : forall (t : Nat) (c : Cfg M),
    (rightCrossCx b t c : Int) - (leftCrossCx b t c : Int) =
      (if b < endHeadCx t c then 1 else 0) - (if b < c.head then 1 else 0)
  | 0, c => by dsimp only [rightCrossCx, leftCrossCx, endHeadCx]; omega
  | t + 1, c => by
    cases hst : c.step with
    | inl _ =>
      have hr : rightCrossCx b (t + 1) c = 0 := by dsimp only [rightCrossCx]; rw [hst]
      have hl : leftCrossCx b (t + 1) c = 0 := by dsimp only [leftCrossCx]; rw [hst]
      have he : endHeadCx (t + 1) c = c.head := by dsimp only [endHeadCx]; rw [hst]
      rw [hr, hl, he]; omega
    | inr c' =>
      have hr : rightCrossCx b (t + 1) c = (if c.head = b ∧ c'.head = b + 1 then 1 else 0) + rightCrossCx b t c' := by dsimp only [rightCrossCx]; rw [hst]
      have hl : leftCrossCx b (t + 1) c = (if c.head = b + 1 ∧ c'.head = b then 1 else 0) + leftCrossCx b t c' := by dsimp only [leftCrossCx]; rw [hst]
      have he : endHeadCx (t + 1) c = endHeadCx t c' := by dsimp only [endHeadCx]; rw [hst]
      rw [hr, hl, he]
      have ih := coboundary_balance_cx b t c'
      have ⟨htri, _⟩ := step_head_cases_cx hst
      have hstep_eq : ((if c.head = b ∧ c'.head = b + 1 then 1 else 0 : Nat) : Int) -
          ((if c.head = b + 1 ∧ c'.head = b then 1 else 0 : Nat) : Int) =
          (if b < c'.head then (1 : Int) else 0) - (if b < c.head then (1 : Int) else 0) := by
        rcases htri with hL | hS | hR
        · rw [ite_eq_right (by omega : ¬ (c.head = b ∧ c'.head = b + 1))]
          by_cases hb1 : c.head = b + 1
          · rw [ite_eq_left (by omega : c.head = b + 1 ∧ c'.head = b)]; omega
          · rw [ite_eq_right (by omega : ¬ (c.head = b + 1 ∧ c'.head = b))]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), hS]; omega
        · rw [ite_eq_right (by omega : ¬ (c.head = b + 1 ∧ c'.head = b))]
          by_cases hb0 : c.head = b
          · rw [ite_eq_left (by omega : c.head = b ∧ c'.head = b + 1)]; omega
          · rw [ite_eq_right (by omega : ¬ (c.head = b ∧ c'.head = b + 1))]; omega
      calc (((if c.head = b ∧ c'.head = b + 1 then 1 else 0) + rightCrossCx b t c' : Nat) : Int) -
             (((if c.head = b + 1 ∧ c'.head = b then 1 else 0) + leftCrossCx b t c' : Nat) : Int)
          = (((if c.head = b ∧ c'.head = b + 1 then 1 else 0 : Nat) : Int) -
             ((if c.head = b + 1 ∧ c'.head = b then 1 else 0 : Nat) : Int)) +
            ((rightCrossCx b t c' : Int) - (leftCrossCx b t c' : Int)) := by omega
        _ = ((if b < c'.head then (1 : Int) else 0) - (if b < c.head then (1 : Int) else 0)) +
            ((if b < endHeadCx t c' then (1 : Int) else 0) - (if b < c'.head then (1 : Int) else 0)) := by rw [hstep_eq, ih]
        _ = (if b < endHeadCx t c' then (1 : Int) else 0) - (if b < c.head then (1 : Int) else 0) := by omega

private theorem min_max_end_bounds_cx {M : Machine} : forall (t : Nat) (c : Cfg M),
    minHeadCx t c ≤ c.head ∧ c.head ≤ maxHeadCx t c ∧
    minHeadCx t c ≤ endHeadCx t c ∧ endHeadCx t c ≤ maxHeadCx t c ∧
    endHeadCx t c = c.head + (rightStepsCx t c : Int) - (leftStepsCx t c : Int)
  | 0, c => by dsimp only [minHeadCx, maxHeadCx, endHeadCx, rightStepsCx, leftStepsCx]; omega
  | t + 1, c => by
    dsimp only [minHeadCx, maxHeadCx, endHeadCx, rightStepsCx, leftStepsCx]
    cases hst : c.step with
    | inl _ => dsimp only; omega
    | inr c' =>
      dsimp only
      have ⟨ih1, ih2, ih3, ih4, ih5⟩ := min_max_end_bounds_cx t c'
      have ⟨htri, _⟩ := step_head_cases_cx hst
      rcases htri with hL | hS | hR
      · rw [ite_eq_right (by omega), ite_eq_left hL]; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · rw [ite_eq_left hR, ite_eq_right (by omega)]; omega

private theorem sumCrossings_step_add {M : Machine} {c c' : Cfg M} (hst : c.step = .inr c') (t : Nat) :
    forall (w : Nat) (lo : Int),
      sumCrossingsCx lo w (t + 1) c = sumCrossingsCx lo w 1 c + sumCrossingsCx lo w t c'
  | 0, _ => rfl
  | w + 1, lo => by
    dsimp only [sumCrossingsCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx]
    rw [hst, sumCrossings_step_add hst t w (lo + 1)]
    dsimp only [rightCrossCx, leftCrossCx]; omega

private theorem sumCrossings_one_step {M : Machine} {c c' : Cfg M} (hst : c.step = .inr c') :
    forall (w : Nat) (lo : Int), lo ≤ min c.head c'.head -> max c.head c'.head ≤ lo + (w : Int) ->
      sumCrossingsCx lo w 1 c = (if c'.head = c.head - 1 then 1 else 0) + (if c'.head = c.head + 1 then 1 else 0)
  | 0, lo, hlo, hhi => by
    have heq : c'.head = c.head := by omega
    rw [heq, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  | w + 1, lo, hlo, hhi => by
    have ⟨htri, _⟩ := step_head_cases_cx hst
    by_cases hhit : min c.head c'.head = lo
    · have hrest0 : forall (m : Nat) (a : Int), max c.head c'.head ≤ a -> sumCrossingsCx a m 1 c = 0 := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m' ih =>
          intro a ha; dsimp only [sumCrossingsCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx]
          rw [hst, ih (a + 1) (by omega)]; dsimp only [rightCrossCx, leftCrossCx]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only [sumCrossingsCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx]
      rw [hst]; dsimp only [rightCrossCx, leftCrossCx]
      rw [hrest0 w (lo + 1) (by omega), Nat.add_zero, Nat.add_zero, Nat.add_zero]
      rcases htri with hL | hS | hR
      · rw [ite_eq_right (by omega), ite_eq_left (by omega : c.head = lo + 1 ∧ c'.head = lo), ite_eq_left hL, ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_left (by omega : c.head = lo ∧ c'.head = lo + 1), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hR]
    · have ih := sumCrossings_one_step hst w (lo + 1) (by omega) (by omega)
      dsimp only [sumCrossingsCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx]
      rw [hst, ih]; dsimp only [rightCrossCx, leftCrossCx]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

private theorem sumCrossings_eq_moves_cx {M : Machine} : forall (t : Nat) (c : Cfg M) (lo : Int) (w : Nat),
    lo ≤ minHeadCx t c -> maxHeadCx t c ≤ lo + (w : Int) ->
    sumCrossingsCx lo w t c = leftStepsCx t c + rightStepsCx t c
  | 0, c, lo, w, _, _ => by
    have hz : forall (m : Nat) (a : Int), sumCrossingsCx a m 0 c = 0 := by
      intro m; induction m with | zero => intro _; rfl | succ m' ih => intro a; dsimp only [sumCrossingsCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx]; rw [ih (a + 1)]
    exact hz w lo
  | t + 1, c, lo, w, hlo, hhi => by
    dsimp only [minHeadCx, maxHeadCx, leftStepsCx, rightStepsCx] at hlo hhi ⊢
    cases hst : c.step with
    | inl _ =>
      dsimp only
      have hz : forall (m : Nat) (a : Int), sumCrossingsCx a m (t + 1) c = 0 := by
        intro m; induction m with | zero => intro _; rfl | succ m' ih => intro a; dsimp only [sumCrossingsCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx]; rw [hst, ih (a + 1)]; rfl
      exact hz w lo
    | inr c' =>
      rw [hst] at hlo hhi; dsimp only at hlo hhi ⊢
      have ⟨hc'1, hc'2, _, _, _⟩ := min_max_end_bounds_cx t c'
      rw [sumCrossings_step_add hst t w lo,
          sumCrossings_one_step hst w lo (by omega) (by omega),
          sumCrossings_eq_moves_cx t c' lo w (by omega) (by omega)]; omega

private theorem sumCrossings_le_mul_peak {M : Machine} (t : Nat) (c : Cfg M) :
    forall (w : Nat) (lo : Int), sumCrossingsCx lo w t c ≤ w * peakCrossingWinCx lo w t c
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | w + 1, lo => by
    dsimp only [sumCrossingsCx, peakCrossingWinCx]
    have ih := sumCrossings_le_mul_peak t c w (lo + 1)
    have h1 : boundaryCrossingsCx lo t c ≤ max (boundaryCrossingsCx lo t c) (peakCrossingWinCx (lo + 1) w t c) := Nat.le_max_left _ _
    have h2 : w * peakCrossingWinCx (lo + 1) w t c ≤ w * max (boundaryCrossingsCx lo t c) (peakCrossingWinCx (lo + 1) w t c) :=
      Nat.mul_le_mul_left w (Nat.le_max_right _ _)
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- 1D coboundary crossing balance, spatial crossing conservation, and Hennie runtime product bound
(`crossing_conservation_and_hennie_product_bound`). -/
theorem crossing_conservation_and_hennie_product_bound :
    (forall (M : Machine) (n t : Nat) (b : Int),
      -1 ≤ (RightCrossC M n t b : Int) - (LeftCrossC M n t b : Int) ∧
      (RightCrossC M n t b : Int) - (LeftCrossC M n t b : Int) ≤ 1) ∧
    (forall (M : Machine) (n t : Nat),
      sumCrossingsCx (minHeadCx t (M.init n)) (EdgeSpanC M n t) t (M.init n) =
        LeftStepsC M n t + RightStepsC M n t ∧
      LeftStepsC M n t + RightStepsC M n t ≤ EdgeSpanC M n t * PeakCrossingC M n t) ∧
    (forall (M : Machine) (n T : Nat) (ans : Bool), M.run n T = .inl ans ->
      HaltStepsC M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * (EdgeSpanC M n T * PeakCrossingC M n T + 1)) := by
  refine ⟨fun M n t b => ?_, fun M n t => ?_, fun M n T ans hrun => ?_⟩
  · have hcb := coboundary_balance_cx b t (M.init n); dsimp only [RightCrossC, LeftCrossC]; omega
  · have ⟨hm1, hm2, _, _, _⟩ := min_max_end_bounds_cx t (M.init n)
    have hhi : maxHeadCx t (M.init n) ≤ minHeadCx t (M.init n) + ((EdgeSpanC M n t : Nat) : Int) := by
      dsimp only [EdgeSpanC, edgeSpanCx]; omega
    have heq := sumCrossings_eq_moves_cx t (M.init n) (minHeadCx t (M.init n)) (EdgeSpanC M n t) (Int.le_refl _) hhi
    have hpk := sumCrossings_le_mul_peak t (M.init n) (EdgeSpanC M n t) (minHeadCx t (M.init n))
    exact ⟨heq, by dsimp only [LeftStepsC, RightStepsC, EdgeSpanC, PeakCrossingC, peakCrossingCx] at *; omega⟩
  · rw [run_eq_runCfg] at hrun
    have hst := haltStepsCx_le_stationary_cap hrun
    have ⟨hm1, hm2, _, _, _⟩ := min_max_end_bounds_cx T (M.init n)
    have hhi : maxHeadCx T (M.init n) ≤ minHeadCx T (M.init n) + ((EdgeSpanC M n T : Nat) : Int) := by
      dsimp only [EdgeSpanC, edgeSpanCx]; omega
    have heq := sumCrossings_eq_moves_cx T (M.init n) (minHeadCx T (M.init n)) (EdgeSpanC M n T) (Int.le_refl _) hhi
    have hpk := sumCrossings_le_mul_peak T (M.init n) (EdgeSpanC M n T) (minHeadCx T (M.init n))
    have hmv_le : leftStepsCx T (M.init n) + rightStepsCx T (M.init n) ≤ EdgeSpanC M n T * PeakCrossingC M n T := by
      dsimp only [EdgeSpanC, PeakCrossingC, peakCrossingCx] at *; omega
    exact Nat.le_trans hst (Nat.mul_le_mul_left _ (by omega))

private theorem edgeSpan_and_peak_le_steps {M : Machine} : forall (t : Nat) (c : Cfg M),
    edgeSpanCx t c ≤ t ∧ (forall b : Int, boundaryCrossingsCx b t c ≤ t) ∧ peakCrossingCx t c ≤ t
  | 0, c => by
    dsimp only [edgeSpanCx, minHeadCx, maxHeadCx, boundaryCrossingsCx, rightCrossCx, leftCrossCx, peakCrossingCx]
    refine ⟨by omega, fun _ => Nat.zero_le _, ?_⟩
    rw [Int.sub_self]; dsimp only [Int.toNat, peakCrossingWinCx]; exact Nat.le_refl 0
  | t + 1, c => by
    have hbc : forall (s : Nat) (x : Cfg M) (b : Int), boundaryCrossingsCx b s x ≤ s := by
      intro s; induction s with
      | zero => intro _ _; exact Nat.zero_le _
      | succ s' ih =>
        intro x b; dsimp only [boundaryCrossingsCx, rightCrossCx, leftCrossCx]
        cases x.step with
        | inl _ => dsimp only; exact Nat.zero_le _
        | inr x' =>
          dsimp only
          have h_ih := ih x' b; dsimp only [boundaryCrossingsCx] at h_ih
          by_cases h1 : x.head = b ∧ x'.head = b + 1
          · rw [ite_eq_left h1, ite_eq_right (by omega)]; omega
          · rw [ite_eq_right h1]; by_cases h2 : x.head = b + 1 ∧ x'.head = b
            · rw [ite_eq_left h2]; omega
            · rw [ite_eq_right h2]; omega
    have hpw : forall (w : Nat) (lo : Int), peakCrossingWinCx lo w (t + 1) c ≤ t + 1 := by
      intro w; induction w with
      | zero => intro _; exact Nat.zero_le _
      | succ w' ih => intro lo; dsimp only [peakCrossingWinCx]; exact Nat.max_le.mpr ⟨hbc (t + 1) c lo, ih (lo + 1)⟩
    have hsp : edgeSpanCx (t + 1) c ≤ t + 1 := by
      dsimp only [edgeSpanCx, minHeadCx, maxHeadCx]
      cases hst : c.step with
      | inl _ => dsimp only; omega
      | inr c' =>
        dsimp only
        have ⟨ih_sp, _, _⟩ := edgeSpan_and_peak_le_steps t c'
        have ⟨hm1, hm2, _, _, _⟩ := min_max_end_bounds_cx t c'
        have ⟨htri, _⟩ := step_head_cases_cx hst
        dsimp only [edgeSpanCx] at ih_sp; omega
    exact ⟨hsp, hbc (t + 1) c, hpw _ _⟩

/-- Exact Hennie crossing-width equivalences for `Problem3Robust` and product exclusions for
`Problem3` and `Problem3Verbal` (`problem3_hennie_crossing_width_equivalences`). -/
theorem problem3_hennie_crossing_width_equivalences :
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n ->
        (max (EdgeSpanC M n (T n)) (PeakCrossingC M n (T n))) ^ k ≤ n) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n ->
        (EdgeSpanC M n (T n) * PeakCrossingC M n (T n)) ^ k ≤ n) ∧
    (Problem3 -> ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat), Computes M center T ∧
      forall n : Nat, EdgeSpanC M n (T n) * PeakCrossingC M n (T n) ≤ C * (n + 1)) ∧
    (Problem3Verbal -> ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n ->
        k * (EdgeSpanC M n (T n) * PeakCrossingC M n (T n)) ≤ n) := by
  have hcomp_halt : forall {M : Machine} {T : Nat -> Nat}, Computes M center T ->
      Computes M center (fun n => HaltStepsC M n (T n)) := by
    intro M T hM n; have h := hM n; rw [run_eq_runCfg] at h ⊢; exact (haltStepsCx_spec h).2.1
  refine ⟨Iff.intro (fun hR ⟨M, T, hM, hsub⟩ => ?_) (fun hno ⟨M, T, hM, hT⟩ => ?_),
          Iff.intro (fun hR ⟨M, T, hM, hsub⟩ => ?_) (fun hno ⟨M, T, hM, hT⟩ => ?_),
          fun hP3 ⟨M, T, C, hM, hbd⟩ => ?_, fun hPV ⟨M, T, hM, ho⟩ => ?_⟩
  · let CM := (M.q + 1) * (M.s + 3) + 1
    let H := fun n => max (EdgeSpanC M n (T n)) (PeakCrossingC M n (T n))
    have hle : forall n : Nat, HaltStepsC M n (T n) ≤ CM * (H n * H n + 1) := by
      intro n; have hb := crossing_conservation_and_hennie_product_bound.2.2 M n (T n) (center n) (hM n)
      have hmul : EdgeSpanC M n (T n) * PeakCrossingC M n (T n) ≤ H n * H n :=
        Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      exact Nat.le_trans hb (Nat.mul_le_mul_left CM (by omega))
    exact hR ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, subpoly_poly_closure_cx CM hle hsub⟩
  · refine hno ⟨M, T, hM, fun k => ?_⟩
    obtain ⟨N, hN⟩ := hT k; refine ⟨N, fun n hn => ?_⟩
    have ⟨h1, _, h2⟩ := edgeSpan_and_peak_le_steps (T n) (M.init n)
    exact Nat.le_trans (pow_mono_cx (Nat.max_le.mpr ⟨h1, h2⟩) k) (hN n hn)
  · let CM := (M.q + 1) * (M.s + 3) + 1
    let P := fun n => EdgeSpanC M n (T n) * PeakCrossingC M n (T n)
    have hle : forall n : Nat, HaltStepsC M n (T n) ≤ CM * (P n * P n + 1) := by
      intro n; have hb := crossing_conservation_and_hennie_product_bound.2.2 M n (T n) (center n) (hM n)
      dsimp only [P]
      have hp : P n ≤ P n * P n := by
        cases hPn : P n with
        | zero => exact Nat.le_refl 0
        | succ v => exact Nat.le_trans (by rw [Nat.mul_one]; exact Nat.le_refl (v + 1)) (Nat.mul_le_mul_left (v + 1) (by omega : 1 ≤ v + 1))
      dsimp only [P] at hp
      exact Nat.le_trans hb (Nat.mul_le_mul_left CM (by omega))
    exact hR ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, subpoly_poly_closure_cx CM hle hsub⟩
  · refine hno ⟨M, T, hM, fun k => ?_⟩
    obtain ⟨N, hN⟩ := hT (2 * k); refine ⟨N, fun n hn => ?_⟩
    have ⟨h1, _, h2⟩ := edgeSpan_and_peak_le_steps (T n) (M.init n)
    have hmul : EdgeSpanC M n (T n) * PeakCrossingC M n (T n) ≤ T n ^ 2 := by
      rw [Nat.pow_succ, Nat.pow_one]; exact Nat.mul_le_mul h1 h2
    have hpk : (EdgeSpanC M n (T n) * PeakCrossingC M n (T n)) ^ k ≤ T n ^ (2 * k) := by
      calc _ ≤ (T n ^ 2) ^ k := pow_mono_cx hmul k
        _ = T n ^ (2 * k) := by rw [← Nat.pow_mul]
    exact Nat.le_trans hpk (hN n hn)
  · let CM := (M.q + 1) * (M.s + 3) + 1
    refine hP3 ⟨M, CM * (C + 1), (hcomp_halt hM).mono (fun n => ?_)⟩
    have hb := crossing_conservation_and_hennie_product_bound.2.2 M n (T n) (center n) (hM n)
    have h1 := hbd n
    have h2 : EdgeSpanC M n (T n) * PeakCrossingC M n (T n) + 1 ≤ (C + 1) * (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    calc HaltStepsC M n (T n) ≤ CM * (EdgeSpanC M n (T n) * PeakCrossingC M n (T n) + 1) := hb
      _ ≤ CM * ((C + 1) * (n + 1)) := Nat.mul_le_mul_left CM h2
      _ = (CM * (C + 1)) * (n + 1) := (Nat.mul_assoc _ _ _).symm
  · let CM := (M.q + 1) * (M.s + 3) + 1
    refine hPV ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, fun k => ?_⟩
    obtain ⟨N, hN⟩ := ho (2 * (k * CM + 1))
    refine ⟨max N (2 * (k * CM + 1)), fun n hn => ?_⟩
    dsimp only
    have hb := crossing_conservation_and_hennie_product_bound.2.2 M n (T n) (center n) (hM n)
    have h1 := hN n (by omega)
    have h2 : k * HaltStepsC M n (T n) ≤ (k * CM) * (EdgeSpanC M n (T n) * PeakCrossingC M n (T n)) + k * CM := by
      have hm := Nat.mul_le_mul_left k hb; rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at hm; exact hm
    have h3 : 2 * ((k * CM) * (EdgeSpanC M n (T n) * PeakCrossingC M n (T n))) ≤ n := by
      have : 2 * (k * CM) ≤ 2 * (k * CM + 1) := by omega
      have hm := Nat.mul_le_mul_right (EdgeSpanC M n (T n) * PeakCrossingC M n (T n)) this
      rw [Nat.mul_assoc] at hm; omega
    omega

/-! ### 3. Telescoping Runway Potential & Head-Turn Equivalences (Headline 5) -/

def turnsFromCx {M : Machine} : Option Bool -> Nat -> Cfg M -> Nat
  | _, 0, _ => 0
  | none, t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' =>
      if c'.head = c.head + 1 then turnsFromCx (some true) t c'
      else if c'.head = c.head - 1 then turnsFromCx (some false) t c'
      else turnsFromCx none t c'
  | some true, t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' =>
      if c'.head = c.head - 1 then 1 + turnsFromCx (some false) t c'
      else turnsFromCx (some true) t c'
  | some false, t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' =>
      if c'.head = c.head + 1 then 1 + turnsFromCx (some true) t c'
      else turnsFromCx (some false) t c'

def turnCountCx {M : Machine} (t : Nat) (c : Cfg M) : Nat := turnsFromCx none t c
abbrev TurnCountC (M : Machine) (n t : Nat) : Nat := turnCountCx t (M.init n)

private def runwayCx (L R : Int) : Option Bool -> Int -> Nat
  | none, _ => (R - L).toNat
  | some true, h => (R - h).toNat
  | some false, h => (h - L).toNat

private theorem moves_le_runway_turns_cx {M : Machine} (L R : Int) :
    forall (t : Nat) (dir : Option Bool) (c : Cfg M),
      L ≤ minHeadCx t c -> maxHeadCx t c ≤ R ->
      leftStepsCx t c + rightStepsCx t c ≤ runwayCx L R dir c.head + (R - L).toNat * turnsFromCx dir t c
  | 0, _, _, _, _ => Nat.zero_le _
  | t + 1, dir, c, hL, hR => by
    dsimp only [minHeadCx, maxHeadCx, leftStepsCx, rightStepsCx] at hL hR ⊢
    cases hst : c.step with
    | inl _ => dsimp only; exact Nat.zero_le _
    | inr c' =>
      rw [hst] at hL hR; dsimp only at hL hR ⊢
      have ⟨hc'1, hc'2, _, _, _⟩ := min_max_end_bounds_cx t c'
      have ⟨htri, _⟩ := step_head_cases_cx hst
      cases dir with
      | none =>
        dsimp only [runwayCx]
        rcases htri with hmL | hmS | hmR
        · have ht_v : turnsFromCx none (t + 1) c = turnsFromCx (some false) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left hmL]
          have ih := moves_le_runway_turns_cx L R t (some false) c' (by omega) (by omega); dsimp only [runwayCx] at ih
          rw [ht_v, ite_eq_left hmL, ite_eq_right (by omega)]; omega
        · have ht_v : turnsFromCx none (t + 1) c = turnsFromCx none t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have ih := moves_le_runway_turns_cx L R t none c' (by omega) (by omega); dsimp only [runwayCx] at ih
          rw [ht_v, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        · have ht_v : turnsFromCx none (t + 1) c = turnsFromCx (some true) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_left hmR]
          have ih := moves_le_runway_turns_cx L R t (some true) c' (by omega) (by omega); dsimp only [runwayCx] at ih
          rw [ht_v, ite_eq_right (by omega), ite_eq_left hmR]; omega
      | some bdir =>
        cases bdir with
        | true =>
          dsimp only [runwayCx]
          rcases htri with hmL | hmS | hmR
          · have ht_v : turnsFromCx (some true) (t + 1) c = 1 + turnsFromCx (some false) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_left hmL]
            have ih := moves_le_runway_turns_cx L R t (some false) c' (by omega) (by omega); dsimp only [runwayCx] at ih
            rw [ht_v, ite_eq_left hmL, ite_eq_right (by omega), Nat.mul_add, Nat.mul_one]; omega
          · have ht_v : turnsFromCx (some true) (t + 1) c = turnsFromCx (some true) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_right (by omega)]
            have ih := moves_le_runway_turns_cx L R t (some true) c' (by omega) (by omega); dsimp only [runwayCx] at ih
            rw [ht_v, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          · have ht_v : turnsFromCx (some true) (t + 1) c = turnsFromCx (some true) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_right (by omega)]
            have ih := moves_le_runway_turns_cx L R t (some true) c' (by omega) (by omega); dsimp only [runwayCx] at ih
            rw [ht_v, ite_eq_right (by omega), ite_eq_left hmR]; omega
        | false =>
          dsimp only [runwayCx]
          rcases htri with hmL | hmS | hmR
          · have ht_v : turnsFromCx (some false) (t + 1) c = turnsFromCx (some false) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_right (by omega)]
            have ih := moves_le_runway_turns_cx L R t (some false) c' (by omega) (by omega); dsimp only [runwayCx] at ih
            rw [ht_v, ite_eq_left hmL, ite_eq_right (by omega)]; omega
          · have ht_v : turnsFromCx (some false) (t + 1) c = turnsFromCx (some false) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_right (by omega)]
            have ih := moves_le_runway_turns_cx L R t (some false) c' (by omega) (by omega); dsimp only [runwayCx] at ih
            rw [ht_v, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          · have ht_v : turnsFromCx (some false) (t + 1) c = 1 + turnsFromCx (some true) t c' := by dsimp only [turnsFromCx]; rw [hst]; dsimp only; rw [ite_eq_left hmR]
            have ih := moves_le_runway_turns_cx L R t (some true) c' (by omega) (by omega); dsimp only [runwayCx] at ih
            rw [ht_v, ite_eq_right (by omega), ite_eq_left hmR, Nat.mul_add, Nat.mul_one]; omega

private theorem turnsFromCx_le_steps {M : Machine} : forall (t : Nat) (dir : Option Bool) (c : Cfg M), turnsFromCx dir t c ≤ t
  | 0, _, _ => Nat.le_refl 0
  | t + 1, none, c => by
    dsimp only [turnsFromCx]; cases c.step with
    | inl _ => dsimp only; exact Nat.zero_le _
    | inr c' =>
      dsimp only
      have h1 := turnsFromCx_le_steps t (some true) c'; have h2 := turnsFromCx_le_steps t (some false) c'; have h3 := turnsFromCx_le_steps t none c'
      by_cases ha : c'.head = c.head + 1
      · rw [ite_eq_left ha]; omega
      · rw [ite_eq_right ha]; by_cases hb : c'.head = c.head - 1
        · rw [ite_eq_left hb]; omega
        · rw [ite_eq_right hb]; omega
  | t + 1, some true, c => by
    dsimp only [turnsFromCx]; cases c.step with
    | inl _ => dsimp only; exact Nat.zero_le _
    | inr c' =>
      dsimp only
      have h1 := turnsFromCx_le_steps t (some false) c'; have h2 := turnsFromCx_le_steps t (some true) c'
      by_cases hb : c'.head = c.head - 1
      · rw [ite_eq_left hb]; omega
      · rw [ite_eq_right hb]; omega
  | t + 1, some false, c => by
    dsimp only [turnsFromCx]; cases c.step with
    | inl _ => dsimp only; exact Nat.zero_le _
    | inr c' =>
      dsimp only
      have h1 := turnsFromCx_le_steps t (some true) c'; have h2 := turnsFromCx_le_steps t (some false) c'
      by_cases ha : c'.head = c.head + 1
      · rw [ite_eq_left ha]; omega
      · rw [ite_eq_right ha]; omega

/-- Telescoping runway head-turn sweep factorization and `Problem3Robust` / `Problem3` / `Problem3Verbal`
reversal-span equivalences (`problem3_reversal_span_equivalences`). -/
theorem problem3_reversal_span_equivalences :
    (forall (M : Machine) (n t : Nat),
      LeftStepsC M n t + RightStepsC M n t ≤ EdgeSpanC M n t * (TurnCountC M n t + 1)) ∧
    (forall (M : Machine) (n T : Nat) (ans : Bool), M.run n T = .inl ans ->
      HaltStepsC M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * (EdgeSpanC M n T * (TurnCountC M n T + 1) + 1)) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n ->
        (max (EdgeSpanC M n (T n)) (TurnCountC M n (T n))) ^ k ≤ n) ∧
    (Problem3 -> ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat), Computes M center T ∧
      forall n : Nat, EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1) ≤ C * (n + 1)) ∧
    (Problem3Verbal -> ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n ->
        k * (EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1)) ≤ n) := by
  have hmv : forall (M : Machine) (n t : Nat), LeftStepsC M n t + RightStepsC M n t ≤ EdgeSpanC M n t * (TurnCountC M n t + 1) := by
    intro M n t
    have h := moves_le_runway_turns_cx (minHeadCx t (M.init n)) (maxHeadCx t (M.init n)) t none (M.init n) (Int.le_refl _) (Int.le_refl _)
    dsimp only [runwayCx, LeftStepsC, RightStepsC, EdgeSpanC, edgeSpanCx, TurnCountC, turnCountCx] at h ⊢
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hhalt_bd : forall (M : Machine) (n T : Nat) (ans : Bool), M.run n T = .inl ans ->
      HaltStepsC M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * (EdgeSpanC M n T * (TurnCountC M n T + 1) + 1) := by
    intro M n T ans hrun; rw [run_eq_runCfg] at hrun
    have hst := haltStepsCx_le_stationary_cap hrun
    have hm := hmv M n T; dsimp only [LeftStepsC, RightStepsC] at hm
    exact Nat.le_trans hst (Nat.mul_le_mul_left _ (by omega))
  have hcomp_halt : forall {M : Machine} {T : Nat -> Nat}, Computes M center T -> Computes M center (fun n => HaltStepsC M n (T n)) := by
    intro M T hM n; have h := hM n; rw [run_eq_runCfg] at h ⊢; exact (haltStepsCx_spec h).2.1
  refine ⟨hmv, hhalt_bd, Iff.intro (fun hR ⟨M, T, hM, hsub⟩ => ?_) (fun hno ⟨M, T, hM, hT⟩ => ?_),
          fun hP3 ⟨M, T, C, hM, hbd⟩ => ?_, fun hPV ⟨M, T, hM, ho⟩ => ?_⟩
  · let CM := (M.q + 1) * (M.s + 3) + 1
    let H := fun n => max (EdgeSpanC M n (T n)) (TurnCountC M n (T n))
    have hle : forall n : Nat, HaltStepsC M n (T n) ≤ (2 * CM) * (H n * H n + 1) := by
      intro n; have hb := hhalt_bd M n (T n) (center n) (hM n)
      have he : EdgeSpanC M n (T n) ≤ H n := Nat.le_max_left _ _
      have ht : TurnCountC M n (T n) ≤ H n := Nat.le_max_right _ _
      have hprod : EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1) ≤ 2 * (H n * H n) + 1 := by
        have h2 : H n ≤ H n * H n + 1 := by
          cases hHn : H n with | zero => omega | succ v => have := Nat.mul_le_mul_left (v + 1) (by omega : 1 ≤ v + 1); rw [Nat.mul_one] at this; omega
        calc EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1) ≤ H n * (H n + 1) := Nat.mul_le_mul he (by omega)
          _ = H n * H n + H n := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 2 * (H n * H n) + 1 := by omega
      calc HaltStepsC M n (T n) ≤ CM * (EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1) + 1) := hb
        _ ≤ CM * (2 * (H n * H n) + 2) := Nat.mul_le_mul_left CM (by omega)
        _ = (2 * CM) * (H n * H n + 1) := by rw [show 2 * (H n * H n) + 2 = 2 * (H n * H n + 1) by omega, ← Nat.mul_assoc, Nat.mul_comm CM 2]
    exact hR ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, subpoly_poly_closure_cx (2 * CM) hle hsub⟩
  · refine hno ⟨M, T, hM, fun k => ?_⟩
    obtain ⟨N, hN⟩ := hT k; refine ⟨N, fun n hn => ?_⟩
    have h1 := (edgeSpan_and_peak_le_steps (T n) (M.init n)).1
    have h2 := turnsFromCx_le_steps (T n) none (M.init n)
    exact Nat.le_trans (pow_mono_cx (Nat.max_le.mpr ⟨h1, h2⟩) k) (hN n hn)
  · let CM := (M.q + 1) * (M.s + 3) + 1
    refine hP3 ⟨M, CM * (C + 1), (hcomp_halt hM).mono (fun n => ?_)⟩
    have hb := hhalt_bd M n (T n) (center n) (hM n); have h1 := hbd n
    have h2 : EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1) + 1 ≤ (C + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    calc HaltStepsC M n (T n) ≤ CM * (EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1) + 1) := hb
      _ ≤ CM * ((C + 1) * (n + 1)) := Nat.mul_le_mul_left CM h2
      _ = (CM * (C + 1)) * (n + 1) := (Nat.mul_assoc _ _ _).symm
  · let CM := (M.q + 1) * (M.s + 3) + 1
    refine hPV ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, fun k => ?_⟩
    obtain ⟨N, hN⟩ := ho (2 * (k * CM + 1))
    refine ⟨max N (2 * (k * CM + 1)), fun n hn => ?_⟩; dsimp only
    have hb := hhalt_bd M n (T n) (center n) (hM n); have h1 := hN n (by omega)
    have h2 : k * HaltStepsC M n (T n) ≤ (k * CM) * (EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1)) + k * CM := by
      have hm := Nat.mul_le_mul_left k hb; rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at hm; exact hm
    have h3 : 2 * ((k * CM) * (EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1))) ≤ n := by
      have hm := Nat.mul_le_mul_right (EdgeSpanC M n (T n) * (TurnCountC M n (T n) + 1)) (show 2 * (k * CM) ≤ 2 * (k * CM + 1) by omega)
      rw [Nat.mul_assoc] at hm; omega
    omega

/-! ### 4. Chiral One-Sided `<->` Equivalences via `Rule30ChiralMoveBounds` (Headline 3) -/

private theorem chiral_bounds_from_kit (M : Machine) (n T : Nat) (ans : Bool) (hrun : M.run n T = .inl ans) :
    HaltStepsC M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * ((M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 3)) ∧
    HaltStepsC M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * ((M.q + 3) * RightStepsC M n T + (M.q + 3)) := by
  have hkit := linear_runtime_bounds_from_right_and_left_moves M n T ans hrun
  dsimp only at hkit
  have hbr := counter_bridges_to_chiral_and_mutations M n T
  have hh_eq := hbr.2.2.2 ans hrun
  let A := (M.q + 1) * (M.s + 3) + 1
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  refine ⟨?_, ?_⟩
  · have hB := hkit.2.2
    rw [← hbr.1] at hB
    have hlin : 2 * LeftStepsC M n T + 1 + max 1 (bitLen n) + (LeftStepsC M n T + 1) * (M.q + 1) ≤
        (M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 2) := by
      have hmx : max 1 (bitLen n) ≤ bitLen n + 1 := Nat.max_le.mpr ⟨by omega, by omega⟩
      have hexp : (LeftStepsC M n T + 1) * (M.q + 1) = (M.q + 1) * LeftStepsC M n T + (M.q + 1) := by
        rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
      have hq3 : (M.q + 3) * LeftStepsC M n T = 2 * LeftStepsC M n T + (M.q + 1) * LeftStepsC M n T := by
        rw [show M.q + 3 = 2 + (M.q + 1) by omega, Nat.add_mul]
      omega
    calc HaltStepsC M n T = activeSteps T (M.init n) + 1 := hh_eq
      _ ≤ ((M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 2)) * A + 1 := by
        have hm := Nat.le_trans hB (Nat.mul_le_mul_right A hlin); dsimp only [A] at hm ⊢; omega
      _ ≤ A * ((M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 2)) + A := by
        rw [Nat.mul_comm _ A]; omega
      _ = A * ((M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 3)) := by
        rw [show (M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 3) = ((M.q + 3) * LeftStepsC M n T + (bitLen n + 1) + (M.q + 2)) + 1 by omega, Nat.mul_succ]
  · have hF := hkit.1.2
    rw [← hbr.2.1] at hF
    have hlin : 2 * RightStepsC M n T + 1 + (RightStepsC M n T + 1) * (M.q + 1) ≤
        (M.q + 3) * RightStepsC M n T + (M.q + 2) := by
      have hexp : (RightStepsC M n T + 1) * (M.q + 1) = (M.q + 1) * RightStepsC M n T + (M.q + 1) := by
        rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
      have hq3 : (M.q + 3) * RightStepsC M n T = 2 * RightStepsC M n T + (M.q + 1) * RightStepsC M n T := by
        rw [show M.q + 3 = 2 + (M.q + 1) by omega, Nat.add_mul]
      omega
    calc HaltStepsC M n T = activeSteps T (M.init n) + 1 := hh_eq
      _ ≤ ((M.q + 3) * RightStepsC M n T + (M.q + 2)) * A + 1 := by
        have hm := Nat.le_trans hF (Nat.mul_le_mul_right A hlin); dsimp only [A] at hm ⊢; omega
      _ ≤ A * ((M.q + 3) * RightStepsC M n T + (M.q + 2)) + A := by
        rw [Nat.mul_comm _ A]; omega
      _ = A * ((M.q + 3) * RightStepsC M n T + (M.q + 3)) := by
        rw [show (M.q + 3) * RightStepsC M n T + (M.q + 3) = ((M.q + 3) * RightStepsC M n T + (M.q + 2)) + 1 by omega, Nat.mul_succ]

private theorem left_right_le_steps {M : Machine} : forall (t : Nat) (c : Cfg M), leftStepsCx t c ≤ t ∧ rightStepsCx t c ≤ t
  | 0, _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | t + 1, c => by
    dsimp only [leftStepsCx, rightStepsCx]; cases c.step with
    | inl _ => dsimp only; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | inr c' =>
      dsimp only
      have ⟨ihl, ihr⟩ := left_right_le_steps t c'
      have h1 : (if c'.head = c.head - 1 then 1 else 0) ≤ 1 := by by_cases h : c'.head = c.head - 1; (· rw [ite_eq_left h]; omega); (· rw [ite_eq_right h]; omega)
      have h2 : (if c'.head = c.head + 1 then 1 else 0) ≤ 1 := by by_cases h : c'.head = c.head + 1; (· rw [ite_eq_left h]; omega); (· rw [ite_eq_right h]; omega)
      omega

/-- Six exact bidirectional `<->` chiral one-sided equivalences characterizing `Problem3`,
`Problem3Verbal`, and `Problem3Robust` purely via `LeftStepsC` alone and purely via `RightStepsC`
alone (`chiral_one_sided_problem3_equivalences`). -/
theorem chiral_one_sided_problem3_equivalences :
    (Problem3 ↔ ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat), Computes M center T ∧
      forall n : Nat, LeftStepsC M n (T n) ≤ C * (n + 1)) ∧
    (Problem3 ↔ ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat), Computes M center T ∧
      forall n : Nat, RightStepsC M n (T n) ≤ C * (n + 1)) ∧
    (Problem3Verbal ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * LeftStepsC M n (T n) ≤ n) ∧
    (Problem3Verbal ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * RightStepsC M n (T n) ≤ n) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (LeftStepsC M n (T n)) ^ k ≤ n) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (RightStepsC M n (T n)) ^ k ≤ n) := by
  have hcomp_halt : forall {M : Machine} {T : Nat -> Nat}, Computes M center T -> Computes M center (fun n => HaltStepsC M n (T n)) := by
    intro M T hM n; have h := hM n; rw [run_eq_runCfg] at h ⊢; exact (haltStepsCx_spec h).2.1
  refine ⟨Iff.intro (fun hP3 ⟨M, T, C, hM, hbd⟩ => ?_) (fun hno ⟨M, C, hM⟩ => hno ⟨M, fun n => C * (n + 1), C, hM, fun n => (left_right_le_steps _ _).1⟩),
          Iff.intro (fun hP3 ⟨M, T, C, hM, hbd⟩ => ?_) (fun hno ⟨M, C, hM⟩ => hno ⟨M, fun n => C * (n + 1), C, hM, fun n => (left_right_le_steps _ _).2⟩),
          Iff.intro (fun hPV ⟨M, T, hM, ho⟩ => ?_) (fun hno ⟨M, T, hM, ho⟩ => hno ⟨M, T, hM, fun k => let ⟨N, hN⟩ := ho k; ⟨N, fun n hn => Nat.le_trans (Nat.mul_le_mul_left k (left_right_le_steps _ _).1) (hN n hn)⟩⟩),
          Iff.intro (fun hPV ⟨M, T, hM, ho⟩ => ?_) (fun hno ⟨M, T, hM, ho⟩ => hno ⟨M, T, hM, fun k => let ⟨N, hN⟩ := ho k; ⟨N, fun n hn => Nat.le_trans (Nat.mul_le_mul_left k (left_right_le_steps _ _).2) (hN n hn)⟩⟩),
          Iff.intro (fun hPR ⟨M, T, hM, hsub⟩ => ?_) (fun hno ⟨M, T, hM, hsub⟩ => hno ⟨M, T, hM, fun k => let ⟨N, hN⟩ := hsub k; ⟨N, fun n hn => Nat.le_trans (pow_mono_cx (left_right_le_steps _ _).1 k) (hN n hn)⟩⟩),
          Iff.intro (fun hPR ⟨M, T, hM, hsub⟩ => ?_) (fun hno ⟨M, T, hM, hsub⟩ => hno ⟨M, T, hM, fun k => let ⟨N, hN⟩ := hsub k; ⟨N, fun n hn => Nat.le_trans (pow_mono_cx (left_right_le_steps _ _).2 k) (hN n hn)⟩⟩)⟩
  · obtain ⟨N0, hN0⟩ := exists_bitLen_succ_pow_le 1
    let Bmax := partialSum (fun m => bitLen m + 1) N0 + 1
    let A := (M.q + 1) * (M.s + 3) + 1; let D := (M.q + 3) * C + Bmax + (M.q + 3)
    refine hP3 ⟨M, A * D, (hcomp_halt hM).mono (fun n => ?_)⟩
    have hb := (chiral_bounds_from_kit M n (T n) (center n) (hM n)).1
    have h1 := Nat.mul_le_mul_left (M.q + 3) (hbd n); rw [← Nat.mul_assoc] at h1
    have hbl : bitLen n + 1 ≤ Bmax * (n + 1) := by
      by_cases hn : N0 ≤ n
      · have hle_n := hN0 n hn; rw [Nat.pow_one] at hle_n
        have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ Bmax by dsimp only [Bmax]; omega); rw [Nat.one_mul] at this; omega
      · have hps := le_partialSum (fun m => bitLen m + 1) (show n < N0 by omega)
        have := Nat.mul_le_mul_left Bmax (show 1 ≤ n + 1 by omega); rw [Nat.mul_one] at this; omega
    have h2 : (M.q + 3) * LeftStepsC M n (T n) + (bitLen n + 1) + (M.q + 3) ≤ D * (n + 1) := by
      have hd_eq : D * (n + 1) = ((M.q + 3) * C) * (n + 1) + Bmax * (n + 1) + (M.q + 3) * (n + 1) := by dsimp only [D]; rw [Nat.add_mul, Nat.add_mul]
      have hm := Nat.mul_le_mul_left (M.q + 3) (show 1 ≤ n + 1 by omega); rw [Nat.mul_one] at hm; rw [hd_eq]; omega
    calc HaltStepsC M n (T n) ≤ A * ((M.q + 3) * LeftStepsC M n (T n) + (bitLen n + 1) + (M.q + 3)) := hb
      _ ≤ A * (D * (n + 1)) := Nat.mul_le_mul_left A h2
      _ = (A * D) * (n + 1) := (Nat.mul_assoc _ _ _).symm
  · let A := (M.q + 1) * (M.s + 3) + 1; let D := (M.q + 3) * C + (M.q + 3)
    refine hP3 ⟨M, A * D, (hcomp_halt hM).mono (fun n => ?_)⟩
    have hb := (chiral_bounds_from_kit M n (T n) (center n) (hM n)).2
    have h1 := Nat.mul_le_mul_left (M.q + 3) (hbd n); rw [← Nat.mul_assoc] at h1
    have h2 : (M.q + 3) * RightStepsC M n (T n) + (M.q + 3) ≤ D * (n + 1) := by
      have hd_eq : D * (n + 1) = ((M.q + 3) * C) * (n + 1) + (M.q + 3) * (n + 1) := by dsimp only [D]; rw [Nat.add_mul]
      have hm := Nat.mul_le_mul_left (M.q + 3) (show 1 ≤ n + 1 by omega); rw [Nat.mul_one] at hm; rw [hd_eq]; omega
    calc HaltStepsC M n (T n) ≤ A * ((M.q + 3) * RightStepsC M n (T n) + (M.q + 3)) := hb
      _ ≤ A * (D * (n + 1)) := Nat.mul_le_mul_left A h2
      _ = (A * D) * (n + 1) := (Nat.mul_assoc _ _ _).symm
  · let A := (M.q + 1) * (M.s + 3) + 1; let Q := M.q + 3
    refine hPV ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, fun k => ?_⟩
    obtain ⟨N1, hN1⟩ := ho (3 * (k * A * Q + 1))
    let N2 := 2 ^ (3 * (k * A + 1) + 6)
    refine ⟨max (max N1 N2) (3 * ((k * A) * Q) + 1), fun n hn => ?_⟩; dsimp only
    have hb := (chiral_bounds_from_kit M n (T n) (center n) (hM n)).1
    change HaltStepsC M n (T n) ≤ A * (Q * LeftStepsC M n (T n) + (bitLen n + 1) + Q) at hb
    have h1 := hN1 n (by omega)
    have h2 := mul_bitLen_succ_le (3 * (k * A + 1)) (n := n) (by dsimp only [N2] at hn; omega)
    have hk_hb := Nat.mul_le_mul_left k hb; rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at hk_hb
    have hp1 : 3 * ((k * A * Q) * LeftStepsC M n (T n)) ≤ n := by
      have hm := Nat.mul_le_mul_right (LeftStepsC M n (T n)) (show 3 * (k * A * Q) ≤ 3 * (k * A * Q + 1) by omega)
      rw [Nat.mul_assoc] at hm; omega
    have hp2 : 3 * ((k * A) * (bitLen n + 1)) ≤ n := by
      have hm := Nat.mul_le_mul_right (bitLen n + 1) (show 3 * (k * A) ≤ 3 * (k * A + 1) by omega)
      rw [Nat.mul_assoc] at hm; omega
    omega
  · let A := (M.q + 1) * (M.s + 3) + 1; let Q := M.q + 3
    refine hPV ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, fun k => ?_⟩
    obtain ⟨N1, hN1⟩ := ho (2 * (k * A * Q + 1))
    refine ⟨max N1 (2 * ((k * A) * Q) + 1), fun n hn => ?_⟩; dsimp only
    have hb := (chiral_bounds_from_kit M n (T n) (center n) (hM n)).2
    change HaltStepsC M n (T n) ≤ A * (Q * RightStepsC M n (T n) + Q) at hb
    have h1 := hN1 n (by omega)
    have hk_hb := Nat.mul_le_mul_left k hb; rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc] at hk_hb
    have hp1 : 2 * ((k * A * Q) * RightStepsC M n (T n)) ≤ n := by
      have hm := Nat.mul_le_mul_right (RightStepsC M n (T n)) (show 2 * (k * A * Q) ≤ 2 * (k * A * Q + 1) by omega)
      rw [Nat.mul_assoc] at hm; omega
    omega
  · let A := (M.q + 1) * (M.s + 3) + 1; let C0 := A * (2 * (M.q + 3) + 1)
    let H := fun n => max (LeftStepsC M n (T n)) (bitLen n + 1)
    have hH_sub : forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (H n) ^ k ≤ n := by
      intro k; obtain ⟨N1, hN1⟩ := hsub k; obtain ⟨N2, hN2⟩ := exists_bitLen_succ_pow_le k
      refine ⟨max N1 N2, fun n hn => ?_⟩; dsimp only [H]
      by_cases hcmp : LeftStepsC M n (T n) ≤ bitLen n + 1
      · exact Nat.le_trans (pow_mono_cx (Nat.max_le.mpr ⟨hcmp, Nat.le_refl _⟩) k) (hN2 n (by omega))
      · exact Nat.le_trans (pow_mono_cx (Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩) k) (hN1 n (by omega))
    have hle : forall n : Nat, HaltStepsC M n (T n) ≤ C0 * (H n * H n + 1) := by
      intro n; have hb := (chiral_bounds_from_kit M n (T n) (center n) (hM n)).1
      have hl : LeftStepsC M n (T n) ≤ H n := Nat.le_max_left _ _
      have hbl : bitLen n + 1 ≤ H n := Nat.le_max_right _ _
      have hsq : H n ≤ H n * H n := by cases hHn : H n with | zero => omega | succ v => have := Nat.mul_le_mul_left (v + 1) (by omega : 1 ≤ v + 1); rw [Nat.mul_one] at this; omega
      have hlin : (M.q + 3) * LeftStepsC M n (T n) + (bitLen n + 1) + (M.q + 3) ≤ (2 * (M.q + 3) + 1) * (H n * H n + 1) := by
        have h1 := Nat.mul_le_mul_left (M.q + 3) (Nat.le_trans hl hsq)
        have h2 := Nat.le_trans hbl hsq
        have hrhs : (2 * (M.q + 3) + 1) * (H n * H n + 1) = 2 * ((M.q + 3) * (H n * H n)) + 2 * (M.q + 3) + (H n * H n + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_add]
        rw [hrhs]; omega
      calc HaltStepsC M n (T n) ≤ A * ((M.q + 3) * LeftStepsC M n (T n) + (bitLen n + 1) + (M.q + 3)) := hb
        _ ≤ A * ((2 * (M.q + 3) + 1) * (H n * H n + 1)) := Nat.mul_le_mul_left A hlin
        _ = C0 * (H n * H n + 1) := (Nat.mul_assoc _ _ _).symm
    exact hPR ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, subpoly_poly_closure_cx C0 hle hH_sub⟩
  · let A := (M.q + 1) * (M.s + 3) + 1; let C0 := A * (2 * (M.q + 3))
    let H := fun n => RightStepsC M n (T n)
    have hle : forall n : Nat, HaltStepsC M n (T n) ≤ C0 * (H n * H n + 1) := by
      intro n; have hb := (chiral_bounds_from_kit M n (T n) (center n) (hM n)).2
      dsimp only [H]
      have hsq : RightStepsC M n (T n) ≤ RightStepsC M n (T n) * RightStepsC M n (T n) := by
        cases RightStepsC M n (T n) with | zero => omega | succ v => have := Nat.mul_le_mul_left (v + 1) (by omega : 1 ≤ v + 1); rw [Nat.mul_one] at this; omega
      have hlin : (M.q + 3) * RightStepsC M n (T n) + (M.q + 3) ≤ (2 * (M.q + 3)) * (RightStepsC M n (T n) * RightStepsC M n (T n) + 1) := by
        have h1 := Nat.mul_le_mul_left (M.q + 3) hsq
        have hrhs : (2 * (M.q + 3)) * (RightStepsC M n (T n) * RightStepsC M n (T n) + 1) =
            2 * ((M.q + 3) * (RightStepsC M n (T n) * RightStepsC M n (T n))) + 2 * (M.q + 3) := by
          rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.mul_add]
        rw [hrhs]; omega
      calc HaltStepsC M n (T n) ≤ A * ((M.q + 3) * RightStepsC M n (T n) + (M.q + 3)) := hb
        _ ≤ A * ((2 * (M.q + 3)) * (RightStepsC M n (T n) * RightStepsC M n (T n) + 1)) := Nat.mul_le_mul_left A hlin
        _ = C0 * (RightStepsC M n (T n) * RightStepsC M n (T n) + 1) := (Nat.mul_assoc _ _ _).symm
    exact hPR ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, subpoly_poly_closure_cx C0 hle hsub⟩

/-! ### 5. Tape-Mutation Complexity Equivalences via `Rule30MutationHorizons` (Headline 4) -/

private theorem rmBitLen_le_of_lt_pow : forall (k n : Nat), n < 2 ^ k ->
    Rule30ReversalsAndMutations.bitLen n ≤ k + 1
  | 0, n, hn => by
    have h0 : n = 0 := by rw [Nat.pow_zero] at hn; omega
    unfold Rule30ReversalsAndMutations.bitLen; rw [dite_eq_left h0]; exact Nat.zero_le 1
  | k + 1, n, hn => by
    unfold Rule30ReversalsAndMutations.bitLen
    by_cases h0 : n = 0
    · rw [dite_eq_left h0]; exact Nat.zero_le _
    · rw [dite_eq_right h0]
      have ih := rmBitLen_le_of_lt_pow k (n / 2) (by rw [Nat.pow_succ] at hn; omega)
      omega

private theorem sq_sum_three_le (K B : Nat) : (K + B + 1) * (K + B + 1) ≤ 12 * (K * K + B * B + 1) := by
  have hbk : K * B ≤ K * K + B * B := by
    by_cases hle : K ≤ B
    · have := Nat.mul_le_mul_right B hle; omega
    · have := Nat.mul_le_mul_left K (show B ≤ K by omega); omega
  have hkk : K ≤ K * K := by cases K with | zero => omega | succ v => have := Nat.mul_le_mul_left (v + 1) (by omega : 1 ≤ v + 1); rw [Nat.mul_one] at this; omega
  have hbb : B ≤ B * B := by cases B with | zero => omega | succ v => have := Nat.mul_le_mul_left (v + 1) (by omega : 1 ≤ v + 1); rw [Nat.mul_one] at this; omega
  have hexp : (K + B + 1) * (K + B + 1) = K * K + K * B + K + (K * B + B * B + B) + (K + B + 1) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm B K]
  rw [hexp]; omega

private theorem mutationSteps_le_steps {M : Machine} : forall (t : Nat) (c : Cfg M), mutationStepsCx t c ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, c => by
    dsimp only [mutationStepsCx]; cases c.step with
    | inl _ => dsimp only; exact Nat.zero_le _
    | inr c' =>
      dsimp only; have := mutationSteps_le_steps t c'
      by_cases hm : isMutStepCx c = true
      · rw [ite_eq_left hm]; omega
      · rw [ite_eq_right hm]; omega

/-- Tape-mutation complexity consequences derived from
`Rule30MutationHorizons.quadratic_mutation_runtime_upper_bound`
(`problem3_mutation_complexity_equivalences`): `Problem3Robust` holds iff no machine computes
`center` with `n^{o(1)}` tape mutations (`MutationStepsC`), while `Problem3` excludes any global
`O(sqrt(n + 1))` tape-mutation bound (`MutationStepsC^2 <= C * (n + 1)`) and `Problem3Verbal`
excludes any `o(sqrt n)` tape-mutation bound (`forall k, eventually k * MutationStepsC^2 <= n`). -/
theorem problem3_mutation_complexity_equivalences :
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (MutationStepsC M n (T n)) ^ k ≤ n) ∧
    (Problem3 -> ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat), Computes M center T ∧
      forall n : Nat, (MutationStepsC M n (T n)) * (MutationStepsC M n (T n)) ≤ C * (n + 1)) ∧
    (Problem3Verbal -> ¬ exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * ((MutationStepsC M n (T n)) * (MutationStepsC M n (T n))) ≤ n) := by
  have hcomp_halt : forall {M : Machine} {T : Nat -> Nat}, Computes M center T -> Computes M center (fun n => HaltStepsC M n (T n)) := by
    intro M T hM n; have h := hM n; rw [run_eq_runCfg] at h ⊢; exact (haltStepsCx_spec h).2.1
  have hlin_sq : forall (M : Machine) (n T : Nat) (ans : Bool), M.run n T = .inl ans ->
      HaltStepsC M n T ≤ (12 * ((M.q + 1) * (2 + 2 * (M.q + 2)) + 2)) *
        (MutationStepsC M n T * MutationStepsC M n T + (bitLen n + 1) * (bitLen n + 1) + 1) := by
    intro M n T ans hrun
    have hkit0 := quadratic_mutation_runtime_upper_bound M n T ans hrun
    dsimp only at hkit0
    have hbr := counter_bridges_to_chiral_and_mutations M n T
    rw [← hbr.2.2.1] at hkit0
    have hrm_bl : Rule30ReversalsAndMutations.bitLen n ≤ bitLen n + 1 :=
      rmBitLen_le_of_lt_pow (bitLen n) n (lt_two_pow_bitLen n)
    have hh_eq := hbr.2.2.2 ans hrun
    let K := MutationStepsC M n T; let B := bitLen n + 1; let Z := K + B + 1
    let D := (M.q + 1) * (2 + 2 * (M.q + 2)) + 2
    have hkit : activeSteps T (M.init n) ≤ (K + 1) * ((M.q + 1) * (2 * B + 2 * (K + 1) * (M.q + 2)) + 1) := by
      have h1 : Rule30ReversalsAndMutations.bitLen n + 1 ≤ 2 * B := by dsimp only [B]; omega
      exact Nat.le_trans hkit0 (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)) 1))
    have hZ1 : 2 * B + 2 * (K + 1) * (M.q + 2) ≤ (2 + 2 * (M.q + 2)) * Z := by
      have h1 : 2 * B ≤ 2 * Z := Nat.mul_le_mul_left 2 (by dsimp only [Z]; omega)
      have h2 : (2 * (M.q + 2)) * (K + 1) ≤ (2 * (M.q + 2)) * Z := Nat.mul_le_mul_left _ (by dsimp only [Z]; omega)
      have hcomm : 2 * (K + 1) * (M.q + 2) = (2 * (M.q + 2)) * (K + 1) := by
        rw [Nat.mul_assoc 2 (K + 1) (M.q + 2), Nat.mul_comm (K + 1) (M.q + 2), ← Nat.mul_assoc]
      rw [hcomm, Nat.add_mul]; omega
    have hZ2 : (M.q + 1) * (2 * B + 2 * (K + 1) * (M.q + 2)) + 1 ≤ (D - 1) * Z := by
      have hm := Nat.mul_le_mul_left (M.q + 1) hZ1; rw [← Nat.mul_assoc] at hm
      have hdz : (D - 1) * Z = ((M.q + 1) * (2 + 2 * (M.q + 2))) * Z + Z := by
        have hd1 : D - 1 = (M.q + 1) * (2 + 2 * (M.q + 2)) + 1 := by dsimp only [D]; omega
        rw [hd1, Nat.add_mul, Nat.one_mul]
      have hz_pos : 1 ≤ Z := by dsimp only [Z]; omega
      rw [hdz]; omega
    have hZ3 : HaltStepsC M n T ≤ D * (Z * Z) := by
      have hact_le : activeSteps T (M.init n) ≤ (D - 1) * (Z * Z) := by
        calc activeSteps T (M.init n) ≤ (K + 1) * ((M.q + 1) * (2 * B + 2 * (K + 1) * (M.q + 2)) + 1) := hkit
          _ ≤ Z * ((D - 1) * Z) := Nat.mul_le_mul (by dsimp only [Z]; omega) hZ2
          _ = (D - 1) * (Z * Z) := by rw [← Nat.mul_assoc, Nat.mul_comm Z (D - 1), Nat.mul_assoc]
      have hz1 : 1 ≤ Z := by dsimp only [Z]; omega
      have hzz_pos : 1 ≤ Z * Z := by have := Nat.mul_le_mul hz1 hz1; omega
      have hd_split : D * (Z * Z) = (D - 1) * (Z * Z) + Z * Z := by
        have hd_pos : 1 ≤ D := by dsimp only [D]; omega
        calc D * (Z * Z) = (D - 1 + 1) * (Z * Z) := by rw [Nat.sub_add_cancel hd_pos]
          _ = (D - 1) * (Z * Z) + Z * Z := by rw [Nat.add_mul, Nat.one_mul]
      rw [hh_eq, hd_split]; omega
    have hZZ : Z * Z ≤ 12 * (K * K + B * B + 1) := sq_sum_three_le K B
    calc HaltStepsC M n T ≤ D * (Z * Z) := hZ3
      _ ≤ D * (12 * (K * K + B * B + 1)) := Nat.mul_le_mul_left D hZZ
      _ = (12 * D) * (K * K + B * B + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm D 12]
  have hbl_sq_o : forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * ((bitLen n + 1) * (bitLen n + 1)) ≤ n := by
    intro k; obtain ⟨N0, hN0⟩ := exists_bitLen_succ_pow_le 3
    refine ⟨max N0 (2 ^ k), fun n hn => ?_⟩
    have h2k : 2 ^ k ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hlt_b : k < bitLen n := by
      apply Classical.byContradiction; intro hnot
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show bitLen n ≤ k by omega)
      have := lt_two_pow_bitLen n; omega
    have hcb : (bitLen n + 1) ^ 3 ≤ n := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_comm ((bitLen n + 1) * (bitLen n + 1)) (bitLen n + 1)] at hcb
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : k ≤ bitLen n + 1)) hcb
  refine ⟨Iff.intro (fun hPR ⟨M, T, hM, hsub⟩ => ?_) (fun hno ⟨M, T, hM, hT⟩ => hno ⟨M, T, hM, fun k => let ⟨N, hN⟩ := hT k; ⟨N, fun n hn => Nat.le_trans (pow_mono_cx (mutationSteps_le_steps _ _) k) (hN n hn)⟩⟩),
          fun hP3 ⟨M, T, C, hM, hbd⟩ => ?_, fun hPV ⟨M, T, hM, ho⟩ => ?_⟩
  · let A := 12 * ((M.q + 1) * (2 + 2 * (M.q + 2)) + 2); let C0 := 2 * A
    let H := fun n => max (MutationStepsC M n (T n)) (bitLen n + 1)
    have hH_sub : forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (H n) ^ k ≤ n := by
      intro k; obtain ⟨N1, hN1⟩ := hsub k; obtain ⟨N2, hN2⟩ := exists_bitLen_succ_pow_le k
      refine ⟨max N1 N2, fun n hn => ?_⟩; dsimp only [H]
      by_cases hcmp : MutationStepsC M n (T n) ≤ bitLen n + 1
      · exact Nat.le_trans (pow_mono_cx (Nat.max_le.mpr ⟨hcmp, Nat.le_refl _⟩) k) (hN2 n (by omega))
      · exact Nat.le_trans (pow_mono_cx (Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩) k) (hN1 n (by omega))
    have hle : forall n : Nat, HaltStepsC M n (T n) ≤ C0 * (H n * H n + 1) := by
      intro n; have hb := hlin_sq M n (T n) (center n) (hM n)
      change HaltStepsC M n (T n) ≤ A * (MutationStepsC M n (T n) * MutationStepsC M n (T n) + (bitLen n + 1) * (bitLen n + 1) + 1) at hb
      have hm1 : MutationStepsC M n (T n) * MutationStepsC M n (T n) ≤ H n * H n := Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hm2 : (bitLen n + 1) * (bitLen n + 1) ≤ H n * H n := Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      calc HaltStepsC M n (T n) ≤ A * (2 * (H n * H n + 1)) := Nat.le_trans hb (Nat.mul_le_mul_left A (by omega))
        _ = C0 * (H n * H n + 1) := by dsimp only [C0]; rw [← Nat.mul_assoc, Nat.mul_comm A 2]
    exact hPR ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, subpoly_poly_closure_cx C0 hle hH_sub⟩
  · obtain ⟨N0, hN0⟩ := hbl_sq_o 1
    let Bmax := partialSum (fun m => (bitLen m + 1) * (bitLen m + 1)) N0 + 1
    let A := 12 * ((M.q + 1) * (2 + 2 * (M.q + 2)) + 2)
    refine hP3 ⟨M, A * (C + Bmax + 1), (hcomp_halt hM).mono (fun n => ?_)⟩
    have hb := hlin_sq M n (T n) (center n) (hM n); have h1 := hbd n
    change HaltStepsC M n (T n) ≤ A * (MutationStepsC M n (T n) * MutationStepsC M n (T n) + (bitLen n + 1) * (bitLen n + 1) + 1) at hb
    have hbl2 : (bitLen n + 1) * (bitLen n + 1) ≤ Bmax * (n + 1) := by
      by_cases hn : N0 ≤ n
      · have hle_n := hN0 n hn; rw [Nat.one_mul] at hle_n; have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ Bmax by dsimp only [Bmax]; omega); rw [Nat.one_mul] at this; omega
      · have hps := le_partialSum (fun m => (bitLen m + 1) * (bitLen m + 1)) (show n < N0 by omega)
        have := Nat.mul_le_mul_left Bmax (show 1 ≤ n + 1 by omega); rw [Nat.mul_one] at this; omega
    have hsum : MutationStepsC M n (T n) * MutationStepsC M n (T n) + (bitLen n + 1) * (bitLen n + 1) + 1 ≤ (C + Bmax + 1) * (n + 1) := by
      have hrhs : (C + Bmax + 1) * (n + 1) = C * (n + 1) + Bmax * (n + 1) + (n + 1) := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [hrhs]; omega
    calc HaltStepsC M n (T n) ≤ A * (MutationStepsC M n (T n) * MutationStepsC M n (T n) + (bitLen n + 1) * (bitLen n + 1) + 1) := hb
      _ ≤ A * ((C + Bmax + 1) * (n + 1)) := Nat.mul_le_mul_left A hsum
      _ = (A * (C + Bmax + 1)) * (n + 1) := (Nat.mul_assoc _ _ _).symm
  · let A := 12 * ((M.q + 1) * (2 + 2 * (M.q + 2)) + 2)
    refine hPV ⟨M, fun n => HaltStepsC M n (T n), hcomp_halt hM, fun k => ?_⟩
    obtain ⟨N1, hN1⟩ := ho (3 * (k * A + 1))
    obtain ⟨N2, hN2⟩ := hbl_sq_o (3 * (k * A + 1))
    refine ⟨max (max N1 N2) (3 * (k * A) + 1), fun n hn => ?_⟩; dsimp only
    have hb := hlin_sq M n (T n) (center n) (hM n)
    change HaltStepsC M n (T n) ≤ A * (MutationStepsC M n (T n) * MutationStepsC M n (T n) + (bitLen n + 1) * (bitLen n + 1) + 1) at hb
    have h1 := hN1 n (by omega); have h2 := hN2 n (by omega)
    have hk_hb := Nat.mul_le_mul_left k hb; rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hk_hb
    have hp1 : 3 * ((k * A) * (MutationStepsC M n (T n) * MutationStepsC M n (T n))) ≤ n := by
      have hm := Nat.mul_le_mul_right (MutationStepsC M n (T n) * MutationStepsC M n (T n)) (show 3 * (k * A) ≤ 3 * (k * A + 1) by omega)
      rw [Nat.mul_assoc] at hm; omega
    have hp2 : 3 * ((k * A) * ((bitLen n + 1) * (bitLen n + 1))) ≤ n := by
      have hm := Nat.mul_le_mul_right ((bitLen n + 1) * (bitLen n + 1)) (show 3 * (k * A) ≤ 3 * (k * A + 1) by omega)
      rw [Nat.mul_assoc] at hm; omega
    omega

end Ruliology.CellularAutomata.Rule30CrossingAndChiralEquivalences
