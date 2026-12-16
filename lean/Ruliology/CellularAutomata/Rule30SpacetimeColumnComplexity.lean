module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30TuringReductions
public import Ruliology.CellularAutomata.Rule30WhiteSeed

/-!
# Eastward column and bond complexity propagation, western column reduction, and constant-time light-cone diagonals under Rule 30 Problem 3

Formalizes 2D spacetime complexity reductions across vertical columns, horizontal spatial bonds,
and light-cone diagonals of single-seed Rule 30 on `Rule30Problem3.Machine` over
`Rule30Problem3Bounds`, `Rule30Diagonals`, `Rule30WhiteSeed`, and `Rule30TuringReductions`
with zero embedded finite tables:

## Headlines

1. `eastward_column_complexity_propagation`: uses Rule 30 westward inversion
   `cell n (p - 1) = xor (cell (n + 1) p) (cell n p || cell n (p + 1))` together with
   `succMachine` and `pairOpMachine` to prove for every column `p : Int` that `HardLinear`,
   `HardSublinear`, and `HardRobust` pass eastward from `fun n => cell n p` to
   `fun n => cell n (p + 1)` or `fun n => cell n (p + 2)`, and inductively from `Problem3`,
   `Problem3Verbal`, and `Problem3Robust` at `center` that every adjacent eastern column
   pair `{k, k + 1}` (`k : Nat`) contains a hard column (`exists j, k <= j /\ j <= k + 1`).
2. `eastward_column_and_bond_complexity_transfer`: proves for every spatial site `p : Int`
   that `HardLinear`, `HardSublinear`, and `HardRobust` pass from `fun n => cell n p` to
   `fun n => cell n (p + 1)` or the OR-bond `fun n => cell n (p + 1) || cell n (p + 2)`,
   and to `fun n => cell n (p + 1)` or the XOR-bond `fun n => xor (cell n p) (cell n (p + 1))`.
3. `western_column_complexity_reduction`: proves for every `k : Nat` that `HardLinear`,
   `HardSublinear`, and `HardRobust` on `fun n => cell n (-(k : Int))` imply the
   corresponding hardness of `center` or `fun n => cellW n 0` (where `cellW (t + 1) 0`
   is column `-1` at step `t`).
4. `lightcone_diagonals_constant_time_and_vertical_separation`: combines `R_periodic`,
   `D_periodic`, `dyadicMachine`, and `lsbPeriodicMachine` to prove that every right
   diagonal `R j` is computed in exact constant time `j + 1` steps and every left diagonal
   `D j` in `<= bitLen n + 1` steps (so neither `R j` nor `D j` is `HardLinear`,
   `HardSublinear`, or `HardRobust`), whereas `Problem3Robust` implies `HardRobust` on at
   least one column in every adjacent eastern pair `{k, k + 1}`.

## How the proofs work

- **Westward Rule 30 inversion & moving-window induction.** Since `rule a b c = xor a (b || c)`
  satisfies `a = xor (rule a b c) (b || c)`, fast machines for columns `p + 1` and `p + 2`
  compile via `succMachine` and `pairOpMachine` into a fast machine for column `p`. Sliding
  the two-column window `{k, k + 1}` eastward pushes `j = k` into `{k + 1, k + 2}` while
  keeping `j = k + 1` directly inside `{k + 1, k + 2}`.
- **Western column induction.** Iterating the eastward step from `p = -(r + 2)` to
  `-(r + 1)` and `-r` reduces every western column `-(k : Int)` (`k : Nat`) to the central
  two-column spine `{0, -1}`, identified with `center` and `fun n => cellW n 0` via `cellW_succ`.
- **Exact dyadic period of light-cone diagonals.** `Rule30Diagonals.R_periodic` gives
  `R j (t + 2^j) = R j t` from `t = 0`, so `dyadicMachine (R j) j` halts in `j + 1` steps,
  while `D_periodic` and `lsbPeriodicMachine` compute `D j` in `<= bitLen n + 1` steps.

## Relation to the kit and scope

- Extends `Rule30TuringReductions` (single-sequence shift and `blackCountParity` reductions)
  to 2D spatial column-to-column and column-to-bond complexity transfers across `cell n p`.
- Extends `Rule30Diagonals` and `Rule30Problem3Bounds` (`dyadicMachine`,
  `lsbPeriodicMachine`) by proving `(j + 1)`-step computability of every right diagonal `R j`
  and `(bitLen n + 1)`-step computability of every left diagonal `D j`.
- All theorems hold unconditionally for all `p : Int` and `j, k : Nat`; `Problem1` and
  `Problem3` for `Rule30Prize.center` remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SpacetimeColumnComplexity
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds
open Ruliology.CellularAutomata.Rule30TuringReductions
open Ruliology.CellularAutomata.Rule30WhiteSeed

/-! ### 1. Rule 30 Westward Inversion and Complexity Closure Under Binary Gates -/

private theorem rule30_west_inversion (t : Nat) (p : Int) :
    cell t (p - 1) = xor (cell (t + 1) p) (cell t p || cell t (p + 1)) := by
  change cell t (p - 1) = xor (xor (cell t (p - 1)) (cell t p || cell t (p + 1))) (cell t p || cell t (p + 1))
  cases cell t (p - 1) <;> cases (cell t p || cell t (p + 1)) <;> rfl

private theorem bitLen_le_self_sc (n : Nat) : Rule30Problem3Bounds.bitLen n ≤ n := by
  cases n with
  | zero => decide
  | succ m =>
    have h1 : Rule30Problem3Bounds.bitLen (m + 1) = (m + 1).log2 + 1 := by
      rw [Rule30Problem3Bounds.bitLen.eq_1, ite_eq_right (by omega)]
    have h2 : 2 ^ (m + 1).log2 ≤ m + 1 := Nat.log2_self_le (by omega)
    have hlt : (m + 1).log2 < 2 ^ (m + 1).log2 := by
      induction (m + 1).log2 with
      | zero => decide
      | succ k _ihk => have := self_le_two_pow k; rw [Nat.pow_succ]; omega
    omega

private theorem pow_mono_left_sc {a b : Nat} (hab : a ≤ b) : forall k : Nat, a ^ k ≤ b ^ k
  | 0 => by simp
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_mono_left_sc hab k) hab

private theorem bitLen_n_o1_sc (A B k : Nat) : exists N : Nat, forall n : Nat, N ≤ n -> (A * Rule30Problem3Bounds.bitLen n + B) ^ k ≤ n := by
  let M := A + B + 1
  obtain ⟨N₀, hN₀⟩ := exists_bitLen_succ_pow_le ((M + 1) * k)
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have h1 : N₀ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have h2 : 2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hbl2 : 2 ≤ Rule30Problem3Bounds.bitLen n + 1 := by
    rw [Rule30Problem3Bounds.bitLen.eq_1, ite_eq_right (by omega)]; omega
  have hlin : A * Rule30Problem3Bounds.bitLen n + B ≤ M * (Rule30Problem3Bounds.bitLen n + 1) := by
    have hA : A * Rule30Problem3Bounds.bitLen n ≤ M * Rule30Problem3Bounds.bitLen n := Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
    have hB : B ≤ M * 1 := by dsimp only [M]; omega
    rw [Nat.mul_add]; omega
  have hM_le : M ≤ (Rule30Problem3Bounds.bitLen n + 1) ^ M :=
    Nat.le_trans (self_le_two_pow M) (pow_mono_left_sc hbl2 M)
  have hprod : M * (Rule30Problem3Bounds.bitLen n + 1) ≤ (Rule30Problem3Bounds.bitLen n + 1) ^ (M + 1) := by
    have hm := Nat.mul_le_mul_right (Rule30Problem3Bounds.bitLen n + 1) hM_le
    rwa [← Nat.pow_succ] at hm
  have hpow1 := pow_mono_left_sc (Nat.le_trans hlin hprod) k
  rw [← Nat.pow_mul] at hpow1
  exact Nat.le_trans hpow1 (hN₀ n h1)

private theorem combine_pair_hard (op : Bool -> Bool -> Bool) (f₁ f₂ : Nat -> Bool) :
    (HardLinear (fun n => op (f₁ n) (f₂ n)) -> HardLinear f₁ ∨ HardLinear f₂) ∧
    (HardSublinear (fun n => op (f₁ n) (f₂ n)) -> HardSublinear f₁ ∨ HardSublinear f₂) ∧
    (HardRobust (fun n => op (f₁ n) (f₂ n)) -> HardRobust f₁ ∨ HardRobust f₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhard; apply Classical.byContradiction; intro hnot
    have he1 : exists M₁ C₁, Computes M₁ f₁ fun n => C₁ * (n + 1) := Classical.byContradiction fun h => hnot (Or.inl h)
    have he2 : exists M₂ C₂, Computes M₂ f₂ fun n => C₂ * (n + 1) := Classical.byContradiction fun h => hnot (Or.inr h)
    obtain ⟨M₁, C₁, h₁⟩ := he1; obtain ⟨M₂, C₂, h₂⟩ := he2
    have hc := (computes_pairOpMachine op h₁ h₂).mono fun n => by
      show 6 * (C₁ * (n + 1)) + C₂ * (n + 1) + 6 ≤ (6 * C₁ + C₂ + 6) * (n + 1)
      have h6 : 6 ≤ 6 * (n + 1) := Nat.mul_le_mul_left 6 (show 1 ≤ n + 1 by omega)
      have ha : 6 * (C₁ * (n + 1)) = (6 * C₁) * (n + 1) := (Nat.mul_assoc 6 C₁ (n + 1)).symm
      rw [Nat.add_mul, Nat.add_mul, ha]; omega
    exact hhard ⟨pairOpMachine op M₁ M₂, 6 * C₁ + C₂ + 6, hc⟩
  · intro hhard; apply Classical.byContradiction; intro hnot
    have he1 : exists M₁ T₁, Computes M₁ f₁ T₁ ∧ forall k, exists N, forall n, N ≤ n -> k * T₁ n ≤ n :=
      Classical.byContradiction fun h => hnot (Or.inl h)
    have he2 : exists M₂ T₂, Computes M₂ f₂ T₂ ∧ forall k, exists N, forall n, N ≤ n -> k * T₂ n ≤ n :=
      Classical.byContradiction fun h => hnot (Or.inr h)
    obtain ⟨M₁, T₁, h₁, ho₁⟩ := he1; obtain ⟨M₂, T₂, h₂, ho₂⟩ := he2
    refine hhard ⟨pairOpMachine op M₁ M₂, fun n => 6 * T₁ n + T₂ n + 6, computes_pairOpMachine op h₁ h₂, fun k => ?_⟩
    obtain ⟨N₁, hN₁⟩ := ho₁ (36 * (k + 1))
    obtain ⟨N₂, hN₂⟩ := ho₂ (6 * (k + 1))
    refine ⟨max (max N₁ N₂) (36 * (k + 1)), fun n hn => ?_⟩
    have h1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h3 : 36 * (k + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hm1 : (2 * (k + 1)) * (6 * T₁ n) = (12 * (k + 1)) * T₁ n := by
      rw [← Nat.mul_assoc]; congr 1; omega
    have h6 : (2 * (k + 1)) * 6 = 12 * (k + 1) := by omega
    have hk_le : k * (6 * T₁ n + T₂ n + 6) ≤ (2 * (k + 1)) * (6 * T₁ n + T₂ n + 6) :=
      Nat.mul_le_mul_right _ (show k ≤ 2 * (k + 1) by omega)
    have hexp : (2 * (k + 1)) * (6 * T₁ n + T₂ n + 6) = (12 * (k + 1)) * T₁ n + (2 * (k + 1)) * T₂ n + 12 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_add, hm1, h6]
    have hs1 : 3 * ((12 * (k + 1)) * T₁ n) = (36 * (k + 1)) * T₁ n := by rw [← Nat.mul_assoc]; congr 1; omega
    have hs2 : 3 * ((2 * (k + 1)) * T₂ n) = (6 * (k + 1)) * T₂ n := by rw [← Nat.mul_assoc]; congr 1; omega
    have hsum : (12 * (k + 1)) * T₁ n + (2 * (k + 1)) * T₂ n + 12 * (k + 1) ≤ n := by omega
    dsimp only; rw [hexp] at hk_le; exact Nat.le_trans hk_le hsum
  · intro hhard; apply Classical.byContradiction; intro hnot
    have he1 : exists M₁ T₁, Computes M₁ f₁ T₁ ∧ forall k, exists N, forall n, N ≤ n -> T₁ n ^ k ≤ n :=
      Classical.byContradiction fun h => hnot (Or.inl h)
    have he2 : exists M₂ T₂, Computes M₂ f₂ T₂ ∧ forall k, exists N, forall n, N ≤ n -> T₂ n ^ k ≤ n :=
      Classical.byContradiction fun h => hnot (Or.inr h)
    obtain ⟨M₁, T₁, h₁, ho₁⟩ := he1; obtain ⟨M₂, T₂, h₂, ho₂⟩ := he2
    refine hhard ⟨pairOpMachine op M₁ M₂, fun n => 6 * T₁ n + T₂ n + 6, computes_pairOpMachine op h₁ h₂, fun k => ?_⟩
    obtain ⟨N₁, hN₁⟩ := ho₁ (k + 1)
    obtain ⟨N₂, hN₂⟩ := ho₂ (k + 1)
    refine ⟨max (max N₁ N₂) ((13 ^ k) ^ (k + 1) + 2), fun n hn => ?_⟩
    have h1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left _ _)) hn)
    have h3 : (13 ^ k) ^ (k + 1) + 2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    let m := max (max (T₁ n) (T₂ n)) 1
    have hbase : 6 * T₁ n + T₂ n + 6 ≤ 13 * m := by
      have hm1 : T₁ n ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hm2 : T₂ n ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hm3 : 1 ≤ m := Nat.le_max_right _ _
      omega
    have hmk : m ^ (k + 1) ≤ n := by
      rcases Nat.le_total (T₁ n) (T₂ n) with h12 | h21
      · have hmax1 : max (T₁ n) (T₂ n) = T₂ n := Nat.max_eq_right h12
        rcases Nat.le_total (T₂ n) 1 with h20 | h2g
        · have hm1 : m = 1 := by dsimp only [m]; rw [hmax1]; exact Nat.max_eq_right h20
          rw [hm1, Nat.one_pow]; omega
        · have hm2 : m = T₂ n := by dsimp only [m]; rw [hmax1]; exact Nat.max_eq_left h2g
          rw [hm2]; exact h2
      · have hmax1 : max (T₁ n) (T₂ n) = T₁ n := Nat.max_eq_left h21
        rcases Nat.le_total (T₁ n) 1 with h10 | h1g
        · have hm1 : m = 1 := by dsimp only [m]; rw [hmax1]; exact Nat.max_eq_right h10
          rw [hm1, Nat.one_pow]; omega
        · have hm1 : m = T₁ n := by dsimp only [m]; rw [hmax1]; exact Nat.max_eq_left h1g
          rw [hm1]; exact h1
    have hpow_k : (6 * T₁ n + T₂ n + 6) ^ k ≤ (13 * m) ^ k := pow_mono_left_sc hbase k
    rw [Nat.mul_pow] at hpow_k
    have hm_pow : m ^ (k + 1) = m * m ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only
    rcases Nat.le_total (13 ^ k) m with h13m | hm13
    · have hprod : 13 ^ k * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ h13m
      omega
    · have hprod : 13 ^ k * m ^ k ≤ 13 ^ k * (13 ^ k) ^ k := Nat.mul_le_mul_left _ (pow_mono_left_sc hm13 k)
      have h13pow : (13 ^ k) ^ (k + 1) = 13 ^ k * (13 ^ k) ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-! ### 2. Eastward Column Complexity Propagation Across `Z` (Headline 1) -/

private theorem col_step_eastward_hard (p : Int) :
    (HardLinear (fun n => cell n p) ->
      HardLinear (fun n => cell n (p + 1)) ∨ HardLinear (fun n => cell n (p + 2))) ∧
    (HardSublinear (fun n => cell n p) ->
      HardSublinear (fun n => cell n (p + 1)) ∨ HardSublinear (fun n => cell n (p + 2))) ∧
    (HardRobust (fun n => cell n p) ->
      HardRobust (fun n => cell n (p + 1)) ∨ HardRobust (fun n => cell n (p + 2))) := by
  have hrel : (fun n : Nat => cell n p) =
      (fun n : Nat => xor (cell (n + 1) (p + 1))
        (cell n (p + 1) || cell n (p + 2))) := by
    funext n
    have hp0 : (p + 1) - 1 = p := by omega
    have hp2 : (p + 1) + 1 = p + 2 := by omega
    have hinv := rule30_west_inversion n (p + 1)
    rwa [hp0, hp2] at hinv
  obtain ⟨c1, c2, c3⟩ := combine_pair_hard xor
    (fun n => cell (n + 1) (p + 1))
    (fun n => cell n (p + 1) || cell n (p + 2))
  obtain ⟨d1, d2, d3⟩ := combine_pair_hard (fun a b => a || b)
    (fun n => cell n (p + 1))
    (fun n => cell n (p + 2))
  obtain ⟨s1, s2, s3⟩ := (hard_shift_and_eventually_eq_iff.1 (fun n => cell n (p + 1)) 1)
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [hrel] at hp; rcases c1 hp with hsh | hor
    · exact Or.inl (s1.1 hsh)
    · exact d1 hor
  · rw [hrel] at hp; rcases c2 hp with hsh | hor
    · exact Or.inl (s2.1 hsh)
    · exact d2 hor
  · rw [hrel] at hp; rcases c3 hp with hsh | hor
    · exact Or.inl (s3.1 hsh)
    · exact d3 hor

/-- Eastward column complexity propagation: for every column index `p : Int`, `HardLinear`,
`HardSublinear`, and `HardRobust` pass eastward from column `p` to `fun n => cell n (p + 1)`
or `fun n => cell n (p + 2)`, and inductively from `Problem3`, `Problem3Verbal`, and
`Problem3Robust` at `center` to every adjacent eastern column pair `{k, k + 1}` (`k : Nat`)
(`eastward_column_complexity_propagation`). -/
theorem eastward_column_complexity_propagation :
    (forall p : Int,
      (HardLinear (fun n => cell n p) ->
        HardLinear (fun n => cell n (p + 1)) ∨ HardLinear (fun n => cell n (p + 2))) ∧
      (HardSublinear (fun n => cell n p) ->
        HardSublinear (fun n => cell n (p + 1)) ∨ HardSublinear (fun n => cell n (p + 2))) ∧
      (HardRobust (fun n => cell n p) ->
        HardRobust (fun n => cell n (p + 1)) ∨ HardRobust (fun n => cell n (p + 2)))) ∧
    (forall k : Nat,
      (Problem3 -> exists j : Nat, k ≤ j ∧ j ≤ k + 1 ∧ HardLinear (fun n => cell n (j : Int))) ∧
      (Problem3Verbal -> exists j : Nat, k ≤ j ∧ j ≤ k + 1 ∧ HardSublinear (fun n => cell n (j : Int))) ∧
      (Problem3Robust -> exists j : Nat, k ≤ j ∧ j ≤ k + 1 ∧ HardRobust (fun n => cell n (j : Int)))) := by
  refine ⟨col_step_eastward_hard, fun k => ?_⟩
  induction k with
  | zero =>
    refine ⟨fun hP3 => ⟨0, Nat.le_refl 0, Nat.zero_le 1, hP3⟩,
            fun hP3V => ⟨0, Nat.le_refl 0, Nat.zero_le 1, fun ⟨M, T, hM, ho⟩ => hP3V ⟨M, T, hM, ho⟩⟩,
            fun hP3R => ⟨0, Nat.le_refl 0, Nat.zero_le 1, hP3R⟩⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hcast1 : (fun n => cell n ((k : Int) + 1)) = (fun n => cell n ((k + 1 : Nat) : Int)) :=
      funext fun n => congrArg (cell n) (by omega)
    have hcast2 : (fun n => cell n ((k : Int) + 2)) = (fun n => cell n ((k + 2 : Nat) : Int)) :=
      funext fun n => congrArg (cell n) (by omega)
    refine ⟨fun hP3 => ?_, fun hP3V => ?_, fun hP3R => ?_⟩
    · obtain ⟨j, hkj, hjk1, hhj⟩ := ih1 hP3
      by_cases hjeq : j = k
      · rw [hjeq] at hhj
        rcases (col_step_eastward_hard (k : Int)).1 hhj with h1 | h2
        · rw [hcast1] at h1; exact ⟨k + 1, by omega, by omega, h1⟩
        · rw [hcast2] at h2; exact ⟨k + 2, by omega, by omega, h2⟩
      · exact ⟨j, by omega, by omega, hhj⟩
    · obtain ⟨j, hkj, hjk1, hhj⟩ := ih2 hP3V
      by_cases hjeq : j = k
      · rw [hjeq] at hhj
        rcases (col_step_eastward_hard (k : Int)).2.1 hhj with h1 | h2
        · rw [hcast1] at h1; exact ⟨k + 1, by omega, by omega, h1⟩
        · rw [hcast2] at h2; exact ⟨k + 2, by omega, by omega, h2⟩
      · exact ⟨j, by omega, by omega, hhj⟩
    · obtain ⟨j, hkj, hjk1, hhj⟩ := ih3 hP3R
      by_cases hjeq : j = k
      · rw [hjeq] at hhj
        rcases (col_step_eastward_hard (k : Int)).2.2 hhj with h1 | h2
        · rw [hcast1] at h1; exact ⟨k + 1, by omega, by omega, h1⟩
        · rw [hcast2] at h2; exact ⟨k + 2, by omega, by omega, h2⟩
      · exact ⟨j, by omega, by omega, hhj⟩

/-! ### 3. Eastward Column-and-Bond Complexity Transfer Across `Z` (Headline 2) -/

/-- Eastward column-and-bond complexity transfer: for every spatial site `p : Int`, `HardLinear`,
`HardSublinear`, and `HardRobust` pass from column `p` to `fun n => cell n (p + 1)` or the
adjacent OR-bond `fun n => cell n (p + 1) || cell n (p + 2)`, and to `fun n => cell n (p + 1)`
or the spatial XOR-bond `fun n => xor (cell n p) (cell n (p + 1))`
(`eastward_column_and_bond_complexity_transfer`). -/
theorem eastward_column_and_bond_complexity_transfer (p : Int) :
    ((HardLinear (fun n => cell n p) ->
        HardLinear (fun n => cell n (p + 1)) ∨
        HardLinear (fun n => cell n (p + 1) || cell n (p + 2))) ∧
     (HardSublinear (fun n => cell n p) ->
        HardSublinear (fun n => cell n (p + 1)) ∨
        HardSublinear (fun n => cell n (p + 1) || cell n (p + 2))) ∧
     (HardRobust (fun n => cell n p) ->
        HardRobust (fun n => cell n (p + 1)) ∨
        HardRobust (fun n => cell n (p + 1) || cell n (p + 2)))) ∧
    ((HardLinear (fun n => cell n p) ->
        HardLinear (fun n => cell n (p + 1)) ∨
        HardLinear (fun n => xor (cell n p) (cell n (p + 1)))) ∧
     (HardSublinear (fun n => cell n p) ->
        HardSublinear (fun n => cell n (p + 1)) ∨
        HardSublinear (fun n => xor (cell n p) (cell n (p + 1)))) ∧
     (HardRobust (fun n => cell n p) ->
        HardRobust (fun n => cell n (p + 1)) ∨
        HardRobust (fun n => xor (cell n p) (cell n (p + 1))))) := by
  have hrel : (fun n : Nat => cell n p) =
      (fun n : Nat => xor (cell (n + 1) (p + 1))
        (cell n (p + 1) || cell n (p + 2))) := by
    funext n
    have hp0 : (p + 1) - 1 = p := by omega
    have hp2 : (p + 1) + 1 = p + 2 := by omega
    have hinv := rule30_west_inversion n (p + 1)
    rwa [hp0, hp2] at hinv
  have hxor : (fun n : Nat => cell n p) =
      (fun n : Nat => xor (cell n (p + 1)) (xor (cell n p) (cell n (p + 1)))) := by
    funext n
    cases cell n p <;> cases cell n (p + 1) <;> rfl
  obtain ⟨c1, c2, c3⟩ := combine_pair_hard xor
    (fun n => cell (n + 1) (p + 1))
    (fun n => cell n (p + 1) || cell n (p + 2))
  obtain ⟨s1, s2, s3⟩ := (hard_shift_and_eventually_eq_iff.1 (fun n => cell n (p + 1)) 1)
  obtain ⟨x1, x2, x3⟩ := combine_pair_hard xor
    (fun n => cell n (p + 1))
    (fun n => xor (cell n p) (cell n (p + 1)))
  refine ⟨⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩,
          ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩⟩
  · rw [hrel] at hp; rcases c1 hp with hsh | hor
    · exact Or.inl (s1.1 hsh)
    · exact Or.inr hor
  · rw [hrel] at hp; rcases c2 hp with hsh | hor
    · exact Or.inl (s2.1 hsh)
    · exact Or.inr hor
  · rw [hrel] at hp; rcases c3 hp with hsh | hor
    · exact Or.inl (s3.1 hsh)
    · exact Or.inr hor
  · rw [hxor] at hp; exact x1 hp
  · rw [hxor] at hp; exact x2 hp
  · rw [hxor] at hp; exact x3 hp

/-! ### 4. Western Column Complexity Reduction to `(center, cellW · 0)` (Headline 3) -/

/-- Western column complexity reduction: for every `k : Nat`, `HardLinear`, `HardSublinear`,
and `HardRobust` on `fun n => cell n (-(k : Int))` imply the corresponding hardness of
`center` or `fun n => cellW n 0` (`western_column_complexity_reduction`). -/
theorem western_column_complexity_reduction (k : Nat) :
    (HardLinear (fun n => cell n (-(k : Int))) ->
      HardLinear center ∨ HardLinear (fun n => cellW n 0)) ∧
    (HardSublinear (fun n => cell n (-(k : Int))) ->
      HardSublinear center ∨ HardSublinear (fun n => cellW n 0)) ∧
    (HardRobust (fun n => cell n (-(k : Int))) ->
      HardRobust center ∨ HardRobust (fun n => cellW n 0)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      have hc0 : (fun n : Nat => cell n (-((0 : Nat) : Int))) = center := by
        funext n; change cell n (-((0 : Nat) : Int)) = cell n 0
        exact congrArg (cell n) (by omega)
      rw [hc0]; exact ⟨Or.inl, Or.inl, Or.inl⟩
    | succ m =>
      cases m with
      | zero =>
        have hW_sh : (fun t : Nat => cellW (t + 1) 0) =
            (fun t : Nat => cell t (-((1 : Nat) : Int))) := by
          funext t
          have h1 : (-((1 : Nat) : Int)) = -1 := by omega
          rw [h1]; exact cellW_succ t 0
        obtain ⟨w1, w2, w3⟩ := hard_shift_and_eventually_eq_iff.1 (fun t => cellW t 0) 1
        rw [hW_sh] at w1 w2 w3
        exact ⟨fun h => Or.inr (w1.1 h), fun h => Or.inr (w2.1 h), fun h => Or.inr (w3.1 h)⟩
      | succ r =>
        obtain ⟨e1, e2, e3⟩ := col_step_eastward_hard (-((r + 2 : Nat) : Int))
        have hp1 : (fun n => cell n ((-((r + 2 : Nat) : Int)) + 1)) = (fun n => cell n (-((r + 1 : Nat) : Int))) :=
          funext fun n => congrArg (cell n) (by omega)
        have hp2 : (fun n => cell n ((-((r + 2 : Nat) : Int)) + 2)) = (fun n => cell n (-((r : Nat) : Int))) :=
          funext fun n => congrArg (cell n) (by omega)
        rw [hp1, hp2] at e1 e2 e3
        obtain ⟨ih1_a, ih1_b, ih1_c⟩ := ih (r + 1) (by omega)
        obtain ⟨ih0_a, ih0_b, ih0_c⟩ := ih r (by omega)
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rcases e1 h with h1 | h0
          · exact ih1_a h1
          · exact ih0_a h0
        · rcases e2 h with h1 | h0
          · exact ih1_b h1
          · exact ih0_b h0
        · rcases e3 h with h1 | h0
          · exact ih1_c h1
          · exact ih0_c h0

/-! ### 5. Constant-Time Right Diagonals, Logarithmic Left Diagonals, and Vertical Separation (Headline 4) -/

/-- Constant-time right light-cone diagonals (`j + 1` steps via `dyadicMachine`), logarithmic
left light-cone diagonals (`<= bitLen n + 1` steps via `lsbPeriodicMachine`), and separation
from adjacent eastern vertical column pairs `{k, k + 1}` under `Problem3Robust`
(`lightcone_diagonals_constant_time_and_vertical_separation`). -/
theorem lightcone_diagonals_constant_time_and_vertical_separation :
    (forall j : Nat, Computes (dyadicMachine (R j) j) (R j) (fun _ => j + 1)) ∧
    (forall j : Nat, exists M : Machine, Computes M (D j) (fun n => Rule30Problem3Bounds.bitLen n + 1)) ∧
    (forall j : Nat, ¬ HardLinear (R j) ∧ ¬ HardSublinear (R j) ∧ ¬ HardRobust (R j) ∧
      ¬ HardLinear (D j) ∧ ¬ HardSublinear (D j) ∧ ¬ HardRobust (D j)) ∧
    (Problem3Robust -> forall k : Nat, exists p : Nat, k ≤ p ∧ p ≤ k + 1 ∧ HardRobust (fun n => cell n (p : Int))) := by
  have hR_comp : forall j : Nat, Computes (dyadicMachine (R j) j) (R j) (fun _ => j + 1) := by
    intro j; exact computes_dyadicMachine (fun t _ => R_periodic j t)
  have hD_comp : forall j : Nat, exists M : Machine, Computes M (D j) (fun n => Rule30Problem3Bounds.bitLen n + 1) := by
    intro j; obtain ⟨T₀, hT₀⟩ := D_periodic j
    exact ⟨lsbPeriodicMachine (D j) T₀ (2 ^ j), computes_lsbPeriodicMachine (Nat.two_pow_pos j) hT₀⟩
  have hnot_hard : forall j : Nat, ¬ HardLinear (R j) ∧ ¬ HardSublinear (R j) ∧ ¬ HardRobust (R j) ∧
      ¬ HardLinear (D j) ∧ ¬ HardSublinear (D j) ∧ ¬ HardRobust (D j) := by
    intro j
    obtain ⟨MD, hMD⟩ := hD_comp j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hR; exact hR ⟨dyadicMachine (R j) j, j + 1, (hR_comp j).mono fun n => by
        have h1 : 1 ≤ n + 1 := by omega
        have hm := Nat.mul_le_mul_left (j + 1) h1; omega⟩
    · intro hR; exact hR ⟨dyadicMachine (R j) j, fun _ => j + 1, hR_comp j, fun k => ⟨k * (j + 1), fun _ hn => hn⟩⟩
    · intro hR; exact hR ⟨dyadicMachine (R j) j, fun _ => j + 1, hR_comp j, fun k => ⟨(j + 1) ^ k, fun _ hn => hn⟩⟩
    · intro hD; exact hD ⟨MD, 1, hMD.mono fun n => by
        have hbl := bitLen_le_self_sc n; omega⟩
    · intro hD; exact hD ⟨MD, fun n => Rule30Problem3Bounds.bitLen n + 1, hMD, fun k => by
        obtain ⟨N', hN'⟩ := bitLen_n_o1_sc k k 1
        refine ⟨N', fun n hn => ?_⟩
        have h1 := hN' n hn; simp only [Nat.pow_one] at h1; omega⟩
    · intro hD; exact hD ⟨MD, fun n => Rule30Problem3Bounds.bitLen n + 1, hMD, fun k => by
        obtain ⟨N, hN⟩ := bitLen_n_o1_sc 1 1 k
        exact ⟨N, fun n hn => by simpa [Nat.one_mul] using hN n hn⟩⟩
  exact ⟨hR_comp, hD_comp, hnot_hard, fun hP3R k => (eastward_column_complexity_propagation.2 k).2.2 hP3R⟩

end Ruliology.CellularAutomata.Rule30SpacetimeColumnComplexity
