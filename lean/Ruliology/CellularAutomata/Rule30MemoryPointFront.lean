module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LeftReset
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30ErrorEdge
public import Ruliology.CellularAutomata.Rule30WhiteSpacing
public import Ruliology.CellularAutomata.Rule30BoundaryFront

/-!
Author: Jamie McGhee

# Memory-Point Front Lemma for Standard Single-Seed Rule 30

Formalisation of the memory-point lemma of rule30-white-gap-exclusions (Proposition 4.4):
the moving settling/error front never sits on a memory point, and every memory point
satisfies `settleTime j ≤ max (settleTime (j - 1)) (settleTime (j - 2))`.
The second statement implies the first; the converse fails for general sequences
(for example `s = (5, 0, 0, 3)` at `j = 3`), and no Rule 30 separation is known for `j ≤ 1400`.

Model: standard single-seed infinite Rule 30 (`Rule30Diagonals.D`).
A *memory point* is a diagonal `j ≥ 2` such that diagonal `j - 1` is eventually white
(`EvWhite (D (j - 1))`). In Rowland's 1-indexed column convention, column `m` is
diagonal `j = m - 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Ruliology.CellularAutomata
namespace Rule30MemoryPointFront

open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30LeftReset
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
open Ruliology.CellularAutomata.Rule30ErrorEdge
open Ruliology.CellularAutomata.Rule30WhiteSpacing
open Rule30BoundaryFront


/-! ## Definitions and basic equivalences -/

/-- A diagonal `j` is a (broad) memory point if `2 ≤ j` and diagonal `j - 1` is
eventually white. In Rowland's convention, column `m` corresponds to `j = m - 1`. -/
def IsMemoryPoint (j : Nat) : Prop :=
  2 ≤ j ∧ EvWhite (D (j - 1))

/-- Diagonal `k` is eventually white iff its periodic crystal is identically `false`. -/
theorem evWhite_iff_crystal_false (k : Nat) :
    EvWhite (D k) ↔ ∀ t : Nat, crystal k t = false := by
  constructor
  · rintro ⟨T, hT⟩ t
    have hp : 0 < leastEvPeriod k := leastEvPeriod_pos k
    let N := max (settleTime k) T
    have hge_s : settleTime k ≤ t + N * leastEvPeriod k := by
      have h1 : N ≤ N * leastEvPeriod k := Nat.le_mul_of_pos_right N hp
      omega
    have hge_T : T ≤ t + N * leastEvPeriod k := by
      have h1 : N ≤ N * leastEvPeriod k := Nat.le_mul_of_pos_right N hp
      omega
    rw [crystal_eq_of_le k t N hge_s]
    exact hT _ hge_T
  · intro hc
    refine ⟨settleTime k, fun t ht => ?_⟩
    rw [← crystal_eq_D_of_le k t ht]
    exact hc t

/-- Crystal characterization of memory points. -/
theorem isMemoryPoint_iff_crystal_false (j : Nat) :
    IsMemoryPoint j ↔ 2 ≤ j ∧ ∀ t : Nat, crystal (j - 1) t = false := by
  unfold IsMemoryPoint
  rw [evWhite_iff_crystal_false]

/-- Every memory point has index `j ≥ 3` (since `D 0` and `D 1` are eventually black). -/
theorem memoryPoint_ge_three {j : Nat} (hm : IsMemoryPoint j) : 3 ≤ j := by
  have h2 : 2 ≤ j - 1 := white_index_ge_two hm.2
  omega

/-! ## Non-vacuity witnesses -/

/-- `j = 3` (Rowland column 4) is a memory point, since `D 2` is eventually white. -/
theorem isMemoryPoint_three : IsMemoryPoint 3 :=
  ⟨by omega, evWhite_D_two⟩

/-- `j = 8` (Rowland column 9) is a memory point, since `D 7` is eventually white. -/
theorem isMemoryPoint_eight : IsMemoryPoint 8 :=
  ⟨by omega, evWhite_D_seven⟩

/-- `j = 2` is not a memory point, because `D 1` is eventually black. -/
theorem not_isMemoryPoint_two : ¬ IsMemoryPoint 2 := by
  intro hm
  have := memoryPoint_ge_three hm
  omega

/-! ## Bridge to `Rule30ErrorEdge` (`Recurrence`, `Edge`, `edge_stall`, `heal_iff`) -/

/-- The standard left-diagonal array `D` satisfies `Rule30AgedLeftDiagonals.Recurrence`. -/
theorem D_recurrence : Recurrence D := by
  refine ⟨fun t => by rw [D_zero, D_zero], fun t => by rw [D_one, D_zero]; rfl, fun i t => D_step i t⟩

/-- `crystal 0 t = true` for all `t`. -/
theorem crystal_zero (t : Nat) : crystal 0 t = true := by
  have h := crystal_eq_D_of_le 0 t (by rw [settleTime_zero]; omega)
  rw [h, D_zero]

/-- `crystal 1 t = true` for all `t`. -/
theorem crystal_one (t : Nat) : crystal 1 t = true := by
  have h1 : settleTime 1 ≤ t + 1 * leastEvPeriod 1 := by
    rw [settleTime_one, leastEvPeriod_one]; omega
  rw [crystal_eq_of_le 1 t 1 h1, leastEvPeriod_one, Nat.one_mul]
  exact D_one t

/-- The crystal array `crystal` satisfies `Rule30AgedLeftDiagonals.Recurrence`. -/
theorem crystal_recurrence : Recurrence crystal := by
  refine ⟨fun t => by rw [crystal_zero, crystal_zero],
    fun t => by rw [crystal_one, crystal_zero]; rfl,
    fun i t => ?_⟩
  have h := crystal_step (i + 2) t (by omega)
  simpa [Nat.add_sub_cancel] using h

/-- If `D` and `crystal` have their error edge at a memory point `j` at time `t`,
`edge_stall` traps the error edge at `j` forever, contradicting `D_periodic` / `settleTime`. -/
theorem not_edge_D_crystal_of_memoryPoint {j : Nat} (hm : IsMemoryPoint j) (t : Nat) :
    ¬ Edge D crystal j t := by
  intro hedge
  have hj2 : 2 ≤ j := hm.1
  have hj1 : 1 ≤ j := by omega
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hc_white : ∀ s : Nat, crystal m s = false := by
    have := (evWhite_iff_crystal_false m).mp (by simpa using hm.2)
    exact this
  have hforever : ∀ n : Nat, Edge D crystal (m + 1) (t + n) := by
    intro n
    induction n with
    | zero => simpa using hedge
    | succ n ih =>
      have hDm : D m (t + n) = false := by
        rw [ih.1 m (Nat.lt_succ_self m), hc_white (t + n)]
      simpa [Nat.add_assoc] using edge_stall D_recurrence crystal_recurrence ih hDm
  have hcontra := (hforever (settleTime (m + 1))).2
  have heq : D (m + 1) (t + settleTime (m + 1)) = crystal (m + 1) (t + settleTime (m + 1)) :=
    (crystal_eq_D_of_le (m + 1) (t + settleTime (m + 1)) (by omega)).symm
  exact hcontra heq

/-- If `Ferr t = j`, then `Edge D crystal j t` holds. -/
theorem edge_D_crystal_of_Ferr (t : Nat) : Edge D crystal (Ferr t) t := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hnot : ¬ defect k t = true := natMin_min (exists_defect t) hk
    cases h : defect k t with
    | false => exact (defect_eq_false_iff k t).mp h
    | true => exact absurd h hnot
  · exact (defect_eq_true_iff (Ferr t) t).mp (natMin_spec (exists_defect t))

/-! ## Form 1: the moving front never sits on a memory point -/

/-- The error front `Ferr` never sits on a memory point (via `Rule30ErrorEdge.edge_stall`). -/
theorem Ferr_ne_of_memoryPoint {j : Nat} (hm : IsMemoryPoint j) (t : Nat) : Ferr t ≠ j := by
  intro heq
  have hedge : Edge D crystal j t := heq ▸ edge_D_crystal_of_Ferr t
  exact not_edge_D_crystal_of_memoryPoint hm t hedge

/-- The settling front `Fset` never sits on a memory point (via `Ferr_eq_Fset`). -/
theorem Fset_ne_of_memoryPoint {j : Nat} (hm : IsMemoryPoint j) (t : Nat) : Fset t ≠ j := by
  rw [← Ferr_eq_Fset t]
  exact Ferr_ne_of_memoryPoint hm t

/-! ## Form 2: the settle-time (onset) inequality -/

private theorem xor_right_cancel {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- Backward step for a memory point: once `j - 2` and `j - 1` are settled at time `s`,
agreement at `s + 1` pulls back to agreement at `s`. -/
theorem agree_pred_of_memoryPoint {j s : Nat} (hm : IsMemoryPoint j)
    (h1 : settleTime (j - 1) ≤ s) (h2 : settleTime (j - 2) ≤ s)
    (hnext : D j (s + 1) = crystal j (s + 1)) : D j s = crystal j s := by
  have hj2 : 2 ≤ j := hm.1
  have hDm2 : D (j - 2) s = crystal (j - 2) s := (crystal_eq_D_of_le (j - 2) s h2).symm
  have hDm1 : D (j - 1) s = crystal (j - 1) s := (crystal_eq_D_of_le (j - 1) s h1).symm
  have hcw : crystal (j - 1) s = false := (evWhite_iff_crystal_false (j - 1)).mp hm.2 s
  have hDw : D (j - 1) s = false := by rw [hDm1, hcw]
  have hDstep : D j (s + 1) = xor (D (j - 2) s) (D (j - 1) s || D j s) := by
    have h := D_step (j - 2) s
    have e1 : j - 2 + 2 = j := by omega
    have e2 : j - 2 + 1 = j - 1 := by omega
    rw [e1, e2] at h
    exact h
  have hcstep : crystal j (s + 1) = xor (crystal (j - 2) s) (crystal (j - 1) s || crystal j s) :=
    crystal_step j s hj2
  rw [hDstep, hcstep, hDm2, hDw, hcw] at hnext
  simp only [Bool.false_or] at hnext
  exact xor_right_cancel hnext

/-- **Onset inequality for memory points:** for every memory point `j`,
`settleTime j ≤ max (settleTime (j - 1)) (settleTime (j - 2))`. -/
theorem settleTime_le_max_of_memoryPoint {j : Nat} (hm : IsMemoryPoint j) :
    settleTime j ≤ max (settleTime (j - 1)) (settleTime (j - 2)) := by
  let T0 := max (settleTime (j - 1)) (settleTime (j - 2))
  have hpull : ∀ k t : Nat, T0 ≤ t → D j (t + k) = crystal j (t + k) → D j t = crystal j t := by
    intro k
    induction k with
    | zero => intro t _ h; simpa using h
    | succ k ih =>
      intro t ht h
      have h1 : settleTime (j - 1) ≤ t + k := by omega
      have h2 : settleTime (j - 2) ≤ t + k := by omega
      have hstep : D j (t + k) = crystal j (t + k) :=
        agree_pred_of_memoryPoint hm h1 h2 (by simpa [Nat.add_assoc] using h)
      exact ih t ht hstep
  have hagree : ∀ t : Nat, T0 ≤ t → D j t = crystal j t := by
    intro t ht
    have hlate : D j (t + settleTime j) = crystal j (t + settleTime j) :=
      (crystal_eq_D_of_le j (t + settleTime j) (by omega)).symm
    exact hpull (settleTime j) t ht hlate
  have hsettled : SettledFrom j T0 := by
    intro t ht
    rw [hagree (t + leastEvPeriod j) (by omega), hagree t ht, crystal_periodic]
  exact (settleTime_le_iff j T0).mpr hsettled

/-- Form 2 directly implies Form 1 without using `Rule30ErrorEdge`. -/
theorem Fset_ne_of_settleTime_le_max {j : Nat} (hj2 : 2 ≤ j)
    (hle : settleTime j ≤ max (settleTime (j - 1)) (settleTime (j - 2))) (t : Nat) :
    Fset t ≠ j := by
  intro heq
  have hspec : t < settleTime j := heq ▸ natMin_spec (exists_unsettled t)
  have hlt1 : j - 1 < natMin (exists_unsettled t) := by
    change j - 1 < Fset t; rw [heq]; omega
  have hlt2 : j - 2 < natMin (exists_unsettled t) := by
    change j - 2 < Fset t; rw [heq]; omega
  have h1 : ¬ t < settleTime (j - 1) := natMin_min (exists_unsettled t) hlt1
  have h2 : ¬ t < settleTime (j - 2) := natMin_min (exists_unsettled t) hlt2
  omega


end Rule30MemoryPointFront
end Ruliology.CellularAutomata
