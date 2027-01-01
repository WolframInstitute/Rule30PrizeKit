module

public import Ruliology.CellularAutomata.Rule30Certificates.ShortFolds
public import Ruliology.CellularAutomata.Rule30Certificates.ShortFolds01

/-!
# Every fold beside `01` and `0111`

Take a row with a leftmost black cell in which column `i` repeats one of the words `01`, `0111`, `011`, `001` from some tick on. The right side is
arbitrary. Fold the diagram along the column, or halfway between the columns `i - 1` and `i`, and compare the cells that meet by XOR.

* Beside `0111` no such XOR is eventually periodic, at any distance: `center_0111` for the cells `i - b`, `i + b` and `between_0111` for the
  cells `i - b - 1`, `i + b`, for every `b ≥ 1`.
* Beside `01` the same holds for every `b ≥ 1` on the column (`center_01`) and for `b ≥ 2` between the columns (`between_01`). The XOR of the
  cells `i - 2` and `i + 1` is in `Rule30ForkFold`.
* Beside `011` and `001` the same holds, for `b ≥ 2` on the column and for `b ≥ 1` between the columns (`center_011`, `between_011`,
  `center_001`, `between_001`).
* From `b = 3` (`0111`), `b = 4` (`011`) or `b = 5` (`001`, `01`) on, the XOR of the cell `i + b` with any function of the cells
  `i - b - 1, …, i + b - 1` is not eventually periodic (`any_0111`, `any_011`, `any_001`, `any_01`).

**In the kit already.** For the single black cell, `Rule30Orbit.Synchronous.mirrors011` (`b ≥ 4`) and `Rule30Orbit.Mix.classification`
(`b ≥ 2`, and every XOR of such folds) have the folds on the column beside `011`, and `Rule30Orbit.Synchronous.clock011` has any function of
the cells `i - b, …, i + b - 1` for `b ≥ 4`. New beside `011` are the cell `i - b - 1`, and so the folds between the columns, and the other
rows with a leftmost black cell.
The fold halfway to the right, the cells `i - b + 1` and `i + b`, needs no condition on the word (`Rule30UnbalancedMirror.pair_not_periodic`).
`Rule30FarFolds.far_not_periodic` is the statement for `b ≥ 60` beside every column of period at most 13.

**Proof.** See `Rule30ShortFolds`; the finite checks are in `Rule30Certificates.ShortFolds` and `Rule30Certificates.ShortFolds01`. Beside `01` a few
strips are excluded by following their histories backward, with at most 21 cells.

**Limits.** No repeating column is excluded.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllFolds
open Rule30Jen Rule30Realization Rule30ShortFolds
open Rule30FiniteStrips (EventuallyWord)

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) {i : Int}
include hlo hzero

/-- Beside `0111` no function of the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`, for `b ≥ 3`. -/
theorem any_0111 (h : EventuallyWord x i w0111) (b : Nat) (hb : 3 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  obtain ⟨T, h⟩ := h
  have h : Reads x i w0111 T := h
  have l := fun t (ht : T + 5 * w0111.length ≤ t) => late_mem (by decide) h late0111 ht
  by_cases far : 5 < b
  · exact not_periodic_of_noDiag hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 5) (d := 1) (l t ht)) far noDiag0111 g hg
  obtain rfl | rfl | rfl : b = 3 ∨ b = 4 ∨ b = 5 := by omega
  · exact not_periodic_of_follows hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 4) (d := 2) (l t ht)) (by omega) follows0111_3 g hg
  · exact not_periodic_of_follows hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 5) (d := 1) (l t ht)) (by omega) follows0111_4 g hg
  · exact not_periodic_of_follows hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 6) (d := 0) (l t ht)) (by omega) follows0111_5 g hg

/-- **On the column.** Beside `0111` no XOR of the cells `i - b` and `i + b` repeats, at any distance `b ≥ 1`. -/
theorem center_0111 (h : EventuallyWord x i w0111) (b : Nat) (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - b)) (evol x t (i + b)) := by
  by_cases far : 3 ≤ b
  · exact any_0111 hlo hzero h b far (fun r => r (i - b)) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w0111 T := h
  have l := fun t (ht : T + 5 * w0111.length ≤ t) => late_mem (by decide) h late0111 ht
  obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 3) (l t ht)) (by omega) (by omega) (by omega) ranked0111_1_1
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 3) (l t ht)) (by omega) (by omega) (by omega) ranked0111_2_2

/-- **Between two columns.** Beside `0111` no XOR of the cells `i - b - 1` and `i + b` repeats, at any distance `b ≥ 1`. -/
theorem between_0111 (h : EventuallyWord x i w0111) (b : Nat) (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - (b + 1 : Nat))) (evol x t (i + b)) := by
  by_cases far : 3 ≤ b
  · exact any_0111 hlo hzero h b far (fun r => r (i - (b + 1 : Nat))) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w0111 T := h
  have l := fun t (ht : T + 5 * w0111.length ≤ t) => late_mem (by decide) h late0111 ht
  obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 2) (d := 4) (l t ht)) (by omega) (by omega) (by omega) ranked0111_2_1
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 3) (l t ht)) (by omega) (by omega) (by omega) ranked0111_3_2

/-- Beside `011` no function of the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`, for `b ≥ 4`. -/
theorem any_011 (h : EventuallyWord x i w011) (b : Nat) (hb : 4 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  obtain ⟨T, h⟩ := h
  have h : Reads x i w011 T := h
  have l := fun t (ht : T + 2 * w011.length ≤ t) => late_mem (by decide) h late011 ht
  by_cases far : 3 < b
  · exact not_periodic_of_noDiag hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 1) (l t ht)) far noDiag011 g hg
  · omega

/-- Beside `011` no XOR of the cells `i - b` and `i + b` repeats, for `b ≥ 2`. At `b = 1` it is eventually constant (`Rule30BlackPairs.periodic_law`). -/
theorem center_011 (h : EventuallyWord x i w011) (b : Nat) (hb : 2 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - b)) (evol x t (i + b)) := by
  by_cases far : 4 ≤ b
  · exact any_011 hlo hzero h b far (fun r => r (i - b)) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w011 T := h
  have l := fun t (ht : T + 2 * w011.length ≤ t) => late_mem (by decide) h late011 ht
  obtain rfl | rfl : b = 2 ∨ b = 3 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 1) (l t ht)) (by omega) (by omega) (by omega) ranked011_2_2
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 1) (l t ht)) (by omega) (by omega) (by omega) ranked011_3_3

/-- Beside `011` no XOR of the cells `i - b - 1` and `i + b` repeats, for `b ≥ 1`. -/
theorem between_011 (h : EventuallyWord x i w011) (b : Nat) (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - (b + 1 : Nat))) (evol x t (i + b)) := by
  by_cases far : 4 ≤ b
  · exact any_011 hlo hzero h b far (fun r => r (i - (b + 1 : Nat))) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w011 T := h
  have l := fun t (ht : T + 2 * w011.length ≤ t) => late_mem (by decide) h late011 ht
  obtain rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 2) (d := 2) (l t ht)) (by omega) (by omega) (by omega) ranked011_2_1
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 1) (l t ht)) (by omega) (by omega) (by omega) ranked011_3_2
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 4) (d := 0) (l t ht)) (by omega) (by omega) (by omega) ranked011_4_3

/-- Beside `001` no function of the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`, for `b ≥ 5`. -/
theorem any_001 (h : EventuallyWord x i w001) (b : Nat) (hb : 5 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  obtain ⟨T, h⟩ := h
  have h : Reads x i w001 T := h
  have l := fun t (ht : T + 8 * w001.length ≤ t) => late_mem (by decide) h late001 ht
  by_cases far : 4 < b
  · exact not_periodic_of_noDiag hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 4) (d := 1) (l t ht)) far noDiag001 g hg
  · omega

/-- Beside `001` no XOR of the cells `i - b` and `i + b` repeats, for `b ≥ 2`. -/
theorem center_001 (h : EventuallyWord x i w001) (b : Nat) (hb : 2 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - b)) (evol x t (i + b)) := by
  by_cases far : 5 ≤ b
  · exact any_001 hlo hzero h b far (fun r => r (i - b)) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w001 T := h
  have l := fun t (ht : T + 8 * w001.length ≤ t) => late_mem (by decide) h late001 ht
  obtain rfl | rfl | rfl : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 2) (d := 3) (l t ht)) (by omega) (by omega) (by omega) ranked001_2_2
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 2) (l t ht)) (by omega) (by omega) (by omega) ranked001_3_3
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 4) (d := 1) (l t ht)) (by omega) (by omega) (by omega) ranked001_4_4

/-- Beside `001` no XOR of the cells `i - b - 1` and `i + b` repeats, for `b ≥ 1`. -/
theorem between_001 (h : EventuallyWord x i w001) (b : Nat) (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - (b + 1 : Nat))) (evol x t (i + b)) := by
  by_cases far : 5 ≤ b
  · exact any_001 hlo hzero h b far (fun r => r (i - (b + 1 : Nat))) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w001 T := h
  have l := fun t (ht : T + 8 * w001.length ≤ t) => late_mem (by decide) h late001 ht
  obtain rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 2) (d := 3) (l t ht)) (by omega) (by omega) (by omega) ranked001_2_1
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 3) (d := 2) (l t ht)) (by omega) (by omega) (by omega) ranked001_3_2
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 4) (d := 1) (l t ht)) (by omega) (by omega) (by omega) ranked001_4_3
  · exact not_periodic_of_ranked hlo hzero (by decide) h (by omega) (fun t ht => cut_mem (k := 5) (d := 0) (l t ht)) (by omega) (by omega) (by omega) ranked001_5_4

open Alternating

/-- Beside `01` no function of the cells `i - b - 1, …, i + b - 1` has an eventually periodic XOR with the cell `i + b`, for `b ≥ 5`. -/
theorem any_01 (h : EventuallyWord x i w01) (b : Nat) (hb : 5 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b - 1 ≤ p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  obtain ⟨T, h⟩ := h
  have h : Reads x i w01 T := h
  have l := late h
  have hS : T ≤ T + 118 := by omega
  by_cases far : 7 < b
  · exact not_periodic_of_noDiag hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 7) (d := 1) (l t ht)) far dark g hg
  obtain rfl | rfl | rfl : b = 5 ∨ b = 6 ∨ b = 7 := by omega
  · exact not_periodic_of_follows hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 6) (d := 2) (l t ht)) (by omega) follow5 g hg
  · exact not_periodic_of_follows hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 7) (d := 1) (l t ht)) (by omega) follow6 g hg
  · exact not_periodic_of_follows hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 8) (d := 0) (l t ht)) (by omega) follow7 g hg

/-- **On the column.** Beside `01` no XOR of the cells `i - b` and `i + b` repeats, at any distance `b ≥ 1`. -/
theorem center_01 (h : EventuallyWord x i w01) (b : Nat) (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - b)) (evol x t (i + b)) := by
  by_cases far : 5 ≤ b
  · exact any_01 hlo hzero h b far (fun r => r (i - b)) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w01 T := h
  have l := late h
  have hS : T ≤ T + 118 := by omega
  obtain rfl | rfl | rfl | rfl : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 6) (d := 2) (l t ht)) (by omega) (by omega) (by omega) check11
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 5) (d := 3) (l t ht)) (by omega) (by omega) (by omega) check22
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 4) (d := 4) (l t ht)) (by omega) (by omega) (by omega) check33
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 5) (d := 3) (l t ht)) (by omega) (by omega) (by omega) check44

/-- Beside `01` no XOR of the cells `i - b - 1` and `i + b` repeats, for `b ≥ 2`. -/
theorem between_01 (h : EventuallyWord x i w01) (b : Nat) (hb : 2 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t (i - (b + 1 : Nat))) (evol x t (i + b)) := by
  by_cases far : 5 ≤ b
  · exact any_01 hlo hzero h b far (fun r => r (i - (b + 1 : Nat))) fun u v e => e _ (by omega) (by omega)
  obtain ⟨T, h⟩ := h
  have h : Reads x i w01 T := h
  have l := late h
  have hS : T ≤ T + 118 := by omega
  obtain rfl | rfl | rfl : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 4) (d := 4) (l t ht)) (by omega) (by omega) (by omega) check32
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 4) (d := 4) (l t ht)) (by omega) (by omega) (by omega) check43
  · exact not_periodic_of_ranked hlo hzero (by decide) h hS (fun t ht => cut_mem (k := 5) (d := 3) (l t ht)) (by omega) (by omega) (by omega) check54

end

end Ruliology.CellularAutomata.Rule30AllFolds
