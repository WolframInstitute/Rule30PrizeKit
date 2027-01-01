module

public import Ruliology.CellularAutomata.Rule30Certificates.FoldTwoSix
public import Ruliology.CellularAutomata.Rule30Certificates.FoldTriples
public import Ruliology.CellularAutomata.Rule30Certificates.FoldTripleHighRest

/-!
# How many of the folds 3, 4, 5, 6 of a column can repeat

Take a first row with a leftmost black cell; the right half is arbitrary. The fold of column `i` at distance `d` is the XOR of the cells `i - d` and
`i + d`.

* `triple`: **for every column, with no assumption on it, no three of the folds at the distances 3, 4, 5, 6 are all eventually periodic.** So at
  most two of these four repeat.
* `pair`: **beside an eventually periodic column, with any period, no two folds at distances from 2 to 6 are both eventually periodic**, except
  possibly those at 2 and 3. So at most one of the folds at 3, 4, 5, 6 repeats.

**Proof.** `Rule30FoldSearch.triple` and `Rule30FoldSearch.two`, with one search of the kernel for each list of distances. The distances `a` and `4` are `Rule30FoldPairs.pair`.

**Limits.** No column is excluded. For pairs beside a repeating column the method fails for the distances 2 and 3, for 1 with 2, 3, 5 or 6, and for one fold alone if nothing else is known about the column
(a computer search, not part of the module; it does not say that the statements fail). More cells on the right do not help for 2 and 3: the rows
`011011000001110` and `001111000000001`, white outside and read around the middle cell, have the same column and the same folds at 2 and 3 at the
ticks 0 to 4, and agree on the cells -3 to 3 at the ticks 0 and 4 only. For Rule 90 the statement is false.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FoldMap
open Rule30Jen Rule30Realization Rule30FoldSearch
open Rule30FoldPairs (mirror)

set_option maxRecDepth 100000

/-! ### The searches -/

theorem check25_00 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 0 true false 0 true false = true := by decide +kernel
theorem check25_01 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 0 true false 1 true true = true := by decide +kernel
theorem check25_02 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 0 true false 2 false true = true := by decide +kernel
theorem check25_10 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 1 true true 0 true false = true := by decide +kernel
theorem check25_11 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 1 true true 1 true true = true := by decide +kernel
theorem check25_12 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 1 true true 2 false true = true := by decide +kernel
theorem check25_20 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 2 false true 0 true false = true := by decide +kernel
theorem check25_21 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 2 false true 1 true true = true := by decide +kernel
theorem check25_22 : part ⟨true, [2, 5], 5, 0⟩ 5 .nil 2 false true 2 false true = true := by decide +kernel
theorem check25 : check ⟨true, [2, 5], 5, 0⟩ 5 .nil = true :=
  check_of rfl check25_00 check25_01 check25_02 check25_10 check25_11 check25_12 check25_20 check25_21 check25_22

theorem check35_00 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 0 true false 0 true false = true := by decide +kernel
theorem check35_01 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 0 true false 1 true true = true := by decide +kernel
theorem check35_02 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 0 true false 2 false true = true := by decide +kernel
theorem check35_10 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 1 true true 0 true false = true := by decide +kernel
theorem check35_11 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 1 true true 1 true true = true := by decide +kernel
theorem check35_12 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 1 true true 2 false true = true := by decide +kernel
theorem check35_20 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 2 false true 0 true false = true := by decide +kernel
theorem check35_21 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 2 false true 1 true true = true := by decide +kernel
theorem check35_22 : part ⟨true, [3, 5], 5, 0⟩ 7 .nil 2 false true 2 false true = true := by decide +kernel
theorem check35 : check ⟨true, [3, 5], 5, 0⟩ 7 .nil = true :=
  check_of rfl check35_00 check35_01 check35_02 check35_10 check35_11 check35_12 check35_20 check35_21 check35_22

theorem check45_00 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 0 true false 0 true false = true := by decide +kernel
theorem check45_01 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 0 true false 1 true true = true := by decide +kernel
theorem check45_02 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 0 true false 2 false true = true := by decide +kernel
theorem check45_10 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 1 true true 0 true false = true := by decide +kernel
theorem check45_11 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 1 true true 1 true true = true := by decide +kernel
theorem check45_12 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 1 true true 2 false true = true := by decide +kernel
theorem check45_20 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 2 false true 0 true false = true := by decide +kernel
theorem check45_21 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 2 false true 1 true true = true := by decide +kernel
theorem check45_22 : part ⟨true, [4, 5], 5, 0⟩ 9 .nil 2 false true 2 false true = true := by decide +kernel
theorem check45 : check ⟨true, [4, 5], 5, 0⟩ 9 .nil = true :=
  check_of rfl check45_00 check45_01 check45_02 check45_10 check45_11 check45_12 check45_20 check45_21 check45_22

theorem check36_00 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 0 true false 0 true false = true := by decide +kernel
theorem check36_01 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 0 true false 1 true true = true := by decide +kernel
theorem check36_02 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 0 true false 2 false true = true := by decide +kernel
theorem check36_10 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 1 true true 0 true false = true := by decide +kernel
theorem check36_11 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 1 true true 1 true true = true := by decide +kernel
theorem check36_12 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 1 true true 2 false true = true := by decide +kernel
theorem check36_20 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 2 false true 0 true false = true := by decide +kernel
theorem check36_21 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 2 false true 1 true true = true := by decide +kernel
theorem check36_22 : part ⟨true, [3, 6], 6, 0⟩ 7 .nil 2 false true 2 false true = true := by decide +kernel
theorem check36 : check ⟨true, [3, 6], 6, 0⟩ 7 .nil = true :=
  check_of rfl check36_00 check36_01 check36_02 check36_10 check36_11 check36_12 check36_20 check36_21 check36_22

theorem check46_00 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 0 true false 0 true false = true := by decide +kernel
theorem check46_01 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 0 true false 1 true true = true := by decide +kernel
theorem check46_02 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 0 true false 2 false true = true := by decide +kernel
theorem check46_10 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 1 true true 0 true false = true := by decide +kernel
theorem check46_11 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 1 true true 1 true true = true := by decide +kernel
theorem check46_12 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 1 true true 2 false true = true := by decide +kernel
theorem check46_20 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 2 false true 0 true false = true := by decide +kernel
theorem check46_21 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 2 false true 1 true true = true := by decide +kernel
theorem check46_22 : part ⟨true, [4, 6], 6, 0⟩ 9 .nil 2 false true 2 false true = true := by decide +kernel
theorem check46 : check ⟨true, [4, 6], 6, 0⟩ 9 .nil = true :=
  check_of rfl check46_00 check46_01 check46_02 check46_10 check46_11 check46_12 check46_20 check46_21 check46_22

theorem check56_00 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 0 true false 0 true false = true := by decide +kernel
theorem check56_01 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 0 true false 1 true true = true := by decide +kernel
theorem check56_02 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 0 true false 2 false true = true := by decide +kernel
theorem check56_10 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 1 true true 0 true false = true := by decide +kernel
theorem check56_11 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 1 true true 1 true true = true := by decide +kernel
theorem check56_12 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 1 true true 2 false true = true := by decide +kernel
theorem check56_20 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 2 false true 0 true false = true := by decide +kernel
theorem check56_21 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 2 false true 1 true true = true := by decide +kernel
theorem check56_22 : part ⟨true, [5, 6], 6, 0⟩ 15 .nil 2 false true 2 false true = true := by decide +kernel
theorem check56 : check ⟨true, [5, 6], 6, 0⟩ 15 .nil = true :=
  check_of rfl check56_00 check56_01 check56_02 check56_10 check56_11 check56_12 check56_20 check56_21 check56_22

/-! ### The theorem -/

/-- **Two folds.** Beside an eventually periodic column, the folds at two distances from 2 to 6 are not both eventually periodic, except possibly
at the distances 2 and 3. -/
theorem pair {a b : Nat} (h2 : 2 ≤ a) (hab : a < b) (h6 : b ≤ 6) (h23 : ¬ (a = 2 ∧ b = 3)) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) :
    ¬ (EventuallyPeriodic (mirror x i a) ∧ EventuallyPeriodic (mirror x i b)) := by
  have : b = 4 ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 5) ∨ (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 6) ∨ (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 6) := by omega
  rcases this with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Rule30FoldPairs.pair hlo hzero (by omega) (by omega) i hc
  · exact two check25 (by decide) (by decide) hlo hzero i hc
  · exact two check35 (by decide) (by decide) hlo hzero i hc
  · exact two check45 (by decide) (by decide) hlo hzero i hc
  · exact two Rule30Certificates.FoldTwoSix.check26 (by decide) (by decide) hlo hzero i hc
  · exact two check36 (by decide) (by decide) hlo hzero i hc
  · exact two check46 (by decide) (by decide) hlo hzero i hc
  · exact two check56 (by decide) (by decide) hlo hzero i hc

/-- **Three folds, every column.** No three of the folds at the distances 3, 4, 5, 6 of a column are all eventually periodic. -/
theorem triple {a b c : Nat} (h3 : 3 ≤ a) (hab : a < b) (hbc : b < c) (h6 : c ≤ 6) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) :
    ¬ (EventuallyPeriodic (mirror x i a) ∧ EventuallyPeriodic (mirror x i b) ∧ EventuallyPeriodic (mirror x i c)) := by
  have : (a = 3 ∧ b = 4 ∧ c = 5) ∨ (a = 3 ∧ b = 4 ∧ c = 6) ∨ (a = 3 ∧ b = 5 ∧ c = 6) ∨ (a = 4 ∧ b = 5 ∧ c = 6) := by omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Rule30FoldSearch.triple Rule30Certificates.FoldTriples.check345 (by decide) (by decide) hlo hzero i
  · exact Rule30FoldSearch.triple Rule30Certificates.FoldTriples.check346 (by decide) (by decide) hlo hzero i
  · exact Rule30FoldSearch.triple Rule30Certificates.FoldTriples.check356 (by decide) (by decide) hlo hzero i
  · exact Rule30FoldSearch.triple Rule30Certificates.FoldTripleHigh.check456 (by decide) (by decide) hlo hzero i

end Ruliology.CellularAutomata.Rule30FoldMap
