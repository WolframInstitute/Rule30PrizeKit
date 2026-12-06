module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryPeriodLanes
public import Ruliology.CellularAutomata.Rule30PeriodThreeDeathTimes

/-!
# Exact 14-width period-3 zero-boundary death plateau `D_3(w) = 87` (`22 ≤ w ≤ 35`)

Uses 32 eighteen-lane bit-sliced kernel chunks (`Rule30ZeroBoundaryPeriodLanes.checkP 35 3 88 18`)
to certify `q001_width_le_35` (`∀ x` of width `≤ 35`, `∃ t ≤ 87, 3 ∣ t ∧ zrow x t 1 = false`), and
combines it with `Rule30PeriodThreeDeathTimes.width22_lower` to establish the exact 14-width plateau
`D_3(w) = 87` across every width `22 ≤ w ≤ 35` (`exact_plateau_22_to_35`).
-/

set_option Elab.async false
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ZeroBoundaryPeriodThreeWidth35
open Rule30ZeroBoundary Rule30ZeroBoundaryPeriodLanes Rule30PeriodThreeDeathTimes
theorem c0 : checkP 35 3 88 18 0 = true := by decide +kernel
theorem c1 : checkP 35 3 88 18 1 = true := by decide +kernel
theorem c2 : checkP 35 3 88 18 2 = true := by decide +kernel
theorem c3 : checkP 35 3 88 18 3 = true := by decide +kernel
theorem c4 : checkP 35 3 88 18 4 = true := by decide +kernel
theorem c5 : checkP 35 3 88 18 5 = true := by decide +kernel
theorem c6 : checkP 35 3 88 18 6 = true := by decide +kernel
theorem c7 : checkP 35 3 88 18 7 = true := by decide +kernel
theorem c8 : checkP 35 3 88 18 8 = true := by decide +kernel
theorem c9 : checkP 35 3 88 18 9 = true := by decide +kernel
theorem c10 : checkP 35 3 88 18 10 = true := by decide +kernel
theorem c11 : checkP 35 3 88 18 11 = true := by decide +kernel
theorem c12 : checkP 35 3 88 18 12 = true := by decide +kernel
theorem c13 : checkP 35 3 88 18 13 = true := by decide +kernel
theorem c14 : checkP 35 3 88 18 14 = true := by decide +kernel
theorem c15 : checkP 35 3 88 18 15 = true := by decide +kernel
theorem c16 : checkP 35 3 88 18 16 = true := by decide +kernel
theorem c17 : checkP 35 3 88 18 17 = true := by decide +kernel
theorem c18 : checkP 35 3 88 18 18 = true := by decide +kernel
theorem c19 : checkP 35 3 88 18 19 = true := by decide +kernel
theorem c20 : checkP 35 3 88 18 20 = true := by decide +kernel
theorem c21 : checkP 35 3 88 18 21 = true := by decide +kernel
theorem c22 : checkP 35 3 88 18 22 = true := by decide +kernel
theorem c23 : checkP 35 3 88 18 23 = true := by decide +kernel
theorem c24 : checkP 35 3 88 18 24 = true := by decide +kernel
theorem c25 : checkP 35 3 88 18 25 = true := by decide +kernel
theorem c26 : checkP 35 3 88 18 26 = true := by decide +kernel
theorem c27 : checkP 35 3 88 18 27 = true := by decide +kernel
theorem c28 : checkP 35 3 88 18 28 = true := by decide +kernel
theorem c29 : checkP 35 3 88 18 29 = true := by decide +kernel
theorem c30 : checkP 35 3 88 18 30 = true := by decide +kernel
theorem c31 : checkP 35 3 88 18 31 = true := by decide +kernel
theorem all_chunks : ChunksOKP 35 3 88 18 0 32 := (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_one c0) (chunksOKP_one c1)) (chunksOKP_append (chunksOKP_one c2) (chunksOKP_one c3))) (chunksOKP_append (chunksOKP_append (chunksOKP_one c4) (chunksOKP_one c5)) (chunksOKP_append (chunksOKP_one c6) (chunksOKP_one c7)))) (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_one c8) (chunksOKP_one c9)) (chunksOKP_append (chunksOKP_one c10) (chunksOKP_one c11))) (chunksOKP_append (chunksOKP_append (chunksOKP_one c12) (chunksOKP_one c13)) (chunksOKP_append (chunksOKP_one c14) (chunksOKP_one c15))))) (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_one c16) (chunksOKP_one c17)) (chunksOKP_append (chunksOKP_one c18) (chunksOKP_one c19))) (chunksOKP_append (chunksOKP_append (chunksOKP_one c20) (chunksOKP_one c21)) (chunksOKP_append (chunksOKP_one c22) (chunksOKP_one c23)))) (chunksOKP_append (chunksOKP_append (chunksOKP_append (chunksOKP_one c24) (chunksOKP_one c25)) (chunksOKP_append (chunksOKP_one c26) (chunksOKP_one c27))) (chunksOKP_append (chunksOKP_append (chunksOKP_one c28) (chunksOKP_one c29)) (chunksOKP_append (chunksOKP_one c30) (chunksOKP_one c31))))))
theorem q001_width_le_35 (x : Nat → Bool) (hx : ∀ k, 35 < k → x k = false) :
    ∃ t, t ≤ 87 ∧ t % 3 = 0 ∧ zrow x t 1 = false := by
  obtain ⟨t, ht, he, hz⟩ := qP_of_chunks 35 3 88 18 (by decide) (by decide) all_chunks x hx
  exact ⟨t, by omega, he, hz⟩
theorem exact_plateau_22_to_35 (w : Nat) (hw1 : 22 ≤ w) (hw2 : w ≤ 35) :
    (∀ x : Nat → Bool, (∀ k, w < k → x k = false) → ∃ t, t ≤ 87 ∧ t % 3 = 0 ∧ zrow x t 1 = false) ∧
    (∃ x : Nat → Bool, (∀ k, w < k → x k = false) ∧ (∀ t, t < 87 → t % 3 = 0 → zrow x t 1 = true) ∧ zrow x 87 1 = false) := by
  refine ⟨fun x hx => q001_width_le_35 x (fun k hk => hx k (by omega)), ?_⟩
  obtain ⟨x, hx, hs, hd⟩ := width22_lower
  exact ⟨x, fun k hk => hx k (by omega), hs, hd⟩
end Ruliology.CellularAutomata.Rule30ZeroBoundaryPeriodThreeWidth35
