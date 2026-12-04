module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSingleCell
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeA
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeB
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeC
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeD
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeE
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeF
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeG
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellCubeH

/-!
# `RD`'s conclusion for every right half with at most one black cell among `1..1147`

`atMostOne_prefix_dichotomy`: if a right half has at most one black cell among the cells
`1..1147`, then, whatever its cells beyond `1147` (finite or not), its window enters
`Rule30GateTrap.trap` at an odd tick or enters `lock2`/`lock7` of `Rule30SidewaysLocks`, so its
column `1` is eventually periodic. With no black cell among `1..214` this is `white_prefix_entry`.
With its black cell at `p ≤ 214` it is the packed ternary light cone at the single-cell entry tick
(`Rule30PeriodTwoPackedCube.cubeOK_sound`), which needs the cells up to `min 1147 (16 + t)`;
`1147` is reached at `p = 57` (`t = 1723`) and is the least uniform bound for these ticks.
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodTwoSingleCellPrefix

open Rule30StripCertificates Rule30Ether Rule30PeriodTwoCoupled Rule30SidewaysLocks
open Rule30PeriodTwoSingleCellCheck Rule30PeriodTwoSideways Rule30Jen Rule30PeriodTwoPackedCube
open Rule30PeriodTwoSingleCell

theorem table_cube : ∀ e ∈ table, cubeOK 16 [Rule30GateTrap.trapCodes] 0
    (min 1147 (16 + e.2)) (2 ^ (e.1 - 1)) e.2 = true := by
  intro e he
  simp only [table, List.mem_append] at he
  rcases he with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp tableA_cube e h
  · exact List.all_eq_true.mp tableB_cube e h
  · exact List.all_eq_true.mp tableC_cube e h
  · exact List.all_eq_true.mp tableD_cube e h
  · exact List.all_eq_true.mp tableE_cube e h
  · exact List.all_eq_true.mp tableF_cube e h
  · exact List.all_eq_true.mp tableG_cube e h
  · exact List.all_eq_true.mp tableH_cube e h

theorem cube17 : cubeOK 19 lock2Codes 0 (min 1147 (19 + 47)) (2 ^ 16) 47 = true := by decide +kernel
theorem cube33 : cubeOK 30 lock7Codes 0 (min 1147 (30 + 329)) (2 ^ 32) 329 = true := by
  decide +kernel
theorem cube86 : cubeOK 30 lock7Codes 3 (min 1147 (30 + 279)) (2 ^ 85) 279 = true := by
  decide +kernel
theorem cube97 : cubeOK 30 lock7Codes 5 (min 1147 (30 + 507)) (2 ^ 96) 507 = true := by
  decide +kernel

/-- **At most one black cell among `1..1147`.** -/
theorem atMostOne_prefix_dichotomy (R : Nat → Bool)
    (h1 : ∀ i j, 1 ≤ i → i ≤ 1147 → 1 ≤ j → j ≤ 1147 → R i = true → R j = true → i = j) :
    (∃ t0, t0 % 2 = 1 ∧ Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap) ∨
      EventuallyPeriodic (u R) := by
  by_cases hb : ∃ p, 1 ≤ p ∧ p ≤ 214 ∧ R p = true
  · obtain ⟨p, hp1, hp2, hpR⟩ := hb
    -- the prefix of `R` is that of the single cell `p`, up to `1147`
    have pref : ∀ m, m ≤ 1147 → ∀ i, i < m → R (i + 1) = (2 ^ (p - 1)).testBit i := by
      intro m hm i hi
      rw [Nat.testBit_two_pow]
      by_cases e : i + 1 = p
      · rw [e, hpR]; simp; omega
      · have : R (i + 1) = false := by
          cases hRi : R (i + 1)
          · rfl
          · exact absurd (h1 (i + 1) p (by omega) (by omega) hp1 (by omega) hRi hpR) e
        rw [this]; simp; omega
    have hmem : p ∈ List.range' 1 214 := List.mem_range'_1.mpr ⟨hp1, by omega⟩
    have hc := List.all_eq_true.mp coverage p hmem
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
    rcases hc with hl | ht
    · simp only [lockCells, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · obtain ⟨_, hw⟩ := cubeOK_sound cube17 R (pref _ (by decide))
        exact .inr (u_eventuallyPeriodic_of_lock (V := 18) (s0 := 23) lock2_ok (by decide) R
          (by decide) hw)
      · obtain ⟨_, hw⟩ := cubeOK_sound cube33 R (pref _ (by decide))
        exact .inr (u_eventuallyPeriodic_of_lock (V := 29) (s0 := 164) lock7_ok (by decide) R
          (by decide) hw)
      · obtain ⟨_, hw⟩ := cubeOK_sound cube86 R (pref _ (by decide))
        exact .inr (u_eventuallyPeriodic_of_lock (V := 29) (s0 := 139) lock7_ok (by decide) R
          (by decide) hw)
      · obtain ⟨_, hw⟩ := cubeOK_sound cube97 R (pref _ (by decide))
        exact .inr (u_eventuallyPeriodic_of_lock (V := 29) (s0 := 253) lock7_ok (by decide) R
          (by decide) hw)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h0, hw⟩ := cubeOK_sound (table_cube e he) R (pref _ (Nat.min_le_left _ _))
      exact .inl ⟨e.2, h0, hw⟩
  · refine .inl ⟨293, by decide, white_prefix_entry fun i hi1 hi2 => ?_⟩
    cases hRi : R i
    · rfl
    · exact absurd ⟨i, hi1, hi2, hRi⟩ hb

end Rule30PeriodTwoSingleCellPrefix
end Ruliology.CellularAutomata
