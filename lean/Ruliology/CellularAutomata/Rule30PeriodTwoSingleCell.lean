module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellA
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellB
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellC
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellD
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellE
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellF
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellG
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoSingleCellH

/-!
# The right dichotomy `RD` for right halves with at most one black cell

`RD` (`Rule30PeriodTwoWidth13.RD`, open) asks that every finitely supported right half driven by the
alternating column either enters `Rule30GateTrap.trap` at an odd tick or has an eventually periodic
column `1` at the white ticks. The kit proves the empty case (`Rule30GateTrap.entry_empty`, tick `293`).

* `white_prefix_entry`: every right half that is white on the cells `1..214`, whatever it does
  further right, has its window in the trap at tick `293`. This is the ternary light cone of the
  empty half's entry (`Rule30LockCube.check`); the light cone alone would need `309` cells.
* `single_entry`: the right half whose only black cell is `p` enters the trap, except for
  `p ∈ {17, 33, 86, 97}`, which enter `lock2` (at tick `47`) and `lock7` (at ticks `329`, `279`,
  `507`) of `Rule30SidewaysLocks`. The cells `p ≤ 214` are kernel checks of the exact packed row;
  the cells `p > 214` are white on `1..214`.
* `lock_cells_avoid_trap`: those four never enter the trap, so the periodic branch is needed.
* `atMostOne_dichotomy`: the conclusion of `RD` for every right half with at most one black cell.
  `atMostOne_RD_shape` states it in the exact form of `RD`.

Nothing here proves `RD`, `CQ01` or excludes period 2.
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodTwoSingleCell

open Rule30StripCertificates Rule30Ether Rule30PeriodTwoCoupled Rule30SidewaysLocks
open Rule30PeriodTwoSingleCellCheck Rule30PeriodTwoSideways Rule30Jen

/-! ## The white prefix -/

theorem white_check :
    Rule30LockPrefixCertificates.Rule30LockCube.check
      (fun w => Rule30GateTrap.trap.contains w) 16 293 214 0 = true := by
  decide +kernel

/-- **White prefix.** A right half white on `1..214` has its window in the trap at tick `293`. -/
theorem white_prefix_entry {R : Nat → Bool} (h : ∀ i, 1 ≤ i → i ≤ 214 → R i = false) :
    Rule30GateTrap.win R 293 ∈ Rule30GateTrap.trap := by
  have hc := Rule30LockPrefixCertificates.Rule30LockCube.check_sound white_check R
    (fun i hi => by rw [h (i + 1) (by omega) (by omega)]; simp)
  exact List.contains_iff_mem.mp hc

/-! ## Single black cells -/

def table : List (Nat × Nat) :=
  tableA ++ tableB ++ tableC ++ tableD ++ tableE ++ tableF ++ tableG ++ tableH

theorem table_ok : ∀ e ∈ table, trapOK e.1 e.2 = true := by
  intro e he
  simp only [table, List.mem_append] at he
  rcases he with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact List.all_eq_true.mp tableA_ok e h
  · exact List.all_eq_true.mp tableB_ok e h
  · exact List.all_eq_true.mp tableC_ok e h
  · exact List.all_eq_true.mp tableD_ok e h
  · exact List.all_eq_true.mp tableE_ok e h
  · exact List.all_eq_true.mp tableF_ok e h
  · exact List.all_eq_true.mp tableG_ok e h
  · exact List.all_eq_true.mp tableH_ok e h

def lockCells : List Nat := [17, 33, 86, 97]

theorem coverage :
    (List.range' 1 214).all (fun p => lockCells.contains p || (table.map Prod.fst).contains p)
      = true := by
  decide +kernel

theorem lock17 : lockOK 19 lock2Codes 0 17 47 = true := by decide +kernel
theorem lock33 : lockOK 30 lock7Codes 0 33 329 = true := by decide +kernel
theorem lock86 : lockOK 30 lock7Codes 3 86 279 = true := by decide +kernel
theorem lock97 : lockOK 30 lock7Codes 5 97 507 = true := by decide +kernel

theorem one_white (p : Nat) (hp : 214 < p) : ∀ i, 1 ≤ i → i ≤ 214 → one p i = false := by
  intro i _ hi; unfold one; simp; omega

theorem per17 : EventuallyPeriodic (u (one 17)) :=
  u_eventuallyPeriodic_of_lock (V := 18) (s0 := 23) lock2_ok (by decide) _ (by decide)
    (lockOK_sound (by decide) lock17).2
theorem per33 : EventuallyPeriodic (u (one 33)) :=
  u_eventuallyPeriodic_of_lock (V := 29) (s0 := 164) lock7_ok (by decide) _ (by decide)
    (lockOK_sound (by decide) lock33).2
theorem per86 : EventuallyPeriodic (u (one 86)) :=
  u_eventuallyPeriodic_of_lock (V := 29) (s0 := 139) lock7_ok (by decide) _ (by decide)
    (lockOK_sound (by decide) lock86).2
theorem per97 : EventuallyPeriodic (u (one 97)) :=
  u_eventuallyPeriodic_of_lock (V := 29) (s0 := 253) lock7_ok (by decide) _ (by decide)
    (lockOK_sound (by decide) lock97).2

/-- **Single black cell.** Every right half with exactly one black cell enters the trap at an odd
tick, or (for `p = 17, 33, 86, 97`) enters a kit lock, so its column `1` is eventually periodic. -/
theorem single_entry (p : Nat) (hp : 1 ≤ p) :
    (∃ t0, t0 % 2 = 1 ∧ Rule30GateTrap.win (one p) t0 ∈ Rule30GateTrap.trap) ∨
      EventuallyPeriodic (u (one p)) := by
  by_cases big : 214 < p
  · exact .inl ⟨293, by decide, white_prefix_entry (one_white p big)⟩
  have hmem : p ∈ List.range' 1 214 := List.mem_range'_1.mpr ⟨hp, by omega⟩
  have hc := List.all_eq_true.mp coverage p hmem
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
  rcases hc with hl | ht
  · simp only [lockCells, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact .inr per17
    · exact .inr per33
    · exact .inr per86
    · exact .inr per97
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact .inl ⟨e.2, trapOK_sound hp (table_ok e he)⟩

/-! ## The four lock cells never enter the trap -/

theorem avoid_of_word {R : Nat → Bool} (h2 : ∀ N, ∃ s, N ≤ s ∧ u R s = true ∧ u R (s + 2) = true) :
    ∀ t0, t0 % 2 = 1 → Rule30GateTrap.win R t0 ∉ Rule30GateTrap.trap :=
  fun t0 h0 => not_mem_trap_of_recurring_two_gap h2 t0 h0

theorem lock_cells_avoid_trap : ∀ p ∈ lockCells, ∀ t0, t0 % 2 = 1 →
    Rule30GateTrap.win (one p) t0 ∉ Rule30GateTrap.trap := by
  intro p hp
  simp only [lockCells, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · have hu := u_of_lock (V := 18) (s0 := 23) lock2_ok (by decide) (one 17) (k := 0) (by decide)
      (lockOK_sound (by decide) lock17).2
    refine avoid_of_word fun N => ⟨23 + 2 * N, by omega, ?_, ?_⟩
    · rw [hu]; simp [word2]
    · rw [show 23 + 2 * N + 2 = 23 + (2 * N + 2) by omega, hu]
      simp [word2, show (2 * N + 2) % 2 = 0 by omega]
  · have hu := u_of_lock (V := 29) (s0 := 164) lock7_ok (by decide) (one 33) (k := 0) (by decide)
      (lockOK_sound (by decide) lock33).2
    refine avoid_of_word fun N => ⟨164 + (7 * N + 1), by omega, ?_, ?_⟩
    · rw [hu, show (0 + (7 * N + 1)) % 7 = 1 by omega]; rfl
    · rw [show 164 + (7 * N + 1) + 2 = 164 + (7 * N + 3) by omega, hu,
        show (0 + (7 * N + 3)) % 7 = 3 by omega]; rfl
  · have hu := u_of_lock (V := 29) (s0 := 139) lock7_ok (by decide) (one 86) (k := 3) (by decide)
      (lockOK_sound (by decide) lock86).2
    refine avoid_of_word fun N => ⟨139 + (7 * N + 5), by omega, ?_, ?_⟩
    · rw [hu, show (3 + (7 * N + 5)) % 7 = 1 by omega]; rfl
    · rw [show 139 + (7 * N + 5) + 2 = 139 + (7 * N + 7) by omega, hu,
        show (3 + (7 * N + 7)) % 7 = 3 by omega]; rfl
  · have hu := u_of_lock (V := 29) (s0 := 253) lock7_ok (by decide) (one 97) (k := 5) (by decide)
      (lockOK_sound (by decide) lock97).2
    refine avoid_of_word fun N => ⟨253 + (7 * N + 3), by omega, ?_, ?_⟩
    · rw [hu, show (5 + (7 * N + 3)) % 7 = 1 by omega]; rfl
    · rw [show 253 + (7 * N + 3) + 2 = 253 + (7 * N + 5) by omega, hu,
        show (5 + (7 * N + 5)) % 7 = 3 by omega]; rfl

/-! ## At most one black cell -/

/-- The driven half sees `R` only at the cells `p ≥ 1`. -/
theorem drv_congr {R S : Nat → Bool} (h : ∀ i, 1 ≤ i → R i = S i) :
    ∀ t p, drv altCol R t p = drv altCol S t p := by
  intro t
  induction t with
  | zero =>
    intro p
    cases p with
    | zero => rfl
    | succ q => simp only [drv]; exact h (q + 1) (by omega)
  | succ t ih =>
    intro p
    cases p with
    | zero => rfl
    | succ q => simp only [drv, ih]

/-- **At most one black cell.** Every right half with at most one black cell (among the cells
`p ≥ 1`; cell `0` is the driven column) enters the trap at an odd tick or has an eventually
periodic column `1`. No finiteness is assumed: with no black cell the half is empty. -/
theorem atMostOne_dichotomy (R : Nat → Bool)
    (h1 : ∀ i j, 1 ≤ i → 1 ≤ j → R i = true → R j = true → i = j) :
    (∃ t0, t0 % 2 = 1 ∧ Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap) ∨
      EventuallyPeriodic (u R) := by
  by_cases hb : ∃ p, 1 ≤ p ∧ p ≤ 214 ∧ R p = true
  · obtain ⟨p, hp1, _, hpR⟩ := hb
    have agree : ∀ i, 1 ≤ i → R i = one p i := by
      intro i hi
      unfold one
      by_cases e : i = p
      · subst e; simp [hpR]
      · have : R i = false := by
          cases hRi : R i
          · rfl
          · exact absurd (h1 i p hi hp1 hRi hpR) e
        simp [this, e]
    have hd := drv_congr agree
    have hwin : ∀ t, Rule30GateTrap.win R t = Rule30GateTrap.win (one p) t := by
      intro t; unfold Rule30GateTrap.win; rw [show drv altCol R = drv altCol (one p) from
        funext fun t => funext fun q => hd t q]
    have hu : u R = u (one p) := funext fun s => hd _ _
    rcases single_entry p hp1 with ⟨t0, h0, hw⟩ | hper
    · exact .inl ⟨t0, h0, by rw [hwin]; exact hw⟩
    · exact .inr (by rw [hu]; exact hper)
  · refine .inl ⟨293, by decide, white_prefix_entry fun i hi1 hi2 => ?_⟩
    cases hRi : R i
    · rfl
    · exact absurd ⟨i, hi1, hi2, hRi⟩ hb

/-- `atMostOne_dichotomy` in the exact shape of `Rule30PeriodTwoWidth13.RD`, restricted to right
halves with at most one black cell. -/
theorem atMostOne_RD_shape : ∀ R : Nat → Bool, Rule30ZeroBoundary.FinSupp R →
    (∀ i j, 1 ≤ i → 1 ≤ j → R i = true → R j = true → i = j) →
    (∃ t0, t0 % 2 = 1 ∧ Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap) ∨
      EventuallyPeriodic (Rule30PeriodTwoSideways.u R) :=
  fun R _ h1 => atMostOne_dichotomy R h1

end Rule30PeriodTwoSingleCell
end Ruliology.CellularAutomata
