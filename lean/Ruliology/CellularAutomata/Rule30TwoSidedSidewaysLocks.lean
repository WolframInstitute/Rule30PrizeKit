module

public import Ruliology.CellularAutomata.Rule30SidewaysLinearWeight
public import Ruliology.CellularAutomata.Rule30SidewaysLocks
public import Ruliology.CellularAutomata.Rule30PeriodTwoSingleCellPrefix

/-!
# Rule 30: bounded-weight light cones, aligned even-phase sideways lock exclusions, and prefix-1147

This module builds on `Rule30SidewaysLinearWeight` (including
`evenPhaseWeightFloor_no_twoSided_oddGate`), `Rule30SidewaysLocks`, and
`Rule30PeriodTwoSingleCellPrefix` to prove unified `m`-parametric bounded-weight light-cone
propagation, aligned even-phase period-2 linear weight floors, and two-sided lock-exclusion bounds
for `Rule30Realization.evol x` with no support assumption on the right half `{p > 0}`.

1. Unified `m`-parametric bounded-weight light-cone propagation (`∀ B, T, m : Nat`, `m ≤ T`,
   arbitrary unbounded spatial span on `{p < 0}`):
   * `L_true_imp_lt_or_exists_close`: if `c` vanishes on `0 ..< m` (`m ≤ T`), any black cell at
     depth `k` after `T` steps of `Rule30DrivenLeft.L c s` satisfies `k + m < T` or lies within
     distance `T` of an initial black cell.
   * `hasAtMostBlack_L_step`: under a driver `c` vanishing on `0 ..< m` (`m ≤ T`),
     `HasAtMostBlack B s` evolves to `HasAtMostBlack ((T - m) + (2 * T + 1) * B)` at step `T`
     (`m = T` is the zero-driver case; `m = 0` is the arbitrary-driver case).
   * `hasAtMostBlack_evol_step`: two-sided counterpart moving the weight hypothesis of
     `Rule30SidewaysLinearWeight.bounded_left_weight_enters_trap001` and
     `bounded_left_weight_enters_trap011` from tick `t + 24` (resp. `t + 153`) to tick `t`:
     - `tick0_bounded_left_weight_enters_trap001`: for `N = 16 + (5 * (49 * B + 1) + 2) / 3`,
       `Drive (rightFilm x) false true false t N` and `HasAtMostBlack B (fun p => evol x t p)` at
       tick `t` force `InTrap trap001 (rightFilm x) (t + 3 * N)`.
     - `tick0_bounded_left_weight_enters_trap011`: for `N = 102 + (5 * (154 + 307 * B) + 2) / 3`,
       `Drive (rightFilm x) false true true t N` and `HasAtMostBlack B (fun p => evol x t p)` at
       tick `t` force `InTrap trap011 (rightFilm x) (t + 3 * N)`.

2. Aligned even-phase (`φ % 2 = 0`) period-2 linear weight envelopes and general two-sided
   `Rule30SidewaysLocks` exclusion:
   * `evol_right_eq_drv` couples the nonnegative half-line of `evol x` matching an arbitrary driver
     `c` on `0 .. H` with `Rule30Ether.drv c`; specializing to `altCol` gives `evol_altCol_winW_eq`
     and `evol_altCol_u_eq`.
   * `twoSided_no_lock_of_evenPhase_weightFloor`: for any certified `Rule30SidewaysLocks.lockCheck`
     lock whose complemented word satisfies a uniform aligned even-phase linear weight floor,
     entering class `k < p` at odd offset `2 * s0 + 1` with `HasAtMostBlack B` on `{p < 0}` at `t₀`
     breaks `altCol` within `2 * s0 + ((per * ((4 * s0 + 1) * B) + evenSlack) / minEvenWt + 1)`
     ticks.
   * Certified lock-word instances required by Section 3
     (`Rule30PeriodTwoSingleCellPrefix.lockCells`):
     - `lock2` (`word2 = [true, false]`, `q = 4, pre = 1, per = 7, minEvenWt = 3, evenSlack = 4`,
       matching the `3/7` slope of `Rule30PeriodTwoQuintupleExclusions.pureGap2_mass_law`, proved
       via `pairOrbit_weightFloor_of_cycle` and plain `decide`): `twoSided_no_lock2`.
     - `lock7` (`word7 = [false, true, false, true, false, false, false]`, `q = 14, pre = 1,
       per = 728, minEvenWt = 389, evenSlack = 12467`, proved via `pairOrbit_weightFloor_of_cycle`
       and linear `Nat` orbit-sum helpers with `decide +kernel` for `lock7_cycle`,
       `lock7_cycle_wt_check`, and `lock7_init_check`): `twoSided_no_lock7`.

3. Downstream corollary for `Rule30PeriodTwoSingleCellPrefix` (`1..1147`, `t_trap ≤ 1723`):
   * Combining `Rule30PeriodTwoSingleCell.white_prefix_entry`, `coverage`,
     `Rule30PeriodTwoSingleCellPrefix.table_cube`, `cube17`, `cube33`, `cube86`, `cube97`, and
     `twoSided_no_lock2` / `twoSided_no_lock7` excludes all four exterior lock branches (`p = 17`
     in `lock2`; `p = 33, 86, 97` in `lock7`) in `evol x` with no assumption beyond `1147`
     (`table_tick_le_1723_check` uses `decide +kernel`):
     - `bounded_left_weight_atMostOnePrefix1147_enters_trap` for
       `H = max 1723 (507 + (737464 * B + 12467) / 389)`.

Finite checks: `lock2_cycle`, `lock2_cycle_wt`, and `lock2_init` use plain `decide`; `lock7_cycle`,
`lock7_cycle_wt_check`, `lock7_init_check`, and `table_tick_le_1723_check` use `decide +kernel`,
plus small finite arithmetic/boolean side conditions closed by `decide`.
`Rule30DrivenLeft.no_periodic_column_of_bounded`, `Rule30SidewaysLocks.not_finSupp_Psi_of_lock`, and
`Rule30PeriodTwoSingleCellPrefix.atMostOne_prefix_dichotomy` give the qualitative `FinSupp`
counterparts; this module adds explicit tick deadlines linear in the left weight `B` for
`Rule30Realization.evol x` from an arbitrary tick `t₀`. General `Rule30PeriodTwoWidth13.RD` (for two
or more black cells on `1..1147`), `Q01`, `Q01Gap`, `CQ01`, `Left001`, `Left011`, eventual
periodicity, and Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

set_option Elab.async false

namespace Ruliology.CellularAutomata
namespace Rule30TwoSidedSidewaysLocks

open Rule30Jen Rule30DrivenLeft Rule30StripCertificates Rule30Ether
open Rule30Realization Rule30PeriodThreeCoupledEntry
open Rule30PeriodTwoCoupled Rule30PeriodTwoSideways Rule30SidewaysLocks
open Rule30PeriodThreeEntry Rule30PeriodThreeEntryTables Rule30DrivenLeftWeightEscape
open Rule30SidewaysPairCeilings Rule30SidewaysLinearWeight Rule30PeriodTwoPackedCube
open Rule30PeriodTwoSingleCell Rule30PeriodTwoSingleCellPrefix
open Rule30Popcount (popcount)
open Rule30PeriodTwoLadder (enc)
open Rule30PeriodTwoQuintupleExclusions (perStep)

/-! ### Section 1: Unified `m`-parametric bounded-weight light-cone propagation -/

/-- Radius-`T` integer neighborhood of `k₀` clipped to `Nat`, containing `2 * T + 1` entries. -/
private def ballNat (T k₀ : Nat) : List Nat :=
  (List.range (2 * T + 1)).map (fun d => k₀ + d - T)

private theorem ballNat_length (T k₀ : Nat) : (ballNat T k₀).length = 2 * T + 1 := by
  simp [ballNat]

private theorem mem_ballNat_of_close {T k₀ k : Nat} (h1 : k₀ ≤ k + T) (h2 : k ≤ k₀ + T) :
    k ∈ ballNat T k₀ := by
  unfold ballNat
  refine List.mem_map.mpr ⟨k + T - k₀, List.mem_range.mpr (by omega), by omega⟩

private theorem length_flatMap_ballNat (T : Nat) :
    ∀ l : List Nat, (l.flatMap (ballNat T)).length = (2 * T + 1) * l.length
  | [] => by simp
  | a :: as => by
    simp only [List.flatMap_cons, List.length_append, ballNat_length, length_flatMap_ballNat T as,
      List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- Unified light-cone membership lemma: if driver `c` vanishes on the first `m ≤ T` ticks, any
black cell at depth `k` at step `T` in `Rule30DrivenLeft.L c s` satisfies `k + m < T` or lies
within distance `T` of a black cell of the initial left half `s`. -/
theorem L_true_imp_lt_or_exists_close {c : Nat → Bool} {s : Int → Bool} :
    ∀ {T m k : Nat}, m ≤ T →
      (∀ j, j < m → c j = false) →
      Rule30DrivenLeft.L c s T (-((k + 1 : Nat) : Int)) = true →
      k + m < T ∨ ∃ k₀ : Nat, s (-((k₀ + 1 : Nat) : Int)) = true ∧ k₀ ≤ k + T ∧ k ≤ k₀ + T
  | 0, m, k, hm, _, h => by
      rw [L_zero (by omega)] at h
      exact .inr ⟨k, h, by omega, by omega⟩
  | T + 1, m, k, hm, hc, h => by
    by_cases hmT : m = T + 1
    · subst hmT
      have hsucc := L_succ (c := c) (s := s) (t := T) (p := -((k + 1 : Nat) : Int)) (by omega)
      rw [hsucc] at h
      have hc_prev : ∀ j, j < T → c j = false := fun j hj => hc j (by omega)
      have hp1 : -((k + 1 : Nat) : Int) - 1 = -(((k + 1) + 1 : Nat) : Int) := by omega
      cases hl : Rule30DrivenLeft.L c s T (-(((k + 1) + 1 : Nat) : Int)) with
      | true =>
        rcases L_true_imp_lt_or_exists_close (Nat.le_refl T) hc_prev hl with hlt | ⟨k₀, hs0, h1, h2⟩
        · omega
        · exact .inr ⟨k₀, hs0, by omega, by omega⟩
      | false =>
        cases hm' : Rule30DrivenLeft.L c s T (-((k + 1 : Nat) : Int)) with
        | true =>
          rcases L_true_imp_lt_or_exists_close (Nat.le_refl T) hc_prev hm' with
            hlt | ⟨k₀, hs0, h1, h2⟩
          · omega
          · exact .inr ⟨k₀, hs0, by omega, by omega⟩
        | false =>
          cases k with
          | zero =>
            have hr0 : -((0 + 1 : Nat) : Int) + 1 = 0 := by omega
            rw [hp1, hl, hm', hr0, L_col0, hc T (Nat.lt_succ_self T)] at h
            exact Bool.noConfusion h
          | succ k' =>
            have hr' : -(((k' + 1) + 1 : Nat) : Int) + 1 = -((k' + 1 : Nat) : Int) := by omega
            cases hr : Rule30DrivenLeft.L c s T (-((k' + 1 : Nat) : Int)) with
            | true =>
              rcases L_true_imp_lt_or_exists_close (Nat.le_refl T) hc_prev hr with
                hlt | ⟨k₀, hs0, h1, h2⟩
              · omega
              · exact .inr ⟨k₀, hs0, by omega, by omega⟩
            | false =>
              rw [hp1, hl, hm', hr', hr] at h
              exact Bool.noConfusion h
    · have hm_le : m ≤ T := by omega
      cases k with
      | zero => exact .inl (by omega)
      | succ k' =>
        have hsucc :=
          L_succ (c := c) (s := s) (t := T) (p := -(((k' + 1) + 1 : Nat) : Int)) (by omega)
        rw [hsucc] at h
        have hp1 : -(((k' + 1) + 1 : Nat) : Int) - 1 = -((((k' + 1) + 1) + 1 : Nat) : Int) := by
          omega
        have hr1 : -(((k' + 1) + 1 : Nat) : Int) + 1 = -((k' + 1 : Nat) : Int) := by omega
        cases hl : Rule30DrivenLeft.L c s T (-((((k' + 1) + 1) + 1 : Nat) : Int)) with
        | true =>
          rcases L_true_imp_lt_or_exists_close hm_le hc hl with hlt | ⟨k₀, hs0, h1, h2⟩
          · exact .inl (by omega)
          · exact .inr ⟨k₀, hs0, by omega, by omega⟩
        | false =>
          cases hm' : Rule30DrivenLeft.L c s T (-(((k' + 1) + 1 : Nat) : Int)) with
          | true =>
            rcases L_true_imp_lt_or_exists_close hm_le hc hm' with hlt | ⟨k₀, hs0, h1, h2⟩
            · exact .inl (by omega)
            · exact .inr ⟨k₀, hs0, by omega, by omega⟩
          | false =>
            cases hr : Rule30DrivenLeft.L c s T (-((k' + 1 : Nat) : Int)) with
            | true =>
              rcases L_true_imp_lt_or_exists_close hm_le hc hr with hlt | ⟨k₀, hs0, h1, h2⟩
              · exact .inl (by omega)
              · exact .inr ⟨k₀, hs0, by omega, by omega⟩
            | false =>
              rw [hp1, hl, hm', hr1, hr] at h
              exact Bool.noConfusion h

/-- Unified light-cone Hamming-weight bound: if the driver `c` vanishes on the first `m ≤ T` ticks,
`HasAtMostBlack B s` propagates to `HasAtMostBlack ((T - m) + (2 * T + 1) * B)` at step `T` with
no spatial support bound (`m = T` is the zero-driver case; `m = 0` is the arbitrary-driver case). -/
theorem hasAtMostBlack_L_step (c : Nat → Bool) {s : Int → Bool} {B T m : Nat}
    (hm : m ≤ T) (hwhite : ∀ j, j < m → c j = false) (hs : HasAtMostBlack B s) :
    HasAtMostBlack ((T - m) + (2 * T + 1) * B) (fun p => Rule30DrivenLeft.L c s T p) := by
  obtain ⟨pts, hlen, hpts⟩ := hs
  refine ⟨List.range (T - m) ++ pts.flatMap (ballNat T), ?_, fun k hk => ?_⟩
  · rw [List.length_append, List.length_range, length_flatMap_ballNat]
    have hmul : (2 * T + 1) * pts.length ≤ (2 * T + 1) * B := Nat.mul_le_mul_left (2 * T + 1) hlen
    omega
  · have hk' : Rule30DrivenLeft.L c s T (-((k + 1 : Nat) : Int)) = true := by
      rw [show -((k + 1 : Nat) : Int) = -1 - (k : Int) by omega]; exact hk
    rcases L_true_imp_lt_or_exists_close hm hwhite hk' with hlt | ⟨k₀, hs0, h1, h2⟩
    · exact List.mem_append_left _ (List.mem_range.mpr (by omega))
    · have hs0' : s (-1 - (k₀ : Int)) = true := by
        rw [show -1 - (k₀ : Int) = -((k₀ + 1 : Nat) : Int) by omega]; exact hs0
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k₀, hpts k₀ hs0',
        mem_ballNat_of_close h1 h2⟩)

/-- Unified two-sided light-cone Hamming-weight bound: if the effective boundary driver
`j ↦ evol x (t + j) 0 && evol x (t + j + 1) 0` vanishes across `0 ..< m` (`m ≤ T`), then
`HasAtMostBlack B` at tick `t` evolves to `HasAtMostBlack ((T - m) + (2 * T + 1) * B)` at tick
`t + T`. -/
theorem hasAtMostBlack_evol_step (x : Int → Bool)
    {B t T m : Nat} (hm : m ≤ T)
    (heff : ∀ j, j < m → (evol x (t + j) 0 && evol x (t + j + 1) 0) = false)
    (hleft : HasAtMostBlack B (fun p => evol x t p)) :
    HasAtMostBlack ((T - m) + (2 * T + 1) * B) (fun p => evol x (t + T) p) := by
  obtain ⟨pts, hlen, hpts⟩ :=
    hasAtMostBlack_L_step (fun j => evol x (t + j) 0 && evol x (t + j + 1) 0) hm heff hleft
  refine ⟨pts, hlen, fun k hk => hpts k ?_⟩
  dsimp only
  rwa [evol_left_eq_L_effective x t T (-1 - (k : Int)) (by omega)]

/-- Tick-`t` corollary of `Rule30SidewaysLinearWeight.bounded_left_weight_enters_trap001` moving the
left weight hypothesis from `t + 24` to `t`: given column `0` on `010` for
`N = 16 + (5 * (49 * B + 1) + 2) / 3` periods from `t` and at most `B` black cells on `{p < 0}` at
tick `t` (with no support assumption on either half-line), the right half enters `trap001` at tick
`t + 3 * N`. -/
theorem tick0_bounded_left_weight_enters_trap001 (x : Int → Bool)
    (B t : Nat)
    (hd : Drive (rightFilm x) false true false t (16 + (5 * (49 * B + 1) + 2) / 3))
    (hleft : HasAtMostBlack B (fun p => evol x t p)) :
    InTrap trap001 (rightFilm x) (t + 3 * (16 + (5 * (49 * B + 1) + 2) / 3)) := by
  have heff24 : ∀ j, j < 24 → (evol x (t + j) 0 && evol x (t + j + 1) 0) = false := by
    intro j hj
    let i := j / 3
    have hi : i < 16 + (5 * (49 * B + 1) + 2) / 3 := by omega
    obtain ⟨d0, _, d2⟩ := hd i hi
    have hrem : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have e0 : t + j = t + 3 * i := by omega
      rw [e0]
      change (rightFilm x (t + 3 * i) 0 && rightFilm x (t + 3 * i + 1) 0) = false
      rw [d0]; rfl
    · have e0 : t + j = t + 3 * i + 1 := by omega
      rw [e0]
      change (rightFilm x (t + 3 * i + 1) 0 && rightFilm x (t + 3 * i + 2) 0) = false
      rw [d2]; simp
    · have e0 : t + j = t + 3 * i + 2 := by omega
      rw [e0, show t + 3 * i + 2 + 1 = t + 3 * (i + 1) by omega]
      change (rightFilm x (t + 3 * i + 2) 0 && rightFilm x (t + 3 * (i + 1)) 0) = false
      rw [d2]; rfl
  have hleft24 : HasAtMostBlack (49 * B) (fun p => evol x (t + 24) p) := by
    simpa [show (24 - 24) + (2 * 24 + 1) * B = 49 * B by omega] using
      hasAtMostBlack_evol_step x (T := 24) (m := 24) (Nat.le_refl 24) heff24 hleft
  exact bounded_left_weight_enters_trap001 x (49 * B) t hd hleft24

/-- Tick-`t` corollary of `Rule30SidewaysLinearWeight.bounded_left_weight_enters_trap011` moving the
left weight hypothesis from `t + 153` to `t`: given column `0` on `011` for
`N = 102 + (5 * (154 + 307 * B) + 2) / 3` periods from `t` and at most `B` black cells on `{p < 0}`
at tick `t` (with no support assumption on either half-line), the right half enters `trap011` at
tick `t + 3 * N`. -/
theorem tick0_bounded_left_weight_enters_trap011 (x : Int → Bool)
    (B t : Nat)
    (hd : Drive (rightFilm x) false true true t (102 + (5 * (154 + 307 * B) + 2) / 3))
    (hleft : HasAtMostBlack B (fun p => evol x t p)) :
    InTrap trap011 (rightFilm x) (t + 3 * (102 + (5 * (154 + 307 * B) + 2) / 3)) := by
  have hleft153 : HasAtMostBlack (153 + 307 * B) (fun p => evol x (t + 153) p) := by
    simpa [show (153 - 0) + (2 * 153 + 1) * B = 153 + 307 * B by omega] using
      hasAtMostBlack_evol_step x (T := 153) (m := 0) (Nat.zero_le 153)
        (fun _ h => absurd h (Nat.not_lt_zero _)) hleft
  have hN : 102 + (5 * (153 + 307 * B + 1) + 2) / 3 =
      102 + (5 * (154 + 307 * B) + 2) / 3 := by
    congr 2; omega
  rw [← hN] at hd ⊢
  exact bounded_left_weight_enters_trap011 x (153 + 307 * B) t hd hleft153

/-! ### Section 2: Aligned even-phase (`φ % 2 = 0`) period-2 weight floors and lock exclusions -/

/-- General causal right-half coupling: whenever column `0` of `evol x` follows `c` across
`0 .. H` from `t₀`, the nonnegative half-line agrees with `Rule30Ether.drv c` for all `j ≤ H` and
all `p : Nat`, with no support assumption on `x`. -/
theorem evol_right_eq_drv (x : Int → Bool)
    {c : Nat → Bool} {t₀ H : Nat} (hc : ∀ j, j ≤ H → evol x (t₀ + j) 0 = c j) :
    ∀ j, j ≤ H → ∀ p : Nat, drv c (fun q => evol x t₀ (q : Int)) j p = evol x (t₀ + j) (p : Int)
  | 0, _, p => by
    cases p with
    | zero =>
      simp only [drv, ite_true]
      simpa [Nat.add_zero] using (hc 0 (Nat.zero_le H)).symm
    | succ q =>
      simp [drv]
  | j + 1, hj, p => by
    cases p with
    | zero =>
      simp only [drv]
      exact (hc (j + 1) hj).symm
    | succ q =>
      simp only [drv]
      have ih := evol_right_eq_drv x hc j (by omega)
      rw [ih q, ih (q + 1), ih (q + 2), show t₀ + (j + 1) = (t₀ + j) + 1 by omega]
      show rule (evol x (t₀ + j) (q : Int)) (evol x (t₀ + j) ((q + 1 : Nat) : Int))
          (evol x (t₀ + j) ((q + 2 : Nat) : Int)) =
        rule (evol x (t₀ + j) (((q + 1 : Nat) : Int) - 1)) (evol x (t₀ + j) ((q + 1 : Nat) : Int))
          (evol x (t₀ + j) (((q + 1 : Nat) : Int) + 1))
      rw [show ((q + 1 : Nat) : Int) - 1 = (q : Int) by omega,
        show ((q + 1 : Nat) : Int) + 1 = ((q + 2 : Nat) : Int) by omega]

/-- Under `altCol` on `0 .. H`, the width-`W` lock window `winW W` equals the actual two-sided slice
`evol x (t₀ + j) (1..W)` for every `j ≤ H`. -/
theorem evol_altCol_winW_eq (x : Int → Bool)
    {t₀ H W j : Nat} (halt : ∀ i, i ≤ H → evol x (t₀ + i) 0 = altCol i) (hj : j ≤ H) :
    winW W (fun q => evol x t₀ (q : Int)) j = seg (fun i => evol x (t₀ + j) (i + 1 : Int)) W := by
  unfold winW Rule30Ether.rowOf
  apply Rule30SidewaysLocks.seg_congr W
  intro i _
  simpa [Nat.zero_add] using evol_right_eq_drv x halt j hj (i + 1)

/-- Under `altCol` on `0 .. H`, `Rule30PeriodTwoSideways.u` equals column `1` of `evol x` at every
odd offset `2 * s + 1 ≤ H`. -/
theorem evol_altCol_u_eq (x : Int → Bool)
    {t₀ H s : Nat} (halt : ∀ i, i ≤ H → evol x (t₀ + i) 0 = altCol i) (hs : 2 * s + 1 ≤ H) :
    u (fun q => evol x t₀ (q : Int)) s = evol x (t₀ + (2 * s + 1)) 1 :=
  evol_right_eq_drv x halt (2 * s + 1) hs 1

private theorem not_getD_map_not :
    ∀ (l : List Bool) (i : Nat), i < l.length → (!((l.map (!·)).getD i false)) = l.getD i false
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: as, i + 1, hi => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact not_getD_map_not as i (by simpa using hi)

/-- General two-sided `Rule30SidewaysLocks` exclusion meta-theorem: if a certified lock
`lockCheck (V + 1) p word codes = true` has its complemented word certified by a uniform aligned
even-phase linear weight floor, `HasAtMostBlack B` holds on `{p < 0}` for `evol x t₀`, and the
`altCol`-driven window `winW (V + 1)` of the right half of `evol x t₀` is in class `k < p` at odd
offset `2 * s0 + 1`, then column `0` cannot maintain `altCol` through
`2 * s0 + ((per * ((4 * s0 + 1) * B) + evenSlack) / minEvenWt + 1)` ticks from `t₀`. -/
theorem twoSided_no_lock_of_evenPhase_weightFloor
    (x : Int → Bool)
    {V p per minEvenWt evenSlack : Nat} {word : List Bool} {codes : List (List Nat)}
    (hlen : word.length = p) (hp : 0 < p)
    (hlock : lockCheck (V + 1) p word codes = true)
    (hminPos : 0 < minEvenWt)
    (hfloor : ∀ k, k < p → ∀ H : Nat,
      minEvenWt * H ≤
        per * popcount (seedOfSeq (fun _ => false) H
          (fun t => targetP2OfOddBits (word.map (!·)) (t + 2 * k))) + evenSlack)
    {B t₀ s0 k : Nat} (hk : k < p)
    (hw : winW (V + 1) (fun q => evol x t₀ (q : Int)) (2 * s0 + 1) ∈ cls (V + 1) codes k)
    (hleft : HasAtMostBlack B (fun q => evol x t₀ q)) :
    ¬ ∀ j, j ≤ 2 * s0 + ((per * ((4 * s0 + 1) * B) + evenSlack) / minEvenWt + 1) →
      evol x (t₀ + j) 0 = altCol j := by
  intro halt
  let B' := (4 * s0 + 1) * B
  let H' := (per * B' + evenSlack) / minEvenWt + 1
  have halt_eq : ∀ j, j ≤ 2 * s0 + H' → evol x (t₀ + j) 0 = altCol j := halt
  have heff : ∀ j, j < 2 * s0 → (evol x (t₀ + j) 0 && evol x (t₀ + j + 1) 0) = false := by
    intro j hj
    have hj0 : j ≤ 2 * s0 + H' := Nat.le_trans (Nat.le_of_lt hj) (Nat.le_add_right _ _)
    have hj1 : j + 1 ≤ 2 * s0 + H' := Nat.le_trans hj (Nat.le_add_right _ _)
    rw [halt_eq j hj0, show t₀ + j + 1 = t₀ + (j + 1) by omega, halt_eq (j + 1) hj1]
    unfold altCol
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · simp [h0, show (j + 1) % 2 = 1 by omega]
    · simp [h1]
  have hleft' : HasAtMostBlack B' (fun q => evol x (t₀ + 2 * s0) q) := by
    have hstep :=
      hasAtMostBlack_evol_step x (T := 2 * s0) (m := 2 * s0) (Nat.le_refl _) heff hleft
    have hcoeff : (2 * s0 - 2 * s0) + (2 * (2 * s0) + 1) * B = B' := by
      dsimp only [B']; rw [Nat.sub_self, Nat.zero_add, show 2 * (2 * s0) = 4 * s0 by omega]
    rwa [hcoeff] at hstep
  have halt' : ∀ j, j ≤ H' → evol x ((t₀ + 2 * s0) + j) 0 = altCol j := by
    intro j hj
    rw [Nat.add_assoc, halt_eq (2 * s0 + j) (by omega)]
    unfold altCol
    rw [show (2 * s0 + j) % 2 = j % 2 by omega]
  have hmapLen : (word.map (!·)).length = p := by simp [hlen]
  obtain ⟨s, hs, hne⟩ :=
    evenPhaseWeightFloor_no_twoSided_oddGate x hmapLen hminPos hfloor B' (t₀ + 2 * s0) k hk halt'
      hleft'
  apply hne
  have hu := u_of_lock hlock hp (fun q => evol x t₀ (q : Int)) hk hw s
  have hs' : 2 * (s0 + s) + 1 ≤ 2 * s0 + H' := by
    have : 2 * s + 1 < H' := hs
    omega
  have hcol1 : evol x ((t₀ + 2 * s0) + (2 * s + 1)) 1 = u (fun q => evol x t₀ (q : Int)) (s0 + s) :=
    by
      rw [Nat.add_assoc, show 2 * s0 + (2 * s + 1) = 2 * (s0 + s) + 1 by omega]
      exact (evol_altCol_u_eq x halt_eq hs').symm
  rw [hcol1, hu, not_getD_map_not word ((k + s) % p) (by rw [hlen]; exact Nat.mod_lt _ hp)]

/-! #### 2.1 Certified lock word `lock2` (`word2 = [true, false]`, `q = 4, pre = 1, per = 7`) -/

/-- Period-2 column-`-1` target corresponding to `lock2` (`word2 = [true, false]`). -/
def targetP2Lock2 : Nat → Bool := targetP2OfOddBits (word2.map (!·))

private theorem lock2_cycle :
    iterPairStep 4 (1 + 7) (enc (fun _ => false) 4, enc targetP2Lock2 4) =
      iterPairStep 4 1 (enc (fun _ => false) 4, enc targetP2Lock2 4) := by
  decide

private theorem lock2_cycle_wt :
    ∀ k : Fin 2,
      3 ≤ orbitBitSum 4 (2 * k.val)
        (iterPairStep 4 1 (enc (fun _ => false) 4, enc targetP2Lock2 4)) 7 := by
  decide

private theorem lock2_init :
    ∀ k : Fin 2, ∀ H : Fin 9,
      3 * H.val ≤ 7 * orbitBitSum 4 (2 * k.val)
        (enc (fun _ => false) 4, enc targetP2Lock2 4) H.val + 4 := by
  decide

/-- Aligned even-phase (`φ ∈ {0, 2}`) linear weight floor for `targetP2Lock2`
(`3 * H ≤ 7 * pop + 4`), matching the `3/7` slope of
`Rule30PeriodTwoQuintupleExclusions.pureGap2_mass_law` across both aligned even phases. -/
theorem lock2_evenPhase_weight_floor (k : Nat) (hk : k < 2) (H : Nat) :
    3 * H ≤ 7 * popcount (seedOfSeq (fun _ => false) H (fun t => targetP2Lock2 (t + 2 * k))) + 4 :=
  pairOrbit_weightFloor_of_cycle 4 (2 * k) 1 7 3 4 (fun _ => false) targetP2Lock2
    (by decide) (by omega) (by decide) (fun _ => rfl)
    (targetP2OfOddBits_periodic (word2.map (!·)))
    lock2_cycle (lock2_cycle_wt ⟨k, hk⟩)
    (fun H' hH' => lock2_init ⟨k, hk⟩ ⟨H', by omega⟩) H

/-- General two-sided exclusion of `Rule30SidewaysLocks.lock2` entry at odd offset `2 * s0 + 1`. -/
theorem twoSided_no_lock2 (x : Int → Bool)
    {B t₀ s0 k : Nat} (hk : k < 2)
    (hw : winW 19 (fun q => evol x t₀ (q : Int)) (2 * s0 + 1) ∈ cls 19 lock2Codes k)
    (hleft : HasAtMostBlack B (fun q => evol x t₀ q)) :
    ¬ ∀ j, j ≤ 2 * s0 + ((7 * ((4 * s0 + 1) * B) + 4) / 3 + 1) →
      evol x (t₀ + j) 0 = altCol j :=
  twoSided_no_lock_of_evenPhase_weightFloor x (V := 18) (p := 2) (by decide) (by decide)
    lock2_ok (by decide) lock2_evenPhase_weight_floor hk hw hleft

/-! #### 2.2 Certified lock word `lock7` (`q = 14, pre = 1, per = 728`) -/

/-- Period-2 column-`-1` target corresponding to `lock7`. -/
def targetP2Lock7 : Nat → Bool := targetP2OfOddBits (word7.map (!·))

private theorem orbitBitSum_step_shift (q φ : Nat) (st : Nat × Nat) (n : Nat) :
    orbitBitSum q φ st (n + 1) =
      (if st.2.testBit φ then 1 else 0) + orbitBitSum q φ (perStep q st) n := by
  rw [Nat.add_comm n 1, orbitBitSum_add q φ st 1 n]
  change (0 + if st.2.testBit φ then 1 else 0) + orbitBitSum q φ (perStep q st) n = _
  rw [Nat.zero_add]

private def orbitBitSumAcc (q φ : Nat) : Nat → Nat × Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, st, acc =>
    orbitBitSumAcc q φ n (perStep q st) (acc + if st.2.testBit φ then 1 else 0)

private theorem orbitBitSumAcc_eq (q φ : Nat) :
    ∀ (n : Nat) (st : Nat × Nat) (acc : Nat),
      orbitBitSumAcc q φ n st acc = acc + orbitBitSum q φ st n
  | 0, _, acc => by simp [orbitBitSumAcc, orbitBitSum]
  | n + 1, st, acc => by
    unfold orbitBitSumAcc
    rw [orbitBitSumAcc_eq q φ n (perStep q st), orbitBitSum_step_shift]
    cases hb : st.2.testBit φ <;> simp <;> omega

private def checkOrbitFloorInit (q φ w S per : Nat) : Nat → Nat → Nat × Nat → Nat → Bool
  | 0, _, _, _ => true
  | steps + 1, H, st, acc =>
    let acc' := acc + if st.2.testBit φ then 1 else 0
    decide (w * (H + 1) ≤ per * acc' + S) &&
      checkOrbitFloorInit q φ w S per steps (H + 1) (perStep q st) acc'

private theorem checkOrbitFloorInit_sound (q φ w S per : Nat) :
    ∀ (steps H : Nat) (st : Nat × Nat) (acc : Nat),
      checkOrbitFloorInit q φ w S per steps H st acc = true →
      ∀ d, 1 ≤ d → d ≤ steps →
        w * (H + d) ≤ per * (acc + orbitBitSum q φ st d) + S
  | 0, _, _, _, _, d, hd1, hd2 => by omega
  | steps + 1, H, st, acc, h, d, hd1, hd2 => by
    unfold checkOrbitFloorInit at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero =>
        rw [orbitBitSum_step_shift]
        simpa [orbitBitSum] using h.1
      | succ d'' =>
        have ih := checkOrbitFloorInit_sound q φ w S per steps (H + 1) (perStep q st)
          (acc + if st.2.testBit φ then 1 else 0) h.2 (d'' + 1) (by omega) (by omega)
        rw [orbitBitSum_step_shift,
          show H + (d'' + 1 + 1) = (H + 1) + (d'' + 1) by omega]
        cases hb : st.2.testBit φ <;> simp [hb] at ih ⊢
        · exact ih
        · rwa [Nat.add_assoc acc 1 _] at ih

private theorem lock7_cycle :
    iterPairStep 14 (1 + 728) (enc (fun _ => false) 14, enc targetP2Lock7 14) =
      iterPairStep 14 1 (enc (fun _ => false) 14, enc targetP2Lock7 14) := by
  decide +kernel

private theorem lock7_cycle_wt_check :
    ∀ k : Fin 7,
      389 ≤ orbitBitSumAcc 14 (2 * k.val) 728
        (iterPairStep 14 1 (enc (fun _ => false) 14, enc targetP2Lock7 14)) 0 := by
  decide +kernel

private theorem lock7_init_check :
    ∀ k : Fin 7,
      checkOrbitFloorInit 14 (2 * k.val) 389 12467 728 729 0
        (enc (fun _ => false) 14, enc targetP2Lock7 14) 0 = true := by
  decide +kernel

/-- Aligned even-phase linear weight floor for `targetP2Lock7`
(`389 * H ≤ 728 * pop + 12467`). -/
theorem lock7_evenPhase_weight_floor (k : Nat) (hk : k < 7) (H : Nat) :
    389 * H ≤
      728 * popcount (seedOfSeq (fun _ => false) H (fun t => targetP2Lock7 (t + 2 * k))) + 12467 :=
  by
    refine pairOrbit_weightFloor_of_cycle 14 (2 * k) 1 728 389 12467 (fun _ => false) targetP2Lock7
      (by decide) (by omega) (by decide) (fun _ => rfl)
      (targetP2OfOddBits_periodic (word7.map (!·))) lock7_cycle ?_ ?_ H
    · have h := lock7_cycle_wt_check ⟨k, hk⟩
      rwa [orbitBitSumAcc_eq, Nat.zero_add] at h
    · intro H' hH'
      cases H' with
      | zero => simp [orbitBitSum]
      | succ d =>
        have h := checkOrbitFloorInit_sound 14 (2 * k) 389 12467 728 729 0
          (enc (fun _ => false) 14, enc targetP2Lock7 14) 0 (lock7_init_check ⟨k, hk⟩)
          (d + 1) (by omega) (by omega)
        simpa [Nat.zero_add] using h

/-- General two-sided exclusion of `Rule30SidewaysLocks.lock7` entry at odd offset `2 * s0 + 1`. -/
theorem twoSided_no_lock7 (x : Int → Bool)
    {B t₀ s0 k : Nat} (hk : k < 7)
    (hw : winW 30 (fun q => evol x t₀ (q : Int)) (2 * s0 + 1) ∈ cls 30 lock7Codes k)
    (hleft : HasAtMostBlack B (fun q => evol x t₀ q)) :
    ¬ ∀ j, j ≤ 2 * s0 + ((728 * ((4 * s0 + 1) * B) + 12467) / 389 + 1) →
      evol x (t₀ + j) 0 = altCol j :=
  twoSided_no_lock_of_evenPhase_weightFloor x (V := 29) (p := 7) (by decide) (by decide)
    lock7_ok (by decide) lock7_evenPhase_weight_floor hk hw hleft

/-! ### Section 3: Corollary for `Rule30PeriodTwoSingleCellPrefix` (`1..1147`, `≤ 1723`) -/

private theorem table_tick_le_1723_check :
    Rule30PeriodTwoSingleCell.table.all (fun e => decide (e.2 ≤ 1723)) = true := by
  decide +kernel

/-- Every trap entry tick in `Rule30PeriodTwoSingleCell.table` is at most `1723`. -/
theorem table_tick_le_1723 : ∀ e ∈ Rule30PeriodTwoSingleCell.table, e.2 ≤ 1723 := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp table_tick_le_1723_check e he)

/-- Downstream corollary pairing the prefix-1147 case analysis of `Rule30PeriodTwoSingleCellPrefix`
directly with `twoSided_no_lock2` and `twoSided_no_lock7` (qualitative `FinSupp` counterparts are
`Rule30PeriodTwoSingleCellPrefix.atMostOne_prefix_dichotomy` and
`Rule30SidewaysLocks.not_finSupp_Psi_of_lock`):
for any `Rule30Realization.evol x` and any `B, t₀ : Nat`, let
`H = max 1723 (507 + (737464 * B + 12467) / 389)`. If `{p < 0}` at `t₀` has at most `B` black
cells, columns `1..1147` at `t₀` have at most one black cell (with no assumption on columns beyond
`1147`), and column `0` matches `altCol` through `H` ticks from `t₀`, then all four lock branches
(`p ∈ {17, 33, 86, 97}`) are excluded and `evol x` enters `Rule30GateTrap.trap` at an odd offset
`t_trap ≤ 1723`. -/
theorem bounded_left_weight_atMostOnePrefix1147_enters_trap
    (x : Int → Bool) (B t₀ : Nat)
    (hleft : HasAtMostBlack B (fun q => evol x t₀ q))
    (h1 : ∀ i j : Nat, 1 ≤ i → i ≤ 1147 → 1 ≤ j → j ≤ 1147 →
      evol x t₀ (i : Int) = true → evol x t₀ (j : Int) = true → i = j)
    (halt : ∀ j, j ≤ max 1723 (507 + (737464 * B + 12467) / 389) →
      evol x (t₀ + j) 0 = altCol j) :
    ∃ t_trap, t_trap ≤ 1723 ∧ t_trap % 2 = 1 ∧
      seg (fun i => evol x (t₀ + t_trap) (i + 1 : Int)) 16 ∈ Rule30GateTrap.trap := by
  let R : Nat → Bool := fun q => evol x t₀ (q : Int)
  by_cases hb : ∃ p, 1 ≤ p ∧ p ≤ 214 ∧ R p = true
  · obtain ⟨p, hp1, hp2, hpR⟩ := hb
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
    · exfalso
      simp only [lockCells, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · obtain ⟨_, hw⟩ := cubeOK_sound cube17 R (pref _ (by decide))
        have hno := twoSided_no_lock2 x (s0 := 23) (k := 0) (by decide) hw hleft
        apply hno
        intro j hj
        exact halt j (by omega)
      · obtain ⟨_, hw⟩ := cubeOK_sound cube33 R (pref _ (by decide))
        have hno := twoSided_no_lock7 x (s0 := 164) (k := 0) (by decide) hw hleft
        apply hno
        intro j hj
        exact halt j (by omega)
      · obtain ⟨_, hw⟩ := cubeOK_sound cube86 R (pref _ (by decide))
        have hno := twoSided_no_lock7 x (s0 := 139) (k := 3) (by decide) hw hleft
        apply hno
        intro j hj
        exact halt j (by omega)
      · obtain ⟨_, hw⟩ := cubeOK_sound cube97 R (pref _ (by decide))
        have hno := twoSided_no_lock7 x (s0 := 253) (k := 5) (by decide) hw hleft
        apply hno
        intro j hj
        exact halt j (by omega)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h0, hw⟩ := cubeOK_sound (table_cube e he) R (pref _ (Nat.min_le_left _ _))
      have hle : e.2 ≤ 1723 := table_tick_le_1723 e he
      have hwin_eq := evol_altCol_winW_eq x halt (W := 16) (j := e.2) (by omega)
      refine ⟨e.2, hle, h0, ?_⟩
      rwa [← hwin_eq]
  · have hwhite : ∀ i, 1 ≤ i → i ≤ 214 → R i = false := by
      intro i hi1 hi2
      cases hRi : R i
      · rfl
      · exact absurd ⟨i, hi1, hi2, hRi⟩ hb
    have hw : winW 16 R 293 ∈ Rule30GateTrap.trap := white_prefix_entry hwhite
    have hwin_eq := evol_altCol_winW_eq x halt (W := 16) (j := 293) (by omega)
    refine ⟨293, by decide, by decide, ?_⟩
    rwa [← hwin_eq]

end Rule30TwoSidedSidewaysLocks
end Ruliology.CellularAutomata
