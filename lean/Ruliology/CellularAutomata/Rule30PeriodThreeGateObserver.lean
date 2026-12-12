module

public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30EtherThreeSharpSlope

/-!
# One column shows the period-three gate traps

Beside a column that repeats `001` or `011`, `Rule30PeriodThreeEntry` defines the gate traps
`trap001` (1,195 windows of fourteen cells) and `trap011` (691 windows of fourteen cells),
shows that both traps are closed (`closed_001`, `closed_011`), and proves that every right
half either enters the trap or keeps a constant gate from tick 26 beside `001` and a white
gate from tick 155 beside `011` (`enters_or_constant_001`, `enters_or_constant_011`).

This module establishes the period-three counterpart of `Rule30GateObserver`: a single reading
or adjacent colour change in column `1` certifies entry into `trap001` or `trap011` within a
fixed horizon, for every Rule 30 history and every right half of arbitrary support.

* Finite-horizon one-column observers (`transition_enters_001`, `half_transition_enters_001`,
  `half_transition_stays_001`, `black_enters_011`, `half_black_enters_011`,
  `half_black_stays_011`): over 17 periods (51 ticks) of `001` drive from gate tick `t`, a
  single colour change `F (t + 27) 1 ≠ F (t + 24) 1` forces `InTrap trap001 F (t + 51)`.
  Over 102 periods (306 ticks) of `011` drive from gate tick `t`, a single black reading
  `F (t + 153) 1 = true` forces `InTrap trap011 F (t + 306)`.
* Exact bidirectional characterizations (`enter_iff_change_from_001`,
  `enter_iff_late_change_001`, `enter_iff_black_from_011`, `enter_iff_late_black_011`):
  for every right half `R` (of arbitrary finite or infinite support) and phase `φ`, entry
  into `trap001` holds if and only if column `1` changes colour between two consecutive gate
  ticks from `K` on (for any `K ≥ 24`, in particular `K = 26`); entry into `trap011` holds if
  and only if column `1` reads black at some gate tick from `K` on (for any `K ≥ 153`, in
  particular `K = 155`).
* Constant-horizon observers on the single-cell pattern (`singleton_observer_001`,
  `singleton_observer_001_phase0`, `singleton_observer_011`, `singleton_observer_011_phase0`):
  when the observed gate signal is present, `52` ticks of `001` (phase `0`) or `306` ticks of
  `011` (phase `0`) from any age `a` place the 14-cell right window into `trap001` or
  `trap011`, independent of `a`. These conditional `O(1)` gate-change/black observers apply to
  independent right halves without using the white west half, contrasting with the unconditional
  white-west coupled slope-1 entry bounds in `Rule30PeriodThreeCoupled001.centre_001_coupled`,
  `Rule30PeriodThreeCoupledEntry.centre_011_coupled`, and
  `Rule30PeriodThreeCoupledEntry.coupled_no_eventual_constant_gate_011`.
* Single-reading impossibility, least uniform post-entry delays, settling witnesses, and burn-in necessity:
  no single reading rejects outside `trap001` and accepts after entry (`no_single_reading_classifier_001`).
  After entry, the exact uniform delays are 5 periods for a transition or black reading in
  `trap001` (`uniform_transition_delay_001`, `uniform_black_delay_001`), 4 periods for a white
  reading in `trap001` (`uniform_white_delay_001`), and 1 period for a black reading in
  `trap011` (`uniform_black_delay_011`), while `trap011` admits no uniform delay for white
  readings or transitions (`no_uniform_white_delay_011`, `no_uniform_transition_delay_011`).
  Finite-support witnesses `8738` beside `001` and `whiteEtherPrefix64` beside `011` stay
  outside the trap for four periods after the triggering signal before entering
  (`post_transition_outside_four_periods_001`, `post_black_outside_four_periods_011`).
  Finally, pulling back the endless exceptional front of `Rule30EtherThreeSharpSlope` by one
  step shows an infinite right half beside `001` with a gate change at `t = 0 → 3` that stays
  outside `trap001` at every gate tick (`early_transition_never_enters_001`; `Rule30EtherThreeSharpSlope.stays_001` already gives a half that never enters, and this one also changes its gate at `0 → 3`), so the burn-in
  hypothesis in `enter_iff_late_change_001` cannot be dropped.

Built on `Rule30PeriodThreeEntry` and `Rule30EtherThreeSharpSlope` (which import
`Rule30Certificates.PeriodThreeEntry`); the finite witness checks in this module run directly
in the Lean kernel via `decide +kernel`. `Left001`, `Left011`, `C3s001`, `C3w w011`, eventual
period three, and the Rule 30 Prize problems remain open.
-/

@[expose] public section

set_option maxRecDepth 10000

namespace Ruliology.CellularAutomata.Rule30PeriodThreeGateObserver

open Rule30Jen Rule30Ether Rule30EtherThree Rule30EtherThreeErosion Rule30StripCertificates
open Rule30PeriodThreeEntryTables Rule30PeriodThreeEntry

/-! ### Finite-horizon one-column trap-entry observers -/

/-- Over 17 periods (51 ticks) of `001` drive from gate tick `t`, a single colour change in
column `1` between `t + 24` and `t + 27` forces the 14-cell window into `trap001` at `t + 51`. -/
theorem transition_enters_001 {F : Nat → Nat → Bool} (hF : IsR30 F) {t : Nat}
    (hd : Drive F false true false t 17) (hchg : F (t + 27) 1 ≠ F (t + 24) 1) :
    InTrap trap001 F (t + 51) := by
  apply Classical.byContradiction
  intro no
  have hd' : Drive F false true false t (16 + 1) := hd
  have no' : ¬ InTrap trap001 F (t + 3 * (16 + 1)) := by
    simpa [show t + 3 * (16 + 1) = t + 51 by omega] using no
  rcases outside_001 hF hd' no' with h | h
  · have h0 := cell_of_code (h 0 (by omega)) (j := 0) (by omega)
    have h1 := cell_of_code (h 1 (by omega)) (j := 0) (by omega)
    rw [show t + 24 + 3 * 0 = t + 24 by omega] at h0
    rw [show t + 24 + 3 * 1 = t + 27 by omega] at h1
    exact hchg (h1.trans h0.symm)
  · have h0 := cell_of_code (h 0 (by omega)) (j := 0) (by omega)
    have h1 := cell_of_code (h 1 (by omega)) (j := 0) (by omega)
    rw [show t + 24 + 3 * 0 = t + 24 by omega] at h0
    rw [show t + 24 + 3 * 1 = t + 27 by omega] at h1
    exact hchg (h1.trans h0.symm)

/-- For any right half `R` (of arbitrary finite or infinite support), phase `φ`, and gate tick
`s ≥ 24` beside `001`, a gate colour change from `s` to `s + 3` puts the window into `trap001`
at `s + 27`. -/
theorem half_transition_enters_001 {R : Nat → Bool} {φ s : Nat}
    (hs : 24 ≤ s) (hg : (s + φ) % 3 = 1)
    (hchg : half w001 R φ (s + 3) 1 ≠ half w001 R φ s 1) :
    InTrap trap001 (half w001 R φ) (s + 27) := by
  have ht : ((s - 24) + φ) % 3 = 1 % 3 := by omega
  have hd : Drive (half w001 R φ) false true false (s - 24) 17 :=
    drive_half (w := w001) (R := R) (φ := φ) (t := s - 24) (g := 1) ht 17
  have hchg' : half w001 R φ ((s - 24) + 27) 1 ≠ half w001 R φ ((s - 24) + 24) 1 := by
    rwa [show s - 24 + 27 = s + 3 by omega, show s - 24 + 24 = s by omega]
  have htrap := transition_enters_001 (half_isR30 w001 R φ) hd hchg'
  rwa [show s - 24 + 51 = s + 27 by omega] at htrap

/-- Once triggered by a gate change at `s ≥ 24` beside `001`, the window stays in `trap001` at
every subsequent gate tick `s + 27 + 3 * n`. -/
theorem half_transition_stays_001 {R : Nat → Bool} {φ s : Nat}
    (hs : 24 ≤ s) (hg : (s + φ) % 3 = 1)
    (hchg : half w001 R φ (s + 3) 1 ≠ half w001 R φ s 1) (n : Nat) :
    InTrap trap001 (half w001 R φ) (s + 27 + 3 * n) :=
  Rule30PeriodThreeEntry.stays_001 (by omega) (half_transition_enters_001 hs hg hchg) n

/-- Over 102 periods (306 ticks) of `011` drive from gate tick `t`, a single black reading in
column `1` at `t + 153` forces the 14-cell window into `trap011` at `t + 306`. -/
theorem black_enters_011 {F : Nat → Nat → Bool} (hF : IsR30 F) {t : Nat}
    (hd : Drive F false true true t 102) (hb : F (t + 153) 1 = true) :
    InTrap trap011 F (t + 306) := by
  apply Classical.byContradiction
  intro no
  have hd' : Drive F false true true t (102 + 0) := hd
  have no' : ¬ InTrap trap011 F (t + 3 * (102 + 0)) := by
    simpa [show t + 3 * (102 + 0) = t + 306 by omega] using no
  have h := outside_011 hF hd' no' 0 (Nat.le_refl 0)
  have h0 := cell_of_code h (j := 0) (by omega)
  rw [show t + 153 + 3 * 0 = t + 153 by omega, hb] at h0
  exact Bool.noConfusion (h0.trans (by decide : (142378952 : Nat).testBit 0 = false))

/-- For any right half `R` (of arbitrary finite or infinite support), phase `φ`, and gate tick
`s ≥ 153` beside `011`, a black gate reading at `s` puts the window into `trap011` at
`s + 153`. -/
theorem half_black_enters_011 {R : Nat → Bool} {φ s : Nat}
    (hs : 153 ≤ s) (hg : (s + φ) % 3 = 0)
    (hb : half w011 R φ s 1 = true) :
    InTrap trap011 (half w011 R φ) (s + 153) := by
  have ht : ((s - 153) + φ) % 3 = 0 % 3 := by omega
  have hd : Drive (half w011 R φ) false true true (s - 153) 102 :=
    drive_half (w := w011) (R := R) (φ := φ) (t := s - 153) (g := 0) ht 102
  have hb' : half w011 R φ ((s - 153) + 153) 1 = true := by
    rwa [show s - 153 + 153 = s by omega]
  have htrap := black_enters_011 (half_isR30 w011 R φ) hd hb'
  rwa [show s - 153 + 306 = s + 153 by omega] at htrap

/-- Once triggered by a black gate reading at `s ≥ 153` beside `011`, the window stays in
`trap011` at every subsequent gate tick `s + 153 + 3 * n`. -/
theorem half_black_stays_011 {R : Nat → Bool} {φ s : Nat}
    (hs : 153 ≤ s) (hg : (s + φ) % 3 = 0)
    (hb : half w011 R φ s 1 = true) (n : Nat) :
    InTrap trap011 (half w011 R φ) (s + 153 + 3 * n) :=
  Rule30PeriodThreeEntry.stays_011 (by omega) (half_black_enters_011 hs hg hb) n

/-! ### Exact bidirectional one-column trap-entry characterizations -/

private theorem trap001_has_change_within_five {R : Nat → Bool} {φ a : Nat}
    (ha : (a + φ) % 3 = 1) (hin : InTrap trap001 (half w001 R φ) a) :
    ∃ i, i < 5 ∧ gate (half w001 R φ) a (i + 1) ≠ gate (half w001 R φ) a i := by
  apply Classical.byContradiction
  intro no
  have eqStep (i : Nat) (hi : i < 5) : gate (half w001 R φ) a (i + 1) = gate (half w001 R φ) a i :=
    Classical.not_not.mp fun hne => no ⟨i, hi, hne⟩
  have h1 : gate (half w001 R φ) a 1 = gate (half w001 R φ) a 0 := eqStep 0 (by omega)
  have h2 : gate (half w001 R φ) a 2 = gate (half w001 R φ) a 0 := (eqStep 1 (by omega)).trans h1
  have h3 : gate (half w001 R φ) a 3 = gate (half w001 R φ) a 0 := (eqStep 2 (by omega)).trans h2
  have h4 : gate (half w001 R φ) a 4 = gate (half w001 R φ) a 0 := (eqStep 3 (by omega)).trans h3
  have h5 : gate (half w001 R φ) a 5 = gate (half w001 R φ) a 0 := (eqStep 4 (by omega)).trans h4
  cases h0 : gate (half w001 R φ) a 0
  · refine avoids_001 ha hin (v := [false, false, false, false, false, false]) (by decide) 0 ?_
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4, h5]
  · refine avoids_001 ha hin (v := [true, true, true, true, true]) (by decide) 0 ?_
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4]

private theorem trap011_has_black_within_one {R : Nat → Bool} {φ a : Nat}
    (ha : (a + φ) % 3 = 0) (hin : InTrap trap011 (half w011 R φ) a) :
    ∃ i, i ≤ 1 ∧ gate (half w011 R φ) a i = true := by
  apply Classical.byContradiction
  intro no
  have hw0 : gate (half w011 R φ) a 0 = false := by
    cases e : gate (half w011 R φ) a 0
    · rfl
    · exact absurd ⟨0, by omega, e⟩ no
  have hw1 : gate (half w011 R φ) a 1 = false := by
    cases e : gate (half w011 R φ) a 1
    · rfl
    · exact absurd ⟨1, by omega, e⟩ no
  refine avoids_011 ha hin (v := [false, false]) (by decide) 0 ?_
  intro k hk
  have : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases this with rfl | rfl <;> simp [hw0, hw1]

/-- For any cutoff `K ≥ 24`, a right half beside `001` enters `trap001` at some gate tick if
and only if column `1` changes colour between two consecutive gate ticks at or after `K`. -/
theorem enter_iff_change_from_001 (R : Nat → Bool) (φ K : Nat) (hK : 24 ≤ K) :
    (∃ t, (t + φ) % 3 = 1 ∧ InTrap trap001 (half w001 R φ) t) ↔
      (∃ s, K ≤ s ∧ (s + φ) % 3 = 1 ∧ half w001 R φ (s + 3) 1 ≠ half w001 R φ s 1) := by
  constructor
  · rintro ⟨t, ht, hin⟩
    have hinLate : InTrap trap001 (half w001 R φ) (t + 3 * K) :=
      Rule30PeriodThreeEntry.stays_001 ht hin K
    obtain ⟨i, -, hchg⟩ := trap001_has_change_within_five (a := t + 3 * K) (by omega) hinLate
    refine ⟨t + 3 * K + 3 * i, by omega, by omega, ?_⟩
    simpa [gate, show t + 3 * K + 3 * (i + 1) = t + 3 * K + 3 * i + 3 by omega] using hchg
  · rintro ⟨s, hs, hg, hchg⟩
    exact ⟨s + 27, by omega, half_transition_enters_001 (by omega) hg hchg⟩

/-- Exact bidirectional one-column trap-entry characterization beside `001` at the burn-in
threshold `26` of `Rule30PeriodThreeEntry.enters_or_constant_001`. -/
theorem enter_iff_late_change_001 (R : Nat → Bool) (φ : Nat) :
    (∃ t, (t + φ) % 3 = 1 ∧ InTrap trap001 (half w001 R φ) t) ↔
      (∃ s, 26 ≤ s ∧ (s + φ) % 3 = 1 ∧ half w001 R φ (s + 3) 1 ≠ half w001 R φ s 1) :=
  enter_iff_change_from_001 R φ 26 (by omega)

/-- For any cutoff `K ≥ 153`, a right half beside `011` enters `trap011` at some gate tick if
and only if column `1` reads black at some gate tick at or after `K`. -/
theorem enter_iff_black_from_011 (R : Nat → Bool) (φ K : Nat) (hK : 153 ≤ K) :
    (∃ t, (t + φ) % 3 = 0 ∧ InTrap trap011 (half w011 R φ) t) ↔
      (∃ s, K ≤ s ∧ (s + φ) % 3 = 0 ∧ half w011 R φ s 1 = true) := by
  constructor
  · rintro ⟨t, ht, hin⟩
    have hinLate : InTrap trap011 (half w011 R φ) (t + 3 * K) :=
      Rule30PeriodThreeEntry.stays_011 ht hin K
    obtain ⟨i, -, hb⟩ := trap011_has_black_within_one (a := t + 3 * K) (by omega) hinLate
    refine ⟨t + 3 * K + 3 * i, by omega, by omega, ?_⟩
    exact hb
  · rintro ⟨s, hs, hg, hb⟩
    exact ⟨s + 153, by omega, half_black_enters_011 (by omega) hg hb⟩

/-- Exact bidirectional one-column trap-entry characterization beside `011` at the burn-in
threshold `155` of `Rule30PeriodThreeEntry.enters_or_constant_011`. -/
theorem enter_iff_late_black_011 (R : Nat → Bool) (φ : Nat) :
    (∃ t, (t + φ) % 3 = 0 ∧ InTrap trap011 (half w011 R φ) t) ↔
      (∃ s, 155 ≤ s ∧ (s + φ) % 3 = 0 ∧ half w011 R φ s 1 = true) :=
  enter_iff_black_from_011 R φ 155 (by omega)

/-! ### Age-independent constant-horizon observers on the single-cell pattern -/

private theorem drive_trueRight_001 {a φ t0 : Nat} (ht0 : (t0 + φ) % 3 = 1)
    (clock : ∀ j, j < t0 + 51 → cell (a + j) 0 = wordAt3 w001 (j + φ)) :
    Drive trueRight false true false (a + t0) 17 := by
  intro i hi
  refine ⟨?_, ?_, ?_⟩
  · have h := clock (t0 + 3 * i) (by omega)
    have ew : wordAt3 w001 (t0 + 3 * i + φ) = false := by
      unfold wordAt3; rw [show (t0 + 3 * i + φ) % 3 = 1 by omega]; rfl
    show cell (a + t0 + 3 * i) 0 = false
    rw [show a + t0 + 3 * i = a + (t0 + 3 * i) by omega, h, ew]
  · have h := clock (t0 + 3 * i + 1) (by omega)
    have ew : wordAt3 w001 (t0 + 3 * i + 1 + φ) = true := by
      unfold wordAt3; rw [show (t0 + 3 * i + 1 + φ) % 3 = 2 by omega]; rfl
    show cell (a + t0 + 3 * i + 1) 0 = true
    rw [show a + t0 + 3 * i + 1 = a + (t0 + 3 * i + 1) by omega, h, ew]
  · have h := clock (t0 + 3 * i + 2) (by omega)
    have ew : wordAt3 w001 (t0 + 3 * i + 2 + φ) = false := by
      unfold wordAt3; rw [show (t0 + 3 * i + 2 + φ) % 3 = 0 by omega]; rfl
    show cell (a + t0 + 3 * i + 2) 0 = false
    rw [show a + t0 + 3 * i + 2 = a + (t0 + 3 * i + 2) by omega, h, ew]

private theorem drive_trueRight_011 {a φ t0 : Nat} (ht0 : (t0 + φ) % 3 = 0)
    (clock : ∀ j, j < t0 + 306 → cell (a + j) 0 = wordAt3 w011 (j + φ)) :
    Drive trueRight false true true (a + t0) 102 := by
  intro i hi
  refine ⟨?_, ?_, ?_⟩
  · have h := clock (t0 + 3 * i) (by omega)
    have ew : wordAt3 w011 (t0 + 3 * i + φ) = false := by
      unfold wordAt3; rw [show (t0 + 3 * i + φ) % 3 = 0 by omega]; rfl
    show cell (a + t0 + 3 * i) 0 = false
    rw [show a + t0 + 3 * i = a + (t0 + 3 * i) by omega, h, ew]
  · have h := clock (t0 + 3 * i + 1) (by omega)
    have ew : wordAt3 w011 (t0 + 3 * i + 1 + φ) = true := by
      unfold wordAt3; rw [show (t0 + 3 * i + 1 + φ) % 3 = 1 by omega]; rfl
    show cell (a + t0 + 3 * i + 1) 0 = true
    rw [show a + t0 + 3 * i + 1 = a + (t0 + 3 * i + 1) by omega, h, ew]
  · have h := clock (t0 + 3 * i + 2) (by omega)
    have ew : wordAt3 w011 (t0 + 3 * i + 2 + φ) = true := by
      unfold wordAt3; rw [show (t0 + 3 * i + 2 + φ) % 3 = 2 by omega]; rfl
    show cell (a + t0 + 3 * i + 2) 0 = true
    rw [show a + t0 + 3 * i + 2 = a + (t0 + 3 * i + 2) by omega, h, ew]

/-- Age-independent observer on the single-cell pattern beside `001`: if the center column
matches `wordAt3 w001 (j + φ)` for `j < t0 + 51` from age `a` (with `(t0 + φ) % 3 = 1`) and
column `1` changes colour between `a + t0 + 24` and `a + t0 + 27`, then the 14 cells right of
the center at `a + t0 + 51` lie in `trap001`. -/
theorem singleton_observer_001 (a φ t0 : Nat) (ht0 : (t0 + φ) % 3 = 1)
    (clock : ∀ j, j < t0 + 51 → cell (a + j) 0 = wordAt3 w001 (j + φ))
    (hchg : cell (a + t0 + 27) 1 ≠ cell (a + t0 + 24) 1) :
    InTrap trap001 trueRight (a + t0 + 51) :=
  transition_enters_001 trueRight_isR30 (drive_trueRight_001 ht0 clock) hchg

/-- Phase-0 specialization of `singleton_observer_001`: a fixed 52-tick window (`0..51`) from
any age `a` suffices once column `1` changes colour between `a + 25` and `a + 28`. -/
theorem singleton_observer_001_phase0 (a : Nat)
    (clock : ∀ j, j < 52 → cell (a + j) 0 = wordAt3 w001 j)
    (hchg : cell (a + 28) 1 ≠ cell (a + 25) 1) :
    InTrap trap001 trueRight (a + 52) := by
  have h := singleton_observer_001 a 0 1 (by decide)
    (fun j hj => by simpa using clock j (by omega))
    (by simpa [Nat.add_assoc] using hchg)
  simpa [Nat.add_assoc] using h

/-- Age-independent observer on the single-cell pattern beside `011`: if the center column
matches `wordAt3 w011 (j + φ)` for `j < t0 + 306` from age `a` (with `(t0 + φ) % 3 = 0`) and
column `1` is black at `a + t0 + 153`, then the 14 cells right of the center at `a + t0 + 306`
lie in `trap011`. -/
theorem singleton_observer_011 (a φ t0 : Nat) (ht0 : (t0 + φ) % 3 = 0)
    (clock : ∀ j, j < t0 + 306 → cell (a + j) 0 = wordAt3 w011 (j + φ))
    (hb : cell (a + t0 + 153) 1 = true) :
    InTrap trap011 trueRight (a + t0 + 306) :=
  black_enters_011 trueRight_isR30 (drive_trueRight_011 ht0 clock) hb

/-- Phase-0 specialization of `singleton_observer_011`: a fixed 306-tick window (`0..305`) from
any age `a` suffices once column `1` is black at `a + 153`. -/
theorem singleton_observer_011_phase0 (a : Nat)
    (clock : ∀ j, j < 306 → cell (a + j) 0 = wordAt3 w011 j)
    (hb : cell (a + 153) 1 = true) :
    InTrap trap011 trueRight (a + 306) := by
  have h := singleton_observer_011 a 0 0 (by decide)
    (fun j hj => by simpa using clock j (by omega))
    (by simpa using hb)
  simpa using h

/-! ### Finite packed-row bridge and pure ether right halves -/

/-- The finitely supported right half whose cells `1, 2, ...` are the binary digits of `x`. -/
def finite (x : Nat) (p : Nat) : Bool := x.testBit (p - 1)

/-- The aligned period-three ether right half starting at ether column `j0` and phase `φ`. -/
def etherHalf (j0 φ : Nat) (p : Nat) : Bool := ether3 (j0 + p) φ

/-- Support bound for `finite x` whenever `x < 2 ^ D`. -/
theorem finite_white_of_lt {x D : Nat} (hx : x < 2 ^ D) {p : Nat} (hp : D < p) :
    finite x p = false := by
  unfold finite
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))

/-- Packed 14-cell window of `finite x` beside `001` (gate phase `φ = 1`) at gate tick `3 * i`. -/
theorem finite_code_001 (x i : Nat) :
    code (half w001 (finite x) 1) (3 * i) 14 = rows false true false x i % 2 ^ 14 := by
  have h := fits_rows (half_isR30 w001 (finite x) 1)
    (drive_half (w := w001) (R := finite x) (φ := 1) (t := 0) (g := 1) (by decide) i)
    (code_row w001 x 1 (14 + 3 * i)) i (Nat.le_refl i)
  simpa [wordAt3, w001] using (code_of_fits h (n := 14) (by omega)).symm

/-- Gate bit of `finite x` beside `001` (gate phase `φ = 1`) at period `i`. -/
theorem finite_gate_001 (x i : Nat) :
    gate (half w001 (finite x) 1) 0 i = (rows false true false x i).testBit 0 := by
  have h := fits_rows (half_isR30 w001 (finite x) 1)
    (drive_half (w := w001) (R := finite x) (φ := 1) (t := 0) (g := 1) (by decide) i)
    (code_row w001 x 1 (1 + 3 * i)) i (Nat.le_refl i)
  simpa [gate, wordAt3, w001] using (h 0 (by omega)).symm

/-- Packed 14-cell window of `finite x` beside `011` (gate phase `φ = 0`) at gate tick `3 * i`. -/
theorem finite_code_011 (x i : Nat) :
    code (half w011 (finite x) 0) (3 * i) 14 = rows false true true x i % 2 ^ 14 := by
  have h := fits_rows (half_isR30 w011 (finite x) 0)
    (drive_half (w := w011) (R := finite x) (φ := 0) (t := 0) (g := 0) (by decide) i)
    (code_row w011 x 0 (14 + 3 * i)) i (Nat.le_refl i)
  simpa [wordAt3, w011] using (code_of_fits h (n := 14) (by omega)).symm

/-- Gate bit of `finite x` beside `011` (gate phase `φ = 0`) at period `i`. -/
theorem finite_gate_011 (x i : Nat) :
    gate (half w011 (finite x) 0) 0 i = (rows false true true x i).testBit 0 := by
  have h := fits_rows (half_isR30 w011 (finite x) 0)
    (drive_half (w := w011) (R := finite x) (φ := 0) (t := 0) (g := 0) (by decide) i)
    (code_row w011 x 0 (1 + 3 * i)) i (Nat.le_refl i)
  simpa [gate, wordAt3, w011] using (h 0 (by omega)).symm

/-- An aligned `12 × 3` ether right half evolves as the pure ether at every tick and column. -/
theorem half_etherHalf {w : List Bool} {j0 : Nat} (al : ∀ ψ, ether3 j0 ψ = wordAt3 w ψ)
    (φ t p : Nat) :
    half w (etherHalf j0 φ) φ t p = ether3 (j0 + p) (t + φ) := by
  induction t generalizing p with
  | zero =>
    cases p with
    | zero =>
      rw [half_zero, Nat.add_zero, Nat.zero_add, ← al]
    | succ p =>
      rw [half, drv_init _ _ _ (by omega), Nat.zero_add]
      rfl
  | succ t ih =>
    cases p with
    | zero =>
      rw [half_zero, ← al]
      rfl
    | succ p =>
      rw [half_isR30, ih p, ih (p + 1), ih (p + 2), show t + 1 + φ = (t + φ) + 1 by omega]
      rw [ether3_rule (j0 + (p + 1)) (t + φ)]
      congr 1
      exact ether3_congr (by omega) rfl

private theorem code_etherHalf {w : List Bool} {j0 : Nat} (al : ∀ ψ, ether3 j0 ψ = wordAt3 w ψ)
    (φ t g : Nat) (hg : (t + φ) % 3 = g % 3) :
    code (half w (etherHalf j0 φ) φ) t 14 = code (fun _ p => ether3 (j0 + p) g) 0 14 := by
  unfold code
  congr 1
  apply Rule30Ether.seg_congr
  intro i _
  rw [half_etherHalf al φ t (i + 1)]
  exact ether3_congr rfl hg

/-! ### Single-reading impossibility and exact uniform post-entry delays -/

private theorem seed126_in_trap001 : InTrap trap001 (half w001 (finite 126) 1) 0 := by
  unfold InTrap
  rw [show (0 : Nat) = 3 * 0 by rfl, finite_code_001]
  decide +kernel

private theorem seed126_white_five :
    ∀ i : Fin 5, gate (half w001 (finite 126) 1) 0 i.val = false := by
  intro i
  rw [finite_gate_001]
  exact (by decide +kernel : ∀ k : Fin 5, (rows false true false 126 k.val).testBit 0 = false) i

private theorem seed63_in_trap001 : InTrap trap001 (half w001 (finite 63) 1) 0 := by
  unfold InTrap
  rw [show (0 : Nat) = 3 * 0 by rfl, finite_code_001]
  decide +kernel

private theorem seed63_black_four :
    ∀ i : Fin 4, gate (half w001 (finite 63) 1) 0 i.val = true := by
  intro i
  rw [finite_gate_001]
  exact (by decide +kernel : ∀ k : Fin 4, (rows false true false 63 k.val).testBit 0 = true) i

private theorem seed34_in_trap011 : InTrap trap011 (half w011 (finite 34) 0) 0 := by
  unfold InTrap
  rw [show (0 : Nat) = 3 * 0 by rfl, finite_code_011]
  decide +kernel

private theorem seed34_white_zero :
    gate (half w011 (finite 34) 0) 0 0 = false := by
  rw [finite_gate_011]
  decide +kernel

/-- No 1-reading gate predicate can reject every late reading outside `trap001` and accept some
reading within a uniform delay after entry into `trap001`. -/
theorem no_single_reading_classifier_001 :
    ¬ ∃ f : Bool → Bool,
      (∀ R φ s, 26 ≤ s → (s + φ) % 3 = 1 → ¬ InTrap trap001 (half w001 R φ) s →
        f (half w001 R φ s 1) = false) ∧
      (∃ d, ∀ R φ a, (a + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) a →
        ∃ i, i ≤ d ∧ f (gate (half w001 R φ) a i) = true) := by
  rintro ⟨f, reject, d, accept⟩
  have al0 : ∀ ψ, ether3 0 ψ = wordAt3 w001 ψ :=
    aligned3_spec (w := w001) (j0 := 0) (s := 0) (by decide)
  have al1 : ∀ ψ, ether3 1 ψ = wordAt3 w001 ψ :=
    aligned3_spec (w := w001) (j0 := 1) (s := 0) (by decide)
  have out0 : ¬ InTrap trap001 (half w001 (etherHalf 0 0) 0) 28 := by
    unfold InTrap
    rw [code_etherHalf al0 0 28 1 (by decide)]
    decide +kernel
  have out1 : ¬ InTrap trap001 (half w001 (etherHalf 1 0) 0) 28 := by
    unfold InTrap
    rw [code_etherHalf al1 0 28 1 (by decide)]
    decide +kernel
  have hf0 : f false = false := by
    have r := reject (etherHalf 0 0) 0 28 (by decide) (by decide) out0
    rw [half_etherHalf al0 0 28 1,
      ether3_congr (j := 0 + 1) (j' := 1) (φ := 28 + 0) (φ' := 1) (by decide) (by decide),
      (by decide : ether3 1 1 = false)] at r
    exact r
  have hf1 : f true = false := by
    have r := reject (etherHalf 1 0) 0 28 (by decide) (by decide) out1
    rw [half_etherHalf al1 0 28 1,
      ether3_congr (j := 1 + 1) (j' := 2) (φ := 28 + 0) (φ' := 1) (by decide) (by decide),
      (by decide : ether3 2 1 = true)] at r
    exact r
  obtain ⟨i, -, hi⟩ := accept (finite 126) 1 0 (by decide) seed126_in_trap001
  cases e : gate (half w001 (finite 126) 1) 0 i <;> rw [e] at hi
  · exact Bool.noConfusion (hf0.symm.trans hi)
  · exact Bool.noConfusion (hf1.symm.trans hi)

/-- Exact uniform post-entry transition delay beside `001`: every window in `trap001` changes
its gate colour within `d` periods if and only if `5 ≤ d`. -/
theorem uniform_transition_delay_001 (d : Nat) :
    (∀ (R : Nat → Bool) (φ a : Nat), (a + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) a →
      ∃ i, i + 1 ≤ d ∧ gate (half w001 R φ) a (i + 1) ≠ gate (half w001 R φ) a i) ↔ 5 ≤ d := by
  constructor
  · intro h
    obtain ⟨i, hi, hne⟩ := h (finite 126) 1 0 (by decide) seed126_in_trap001
    apply Nat.le_of_not_lt
    intro small
    have h0 := seed126_white_five ⟨i, by omega⟩
    have h1 := seed126_white_five ⟨i + 1, by omega⟩
    exact hne (h1.trans h0.symm)
  · intro hd R φ a ha hin
    obtain ⟨i, hi, hne⟩ := trap001_has_change_within_five ha hin
    exact ⟨i, by omega, hne⟩

/-- Exact uniform post-entry black-reading delay beside `001`: every window in `trap001` reads
a black gate within `d` periods if and only if `5 ≤ d`. -/
theorem uniform_black_delay_001 (d : Nat) :
    (∀ (R : Nat → Bool) (φ a : Nat), (a + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) a →
      ∃ i, i ≤ d ∧ gate (half w001 R φ) a i = true) ↔ 5 ≤ d := by
  constructor
  · intro h
    obtain ⟨i, hi, hb⟩ := h (finite 126) 1 0 (by decide) seed126_in_trap001
    apply Nat.le_of_not_lt
    intro small
    have hw := seed126_white_five ⟨i, by omega⟩
    exact Bool.noConfusion (hw.symm.trans hb)
  · intro hd R φ a ha hin
    apply Classical.byContradiction
    intro no
    have hw (k : Nat) (hk : k < 6) : gate (half w001 R φ) a k = false := by
      cases e : gate (half w001 R φ) a k
      · rfl
      · exact absurd ⟨k, by omega, e⟩ no
    refine avoids_001 ha hin (v := [false, false, false, false, false, false]) (by decide) 0 ?_
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa using hw _ (by omega)

/-- Exact uniform post-entry white-reading delay beside `001`: every window in `trap001` reads
a white gate within `d` periods if and only if `4 ≤ d`. -/
theorem uniform_white_delay_001 (d : Nat) :
    (∀ (R : Nat → Bool) (φ a : Nat), (a + φ) % 3 = 1 → InTrap trap001 (half w001 R φ) a →
      ∃ i, i ≤ d ∧ gate (half w001 R φ) a i = false) ↔ 4 ≤ d := by
  constructor
  · intro h
    obtain ⟨i, hi, hw⟩ := h (finite 63) 1 0 (by decide) seed63_in_trap001
    apply Nat.le_of_not_lt
    intro small
    have hb := seed63_black_four ⟨i, by omega⟩
    exact Bool.noConfusion (hb.symm.trans hw)
  · intro hd R φ a ha hin
    apply Classical.byContradiction
    intro no
    have hb (k : Nat) (hk : k < 5) : gate (half w001 R φ) a k = true := by
      cases e : gate (half w001 R φ) a k
      · exact absurd ⟨k, by omega, e⟩ no
      · rfl
    refine avoids_001 ha hin (v := [true, true, true, true, true]) (by decide) 0 ?_
    intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simpa using hb _ (by omega)

/-- Exact uniform post-entry black-reading delay beside `011`: every window in `trap011` reads
a black gate within `d` periods if and only if `1 ≤ d`. -/
theorem uniform_black_delay_011 (d : Nat) :
    (∀ (R : Nat → Bool) (φ a : Nat), (a + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) a →
      ∃ i, i ≤ d ∧ gate (half w011 R φ) a i = true) ↔ 1 ≤ d := by
  constructor
  · intro h
    obtain ⟨i, hi, hb⟩ := h (finite 34) 0 0 (by decide) seed34_in_trap011
    apply Nat.le_of_not_lt
    intro small
    have hz : i = 0 := by omega
    subst hz
    exact Bool.noConfusion (seed34_white_zero.symm.trans hb)
  · intro hd R φ a ha hin
    obtain ⟨i, hi, hb⟩ := trap011_has_black_within_one ha hin
    exact ⟨i, by omega, hb⟩

private theorem blackEther011_in_trap :
    InTrap trap011 (half w011 (etherHalf 2 0) 0) 0 := by
  have al2 : ∀ ψ, ether3 2 ψ = wordAt3 w011 ψ :=
    aligned3_spec (w := w011) (j0 := 2) (s := 0) (by decide)
  unfold InTrap
  rw [code_etherHalf al2 0 0 0 (by decide)]
  decide +kernel

private theorem blackEther011_gate_true (i : Nat) :
    gate (half w011 (etherHalf 2 0) 0) 0 i = true := by
  have al2 : ∀ ψ, ether3 2 ψ = wordAt3 w011 ψ :=
    aligned3_spec (w := w011) (j0 := 2) (s := 0) (by decide)
  unfold gate
  rw [half_etherHalf al2 0 (0 + 3 * i) 1]
  rw [ether3_congr (j := 2 + 1) (j' := 3) (φ := 0 + 3 * i + 0) (φ' := 0) (by omega) (by omega)]
  decide

/-- On arbitrary right halves in `trap011`, no uniform finite bound forces a white gate
reading: the aligned black-gate `12 × 3` ether (`j0 = 2`, window `4345 ∈ trap011`) reads
black at every gate tick. -/
theorem no_uniform_white_delay_011 :
    ¬ ∃ d, ∀ (R : Nat → Bool) (φ a : Nat), (a + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) a →
      ∃ i, i ≤ d ∧ gate (half w011 R φ) a i = false := by
  rintro ⟨d, h⟩
  obtain ⟨i, -, hw⟩ := h (etherHalf 2 0) 0 0 (by decide) blackEther011_in_trap
  exact Bool.noConfusion ((blackEther011_gate_true i).symm.trans hw)

/-- On arbitrary right halves in `trap011`, no uniform finite bound forces a gate colour
change: the aligned black-gate `12 × 3` ether stays in `trap011` with constant black gate. -/
theorem no_uniform_transition_delay_011 :
    ¬ ∃ d, ∀ (R : Nat → Bool) (φ a : Nat), (a + φ) % 3 = 0 → InTrap trap011 (half w011 R φ) a →
      ∃ i, i + 1 ≤ d ∧ gate (half w011 R φ) a (i + 1) ≠ gate (half w011 R φ) a i := by
  rintro ⟨d, h⟩
  obtain ⟨i, -, hne⟩ := h (etherHalf 2 0) 0 0 (by decide) blackEther011_in_trap
  exact hne ((blackEther011_gate_true (i + 1)).trans (blackEther011_gate_true i).symm)

/-! ### Finite-support post-signal settling witnesses -/

/-- The 64-bit prefix of the white-gate `12 × 3` ether (`j0 = 11`, `φ = 0`, 12-bit tile `1992`),
used to witness a four-period post-black settling delay beside `011`. -/
def whiteEtherPrefix64 : Nat := 0x87c87c87c87c87c8

/-- Finite-support post-signal settling witness beside `001`: `finite 8738` (white beyond cell
`14`) changes its gate from white to black at `t = 24 → 27` after 24 ticks of `001` drive,
stays outside `trap001` for four periods (`t = 27, 30, 33, 36`), and enters at `t = 39 ≤ 51`. -/
theorem post_transition_outside_four_periods_001 :
    (∀ p, 14 < p → finite 8738 p = false) ∧
    half w001 (finite 8738) 1 24 1 = false ∧
    half w001 (finite 8738) 1 27 1 = true ∧
    (∀ i, i < 4 → ¬ InTrap trap001 (half w001 (finite 8738) 1) (27 + 3 * i)) ∧
    InTrap trap001 (half w001 (finite 8738) 1) 39 := by
  refine ⟨fun p hp => finite_white_of_lt (D := 14) (by decide) hp, ?_, ?_, ?_, ?_⟩
  · change gate (half w001 (finite 8738) 1) 0 8 = false
    rw [finite_gate_001]
    decide +kernel
  · change gate (half w001 (finite 8738) 1) 0 9 = true
    rw [finite_gate_001]
    decide +kernel
  · intro i hi
    unfold InTrap
    rw [show 27 + 3 * i = 3 * (9 + i) by omega, finite_code_001]
    exact (by decide +kernel : ∀ k : Fin 4, rows false true false 8738 (9 + k.val) % 2 ^ 14 ∉ trap001) ⟨i, hi⟩
  · unfold InTrap
    rw [show (39 : Nat) = 3 * 13 by rfl, finite_code_001]
    decide +kernel

/-- Finite-support post-signal settling witness beside `011`: `finite whiteEtherPrefix64`
(white beyond cell `64`) reads white at all 55 gate ticks before `t = 165`, reads black at
`t = 165` (`≥ 155`), stays outside `trap011` for four periods (`t = 165, 168, 171, 174`), and
enters at `t = 177 ≤ 318`. -/
theorem post_black_outside_four_periods_011 :
    (∀ p, 64 < p → finite whiteEtherPrefix64 p = false) ∧
    (∀ i, i < 55 → gate (half w011 (finite whiteEtherPrefix64) 0) 0 i = false) ∧
    half w011 (finite whiteEtherPrefix64) 0 165 1 = true ∧
    (∀ i, i < 4 → ¬ InTrap trap011 (half w011 (finite whiteEtherPrefix64) 0) (165 + 3 * i)) ∧
    InTrap trap011 (half w011 (finite whiteEtherPrefix64) 0) 177 := by
  refine ⟨fun p hp => finite_white_of_lt (D := 64) (by decide) hp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [finite_gate_011]
    exact (by decide +kernel : ∀ k : Fin 55, (rows false true true whiteEtherPrefix64 k.val).testBit 0 = false) ⟨i, hi⟩
  · change gate (half w011 (finite whiteEtherPrefix64) 0) 0 55 = true
    rw [finite_gate_011]
    decide +kernel
  · intro i hi
    unfold InTrap
    rw [show 165 + 3 * i = 3 * (55 + i) by omega, finite_code_011]
    exact (by decide +kernel : ∀ k : Fin 4, rows false true true whiteEtherPrefix64 (55 + k.val) % 2 ^ 14 ∉ trap011) ⟨i, hi⟩
  · unfold InTrap
    rw [show (177 : Nat) = 3 * 59 by rfl, finite_code_011]
    decide +kernel

/-! ### Infinite-time pre-burn-in necessity beside `001` -/

private theorem rule_cancel (a b c : Bool) : rule (rule a b c) b c = a := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Every infinite right row `Y` has a 1-step Rule 30 preimage `X` satisfying
`rule (X p) (X (p + 1)) (X (p + 2)) = Y (p + 1)` for all `p`, built via
`Rule30BinaryLimits.limit_prefix`. -/
private theorem exists_preimage (Y : Nat → Bool) :
    ∃ X : Nat → Bool, ∀ p, rule (X p) (X (p + 1)) (X (p + 2)) = Y (p + 1) := by
  let trunc : Nat → Nat → Bool := fun n p => if p ≤ n then Y p else false
  let approx : Nat → Nat → Bool := fun n => Rule30EtherThreeSharpSlope.back (trunc n) (n + 1)
  obtain ⟨X, hlim⟩ := Rule30BinaryLimits.limit_prefix approx
  refine ⟨X, fun p => ?_⟩
  obtain ⟨n, hn, hsame⟩ := hlim (p + 3) (p + 1)
  have hwhite : ∀ q, n + 1 < q → trunc n q = false := fun q hq => by
    simp [trunc, show ¬ q ≤ n by omega]
  have hback := Rule30EtherThreeSharpSlope.back_eq hwhite p
  have hstep : rule (approx n p) (approx n (p + 1)) (approx n (p + 2)) = trunc n (p + 1) := by
    change rule (Rule30EtherThreeSharpSlope.back (trunc n) (n + 1) p)
      (Rule30EtherThreeSharpSlope.back (trunc n) (n + 1) (p + 1))
      (Rule30EtherThreeSharpSlope.back (trunc n) (n + 1) (p + 2)) = trunc n (p + 1)
    rw [hback, rule_cancel]
  rw [← hsame p (by omega), ← hsame (p + 1) (by omega), ← hsame (p + 2) (by omega), hstep]
  simp [trunc, show p + 1 ≤ n by omega]

private theorem preimage_front2_dichotomy {r0 r1 r2 r3 r4 : Bool}
    (h0 : rule r0 r1 r2 = true) (h1 : rule r1 r2 r3 = false) (h2 : rule r2 r3 r4 = true) :
    (r0 = false ∧ r1 = true) ∨ (r1 = false ∧ r2 = false) := by
  revert h0 h1 h2
  cases r0 <;> cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> decide

/-- An infinite right half beside `001` can change its gate at `t = 0 → 3` and still stay
outside `trap001` at every gate tick forever. Thus the burn-in hypothesis `26 ≤ s` in
`enter_iff_late_change_001` cannot be weakened to `0 ≤ s`. -/
theorem early_transition_never_enters_001 :
    ∃ R : Nat → Bool,
      half w001 R 1 3 1 ≠ half w001 R 1 0 1 ∧
      ∀ t, (t + 1) % 3 = 1 → ¬ InTrap trap001 (half w001 R 1) t := by
  obtain ⟨R1, hR1⟩ := Rule30EtherThreeSharpSlope.endless 0 (d := 2) (s := 2) (by omega) (by decide)
  let E := Rule30EtherThreeSharpSlope.driven 0 2 R1
  have hE0 := (hR1 0).1
  have hB0 := (hR1 0).2
  have hR1_1 : R1 1 = true := by
    have h1 : E 0 1 = eth 0 2 1 0 := hE0.1 1 (by omega)
    rw [show E 0 1 = R1 1 from drv_init _ _ _ (by omega)] at h1
    exact h1.trans (by decide : eth 0 2 1 0 = true)
  have hR1_2 : R1 2 = false := by
    have h2 : E 0 2 ≠ eth 0 2 2 0 := by simpa using hE0.2
    rw [show E 0 2 = R1 2 from drv_init _ _ _ (by omega)] at h2
    have he : eth 0 2 2 0 = true := by decide
    rw [he] at h2
    cases e : R1 2
    · rfl
    · exact absurd e h2
  have hR1_3 : R1 3 = true := by
    have hb : E 0 3 ≠ eth 0 2 3 0 := by
      unfold IsB isBad ubit at hB0
      simp only [Nat.mul_zero, Nat.add_zero, Bool.and_eq_true] at hB0
      exact bne_iff_ne.mp hB0.2
    rw [show E 0 3 = R1 3 from drv_init _ _ _ (by omega)] at hb
    have he : eth 0 2 3 0 = false := by decide
    rw [he] at hb
    cases e : R1 3
    · exact absurd e hb
    · rfl
  obtain ⟨R0, hpre⟩ := exists_preimage R1
  have h0 : rule (R0 0) (R0 1) (R0 2) = true := (hpre 0).trans hR1_1
  have h1 : rule (R0 1) (R0 2) (R0 3) = false := (hpre 1).trans hR1_2
  have h2 : rule (R0 2) (R0 3) (R0 4) = true := (hpre 2).trans hR1_3
  have al0 : ∀ ψ, ether3 0 ψ = wordAt3 w001 ψ :=
    aligned3_spec (w := w001) (j0 := 0) (s := 0) (by decide)
  have al1 : ∀ ψ, ether3 1 ψ = wordAt3 w001 ψ :=
    aligned3_spec (w := w001) (j0 := 1) (s := 0) (by decide)
  rcases preimage_front2_dichotomy h0 h1 h2 with ⟨hr0, hr1⟩ | ⟨hr1, hr2⟩
  · -- Branch A: `R0` itself matches `w001` at `φ = 1` and shifts into `E` at `t = 1`.
    have row0 : ∀ q, half w001 R0 1 0 q = R0 q := by
      intro q
      cases q with
      | zero => rw [half_zero, hr0]; rfl
      | succ q => exact drv_init _ _ _ (by omega)
    have hshift : ∀ t p, half w001 R0 1 (t + 1) p = E t p := by
      intro t
      induction t with
      | zero =>
        intro p
        cases p with
        | zero =>
          rw [half_zero]
          change wordAt3 w001 2 = eth 0 2 0 0
          decide
        | succ p =>
          rw [half_isR30, row0, row0, row0, hpre p]
          exact (drv_init _ _ _ (by omega)).symm
      | succ t ih =>
        intro p
        cases p with
        | zero =>
          rw [half_zero]
          change wordAt3 w001 (t + 2 + 1) = eth 0 2 0 (t + 1)
          rw [← al0]
          exact ether3_congr rfl (by omega)
        | succ p =>
          rw [half_isR30,
            show E (t + 1) (p + 1) = rule (E t p) (E t (p + 1)) (E t (p + 2)) from drv_isR30 _ _ t p,
            ih p, ih (p + 1), ih (p + 2)]
    have hge3 : ∀ t, 3 ≤ t → (t + 1) % 3 = 1 → ¬ InTrap trap001 (half w001 R0 1) t := by
      intro t ht hg
      have heq : t = (t - 1) + 1 := by omega
      have same : code (half w001 R0 1) t 14 = code (fun _ p => ether3 p 1) 0 14 := by
        unfold code
        congr 1
        apply Rule30Ether.seg_congr
        intro i hi
        rw [heq, hshift (t - 1) (i + 1)]
        have hfr := (hR1 (t - 1)).1.1 (i + 1) (by omega)
        exact hfr.trans (ether3_congr (by omega) (by omega))
      unfold InTrap
      rw [same]
      decide +kernel
    refine ⟨R0, ?_, ?_⟩
    · have g0 : half w001 R0 1 0 1 = true := (row0 1).trans hr1
      have g3 : half w001 R0 1 3 1 = false := by
        rw [show (3 : Nat) = 2 + 1 by rfl, hshift 2 1]
        have hfr := (hR1 2).1.1 1 (by omega)
        exact hfr.trans (by decide : eth 0 2 1 2 = false)
      rw [g0, g3]
      decide
    · intro t hg
      by_cases h3 : 3 ≤ t
      · exact hge3 t h3 hg
      · have hz : t = 0 := by omega
        subst hz
        intro hin
        exact hge3 3 (by omega) (by decide) (Rule30PeriodThreeEntry.stays_001 (by decide) hin 1)
  · -- Branch B: shifting `R0` left by 1 cell matches `w001` at `φ = 1` and shifts into `E · (· + 1)`.
    let R' : Nat → Bool := fun p => R0 (p + 1)
    have row0 : ∀ q, half w001 R' 1 0 q = R0 (q + 1) := by
      intro q
      cases q with
      | zero => rw [half_zero, hr1]; rfl
      | succ q => exact drv_init _ _ _ (by omega)
    have hshift : ∀ t p, half w001 R' 1 (t + 1) p = E t (p + 1) := by
      intro t
      induction t with
      | zero =>
        intro p
        cases p with
        | zero =>
          rw [half_zero]
          have h1 : E 0 1 = eth 0 2 1 0 := (hR1 0).1.1 1 (by omega)
          rw [show (0 + 1 : Nat) = 1 by rfl, h1]
          decide
        | succ p =>
          rw [half_isR30, row0, row0, row0, hpre (p + 1)]
          exact (drv_init _ _ _ (by omega)).symm
      | succ t ih =>
        intro p
        cases p with
        | zero =>
          rw [half_zero]
          have h1 : E (t + 1) 1 = eth 0 2 1 (t + 1) := (hR1 (t + 1)).1.1 1 (by omega)
          rw [show (0 + 1 : Nat) = 1 by rfl, h1, ← al1]
          exact ether3_congr rfl (by omega)
        | succ p =>
          rw [half_isR30,
            show E (t + 1) (p + 1 + 1) = rule (E t (p + 1)) (E t (p + 1 + 1)) (E t (p + 1 + 2)) from
              drv_isR30 _ _ t (p + 1),
            ih p, ih (p + 1), ih (p + 2)]
    have hge3 : ∀ t, 3 ≤ t → (t + 1) % 3 = 1 → ¬ InTrap trap001 (half w001 R' 1) t := by
      intro t ht hg
      have heq : t = (t - 1) + 1 := by omega
      have same : code (half w001 R' 1) t 14 = code (fun _ p => ether3 (1 + p) 1) 0 14 := by
        unfold code
        congr 1
        apply Rule30Ether.seg_congr
        intro i hi
        rw [heq, hshift (t - 1) (i + 1)]
        have hfr := (hR1 (t - 1)).1.1 (i + 2) (by omega)
        exact hfr.trans (ether3_congr (by omega) (by omega))
      unfold InTrap
      rw [same]
      decide +kernel
    refine ⟨R', ?_, ?_⟩
    · have g0 : half w001 R' 1 0 1 = false := (row0 1).trans hr2
      have g3 : half w001 R' 1 3 1 = true := by
        rw [show (3 : Nat) = 2 + 1 by rfl, hshift 2 1]
        have hfr := (hR1 2).1.1 2 (by omega)
        exact hfr.trans (by decide : eth 0 2 2 2 = true)
      rw [g0, g3]
      decide
    · intro t hg
      by_cases h3 : 3 ≤ t
      · exact hge3 t h3 hg
      · have hz : t = 0 := by omega
        subst hz
        intro hin
        exact hge3 3 (by omega) (by decide) (Rule30PeriodThreeEntry.stays_001 (by decide) hin 1)

end Ruliology.CellularAutomata.Rule30PeriodThreeGateObserver
