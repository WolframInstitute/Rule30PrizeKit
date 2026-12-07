module

public import Ruliology.CellularAutomata.Rule30MarkedGaps
public import Ruliology.CellularAutomata.Rule30OffCenterEcho
public import Ruliology.CellularAutomata.Rule30RestartVisibility
public import Ruliology.CellularAutomata.Rule30MarkedGapsBarriers

/-!
# Late failure-free prefixes, physical feasibility and invisible defects

`Rule30MarkedGaps.accepting_phase_of_late_gaps` turns late white intervals beside the center into an
accepting phase of any proposed center period. This module isolates the weakest hypothesis of that
kind and explains, exactly, how the white restart stays consistent after its gap has closed.

**Late survival.** `LateSurvival` asks for arbitrarily late ages `s ≥ w` whose white restart has no
failed check before tick `w`. Under a proposed period it is *equivalent* to an accepting phase
(`late_survival_iff_accepting`), so it is the exact hypothesis behind `no_small_period_of_gaps`:
it excludes every period `P ≤ 12` (`no_small_period_of_late_survival`), every period whose nonzero
words fail (`problem1_of_late_survival_and_periodic_failures`), and together with failure of all
late ages it gives Problem 1 with no periodic-word hypothesis at all
(`problem1_of_late_survival_and_eventual_failures`). The version with `s ≥ 1` only is equivalent to
late survival *or* an age `s ≥ 1` that never fails (`survival_one_iff`); under a period from `T` the
second alternative lives at `1 ≤ s < T` (`survival_one_iff_of_period`). Age `0` never fails, so the
version with `s ≥ 0` is empty.

**White-center shift.** A white center at age `s` makes the restart at tick one entirely white, so
age `s` fails one tick later than age `s + 1` (`failed_shift`, `first_failure_shift`), and a black
center never does (`shift_iff_white`); hence every record delay after age `1` sits right after a
black center (`record_after_black`).

**Hierarchy.** White gaps, off-center echoes of columns `j ≤ 0`, and physical white-left
realizations all give late survival: `late_feasible_of_gaps`, `late_feasible_of_echo`,
`late_survival_of_feasible`. The black-only observer itself is the relaxation in which column `1`
is an arbitrary input stream (`survives_iff_free_column`).

**Invisible defects.** Write `Dif c X Y t p` for the disagreement of two starts under one driver.
It obeys an exact quadratic law (`dif_step`); its nearest site moves right at unit speed
(`dif_travel`, `dif_arrival`), the site behind it accumulates the parity of the white cells it
passes (`dif_follower`, `dif_follower_parity`), and at the boundary a white tick either keeps a
defect on `-1` or cancels it against a defect on `-2` (`dif_boundary`, `arrival_dichotomy`). On the
singleton the restart fails exactly on black ticks carrying a defect on `-1` (`failed_iff_delta`),
the defect never vanishes (`delta_edge`, `nearest_defect`), during a failure-free prefix column `-1`
of the defect obeys a linear law (`survival_linear`), and right after an unmarked gap the next
check fails iff the next center is black and the follower parity is even
(`fails_after_unmarked_gap_iff`).

**Census and barriers.** Every age `1 ≤ s ≤ 16336` fails within `29` ticks, sharply
(`ages_fail_upto`). Late survival holds for the B1 rules while their restarts never fail
(`b1_survival_without_failures`) and fails on all four B2 ether-wall witnesses
(`b2_no_late_survival`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GapAndEchoBridges

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30MarkedGaps Rule30MarkedGapsBarriers
open Rule30OffCenterEcho Rule30RestartVisibility

/-! ### Late survival -/

def Survives (s n : Nat) : Prop := ∀ k, k < n → ¬ Failed (fun u => cell (s + u) 0) k

def NeverFails (s : Nat) : Prop := ∀ t, ¬ Failed (fun u => cell (s + u) 0) t

def LateSurvival : Prop := ∀ w : Nat, ∃ s ≥ w, Survives s w

def LateGaps : Prop := ∀ w : Nat, ∃ s ≥ w, ∀ q : Int, -(w : Int) ≤ q → q < 0 → cell s q = false

def LateFeasible : Prop := ∀ w : Nat, ∃ s ≥ w, Feasible (fun u => cell (s + u) 0) w

def LateEcho : Prop := ∀ w : Nat, ∃ s ≥ w, ∃ j : Int, j ≤ 0 ∧ Echo s j w

theorem L_congr {c d : Nat → Bool} {x : Int → Bool} :
    ∀ t, (∀ i, i ≤ t → c i = d i) → ∀ p, L c x t p = L d x t p := by
  intro t
  induction t with
  | zero => intro h p; simp [L, h 0 (by omega)]
  | succ t ih =>
    intro h p
    simp only [L]
    split
    · rw [ih (fun k hk => h k (by omega)), ih (fun k hk => h k (by omega)),
        ih (fun k hk => h k (by omega))]
    · exact h _ (by omega)

theorem failed_congr {c d : Nat → Bool} {t : Nat} (h : ∀ i, i ≤ t + 1 → c i = d i) :
    Failed c t ↔ Failed d t := by
  unfold Failed
  rw [L_congr t (fun k hk => h k (by omega)), h t (by omega), h (t + 1) (by omega)]

theorem same_future {T P : Nat} (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0)
    {s : Nat} (hs : T ≤ s) :
    (fun u => cell (s + u) 0) = (fun u => cell (T + (s - T) % P + u) 0) := by
  funext u
  have step := periodic_mul (f := fun u => cell u 0) per ((s - T) / P) (T + (s - T) % P + u)
    (by omega)
  rw [Nat.mul_comm ((s - T) / P) P] at step
  have e : s + u = T + (s - T) % P + u + P * ((s - T) / P) := by
    have := Nat.mod_add_div (s - T) P
    omega
  simpa only [e] using step

theorem late_survival_of_gaps (h : LateGaps) : LateSurvival := fun w => by
  obtain ⟨s, hs, white⟩ := h w
  exact ⟨s, hs, no_failure_before_gap white⟩

/-- **Late survival gives an accepting phase.** Only failure-free prefixes are used. -/
theorem accepting_phase_of_late_survival {T P : Nat} (pos : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (h : LateSurvival) :
    ∃ r, T ≤ r ∧ r < T + P ∧ NeverFails r := by
  apply Classical.byContradiction
  intro no
  have hits (r : Nat) (lo : T ≤ r) (hi : r < T + P) :
      ∃ t, Failed (fun u => cell (r + u) 0) t := by
    apply Classical.byContradiction
    intro none
    exact no ⟨r, lo, hi, fun t f => none ⟨t, f⟩⟩
  have bounded (n : Nat) : ∃ B, ∀ r, T ≤ r → r < T + P → r < n →
      ∃ t, t ≤ B ∧ Failed (fun u => cell (r + u) 0) t := by
    induction n with
    | zero => exact ⟨0, by omega⟩
    | succ n ih =>
      obtain ⟨B, old⟩ := ih
      by_cases valid : T ≤ n ∧ n < T + P
      · obtain ⟨v, f⟩ := hits n valid.1 valid.2
        refine ⟨B + v, fun r lo hi lt => ?_⟩
        by_cases e : r = n
        · exact ⟨v, by omega, e ▸ f⟩
        · obtain ⟨t, b, f'⟩ := old r lo hi (by omega)
          exact ⟨t, by omega, f'⟩
      · exact ⟨B, fun r lo hi lt => old r lo hi (by omega)⟩
  obtain ⟨B, bound⟩ := bounded (T + P)
  obtain ⟨s, late, surv⟩ := h (B + T + 1)
  have rem := Nat.mod_lt (s - T) pos
  obtain ⟨t, small, bad⟩ := bound (T + (s - T) % P) (by omega) (by omega) (by omega)
  rw [← same_future per (by omega)] at bad
  exact surv t (by omega) bad

theorem late_survival_of_accepting {T P : Nat} (pos : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) {r : Nat} (hr : T ≤ r) (ok : NeverFails r) :
    LateSurvival := fun w => by
  have big : w ≤ w * P := Nat.le_mul_of_pos_right w pos
  refine ⟨r + w * P, by omega, fun k _ => ?_⟩
  have e : (fun u => cell (r + w * P + u) 0) = fun u => cell (r + u) 0 := by
    funext u
    have := periodic_mul (f := fun u => cell u 0) per w (r + u) (by omega)
    rw [show r + w * P + u = r + u + w * P by omega]
    exact this
  rw [e]
  exact ok k

/-- **Under a proposed period, late survival is exactly an accepting phase.** -/
theorem late_survival_iff_accepting {T P : Nat} (pos : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    LateSurvival ↔ ∃ r, T ≤ r ∧ r < T + P ∧ NeverFails r :=
  ⟨accepting_phase_of_late_survival pos per,
    fun ⟨_, hr, _, ok⟩ => late_survival_of_accepting pos per hr ok⟩

/-- **Survival at ages `s ≥ 1`.** Either it is late, or some age `s ≥ 1` never fails. -/
theorem survival_one_iff :
    (∀ B, ∃ s, 1 ≤ s ∧ Survives s B) ↔ LateSurvival ∨ ∃ s, 1 ≤ s ∧ NeverFails s := by
  constructor
  · intro h
    by_cases ex : ∃ s, 1 ≤ s ∧ NeverFails s
    · exact Or.inr ex
    · left
      have fails (s : Nat) (hs : 1 ≤ s) : ∃ t, Failed (fun u => cell (s + u) 0) t := by
        apply Classical.byContradiction
        intro none
        exact ex ⟨s, hs, fun t f => none ⟨t, f⟩⟩
      have bounded (n : Nat) : ∃ B, ∀ s, 1 ≤ s → s < n →
          ∃ t, t < B ∧ Failed (fun u => cell (s + u) 0) t := by
        induction n with
        | zero => exact ⟨0, fun s _ h => by omega⟩
        | succ n ih =>
          obtain ⟨B, old⟩ := ih
          by_cases hn : 1 ≤ n
          · obtain ⟨v, f⟩ := fails n hn
            refine ⟨B + v + 1, fun s hs lt => ?_⟩
            by_cases e : s = n
            · subst e
              exact ⟨v, by omega, f⟩
            · obtain ⟨t, tb, ht⟩ := old s hs (by omega)
              exact ⟨t, by omega, ht⟩
          · exact ⟨B, fun s hs lt => old s hs (by omega)⟩
      intro w
      obtain ⟨B, bound⟩ := bounded w
      obtain ⟨s, hs, surv⟩ := h (B + w)
      by_cases lt : s < w
      · obtain ⟨t, tb, ht⟩ := bound s hs lt
        exact absurd ht (surv t (by omega))
      · exact ⟨s, by omega, fun k hk => surv k (by omega)⟩
  · rintro (late | ⟨s, hs, ok⟩) B
    · obtain ⟨s, hs, surv⟩ := late (B + 1)
      exact ⟨s, by omega, fun k hk => surv k (by omega)⟩
    · exact ⟨s, hs, fun k _ => ok k⟩

/-- **The exact `s ≥ 1` statement under a proposed period from `T`.** -/
theorem survival_one_iff_of_period {T P : Nat} (pos : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    (∀ B, ∃ s, 1 ≤ s ∧ Survives s B) ↔
      (∃ r, T ≤ r ∧ r < T + P ∧ NeverFails r) ∨ ∃ s, 1 ≤ s ∧ s < T ∧ NeverFails s := by
  rw [survival_one_iff, late_survival_iff_accepting pos per]
  constructor
  · rintro (acc | ⟨s, hs, ok⟩)
    · exact Or.inl acc
    · by_cases lt : s < T
      · exact Or.inr ⟨s, hs, lt, ok⟩
      · have rem := Nat.mod_lt (s - T) pos
        refine Or.inl ⟨T + (s - T) % P, by omega, by omega, fun t f => ?_⟩
        rw [← same_future per (by omega)] at f
        exact ok t f
  · rintro (acc | ⟨s, hs, _, ok⟩)
    · exact Or.inl acc
    · exact Or.inr ⟨s, hs, ok⟩

/-- **Late survival and failing periodic words exclude a period.** -/
theorem no_period_of_late_survival {P : Nat} (hP : 0 < P)
    (fails : ∀ w, w ≠ 0 → w < 2 ^ P → ∃ l, FirstFailure (fun u => w.testBit (u % P)) l)
    (h : LateSurvival) (T : Nat) : ¬ ∀ t, T ≤ t → cell (t + P) 0 = cell t 0 := by
  intro per
  obtain ⟨r, hTr, _, ok⟩ := accepting_phase_of_late_survival hP per h
  have hc := center_eq_word hP hTr per
  by_cases hw : enc (fun i => cell (r + i) 0) P = 0
  · apply Rule30Prize.center_not_eventually_period_one
    refine ⟨r, fun t ht => ?_⟩
    have z (u : Nat) : cell (r + u) 0 = false := by
      have := congrFun hc u
      rw [hw, Nat.zero_testBit] at this
      exact this
    show cell (t + 1) 0 = cell t 0
    have a := z (t + 1 - r)
    have b := z (t - r)
    rw [show r + (t + 1 - r) = t + 1 by omega] at a
    rw [show r + (t - r) = t by omega] at b
    rw [a, b]
  · obtain ⟨l, hl⟩ := fails _ hw (enc_lt _ P)
    rw [← hc] at hl
    exact ok l hl.1

/-- **Late survival excludes every eventual period `P ≤ 12`.** -/
theorem no_small_period_of_late_survival (h : LateSurvival) :
    ¬ ∃ T P, 0 < P ∧ P ≤ 12 ∧ ∀ t, T ≤ t → cell (t + P) 0 = cell t 0 := by
  rintro ⟨T, P, hP, hP12, per⟩
  exact no_period_of_late_survival hP (fun w hw hw2 => by
    obtain ⟨l, -, hl⟩ := periodic_driver_fails hP hP12 hw hw2
    exact ⟨l, hl⟩) h T per

theorem problem1_of_late_survival_and_periodic_failures
    (fails : ∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P →
      ∃ l, FirstFailure (fun u => w.testBit (u % P)) l)
    (h : LateSurvival) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, per⟩
  exact no_period_of_late_survival hP (fun w => fails P w hP) h T per

/-- **Problem 1 from late survival and failure of all late ages**, with no hypothesis on periodic
words. -/
theorem problem1_of_late_survival_and_eventual_failures (h : LateSurvival)
    (fails : ∃ N, ∀ s, N ≤ s → ∃ t, Failed (fun u => cell (s + u) 0) t) :
    Rule30Prize.Problem1 := by
  obtain ⟨N, fails⟩ := fails
  apply problem1_of_first_failures
  intro B
  obtain ⟨s, hs, surv⟩ := h (B + 1 + N)
  obtain ⟨t, ht⟩ := fails s (by omega)
  obtain ⟨l, hl, hmin⟩ := exists_least_nat ⟨t, ht⟩
  refine ⟨s, l, ?_, hl, hmin⟩
  apply Classical.byContradiction
  intro hle
  exact surv l (by omega) hl

/-- Unbounded first failures are survival followed by a failure. -/
theorem unbounded_first_failures_iff :
    (∀ B, ∃ s l, B < l ∧ FirstFailure (fun u => cell (s + u) 0) l) ↔
      ∀ B, ∃ s, Survives s (B + 1) ∧ ∃ t, Failed (fun u => cell (s + u) 0) t := by
  constructor
  · intro h B
    obtain ⟨s, l, hl, ff⟩ := h B
    exact ⟨s, fun k hk => ff.2 k (by omega), l, ff.1⟩
  · intro h B
    obtain ⟨s, surv, t, ht⟩ := h B
    obtain ⟨l, hl, hmin⟩ := exists_least_nat ⟨t, ht⟩
    refine ⟨s, l, ?_, hl, hmin⟩
    apply Classical.byContradiction
    intro hle
    exact surv l (by omega) hl

theorem L_init_congr {c : Nat → Bool} {x y : Int → Bool} (h : ∀ p : Int, p < 0 → x p = y p) :
    ∀ t p, L c x t p = L c y t p := by
  intro t
  induction t with
  | zero =>
    intro p
    by_cases hp : p < 0
    · rw [L_zero hp, L_zero hp]; exact h p hp
    · simp [L, hp]
  | succ t ih =>
    intro p
    by_cases hp : p < 0
    · rw [L_succ hp, L_succ hp, ih (p - 1), ih p, ih (p + 1)]
    · simp [L, hp]

theorem white_center_restart {s : Nat} (white : cell s 0 = false) :
    ∀ p : Int, p < 0 → L (fun u => cell (s + u) 0) (fun _ => false) 1 p = false := by
  intro p hp
  show L _ _ (0 + 1) p = false
  rw [L_succ hp, L_zero (show p - 1 < 0 by omega), L_zero hp]
  by_cases h1 : p + 1 < 0
  · rw [L_zero h1]; rfl
  · rw [show p + 1 = 0 by omega]
    simp [L, white, rule]

theorem failed_shift {s : Nat} (white : cell s 0 = false) (k : Nat) :
    Failed (fun u => cell (s + u) 0) (k + 1) ↔ Failed (fun u => cell (s + 1 + u) 0) k := by
  have e : ∀ p : Int, p ≤ 0 → L (fun u => cell (s + u) 0) (fun _ => false) (k + 1) p =
      L (fun u => cell (s + 1 + u) 0) (fun _ => false) k p := by
    intro p hp
    rw [Nat.add_comm k 1, L_add _ _ 1 k p hp, L_init_congr (white_center_restart white)]
    exact L_congr k (fun i _ => by
      show cell (s + (1 + i)) 0 = cell (s + 1 + i) 0
      rw [Nat.add_assoc]) p
  simp only [Failed]
  rw [e (-1) (by omega), show s + (k + 1) = s + 1 + k by omega,
    show s + (k + 1 + 1) = s + 1 + (k + 1) by omega]

theorem first_failure_shift {s l : Nat} (white : cell s 0 = false) :
    FirstFailure (fun u => cell (s + u) 0) (l + 1) ↔
      FirstFailure (fun u => cell (s + 1 + u) 0) l := by
  have zero : ¬ Failed (fun u => cell (s + u) 0) 0 := fun h => by
    have := h.1
    simp [white] at this
  constructor
  · rintro ⟨hf, hmin⟩
    exact ⟨(failed_shift white l).mp hf,
      fun k hk h => hmin (k + 1) (by omega) ((failed_shift white k).mpr h)⟩
  · rintro ⟨hf, hmin⟩
    refine ⟨(failed_shift white l).mpr hf, fun k hk => ?_⟩
    cases k with
    | zero => exact zero
    | succ k => exact fun h => hmin k (by omega) ((failed_shift white k).mp h)

theorem record_after_black {s l : Nat} (pos : 2 ≤ s)
    (ff : FirstFailure (fun u => cell (s + u) 0) l)
    (record : ∀ s' l', 1 ≤ s' → s' < s → FirstFailure (fun u => cell (s' + u) 0) l' → l' < l) :
    cell (s - 1) 0 = true := by
  apply Classical.byContradiction
  intro h
  have w : cell (s - 1) 0 = false := by simpa using h
  have e : s - 1 + 1 = s := by omega
  have := (first_failure_shift (l := l) w).mpr (by rw [e]; exact ff)
  exact absurd (record (s - 1) (l + 1) (by omega) (by omega) this) (by omega)

theorem white_of_shift {s l : Nat}
    (ff : FirstFailure (fun u => cell (s + u) 0) (l + 1))
    (ff' : FirstFailure (fun u => cell (s + 1 + u) 0) l) : cell s 0 = false := by
  have one : L (fun u => cell (s + u) 0) (fun _ => false) 1 (-1) = cell s 0 := by
    show L _ _ (0 + 1) (-1) = _
    rw [L_succ (by omega), L_zero (by omega), L_zero (by omega)]
    simp [L, rule]
  have z : ∀ c : Nat → Bool, L c (fun _ => false) 0 (-1) = false := fun c => L_zero (by omega)
  apply Classical.byContradiction
  intro hb
  have b : cell s 0 = true := by simpa using hb
  cases h1 : cell (s + 1) 0
  · refine ff.2 0 (by omega) ⟨?_, ?_⟩
    · show cell (s + 0) 0 = true
      simpa using b
    · show L _ _ 0 (-1) ≠ !(cell (s + (0 + 1)) 0)
      rw [z, show s + (0 + 1) = s + 1 by omega, h1]
      decide
  · cases h2 : cell (s + 2) 0
    · have fa : Failed (fun u => cell (s + 1 + u) 0) 0 := by
        refine ⟨?_, ?_⟩
        · show cell (s + 1 + 0) 0 = true
          simpa using h1
        · show L _ _ 0 (-1) ≠ !(cell (s + 1 + (0 + 1)) 0)
          rw [z, show s + 1 + (0 + 1) = s + 2 by omega, h2]
          decide
      have l0 : l = 0 := by
        rcases Nat.eq_zero_or_pos l with h | h
        · exact h
        · exact absurd fa (ff'.2 0 h)
      subst l0
      apply ff.1.2
      show L _ _ 1 (-1) = !(cell (s + (1 + 1)) 0)
      rw [one, b, show s + (1 + 1) = s + 2 by omega, h2]
      rfl
    · have fs : Failed (fun u => cell (s + u) 0) 1 := by
        refine ⟨?_, ?_⟩
        · show cell (s + 1) 0 = true
          exact h1
        · show L _ _ 1 (-1) ≠ !(cell (s + (1 + 1)) 0)
          rw [one, b, show s + (1 + 1) = s + 2 by omega, h2]
          decide
      have l0 : l = 0 := by
        rcases Nat.eq_zero_or_pos l with h | h
        · exact h
        · exact absurd fs (ff.2 1 (by omega))
      subst l0
      apply ff'.1.2
      show L _ _ 0 (-1) = !(cell (s + 1 + (0 + 1)) 0)
      rw [z, show s + 1 + (0 + 1) = s + 2 by omega, h2]
      rfl

theorem shift_iff_white {s l m : Nat} (ff : FirstFailure (fun u => cell (s + u) 0) l)
    (ff' : FirstFailure (fun u => cell (s + 1 + u) 0) m) : l = m + 1 ↔ cell s 0 = false := by
  constructor
  · rintro rfl
    exact white_of_shift ff ff'
  · intro w
    exact firstFailure_unique ff ((first_failure_shift w).mpr ff')

/-- The restart route reproves that the center is not purely periodic with period `P ≤ 12`. -/
theorem not_purely_periodic_small {P : Nat} (hP : 0 < P) (hP12 : P ≤ 12) :
    ¬ ∀ t, cell (t + P) 0 = cell t 0 := by
  intro per
  exact no_small_period_of_late_survival
    (late_survival_of_accepting (T := 0) hP (fun t _ => per t) (Nat.le_refl 0)
      (fun t => age_zero_never_fails t)) ⟨0, P, hP, hP12, fun t _ => per t⟩

/-! ### Physical feasibility, gaps and echoes -/

theorem white_restart_eq {x : Int → Bool} (white : ∀ p : Int, p < 0 → x p = false) (t : Nat) :
    ∀ p : Int, p ≤ 0 → L (trace x) (fun _ => false) t p = evol x t p := by
  induction t with
  | zero =>
    intro p neg
    by_cases z : p = 0
    · simp [z, L_col0, trace]
    · simp [L, evol, show p < 0 by omega, white p (by omega)]
  | succ t ih =>
    intro p neg
    by_cases z : p = 0
    · simp [z, L_col0, trace]
    · rw [L_succ (by omega), ih (p - 1) (by omega), ih p neg, ih (p + 1) (by omega)]
      rfl

/-- **A physical white-left realization never fails.** -/
theorem survives_of_feasible {c : Nat → Bool} {n : Nat} (h : Feasible c n) :
    ∀ t, t < n → ¬ Failed c t := by
  obtain ⟨x, white, eq⟩ := h
  intro t ht bad
  obtain ⟨on, ne⟩ := (failed_congr (c := c) (d := trace x)
    (fun i hi => (eq i (by omega)).symm)).mp bad
  rw [white_restart_eq white t (-1) (by decide)] at ne
  apply ne
  change evol x t (-1) = !(rule (evol x t (-1)) (evol x t 0) (evol x t 1))
  change evol x t 0 = true at on
  cases evol x t (-1) <;> simp [rule, on]

/-- **A white interval of width `w` is a physical realization through `w`.** -/
theorem feasible_of_gap {s w : Nat}
    (white : ∀ q : Int, -(w : Int) ≤ q → q < 0 → cell s q = false) :
    Feasible (fun u => cell (s + u) 0) w := by
  refine ⟨fun p => if p < 0 then false else cell s p, fun p hp => by simp [hp], fun t ht => ?_⟩
  have restart := Rule30ZeroBoundaryBarriers.evol_restart seed s t 0
  simp only [evol_seed] at restart
  show trace _ t = cell (s + t) 0
  rw [← restart]
  apply Rule30LightCone.evol_window
  intro q lo _
  by_cases hq : q < 0
  · simp only [hq, ↓reduceIte]
    exact (white q (by omega) hq).symm
  · simp [hq]

/-- **An echo of a column `j ≤ 0` is a physical realization**: the shifted seed. -/
theorem feasible_of_echo {s n : Nat} {j : Int} (hj : j ≤ 0) (h : Echo s j n) :
    Feasible (fun u => cell (s + u) 0) n := by
  refine ⟨fun p => decide (p = -j), fun p hp => by simp; omega, fun k hk => ?_⟩
  show trace _ k = cell (s + k) 0
  rw [h k hk]
  have shift := Rule30ZeroBoundaryBarriers.evol_shift_all (x := seed)
    (x' := fun p => decide (p = -j)) (d := -j)
    (fun q => by simp [seed, show q + -j = -j ↔ q = 0 by omega]) k j
  simpa [evol_seed, show j + -j = 0 by omega] using shift

theorem survives_of_echo {s n : Nat} {j : Int} (hj : j ≤ 0) (h : Echo s j n) : Survives s n :=
  survives_of_feasible (feasible_of_echo hj h)

theorem late_survival_of_feasible (h : LateFeasible) : LateSurvival := fun w => by
  obtain ⟨s, hs, f⟩ := h w
  exact ⟨s, hs, survives_of_feasible f⟩

theorem late_feasible_of_gaps (h : LateGaps) : LateFeasible := fun w => by
  obtain ⟨s, hs, white⟩ := h w
  exact ⟨s, hs, feasible_of_gap white⟩

theorem late_feasible_of_echo (h : LateEcho) : LateFeasible := fun w => by
  obtain ⟨s, hs, j, hj, e⟩ := h w
  exact ⟨s, hs, feasible_of_echo hj e⟩

/-- **The black-only observer is the relaxation with a free column `1`.** -/
theorem survives_iff_free_column (c : Nat → Bool) (n : Nat) :
    (∀ t, t < n → ¬ Failed c t) ↔
      ∃ r : Nat → Bool, ∀ t, t < n → c (t + 1) = rule (L c (fun _ => false) t (-1)) (c t) (r t) := by
  constructor
  · intro h
    refine ⟨fun t => xor (c (t + 1)) (L c (fun _ => false) t (-1)), fun t ht => ?_⟩
    have ok := h t ht
    unfold Failed at ok
    show c (t + 1) = rule (L c (fun _ => false) t (-1)) (c t)
      (xor (c (t + 1)) (L c (fun _ => false) t (-1)))
    revert ok
    cases c t <;> cases L c (fun _ => false) t (-1) <;> cases c (t + 1) <;> simp [rule]
  · rintro ⟨r, hr⟩ t ht ⟨on, ne⟩
    have e := hr t ht
    rw [on] at e
    apply ne
    rw [e]
    cases L c (fun _ => false) t (-1) <;> rfl

/-! ### Defects between two starts under one driver -/

def Dif (c : Nat → Bool) (X Y : Int → Bool) (t : Nat) (p : Int) : Bool :=
  xor (L c X t p) (L c Y t p)

/-- **Exact defect law**: rightward transport, two driver-modulated linear terms, one
quadratic interaction. -/
theorem dif_step {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p < 0) :
    Dif c X Y (t + 1) p =
      xor (xor (xor (Dif c X Y t (p - 1)) (Dif c X Y t p && !L c Y t (p + 1)))
        (Dif c X Y t (p + 1) && !L c Y t p)) (Dif c X Y t p && Dif c X Y t (p + 1)) := by
  unfold Dif
  rw [L_succ hp, L_succ hp]
  unfold rule
  cases L c X t (p - 1) <;> cases L c Y t (p - 1) <;> cases L c X t p <;> cases L c Y t p <;>
    cases L c X t (p + 1) <;> cases L c Y t (p + 1) <;> rfl

/-- **Boundary law** at `-1`: on a white tick column `-1` adds the defect at `-2`. -/
theorem dif_boundary {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) :
    Dif c X Y (t + 1) (-1) = xor (Dif c X Y t (-2)) (Dif c X Y t (-1) && !c t) := by
  unfold Dif
  rw [L_succ (by decide : (-1 : Int) < 0), L_succ (by decide : (-1 : Int) < 0),
    show (-1 : Int) - 1 = -2 by decide, show (-1 : Int) + 1 = 0 by decide, L_col0, L_col0]
  unfold rule
  cases L c X t (-2) <;> cases L c Y t (-2) <;> cases L c X t (-1) <;> cases L c Y t (-1) <;>
    cases c t <;> rfl

/-- **Unit-speed travel** of the nearest defect. -/
theorem dif_travel {c : Nat → Bool} {X Y : Int → Bool} {t k : Nat} (hk : 1 ≤ k)
    (agree : ∀ p : Int, -(k : Int) ≤ p → p < 0 → L c X t p = L c Y t p)
    (edge : L c X t (-(k : Int) - 1) ≠ L c Y t (-(k : Int) - 1)) :
    (∀ p : Int, -((k - 1 : Nat) : Int) ≤ p → p < 0 → L c X (t + 1) p = L c Y (t + 1) p) ∧
      L c X (t + 1) (-((k - 1 : Nat) : Int) - 1) ≠ L c Y (t + 1) (-((k - 1 : Nat) : Int) - 1) := by
  have nb (p : Int) (lo : -(k : Int) ≤ p + 1) (hp : p + 1 ≤ 0) :
      L c X t (p + 1) = L c Y t (p + 1) := by
    by_cases h : p + 1 < 0
    · exact agree _ lo h
    · rw [show p + 1 = 0 by omega, L_col0, L_col0]
  refine ⟨fun p lo hp => ?_, ?_⟩
  · rw [L_succ hp, L_succ hp, agree (p - 1) (by omega) (by omega), agree p (by omega) hp,
      nb p (by omega) (by omega)]
  · have e : -((k - 1 : Nat) : Int) - 1 = -(k : Int) := by omega
    rw [e, L_succ (by omega), L_succ (by omega), agree (-(k : Int)) (Int.le_refl _) (by omega),
      nb (-(k : Int)) (by omega) (by omega)]
    intro h
    apply edge
    revert h
    unfold rule
    cases L c X t (-(k : Int) - 1) <;> cases L c Y t (-(k : Int) - 1) <;>
      cases L c Y t (-(k : Int)) <;> cases L c Y t (-(k : Int) + 1) <;> simp

/-- **Arrival**: a nearest defect at `-(k+1)` reaches `-1` exactly `k` ticks later. -/
theorem dif_arrival {c : Nat → Bool} {X Y : Int → Bool} {t k : Nat}
    (agree : ∀ p : Int, -(k : Int) ≤ p → p < 0 → L c X t p = L c Y t p)
    (edge : L c X t (-(k : Int) - 1) ≠ L c Y t (-(k : Int) - 1)) :
    ∀ j, j ≤ k →
      (∀ p : Int, -((k - j : Nat) : Int) ≤ p → p < 0 → L c X (t + j) p = L c Y (t + j) p) ∧
        L c X (t + j) (-((k - j : Nat) : Int) - 1) ≠ L c Y (t + j) (-((k - j : Nat) : Int) - 1) := by
  intro j
  induction j with
  | zero => intro _; simpa using ⟨agree, edge⟩
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have step := dif_travel (k := k - j) (by omega) h.1 h.2
    rw [show k - j - 1 = k - (j + 1) by omega] at step
    rw [← Nat.add_assoc]
    exact step

/-- **Edge follower**: the site just behind the nearest defect adds the complement of the cell just
ahead of it. -/
theorem dif_follower {c : Nat → Bool} {X Y : Int → Bool} {t k : Nat} (hk : 1 ≤ k)
    (agree : ∀ p : Int, -(k : Int) ≤ p → p < 0 → L c X t p = L c Y t p)
    (edge : L c X t (-(k : Int) - 1) ≠ L c Y t (-(k : Int) - 1)) :
    Dif c X Y (t + 1) (-(k : Int) - 1) =
      xor (Dif c X Y t (-(k : Int) - 2)) (!L c Y t (-(k : Int))) := by
  have d1 : Dif c X Y t (-(k : Int) - 1) = true := by
    unfold Dif
    revert edge
    cases L c X t (-(k : Int) - 1) <;> cases L c Y t (-(k : Int) - 1) <;> simp
  have d0 : Dif c X Y t (-(k : Int)) = false := by
    unfold Dif
    rw [agree (-(k : Int)) (Int.le_refl _) (by omega)]
    simp
  rw [dif_step t (by omega), show -(k : Int) - 1 - 1 = -(k : Int) - 2 by omega,
    show -(k : Int) - 1 + 1 = -(k : Int) by omega, d1, d0]
  cases Dif c X Y t (-(k : Int) - 2) <;> cases L c Y t (-(k : Int)) <;> rfl

def par (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (par f n) (f n)

/-- **Follower parity**: when the nearest defect reaches `-1`, the defect at `-2` is the initial
one at `-(k+2)` plus the parity of white cells passed. -/
theorem dif_follower_parity {c : Nat → Bool} {X Y : Int → Bool} {t k : Nat}
    (agree : ∀ p : Int, -(k : Int) ≤ p → p < 0 → L c X t p = L c Y t p)
    (edge : L c X t (-(k : Int) - 1) ≠ L c Y t (-(k : Int) - 1)) :
    ∀ j, j ≤ k → Dif c X Y (t + j) (-((k - j : Nat) : Int) - 2) =
      xor (Dif c X Y t (-(k : Int) - 2)) (par (fun i => !L c Y (t + i) (-((k - i : Nat) : Int))) j) := by
  intro j
  induction j with
  | zero => intro _; simp [par]
  | succ j ih =>
    intro hj
    have h := dif_arrival agree edge j (by omega)
    have f := dif_follower (k := k - j) (by omega) h.1 h.2
    rw [← Nat.add_assoc, show -((k - (j + 1) : Nat) : Int) - 2 = -((k - j : Nat) : Int) - 1 by omega,
      f, ih (by omega), par]
    cases Dif c X Y t (-(k : Int) - 2) <;>
      cases par (fun i => !L c Y (t + i) (-((k - i : Nat) : Int))) j <;>
      cases L c Y (t + j) (-((k - j : Nat) : Int)) <;> rfl

theorem par_congr {f h : Nat → Bool} : ∀ n, (∀ i, i < n → f i = h i) → par f n = par h n
  | 0, _ => rfl
  | n + 1, e => by
    simp only [par]
    rw [par_congr n (fun i hi => e i (by omega)), e n (by omega)]

/-! ### The singleton: the defect between the real left half and the white restart -/

def Delta (s t : Nat) (p : Int) : Bool :=
  Dif (fun u => cell (s + u) 0) (cell s) (fun _ => false) t p

theorem delta_eq (s t : Nat) {p : Int} (hp : p ≤ 0) :
    Delta s t p = xor (cell (s + t) p) (L (fun u => cell (s + u) 0) (fun _ => false) t p) := by
  unfold Delta Dif
  rw [cell_eq_L s t p hp]

theorem delta_boundary (s t : Nat) :
    Delta s (t + 1) (-1) = xor (Delta s t (-2)) (Delta s t (-1) && !cell (s + t) 0) :=
  dif_boundary t

/-- **Failure is a visible defect**: a black tick with a defect on `-1`. -/
theorem failed_iff_delta (s t : Nat) :
    Failed (fun u => cell (s + u) 0) t ↔ cell (s + t) 0 = true ∧ Delta s t (-1) = true := by
  rw [delta_eq s t (by decide)]
  show cell (s + t) 0 = true ∧
      L (fun u => cell (s + u) 0) (fun _ => false) t (-1) ≠ !cell (s + (t + 1)) 0 ↔ _
  constructor
  · rintro ⟨on, ne⟩
    refine ⟨on, ?_⟩
    have br := black_reading (s + t) on
    rw [show s + t + 1 = s + (t + 1) by omega] at br
    rw [br]
    revert ne
    cases L (fun u => cell (s + u) 0) (fun _ => false) t (-1) <;>
      cases cell (s + (t + 1)) 0 <;> simp
  · rintro ⟨on, d⟩
    refine ⟨on, ?_⟩
    have br := black_reading (s + t) on
    rw [show s + t + 1 = s + (t + 1) by omega] at br
    rw [br] at d
    revert d
    cases L (fun u => cell (s + u) 0) (fun _ => false) t (-1) <;>
      cases cell (s + (t + 1)) 0 <;> simp

theorem white_restart_support (c : Nat → Bool) :
    ∀ t : Nat, ∀ p : Int, p < -(t : Int) → L c (fun _ => false) t p = false := by
  intro t
  induction t with
  | zero => intro p hp; rw [L_zero (by omega)]
  | succ t ih =>
    intro p hp
    rw [L_succ (by omega), ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]
    rfl

/-- **The defect never vanishes**: for `s ≥ 1` the real left edge is a defect. -/
theorem delta_edge {s : Nat} (hs : 1 ≤ s) (t : Nat) :
    Delta s t (-((s + t : Nat) : Int)) = true := by
  rw [delta_eq s t (by omega), cell_left_edge (s + t),
    white_restart_support (fun u => cell (s + u) 0) t (-((s + t : Nat) : Int)) (by omega)]
  rfl

/-- **The nearest defect** at every tick. -/
theorem nearest_defect {s : Nat} (hs : 1 ≤ s) (t : Nat) :
    ∃ d : Nat, (∀ p : Int, -(d : Int) ≤ p → p < 0 → Delta s t p = false) ∧
      Delta s t (-(d : Int) - 1) = true := by
  have ex : ∃ d : Nat, Delta s t (-(d : Int) - 1) = true :=
    ⟨s + t - 1, by
      rw [show -((s + t - 1 : Nat) : Int) - 1 = -((s + t : Nat) : Int) by omega]
      exact delta_edge hs t⟩
  obtain ⟨d, hd, hmin⟩ := exists_least_nat ex
  refine ⟨d, fun p lo hp => ?_, hd⟩
  have e : ¬ Delta s t (-(((-p - 1).toNat : Nat) : Int) - 1) = true := hmin _ (by omega)
  rw [show -(((-p - 1).toNat : Nat) : Int) - 1 = p by omega] at e
  cases h : Delta s t p
  · rfl
  · exact absurd h e

/-- **The first failure is the first visible defect.** -/
theorem first_failure_iff_delta (s l : Nat) :
    FirstFailure (fun u => cell (s + u) 0) l ↔
      (cell (s + l) 0 = true ∧ Delta s l (-1) = true) ∧
        ∀ t, t < l → cell (s + t) 0 = true → Delta s t (-1) = false := by
  unfold FirstFailure
  rw [failed_iff_delta]
  constructor
  · rintro ⟨h, early⟩
    refine ⟨h, fun t ht on => ?_⟩
    cases d : Delta s t (-1)
    · rfl
    · exact absurd ((failed_iff_delta s t).2 ⟨on, d⟩) (early t ht)
  · rintro ⟨h, early⟩
    refine ⟨h, fun t ht f => ?_⟩
    obtain ⟨on, d⟩ := (failed_iff_delta s t).1 f
    rw [early t ht on] at d
    cases d

/-- **Linear column law during survival.** -/
theorem survival_linear {s l : Nat} (surv : Survives s l) :
    ∀ t, t < l → Delta s (t + 1) (-1) = xor (Delta s t (-2)) (Delta s t (-1)) := by
  intro t ht
  rw [delta_boundary]
  cases on : cell (s + t) 0
  · simp
  · have d : Delta s t (-1) = false := by
      cases e : Delta s t (-1)
      · rfl
      · exact absurd ((failed_iff_delta s t).2 ⟨on, e⟩) (surv t ht)
    simp [d]

/-- **Arrival dichotomy** on a white tick: the defect on `-1` stays iff there is none on `-2`. -/
theorem arrival_dichotomy {s t : Nat} (white : cell (s + t) 0 = false)
    (here : Delta s t (-1) = true) : Delta s (t + 1) (-1) = !Delta s t (-2) := by
  rw [delta_boundary, here, white]
  cases Delta s t (-2) <;> rfl

/-- **After an unmarked gap.** With `-g, …, -1` white, `-(g+1)` black and a white center at `s + g`,
the check at `g + 1` fails iff the center at `s + g + 1` is black and the parity of
`cell s (-(g+2))` and the white cells `cell (s+i) (i-g)`, `i < g`, is even. -/
theorem fails_after_unmarked_gap_iff {s g : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false)
    (black : cell s (-(g : Int) - 1) = true) (unmarked : cell (s + g) 0 = false) :
    Failed (fun u => cell (s + u) 0) (g + 1) ↔
      cell (s + (g + 1)) 0 = true ∧
        xor (cell s (-(g : Int) - 2)) (par (fun i => !cell (s + i) (-((g - i : Nat) : Int))) g) =
          false := by
  have agree : ∀ p : Int, -(g : Int) ≤ p → p < 0 →
      L (fun u => cell (s + u) 0) (cell s) 0 p = L (fun u => cell (s + u) 0) (fun _ => false) 0 p := by
    intro p lo hp
    rw [L_zero hp, L_zero hp]
    exact white p lo hp
  have edge : L (fun u => cell (s + u) 0) (cell s) 0 (-(g : Int) - 1) ≠
      L (fun u => cell (s + u) 0) (fun _ => false) 0 (-(g : Int) - 1) := by
    rw [L_zero (by omega), L_zero (by omega), black]
    simp
  have here : Delta s g (-1) = true := by
    have h := (dif_arrival agree edge g (Nat.le_refl g)).2
    rw [Nat.zero_add, show -((g - g : Nat) : Int) - 1 = -1 by omega] at h
    unfold Delta Dif
    revert h
    cases L (fun u => cell (s + u) 0) (cell s) g (-1) <;>
      cases L (fun u => cell (s + u) 0) (fun _ => false) g (-1) <;> simp
  have two : Delta s g (-2) =
      xor (cell s (-(g : Int) - 2)) (par (fun i => !cell (s + i) (-((g - i : Nat) : Int))) g) := by
    have h := dif_follower_parity agree edge g (Nat.le_refl g)
    rw [Nat.zero_add, show -((g - g : Nat) : Int) - 2 = -2 by omega] at h
    unfold Delta
    rw [h]
    congr 1
    · unfold Dif
      rw [L_zero (by omega), L_zero (by omega)]
      simp
    · apply par_congr
      intro i hi
      have e := (dif_arrival agree edge i (by omega)).1 (-((g - i : Nat) : Int))
        (Int.le_refl _) (by omega)
      rw [Nat.zero_add] at e
      simp only [Nat.zero_add]
      rw [← e, cell_eq_L s i _ (by omega)]
  rw [failed_iff_delta, arrival_dichotomy unmarked here, two]
  cases xor (cell s (-(g : Int) - 2)) (par (fun i => !cell (s + i) (-((g - i : Nat) : Int))) g) <;>
    simp

/-! ### Kernel census on the kit's 16,384 center bits -/

def agesFail (lo n fuel : Nat) : Bool :=
  (List.range n).all fun i => scan (fun u => Rule30Window.centerBits.testBit (lo + i + u)) fuel 0 0

theorem agesFail_0 : agesFail 1 2048 30 = true := by decide +kernel
theorem agesFail_1 : agesFail 2049 2048 30 = true := by decide +kernel
theorem agesFail_2 : agesFail 4097 2048 30 = true := by decide +kernel
theorem agesFail_3 : agesFail 6145 2048 30 = true := by decide +kernel
theorem agesFail_4 : agesFail 8193 2048 30 = true := by decide +kernel
theorem agesFail_5 : agesFail 10241 2048 30 = true := by decide +kernel
theorem agesFail_6 : agesFail 12289 2048 30 = true := by decide +kernel
theorem agesFail_7 : agesFail 14337 2000 30 = true := by decide +kernel

theorem fails_of_scan {s f : Nat} (hf : s + f < 16384)
    (h : scan (fun u => Rule30Window.centerBits.testBit (s + u)) f 0 0 = true) :
    ∃ l, l < f ∧ FirstFailure (fun u => cell (s + u) 0) l := by
  have hw : Rule30Window.windowN = 16384 := rfl
  obtain ⟨u, -, hu, fu⟩ := scan_sound _ f 0 h
  have fu' : Failed (fun v => cell (s + v) 0) u :=
    (failed_congr (c := fun v => cell (s + v) 0)
      (fun i hi => Rule30Window.center_eq_bit (s + i) (by omega))).2 fu
  obtain ⟨l, hl, hmin⟩ := exists_least_nat ⟨u, fu'⟩
  have hlu : l ≤ u := Nat.le_of_not_lt fun h' => hmin u h' fu'
  exact ⟨l, by omega, hl, hmin⟩

/-- **Every age `1 ≤ s ≤ 16336` fails within `29` ticks**, and `29` is attained at `12908`. -/
theorem ages_fail_upto :
    (∀ s, 1 ≤ s → s ≤ 16336 → ∃ l, l ≤ 29 ∧ FirstFailure (fun u => cell (s + u) 0) l) ∧
      FirstFailure (fun u => cell (12908 + u) 0) 29 := by
  have hw : Rule30Window.windowN = 16384 := rfl
  constructor
  · intro s h1 h2
    have chunk : ∀ lo n, agesFail lo n 30 = true → lo ≤ s → s < lo + n →
        ∃ l, l ≤ 29 ∧ FirstFailure (fun u => cell (s + u) 0) l := by
      intro lo n h a b
      have hs := List.all_eq_true.1 h (s - lo) (List.mem_range.2 (by omega))
      rw [show lo + (s - lo) = s by omega] at hs
      obtain ⟨l, hl, ff⟩ := fails_of_scan (by omega) hs
      exact ⟨l, by omega, ff⟩
    by_cases a0 : s < 2049
    · exact chunk 1 2048 agesFail_0 h1 (by omega)
    by_cases a1 : s < 4097
    · exact chunk 2049 2048 agesFail_1 (by omega) (by omega)
    by_cases a2 : s < 6145
    · exact chunk 4097 2048 agesFail_2 (by omega) (by omega)
    by_cases a3 : s < 8193
    · exact chunk 6145 2048 agesFail_3 (by omega) (by omega)
    by_cases a4 : s < 10241
    · exact chunk 8193 2048 agesFail_4 (by omega) (by omega)
    by_cases a5 : s < 12289
    · exact chunk 10241 2048 agesFail_5 (by omega) (by omega)
    by_cases a6 : s < 14337
    · exact chunk 12289 2048 agesFail_6 (by omega) (by omega)
    · exact chunk 14337 2000 agesFail_7 (by omega) (by omega)
  · have h : firstB (fun u => Rule30Window.centerBits.testBit (12908 + u)) 29 = true := by
      decide +kernel
    have ff := (firstB_iff _ _).1 h
    have eq : ∀ i, i ≤ 30 → (fun u => cell (12908 + u) 0) i =
        (fun u => Rule30Window.centerBits.testBit (12908 + u)) i :=
      fun i hi => Rule30Window.center_eq_bit (12908 + i) (by omega)
    exact ⟨(failed_congr (fun i hi => eq i (by omega))).2 ff.1,
      fun k hk f => ff.2 k hk ((failed_congr (fun i hi => eq i (by omega))).1 f)⟩

/-! ### Barriers -/

/-- **B1.** For rules 90, 150 and 210 every age survives every horizon, and no age ever fails: the
survival half of the route is B1-true, the failure half is what escapes B1. -/
theorem b1_survival_without_failures {g : Bool → Bool → Bool} (hg : g = g90 ∨ g = g150 ∨ g = g210) :
    (∀ w : Nat, ∃ s ≥ w, ∀ t, t < w → ¬ FailedG g (fun u => run g (s + u) 0) t) ∧
      ∀ s t, ¬ FailedG g (fun u => run g (s + u) 0) t := by
  have none : ∀ s t, ¬ FailedG g (fun u => run g (s + u) 0) t := by
    intro s t
    rcases hg with rfl | rfl | rfl
    · exact not_failedG_g90 _ t
    · exact not_failedG_g150 _ t
    · exact not_failedG_run210 s t
  exact ⟨fun w => ⟨w, Nat.le_refl w, fun t _ => none w t⟩, none⟩

open Rule30Ether Rule30EtherWallWitness in
/-- **B2.** On all four ether-wall witnesses late survival fails already at width `8`. -/
theorem b2_no_late_survival :
    (¬ ∀ w : Nat, ∃ s ≥ w, ∀ t, t < w →
      ¬ Failed (fun u => Rule30Realization.evol (wallY w1010 3 1 6 wsA) (s + u) 0) t) ∧
    (¬ ∀ w : Nat, ∃ s ≥ w, ∀ t, t < w →
      ¬ Failed (fun u => Rule30Realization.evol (wallY w0001 5 0 4 ws0) (s + u) 0) t) ∧
    (¬ ∀ w : Nat, ∃ s ≥ w, ∀ t, t < w →
      ¬ Failed (fun u => Rule30Realization.evol (wallY w0011 0 0 2 ws0) (s + u) 0) t) ∧
    (¬ ∀ w : Nat, ∃ s ≥ w, ∀ t, t < w →
      ¬ Failed (fun u => Rule30Realization.evol (wallY w0111 2 2 7 ws2) (s + u) 0) t) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, _, surv⟩ := h 8
    obtain ⟨l, hl, ff⟩ := (ether_wall_restarts s).1
    exact surv l (by omega) ff.1
  · obtain ⟨s, _, surv⟩ := h 8
    obtain ⟨l, hl, ff⟩ := (ether_wall_restarts s).2.1
    exact surv l (by omega) ff.1
  · obtain ⟨s, _, surv⟩ := h 8
    obtain ⟨l, hl, ff⟩ := (ether_wall_restarts s).2.2.1
    exact surv l (by omega) ff.1
  · obtain ⟨s, _, surv⟩ := h 8
    obtain ⟨l, hl, ff⟩ := (ether_wall_restarts s).2.2.2
    exact surv l (by omega) ff.1

end Ruliology.CellularAutomata.Rule30GapAndEchoBridges
