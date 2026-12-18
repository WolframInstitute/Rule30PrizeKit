module

public import Ruliology.CellularAutomata.Rule30GapAndEchoBridges
public import Ruliology.CellularAutomata.Rule30HybridWall

/-!
# Difference recurrence for the white restart: fronts, sits and cancellations

Fix a driver `c` and two left halves `X`, `Y` driven by it. Writing the pointwise difference
`Δ t p = Dif c X Y t p = L c X t p xor L c Y t p` over the reference evolution `B t p = L c Y t p`,
`Rule30GapAndEchoBridges.dif_step` rewrites at every `p ≤ -1` (`dif_recurrence`) as:

`Δ(t+1,p) = Δ(t,p-1) ⊕ (¬B(t,p+1) ∧ Δ(t,p)) ⊕ (¬B(t,p) ∧ Δ(t,p+1)) ⊕ (Δ(t,p) ∧ Δ(t,p+1))`.

At `p = -1` the difference at `0` is `false` (`dif_col0`) and column `0` of `B` is `c t`, giving
`Δ(t+1,-1) = Δ(t,-2) ⊕ (¬c t ∧ Δ(t,-1))` (`dif_recurrence_minus_one`, matching `dif_boundary`).

**Fronts.** `DefectClear Δ d` says `Δ` is `false` on `[-d, -1]`, and `Front Δ d` adds a defect at
`-(d+1)` (packaging the nearest-defect condition of `Rule30GapAndEchoBridges` as a predicate on a
single difference row `Δ : Int → Bool`). For arbitrary multi-defect configurations, with no
finiteness or isolation hypothesis, clear windows shrink by at most one cell per step (`clear_step`)
and the easternmost defect moves east at unit speed (`front_step`), reaching `-1` after `d` steps
and no earlier (`easternmost_reaches_minus_one`). On a white step, a defect at `-1` stays iff `-2`
is clear (`sit_law`) and clears iff `-2` also has a defect (`cancel_law`); a sit updates `-2` by
`Δ(t,-3) ⊕ ¬B(t,-2)` (`sit_spawns_follower`), and a cancellation leaves `Δ(t,-3) ⊕ B(t,-1) ⊕ B(t,-2) ⊕ 1`
at `-2` (`cancel_next`).

**The single-cell seed.** For `Delta s` (the genuine left half against the white restart at age `s`)
a defect at `-1` on a black step is a restart failure (`fails_at_black_of_defect_minus_one`); a
defect at `-1` that clears without failure requires a white step and a defect at `-2`
(`cancel_requires_white_follower`), while one that stays requires a white step and a clear `-2`
(`sit_requires_white_clear`). A front always exists within radius `s + t` (`front_exists`,
`front_lt_age`), and at step `0` it equals the white gap left of column `0` (`front_at_zero_iff`).
Every front determines an arrival step `t + d`: if the center is black there, the restart fails
there (`failure_forecast`, `first_failure_le_forecast`), and `Survives s l` holds iff every arrival
step `< l` is white (`survives_iff_fronts_white`, `late_survival_iff_white_forecasts`).

**Left-permutive comparison rules.** Unit-speed front advance holds for every left-permutive rule
`left ⊕ g(center, right)` (`frontG_step`), including rules 90, 150 and 210. Rule 210 has the
nonlinear difference recurrence with `B(p+1) ∧ Δ(p)` in place of `¬B(p+1) ∧ Δ(p)` (`difG_g210_step`)
and sits on black steps (`boundaryG_g210`), while rules 90 and 150 satisfy linear `B`-independent
recurrences (`difG_g90_step`, `difG_g150_step`, `boundaryG_g150_g90`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DefectRecurrence

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30MarkedGaps Rule30MarkedGapsBarriers
open Rule30GapAndEchoBridges
open Rule30HybridWall (eq_of_xor_false)

/-! ### Difference recurrence over a reference evolution -/
theorem dif_col0 (c : Nat → Bool) (X Y : Int → Bool) (t : Nat) : Dif c X Y t 0 = false := by
  unfold Dif
  rw [L_col0, L_col0]
  cases c t <;> rfl

/-- **Exact `𝔽₂` difference recurrence** around the background `B t = L c Y t`, at every `p ≤ -1`. -/
theorem dif_recurrence {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p ≤ -1) :
    Dif c X Y (t + 1) p =
      xor (xor (xor (Dif c X Y t (p - 1)) ((!L c Y t (p + 1)) && Dif c X Y t p))
        ((!L c Y t p) && Dif c X Y t (p + 1))) (Dif c X Y t p && Dif c X Y t (p + 1)) := by
  rw [dif_step t (by omega)]
  cases Dif c X Y t (p - 1) <;> cases Dif c X Y t p <;> cases Dif c X Y t (p + 1) <;>
    cases L c Y t (p + 1) <;> cases L c Y t p <;> rfl

/-- **Boundary difference recurrence at `-1`.** -/
theorem dif_recurrence_minus_one {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) :
    Dif c X Y (t + 1) (-1) = xor (Dif c X Y t (-2)) ((!c t) && Dif c X Y t (-1)) := by
  rw [dif_boundary]
  cases Dif c X Y t (-1) <;> cases c t <;> rfl

/-! ### Clear windows and fronts, for arbitrary multi-defect configurations -/

def DefectClear (Δ : Int → Bool) (d : Nat) : Prop :=
  ∀ p : Int, -(d : Int) ≤ p → p ≤ -1 → Δ p = false

def Front (Δ : Int → Bool) (d : Nat) : Prop :=
  DefectClear Δ d ∧ Δ (-(d : Int) - 1) = true

theorem clear_mono {Δ : Int → Bool} {d e : Nat} (h : DefectClear Δ d) (he : e ≤ d) :
    DefectClear Δ e :=
  fun p lo hi => h p (by omega) hi

theorem front_zero_iff {Δ : Int → Bool} : Front Δ 0 ↔ Δ (-1) = true := by
  have e : (-((0 : Nat) : Int) - 1) = -1 := by omega
  constructor
  · intro h
    have h2 := h.2
    rw [e] at h2
    exact h2
  · intro h
    refine ⟨fun p lo hi => absurd lo (by omega), ?_⟩
    rw [e]
    exact h

theorem front_unique {Δ : Int → Bool} {d e : Nat} (hd : Front Δ d) (he : Front Δ e) : d = e := by
  rcases Nat.lt_trichotomy d e with h | h | h
  · have z := he.1 (-(d : Int) - 1) (by omega) (by omega)
    rw [hd.2] at z
    cases z
  · exact h
  · have z := hd.1 (-(e : Int) - 1) (by omega) (by omega)
    rw [he.2] at z
    cases z

/-- **Speed-one bound**: a clear window loses at most one cell per tick. -/
theorem clear_step {c : Nat → Bool} {X Y : Int → Bool} {t d : Nat}
    (h : DefectClear (Dif c X Y t) (d + 1)) : DefectClear (Dif c X Y (t + 1)) d := by
  intro p lo hi
  have h0 : Dif c X Y t p = false := h p (by omega) hi
  have hm : Dif c X Y t (p - 1) = false := h (p - 1) (by omega) (by omega)
  have h1 : Dif c X Y t (p + 1) = false := by
    by_cases e : p + 1 ≤ -1
    · exact h (p + 1) (by omega) e
    · rw [show p + 1 = 0 by omega]
      exact dif_col0 c X Y t
  rw [dif_recurrence t hi, h0, hm, h1]
  cases L c Y t (p + 1) <;> cases L c Y t p <;> rfl

/-- **Exact front advance**: the easternmost defect moves one cell east every tick, whatever the
background and whatever follows it. -/
theorem front_step {c : Nat → Bool} {X Y : Int → Bool} {t d : Nat}
    (h : Front (Dif c X Y t) (d + 1)) : Front (Dif c X Y (t + 1)) d := by
  refine ⟨clear_step h.1, ?_⟩
  have e : Dif c X Y t (-((d + 1 : Nat) : Int) - 1) = true := h.2
  have h0 : Dif c X Y t (-(d : Int) - 1) = false := h.1 _ (by omega) (by omega)
  have h1 : Dif c X Y t (-(d : Int) - 1 + 1) = false := by
    by_cases z : d = 0
    · have q : -(d : Int) - 1 + 1 = 0 := by omega
      rw [q]
      exact dif_col0 c X Y t
    · exact h.1 _ (by omega) (by omega)
  rw [dif_recurrence t (by omega), show -(d : Int) - 1 - 1 = -((d + 1 : Nat) : Int) - 1 by omega, e, h0,
    h1]
  cases L c Y t (-(d : Int) - 1 + 1) <;> cases L c Y t (-(d : Int) - 1) <;> rfl

theorem front_travel {c : Nat → Bool} {X Y : Int → Bool} {t d : Nat}
    (h : Front (Dif c X Y t) d) : ∀ j, j ≤ d → Front (Dif c X Y (t + j)) (d - j) := by
  intro j
  induction j with
  | zero => intro _; simpa using h
  | succ j ih =>
    intro hj
    have h' := ih (by omega)
    rw [show d - j = (d - (j + 1)) + 1 by omega] at h'
    rw [← Nat.add_assoc]
    exact front_step h'

/-- **The easternmost defect reaches `-1` in exactly `d` ticks.** -/
theorem easternmost_reaches_minus_one {c : Nat → Bool} {X Y : Int → Bool} {t d : Nat}
    (h : Front (Dif c X Y t) d) :
    Dif c X Y (t + d) (-1) = true ∧ ∀ j, j < d → Dif c X Y (t + j) (-1) = false := by
  refine ⟨?_, fun j hj => (front_travel h j (by omega)).1 (-1) (by omega) (by omega)⟩
  have z := front_travel h d (Nat.le_refl d)
  rw [Nat.sub_self] at z
  exact front_zero_iff.1 z

/-! ### Boundary steps at `-1` -/

theorem boundary_black {c : Nat → Bool} {X Y : Int → Bool} {t : Nat} (on : c t = true) :
    Dif c X Y (t + 1) (-1) = Dif c X Y t (-2) := by
  rw [dif_recurrence_minus_one, on]
  cases Dif c X Y t (-2) <;> rfl

theorem boundary_white {c : Nat → Bool} {X Y : Int → Bool} {t : Nat} (off : c t = false) :
    Dif c X Y (t + 1) (-1) = xor (Dif c X Y t (-2)) (Dif c X Y t (-1)) := by
  rw [dif_recurrence_minus_one, off]
  cases Dif c X Y t (-2) <;> cases Dif c X Y t (-1) <;> rfl

/-- **Sit (`S`)**: on a white tick a defect on `-1` with `-2` clear stays. -/
theorem sit_law {c : Nat → Bool} {X Y : Int → Bool} {t : Nat} (off : c t = false)
    (here : Dif c X Y t (-1) = true) (clear : Dif c X Y t (-2) = false) :
    Dif c X Y (t + 1) (-1) = true := by
  rw [boundary_white off, here, clear]
  rfl

/-- **Cancel (`C`)**: on a white tick a defect on `-1` with a follower on `-2` clears. -/
theorem cancel_law {c : Nat → Bool} {X Y : Int → Bool} {t : Nat} (off : c t = false)
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true) :
    Dif c X Y (t + 1) (-1) = false := by
  rw [boundary_white off, here, follower]
  rfl

/-- **A sit spawns its follower** through the unscreened west hop. -/
theorem sit_spawns_follower {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}
    (here : Dif c X Y t (-1) = true) (clear : Dif c X Y t (-2) = false) :
    Dif c X Y (t + 1) (-2) = xor (Dif c X Y t (-3)) (!L c Y t (-2)) := by
  rw [dif_recurrence t (by omega), show (-2 : Int) - 1 = -3 by omega, show (-2 : Int) + 1 = -1 by omega,
    here, clear]
  cases Dif c X Y t (-3) <;> cases L c Y t (-1) <;> cases L c Y t (-2) <;> rfl

/-- **After a cancellation** the site `-2` holds the defect of `-3` plus the background pair. -/
theorem cancel_next {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true) :
    Dif c X Y (t + 1) (-2) =
      xor (xor (xor (Dif c X Y t (-3)) (L c Y t (-1))) (L c Y t (-2))) true := by
  rw [dif_recurrence t (by omega), show (-2 : Int) - 1 = -3 by omega, show (-2 : Int) + 1 = -1 by omega,
    here, follower]
  cases Dif c X Y t (-3) <;> cases L c Y t (-1) <;> cases L c Y t (-2) <;> rfl

/-! ### The singleton: the real left half against the white restart -/

theorem fails_at_black_of_defect_minus_one {s t : Nat} (on : cell (s + t) 0 = true)
    (here : Delta s t (-1) = true) : Failed (fun u => cell (s + u) 0) t :=
  (failed_iff_delta s t).2 ⟨on, here⟩

theorem white_of_defect_minus_one {s t : Nat} (ok : ¬ Failed (fun u => cell (s + u) 0) t)
    (here : Delta s t (-1) = true) : cell (s + t) 0 = false := by
  cases on : cell (s + t) 0
  · rfl
  · exact absurd (fails_at_black_of_defect_minus_one on here) ok

/-- **Clearing at `-1` without failure requires a white step and a follower at `-2`.** -/
theorem cancel_requires_white_follower {s t : Nat}
    (ok : ¬ Failed (fun u => cell (s + u) 0) t) (here : Delta s t (-1) = true)
    (gone : Delta s (t + 1) (-1) = false) : cell (s + t) 0 = false ∧ Delta s t (-2) = true := by
  have w := white_of_defect_minus_one ok here
  refine ⟨w, ?_⟩
  have e := arrival_dichotomy w here
  rw [gone] at e
  cases h : Delta s t (-2)
  · rw [h] at e
    cases e
  · rfl

/-- **A sit needs a white tick and a clear `-2`.** -/
theorem sit_requires_white_clear {s t : Nat}
    (ok : ¬ Failed (fun u => cell (s + u) 0) t) (here : Delta s t (-1) = true)
    (stay : Delta s (t + 1) (-1) = true) : cell (s + t) 0 = false ∧ Delta s t (-2) = false := by
  have w := white_of_defect_minus_one ok here
  refine ⟨w, ?_⟩
  have e := arrival_dichotomy w here
  rw [stay] at e
  cases h : Delta s t (-2)
  · rfl
  · rw [h] at e
    cases e

theorem front_exists {s : Nat} (hs : 1 ≤ s) (t : Nat) : ∃ d, Front (Delta s t) d := by
  obtain ⟨d, clear, edge⟩ := nearest_defect hs t
  exact ⟨d, fun p lo hi => clear p lo (by omega), edge⟩

/-- **The front stays within `s + t`**: the real left edge is always a defect. -/
theorem front_lt_age {s t d : Nat} (hs : 1 ≤ s) (h : Front (Delta s t) d) : d < s + t := by
  apply Nat.lt_of_not_le
  intro hd
  have e := h.1 (-((s + t : Nat) : Int)) (by omega) (by omega)
  rw [delta_edge hs t] at e
  cases e

/-- At tick `0` the front is the white gap left of the center. -/
theorem front_at_zero_iff {s d : Nat} :
    Front (Delta s 0) d ↔
      (∀ q : Int, -(d : Int) ≤ q → q < 0 → cell s q = false) ∧ cell s (-(d : Int) - 1) = true := by
  have e : ∀ p : Int, p < 0 → Delta s 0 p = cell s p := by
    intro p hp
    rw [delta_eq s 0 (by omega), Nat.add_zero, L_zero hp]
    cases cell s p <;> rfl
  constructor
  · rintro ⟨clear, edge⟩
    refine ⟨fun q lo hq => ?_, ?_⟩
    · rw [← e q hq]
      exact clear q lo (by omega)
    · rw [← e _ (by omega)]
      exact edge
  · rintro ⟨white, black⟩
    refine ⟨fun p lo hi => ?_, ?_⟩
    · rw [e p (by omega)]
      exact white p lo (by omega)
    · rw [e _ (by omega)]
      exact black

/-- **Failure forecast**: a front at `d` makes tick `t + d` a failure if the center is black. -/
theorem failure_forecast {s t d : Nat} (h : Front (Delta s t) d)
    (on : cell (s + (t + d)) 0 = true) : Failed (fun u => cell (s + u) 0) (t + d) := by
  have here : Delta s (t + d) (-1) = true := (easternmost_reaches_minus_one h).1
  exact fails_at_black_of_defect_minus_one on here

theorem no_failure_before_arrival {s t d : Nat} (h : Front (Delta s t) d) :
    ∀ j, j < d → ¬ Failed (fun u => cell (s + u) 0) (t + j) := by
  intro j hj f
  have z := (failed_iff_delta s (t + j)).1 f
  have e : Delta s (t + j) (-1) = false := (easternmost_reaches_minus_one h).2 j hj
  rw [e] at z
  cases z.2

/-- **One epoch**: a front at `d` gives `d` more failure-free ticks, and the next check fails
iff the center is black. -/
theorem epoch {s t d : Nat} (surv : Survives s t) (h : Front (Delta s t) d) :
    Survives s (t + d) ∧
      (Failed (fun u => cell (s + u) 0) (t + d) ↔ cell (s + (t + d)) 0 = true) := by
  refine ⟨fun k hk => ?_, ⟨fun f => ((failed_iff_delta s _).1 f).1, failure_forecast h⟩⟩
  by_cases lt : k < t
  · exact surv k lt
  · have z := no_failure_before_arrival h (k - t) (by omega)
    rwa [show t + (k - t) = k by omega] at z

theorem front_forecast {s l t d : Nat} (surv : Survives s l) (h : Front (Delta s t) d)
    (lt : t + d < l) : cell (s + (t + d)) 0 = false := by
  cases on : cell (s + (t + d)) 0
  · rfl
  · exact absurd (failure_forecast h on) (surv (t + d) lt)

/-- **Survival is exactly whiteness at every forecast tick.** -/
theorem survives_iff_fronts_white (s l : Nat) :
    Survives s l ↔ ∀ t d, t + d < l → Front (Delta s t) d → cell (s + (t + d)) 0 = false := by
  constructor
  · intro surv t d lt h
    exact front_forecast surv h lt
  · intro H k hk f
    obtain ⟨on, here⟩ := (failed_iff_delta s k).1 f
    have w := H k 0 (by omega) (front_zero_iff.2 here)
    rw [Nat.add_zero] at w
    rw [w] at on
    cases on

/-- **Late survival in the defect picture**: arbitrarily late ages whose forecasts are all white. -/
theorem late_survival_iff_white_forecasts :
    LateSurvival ↔ ∀ w : Nat, ∃ s ≥ w, ∀ t d, t + d < w → Front (Delta s t) d →
      cell (s + (t + d)) 0 = false := by
  constructor
  · intro h w
    obtain ⟨s, hs, surv⟩ := h w
    exact ⟨s, hs, (survives_iff_fronts_white s w).1 surv⟩
  · intro h w
    obtain ⟨s, hs, H⟩ := h w
    exact ⟨s, hs, (survives_iff_fronts_white s w).2 H⟩

/-- The first failure comes no later than the first black forecast tick. -/
theorem first_failure_le_forecast {s t d : Nat} (h : Front (Delta s t) d)
    (on : cell (s + (t + d)) 0 = true) :
    ∃ l, l ≤ t + d ∧ FirstFailure (fun u => cell (s + u) 0) l := by
  obtain ⟨l, yes, least⟩ := exists_least_nat (P := fun k => Failed (fun u => cell (s + u) 0) k)
    ⟨t + d, failure_forecast h on⟩
  exact ⟨l, Nat.le_of_not_lt fun lt => least (t + d) lt (failure_forecast h on), yes, least⟩

/-- After a cancellation the front has moved off `-1`. -/
theorem front_after_cancel {s t d : Nat} (off : cell (s + t) 0 = false)
    (here : Delta s t (-1) = true) (follower : Delta s t (-2) = true)
    (h : Front (Delta s (t + 1)) d) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with z | z
  · subst z
    have e := front_zero_iff.1 h
    have c : Delta s (t + 1) (-1) = false :=
      cancel_law (c := fun u => cell (s + u) 0) (X := cell s) (Y := fun _ => false) off here follower
    rw [c] at e
    cases e
  · exact z

/-! ### Left-permutive comparison rules (rules 90, 150 and 210) -/

def DifG (g : Bool → Bool → Bool) (c : Nat → Bool) (X Y : Int → Bool) (t : Nat) (p : Int) : Bool :=
  xor (LG g c X t p) (LG g c Y t p)

theorem LG_succ' (g : Bool → Bool → Bool) (c : Nat → Bool) (s : Int → Bool) {t : Nat} {p : Int}
    (hp : p < 0) : LG g c s (t + 1) p = xor (LG g c s t (p - 1)) (g (LG g c s t p) (LG g c s t (p + 1))) := by
  simp [LG, hp]

theorem LG_col0' (g : Bool → Bool → Bool) (c : Nat → Bool) (s : Int → Bool) (t : Nat) :
    LG g c s t 0 = c t := by
  cases t <;> simp [LG]

theorem difG_zero (g : Bool → Bool → Bool) (c : Nat → Bool) (X Y : Int → Bool) (t : Nat) :
    DifG g c X Y t 0 = false := by
  unfold DifG
  rw [LG_col0', LG_col0']
  cases c t <;> rfl

theorem clearG_step (g : Bool → Bool → Bool) {c : Nat → Bool} {X Y : Int → Bool} {t d : Nat}
    (h : DefectClear (DifG g c X Y t) (d + 1)) : DefectClear (DifG g c X Y (t + 1)) d := by
  intro p lo hi
  have e0 := eq_of_xor_false (h p (by omega) hi)
  have em := eq_of_xor_false (h (p - 1) (by omega) (by omega))
  have e1 : LG g c X t (p + 1) = LG g c Y t (p + 1) := by
    by_cases z : p + 1 ≤ -1
    · exact eq_of_xor_false (h (p + 1) (by omega) z)
    · rw [show p + 1 = 0 by omega, LG_col0', LG_col0']
  unfold DifG
  rw [LG_succ' g c X (by omega), LG_succ' g c Y (by omega), e0, em, e1]
  cases xor (LG g c Y t (p - 1)) (g (LG g c Y t p) (LG g c Y t (p + 1))) <;> rfl

/-- **The front law is pure left permutivity**: it holds for every rule `left ⊕ g(center, right)`,
in particular for rules 90, 150 and 210. -/
theorem frontG_step (g : Bool → Bool → Bool) {c : Nat → Bool} {X Y : Int → Bool} {t d : Nat}
    (h : Front (DifG g c X Y t) (d + 1)) : Front (DifG g c X Y (t + 1)) d := by
  refine ⟨clearG_step g h.1, ?_⟩
  have edge : DifG g c X Y t (-((d + 1 : Nat) : Int) - 1) = true := h.2
  have e0 := eq_of_xor_false (h.1 (-(d : Int) - 1) (by omega) (by omega))
  have e1 : LG g c X t (-(d : Int) - 1 + 1) = LG g c Y t (-(d : Int) - 1 + 1) := by
    by_cases z : d = 0
    · rw [show -(d : Int) - 1 + 1 = 0 by omega, LG_col0', LG_col0']
    · exact eq_of_xor_false (h.1 _ (by omega) (by omega))
  unfold DifG at edge ⊢
  rw [LG_succ' g c X (by omega), LG_succ' g c Y (by omega), e0, e1,
    show -(d : Int) - 1 - 1 = -((d + 1 : Nat) : Int) - 1 by omega]
  revert edge
  cases LG g c X t (-((d + 1 : Nat) : Int) - 1) <;> cases LG g c Y t (-((d + 1 : Nat) : Int) - 1) <;>
    cases g (LG g c Y t (-(d : Int) - 1)) (LG g c Y t (-(d : Int) - 1 + 1)) <;> simp

/-- **Rule 90**: a linear defect law, blind to the background. -/
theorem difG_g90_step {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p < 0) :
    DifG g90 c X Y (t + 1) p = xor (DifG g90 c X Y t (p - 1)) (DifG g90 c X Y t (p + 1)) := by
  unfold DifG
  rw [LG_succ' g90 c X hp, LG_succ' g90 c Y hp]
  cases LG g90 c X t (p - 1) <;> cases LG g90 c Y t (p - 1) <;> cases LG g90 c X t p <;>
    cases LG g90 c Y t p <;> cases LG g90 c X t (p + 1) <;> cases LG g90 c Y t (p + 1) <;> rfl

/-- **Rule 150**: a linear defect law, blind to the background. -/
theorem difG_g150_step {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p < 0) :
    DifG g150 c X Y (t + 1) p =
      xor (xor (DifG g150 c X Y t (p - 1)) (DifG g150 c X Y t p)) (DifG g150 c X Y t (p + 1)) := by
  unfold DifG
  rw [LG_succ' g150 c X hp, LG_succ' g150 c Y hp]
  cases LG g150 c X t (p - 1) <;> cases LG g150 c Y t (p - 1) <;> cases LG g150 c X t p <;>
    cases LG g150 c Y t p <;> cases LG g150 c X t (p + 1) <;> cases LG g150 c Y t (p + 1) <;> rfl

/-- **Rule 210 shares the quadratic `Δ(p) ∧ Δ(p+1)` term**: its defect law is quadratic and background coupled,
with the screening term `B(p+1) ∧ Δ(p)` in place of rule 30's `¬B(p+1) ∧ Δ(p)`. -/
theorem difG_g210_step {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p < 0) :
    DifG g210 c X Y (t + 1) p =
      xor (xor (xor (DifG g210 c X Y t (p - 1)) (LG g210 c Y t (p + 1) && DifG g210 c X Y t p))
        ((!LG g210 c Y t p) && DifG g210 c X Y t (p + 1)))
        (DifG g210 c X Y t p && DifG g210 c X Y t (p + 1)) := by
  unfold DifG
  rw [LG_succ' g210 c X hp, LG_succ' g210 c Y hp]
  cases LG g210 c X t (p - 1) <;> cases LG g210 c Y t (p - 1) <;> cases LG g210 c X t p <;>
    cases LG g210 c Y t p <;> cases LG g210 c X t (p + 1) <;> cases LG g210 c Y t (p + 1) <;> rfl

/-- At `-1`, rule 210 sits on black ticks (rule 30 sits on white ones). -/
theorem boundaryG_g210 {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) :
    DifG g210 c X Y (t + 1) (-1) = xor (DifG g210 c X Y t (-2)) (c t && DifG g210 c X Y t (-1)) := by
  rw [difG_g210_step t (by omega), show (-1 : Int) - 1 = -2 by omega,
    show (-1 : Int) + 1 = 0 by omega, difG_zero, LG_col0']
  cases DifG g210 c X Y t (-2) <;> cases DifG g210 c X Y t (-1) <;> cases c t <;>
    cases LG g210 c Y t (-1) <;> rfl

/-- At `-1`, rule 150 always sits or cancels and rule 90 never sits. -/
theorem boundaryG_g150_g90 {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) :
    DifG g150 c X Y (t + 1) (-1) = xor (DifG g150 c X Y t (-2)) (DifG g150 c X Y t (-1)) ∧
      DifG g90 c X Y (t + 1) (-1) = DifG g90 c X Y t (-2) := by
  constructor
  · rw [difG_g150_step t (by omega), show (-1 : Int) - 1 = -2 by omega,
      show (-1 : Int) + 1 = 0 by omega, difG_zero]
    cases DifG g150 c X Y t (-2) <;> cases DifG g150 c X Y t (-1) <;> rfl
  · rw [difG_g90_step t (by omega), show (-1 : Int) - 1 = -2 by omega,
      show (-1 : Int) + 1 = 0 by omega, difG_zero]
    cases DifG g90 c X Y t (-2) <;> rfl

end Ruliology.CellularAutomata.Rule30DefectRecurrence
