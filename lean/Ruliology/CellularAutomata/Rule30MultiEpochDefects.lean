module

public import Ruliology.CellularAutomata.Rule30DefectRecurrence

/-!
# Multi-epoch defects of the white restart: occupied runs, sit chains and post-cancel fronts

Fix an age `s` and write `Δ_t = Delta s t` for the defect of the real left half against the white
restart, over the background `B_t = Bg s t` (the white restart itself). A front at `0`
(`Δ_t(-1) = true`) is an *occupied* tick.

**Occupied runs.** An occupied tick that does not fail is white
(`Rule30DefectRecurrence.white_of_defect_minus_one`), so a failure-free occupied run is a white run
of the center: `occupied_run_le_white_run`. If every window of `W + 1` ticks from `T` on contains a
black center (`WhiteRunsLe T W`) then every failure-free occupied run lasts at most `W` ticks
(`occupied_run_le_of_white_runs`) and every sit chain closed by a cancellation has at most `W - 1`
sits (`sits_lt_of_white_runs`). An eventual period `P` of the center gives `WhiteRunsLe T (P - 1)`
(`white_runs_of_period`), because an all-white period would make the center eventually constant
(`Rule30Prize.center_not_eventually_period_one`), so occupied runs are shorter than any eventual
period (`occupied_run_lt_period`).

**Episodes.** From an occupied tick `t` on a surviving age, the occupied run ends after exactly `k`
sits and a cancellation at `t + k` iff the ticks `t, …, t + k` are white, `Δ(-2)` is clear on the
first `k` of them and carries a follower on the last (`occupied_episode_iff`). In terms of the
third defect row and the background, `k + 1` sits then a cancellation happen iff `Δ_t(-2)` is clear,
`Δ(-3) = ¬B(-2)` on the next `k` sit ticks and `Δ(-3) = B(-2)` on the last one
(`sits_then_cancel_succ_iff`, from `sit_spawns_follower`).

**Post-cancel fronts.** Let a cancellation happen on a white tick with a pair of defects on
`-1, -2`, with `-3, …, -e` clear and a third defect on `-(e + 1)`. For `e ≥ 4` the new defect
profile is `0` on `-1`, `¬(B(-1) ⊕ B(-2))` on `-2`, `¬B(-3)` on `-3`, clear on `-(e-1), …, -4`
and a defect on `-e` (`post_cancel_profile`), so the post-cancel front `J` obeys an exact
trichotomy (`post_cancel_front_iff`):
`J = 1` iff `B(-1) ⊕ B(-2) = 0`; `J = 2` iff `B(-1) ⊕ B(-2) = 1` and `B(-3) = 0`;
`J = e - 1` iff `B(-1) ⊕ B(-2) = 1` and `B(-3) = 1`. In particular `J ≤ e - 1`
(`post_cancel_jump_le`). For any configuration `J = 1` iff `Δ(-3) ⊕ B(-1) ⊕ B(-2) = 0`
(`post_cancel_front_one_iff`), and for `e = 3` the profile is `¬(B(-1) ⊕ B(-2))`, `B(-3)` on
`-2, -3` (`post_cancel_gap_three`). The singleton forms are `singleton_post_cancel_front_iff` and
`singleton_post_cancel_jump_le`.

**Two epochs.** After a cancellation with post-cancel front `J`, the restart survives `J` more ticks
and fails at `t + 1 + J` iff the center is black there (`second_epoch_failure_iff`). From age time
`0`: an initial gap `d`, `k` sits, a cancellation and a post-cancel front `J` make `d + k + 1 + J` the
first failure iff the center is black there (`two_epoch_first_failure_iff`).

**Comparison with rule 210.** Under rule 210 a cancellation on a black step produces the same
post-cancel profile with the first background bit complemented (`post_cancel_profile_g210`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MultiEpochDefects

open Rule30Jen Rule30DrivenLeft Rule30MarkedGaps Rule30GapAndEchoBridges Rule30DefectRecurrence

/-- The white-restart background of age `s`. -/
abbrev Bg (s t : Nat) (p : Int) : Bool := L (fun u => cell (s + u) 0) (fun _ => false) t p

/-! ### Occupied runs are white runs -/

theorem not_failed_of_white {s t : Nat} (off : cell (s + t) 0 = false) :
    ¬ Failed (fun u => cell (s + u) 0) t := fun f => by
  have h := ((failed_iff_delta s t).1 f).1
  rw [off] at h
  cases h

theorem survives_succ_of_white {s t : Nat} (surv : Survives s t) (off : cell (s + t) 0 = false) :
    Survives s (t + 1) := fun u hu => by
  by_cases lt : u < t
  · exact surv u lt
  · rw [show u = t by omega]
    exact not_failed_of_white off

theorem survives_mono {s m n : Nat} (surv : Survives s n) (h : m ≤ n) : Survives s m :=
  fun u hu => surv u (by omega)

theorem occupied_white {s t m : Nat} (surv : Survives s (t + m))
    (occ : ∀ j, j < m → Delta s (t + j) (-1) = true) :
    ∀ j, j < m → cell (s + (t + j)) 0 = false := fun j hj =>
  white_of_defect_minus_one (surv (t + j) (by omega)) (occ j hj)

/-- **Occupied-run cap**: a failure-free occupied run is a white run of the center. -/
theorem occupied_run_le_white_run {s t m W : Nat} (surv : Survives s (t + m))
    (occ : ∀ j, j < m → Delta s (t + j) (-1) = true)
    (black : ∃ j, j ≤ W ∧ cell (s + (t + j)) 0 = true) : m ≤ W := by
  obtain ⟨j, hj, on⟩ := black
  apply Nat.le_of_not_lt
  intro lt
  rw [occupied_white surv occ j (by omega)] at on
  cases on

/-- From tick `T` on, every window of `W + 1` consecutive ticks contains a black center. -/
def WhiteRunsLe (T W : Nat) : Prop := ∀ u, T ≤ u → ∃ j, j ≤ W ∧ cell (u + j) 0 = true

theorem occupied_run_le_of_white_runs {s t m T W : Nat} (runs : WhiteRunsLe T W)
    (hT : T ≤ s + t) (surv : Survives s (t + m))
    (occ : ∀ j, j < m → Delta s (t + j) (-1) = true) : m ≤ W := by
  obtain ⟨j, hj, on⟩ := runs (s + t) hT
  exact occupied_run_le_white_run surv occ ⟨j, hj, by rw [← Nat.add_assoc]; exact on⟩

/-- **An eventual period bounds the white runs**, unless the center is eventually white, which it
is not. -/
theorem white_runs_of_period {T P : Nat} (hP : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) : WhiteRunsLe T (P - 1) := by
  intro u hu
  by_cases h : ∃ j, j ≤ P - 1 ∧ cell (u + j) 0 = true
  · exact h
  · exfalso
    have allw : ∀ n, cell (u + n) 0 = false := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        by_cases lt : n < P
        · cases e : cell (u + n) 0
          · rfl
          · exact absurd ⟨n, by omega, e⟩ h
        · have e := per (u + (n - P)) (by omega)
          rw [show u + (n - P) + P = u + n by omega] at e
          rw [e]
          exact ih (n - P) (by omega)
    apply Rule30Prize.center_not_eventually_period_one
    refine ⟨u, fun t ht => ?_⟩
    have a := allw (t + 1 - u)
    have b := allw (t - u)
    rw [show u + (t + 1 - u) = t + 1 by omega] at a
    rw [show u + (t - u) = t by omega] at b
    show cell (t + 1) 0 = cell t 0
    rw [a, b]

/-- **Occupied runs are shorter than any eventual period.** -/
theorem occupied_run_lt_period {T P s t m : Nat} (hP : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (hT : T ≤ s + t)
    (surv : Survives s (t + m)) (occ : ∀ j, j < m → Delta s (t + j) (-1) = true) : m < P := by
  have h := occupied_run_le_of_white_runs (white_runs_of_period hP per) hT surv occ
  omega

/-! ### Occupied episodes: sits closed by a cancellation -/

/-- `k` sits from tick `t` on, closed by a cancellation at `t + k`. -/
def SitsThenCancel (s t k : Nat) : Prop :=
  (∀ j, j ≤ k → cell (s + (t + j)) 0 = false) ∧
    (∀ j, j < k → Delta s (t + j) (-2) = false) ∧ Delta s (t + k) (-2) = true

theorem occupied_of_sits {s t k : Nat} (here : Delta s t (-1) = true)
    (white : ∀ j, j ≤ k → cell (s + (t + j)) 0 = false)
    (sits : ∀ j, j < k → Delta s (t + j) (-2) = false) :
    ∀ j, j ≤ k → Delta s (t + j) (-1) = true := by
  intro j
  induction j with
  | zero => intro _; simpa using here
  | succ j ih =>
    intro hj
    have e := arrival_dichotomy (white j (by omega)) (ih (by omega))
    rw [sits j (by omega)] at e
    rw [show t + (j + 1) = t + j + 1 by omega, e]
    rfl

/-- **Occupied episode**: exactly `k` sits and a cancellation, characterized at the boundary. -/
theorem occupied_episode_iff {s t k : Nat} (surv : Survives s t) (here : Delta s t (-1) = true) :
    (Survives s (t + k + 1) ∧ (∀ j, j ≤ k → Delta s (t + j) (-1) = true) ∧
        Delta s (t + k + 1) (-1) = false) ↔ SitsThenCancel s t k := by
  constructor
  · rintro ⟨surv', occ, gone⟩
    have white : ∀ j, j ≤ k → cell (s + (t + j)) 0 = false := fun j hj =>
      white_of_defect_minus_one (surv' (t + j) (by omega)) (occ j hj)
    refine ⟨white, fun j hj => ?_, ?_⟩
    · have e := arrival_dichotomy (white j (by omega)) (occ j (by omega))
      rw [show t + j + 1 = t + (j + 1) by omega, occ (j + 1) (by omega)] at e
      cases h : Delta s (t + j) (-2)
      · rfl
      · rw [h] at e
        cases e
    · have e := arrival_dichotomy (white k (Nat.le_refl k)) (occ k (Nat.le_refl k))
      rw [gone] at e
      cases h : Delta s (t + k) (-2)
      · rw [h] at e
        cases e
      · rfl
  · rintro ⟨white, sits, cancel⟩
    have occ := occupied_of_sits here white sits
    refine ⟨fun u hu => ?_, occ, ?_⟩
    · by_cases lt : u < t
      · exact surv u lt
      · have w := white (u - t) (by omega)
        rw [show t + (u - t) = u by omega] at w
        exact not_failed_of_white w
    · have e := arrival_dichotomy (white k (Nat.le_refl k)) (occ k (Nat.le_refl k))
      rw [cancel] at e
      exact e

/-- The follower spawned by a sit of the singleton. -/
theorem sit_follower {s t : Nat} (here : Delta s t (-1) = true) (clear : Delta s t (-2) = false) :
    Delta s (t + 1) (-2) = xor (Delta s t (-3)) (!Bg s t (-2)) :=
  sit_spawns_follower (c := fun u => cell (s + u) 0) (X := cell s) (Y := fun _ => false) here clear

theorem xor_not_eq_false {a b : Bool} : xor a (!b) = false ↔ a = !b := by
  cases a <;> cases b <;> decide

theorem xor_not_eq_true {a b : Bool} : xor a (!b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- **Sit chains through the third row**: `k + 1` sits and a cancellation happen iff `-2` starts
clear, the third defect row is `¬B(-2)` on the next `k` sit ticks and `B(-2)` on the last one. -/
theorem sits_then_cancel_succ_iff {s t k : Nat} (here : Delta s t (-1) = true) :
    SitsThenCancel s t (k + 1) ↔
      (∀ j, j ≤ k + 1 → cell (s + (t + j)) 0 = false) ∧ Delta s t (-2) = false ∧
        (∀ j, j < k → Delta s (t + j) (-3) = !Bg s (t + j) (-2)) ∧
        Delta s (t + k) (-3) = Bg s (t + k) (-2) := by
  constructor
  · rintro ⟨white, sits, cancel⟩
    have occ := occupied_of_sits here white sits
    have fol : ∀ j, j ≤ k →
        Delta s (t + (j + 1)) (-2) = xor (Delta s (t + j) (-3)) (!Bg s (t + j) (-2)) := by
      intro j hj
      rw [show t + (j + 1) = t + j + 1 by omega]
      exact sit_follower (occ j (by omega)) (sits j (by omega))
    refine ⟨white, by simpa using sits 0 (by omega), fun j hj => ?_, ?_⟩
    · have e := fol j (by omega)
      rw [sits (j + 1) (by omega)] at e
      exact xor_not_eq_false.1 e.symm
    · have e := fol k (Nat.le_refl k)
      rw [cancel] at e
      exact xor_not_eq_true.1 e.symm
  · rintro ⟨white, clear0, cont, last⟩
    have P : ∀ j, j ≤ k → Delta s (t + j) (-1) = true ∧ Delta s (t + j) (-2) = false := by
      intro j
      induction j with
      | zero => intro _; exact ⟨by simpa using here, by simpa using clear0⟩
      | succ j ih =>
        intro hj
        obtain ⟨o, c⟩ := ih (by omega)
        have e := arrival_dichotomy (white j (by omega)) o
        rw [c] at e
        refine ⟨by rw [show t + (j + 1) = t + j + 1 by omega, e]; rfl, ?_⟩
        rw [show t + (j + 1) = t + j + 1 by omega, sit_follower o c]
        exact xor_not_eq_false.2 (cont j (by omega))
    refine ⟨white, fun j hj => (P j (by omega)).2, ?_⟩
    obtain ⟨o, c⟩ := P k (Nat.le_refl k)
    rw [show t + (k + 1) = t + k + 1 by omega, sit_follower o c]
    exact xor_not_eq_true.2 last

/-- **Sit-chain cap**: under `WhiteRunsLe T W`, a sit chain closed by a cancellation has fewer
than `W` sits. -/
theorem sits_lt_of_white_runs {s t k T W : Nat} (runs : WhiteRunsLe T W) (hT : T ≤ s + t)
    (h : SitsThenCancel s t k) : k < W := by
  obtain ⟨j, hj, on⟩ := runs (s + t) hT
  apply Nat.lt_of_not_le
  intro le
  have w := h.1 j (by omega)
  rw [← Nat.add_assoc, on] at w
  cases w

/-! ### The post-cancel front law -/

section PostCancel

variable {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}

/-- **The post-cancel profile** when the third defect sits at `-(e + 1)`, `e ≥ 4`. -/
theorem post_cancel_profile {e : Nat} (he : 4 ≤ e) (off : c t = false)
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → Dif c X Y t p = false)
    (third : Dif c X Y t (-(e : Int) - 1) = true) :
    Dif c X Y (t + 1) (-1) = false ∧
      Dif c X Y (t + 1) (-2) = !(xor (L c Y t (-1)) (L c Y t (-2))) ∧
      Dif c X Y (t + 1) (-3) = !L c Y t (-3) ∧
      (∀ p : Int, -(e : Int) + 1 ≤ p → p ≤ -4 → Dif c X Y (t + 1) p = false) ∧
      Dif c X Y (t + 1) (-(e : Int)) = true := by
  refine ⟨cancel_law off here follower, ?_, ?_, fun p lo hi => ?_, ?_⟩
  · rw [dif_recurrence (p := -2) t (by omega), show (-2 : Int) - 1 = -3 by omega,
      show (-2 : Int) + 1 = -1 by omega, clear (-3) (by omega) (by omega), here, follower]
    cases L c Y t (-1) <;> cases L c Y t (-2) <;> rfl
  · rw [dif_recurrence (p := -3) t (by omega), show (-3 : Int) - 1 = -4 by omega,
      show (-3 : Int) + 1 = -2 by omega, clear (-4) (by omega) (by omega),
      clear (-3) (by omega) (by omega), follower]
    cases L c Y t (-2) <;> cases L c Y t (-3) <;> rfl
  · rw [dif_recurrence (p := p) t (by omega), clear (p - 1) (by omega) (by omega),
      clear p (by omega) (by omega), clear (p + 1) (by omega) (by omega)]
    cases L c Y t (p + 1) <;> cases L c Y t p <;> rfl
  · rw [dif_recurrence (p := -(e : Int)) t (by omega), third, clear (-(e : Int)) (by omega) (by omega),
      clear (-(e : Int) + 1) (by omega) (by omega)]
    cases L c Y t (-(e : Int) + 1) <;> cases L c Y t (-(e : Int)) <;> rfl

theorem front_iff_of_front {Δ : Int → Bool} {J J0 : Nat} (h0 : Front Δ J0) :
    Front Δ J ↔ J = J0 :=
  ⟨fun h => front_unique h h0, fun h => h ▸ h0⟩

/-- **Exact post-cancel front trichotomy** (`e ≥ 4`). -/
theorem post_cancel_front_iff {e J : Nat} (he : 4 ≤ e) (off : c t = false)
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → Dif c X Y t p = false)
    (third : Dif c X Y t (-(e : Int) - 1) = true) :
    Front (Dif c X Y (t + 1)) J ↔
      (J = 1 ∧ xor (L c Y t (-1)) (L c Y t (-2)) = false) ∨
        (J = 2 ∧ xor (L c Y t (-1)) (L c Y t (-2)) = true ∧ L c Y t (-3) = false) ∨
        (J = e - 1 ∧ xor (L c Y t (-1)) (L c Y t (-2)) = true ∧ L c Y t (-3) = true) := by
  obtain ⟨d1, d2, d3, dmid, de⟩ := post_cancel_profile he off here follower clear third
  cases hb : xor (L c Y t (-1)) (L c Y t (-2))
  · have h1 : Front (Dif c X Y (t + 1)) 1 := by
      refine ⟨fun p lo hi => ?_, ?_⟩
      · rw [show p = -1 by omega]
        exact d1
      · rw [show -((1 : Nat) : Int) - 1 = -2 by omega, d2, hb]
        rfl
    rw [front_iff_of_front h1]
    constructor
    · intro h
      exact Or.inl ⟨h, rfl⟩
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
      · exact h
      · cases h
      · cases h
  · cases h3 : L c Y t (-3)
    · have h2 : Front (Dif c X Y (t + 1)) 2 := by
        refine ⟨fun p lo hi => ?_, ?_⟩
        · rcases (show p = -1 ∨ p = -2 by omega) with rfl | rfl
          · exact d1
          · rw [d2, hb]
            rfl
        · rw [show -((2 : Nat) : Int) - 1 = -3 by omega, d3, h3]
          rfl
      rw [front_iff_of_front h2]
      constructor
      · intro h
        exact Or.inr (Or.inl ⟨h, rfl, rfl⟩)
      · rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩)
        · cases h
        · exact h
        · cases h
    · have he1 : Front (Dif c X Y (t + 1)) (e - 1) := by
        refine ⟨fun p lo hi => ?_, ?_⟩
        · by_cases q1 : p = -1
          · rw [q1]
            exact d1
          by_cases q2 : p = -2
          · rw [q2, d2, hb]
            rfl
          by_cases q3 : p = -3
          · rw [q3, d3, h3]
            rfl
          exact dmid p (by omega) (by omega)
        · rw [show -((e - 1 : Nat) : Int) - 1 = -(e : Int) by omega]
          exact de
      rw [front_iff_of_front he1]
      constructor
      · intro h
        exact Or.inr (Or.inr ⟨h, rfl, rfl⟩)
      · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, _, _⟩)
        · cases h
        · cases h
        · exact h

/-- **The post-cancel jump is at most the third-defect gap minus one** (`e ≥ 4`). -/
theorem post_cancel_jump_le {e J : Nat} (he : 4 ≤ e) (off : c t = false)
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → Dif c X Y t p = false)
    (third : Dif c X Y t (-(e : Int) - 1) = true) (h : Front (Dif c X Y (t + 1)) J) :
    1 ≤ J ∧ J ≤ e - 1 := by
  rcases (post_cancel_front_iff he off here follower clear third).1 h with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- **A unit post-cancel front**, for any configuration. -/
theorem post_cancel_front_one_iff (off : c t = false)
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true) :
    Front (Dif c X Y (t + 1)) 1 ↔
      xor (xor (Dif c X Y t (-3)) (L c Y t (-1))) (L c Y t (-2)) = false := by
  have d1 := cancel_law off here follower
  have d2 := cancel_next (c := c) (X := X) (Y := Y) (t := t) here follower
  constructor
  · rintro ⟨_, edge⟩
    rw [show -((1 : Nat) : Int) - 1 = -2 by omega, d2] at edge
    revert edge
    cases xor (xor (Dif c X Y t (-3)) (L c Y t (-1))) (L c Y t (-2)) <;> simp
  · intro h
    refine ⟨fun p lo hi => ?_, ?_⟩
    · rw [show p = -1 by omega]
      exact d1
    · rw [show -((1 : Nat) : Int) - 1 = -2 by omega, d2, h]
      rfl

/-- **Gap three**: the post-cancel profile on `-2, -3` when the third defect sits at `-4`. -/
theorem post_cancel_gap_three (off : c t = false)
    (here : Dif c X Y t (-1) = true) (follower : Dif c X Y t (-2) = true)
    (d3 : Dif c X Y t (-3) = false) (d4 : Dif c X Y t (-4) = true) :
    Dif c X Y (t + 1) (-2) = !(xor (L c Y t (-1)) (L c Y t (-2))) ∧
      Dif c X Y (t + 1) (-3) = L c Y t (-3) ∧
      (Front (Dif c X Y (t + 1)) 2 ↔
        xor (L c Y t (-1)) (L c Y t (-2)) = true ∧ L c Y t (-3) = true) := by
  have d1 := cancel_law off here follower
  have e2 : Dif c X Y (t + 1) (-2) = !(xor (L c Y t (-1)) (L c Y t (-2))) := by
    rw [dif_recurrence (p := -2) t (by omega), show (-2 : Int) - 1 = -3 by omega,
      show (-2 : Int) + 1 = -1 by omega, d3, here, follower]
    cases L c Y t (-1) <;> cases L c Y t (-2) <;> rfl
  have e3 : Dif c X Y (t + 1) (-3) = L c Y t (-3) := by
    rw [dif_recurrence (p := -3) t (by omega), show (-3 : Int) - 1 = -4 by omega,
      show (-3 : Int) + 1 = -2 by omega, d4, d3, follower]
    cases L c Y t (-2) <;> cases L c Y t (-3) <;> rfl
  refine ⟨e2, e3, ?_⟩
  constructor
  · rintro ⟨cl, edge⟩
    have z := cl (-2) (by omega) (by omega)
    rw [e2] at z
    rw [show -((2 : Nat) : Int) - 1 = -3 by omega, e3] at edge
    refine ⟨?_, edge⟩
    revert z
    cases xor (L c Y t (-1)) (L c Y t (-2)) <;> simp
  · rintro ⟨hb, h3⟩
    refine ⟨fun p lo hi => ?_, ?_⟩
    · rcases (show p = -1 ∨ p = -2 by omega) with rfl | rfl
      · exact d1
      · rw [e2, hb]
        rfl
    · rw [show -((2 : Nat) : Int) - 1 = -3 by omega, e3, h3]

end PostCancel

/-! ### Comparison with rules 210 and 150 -/

section B1Controls

open Rule30Realization Rule30MarkedGapsBarriers

variable {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}

/-- **Rule 210**: the same post-cancel profile with the first background bit flipped; the
cancellation happens on a black tick. -/
theorem post_cancel_profile_g210 {e : Nat} (he : 4 ≤ e) (on : c t = true)
    (here : DifG g210 c X Y t (-1) = true) (follower : DifG g210 c X Y t (-2) = true)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → DifG g210 c X Y t p = false)
    (third : DifG g210 c X Y t (-(e : Int) - 1) = true) :
    DifG g210 c X Y (t + 1) (-1) = false ∧
      DifG g210 c X Y (t + 1) (-2) = xor (LG g210 c Y t (-1)) (LG g210 c Y t (-2)) ∧
      DifG g210 c X Y (t + 1) (-3) = !LG g210 c Y t (-3) ∧
      (∀ p : Int, -(e : Int) + 1 ≤ p → p ≤ -4 → DifG g210 c X Y (t + 1) p = false) ∧
      DifG g210 c X Y (t + 1) (-(e : Int)) = true := by
  refine ⟨?_, ?_, ?_, fun p lo hi => ?_, ?_⟩
  · rw [boundaryG_g210, follower, on, here]
    rfl
  · rw [difG_g210_step (p := -2) t (by omega), show (-2 : Int) - 1 = -3 by omega,
      show (-2 : Int) + 1 = -1 by omega, clear (-3) (by omega) (by omega), here, follower]
    cases LG g210 c Y t (-1) <;> cases LG g210 c Y t (-2) <;> rfl
  · rw [difG_g210_step (p := -3) t (by omega), show (-3 : Int) - 1 = -4 by omega,
      show (-3 : Int) + 1 = -2 by omega, clear (-4) (by omega) (by omega),
      clear (-3) (by omega) (by omega), follower]
    cases LG g210 c Y t (-2) <;> cases LG g210 c Y t (-3) <;> rfl
  · rw [difG_g210_step (p := p) t (by omega), clear (p - 1) (by omega) (by omega),
      clear p (by omega) (by omega), clear (p + 1) (by omega) (by omega)]
    cases LG g210 c Y t (p + 1) <;> cases LG g210 c Y t p <;> rfl
  · rw [difG_g210_step (p := -(e : Int)) t (by omega), third,
      clear (-(e : Int)) (by omega) (by omega), clear (-(e : Int) + 1) (by omega) (by omega)]
    cases LG g210 c Y t (-(e : Int) + 1) <;> cases LG g210 c Y t (-(e : Int)) <;> rfl

/-- **Rule 150**: a pair on `-1, -2` with `-3, -4` clear always cancels to a front at `2`,
whatever the driver and the background. -/
private theorem post_cancel_front_two_g150 (here : DifG g150 c X Y t (-1) = true)
    (follower : DifG g150 c X Y t (-2) = true) (d3 : DifG g150 c X Y t (-3) = false)
    (d4 : DifG g150 c X Y t (-4) = false) : Front (DifG g150 c X Y (t + 1)) 2 := by
  have e1 : DifG g150 c X Y (t + 1) (-1) = false := by
    rw [(boundaryG_g150_g90 (c := c) (X := X) (Y := Y) t).1, follower, here]
    rfl
  have e2 : DifG g150 c X Y (t + 1) (-2) = false := by
    rw [difG_g150_step t (by omega), show (-2 : Int) - 1 = -3 by omega,
      show (-2 : Int) + 1 = -1 by omega, d3, follower, here]
    rfl
  have e3 : DifG g150 c X Y (t + 1) (-3) = true := by
    rw [difG_g150_step t (by omega), show (-3 : Int) - 1 = -4 by omega,
      show (-3 : Int) + 1 = -2 by omega, d4, d3, follower]
    rfl
  refine ⟨fun p lo hi => ?_, ?_⟩
  · rcases (show p = -1 ∨ p = -2 by omega) with rfl | rfl
    · exact e1
    · exact e2
  · rw [show -((2 : Nat) : Int) - 1 = -3 by omega]
    exact e3

end B1Controls

/-- **Singleton post-cancel trichotomy** over the white-restart background. -/
theorem singleton_post_cancel_front_iff {s t e J : Nat} (he : 4 ≤ e)
    (off : cell (s + t) 0 = false) (here : Delta s t (-1) = true)
    (follower : Delta s t (-2) = true)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → Delta s t p = false)
    (third : Delta s t (-(e : Int) - 1) = true) :
    Front (Delta s (t + 1)) J ↔
      (J = 1 ∧ xor (Bg s t (-1)) (Bg s t (-2)) = false) ∨
        (J = 2 ∧ xor (Bg s t (-1)) (Bg s t (-2)) = true ∧ Bg s t (-3) = false) ∨
        (J = e - 1 ∧ xor (Bg s t (-1)) (Bg s t (-2)) = true ∧ Bg s t (-3) = true) :=
  post_cancel_front_iff (c := fun u => cell (s + u) 0) (X := cell s) (Y := fun _ => false)
    he off here follower clear third

theorem singleton_post_cancel_jump_le {s t e J : Nat} (he : 4 ≤ e)
    (off : cell (s + t) 0 = false) (here : Delta s t (-1) = true)
    (follower : Delta s t (-2) = true)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → Delta s t p = false)
    (third : Delta s t (-(e : Int) - 1) = true) (h : Front (Delta s (t + 1)) J) :
    1 ≤ J ∧ J ≤ e - 1 :=
  post_cancel_jump_le (c := fun u => cell (s + u) 0) (X := cell s) (Y := fun _ => false)
    he off here follower clear third h

/-! ### Two epochs -/

/-- **Second epoch**: after a cancellation with post-cancel front `J`, survival for `J` more ticks
and failure at `t + 1 + J` iff the center is black there. -/
theorem second_epoch_failure_iff {s t J : Nat} (surv : Survives s t)
    (off : cell (s + t) 0 = false) (here : Delta s t (-1) = true)
    (follower : Delta s t (-2) = true) (h : Front (Delta s (t + 1)) J) :
    1 ≤ J ∧ Survives s (t + 1 + J) ∧
      (Failed (fun u => cell (s + u) 0) (t + 1 + J) ↔ cell (s + (t + 1 + J)) 0 = true) :=
  ⟨front_after_cancel off here follower h, epoch (survives_succ_of_white surv off) h⟩

theorem first_failure_iff_failed {s l : Nat} (surv : Survives s l) :
    FirstFailure (fun u => cell (s + u) 0) l ↔ Failed (fun u => cell (s + u) 0) l :=
  ⟨fun f => f.1, fun f => ⟨f, surv⟩⟩

/-- **Two epochs from age time `0`**: gap `d`, `k` sits, a cancellation, post-cancel front `J`. -/
theorem two_epoch_first_failure_iff {s d k J : Nat} (h0 : Front (Delta s 0) d)
    (episode : SitsThenCancel s d k) (h1 : Front (Delta s (d + k + 1)) J) :
    1 ≤ J ∧ Survives s (d + k + 1 + J) ∧
      (FirstFailure (fun u => cell (s + u) 0) (d + k + 1 + J) ↔
        cell (s + (d + k + 1 + J)) 0 = true) := by
  have e0 := epoch (s := s) (t := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) h0
  rw [Nat.zero_add] at e0
  have arrive : Delta s d (-1) = true := by
    have := (easternmost_reaches_minus_one h0).1
    rwa [Nat.zero_add] at this
  obtain ⟨survk, occ, _⟩ := (occupied_episode_iff e0.1 arrive).2 episode
  obtain ⟨hJ, surv2, iff2⟩ := second_epoch_failure_iff (t := d + k)
    (survives_mono survk (by omega)) (episode.1 k (Nat.le_refl k)) (occ k (Nat.le_refl k))
    episode.2.2 h1
  exact ⟨hJ, surv2, (first_failure_iff_failed surv2).trans iff2⟩


end Ruliology.CellularAutomata.Rule30MultiEpochDefects
