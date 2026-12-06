module

public import Ruliology.CellularAutomata.Rule30MarkedGaps
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder
public import Ruliology.CellularAutomata.Rule30EtherWallWitness

/-!
# White-left restarts against the barriers B1 and B2, and periodic drivers

`Rule30MarkedGaps.problem1_of_first_failures` reduces Problem 1 to unbounded first-failure delays
of the white-left restart driven by the singleton center column. This module tests that route.

**B1: rules 90, 150, 210.** For `left xor g(center, right)` the white restart `LG g` can check the
left neighbour only at a *visible* tick, where `g (c t) _` does not depend on the right input
(`FailedG`). Rule 30 (`g30 = or`) is visible exactly on black ticks (`firstFailureG_g30_iff`).
Rules 90 and 150 have no visible value: their check never fires, for any driver
(`not_failedG_g90`, `not_failedG_g150`). Rule 210 is visible on black ticks like rule 30, but its
singleton center `1, 0, 0, …` never fails (`not_failedG_run210`). So the B1 rules have no first
failure at all on their singletons (`no_first_failure_b1`), while the reduction is rule-generic
(`not_eventuallyPeriodic_of_first_failuresG`, which gives back `problem1_of_first_failures` for
`g30`).

**The singleton.** Age `0` never fails (`age_zero_never_fails`). If cells `-g, …, -1` are white at
age `s`, no failure comes before `g` (`no_failure_before_gap`); if also `-(g + 1)` is black, the
check at `g` fires iff the center at `s + g` is black (`failed_at_gap_iff`). So the first failure is
the gap exactly for a `Mark` (`first_failure_eq_gap_iff`) and lies strictly beyond an unmarked gap
(`gap_lt_first_failure`).

**Periodic drivers.** Every nonzero periodic driver of period `P ≤ 12` makes the white restart fail
within 33 ticks (`periodic_driver_fails`, a kernel check over all 8,178 words). With
`Rule30MarkedGaps.accepting_phase_of_late_gaps`, arbitrarily wide white intervals beside the center
exclude every eventual period `P ≤ 12` (`no_small_period_of_gaps`), and every period at all if
every nonzero periodic driver fails (`problem1_of_gaps_and_periodic_failures`). The exact delays
of the lasso words `10`, `001`, `011`, `0001`, `0011`, `0111` in every rotation are `lasso_delay`.

**B2: `Rule30EtherWallWitness`.** On the four ether-wall configurations (center `1010…` and the
words `0001`, `0011`, `0111`) every restart fails, after a delay of at most `7` fixed by the age
mod `4` (`ether_wall_delay`, `ether_wall_delay_le`), and no white run beside the center is longer
than `6` (`ether_wall_white_run`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MarkedGapsBarriers

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30MarkedGaps
open Rule30PeriodTwoLadder (orb orb_succ testBit_L rn)

/-! ### B1: the white restart of a left-permutive rule `left xor g(center, right)` -/

/-- The left half of the rule `left xor g(center, right)` driven at position `0` by `c`. -/
def LG (g : Bool → Bool → Bool) (c : Nat → Bool) (s : Int → Bool) : Nat → Int → Bool
  | 0, p => if p < 0 then s p else c 0
  | t + 1, p =>
    if p < 0 then xor (LG g c s t (p - 1)) (g (LG g c s t p) (LG g c s t (p + 1))) else c (t + 1)

/-- The white-restart check of rule `g`: at a tick where `g (c t)` ignores the right input, the
left neighbour is forced to be `c (t + 1) xor g (c t) false`. -/
def FailedG (g : Bool → Bool → Bool) (c : Nat → Bool) (t : Nat) : Prop :=
  g (c t) false = g (c t) true ∧ LG g c (fun _ => false) t (-1) ≠ xor (c (t + 1)) (g (c t) false)

def FirstFailureG (g : Bool → Bool → Bool) (c : Nat → Bool) (l : Nat) : Prop :=
  FailedG g c l ∧ ∀ k, k < l → ¬ FailedG g c k

theorem LG_g30 (c : Nat → Bool) (s : Int → Bool) : ∀ t p, LG g30 c s t p = L c s t p
  | 0, p => by
    by_cases hp : p < 0
    · rw [L_zero hp]; simp [LG, hp]
    · simp [LG, L, hp]
  | t + 1, p => by
    by_cases hp : p < 0
    · rw [L_succ hp]
      simp only [LG, hp, ↓reduceIte]
      rw [LG_g30 c s t (p - 1), LG_g30 c s t p, LG_g30 c s t (p + 1)]
      rfl
    · simp [LG, L, hp]

/-- For rule 30 the generic check is `Rule30MarkedGaps.Failed`. -/
theorem failedG_g30_iff (c : Nat → Bool) (t : Nat) : FailedG g30 c t ↔ Failed c t := by
  unfold FailedG Failed
  rw [LG_g30]
  cases c t <;> cases c (t + 1) <;> simp [g30]

theorem firstFailureG_g30_iff (c : Nat → Bool) (l : Nat) :
    FirstFailureG g30 c l ↔ FirstFailure c l := by
  unfold FirstFailureG FirstFailure
  simp only [failedG_g30_iff]

/-- **Rule 90 is blind**: its center never hides the right input, so the check never fires. -/
theorem not_failedG_g90 (c : Nat → Bool) (t : Nat) : ¬ FailedG g90 c t := fun h => by
  have h1 := h.1
  simp [g90] at h1

/-- **Rule 150 is blind** as well. -/
theorem not_failedG_g150 (c : Nat → Bool) (t : Nat) : ¬ FailedG g150 c t := fun h => by
  have h1 := h.1
  cases hc : c t <;> simp [g150, hc] at h1

/-- **Rule 210 sees black ticks, but its singleton never fails**: after time `0` its center is
white, and at time `0` the white start already reads the forced value. -/
theorem not_failedG_run210 (s t : Nat) : ¬ FailedG g210 (fun u => run g210 (s + u) 0) t := by
  rintro ⟨hv, hne⟩
  by_cases h0 : s + t = 0
  · have hs : s = 0 := by omega
    have ht : t = 0 := by omega
    subst hs ht
    exact hne (by decide)
  · obtain ⟨n, hn⟩ : ∃ n, s + t = n + 1 := ⟨s + t - 1, by omega⟩
    have hc : run g210 (s + t) 0 = false := by rw [hn]; exact center210 n
    simp only [hc, g210] at hv
    cases hv

/-- **The B1 rules have no first failure on their singletons.** -/
theorem no_first_failure_b1 (s l : Nat) :
    ¬ FirstFailureG g90 (fun u => run g90 (s + u) 0) l ∧
      ¬ FirstFailureG g150 (fun u => run g150 (s + u) 0) l ∧
      ¬ FirstFailureG g210 (fun u => run g210 (s + u) 0) l :=
  ⟨fun h => not_failedG_g90 _ _ h.1, fun h => not_failedG_g150 _ _ h.1,
    fun h => not_failedG_run210 s l h.1⟩

/-- **The reduction is rule-generic**: for every `g`, unbounded first failures of the single-seed
evolution exclude an eventually periodic center. (Its hypothesis fails for rules 90, 150, 210.) -/
theorem not_eventuallyPeriodic_of_first_failuresG (g : Bool → Bool → Bool)
    (unbounded : ∀ B, ∃ s l, B < l ∧ FirstFailureG g (fun u => run g (s + u) 0) l) :
    ¬ EventuallyPeriodic (fun t => run g t 0) := by
  rintro ⟨T, P, hp, hper⟩
  have finite (n : Nat) : ∃ B, ∀ s, s < n → ∀ l,
      FirstFailureG g (fun u => run g (s + u) 0) l → l ≤ B := by
    induction n with
    | zero => exact ⟨0, by omega⟩
    | succ n ih =>
      obtain ⟨B, old⟩ := ih
      by_cases ex : ∃ j, FirstFailureG g (fun u => run g (n + u) 0) j
      · obtain ⟨j, fst⟩ := ex
        refine ⟨B + j, fun s hs l h => ?_⟩
        by_cases prev : s < n
        · have := old s prev l h; omega
        · have e : s = n := by omega
          subst s
          by_cases lt : j < l
          · exact (h.2 j lt fst.1).elim
          · omega
      · refine ⟨B, fun s hs l h => old s ?_ l h⟩
        apply Classical.byContradiction
        intro hn
        have e : s = n := by omega
        exact ex ⟨l, e ▸ h⟩
  obtain ⟨B, bound⟩ := finite (T + P)
  obtain ⟨s, l, large, first⟩ := unbounded B
  by_cases before : s < T
  · have := bound s (by omega) l first; omega
  let r := T + (s - T) % P
  have rem := Nat.mod_lt (s - T) hp
  have div := Nat.mod_add_div (s - T) P
  have same : (fun u => run g (s + u) 0) = (fun u => run g (r + u) 0) := by
    funext u
    have step := periodic_mul (f := fun u => run g u 0) hper ((s - T) / P) (r + u)
      (by dsimp [r]; omega)
    have e : s + u = r + u + (s - T) / P * P := by
      dsimp [r]; rw [Nat.mul_comm]; omega
    simpa only [e] using step
  rw [same] at first
  have := bound r (by dsimp [r]; omega) l first
  omega

/-- For rule 30 the generic reduction is `Rule30MarkedGaps.problem1_of_first_failures`. -/
theorem problem1_of_first_failures_generic
    (unbounded : ∀ B, ∃ s l, B < l ∧ FirstFailure (fun u => cell (s + u) 0) l) :
    Rule30Prize.Problem1 := by
  have h := not_eventuallyPeriodic_of_first_failuresG g30 fun B => by
    obtain ⟨s, l, hl, hf⟩ := unbounded B
    refine ⟨s, l, hl, (firstFailureG_g30_iff _ l).2 ?_⟩
    simpa only [run30_eq_cell] using hf
  intro hper
  apply h
  have e : (fun t => run g30 t 0) = Rule30Prize.center := funext fun t => run30_eq_cell t 0
  rw [e]
  exact hper

/-! ### The singleton: first failures against physical white gaps -/

theorem black_reading (t : Nat) (on : cell t 0 = true) : cell t (-1) = !(cell (t + 1) 0) := by
  have e := cell_left t 0
  rw [on, Bool.true_or] at e
  have e' : cell t (-1) = xor (cell (t + 1) 0) true := e
  rw [e']
  cases cell (t + 1) 0 <;> rfl

/-- Inside a white gap of width `g` at age `s`, the white restart reads the real column `-1`. -/
theorem restart_eq_of_white {s g : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false) {t : Nat} (ht : t < g) :
    L (fun u => cell (s + u) 0) (fun _ => false) t (-1) = cell (s + t) (-1) := by
  have eq := light_cone (c := fun u => cell (s + u) 0) (s := cell s) (s' := fun _ => false)
    (k := g - 1) (fun p lo neg => white p (by omega) neg) t (by omega) (-1) (by omega) (by decide)
  rw [← eq]
  exact cell_eq_L s t (-1) (by decide)

/-- **No failure inside the gap.** -/
theorem no_failure_before_gap {s g : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false) :
    ∀ t, t < g → ¬ Failed (fun u => cell (s + u) 0) t := by
  rintro t ht ⟨on, bad⟩
  apply bad
  rw [restart_eq_of_white white ht, black_reading (s + t) on, Nat.add_assoc]

/-- **Age `0` never fails**: the white restart from age `0` is the singleton itself. -/
theorem age_zero_never_fails (t : Nat) : ¬ Failed (fun u => cell (0 + u) 0) t :=
  no_failure_before_gap (s := 0) (g := t + 1) (fun q _ hq => by
    show decide (q = 0) = false
    exact decide_eq_false (by omega)) t (by omega)

/-- **At the end of a gap the check fires exactly on a black center.** -/
theorem failed_at_gap_iff {s g : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false)
    (black : cell s (-(g : Int) - 1) = true) :
    Failed (fun u => cell (s + u) 0) g ↔ cell (s + g) 0 = true :=
  ⟨fun h => h.1, fun on => (first_failure_of_mark ⟨white, black, on⟩).1⟩

theorem firstFailure_unique {c : Nat → Bool} {l m : Nat} (a : FirstFailure c l)
    (b : FirstFailure c m) : l = m := by
  rcases Nat.lt_trichotomy l m with h | h | h
  · exact (b.2 l h a.1).elim
  · exact h
  · exact (a.2 m h b.1).elim

/-- The first failure is never inside the gap. -/
theorem gap_le_first_failure {s g l : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false)
    (h : FirstFailure (fun u => cell (s + u) 0) l) : g ≤ l :=
  Nat.le_of_not_lt fun hl => no_failure_before_gap white l hl h.1

/-- **Unmarked gaps delay the first failure strictly past the gap.** -/
theorem gap_lt_first_failure {s g l : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false)
    (unmarked : cell (s + g) 0 = false) (h : FirstFailure (fun u => cell (s + u) 0) l) : g < l := by
  have hle := gap_le_first_failure white h
  rcases Nat.lt_or_ge g l with hlt | hge
  · exact hlt
  · have e : l = g := by omega
    subst e
    have on : cell (s + l) 0 = true := h.1.1
    rw [on] at unmarked
    cases unmarked

/-- **The first failure equals the gap exactly for a marked gap.** -/
theorem first_failure_eq_gap_iff {s g l : Nat}
    (white : ∀ q : Int, -(g : Int) ≤ q → q < 0 → cell s q = false)
    (black : cell s (-(g : Int) - 1) = true) (h : FirstFailure (fun u => cell (s + u) 0) l) :
    l = g ↔ Mark s g := by
  constructor
  · rintro rfl
    exact ⟨white, black, h.1.1⟩
  · intro hm
    exact firstFailure_unique h (first_failure_of_mark hm)

/-! ### Periodic drivers -/

/-- The white restart, packed: bit `k` of `orb c 0 t` is position `-(k + 1)`. -/
theorem packed_white (c : Nat → Bool) (t : Nat) (p : Int) (hp : p < 0) :
    L c (fun _ => false) t p = (orb c 0 t).testBit (-1 - p).toNat := by
  induction t generalizing p with
  | zero => simp [L_zero hp, orb]
  | succ t ih =>
    rw [L_succ hp, ih (p - 1) (by omega), orb_succ, testBit_L, ih p hp,
      show (-1 - (p - 1)).toNat = (-1 - p).toNat + 1 by omega]
    unfold rule
    by_cases eq : p = -1
    · subst p
      rw [show (-1 : Int) + 1 = 0 by decide, L_col0]
      simp [rn]
    · rw [ih (p + 1) (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, (-1 - p).toNat = k + 1 := ⟨(-1 - p).toNat - 1, by omega⟩
      rw [hk, show (-1 - (p + 1)).toNat = k by omega]
      rfl

/-- `Failed`, as a Boolean on the packed restart. -/
def failB (c : Nat → Bool) (t : Nat) : Bool := c t && ((orb c 0 t).testBit 0 == c (t + 1))

theorem failB_iff (c : Nat → Bool) (t : Nat) : failB c t = true ↔ Failed c t := by
  unfold failB Failed
  rw [packed_white c t (-1) (by decide)]
  change (c t && ((orb c 0 t).testBit 0 == c (t + 1))) = true ↔
    c t = true ∧ (orb c 0 t).testBit 0 ≠ !c (t + 1)
  cases c t <;> cases (orb c 0 t).testBit 0 <;> cases c (t + 1) <;> decide

/-- Run the packed restart from step `t` for `f` steps, looking for a failure. -/
def scan (c : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, t, X =>
    (c t && (X.testBit 0 == c (t + 1))) || scan c f (t + 1) (Rule30PeriodTwoLadder.L (c t) X)

theorem scan_sound (c : Nat → Bool) : ∀ f t, scan c f t (orb c 0 t) = true →
    ∃ u, t ≤ u ∧ u < t + f ∧ Failed c u
  | 0, t, h => by simp [scan] at h
  | f + 1, t, h => by
    simp only [scan, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨t, Nat.le_refl _, by omega, (failB_iff c t).1 h⟩
    · rw [← orb_succ] at h
      obtain ⟨u, h1, h2, h3⟩ := scan_sound c f (t + 1) h
      exact ⟨u, by omega, by omega, h3⟩

/-- Every nonzero word of each length `≤ Pmax`, repeated, fails within `fuel` steps. -/
def allPeriodicFail (Pmax fuel : Nat) : Bool :=
  (List.range Pmax).all fun i =>
    (List.range (2 ^ (i + 1))).all fun w =>
      w == 0 || scan (fun u => w.testBit (u % (i + 1))) fuel 0 0

theorem allPeriodicFail_12 : allPeriodicFail 12 33 = true := by decide +kernel

/-- **Periodic drivers fail.** For every period `P ≤ 12` and every nonzero word `w < 2 ^ P`, the
white restart driven by `w` repeated (bit `u mod P` at time `u`) fails, within 33 ticks. -/
theorem periodic_driver_fails {P w : Nat} (hP : 0 < P) (hP12 : P ≤ 12) (hw : w ≠ 0)
    (hw2 : w < 2 ^ P) : ∃ l, l < 33 ∧ FirstFailure (fun u => w.testBit (u % P)) l := by
  have h1 := List.all_eq_true.1 allPeriodicFail_12 (P - 1) (List.mem_range.2 (by omega))
  rw [show P - 1 + 1 = P by omega] at h1
  have h2 := List.all_eq_true.1 h1 w (List.mem_range.2 hw2)
  have h3 : scan (fun u => w.testBit (u % P)) 33 0 0 = true := by
    have hb : (w == 0) = false := by simpa using hw
    simpa [hb] using h2
  obtain ⟨u, -, hu, hf⟩ := scan_sound (fun u => w.testBit (u % P)) 33 0 h3
  obtain ⟨l, hl, hmin⟩ := exists_least_nat ⟨u, hf⟩
  have hlu : l ≤ u := Nat.le_of_not_lt fun h => hmin u h hf
  exact ⟨l, by omega, hl, hmin⟩

/-- The first `n` values of `f`, as the bits of a natural number. -/
def enc (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * enc (fun i => f (i + 1)) n + (f 0).toNat

theorem enc_lt (f : Nat → Bool) : ∀ n, enc f n < 2 ^ n
  | 0 => by simp [enc]
  | n + 1 => by
    have := enc_lt (fun i => f (i + 1)) n
    have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
    simp only [enc, Nat.pow_succ]
    omega

theorem testBit_enc (f : Nat → Bool) : ∀ n i, (enc f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [enc]
  | n + 1, 0 => by
    simp only [enc, Nat.testBit_zero]
    cases f 0 <;> simp <;> omega
  | n + 1, i + 1 => by
    rw [← Nat.testBit_div_two]
    have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
    have e : (2 * enc (fun i => f (i + 1)) n + (f 0).toNat) / 2 = enc (fun i => f (i + 1)) n := by
      omega
    simp only [enc, e, testBit_enc (fun i => f (i + 1)) n i]
    simp

/-- A center that is periodic from `r` is a repeated word. -/
theorem center_eq_word {r T P : Nat} (hP : 0 < P) (hr : T ≤ r)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) :
    (fun u => cell (r + u) 0) = fun u => (enc (fun i => cell (r + i) 0) P).testBit (u % P) := by
  funext u
  rw [testBit_enc, decide_eq_true (Nat.mod_lt u hP), Bool.true_and]
  have step := periodic_mul (f := fun t => cell t 0) per (u / P) (r + u % P) (by omega)
  have e : r + u % P + u / P * P = r + u := by
    have := Nat.mod_add_div u P
    rw [Nat.mul_comm] at this
    omega
  simp only [e] at step
  exact step

/-- **Periodic failures and wide gaps exclude a period.** If every nonzero word of length `P` makes
the white restart fail, and arbitrarily wide white intervals sit beside the center, then the
center is not eventually `P`-periodic. -/
theorem no_period_of_gaps {P : Nat} (hP : 0 < P)
    (fails : ∀ w, w ≠ 0 → w < 2 ^ P → ∃ l, FirstFailure (fun u => w.testBit (u % P)) l)
    (gaps : ∀ w : Nat, ∃ s ≥ w, ∀ q : Int, -(w : Int) ≤ q → q < 0 → cell s q = false)
    (T : Nat) : ¬ ∀ t, T ≤ t → cell (t + P) 0 = cell t 0 := by
  intro per
  obtain ⟨r, hTr, _, ok⟩ := accepting_phase_of_late_gaps hP per gaps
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

/-- **Wide gaps exclude every eventual period `P ≤ 12`.** -/
theorem no_small_period_of_gaps
    (gaps : ∀ w : Nat, ∃ s ≥ w, ∀ q : Int, -(w : Int) ≤ q → q < 0 → cell s q = false) :
    ¬ ∃ T P, 0 < P ∧ P ≤ 12 ∧ ∀ t, T ≤ t → cell (t + P) 0 = cell t 0 := by
  rintro ⟨T, P, hP, hP12, per⟩
  exact no_period_of_gaps hP (fun w hw hw2 => by
    obtain ⟨l, -, hl⟩ := periodic_driver_fails hP hP12 hw hw2
    exact ⟨l, hl⟩) gaps T per

/-- **Problem 1 from wide gaps and periodic failures.** -/
theorem problem1_of_gaps_and_periodic_failures
    (fails : ∀ P w, 0 < P → w ≠ 0 → w < 2 ^ P →
      ∃ l, FirstFailure (fun u => w.testBit (u % P)) l)
    (gaps : ∀ w : Nat, ∃ s ≥ w, ∀ q : Int, -(w : Int) ≤ q → q < 0 → cell s q = false) :
    Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, per⟩
  exact no_period_of_gaps hP (fun w => fails P w hP) gaps T per

/-! ### B2: the ether-wall witnesses -/

open Rule30Ether Rule30EtherWallWitness Rule30Coupled

/-- `FirstFailure`, as a Boolean on the packed restart. -/
def firstB (c : Nat → Bool) (l : Nat) : Bool :=
  failB c l && (List.range l).all fun k => !failB c k

theorem firstB_iff (c : Nat → Bool) (l : Nat) : firstB c l = true ↔ FirstFailure c l := by
  unfold firstB FirstFailure
  rw [Bool.and_eq_true, failB_iff, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk hf => ?_⟩
    have := h2 k (List.mem_range.2 hk)
    rw [(failB_iff c k).2 hf] at this
    cases this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ?_⟩
    cases e : failB c k
    · rfl
    · exact absurd ((failB_iff c k).1 e) (h2 k (List.mem_range.1 hk))

/-- The lasso words and their first-failure delays in rotations `0, 1, …`. -/
def lassoDelays : List (List Bool × List Nat) :=
  [([true, false], [0, 1]), ([false, false, true], [2, 1, 0]), ([false, true, true], [5, 4, 0]),
    ([false, false, false, true], [3, 2, 1, 0]), ([false, false, true, true], [6, 5, 4, 0]),
    ([false, true, true, true], [2, 1, 7, 0])]

theorem lassoDelays_ok : lassoDelays.all (fun e => (List.range e.1.length).all fun r =>
    firstB (fun u => e.1.getD ((r + u) % e.1.length) false) (e.2.getD r 0)) = true := by
  decide +kernel

/-- **Exact delays of the lasso words.** The white restart driven by `w` repeated from rotation
`r` first fails after the tabulated delay. -/
theorem lasso_delay {w : List Bool} {ds : List Nat} (he : (w, ds) ∈ lassoDelays) {r : Nat}
    (hr : r < w.length) :
    FirstFailure (fun u => w.getD ((r + u) % w.length) false) (ds.getD r 0) := by
  have h := List.all_eq_true.1 lassoDelays_ok (w, ds) he
  exact (firstB_iff _ _).1 (List.all_eq_true.1 h r (List.mem_range.2 hr))

/-- The words of the four ether-wall witnesses and their first-failure delays at ages `0, 1, 2, 3`
mod `4`. -/
def wallDelays : List (List Bool × List Nat) :=
  [(w1010, [0, 1, 0, 1]), (w0001, [3, 2, 1, 0]), (w0011, [6, 5, 4, 0]), (w0111, [2, 1, 7, 0])]

theorem wallDelays_ok : wallDelays.all (fun e => (List.range 4).all fun r =>
    firstB (fun u => wordAt e.1 (r + u)) (e.2.getD r 0)) = true := by decide +kernel

theorem wordAt_shift (w : List Bool) (s u : Nat) : wordAt w (s + u) = wordAt w (s % 4 + u) := by
  unfold wordAt
  rw [show (s + u) % 4 = (s % 4 + u) % 4 by omega]

/-- **The ether-wall witnesses fail at every age.** A configuration whose center is `wordAt w` for
one of the four witness words has, at every age `a`, its first failure at the tabulated delay. -/
theorem ether_wall_delay {w : List Bool} {ds : List Nat} (he : (w, ds) ∈ wallDelays)
    {y : Int → Bool} (center : ∀ t, Rule30Realization.evol y t 0 = wordAt w t) (a : Nat) :
    FirstFailure (fun u => Rule30Realization.evol y (a + u) 0) (ds.getD (a % 4) 0) := by
  have h := List.all_eq_true.1 wallDelays_ok (w, ds) he
  have h' := List.all_eq_true.1 h (a % 4) (List.mem_range.2 (Nat.mod_lt a (by decide)))
  have e : (fun u => Rule30Realization.evol y (a + u) 0) = fun u => wordAt w (a % 4 + u) := by
    funext u
    rw [center, wordAt_shift]
  rw [e]
  exact (firstB_iff _ _).1 h'

theorem ether_wall_delay_le {w : List Bool} {ds : List Nat} (he : (w, ds) ∈ wallDelays)
    {y : Int → Bool} (center : ∀ t, Rule30Realization.evol y t 0 = wordAt w t) (a l : Nat)
    (h : FirstFailure (fun u => Rule30Realization.evol y (a + u) 0) l) : l ≤ 7 := by
  rw [firstFailure_unique h (ether_wall_delay he center a)]
  have hb : ∀ e ∈ wallDelays, ∀ r, r < 4 → e.2.getD r 0 ≤ 7 := by decide
  exact hb (w, ds) he (a % 4) (Nat.mod_lt a (by decide))

/-- The four witness configurations of `Rule30EtherWallWitness`. -/
def wallY (w : List Bool) (j0 s k : Nat) (ws : List Bool) : Int → Bool :=
  glue (etherL j0 s) (wordAt w 0) (config j0 s k ws)

theorem wallY_center :
    (∀ t, Rule30Realization.evol (wallY w1010 3 1 6 wsA) t 0 = wordAt w1010 t) ∧
    (∀ t, Rule30Realization.evol (wallY w0001 5 0 4 ws0) t 0 = wordAt w0001 t) ∧
    (∀ t, Rule30Realization.evol (wallY w0011 0 0 2 ws0) t 0 = wordAt w0011 t) ∧
    (∀ t, Rule30Realization.evol (wallY w0111 2 2 7 ws2) t 0 = wordAt w0111 t) :=
  ⟨(ether_wall_config w1010 3 1 6 aligned_1010_3 (by decide) (by decide) wsA wsA_mem
      (by decide)).2.2,
    (ether_wall_config w0001 5 0 4 aligned_0001_5 (by decide) (by decide) ws0 ws0_mem
      (by decide)).2.2,
    (ether_wall_config w0011 0 0 2 aligned_0011_0 (by decide) (by decide) ws0 ws0_mem
      (by decide)).2.2,
    (ether_wall_config w0111 2 2 7 aligned_0111_2 (by decide) (by decide) ws2 ws2_mem
      (by decide)).2.2⟩

/-- **B2 test.** On the period-2 ether-wall witness every restart fails within one tick, and on
the three period-4 witnesses within `3`, `6` and `7` ticks. -/
theorem ether_wall_restarts (a : Nat) :
    (∃ l, l ≤ 1 ∧ FirstFailure (fun u => Rule30Realization.evol (wallY w1010 3 1 6 wsA) (a + u) 0) l) ∧
    (∃ l, l ≤ 3 ∧ FirstFailure (fun u => Rule30Realization.evol (wallY w0001 5 0 4 ws0) (a + u) 0) l) ∧
    (∃ l, l ≤ 6 ∧ FirstFailure (fun u => Rule30Realization.evol (wallY w0011 0 0 2 ws0) (a + u) 0) l) ∧
    (∃ l, l ≤ 7 ∧ FirstFailure (fun u => Rule30Realization.evol (wallY w0111 2 2 7 ws2) (a + u) 0) l) := by
  have hr := Nat.mod_lt a (by decide : 0 < 4)
  have bound : ∀ (ds : List Nat) (m : Nat), (∀ r, r < 4 → ds.getD r 0 ≤ m) →
      ds.getD (a % 4) 0 ≤ m := fun ds m h => h _ hr
  refine ⟨⟨_, bound [0, 1, 0, 1] 1 (by decide), ether_wall_delay (by decide) wallY_center.1 a⟩,
    ⟨_, bound [3, 2, 1, 0] 3 (by decide), ether_wall_delay (by decide) wallY_center.2.1 a⟩,
    ⟨_, bound [6, 5, 4, 0] 6 (by decide), ether_wall_delay (by decide) wallY_center.2.2.1 a⟩,
    ⟨_, bound [2, 1, 7, 0] 7 (by decide), ether_wall_delay (by decide) wallY_center.2.2.2 a⟩⟩

/-- Every ether row has a black cell among any seven consecutive positions. -/
theorem ether_black_within_seven (j φ : Nat) :
    ∃ k, 1 ≤ k ∧ k ≤ 7 ∧ ether (j + 6 * k) φ = true := by
  have h : ∀ j', j' < 7 → ∀ φ', φ' < 4 →
      (List.range 7).any (fun i => ether (j' + 6 * (i + 1)) φ') = true := by decide
  have h' := h (j % 7) (Nat.mod_lt _ (by decide)) (φ % 4) (Nat.mod_lt _ (by decide))
  obtain ⟨i, hi, hb⟩ := List.any_eq_true.1 h'
  refine ⟨i + 1, by omega, by have := List.mem_range.1 hi; omega, ?_⟩
  rw [← hb]
  exact ether_congr (by omega) (by omega)

/-- **No long white run beside the center on the B2 witnesses**: the left half is the ether, so
some cell among `-7, …, -1` is black at every time (`Mark`-type gaps there have length `≤ 6`). -/
theorem ether_wall_white_run (w : List Bool) (j0 s k : Nat) (hal : aligned w j0 s = true)
    (hk : (j0 + k) % 7 = 2) (hk1 : 1 ≤ k) (ws : List Bool) (hws : (s % 4, ws) ∈ wallStates)
    (hlen : ws.length = 13) (t : Nat) :
    ∃ q : Int, -7 ≤ q ∧ q < 0 ∧ Rule30Realization.evol (wallY w j0 s k ws) t q = true := by
  obtain ⟨m, hm1, hm7, hb⟩ := ether_black_within_seven j0 (t + s)
  refine ⟨-(m : Int), by omega, by omega, ?_⟩
  rw [wallY, ether_wall_config_left_ether_all_time w j0 s k hal hk hk1 ws hws hlen t _ (by omega)]
  rw [show (-(-(m : Int))).toNat = m by omega]
  exact hb

end Ruliology.CellularAutomata.Rule30MarkedGapsBarriers
