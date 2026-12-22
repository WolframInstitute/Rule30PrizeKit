module

public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
public import Ruliology.CellularAutomata.Rule30EasternRuns
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
# White-cut 2-adic valuations and the eight-tick checkerboard latch

Divisibility `2^n ∣ 3 * leftInt s + 1` characterizes an `n`-bit alternating
checkerboard prefix immediately west of the Rule 30 center at age `s`.
Each tick consumes at most one bit of this valuation (`dvd_after_steps`) and
forces `n` consecutive black cells at column `-1` (`west_black_of_dvd`).

- From any starting center color, the catalog's nine-black shield turns
  `2^(n+9) ∣ 3 * leftInt s + 1` into `n` consecutive white center cells
  starting at `s + 9` (`white_block_of_dvd`).
- From a white starting center (`center s = false`), a finite certificate
  allowing an arbitrary fifth eastern bit at every step latches one tick
  earlier: `2^8 ∣ 3 * leftInt s + 1` already forces the white-centered latch
  `center (s + 8) = false ∧ cell (s + 8) 1 = true` (`activates_at_eight`),
  which persists through the entire valuation interval `8 ≤ j ≤ r`
  (`white_through_valuation_exit`).
- Consequently, cofinal unbounded 2-adic valuations at white cuts imply
  `Rule30Prize.Problem1` (`problem1_of_cofinal_white_valuations`).

Partial result only; Problem 1 remains open.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30WhiteCutValuation

set_option autoImplicit false

open Rule30Jen (cell rule)
open Rule30Realization (seed)
open Rule30Prize (center Problem1)
open Rule30DrivenLeftComplexity (leftInt G testBit_leftInt singleton_leftInt_step
  testBit_G_zero testBit_G_succ)

/-- The low bits of the two stationary checkerboard phases are characterized
by divisibility of `3 * L + 1` and `3 * L + 2`, respectively. -/
theorem checkerboard_bits_iff_dvd (n L : Nat) (phase : Bool) :
    (2 ^ n ∣ 3 * L + (if phase then 1 else 2)) ↔
      ∀ i < n, L.testBit i = xor phase (decide (i % 2 = 1)) := by
  induction n generalizing L phase with
  | zero => simp
  | succ n ih =>
    have low : (2 ∣ 3 * L + (if phase then 1 else 2)) ↔ L.testBit 0 = phase := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.testBit_zero]
      cases phase <;> simp <;> omega
    have source (h : L.testBit 0 = phase) :
        3 * L + (if phase then 1 else 2) = 2 * (3 * (L / 2) + (if !phase then 1 else 2)) := by
      rw [Nat.testBit_zero] at h
      cases phase <;> simp at h ⊢ <;> omega
    have tail (i : Nat) :
        xor (!phase) (decide (i % 2 = 1)) =
          xor phase (decide ((i + 1) % 2 = 1)) := by
      have flip : ((i + 1) % 2 = 1) ↔ ¬ (i % 2 = 1) := by omega
      simp only [flip, decide_not]
      cases phase <;> cases decide (i % 2 = 1) <;> rfl
    constructor
    · intro hd i hi
      have h := low.mp (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ n + 1 by omega)) hd)
      cases i with
      | zero => simpa using h
      | succ i =>
        rw [source h, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2,
          Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
        rw [Nat.testBit_succ, ← tail]
        exact (ih (L / 2) (!phase)).mp hd i (by omega)
    · intro bits
      have h : L.testBit 0 = phase := by simpa using bits 0 (by omega)
      rw [source h, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2,
        Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      apply (ih (L / 2) (!phase)).mpr
      intro i hi
      rw [tail, ← Nat.testBit_succ]
      exact bits (i + 1) (by omega)

private theorem step_alternating {s n : Nat}
    (h : ∀ i < n + 1, (leftInt s).testBit i = !decide (i % 2 = 1)) :
    ∀ i < n, (leftInt (s + 1)).testBit i = !decide (i % 2 = 1) := by
  intro i hi
  have black : cell s (-1) = true := by
    have := h 0 (by omega)
    rw [testBit_leftInt] at this
    exact this
  have noInjection : (center s && center (s + 1)) = false := by
    cases hc : center s
    · rfl
    · have hnext : center (s + 1) = rule (cell s (-1)) (center s) (cell s 1) := rfl
      rw [hnext, black, hc]
      rfl
  rw [singleton_leftInt_step, noInjection, ite_eq_right (by decide), Nat.xor_zero]
  cases i with
  | zero => rw [testBit_G_zero, h 0 (by omega), h 1 (by omega)]; rfl
  | succ i =>
    have fixed : ((i + 2) % 2 = 1) ↔ (i % 2 = 1) := by omega
    have flip : ((i + 1) % 2 = 1) ↔ ¬ (i % 2 = 1) := by omega
    rw [testBit_G_succ, h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega)]
    simp only [fixed, flip, decide_not]
    cases decide (i % 2 = 1) <;> rfl

/-- Every tick of a checkerboard western prefix consumes at most one known bit
of the prefix. This is the lower-bound transport for valuations. -/
theorem dvd_after_steps {s n j : Nat} (h : 2 ^ (n + j) ∣ 3 * leftInt s + 1) :
    2 ^ n ∣ 3 * leftInt (s + j) + 1 := by
  induction j generalizing n with
  | zero => simpa using h
  | succ j ih =>
    have before := ih (n := n + 1) (by rwa [show n + 1 + j = n + (j + 1) by omega])
    have bits : ∀ i < n + 1, (leftInt (s + j)).testBit i = !decide (i % 2 = 1) := by
      intro i hi
      have b := (checkerboard_bits_iff_dvd (n + 1) (leftInt (s + j)) true).mp before i hi
      simpa [Bool.true_xor] using b
    apply (checkerboard_bits_iff_dvd n (leftInt (s + (j + 1))) true).mpr
    rw [show s + (j + 1) = s + j + 1 by omega]
    intro i hi
    simpa [Bool.true_xor] using step_alternating bits i hi

/-- A lower bound on the 2-adic valuation gives a consecutive black run at site `-1`. -/
theorem west_black_of_dvd {s n : Nat} (h : 2 ^ n ∣ 3 * leftInt s + 1) :
    ∀ j < n, cell (s + j) (-1) = true := by
  intro j hj
  have hstep : 2 ^ (n - j) ∣ 3 * leftInt (s + j) + 1 :=
    dvd_after_steps (n := n - j) (j := j) (by rwa [show n - j + j = n by omega])
  have b := (checkerboard_bits_iff_dvd (n - j) (leftInt (s + j)) true).mp hstep 0 (by omega)
  rw [testBit_leftInt] at b
  simpa using b

/-- The catalog's nine-black shield turns a west black block of length `n + 9`
into a center white block of length `n`, regardless of the starting center color. -/
theorem white_block_of_dvd {s n : Nat} (h : 2 ^ (n + 9) ∣ 3 * leftInt s + 1) :
    ∀ j < n, center (s + 9 + j) = false := by
  have west := west_black_of_dvd h
  have shield := Rule30FiniteBlackRuns.nine_black seed s (-1) (fun j hj => by
    rw [Rule30Realization.evol_seed]
    exact west j (by omega))
  have start : center (s + 9) = false ∧ cell (s + 9) 1 = true := by
    simpa [center, Rule30Realization.evol_seed] using shield
  have persist : ∀ j < n, center (s + 9 + j) = false ∧ cell (s + 9 + j) 1 = true := by
    intro j
    induction j with
    | zero => simpa using fun _ : 0 < n => start
    | succ j ih =>
      intro hj
      obtain ⟨mid, right⟩ := ih (by omega)
      have left : cell (s + 9 + j) (-1) = true := by
        simpa [Nat.add_assoc] using west (9 + j) (by omega)
      rw [show s + 9 + (j + 1) = s + 9 + j + 1 by omega]
      change rule (cell (s + 9 + j) (-1)) (center (s + 9 + j)) (cell (s + 9 + j) 1) = false ∧
        rule (center (s + 9 + j)) (cell (s + 9 + j) 1) (cell (s + 9 + j) 2) = true
      rw [left, mid, right]
      cases cell (s + 9 + j) 2 <;> exact ⟨rfl, rfl⟩
  exact fun j hj => (persist j hj).1

/-- Four-cell eastern window tracked by the eight-tick white-start latch check. -/
structure East where
  first : Bool
  second : Bool
  third : Bool
  fourth : Bool

def East.step (x : East) (c extra : Bool) : East :=
  ⟨rule c x.first x.second, rule x.first x.second x.third,
    rule x.second x.third x.fourth, rule x.third x.fourth extra⟩

def good (j : Nat) (x : East) : Bool := decide (j % 2 = 1) || !x.first

def possible : Nat → Nat → East → Bool
  | 0, j, x => good j x
  | n + 1, j, x =>
      let c := decide (j % 2 = 1)
      good j x && (possible n (j + 1) (x.step c false) ||
        possible n (j + 1) (x.step c true))

/-- The finite check excludes every alternating continuation of eight ticks
that stays uncaptured at all its white phases, for any fifth eastern bit. -/
theorem finite_capture : ∀ a b c d : Bool, possible 8 0 ⟨a, b, c, d⟩ = false := by decide

private def eastAt (t : Nat) : East := ⟨cell t 1, cell t 2, cell t 3, cell t 4⟩

private theorem east_step (t : Nat) :
    eastAt (t + 1) = (eastAt t).step (center t) (cell t 5) := rfl

private theorem center_step (t : Nat) :
    center (t + 1) = rule (cell t (-1)) (center t) (cell t 1) := rfl

private def Captured (t : Nat) : Prop := center t = false ∧ cell t 1 = true

private theorem follows_possible (t j n : Nat)
    (driver : ∀ k < n, center (t + k) = decide ((j + k) % 2 = 1))
    (safe : ∀ k ≤ n, good (j + k) (eastAt (t + k)) = true) :
    possible n j (eastAt t) = true := by
  induction n generalizing t j with
  | zero => simpa [possible] using safe 0 (Nat.le_refl 0)
  | succ n ih =>
    have drive1 : center t = decide (j % 2 = 1) := by simpa using driver 0 (by omega)
    have step := east_step t
    rw [drive1] at step
    have later := ih (t + 1) (j + 1)
      (fun k hk => by
        simpa only [show t + 1 + k = t + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega]
          using driver (k + 1) (by omega))
      (fun k hk => by
        simpa only [show t + 1 + k = t + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega]
          using safe (k + 1) (by omega))
    rw [step] at later
    have early : good j (eastAt t) = true := by simpa using safe 0 (by omega)
    rw [possible, early, Bool.true_and]
    cases extra : cell t 5
    · simp [extra] at later
      simp [later]
    · simp [extra] at later
      simp [later]

private theorem capture_persists {t : Nat} (head : cell t (-1) = true) :
    Captured t → Captured (t + 1) := by
  rintro ⟨white, east⟩
  have eastNext : cell (t + 1) 1 = rule (center t) (cell t 1) (cell t 2) := rfl
  change center (t + 1) = false ∧ cell (t + 1) 1 = true
  rw [center_step, eastNext, head, white, east]
  cases cell t 2 <;> exact ⟨rfl, rfl⟩

private theorem latch_at_end {s n : Nat} (white : center s = false)
    (west : ∀ j < n, cell (s + j) (-1) = true) (size : 8 ≤ n) :
    Captured (s + 8) := by
  apply Classical.byContradiction
  intro absent
  have never (j : Nat) (hj : j ≤ 8) : ¬ Captured (s + j) := by
    intro got
    have stay (k : Nat) (fit : j + k ≤ 8) : Captured (s + (j + k)) := by
      induction k with
      | zero => simpa using got
      | succ k ih =>
        rw [show s + (j + (k + 1)) = s + (j + k) + 1 by omega]
        exact capture_persists (west (j + k) (by omega)) (ih (by omega))
    apply absent
    have last := stay (8 - j) (by omega)
    rwa [show j + (8 - j) = 8 by omega] at last
  have alt (j : Nat) (fit : j ≤ 8) : center (s + j) = decide (j % 2 = 1) := by
    induction j with
    | zero => simpa using white
    | succ j ih =>
      have h := ih (by omega)
      have next : center (s + j + 1) = !(center (s + j)) := by
        rw [center_step, west j (by omega)]
        cases c : center (s + j)
        · have e : cell (s + j) 1 = false := by
            cases d : cell (s + j) 1
            · rfl
            · exact False.elim (never j (by omega) ⟨c, d⟩)
          rw [e]
          rfl
        · rfl
      rw [show s + (j + 1) = s + j + 1 by omega, next, h]
      simp only [show (j + 1) % 2 = 1 ↔ ¬ (j % 2 = 1) by omega, decide_not]
  have guards (j : Nat) (hj : j ≤ 8) : good (0 + j) (eastAt (s + j)) = true := by
    by_cases odd : j % 2 = 1
    · simp [good, odd]
    · have c : center (s + j) = false := by simpa [odd] using alt j hj
      have e : cell (s + j) 1 = false := by
        cases b : cell (s + j) 1
        · rfl
        · exact False.elim (never j hj ⟨c, b⟩)
      simp [good, eastAt, e]
  have path := follows_possible s 0 8 (fun j hj => by simpa using alt j (by omega)) guards
  unfold eastAt at path
  rw [finite_capture] at path
  contradiction

/-- At offset eight the singleton is in the white-centered latch if the
western valuation is at least eight and the starting center is white. -/
theorem activates_at_eight {s : Nat} (white : center s = false)
    (valuation : 2 ^ 8 ∣ 3 * leftInt s + 1) :
    center (s + 8) = false ∧ cell (s + 8) 1 = true :=
  latch_at_end white (west_black_of_dvd valuation) (Nat.le_refl 8)

/-- The latch persists through the entire certified interval, including the
exit age `s + r` at which its west input is no longer needed. -/
theorem white_through_valuation_exit {s r : Nat} (white : center s = false) (size : 8 ≤ r)
    (valuation : 2 ^ r ∣ 3 * leftInt s + 1) :
    ∀ j, 8 ≤ j → j ≤ r → center (s + j) = false ∧ cell (s + j) 1 = true := by
  have west := west_black_of_dvd valuation
  intro j lo hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
  induction k with
  | zero => exact latch_at_end white west size
  | succ k ih =>
    rw [show s + (8 + (k + 1)) = s + (8 + k) + 1 by omega]
    exact capture_persists (west (8 + k) (by omega)) (ih (by omega) (by omega))

/-- Remaining 2-adic valuation at latch activation `s + 8`. -/
theorem remaining_valuation {s r : Nat} (size : 8 ≤ r)
    (valuation : 2 ^ r ∣ 3 * leftInt s + 1) :
    2 ^ (r - 8) ∣ 3 * leftInt (s + 8) + 1 :=
  dvd_after_steps (n := r - 8) (j := 8) (by rwa [show r - 8 + 8 = r by omega])

/-- Divisibility form of cofinal unbounded 2-adic valuations at white cuts. -/
def CofinalWhiteValuations : Prop :=
  ∀ n T : Nat, ∃ s ≥ T, center s = false ∧ 2 ^ n ∣ 3 * leftInt s + 1

/-- Cofinal unbounded valuations at white cuts force arbitrarily long white center runs. -/
theorem white_runs_of_cofinal_white_valuations (h : CofinalWhiteValuations) :
    ∀ n T : Nat, ∃ s ≥ T, ∀ j < n, center (s + j) = false := by
  intro n T
  obtain ⟨s, hs, white, hd⟩ := h (n + 8) T
  refine ⟨s + 8, by omega, fun j hj => ?_⟩
  rw [Nat.add_assoc]
  exact (white_through_valuation_exit white (by omega) hd (8 + j) (by omega) (by omega)).1

/-- Cofinal unbounded 2-adic valuations at white cuts imply Problem 1. -/
theorem problem1_of_cofinal_white_valuations (h : CofinalWhiteValuations) : Problem1 :=
  Rule30EasternRuns.not_periodic_of_runs
    (fun n => by
      obtain ⟨s, _, hs⟩ := white_runs_of_cofinal_white_valuations h n 0
      exact ⟨s, false, hs⟩)
    (Rule30Prize.no_column_eventually_constant 0)

end Ruliology.CellularAutomata.Rule30WhiteCutValuation
