module

public import Ruliology.CellularAutomata.Rule30ControlledResponse
public import Ruliology.CellularAutomata.Rule30CheckerboardLock
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
# The language of two or more columns of rule 30 is not regular

Every sequence is the history of column `0` of some configuration of rule 30
(`Rule30Realization.realize`). Two adjacent columns are not free. *A New Kind of Science*,
p. 1087, counts the pairs of histories that occur and says that there "seems to be no simple
characterization, say in terms of paths through networks". This module proves that there is none
of that kind.

* `twoCol_not_regular`: the set `TwoCol` of finite histories `(x_0(t), x_1(t))`, `t < n`, of
  columns `0` and `1`, taken over all configurations `x` of the line, is recognized by no
  deterministic finite automaton (`Regular`).
* `cols_not_regular`: the same for the histories `Cols k` of `k` adjacent columns, every `k ≥ 2`.
* `cols_one_regular`: one column is regular, since every word occurs.

So the subshift of `k`-column histories is not sofic for `k ≥ 2`. Kůrka classifies cellular
automata by the languages of their column subshifts as bounded periodic, regular, or neither;
rule 30 is in the third class. All configurations of the line are allowed; nothing here concerns
the center column of the single cell. `Rule30EasternRealizability` finds what two columns must
satisfy for one or two further cells to their east to be updated (`two_columns`,
`no_finite_window_bound`); here every cell is updated.

A consequence: rule 30 does not have the shadowing (pseudo-orbit tracing) property. It is proved
from `separated` in `Rule30NonShadowing`. It also follows from a theorem that is not formalized:
for a surjective cellular automaton with that property the column subshifts are sofic (Kůrka
1997; Jalonen and Kari, AUTOMATA 2018, Proposition 5), and rule 30 is surjective.

**The words.** `wall T` is `T` steps of (column `0` black, column `1` white): a black wall with a
white column beside it. `separated`: for every `T` there are a word `u` and a bound `B` such that
`wall T ++ u` is a two-column history and `wall T' ++ u` is not, for every `T' ≥ B`. Hence the
walls have infinitely many different sets of continuations, which a finite automaton cannot have
(`not_regular_of_separated`, by `infinite_pigeonhole`).

**Why.** Column `0` drives the right half (`Rule30ControlledResponse.rightPart_next`), and a long
black wall forces the checkerboard beside it (`Rule30FiniteBlackRuns.black_shield`: `9 j` black
cells force `2 j` columns), so after a long wall every continuation of bounded length is one the
checkerboard `kb` allows (`wall_blocks`). It remains to find, after a wall of each length `T`, a
right half that does *not* respond as the checkerboard does. The right half used is that of
`base`, the checkerboard with the ten lock letters of `Rule30CheckerboardLock` at the columns
`4, …, 13`:

* `lock_lags`: **a locked finite perturbation of the checkerboard falls behind light speed
  without bound.** For every `C` some cell `i < t - C` differs from the checkerboard at some time
  `t`. Otherwise the differences would stay in a window of fixed width that moves at light speed;
  two even times would show the same window (`Rule30Jen.pigeonhole`), unique pasts
  (`Rule30CheckerboardLock.pre_unique`) would make the perturbation a copy of its own past moved
  by `d` cells, and the lock says that this past is moved by `4 d` cells (`lock_run`).
* `half_observed`: so the light-speed ray that leaves the wall at time `T` meets a difference: an
  observation of `Rule30ControlledResponse.sameResponse_iff_diagonal` fails.
* `half_not_sameResponse`, `half_distinguished`: so `half T`, the right half of `base` after `T`
  steps beside the black wall, is not response-equivalent to the checkerboard, for any `T`: some
  driver `c` and time `m` give a different cell beside the wall.

That every finite perturbation of the checkerboard enters the lock is not proved here or in
`Rule30CheckerboardLock`; the proof needs one locked perturbation only. No entropy is computed,
and nothing is said about languages above the regular ones (context-free, for instance).

Found and proved with Claude (Anthropic), December 2026, for Trevor Cappallo.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30TwoColumnNotRegular

open Rule30Jen (rule)
open Rule30Realization (evol column_realizable_unique)
open Rule30CheckerboardLock
open Rule30ControlledResponse

/-! ### Rule 30 on the line: adding times, translating, and the two clean sides -/

theorem evol_add (x : Int → Bool) (s : Nat) : ∀ (t : Nat) (i : Int),
    evol x (s + t) i = evol (evol x s) t i
  | 0, _ => rfl
  | t + 1, i => by
    show rule (evol x (s + t) (i - 1)) (evol x (s + t) i) (evol x (s + t) (i + 1)) =
      rule (evol (evol x s) t (i - 1)) (evol (evol x s) t i) (evol (evol x s) t (i + 1))
    rw [evol_add x s t, evol_add x s t, evol_add x s t]

theorem evol_add' (x : Int → Bool) (s t : Nat) : evol (evol x s) t = evol x (s + t) :=
  funext fun i => (evol_add x s t i).symm

/-- Translation: `shift c x i = x (i + c)`. -/
def shift (c : Int) (x : Int → Bool) : Int → Bool := fun i => x (i + c)

theorem evol_shift (c : Int) (x : Int → Bool) : ∀ (t : Nat) (i : Int),
    evol (shift c x) t i = evol x t (i + c)
  | 0, _ => rfl
  | t + 1, i => by
    show rule (evol (shift c x) t (i - 1)) (evol (shift c x) t i) (evol (shift c x) t (i + 1)) =
      rule (evol x t (i + c - 1)) (evol x t (i + c)) (evol x t (i + c + 1))
    rw [evol_shift c x t, evol_shift c x t, evol_shift c x t,
      show i - 1 + c = i + c - 1 by omega, show i + 1 + c = i + c + 1 by omega]

theorem cb_add_even (i P : Int) (hP : P % 2 = 0) : cb (i + P) = cb i := by
  unfold cb
  have h : (i + P) % 2 = i % 2 := by omega
  rw [h]

theorem cb_one : cb 1 = true := by unfold cb; exact decide_eq_true (by omega)

/-- Right of the perturbation the checkerboard survives, losing one cell per step. -/
theorem evol_clean_right (x : Int → Bool) (B : Int) (h : ∀ i, B < i → x i = cb i) :
    ∀ (t : Nat) (i : Int), B + t < i → evol x t i = cb i
  | 0, i, hi => h i (by omega)
  | t + 1, i, hi => by
    show rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) = cb i
    rw [evol_clean_right x B h t (i - 1) (by omega), evol_clean_right x B h t i (by omega),
      evol_clean_right x B h t (i + 1) (by omega), cb_fixed]

/-- Left of an even column the checkerboard survives for ever: its last cell is black, and a
black cell does not see its right neighbor. -/
theorem evol_clean_left (x : Int → Bool) (L : Int) (hL : L % 2 = 0) (h : ∀ i, i < L → x i = cb i) :
    ∀ (t : Nat) (i : Int), i < L → evol x t i = cb i
  | 0, i, hi => h i hi
  | t + 1, i, hi => by
    show rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) = cb i
    rw [evol_clean_left x L hL h t (i - 1) (by omega), evol_clean_left x L hL h t i hi]
    by_cases h1 : i + 1 < L
    · rw [evol_clean_left x L hL h t (i + 1) h1, cb_fixed]
    · have hc : cb i = true := by unfold cb; exact decide_eq_true (by omega)
      rw [cb_sub_one, hc]
      rfl

/-- Rule 30 is one-to-one on configurations that are the checkerboard far to the right. -/
theorem evol_inj (u v : Int → Bool) (B : Int) (hu : ∀ i, B < i → u i = cb i) :
    ∀ t : Nat, evol u t = evol v t → u = v
  | 0, h => h
  | t + 1, h => by
    have hp : PreAll (evol u t) (evol u (t + 1)) := preAll_evol u t
    have hp' : PreAll (evol v t) (evol u (t + 1)) := by rw [h]; exact preAll_evol v t
    exact evol_inj u v B hu t (pre_unique (evol u t) (evol v t) (evol u (t + 1)) (B + (t + 1 : Nat))
      hp hp' (fun i hi => evol_clean_right u B hu (t + 1) i hi))

/-! ### A locked perturbation falls behind light speed -/

/-- The lock moves with the configuration, for even translations. -/
theorem lock_shift (y : Int → Bool) (L P : Int) (hP : P % 2 = 0) (h : Lock y L) :
    Lock (shift (-P) y) (L + P) := by
  obtain ⟨a, hL, hclean, hword⟩ := h
  refine ⟨a, by omega, fun i hi => ?_, fun k hk => ?_⟩
  · show y (i + -P) = cb i
    rw [hclean (i + -P) (by omega), cb_add_even i (-P) (by omega)]
  · show y (L + P + k + -P) = xor (cb (L + P + k)) (letter a k)
    rw [show L + P + (k : Int) + -P = L + k by omega, hword k hk,
      show L + P + (k : Int) = L + k + P by omega, cb_add_even _ P hP]

/-- **A locked finite perturbation of the checkerboard falls behind light speed without bound.**
If `x` is locked at `L` and is the checkerboard right of `R`, then for every `C` some cell
`i < t - C` differs from the checkerboard at some time `t`. -/
theorem lock_lags (x : Int → Bool) (L R : Int) (hlock : Lock x L)
    (hR : ∀ i, R < i → x i = cb i) (C : Nat) :
    ∃ (t : Nat) (i : Int), i + C < t ∧ evol x t i ≠ cb i := by
  refine Classical.byContradiction fun hne => ?_
  have hclean : ∀ (t : Nat) (i : Int), i + C < t → evol x t i = cb i := fun t i hi =>
    Classical.byContradiction fun h => hne ⟨t, i, hi, h⟩
  -- at the even time `2 m` all differences lie in the window `2 m - C, …, 2 m + R`
  obtain ⟨w, hw⟩ : ∃ w : Nat, w = (R + C + 1).toNat := ⟨_, rfl⟩
  obtain ⟨m, n, hmn, -, heq⟩ := Rule30Jen.pigeonhole w
    (fun m => (List.range w).map fun k : Nat => evol x (2 * m) (((2 * m : Nat) : Int) - C + k))
    (fun m => by simp)
  have hwin : ∀ k : Nat, k < w → evol x (2 * m) (((2 * m : Nat) : Int) - C + k) =
      evol x (2 * n) (((2 * n : Nat) : Int) - C + k) := fun k hk =>
    List.map_inj_left.mp heq k (List.mem_range.mpr hk)
  obtain ⟨d, hd⟩ : ∃ d : Nat, 2 * n = 2 * m + d := ⟨2 * n - 2 * m, by omega⟩
  -- so the row at time `2 n` is the row at time `2 m` moved `d` cells to the right
  have hshift : ∀ i : Int, evol x (2 * n) (i + d) = evol x (2 * m) i := by
    intro i
    by_cases h1 : i + C < ((2 * m : Nat) : Int)
    · rw [hclean (2 * m) i h1, hclean (2 * n) (i + d) (by omega), cb_add_even i d (by omega)]
    · by_cases h2 : R + ((2 * m : Nat) : Int) < i
      · rw [evol_clean_right x R hR (2 * m) i h2,
          evol_clean_right x R hR (2 * n) (i + d) (by omega), cb_add_even i d (by omega)]
      · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = i - (((2 * m : Nat) : Int) - C) :=
          ⟨(i - (((2 * m : Nat) : Int) - C)).toNat, by omega⟩
        have e1 : ((2 * m : Nat) : Int) - C + k = i := by omega
        have e2 : ((2 * n : Nat) : Int) - C + k = i + d := by omega
        exact (congrArg (evol x (2 * n)) e2).symm.trans
          ((hwin k (by omega)).symm.trans (congrArg (evol x (2 * m)) e1))
  -- by unique pasts, the row at time `d` is the start moved `d` cells to the right
  have e1 : evol (evol x d) (2 * m) = evol (shift (-(d : Int)) x) (2 * m) := by
    funext i
    rw [← evol_add x d (2 * m) i, evol_shift, show d + 2 * m = 2 * n by omega]
    have h := hshift (i + -(d : Int))
    rw [show i + -(d : Int) + d = i by omega] at h
    exact h
  have e2 : evol x d = shift (-(d : Int)) x :=
    evol_inj (evol x d) (shift (-(d : Int)) x) (R + d)
      (fun i hi => evol_clean_right x R hR d i hi) (2 * m) e1
  -- but the lock puts the front of the start `4 d` cells to the left, not `d`
  have hl : Lock (evol x d) (L + d) := by
    rw [e2]; exact lock_shift x L d (by omega) hlock
  have hfront := (lock_front (lock_run x d (L + d) hl)).2
  have hc := (lock_front hlock).1 (L + d - 4 * d) (by omega)
  exact absurd (hc.symm.trans hfront) (by cases cb (L + (d : Int) - 4 * d) <;> decide)

/-! ### The right half beside a black wall, and its light-speed diagonal -/

/-- The part of a configuration from column `c` on, as a right-half state. -/
def slice (x : Int → Bool) (c : Int) : State := fun j => x ((j : Int) + c)

/-- The triangular update of `Rule30ControlledResponse` reads a light-speed diagonal. -/
theorem iterate_slice (x : Int → Bool) (c : Int) : ∀ k j : Nat,
    iterate (slice x c) k j = evol x k ((j : Int) + k + c)
  | 0, j => by
    show x ((j : Int) + c) = x ((j : Int) + ((0 : Nat) : Int) + c)
    rw [show (j : Int) + ((0 : Nat) : Int) + c = (j : Int) + c by omega]
  | k + 1, j => by
    show xor (iterate (slice x c) k j)
        (iterate (slice x c) k (j + 1) || iterate (slice x c) k (j + 2)) =
      rule (evol x k ((j : Int) + ((k + 1 : Nat) : Int) + c - 1))
        (evol x k ((j : Int) + ((k + 1 : Nat) : Int) + c))
        (evol x k ((j : Int) + ((k + 1 : Nat) : Int) + c + 1))
    rw [iterate_slice x c k j, iterate_slice x c k (j + 1), iterate_slice x c k (j + 2),
      show (j : Int) + (k : Int) + c = (j : Int) + ((k + 1 : Nat) : Int) + c - 1 by omega,
      show ((j + 1 : Nat) : Int) + (k : Int) + c = (j : Int) + ((k + 1 : Nat) : Int) + c by omega,
      show ((j + 2 : Nat) : Int) + (k : Int) + c =
        (j : Int) + ((k + 1 : Nat) : Int) + c + 1 by omega]
    rfl

/-- The checkerboard as a right half that starts at an even column: white, black, white, … -/
def kb : State := slice cb 2

/-- The lock configuration: the checkerboard with the lock letters `1101101001` at `4, …, 13`. -/
def base (i : Int) : Bool :=
  if 4 ≤ i ∧ i < 14 then xor (cb i) (letter false (i - 4).toNat) else cb i

theorem base_lock : Lock base 4 := by
  refine ⟨false, by omega, fun i hi => ?_, fun k hk => ?_⟩
  · unfold base
    rw [ite_eq_right (by omega)]
  · unfold base
    rw [ite_eq_left (by omega), show ((4 : Int) + k - 4).toNat = k by omega]

theorem base_right (i : Int) (hi : 13 < i) : base i = cb i := by
  unfold base
  rw [ite_eq_right (by omega)]

/-- Columns `≤ 3` of the lock configuration are the checkerboard at all times. -/
theorem base_clean (t : Nat) (i : Int) (hi : i < 4) : evol base t i = cb i :=
  evol_clean_left base 4 (by omega) (lock_front base_lock).1 t i hi

/-- The right half of the lock configuration after `T` steps: its columns `2, 3, …`. Column `1`
is black and column `2` white at all times (`base_clean`). -/
def half (T : Nat) : State := slice (evol base T) 2

/-- **The ray that leaves the wall at time `T` meets a difference.** Some observation of
`sameResponse_iff_diagonal` tells `half T` from the checkerboard. -/
theorem half_observed (T : Nat) : ∃ k, ¬ ObserveEq (iterate (half T) k) (iterate kb k) := by
  refine Classical.byContradiction fun hne => ?_
  have hobs : ∀ k, ObserveEq (iterate (half T) k) (iterate kb k) := fun k =>
    Classical.byContradiction fun h => hne ⟨k, h⟩
  have hit : ∀ k j : Nat, iterate (half T) k j = evol base (T + k) ((j : Int) + k + 2) :=
    fun k j => by
      show iterate (slice (evol base T) 2) k j = _
      rw [iterate_slice]
      exact (evol_add base T k _).symm
  have hkb : ∀ k j : Nat, iterate kb k j = cb ((j : Int) + k + 2) := fun k j => by
    show iterate (slice cb 2) k j = _
    rw [iterate_slice, evol_cb]
  -- the ray cell is clean, and at even `k` so is the cell after it
  have h1 : ∀ k : Nat, evol base (T + k) ((k : Int) + 2) = cb ((k : Int) + 2) := fun k => by
    have h := (hobs k).1
    rw [hit, hkb, show ((0 : Nat) : Int) + (k : Int) + 2 = (k : Int) + 2 by omega] at h
    exact h
  have h2 : ∀ k : Nat, k % 2 = 0 →
      evol base (T + k) ((k : Int) + 3) = cb ((k : Int) + 3) := fun k hk => by
    have h := (hobs k).2
    rw [hit, hit, hkb, hkb, show ((0 : Nat) : Int) + (k : Int) + 2 = (k : Int) + 2 by omega,
      show ((1 : Nat) : Int) + (k : Int) + 2 = (k : Int) + 3 by omega, h1 k] at h
    have hc : cb ((k : Int) + 2) = false := by unfold cb; exact decide_eq_false (by omega)
    rw [hc] at h
    simpa using h
  -- so everything up to the ray is clean
  have inv : ∀ k : Nat, ∀ i : Int, i ≤ (k : Int) + 2 → evol base (T + k) i = cb i := by
    intro k
    induction k with
    | zero => exact fun i hi => base_clean T i (by omega)
    | succ k ih =>
      intro i hi
      by_cases hlt : i ≤ (k : Int) + 1
      · show rule (evol base (T + k) (i - 1)) (evol base (T + k) i) (evol base (T + k) (i + 1)) =
          cb i
        rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega), cb_fixed]
      · by_cases heq : i = (k : Int) + 2
        · show rule (evol base (T + k) (i - 1)) (evol base (T + k) i)
              (evol base (T + k) (i + 1)) = cb i
          rw [ih (i - 1) (by omega), ih i (by omega)]
          by_cases hk : k % 2 = 0
          · have h3 := h2 k hk
            rw [show (k : Int) + 3 = i + 1 by omega] at h3
            rw [h3, cb_fixed]
          · have hc : cb i = true := by unfold cb; exact decide_eq_true (by omega)
            rw [cb_sub_one, hc]
            rfl
        · have h3 := h1 (k + 1)
          rw [show ((k + 1 : Nat) : Int) + 2 = i by omega] at h3
          exact h3
  -- which a locked perturbation does not allow
  obtain ⟨t, i, hi, hdef⟩ := lock_lags base 4 13 base_lock base_right T
  have hi4 : 4 ≤ i := Classical.byContradiction fun h => hdef (base_clean t i (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
  exact hdef (inv k i (by omega))

/-- Beside a black wall the right half of the lock configuration never responds as the
checkerboard does. -/
theorem half_not_sameResponse (T : Nat) : ¬ SameResponse (half T) kb := fun h => by
  obtain ⟨k, hk⟩ := half_observed T
  exact hk ((sameResponse_iff_diagonal _ _).mp h k)

/-- A driver `c` and a time `m` at which `half T` and the checkerboard show different cells. -/
theorem half_distinguished (T : Nat) :
    ∃ (c : Nat → Bool) (m : Nat), run c (half T) m 0 ≠ run c kb m 0 := by
  refine Classical.byContradiction fun hne => half_not_sameResponse T fun n => ?_
  exact (responseEq_iff_runs n _ _).mpr fun c t _ =>
    Classical.byContradiction fun h => hne ⟨c, t, h⟩

/-! ### The driven right half: finite dependence -/

theorem run_congr (c c' : Nat → Bool) (x : State) :
    ∀ t, (∀ s, s < t → c s = c' s) → run c x t = run c' x t
  | 0, _ => rfl
  | t + 1, h => by
    show step (c t) (run c x t) = step (c' t) (run c' x t)
    rw [run_congr c c' x t (fun s hs => h s (by omega)), h t (by omega)]

theorem run_add (c : Nat → Bool) (x : State) (T : Nat) : ∀ t,
    run c x (T + t) = run (fun j => c (T + j)) (run c x T) t
  | 0 => rfl
  | t + 1 => by
    show step (c (T + t)) (run c x (T + t)) =
      step (c (T + t)) (run (fun j => c (T + j)) (run c x T) t)
    rw [run_add c x T t]

/-- Cell `k` at time `t` sees the cells `≤ k + t` of the start. -/
theorem run_prefix (c : Nat → Bool) (x y : State) (N : Nat) (h : ∀ k, k ≤ N → x k = y k) :
    ∀ t k, k + t ≤ N → run c x t k = run c y t k
  | 0, k, hk => h k (by omega)
  | t + 1, 0, hk => by
    show xor (c t) (run c x t 0 || run c x t 1) = xor (c t) (run c y t 0 || run c y t 1)
    rw [run_prefix c x y N h t 0 (by omega), run_prefix c x y N h t 1 (by omega)]
  | t + 1, k + 1, hk => by
    show xor (run c x t k) (run c x t (k + 1) || run c x t (k + 2)) =
      xor (run c y t k) (run c y t (k + 1) || run c y t (k + 2))
    rw [run_prefix c x y N h t k (by omega), run_prefix c x y N h t (k + 1) (by omega),
      run_prefix c x y N h t (k + 2) (by omega)]

/-- The right half of a configuration is the right half of its start, driven by column `0`. -/
theorem rightPart_run (x : Int → Bool) : ∀ t,
    rightPart (evol x t) = run (fun s => evol x s 0) (rightPart x) t
  | 0 => rfl
  | t + 1 => by
    show rightPart (evol x (t + 1)) = step (evol x t 0) (run (fun s => evol x s 0) (rightPart x) t)
    rw [rightPart_next, rightPart_run x t]

theorem col_one (x : Int → Bool) (t : Nat) : evol x t 1 = rightPart (evol x t) 0 :=
  congrArg (evol x t) (by omega : (1 : Int) = ((0 : Nat) : Int) + 1)

/-- Beside the black wall the right half of the lock configuration is `half T`. -/
theorem half_zero_run (T : Nat) : run (fun _ => true) (half 0) T = half T := by
  have h := rightPart_run (shift 1 base) T
  have hd : (fun s => evol (shift 1 base) s 0) = fun _ => true := funext fun s => by
    rw [evol_shift, show (0 : Int) + 1 = 1 by omega, base_clean s 1 (by omega)]
    exact cb_one
  have hr : rightPart (shift 1 base) = half 0 := funext fun k => by
    show base ((k : Int) + 1 + 1) = base ((k : Int) + 2)
    rw [show (k : Int) + 1 + 1 = (k : Int) + 2 by omega]
  have hl : rightPart (evol (shift 1 base) T) = half T := funext fun k => by
    show evol (shift 1 base) T ((k : Int) + 1) = evol base T ((k : Int) + 2)
    rw [evol_shift, show (k : Int) + 1 + 1 = (k : Int) + 2 by omega]
  rw [hd, hr, hl] at h
  exact h.symm

/-! ### The two-column language -/

/-- The finite histories of columns `0` and `1`: `w` is in `TwoCol` when some configuration `x`
of the line has `(x_0(t), x_1(t)) = w[t]` for every `t < w.length`. -/
def TwoCol (w : List (Bool × Bool)) : Prop :=
  ∃ x : Int → Bool, ∀ (t : Nat) (h : t < w.length), w[t] = (evol x t 0, evol x t 1)

/-- `T` steps of a black column `0` with a white column `1` beside it. -/
def wall (T : Nat) : List (Bool × Bool) := List.replicate T (true, false)

/-- `n` steps of the driver `c` in column `0`, with the cells the right half `y` shows beside
it. -/
def probe (c : Nat → Bool) (y : State) (n : Nat) : List (Bool × Bool) :=
  (List.range n).map fun t => (c t, run c y t 0)

/-- The driver of `wall T ++ probe c y n`. -/
def drive (T : Nat) (c : Nat → Bool) (j : Nat) : Bool := if j < T then true else c (j - T)

theorem drive_lt (T : Nat) (c : Nat → Bool) (j : Nat) (h : j < T) : drive T c j = true := by
  unfold drive
  rw [ite_eq_left h]

theorem drive_add (T : Nat) (c : Nat → Bool) (j : Nat) : drive T c (T + j) = c j := by
  unfold drive
  rw [ite_eq_right (by omega), show T + j - T = j by omega]

theorem length_word (T : Nat) (c : Nat → Bool) (y : State) (n : Nat) :
    (wall T ++ probe c y n).length = T + n := by
  simp [wall, probe]

theorem word_left (T : Nat) (u : List (Bool × Bool)) (t : Nat) (ht : t < T)
    (h : t < (wall T ++ u).length) : (wall T ++ u)[t] = (true, false) := by
  rw [List.getElem_append_left (by simpa [wall] using ht)]
  simp [wall]

theorem word_right (T : Nat) (c : Nat → Bool) (y : State) (n s : Nat)
    (h : T + s < (wall T ++ probe c y n).length) :
    (wall T ++ probe c y n)[T + s] = (c s, run c y s 0) := by
  rw [List.getElem_append_right (by simp [wall])]
  simp [wall, probe]

/-- The cell beside the wall is white. -/
theorem half_head (t : Nat) : half t 0 = false := by
  show evol base t (((0 : Nat) : Int) + 2) = false
  rw [base_clean t _ (by omega)]
  unfold cb
  exact decide_eq_false (by omega)

/-- The configuration that shows the lock beside a wall of length `T` and then the driver `c`:
column `0` is `drive T c`, the right half is `half t` up to time `T`, and from then on it is
`half T` driven by `c`. -/
theorem wall_realized (T : Nat) (c : Nat → Bool) : ∃ x : Int → Bool,
    (∀ t, evol x t 0 = drive T c t) ∧
    (∀ t, t ≤ T → rightPart (evol x t) = half t) ∧
    (∀ s, rightPart (evol x (T + s)) = run c (half T) s) := by
  obtain ⟨x, hxR, hx0, -⟩ := column_realizable_unique (shift 1 base) (drive T c)
  have hr : rightPart x = half 0 := funext fun k => by
    show x ((k : Int) + 1) = base ((k : Int) + 2)
    rw [hxR _ (by omega)]
    show base ((k : Int) + 1 + 1) = base ((k : Int) + 2)
    rw [show (k : Int) + 1 + 1 = (k : Int) + 2 by omega]
  have hright : ∀ t, rightPart (evol x t) = run (drive T c) (half 0) t := fun t => by
    rw [rightPart_run x t, hr]
    exact run_congr _ _ _ t (fun s _ => hx0 s)
  have hwall : ∀ t, t ≤ T → run (drive T c) (half 0) t = half t := fun t ht => by
    rw [run_congr (drive T c) (fun _ => true) (half 0) t (fun s hs => drive_lt T c s (by omega)),
      half_zero_run]
  refine ⟨x, hx0, fun t ht => (hright t).trans (hwall t ht), fun s => ?_⟩
  rw [hright (T + s), run_add, hwall T (Nat.le_refl T)]
  exact run_congr _ _ _ s (fun j _ => drive_add T c j)

/-- After the wall of length `T`, every probe of `half T` is a two-column history: the lock
configuration with a suitable left half shows it. -/
theorem wall_passes (T : Nat) (c : Nat → Bool) (n : Nat) :
    TwoCol (wall T ++ probe c (half T) n) := by
  obtain ⟨x, hx0, hwall, hprobe⟩ := wall_realized T c
  refine ⟨x, fun t ht => ?_⟩
  by_cases hT : t < T
  · have e0 : evol x t 0 = true := by rw [hx0 t]; exact drive_lt T c t hT
    have e1 : evol x t 1 = false := by
      rw [col_one, hwall t (by omega)]
      exact half_head t
    rw [word_left T _ t hT ht, e0, e1]
  · obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
    have e0 : evol x (T + s) 0 = c s := by rw [hx0 (T + s)]; exact drive_add T c s
    have e1 : evol x (T + s) 1 = run c (half T) s 0 := by rw [col_one, hprobe s]
    rw [word_right T c (half T) n s ht, e0, e1]

/-- After a wall of length at least `9 (m + 1)` the right half starts with `m + 1` cells of the
checkerboard, whatever it was, so no probe of length `m + 1` that the checkerboard does not allow
is a two-column history. -/
theorem wall_blocks (c : Nat → Bool) (y : State) (m : Nat) (hy : run c y m 0 ≠ run c kb m 0)
    (T : Nat) (hT : 9 * (m + 1) ≤ T) : ¬ TwoCol (wall T ++ probe c y (m + 1)) := by
  rintro ⟨x, hx⟩
  obtain ⟨t0, rfl⟩ : ∃ t0, T = t0 + 9 * (m + 1) := ⟨T - 9 * (m + 1), by omega⟩
  have hlen := length_word (t0 + 9 * (m + 1)) c y (m + 1)
  have hcol0 : ∀ t, t < t0 + 9 * (m + 1) → evol x t 0 = true := fun t ht => by
    have h := hx t (by rw [hlen]; omega)
    rw [word_left (t0 + 9 * (m + 1)) _ t ht _] at h
    exact (congrArg Prod.fst h).symm
  have hprobe : ∀ s, s < m + 1 → evol x (t0 + 9 * (m + 1) + s) 0 = c s ∧
      evol x (t0 + 9 * (m + 1) + s) 1 = run c y s 0 := fun s hs => by
    have h := hx (t0 + 9 * (m + 1) + s) (by rw [hlen]; omega)
    rw [word_right (t0 + 9 * (m + 1)) c y (m + 1) s _] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  -- the shield: `m + 1` cells of the checkerboard beside the wall
  have hsh := Rule30FiniteBlackRuns.black_shield x 0 (m + 1) t0
    (fun s hs => hcol0 (t0 + s) (by omega))
  have hpre : ∀ k : Nat, k ≤ m → rightPart (evol x (t0 + 9 * (m + 1))) k = kb k := by
    intro k hk
    have h := hsh (k / 2 + 1) (by omega) (by omega)
    show evol x (t0 + 9 * (m + 1)) ((k : Int) + 1) = cb ((k : Int) + 2)
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · rw [show (k : Int) + 1 = 0 + 2 * ((k / 2 + 1 : Nat) : Int) - 1 by omega, h.1]
      unfold cb
      exact (decide_eq_false (by omega)).symm
    · rw [show (k : Int) + 1 = 0 + 2 * ((k / 2 + 1 : Nat) : Int) by omega, h.2]
      unfold cb
      exact (decide_eq_true (by omega)).symm
  -- so the cell beside the wall at time `m` of the probe is the checkerboard's
  have hrun : rightPart (evol x (t0 + 9 * (m + 1) + m)) =
      run c (rightPart (evol x (t0 + 9 * (m + 1)))) m := by
    rw [← evol_add' x (t0 + 9 * (m + 1)) m, rightPart_run (evol x (t0 + 9 * (m + 1))) m]
    exact run_congr _ _ _ m (fun s hs =>
      (evol_add x (t0 + 9 * (m + 1)) s 0).symm.trans (hprobe s (by omega)).1)
  have h1 : evol x (t0 + 9 * (m + 1) + m) 1 = run c kb m 0 := by
    rw [col_one, hrun]
    exact run_prefix c _ kb m hpre m 0 (by omega)
  exact hy ((hprobe m (by omega)).2.symm.trans h1)

/-- **Walls are separated.** For every `T` some word continues the wall of length `T` and no
wall of length `B` or more. -/
theorem separated (T : Nat) : ∃ (u : List (Bool × Bool)) (B : Nat),
    TwoCol (wall T ++ u) ∧ ∀ T', B ≤ T' → ¬ TwoCol (wall T' ++ u) := by
  obtain ⟨c, m, h⟩ := half_distinguished T
  exact ⟨probe c (half T) (m + 1), 9 * (m + 1), wall_passes T c (m + 1),
    fun T' hT' => wall_blocks c (half T) m h T' hT'⟩

/-! ### No finite automaton -/

/-- `L` is recognized by a deterministic finite automaton: states `Fin n`, transitions `δ`,
start `q0`, accepting states `acc`. -/
def Regular {α : Type} (L : List α → Prop) : Prop :=
  ∃ (n : Nat) (δ : Fin n → α → Fin n) (q0 : Fin n) (acc : Fin n → Bool),
    ∀ w, L w ↔ acc (w.foldl δ q0) = true

/-- A sequence with values below `n` takes some value infinitely often. -/
theorem infinite_pigeonhole : ∀ (n : Nat) (f : Nat → Nat), (∀ T, f T < n) →
    ∃ v, ∀ B, ∃ T, B ≤ T ∧ f T = v
  | 0, f, h => absurd (h 0) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    by_cases hn : ∀ B, ∃ T, B ≤ T ∧ f T = n
    · exact ⟨n, hn⟩
    · have hB : ∃ B0, ∀ T, B0 ≤ T → f T ≠ n :=
        Classical.byContradiction fun hc => hn fun B =>
          Classical.byContradiction fun h' => hc ⟨B, fun T hT hf => h' ⟨T, hT, hf⟩⟩
      obtain ⟨B0, hB0⟩ := hB
      obtain ⟨v, hv⟩ := infinite_pigeonhole n (fun T => f (T + B0)) (fun T => by
        have h1 := h (T + B0)
        have h2 := hB0 (T + B0) (by omega)
        omega)
      exact ⟨v, fun B => by
        obtain ⟨T, hT, hf⟩ := hv B
        exact ⟨T + B0, by omega, hf⟩⟩

/-- The half of the Myhill–Nerode theorem that is used. If every prefix `p T` has a continuation
that is in `L` after it and not after `p T'` for all large `T'`, no finite automaton recognizes
`L`: two of the prefixes `p T` would lead to the same state. -/
theorem not_regular_of_separated {α : Type} (L : List α → Prop) (p : Nat → List α)
    (h : ∀ T, ∃ (u : List α) (B : Nat), L (p T ++ u) ∧ ∀ T', B ≤ T' → ¬ L (p T' ++ u)) :
    ¬ Regular L := by
  rintro ⟨n, δ, q0, acc, hrec⟩
  obtain ⟨v, hv⟩ := infinite_pigeonhole n (fun T => ((p T).foldl δ q0).val)
    (fun T => ((p T).foldl δ q0).isLt)
  obtain ⟨T1, -, h1⟩ := hv 0
  obtain ⟨u, B, hin, hout⟩ := h T1
  obtain ⟨T2, hT2, h2⟩ := hv B
  have hq : (p T2).foldl δ q0 = (p T1).foldl δ q0 := Fin.ext (h2.trans h1.symm)
  refine hout T2 hT2 ((hrec _).mpr ?_)
  rw [List.foldl_append, hq, ← List.foldl_append]
  exact (hrec _).mp hin

/-- **The two-column language of rule 30 is not regular.** No deterministic finite automaton
recognizes the finite histories of two adjacent columns. -/
theorem twoCol_not_regular : ¬ Regular TwoCol :=
  not_regular_of_separated TwoCol wall separated

/-! ### Every width -/

/-- The finite histories of the `k` columns `0, …, k - 1`: `w` is in `Cols k` when some
configuration `x` of the line has `x_j(t) = w[t] j` for every `t < w.length` and `j < k`. -/
def Cols (k : Nat) (w : List (Fin k → Bool)) : Prop :=
  ∃ x : Int → Bool, ∀ (t : Nat) (h : t < w.length), w[t] = fun j => evol x t (j.val : Int)

/-- One column is regular: every word is a history of column `0`. -/
theorem cols_one_regular : Regular (Cols 1) := by
  refine ⟨1, fun q _ => q, 0, fun _ => true, fun w => ⟨fun _ => rfl, fun _ => ?_⟩⟩
  obtain ⟨x, -, hx, -⟩ := column_realizable_unique (fun _ => false)
    (fun t => w.getD t (fun _ => false) ⟨0, Nat.zero_lt_one⟩)
  refine ⟨x, fun t ht => funext fun j => ?_⟩
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by omega
  show w[t] ⟨0, hj⟩ = evol x t ((0 : Nat) : Int)
  rw [show ((0 : Nat) : Int) = 0 by omega, hx t]
  show w[t] ⟨0, hj⟩ = w.getD t (fun _ => false) ⟨0, hj⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  rfl

/-- `n` steps of `k` columns: the driver `d` in column `0` and the right half `f t` in the
columns after it. -/
def hist (k : Nat) (d : Nat → Bool) (f : Nat → State) (n : Nat) : List (Fin k → Bool) :=
  (List.range n).map fun t j => if j.val = 0 then d t else f t (j.val - 1)

theorem hist_left (k : Nat) (d : Nat → Bool) (f : Nat → State) (T : Nat)
    (u : List (Fin k → Bool)) (t : Nat) (ht : t < T) (h : t < (hist k d f T ++ u).length) :
    (hist k d f T ++ u)[t] = fun j => if j.val = 0 then d t else f t (j.val - 1) := by
  rw [List.getElem_append_left (by simpa [hist] using ht)]
  simp [hist]

theorem hist_right (k : Nat) (d : Nat → Bool) (f : Nat → State) (T : Nat) (d' : Nat → Bool)
    (f' : Nat → State) (n s : Nat) (h : T + s < (hist k d f T ++ hist k d' f' n).length) :
    (hist k d f T ++ hist k d' f' n)[T + s] =
      fun j => if j.val = 0 then d' s else f' s (j.val - 1) := by
  rw [List.getElem_append_right (by simp [hist])]
  simp [hist]

/-- `T` steps of the lock configuration beside the black wall, `k` columns wide: column `0`
black, and `half t` in the columns after it. Its first two columns are `wall T`. -/
abbrev colWall (k T : Nat) : List (Fin k → Bool) := hist k (fun _ => true) half T

/-- The walls of width `k ≥ 2` are separated: the continuation is the probe of `separated`, `k`
columns wide. A history that passed a long wall would pass it in its first two columns. -/
theorem cols_separated (k : Nat) (hk : 2 ≤ k) (T : Nat) : ∃ (u : List (Fin k → Bool)) (B : Nat),
    Cols k (colWall k T ++ u) ∧ ∀ T', B ≤ T' → ¬ Cols k (colWall k T' ++ u) := by
  obtain ⟨c, m, h⟩ := half_distinguished T
  refine ⟨hist k c (run c (half T)) (m + 1), 9 * (m + 1), ?_, fun T' hT' hC => ?_⟩
  · obtain ⟨x, hx0, hwall, hprobe⟩ := wall_realized T c
    have hcell : ∀ (s : Nat) (j : Fin k), j.val ≠ 0 →
        evol x s (j.val : Int) = rightPart (evol x s) (j.val - 1) := fun s j hj =>
      congrArg (evol x s) (by omega : (j.val : Int) = ((j.val - 1 : Nat) : Int) + 1)
    refine ⟨x, fun t ht => ?_⟩
    by_cases hT : t < T
    · rw [hist_left k _ _ T _ t hT ht]
      funext j
      show (if j.val = 0 then true else half t (j.val - 1)) = evol x t (j.val : Int)
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj, show (j.val : Int) = 0 by omega, hx0 t]
        exact (drive_lt T c t hT).symm
      · rw [ite_eq_right hj, hcell t j hj, hwall t (by omega)]
    · obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
      rw [hist_right k _ _ T c _ (m + 1) s ht]
      funext j
      show (if j.val = 0 then c s else run c (half T) s (j.val - 1)) =
        evol x (T + s) (j.val : Int)
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj, show (j.val : Int) = 0 by omega, hx0 (T + s)]
        exact (drive_add T c s).symm
      · rw [ite_eq_right hj, hcell (T + s) j hj, hprobe s]
  · refine wall_blocks c (half T) m h T' hT' ?_
    obtain ⟨x, hx⟩ := hC
    have hlen : (colWall k T' ++ hist k c (run c (half T)) (m + 1)).length = T' + (m + 1) := by
      simp [hist]
    refine ⟨x, fun t ht => ?_⟩
    have ht' : t < T' + (m + 1) := by rw [← length_word T' c (half T) (m + 1)]; exact ht
    have hxt := hx t (by rw [hlen]; exact ht')
    by_cases hT : t < T'
    · rw [hist_left k _ _ T' _ t hT _] at hxt
      have h0 : (if (0 : Nat) = 0 then true else half t (0 - 1)) = evol x t ((0 : Nat) : Int) :=
        congrFun hxt ⟨0, by omega⟩
      have h1 : (if (1 : Nat) = 0 then true else half t 0) = evol x t ((1 : Nat) : Int) :=
        congrFun hxt ⟨1, by omega⟩
      rw [ite_eq_left (by omega), show ((0 : Nat) : Int) = 0 by omega] at h0
      rw [ite_eq_right (by omega), show ((1 : Nat) : Int) = 1 by omega, half_head t] at h1
      rw [word_left T' _ t hT ht, ← h0, ← h1]
    · obtain ⟨s, rfl⟩ : ∃ s, t = T' + s := ⟨t - T', by omega⟩
      rw [hist_right k _ _ T' c _ (m + 1) s _] at hxt
      have h0 : (if (0 : Nat) = 0 then c s else run c (half T) s (0 - 1)) =
          evol x (T' + s) ((0 : Nat) : Int) := congrFun hxt ⟨0, by omega⟩
      have h1 : (if (1 : Nat) = 0 then c s else run c (half T) s 0) =
          evol x (T' + s) ((1 : Nat) : Int) := congrFun hxt ⟨1, by omega⟩
      rw [ite_eq_left (by omega), show ((0 : Nat) : Int) = 0 by omega] at h0
      rw [ite_eq_right (by omega), show ((1 : Nat) : Int) = 1 by omega] at h1
      rw [word_right T' c (half T) (m + 1) s ht, ← h0, ← h1]

/-- **For every `k ≥ 2` the language of `k` adjacent columns of rule 30 is not regular.** -/
theorem cols_not_regular (k : Nat) (hk : 2 ≤ k) : ¬ Regular (Cols k) :=
  not_regular_of_separated (Cols k) (colWall k) (cols_separated k hk)

end Rule30TwoColumnNotRegular
end Ruliology.CellularAutomata
