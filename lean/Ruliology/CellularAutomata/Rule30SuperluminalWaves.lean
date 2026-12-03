module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30RingOrbits
public import Ruliology.CellularAutomata.Rule30MovingWaves

/-!
# Rule 30: waves faster than light, and the staircase

Say that `x` recurs with step `k` and shift `d` if `F^k x = σ^d x`: after `k` steps of rule 30 the
configuration is back, moved `d` cells to the left (`Recurs`, the same predicate as
`Rule30Equivalents.PeriodicPoints.Recurs`), a pattern travelling at velocity `-d/k`. The kit covers
the velocities in `[-1, 1)` (`Rule30Equivalents.PeriodicPoints`: at most `4^k` such configurations,
all spatially periodic) and rightward light speed `d = -k` (`Rule30RingOrbits`,
`Rule30MovingWaves`). This module covers the velocities faster than light, `|d| > k`.

* **The staircase** (`recurs_one_iff_staircase`, `staircase_ring`). `F x = σ^(n-1) x` exactly when
  `x (i + n) = x i xor (x (i + 1) || x (i + 2))` for every `i`: the staircase recurrence of width
  `n`. Started from `n` black cells, the staircase sequence comes back to them
  (`staircase_returns`), so its period word is a ring on which one step of rule 30 is the rotation
  by `n - 1` cells (Trevor Cappallo's 1-periodic staircase). Every other starting window gives
  such a ring too.
* **Faster than light to the left: exactly `2^(k+d)`** (`window_bijective`). For `d > k`, each
  window of `k + d` cells is shown at `0` by exactly one configuration with `F^k x = σ^d x`. The
  cell `x (i + d)` equals `F^k(x)_i`, a function of the cells to its left (`eq_right_of_window`),
  and rule 30 is left-permutive, so the cell `x (i - k)` is a function of the cells to its right
  (`eq_left_permutive`). The construction (`exists_wave`) runs this shift register forwards from
  the window; the register's step is injective (`step_injective`), so it returns to its start
  (`states_periodic`). A window that repeats is a period (`period_of_window_repeat`), so the
  windows of one period are all different. For `k = 1` the `2^n` configurations (`n = d + 1`) are
  the staircase configurations of width `n` (`staircase_bijective`).
* **Faster than light to the right: at most `2^(k-d)`** (`window_injective`). For `d < -k`, the cell
  `x (i + d) = F^k(x)_i` is a function of the cells to its right (`eq_left_right_superluminal`), so
  `k - d` adjacent cells determine the configuration. No permutivity is needed. Rule 30 is not
  right-permutive, and the actual numbers are much smaller: 3, 6, 3, 15, 31, 35, 85, 61 for
  `k = 1` and `d = -2, …, -9` (computed, not proved here).
* **No gliders except at rightward light speed** (`spatially_periodic`,
  `rightward_light_speed_aperiodic`). For every `k` and every `d ≠ -k`, a configuration with
  `F^k x = σ^d x` is spatially periodic, with period `(2^W)!` for `W = wsize k d` (`periodic_add`).
  The case `1 - k ≤ d ≤ k` is `Rule30Equivalents.PeriodicPoints.recurs_add_factorial`, proved again
  here in core Lean by the same window argument (`eq_left`). At `d = -k` periodicity fails:
  `Rule30MovingWaves` has a configuration with `F^12 x = σ^(-12) x` and no spatial period.

Nothing here concerns the single-seed centre column. These are the configurations of rule 30 that
are periodic in space and time, sorted by velocity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SuperluminalWaves

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30LightCone (evol_window evol_flip_leftmost)

/-- `F^k x = σ^d x`: after `k` steps of rule 30, `x` is back, moved `d` cells to the left. The same
predicate as `Rule30Equivalents.PeriodicPoints.Recurs`. -/
def Recurs (k : Nat) (d : Int) (x : Int → Bool) : Prop := ∀ i, evol x k i = x (i + d)

/-- `x` repeats every `p` cells for some `p > 0`. -/
def SpatiallyPeriodic (x : Int → Bool) : Prop := ∃ p : Nat, 0 < p ∧ ∀ i, x (i + p) = x i

/-! ### Shifts -/

theorem evol_shift (x : Int → Bool) (e : Int) (t : Nat) (i : Int) :
    evol (fun q => x (q + e)) t i = evol x t (i + e) :=
  (Rule30ZeroBoundaryBarriers.evol_shift_all (x := fun q => x (q + e)) (x' := x) (d := e)
    (fun _ => rfl) t i).symm

/-- A shift of a recurring configuration recurs in the same way. -/
theorem Recurs.shift {k : Nat} {d : Int} {x : Int → Bool} (hx : Recurs k d x) (e : Int) :
    Recurs k d fun q => x (q + e) := fun i => by
  rw [evol_shift, hx, show i + e + d = i + d + e by omega]

/-- A configuration with period `p` has the same evolution after a shift by a multiple of `p`. -/
theorem evol_periodic {x : Int → Bool} {p : Nat} (hp : ∀ i, x (i + p) = x i) (c : Nat)
    (t : Nat) (i : Int) : evol x t (i + c * p) = evol x t i := by
  have hx : (fun q => x (q + ((c * p : Nat) : Int))) = x := by
    funext q
    induction c generalizing q with
    | zero => simp
    | succ c ih =>
      rw [show q + (((c + 1) * p : Nat) : Int) = (q + p) + ((c * p : Nat) : Int) by
        rw [Nat.add_mul, Nat.one_mul]; push_cast; omega, ih, hp]
  have := evol_shift x ((c * p : Nat) : Int) t i
  rw [hx] at this
  rw [this]
  push_cast
  rfl

theorem periodic_add_mul {x : Int → Bool} {p : Nat} (hp : ∀ i, x (i + p) = x i) :
    ∀ (c : Nat) (i : Int), x (i + c * p) = x i
  | 0, i => by simp
  | c + 1, i => by
    rw [show i + ((c + 1 : Nat) : Int) * p = (i + c * p) + p by
        push_cast; rw [Int.add_mul, Int.one_mul, Int.add_assoc], hp, periodic_add_mul hp c i]

/-! ### The staircase -/

theorem evol_one (x : Int → Bool) (i : Int) :
    evol x 1 i = xor (x (i - 1)) (x i || x (i + 1)) := rfl

/-- **The staircase recurrence is one step of rule 30 moving `d` cells left.** `F x = σ^d x` iff
`x (i + (d + 1)) = x i xor (x (i + 1) || x (i + 2))` for every `i`. -/
theorem recurs_one_iff_staircase (d : Int) (x : Int → Bool) :
    Recurs 1 d x ↔ ∀ i, x (i + (d + 1)) = xor (x i) (x (i + 1) || x (i + 2)) := by
  constructor
  · intro h i
    have e := h (i + 1)
    rw [evol_one, show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega,
      show i + 1 + d = i + (d + 1) by omega] at e
    exact e.symm
  · intro h i
    have e := h (i - 1)
    rw [show i - 1 + (d + 1) = i + d by omega, show i - 1 + 1 = i by omega,
      show i - 1 + 2 = i + 1 by omega] at e
    rw [evol_one]
    exact e.symm

/-- In the light-speed frame of `Rule30RingOrbits`, the staircase of width `n` says that one step
of `Phi` is the shift by `n`. -/
theorem phi_eq_shift_iff (n : Int) (x : Int → Bool) :
    (Rule30RingOrbits.Phi x = fun i => x (i + n)) ↔ Recurs 1 (n - 1) x := by
  rw [recurs_one_iff_staircase, show n - 1 + 1 = n by omega]
  constructor
  · intro h i
    exact (congrFun h i).symm
  · intro h
    funext i
    exact (h i).symm

/-! ### Determination by a window -/

/-- **Left-permutivity determines a recurring configuration to the left.** For `d ≥ 1 - k`, two
configurations with `F^k z = σ^d z` that agree on a window of `W ≥ max (2k) (k + d)` cells agree
left of its right end: the cell `i` is the one value that makes `F^k(x)_{i+k} = x_{i+k+d}`. -/
theorem eq_left_permutive {k : Nat} {d : Int} (hd : 1 - (k : Int) ≤ d) {x y : Int → Bool}
    (hx : Recurs k d x) (hy : Recurs k d y) {j W : Int} (hW1 : 2 * (k : Int) ≤ W)
    (hW2 : (k : Int) + d ≤ W) (h : ∀ i, j ≤ i → i < j + W → x i = y i) :
    ∀ i, i < j + W → x i = y i := by
  have key : ∀ n : Nat, ∀ i, j - n ≤ i → i < j + W → x i = y i := by
    intro n
    induction n with
    | zero => intro i h1 h2; exact h i (by omega) h2
    | succ n ih =>
      intro i h1 h2
      by_cases hi : j - n ≤ i
      · exact ih i hi h2
      · have hi' : i = j - n - 1 := by omega
        apply Classical.byContradiction
        intro hne
        have hflip : evol y k (i + k) = !evol x k (i + k) := by
          apply evol_flip_leftmost (x := x) (x' := y) k (i + k)
          · intro q hq1 hq2
            exact (ih q (by omega) (by omega)).symm
          · rw [show i + (k : Int) - (k : Int) = i by omega]
            cases hxi : x i <;> cases hyi : y i <;> simp_all
        rw [hx, hy, ih (i + k + d) (by omega) (by omega)] at hflip
        cases hz : y (i + k + d) <;> simp_all
  intro i hi
  exact key (j - i).toNat i (by omega) hi

/-- **Beyond the light cone on the right, a cell is a function of cells to its right.** For
`d < -k`, two configurations with `F^k z = σ^d z` that agree on `k - d` adjacent cells agree left of
them. No permutivity is used. -/
theorem eq_left_right_superluminal {k : Nat} {d : Int} (hd : d < -(k : Int)) {x y : Int → Bool}
    (hx : Recurs k d x) (hy : Recurs k d y) {j : Int}
    (h : ∀ i, j ≤ i → i < j + (k - d) → x i = y i) : ∀ i, i < j + (k - d) → x i = y i := by
  have key : ∀ n : Nat, ∀ i, j - n ≤ i → i < j + (k - d) → x i = y i := by
    intro n
    induction n with
    | zero => intro i h1 h2; exact h i (by omega) h2
    | succ n ih =>
      intro i h1 h2
      by_cases hi : j - n ≤ i
      · exact ih i hi h2
      · have ex := hx (i - d)
        have ey := hy (i - d)
        rw [show i - d + d = i by omega] at ex ey
        rw [← ex, ← ey]
        exact evol_window fun q hq1 hq2 => ih q (by omega) (by omega)
  intro i hi
  exact key (j - i).toNat i (by omega) hi

/-- **Beyond the light cone on the left, a cell is a function of cells to its left.** For `d > k`,
two configurations with `F^k z = σ^d z` that agree on `k + d` adjacent cells agree right of them. -/
theorem eq_right_of_window {k : Nat} {d : Int} (hd : (k : Int) < d) {x y : Int → Bool}
    (hx : Recurs k d x) (hy : Recurs k d y) {j : Int}
    (h : ∀ i, j ≤ i → i < j + (k + d) → x i = y i) : ∀ i, j ≤ i → x i = y i := by
  have key : ∀ n : Nat, ∀ i, j ≤ i → i < j + (k + d) + n → x i = y i := by
    intro n
    induction n with
    | zero => intro i h1 h2; exact h i h1 (by omega)
    | succ n ih =>
      intro i h1 h2
      by_cases hi : i < j + (k + d) + n
      · exact ih i h1 hi
      · have ex := hx (i - d)
        have ey := hy (i - d)
        rw [show i - d + d = i by omega] at ex ey
        rw [← ex, ← ey]
        exact evol_window fun q hq1 hq2 => ih q (by omega) (by omega)
  intro i hi
  exact key (i - j).toNat.succ i hi (by omega)

/-- **Two-sided determination for `d > k`.** Two configurations with `F^k z = σ^d z` that agree on
`k + d` adjacent cells are equal. -/
theorem eq_of_window {k : Nat} {d : Int} (hd : (k : Int) < d) {x y : Int → Bool}
    (hx : Recurs k d x) (hy : Recurs k d y) {j : Int}
    (h : ∀ i, j ≤ i → i < j + (k + d) → x i = y i) : x = y := by
  funext i
  by_cases hi : j ≤ i
  · exact eq_right_of_window hd hx hy h i hi
  · exact eq_left_permutive (by omega) hx hy (W := k + d) (by omega) (by omega) h i (by omega)

/-- **A repeated window is a period.** For `d > k`, if a configuration with `F^k x = σ^d x` shows
the same `k + d` cells at `a` and at `a + p`, it has period `p`. So within one least period its
windows of `k + d` cells are all different; for the staircase, the `n`-cell windows of one period
of the ring never repeat. -/
theorem period_of_window_repeat {k : Nat} {d : Int} (hd : (k : Int) < d) {x : Int → Bool}
    (hx : Recurs k d x) {a p : Int} (h : ∀ q, a ≤ q → q < a + (k + d) → x (q + p) = x q) :
    ∀ i, x (i + p) = x i :=
  congrFun (eq_of_window hd (hx.shift p) hx h)

/-- The window size: `k - d` beyond the light cone on the right, `max (2k) (k + d)` otherwise. -/
def wsize (k : Nat) (d : Int) : Nat :=
  if d < -(k : Int) then (k - d).toNat else max (2 * k) (k + d).toNat

theorem wsize_pos {k : Nat} {d : Int} (hd : d ≠ -(k : Int)) : 0 < wsize k d := by
  unfold wsize
  by_cases hr : d < -(k : Int)
  · simp only [hr, ite_true]; omega
  · simp only [hr, ite_false]; omega

/-- **For every `d ≠ -k`, a recurring configuration is determined to the left by any window of
`wsize k d` cells.** -/
theorem eq_left {k : Nat} {d : Int} (hd : d ≠ -(k : Int)) {x y : Int → Bool}
    (hx : Recurs k d x) (hy : Recurs k d y) {j : Int}
    (h : ∀ i, j ≤ i → i < j + wsize k d → x i = y i) : ∀ i, i < j + wsize k d → x i = y i := by
  unfold wsize at h ⊢
  by_cases hr : d < -(k : Int)
  · simp only [hr, ite_true] at h ⊢
    rw [show (((k : Int) - d).toNat : Int) = k - d by omega] at h ⊢
    exact eq_left_right_superluminal hr hx hy h
  · simp only [hr, ite_false] at h ⊢
    exact eq_left_permutive (by omega) hx hy (by omega) (by omega) h

/-! ### Spatial periodicity -/

/-- `n!`, written out to stay in core Lean. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem dvd_fact : ∀ {p n : Nat}, 0 < p → p ≤ n → p ∣ fact n
  | _, 0, hp, h => absurd h (by omega)
  | p, n + 1, hp, h => by
    by_cases hpn : p = n + 1
    · subst hpn
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (dvd_fact hp (by omega)) (Nat.dvd_mul_left _ _)

/-- The window of `w` cells of `x` starting at `j`. -/
def window (x : Int → Bool) (j : Int) (w : Nat) : List Bool :=
  (List.range w).map fun q : Nat => x (j + (q : Int))

theorem length_window (x : Int → Bool) (j : Int) (w : Nat) : (window x j w).length = w := by
  simp [window]

theorem getD_window (x : Int → Bool) (j : Int) {w r : Nat} (hr : r < w) :
    (window x j w).getD r false = x (j + r) := by
  simp [window, List.getD_eq_getElem?_getD, List.getElem?_range hr]

/-- **Periodicity from leftward determination.** If every window of `W` cells determines a
configuration with `F^k z = σ^d z` to its left, then each such configuration has period
`(2^W)!`: left of any cell it agrees with a shift of itself by some `p ≤ 2^W` (two of `2^W + 1`
windows coincide), and `p` divides `(2^W)!`. -/
theorem periodic_of_eq_left {k : Nat} {d : Int} {W : Nat}
    (hdet : ∀ {x y : Int → Bool}, Recurs k d x → Recurs k d y → ∀ j : Int,
      (∀ i, j ≤ i → i < j + W → x i = y i) → ∀ i, i < j + W → x i = y i)
    {x : Int → Bool} (hx : Recurs k d x) (i : Int) : x (i + fact (2 ^ W)) = x i := by
  obtain ⟨N, hN⟩ : ∃ N, N = fact (2 ^ W) := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨m, n, hmn, hn, he⟩ := Rule30Jen.pigeonhole W (fun r => window x (i + N + r) W)
    (fun r => length_window x _ W)
  obtain ⟨p, hp⟩ : ∃ p, p = n - m := ⟨_, rfl⟩
  have hp0 : 0 < p := by omega
  -- the shift of `x` by `p` agrees with `x` on the window at `i + N + m`
  have hshift : ∀ q, q < i + N + m + W → x (q + p) = x q := by
    have he' : window x (i + N + m) W = window x (i + N + n) W := he
    have hagree : ∀ q, i + N + m ≤ q → q < i + N + m + W → x (q + p) = x q := by
      intro q h1 h2
      have := congrArg (fun l : List Bool => l.getD (q - (i + N + m)).toNat false) he'
      change (window x (i + N + m) W).getD _ false = (window x (i + N + n) W).getD _ false at this
      rw [getD_window x _ (by omega), getD_window x _ (by omega)] at this
      rw [show i + N + m + ((q - (i + N + m)).toNat : Int) = q by omega,
        show i + N + n + ((q - (i + N + m)).toNat : Int) = q + p by omega] at this
      exact this.symm
    exact hdet (x := fun q => x (q + p)) (y := x) (hx.shift p) hx (i + N + m) hagree
  -- iterate it `N / p` times
  obtain ⟨c, hc⟩ := dvd_fact hp0 (by omega : p ≤ 2 ^ W)
  rw [← hN] at hc
  have iter : ∀ c' : Nat, c' ≤ c → x (i + c' * p) = x i := by
    intro c'
    induction c' with
    | zero => intro _; simp
    | succ c' ih =>
      intro hc'
      have hle : c' * p + p ≤ N := by
        rw [hc, Nat.mul_comm p c]
        have := Nat.mul_le_mul_right p hc'
        rw [Nat.succ_mul] at this
        exact this
      rw [show i + ((c' + 1 : Nat) : Int) * p = (i + c' * p) + p by
          push_cast; rw [Int.add_mul, Int.one_mul, Int.add_assoc],
        hshift _ (by have : ((c' * p : Nat) : Int) + p ≤ N := by exact_mod_cast hle
                     push_cast at this; omega),
        ih (by omega)]
  have := iter c (Nat.le_refl c)
  rw [show ((c : Nat) : Int) * (p : Int) = (N : Int) by rw [hc, Nat.mul_comm p c]; push_cast; rfl]
    at this
  exact this

/-- **Every recurring configuration of rule 30 off rightward light speed is spatially periodic**,
with period `(2^W)!` for `W = wsize k d`. -/
theorem periodic_add {k : Nat} {d : Int} (hd : d ≠ -(k : Int)) {x : Int → Bool}
    (hx : Recurs k d x) (i : Int) : x (i + fact (2 ^ wsize k d)) = x i :=
  periodic_of_eq_left (fun hx hy _ h => eq_left hd hx hy h) hx i

/-- **No gliders except at rightward light speed.** For every `k` and every `d ≠ -k`, a
configuration with `F^k x = σ^d x` is spatially periodic. -/
theorem spatially_periodic {k : Nat} {d : Int} (hd : d ≠ -(k : Int)) {x : Int → Bool}
    (hx : Recurs k d x) : SpatiallyPeriodic x :=
  ⟨fact (2 ^ wsize k d), fact_pos _, periodic_add hd hx⟩

/-- **At rightward light speed there are gliders.** `Rule30MovingWaves` has a configuration with
`F^12 x = σ^(-12) x` and no spatial period, so `d ≠ -k` cannot be dropped. -/
theorem rightward_light_speed_aperiodic :
    ∃ x : Int → Bool, Recurs 12 (-12) x ∧ ¬ SpatiallyPeriodic x := by
  obtain ⟨x, hx, hap⟩ := Rule30MovingWaves.TravellingCode.aperiodic_travelling_wave
  refine ⟨x, fun i => ?_, fun ⟨p, hp, hper⟩ => hap p hp hper⟩
  have e := (Rule30RingOrbits.orbit_eq_iff x 12).1 hx (i - 12)
  rw [show i - 12 + ((12 : Nat) : Int) = i by omega] at e
  rw [e]
  rfl

/-- **At most `2^W` configurations recur in a given way, `W = wsize k d`, for `d ≠ -k`:** the
window of `W` cells at `0` determines the configuration. -/
theorem window_injective {k : Nat} {d : Int} (hd : d ≠ -(k : Int)) :
    Function.Injective (fun x : {x : Int → Bool // Recurs k d x} =>
      fun q : Fin (wsize k d) => x.1 q) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  show x = y
  obtain ⟨N, hN⟩ : ∃ N, N = fact (2 ^ wsize k d) := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact fact_pos _
  have hleft := eq_left hd hx hy (j := 0) fun i h1 h2 => by
    have := congrFun h ⟨i.toNat, by omega⟩
    simpa [show ((i.toNat : Nat) : Int) = i by omega] using this
  funext i
  have hxp := periodic_add_mul (hN ▸ periodic_add hd hx) i.toNat (i - i.toNat * N)
  have hyp := periodic_add_mul (hN ▸ periodic_add hd hy) i.toNat (i - i.toNat * N)
  rw [show i - (i.toNat : Int) * N + (i.toNat : Int) * N = i by omega] at hxp hyp
  rw [hxp, hyp]
  apply hleft
  have : (i.toNat : Int) ≤ (i.toNat : Int) * N := by
    have := Nat.le_mul_of_pos_right i.toNat hN1
    exact_mod_cast this
  have := wsize_pos hd
  omega

/-! ### Existence left of the light cone: the shift register -/

/-- The configuration that is the list `u` on `[0, |u|)` and white elsewhere. -/
def ofList (u : List Bool) (i : Int) : Bool := if 0 ≤ i then u.getD i.toNat false else false

/-- The cell `k + d` places after the start of a run `u` of a wave with `F^k x = σ^d x`, `d > k`:
`F^k` at the `k`-th cell of `u`. -/
def next (k : Nat) (u : List Bool) : Bool := evol (ofList u) k k

/-- One step of the shift register: drop the first cell, append the next one. -/
def step (k : Nat) (u : List Bool) : List Bool := u.tail ++ [next k u]

/-- The states of the shift register started from the window `w`. -/
def states (k : Nat) (w : List Bool) : Nat → List Bool
  | 0 => w
  | t + 1 => step k (states k w t)

/-- The sequence the register writes: cell `m` is the first cell of state `m`. -/
def reg (k : Nat) (w : List Bool) (m : Nat) : Bool := (states k w m).headD false

theorem length_step (k : Nat) {u : List Bool} (hu : u.length ≠ 0) :
    (step k u).length = u.length := by
  simp [step]
  omega

theorem length_states (k : Nat) {w : List Bool} (hw : w.length ≠ 0) :
    ∀ t, (states k w t).length = w.length
  | 0 => rfl
  | t + 1 => by
    show (step k (states k w t)).length = _
    rw [length_step k (by rw [length_states k hw t]; exact hw), length_states k hw t]

theorem getD_step_lt (k : Nat) {u : List Bool} {q : Nat} (hq : q + 1 < u.length) :
    (step k u).getD q false = u.getD (q + 1) false := by
  cases u with
  | nil => simp at hq
  | cons a u =>
    simp only [List.length_cons] at hq
    simp only [step, List.tail_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
    simp

theorem getD_step_last (k : Nat) {u : List Bool} (hu : u.length ≠ 0) :
    (step k u).getD (u.length - 1) false = next k u := by
  cases u with
  | nil => simp at hu
  | cons a u => simp [step]

theorem getD_states (k : Nat) {w : List Bool} (hw : w.length ≠ 0) :
    ∀ q, q < w.length → ∀ t, (states k w t).getD q false = reg k w (t + q) := by
  intro q
  induction q with
  | zero =>
    intro _ t
    simp only [reg, Nat.add_zero]
    cases h : states k w t <;> simp
  | succ q ih =>
    intro hq t
    rw [← getD_step_lt k (by rw [length_states k hw t]; exact hq)]
    show (states k w (t + 1)).getD q false = _
    rw [ih (by omega) (t + 1), show t + 1 + q = t + (q + 1) by omega]

theorem reg_add_length (k : Nat) {w : List Bool} (hw : w.length ≠ 0) (t : Nat) :
    reg k w (t + w.length) = next k (states k w t) := by
  have h1 := getD_states k hw (w.length - 1) (by omega) (t + 1)
  rw [show t + 1 + (w.length - 1) = t + w.length by omega] at h1
  rw [← h1]
  show (step k (states k w t)).getD (w.length - 1) false = _
  rw [← length_states k hw t]
  exact getD_step_last k (by rw [length_states k hw t]; exact hw)

/-- The next cell is `F^k` of any configuration that shows the state on its first `2k + 1` cells. -/
theorem next_eq_evol (k : Nat) {u : List Bool} (z : Int → Bool)
    (hz : ∀ r : Nat, r ≤ 2 * k → z r = u.getD r false) : next k u = evol z k k := by
  unfold next
  apply evol_window
  intro q hq1 hq2
  have hq : 0 ≤ q := by omega
  have e1 : z q = u.getD q.toNat false := by
    have := hz q.toNat (by omega)
    rwa [show ((q.toNat : Nat) : Int) = q by omega] at this
  rw [e1]
  unfold ofList
  rw [ite_eq_left_iff.mpr (fun h => absurd hq h)]

/-- **The register's step is injective** on states longer than `2k`: rule 30 is left-permutive, so
the dropped cell is the one value that gives the appended cell. -/
theorem step_injective (k : Nat) {u v : List Bool} (hu : 2 * k < u.length)
    (hv : u.length = v.length) (h : step k u = step k v) : u = v := by
  cases u with
  | nil => simp at hu
  | cons a u =>
  cases v with
  | nil => simp at hv
  | cons b v =>
  simp only [step, List.tail_cons] at h
  obtain ⟨huv, hn⟩ := List.append_inj h (by simp at hv; exact hv)
  subst huv
  have hn' : next k (a :: u) = next k (b :: u) := by simpa using hn
  by_cases hab : a = b
  · rw [hab]
  · exfalso
    have hflip : evol (ofList (b :: u)) k k = !evol (ofList (a :: u)) k k := by
      apply evol_flip_leftmost (x := ofList (a :: u)) (x' := ofList (b :: u)) k k
      · intro q hq1 hq2
        have hq : 1 ≤ q := by omega
        simp only [ofList, show (0 : Int) ≤ q by omega, ite_true]
        rw [show q.toNat = (q.toNat - 1) + 1 by omega]
        simp
      · simp only [ofList, show (k : Int) - (k : Int) = 0 by omega, show (0 : Int) ≤ 0 by decide,
          ite_true]
        cases a <;> cases b <;> simp_all
    unfold next at hn'
    rw [hflip] at hn'
    cases hz : evol (ofList (a :: u)) k k <;> simp_all

/-- **The register returns to its start**: some `p > 0` has `states (t + p) = states t` for all `t`.
Two of the first `2^W + 1` states coincide, and injectivity walks the coincidence back to `0`. -/
theorem states_periodic (k : Nat) {w : List Bool} (hw : 2 * k < w.length) :
    ∃ p, 0 < p ∧ ∀ t, states k w (t + p) = states k w t := by
  have hw0 : w.length ≠ 0 := by omega
  obtain ⟨m, n, hmn, -, he⟩ := Rule30Jen.pigeonhole w.length (states k w) (length_states k hw0)
  refine ⟨n - m, by omega, ?_⟩
  have back : ∀ r, r ≤ m → states k w (m - r) = states k w (n - r) := by
    intro r
    induction r with
    | zero => intro _; simpa using he
    | succ r ih =>
      intro hr
      have h := ih (by omega)
      rw [show m - r = (m - (r + 1)) + 1 by omega, show n - r = (n - (r + 1)) + 1 by omega] at h
      exact step_injective k (by rw [length_states k hw0]; exact hw)
        (by rw [length_states k hw0, length_states k hw0]) h
  have h0 : states k w (n - m) = states k w 0 := by
    have := back m (Nat.le_refl m)
    rw [Nat.sub_self] at this
    exact this.symm
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    rw [show t + 1 + (n - m) = (t + (n - m)) + 1 by omega]
    show step k (states k w (t + (n - m))) = step k (states k w t)
    rw [ih]

/-- **Every window extends to a wave**, for `d > k`: there is a configuration with
`F^k x = σ^d x` that shows the list `w` of `k + d` cells at `0`. It is the register's output,
repeated with the register's period. -/
theorem exists_wave {k : Nat} {d : Int} (hd : (k : Int) < d) (w : List Bool)
    (hw : (w.length : Int) = k + d) :
    ∃ x : Int → Bool, Recurs k d x ∧ ∀ q : Nat, q < w.length → x q = w.getD q false := by
  have hw0 : w.length ≠ 0 := by omega
  have h2k : 2 * k < w.length := by omega
  obtain ⟨p, hp, hper⟩ := states_periodic k h2k
  have hreg : ∀ m, reg k w (m + p) = reg k w m := fun m => by simp only [reg, hper]
  have hregc : ∀ c m, reg k w (m + c * p) = reg k w m := by
    intro c
    induction c with
    | zero => simp
    | succ c ih => intro m; rw [Nat.succ_mul, ← Nat.add_assoc, hreg, ih]
  have hregmod : ∀ m, reg k w (m % p) = reg k w m := by
    intro m
    have := hregc (m / p) (m % p)
    rw [Nat.mul_comm, Nat.mod_add_div] at this
    exact this.symm
  let x : Int → Bool := fun i => reg k w (i % (p : Int)).toNat
  have hxp : ∀ i, x (i + p) = x i := by
    intro i
    show reg k w ((i + p) % (p : Int)).toNat = reg k w (i % (p : Int)).toNat
    rw [Int.add_emod_right]
  have hxnat : ∀ m : Nat, x m = reg k w m := by
    intro m
    show reg k w (((m : Int) % (p : Int)).toNat) = _
    rw [show ((m : Int) % (p : Int)) = ((m % p : Nat) : Int) by push_cast; rfl, Int.toNat_natCast,
      hregmod]
  refine ⟨x, ?_, ?_⟩
  · intro i
    -- move `i` far enough right with the period
    obtain ⟨c, hc⟩ : ∃ c, c = (k - i).toNat := ⟨_, rfl⟩
    have hcp : (c : Int) ≤ c * p := by
      have := Nat.le_mul_of_pos_right c hp
      exact_mod_cast this
    have hi' : 0 ≤ i + c * p - k := by omega
    obtain ⟨t, ht⟩ : ∃ t, t = (i + c * p - k).toNat := ⟨_, rfl⟩
    have e1 : evol x k i = evol x k (i + c * p) := (evol_periodic hxp c k i).symm
    have e2 : x (i + d) = x (i + c * p + d) := by
      rw [show i + c * p + d = i + d + c * p by omega, periodic_add_mul hxp]
    rw [e1, e2, show i + c * p = (t : Int) + k by omega]
    -- the cell `t + k + d` is written by the register from the state at `t`
    have hnext := reg_add_length k hw0 t
    rw [next_eq_evol k (fun q => x (q + t))
      (fun r hr => by
        rw [show ((r : Nat) : Int) + t = ((r + t : Nat) : Int) by push_cast; rfl, hxnat,
          getD_states k hw0 r (by omega) t, Nat.add_comm])] at hnext
    rw [evol_shift] at hnext
    rw [show (k : Int) + t = (t : Int) + k by omega] at hnext
    rw [← hnext, ← hxnat]
    congr 1
    push_cast
    omega
  · intro q hq
    have := getD_states k hw0 q hq 0
    rw [Nat.zero_add] at this
    rw [hxnat, ← this]
    rfl

/-- **Exactly `2^(k+d)` configurations recur with step `k` and shift `d > k`:** the window of
`k + d` cells at `0` is a bijection onto all words of that length. -/
theorem window_bijective {k : Nat} {d : Int} (hd : (k : Int) < d) :
    Function.Injective (fun x : {x : Int → Bool // Recurs k d x} =>
      fun q : Fin (k + d.toNat) => x.1 q) ∧
    Function.Surjective (fun x : {x : Int → Bool // Recurs k d x} =>
      fun q : Fin (k + d.toNat) => x.1 q) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    apply eq_of_window hd hx hy (j := 0)
    intro i h1 h2
    have := congrFun h ⟨i.toNat, by omega⟩
    simpa [show ((i.toNat : Nat) : Int) = i by omega] using this
  · intro f
    let w : List Bool := List.ofFn f
    obtain ⟨x, hx, hxw⟩ := exists_wave hd w (by simp [w]; omega)
    refine ⟨⟨x, hx⟩, funext fun q => ?_⟩
    show x q = f q
    rw [hxw q (by simp [w])]
    simp [w, List.getD_eq_getElem?_getD]

/-! ### The staircase, `k = 1` -/

/-- **The staircase configurations of width `n ≥ 3` are the `2^n` words of length `n`**: each
window of `n` cells is shown at `0` by exactly one configuration with
`x (i + n) = x i xor (x (i + 1) || x (i + 2))`, and every such configuration is a ring on which
one step of rule 30 is the rotation by `n - 1`. -/
theorem staircase_bijective (n : Nat) (hn : 3 ≤ n) :
    Function.Injective (fun x : {x : Int → Bool //
        ∀ i, x (i + n) = xor (x i) (x (i + 1) || x (i + 2))} => fun q : Fin n => x.1 q) ∧
    Function.Surjective (fun x : {x : Int → Bool //
        ∀ i, x (i + n) = xor (x i) (x (i + 1) || x (i + 2))} => fun q : Fin n => x.1 q) := by
  have hiff : ∀ x : Int → Bool, (∀ i, x (i + n) = xor (x i) (x (i + 1) || x (i + 2))) ↔
      Recurs 1 ((n : Int) - 1) x := fun x => by
    rw [recurs_one_iff_staircase, show (n : Int) - 1 + 1 = n by omega]
  have hb := window_bijective (k := 1) (d := (n : Int) - 1) (by omega)
  have hW : 1 + ((n : Int) - 1).toNat = n := by omega
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have := hb.1 (a₁ := ⟨x, (hiff x).1 hx⟩) (a₂ := ⟨y, (hiff y).1 hy⟩) (funext fun q => by
      have := congrFun h ⟨q.val, by omega⟩
      exact this)
    have hxy : x = y := congrArg Subtype.val this
    exact Subtype.ext hxy
  · intro f
    obtain ⟨⟨x, hx⟩, hxf⟩ := hb.2 (fun q => f ⟨q.val, by omega⟩)
    refine ⟨⟨x, (hiff x).2 hx⟩, funext fun q => ?_⟩
    have := congrFun hxf ⟨q.val, by omega⟩
    exact this

/-- The staircase sequence of width `n`, started from `n` black cells:
`a m = 1` for `m < n` and `a (m + n) = a m xor (a (m + 1) || a (m + 2))`. -/
def stair (n : Nat) (m : Nat) : Bool := reg 1 (List.replicate n true) m

theorem stair_init (n : Nat) {m : Nat} (hm : m < n) : stair n m = true := by
  have h := getD_states 1 (w := List.replicate n true) (by simp only [List.length_replicate]; omega) m
    (by simp only [List.length_replicate]; exact hm) 0
  rw [Nat.zero_add] at h
  rw [stair, ← h]
  simp [states, List.getD_eq_getElem?_getD, hm]

theorem stair_rec (n : Nat) (hn : 3 ≤ n) (m : Nat) :
    stair n (m + n) = xor (stair n m) (stair n (m + 1) || stair n (m + 2)) := by
  have hw0 : (List.replicate n true).length ≠ 0 := by simp only [List.length_replicate]; omega
  have h := reg_add_length 1 hw0 m
  simp only [List.length_replicate] at h
  rw [stair, h, next_eq_evol 1
    (fun q => stair n (q + m).toNat) (fun r hr => by
      rw [show (((r : Nat) : Int) + m).toNat = m + r by omega]
      exact (getD_states 1 hw0 r (by simp only [List.length_replicate]; omega) m).symm), evol_one]
  rw [show (((1 : Nat) : Int) - 1 + (m : Int)).toNat = m by omega,
    show (((1 : Nat) : Int) + (m : Int)).toNat = m + 1 by omega,
    show (((1 : Nat) : Int) + 1 + (m : Int)).toNat = m + 2 by omega]

/-- **The staircase closes up** (Trevor Cappallo's observation, for every width `n ≥ 3`): the
staircase sequence started from `n` black cells is periodic, so the black window comes back and
the period word is a ring on which one step of rule 30 is the rotation by `n - 1`. -/
theorem staircase_returns (n : Nat) (hn : 3 ≤ n) :
    ∃ P, 0 < P ∧ ∀ m, stair n (m + P) = stair n m := by
  obtain ⟨p, hp, hper⟩ := states_periodic 1 (w := List.replicate n true)
    (by simp only [List.length_replicate]; omega)
  exact ⟨p, hp, fun m => by simp only [stair, reg, hper]⟩

/-- **The staircase ring.** For every width `n ≥ 3` there is a ring, of some size `P`, whose first
`n` cells are black and on which one step of rule 30 is the rotation by `n - 1` cells. -/
theorem staircase_ring (n : Nat) (hn : 3 ≤ n) :
    ∃ x : Int → Bool, ∃ P : Nat, 0 < P ∧ (∀ i, x (i + P) = x i) ∧
      (∀ i, evol x 1 i = x (i + ((n : Int) - 1))) ∧ ∀ q : Nat, q < n → x q = true := by
  obtain ⟨x, hx, hw⟩ := exists_wave (k := 1) (d := (n : Int) - 1) (by omega)
    (List.replicate n true) (by simp only [List.length_replicate]; omega)
  have hd : ((n : Int) - 1) ≠ -((1 : Nat) : Int) := by omega
  refine ⟨x, fact (2 ^ wsize 1 ((n : Int) - 1)), fact_pos _, periodic_add hd hx, hx, ?_⟩
  intro q hq
  rw [hw q (by simp only [List.length_replicate]; exact hq)]
  simp [List.getD_eq_getElem?_getD, hq]

end Rule30SuperluminalWaves
end Ruliology.CellularAutomata
