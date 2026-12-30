module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone

/-!
# Lag collisions in Rule 30, periodic columns and a controlled history

For any spacetime mask `marked : Nat → Int → Bool` with `d + N ≤ R`,
`squareBudget_Phi0_brackets` relates the cumulative squared releases to the Lorenz
potential at site zero. Put `A = lorenzPhi0 / 2^N` and
`S = lagSquareBudget / 4^(N+1)`, taking the ratios over the reals; then
`A - d/2 ≤ S ≤ 4A + d`. For any mask `marked`, the local-time numerator at column `x0`
differs from its value at zero by at most `2 * |x0| * 2^N` (`single_site_projection`).

Specializing to the lag mask `lagMask x p h`, which compares each site of `evol x`
at times `h + n` and `h + n + p`, `Phi0_bounded_iff_eventually_periodic_column`
identifies bounded `A` with the existence of a column eventually repeating at that lag.
`frontier_crossing_iff_no_eventually_periodic_column` characterizes the complementary
case by crossing at every launch. A positive lag is a period witness and need not be least.

For the single black seed at lag one, `p1_squareBudget_explicit_rate` gives a quadratic
inequality at scheduled horizons and arbitrarily late exceedances of every threshold
by `S` at every launch. At launch zero, `p1_minJump_log7_rate` gives at least `r`
jumps from time `7^(k - r) - 1` and every `x` with `-7^(k - r) ≤ x ≤ 7^(k - r)` whenever
`7^k ≤ N + 1` and `r ≤ k` (in particular, taking `r = k` gives at least `k` jumps from
time `0` and starting positions `-1`, `0`, and `1`).

`control_DK_wedge_barrier_master` concerns a modified history. Only the update at
column `-K` may change, starting at time `2K + 2`. A periodic target yields a center
repeating from `3K + 2` while preserving two wedges of the original history.
The normalized potential then stays constant and the two normalized budgets are bounded.
This leaves Problem 1 open for the genuine single seed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LagCollisionParabolicAndLorenz

open Ruliology.CellularAutomata.Rule30Jen (rule cell cell_eq_false_of_lt cell_left_edge)
open Ruliology.CellularAutomata.Rule30Diagonals (cell_eq_false_of_gt)
open Ruliology.CellularAutomata.Rule30MaskedJen (orCol window_jen_col)
open Ruliology.CellularAutomata.Rule30BlackRuns (cell_right_edge)
open Ruliology.CellularAutomata.Rule30Realization (evol seed evol_seed)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)

/-! ### Core integer lag-collision transport definitions -/

/-- Power-of-two denominator `2^n` for single-column Lorenz potentials and backward Green functions. -/
def lagPow2 : Nat → Int
  | 0 => 1
  | n + 1 => 2 * lagPow2 n

/-- Power-of-four denominator `4^(n + 1)` for cumulative collision costs and square budgets. -/
def lagWeight : Nat → Int
  | 0 => 4
  | n + 1 => 4 * lagWeight n

/-- Integer mass numerator at time `n` and site `x` for initial separation `d`, scaled by `2^(n + 1)`. -/
def lagMass (marked : Nat → Int → Bool) (d : Nat) : Nat → Int → Int
  | 0, x => (if x = -(d : Int) then 1 else 0) + (if x = (d : Int) then 1 else 0)
  | n + 1, x =>
    let m := lagMass marked d n
    2 * m x - 2 * (if marked n x then m x else 0) +
      (if marked n (x - 1) then m (x - 1) else 0) +
      (if marked n (x + 1) then m (x + 1) else 0)

/-- Released mass numerator at `(n, x)`, nonzero only on active mask sites. -/
def lagRelease (marked : Nat → Int → Bool) (d n : Nat) (x : Int) : Int :=
  if marked n x then lagMass marked d n x else 0

/-- Finite sum of `f (start + i)` for `0 ≤ i < len`. -/
def lineSum (f : Int → Int) (start : Int) : Nat → Int
  | 0 => 0
  | len + 1 => lineSum f start len + f (start + len)

/-- Cumulative squared-release budget numerator on `[-R, R)` up to horizon `n`, scaled by `lagWeight n`. -/
def lagSquareBudget (marked : Nat → Int → Bool) (d R : Nat) : Nat → Int
  | 0 => 0
  | n + 1 =>
    4 * lagSquareBudget marked d R n +
      4 * lineSum (fun x => lagRelease marked d n x * lagRelease marked d n x) (-(R : Int)) (2 * R)

/-- Single-column Lorenz ironing potential `Phi0`, scaled by `lagPow2 n`. -/
def lorenzPhi0 (marked : Nat → Int → Bool) : Nat → Int → Int
  | 0, x => max 0 (-x)
  | n + 1, x =>
    if marked n x then lorenzPhi0 marked n (x - 1) + lorenzPhi0 marked n (x + 1)
    else 2 * lorenzPhi0 marked n x

/-- Cumulative released local time at site `x`, scaled by `2^(n + 1)`. -/
def lagLocalTime (marked : Nat → Int → Bool) (d : Nat) : Nat → Int → Int
  | 0, _ => 0
  | n + 1, x => 2 * lagLocalTime marked d n x + lagRelease marked d n x

/-- Lag-`p` disagreement mask of the Rule 30 evolution `evol x` launched at height `h`. -/
def lagMask (x : Int → Bool) (p h n : Nat) (i : Int) : Bool :=
  xor (evol x (h + n) i) (evol x (h + n + p) i)

/-- Deterministic rightward frontier of the left transport arm initialized at `-d`. -/
def lagFrontierL (marked : Nat → Int → Bool) (d : Nat) : Nat → Int
  | 0 => -(d : Int)
  | n + 1 => lagFrontierL marked d n + if marked n (lagFrontierL marked d n) then 1 else 0

/-- Deterministic leftward frontier of the right transport arm initialized at `d`. -/
def lagFrontierR (marked : Nat → Int → Bool) (d : Nat) : Nat → Int
  | 0 => (d : Int)
  | n + 1 => lagFrontierR marked d n - if marked n (lagFrontierR marked d n) then 1 else 0

/-- Adaptive base-4 slab schedule obeying `3 * s_j + 3 * h + 3 * j + 8 = (12 * h + 20) * 4^j`. -/
def lagAdaptiveSlab (h : Nat) : Nat → Nat
  | 0 => 3 * h + 4
  | j + 1 => 4 * lagAdaptiveSlab h j + 3 * h + 3 * j + 7

/-- Backward min-jump dynamic program counting guaranteed active steps over `rem` remaining ticks. -/
def lagMinJump (marked : Nat → Int → Bool) : Nat → Nat → Int → Nat
  | _, 0, _ => 0
  | t, rem + 1, x =>
    if marked t x then
      1 + min (lagMinJump marked (t + 1) rem (x - 1)) (lagMinJump marked (t + 1) rem (x + 1))
    else
      lagMinJump marked (t + 1) rem x

/-- Single-site seam override at column `-K` steering column `0` to `target` after `K` Rule 30 steps. -/
def ctrlReplace (K : Nat) (target : Bool) (row : Int → Bool) (x : Int) : Bool :=
  if x = -(K : Int) then xor (row (-(K : Int))) (xor target (evol row K 0)) else row x

/-- Single-seam controlled history modifying only column `-K` from time `2 * K + 2` onward. -/
def ctrlHistory (K : Nat) (target : Nat → Bool) : Nat → Int → Bool
  | 0 => cell 0
  | n + 1 =>
    let next := evol (ctrlHistory K target n) 1
    if 2 * K + 2 ≤ n + 1 then ctrlReplace K (target (n + 1 + K)) next else next

/-- Lag-`p` disagreement mask of `ctrlHistory K target` launched at height `h`. -/
def ctrlLagMask (K : Nat) (target : Nat → Bool) (p h n : Nat) (x : Int) : Bool :=
  xor (ctrlHistory K target (h + n) x) (ctrlHistory K target (h + n + p) x)

/-- Per-site cumulative squared-release budget numerator at column `x`, scaled by `lagWeight n`. -/
def lagSiteBudget (marked : Nat → Int → Bool) (d : Nat) (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 =>
    4 * lagSiteBudget marked d x n + 4 * (lagRelease marked d n x * lagRelease marked d n x)

/-- Restricted cumulative squared-release budget summed over sites `x ∈ [-R, R]` satisfying `keep x`. -/
def lagKeptSquares (marked : Nat → Int → Bool) (keep : Int → Bool) (d R N : Nat) : Int :=
  lineSum (fun x => if keep x then lagSiteBudget marked d x N else 0) (-(R : Int)) (2 * R + 1)

/-- Indicator of the exterior `|x| > K` strictly outside `[-K, K]`. -/
def outsideStrip (K : Nat) (x : Int) : Bool :=
  decide (x < -(K : Int) ∨ (K : Int) < x)

/-! ### Private auxiliary transport definitions -/

private def lagScale (n : Nat) : Int := lagPow2 (n + 1)

private def lagTail (marked : Nat → Int → Bool) (d : Nat) : Nat → Int → Int
  | 0, x => (if x < -(d : Int) then 1 else 0) + (if x < (d : Int) then 1 else 0)
  | n + 1, x => 2 * lagTail marked d n x + lagRelease marked d n x - lagRelease marked d n (x + 1)

private def lagPointCost (marked : Nat → Int → Bool) (d n : Nat) (x : Int) : Int :=
  lagRelease marked d n x * lagRelease marked d n x +
    lagRelease marked d n x * lagRelease marked d n (x + 1)

private def lagCost (marked : Nat → Int → Bool) (d : Nat) (start : Int) (len n : Nat) : Int :=
  lineSum (lagPointCost marked d n) start len

private def lagCumulative (marked : Nat → Int → Bool) (d : Nat) (start : Int) (len : Nat) :
    Nat → Int
  | 0 => 0
  | n + 1 => 4 * lagCumulative marked d start len n + 4 * lagCost marked d start len n

private def lagBoxCost (marked : Nat → Int → Bool) (d radius n : Nat) : Int :=
  lagCumulative marked d (-(radius : Int)) (2 * radius) n

private def lorenzPhi (marked : Nat → Int → Bool) (d : Nat) : Nat → Int → Int
  | 0, x => max 0 (-(d : Int) - x) + max 0 ((d : Int) - x)
  | n + 1, x => 2 * lorenzPhi marked d n x + lagRelease marked d n x

private def PNum (p q x : Int) : Int :=
  if q * x ≤ -2 * p then -8 * p * q * x
  else if 2 * p ≤ q * x then 0
  else (2 * p - q * x) * (2 * p - q * x)

private def nextP (p q : Int) : Int := 4 * p * p + q * q

private def nextQ (p q : Int) : Int := 4 * p * q

private def HNum : Nat → Int
  | 0 => 1
  | j + 1 => nextP (HNum j) (HDen j)
where
  HDen : Nat → Int
    | 0 => 2
    | j + 1 => nextQ (HNum j) (HDen j)

private def HDen := HNum.HDen

/-! ### Section 1: Basic scaling, support, monotonicity, and `lineSum` lemmas -/

private theorem lagScale_eq_two_pow2 (n : Nat) : lagScale n = 2 * lagPow2 n := rfl

private theorem lagPow2_pos (n : Nat) : 0 < lagPow2 n := by
  induction n with
  | zero => decide
  | succ n ih => rw [lagPow2]; omega

private theorem lagScale_pos (n : Nat) : 0 < lagScale n := by
  rw [lagScale_eq_two_pow2]; have := lagPow2_pos n; omega

private theorem lagPow2_add (m n : Nat) : lagPow2 (m + n) = lagPow2 m * lagPow2 n := by
  induction n with
  | zero => simp [lagPow2]
  | succ n ih => rw [← Nat.add_assoc, lagPow2, lagPow2, ih]; grind

private theorem lagWeight_eq_scale_sq (n : Nat) : lagWeight n = lagScale n * lagScale n := by
  induction n with
  | zero => decide
  | succ n ih => rw [lagWeight, ih, show lagScale (n + 1) = 2 * lagScale n by rfl]; grind

private theorem lagWeight_eq_four_pow2_sq (n : Nat) :
    lagWeight n = 4 * (lagPow2 n * lagPow2 n) := by
  rw [lagWeight_eq_scale_sq, lagScale_eq_two_pow2]; grind

private theorem lagWeight_pos (n : Nat) : 0 < lagWeight n := by
  rw [lagWeight_eq_scale_sq]
  exact Int.mul_pos (lagScale_pos n) (lagScale_pos n)

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  have hz := Int.sq_nonneg z
  rwa [Int.pow_succ, Int.pow_one] at hz

private theorem lagMass_step (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lagMass marked d (n + 1) x =
      2 * lagMass marked d n x - 2 * lagRelease marked d n x +
        lagRelease marked d n (x - 1) + lagRelease marked d n (x + 1) := rfl

private theorem lagMass_nonneg (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    0 ≤ lagMass marked d n x := by
  induction n generalizing x with
  | zero =>
    change 0 ≤ (if x = -(d : Int) then 1 else 0) + (if x = (d : Int) then 1 else 0)
    split <;> split <;> decide
  | succ n ih =>
    have ra (z : Int) : 0 ≤ lagRelease marked d n z := by
      unfold lagRelease; split; exact ih z; decide
    have l := ra (x - 1)
    have r := ra (x + 1)
    have mid := ih x
    rw [lagMass_step]
    cases hm : marked n x <;> simp [lagRelease, hm] at l r ⊢ <;> omega

private theorem lagRelease_nonneg (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    0 ≤ lagRelease marked d n x := by
  unfold lagRelease; split; exact lagMass_nonneg marked d n x; decide

private theorem lagRelease_mul_mass (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lagRelease marked d n x * lagMass marked d n x =
      lagRelease marked d n x * lagRelease marked d n x := by
  unfold lagRelease; split <;> simp

private theorem lagMass_support (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (out : x < -((d + n : Nat) : Int) ∨ ((d + n : Nat) : Int) < x) :
    lagMass marked d n x = 0 := by
  induction n generalizing x with
  | zero =>
    have neg : x ≠ -(d : Int) := by rcases out with h | h <;> omega
    have pos : x ≠ (d : Int) := by rcases out with h | h <;> omega
    simp [lagMass, neg, pos]
  | succ n ih =>
    have both (z : Int) (lo : x - 1 ≤ z) (hi : z ≤ x + 1) : lagMass marked d n z = 0 := by
      apply ih
      rcases out with left | right
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have za (i : Int) (lo : x - 1 ≤ i) (hi : i ≤ x + 1) : lagRelease marked d n i = 0 := by
      simp [lagRelease, both i lo hi]
    rw [lagMass_step, both x (by omega) (by omega), za x (by omega) (by omega),
      za (x - 1) (by omega) (by omega), za (x + 1) (by omega) (by omega)]
    decide

private theorem lagRelease_support (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (out : x < -((d + n : Nat) : Int) ∨ ((d + n : Nat) : Int) < x) :
    lagRelease marked d n x = 0 := by
  simp [lagRelease, lagMass_support marked d n x out]

private theorem lagTail_difference (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lagTail marked d n (x - 1) - lagTail marked d n x = lagMass marked d n x := by
  induction n with
  | zero =>
    unfold lagTail lagMass
    have left : ((if x - 1 < -(d : Int) then 1 else 0) -
        (if x < -(d : Int) then 1 else 0) : Int) = if x = -(d : Int) then 1 else 0 := by
      by_cases low : x < -(d : Int)
      · simp [low, show x - 1 < -(d : Int) by omega, show x ≠ -(d : Int) by omega]
      · by_cases eq : x = -(d : Int)
        · simp [eq, show -(d : Int) - 1 < -(d : Int) by omega]
        · simp [low, eq, show ¬ x - 1 < -(d : Int) by omega]
    have right : ((if x - 1 < (d : Int) then 1 else 0) -
        (if x < (d : Int) then 1 else 0) : Int) = if x = (d : Int) then 1 else 0 := by
      by_cases low : x < (d : Int)
      · simp [low, show x - 1 < (d : Int) by omega, show x ≠ (d : Int) by omega]
      · by_cases eq : x = (d : Int)
        · simp [eq, show (d : Int) - 1 < (d : Int) by omega]
        · simp [low, eq, show ¬ x - 1 < (d : Int) by omega]
    omega
  | succ n ih =>
    rw [lagMass_step]
    change (2 * lagTail marked d n (x - 1) + lagRelease marked d n (x - 1) -
        lagRelease marked d n (x - 1 + 1)) -
      (2 * lagTail marked d n x + lagRelease marked d n x - lagRelease marked d n (x + 1)) = _
    rw [show x - 1 + 1 = x by omega]
    omega

private theorem lagTail_right_zero (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (edge : ((d + n : Nat) : Int) ≤ x) : lagTail marked d n x = 0 := by
  induction n with
  | zero => simp [lagTail, show ¬ x < -(d : Int) by omega, show ¬ x < (d : Int) by omega]
  | succ n ih =>
    change 2 * lagTail marked d n x + lagRelease marked d n x - lagRelease marked d n (x + 1) = 0
    rw [ih (by omega), lagRelease_support marked d n x (.inr (by omega)),
      lagRelease_support marked d n (x + 1) (.inr (by omega))]
    decide

private theorem lagTail_left_full (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (edge : x < -((d + n : Nat) : Int)) : lagTail marked d n x = lagScale n := by
  induction n with
  | zero => simp [lagTail, lagScale, lagPow2, show x < -(d : Int) by omega, show x < (d : Int) by omega]
  | succ n ih =>
    change 2 * lagTail marked d n x + lagRelease marked d n x - lagRelease marked d n (x + 1) =
      2 * lagScale n
    rw [ih (by omega), lagRelease_support marked d n x (.inl (by omega)),
      lagRelease_support marked d n (x + 1) (.inl (by omega))]
    omega

private theorem lagTail_antitone (marked : Nat → Int → Bool) (d n : Nat) {x y : Int}
    (h : x ≤ y) : lagTail marked d n y ≤ lagTail marked d n x := by
  have hk : ∀ k : Nat, lagTail marked d n (x + k) ≤ lagTail marked d n x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have diff := lagTail_difference marked d n (x + (k + 1 : Nat))
      have nn := lagMass_nonneg marked d n (x + (k + 1 : Nat))
      rw [show x + ((k + 1 : Nat) : Int) - 1 = x + (k : Int) by omega] at diff
      omega
  have eq : y = x + (y - x).toNat := by omega
  rw [eq]
  exact hk (y - x).toNat

private theorem lagTail_bounds (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    0 ≤ lagTail marked d n x ∧ lagTail marked d n x ≤ lagScale n := by
  constructor
  · have h1 := lagTail_antitone marked d n (Int.le_max_left x ((d + n : Nat) : Int))
    have hge : ((d + n : Nat) : Int) ≤ max x ((d + n : Nat) : Int) := Int.le_max_right _ _
    rw [lagTail_right_zero marked d n _ hge] at h1
    exact h1
  · have h2 := lagTail_antitone marked d n (Int.min_le_left x (-((d + n : Nat) : Int) - 1))
    have hlt : min x (-((d + n : Nat) : Int) - 1) < -((d + n : Nat) : Int) :=
      Int.lt_of_le_of_lt (Int.min_le_right _ _) (by omega)
    rw [lagTail_left_full marked d n _ hlt] at h2
    exact h2

private theorem lineSum_zero (start : Int) (len : Nat) :
    lineSum (fun _ => 0) start len = 0 := by
  induction len with
  | zero => rfl
  | succ n ih => rw [lineSum, ih]; decide

private theorem lineSum_congr {f g : Int → Int} (start : Int) (len : Nat)
    (h : ∀ i < len, f (start + i) = g (start + i)) :
    lineSum f start len = lineSum g start len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    rw [lineSum, lineSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem lineSum_add (f g : Int → Int) (start : Int) (len : Nat) :
    lineSum (fun x => f x + g x) start len = lineSum f start len + lineSum g start len := by
  induction len with
  | zero => simp [lineSum]
  | succ len ih => rw [lineSum, lineSum, lineSum, ih]; omega

private theorem lineSum_sub (f g : Int → Int) (start : Int) (len : Nat) :
    lineSum (fun x => f x - g x) start len = lineSum f start len - lineSum g start len := by
  induction len with
  | zero => simp [lineSum]
  | succ len ih => rw [lineSum, lineSum, lineSum, ih]; omega

private theorem lineSum_mul_left (c : Int) (f : Int → Int) (start : Int) (len : Nat) :
    lineSum (fun x => c * f x) start len = c * lineSum f start len := by
  induction len with
  | zero => simp [lineSum]
  | succ len ih => rw [lineSum, lineSum, ih]; grind

private theorem lineSum_le {f g : Int → Int} (start : Int) (len : Nat)
    (h : ∀ x, start ≤ x → x < start + len → f x ≤ g x) :
    lineSum f start len ≤ lineSum g start len := by
  induction len with
  | zero => simp [lineSum]
  | succ len ih =>
    rw [lineSum, lineSum]
    have h1 := ih (fun x lo hi => h x lo (by omega))
    have h2 := h (start + len) (by omega) (by omega)
    omega

private theorem lineSum_nonneg {f : Int → Int} (start : Int) (len : Nat)
    (h : ∀ i < len, 0 ≤ f (start + i)) : 0 ≤ lineSum f start len := by
  induction len with
  | zero => simp [lineSum]
  | succ n ih =>
    rw [lineSum]
    exact Int.add_nonneg (ih (fun i hi => h i (by omega))) (h n (by omega))

private theorem lineSum_telescope (F : Int → Int) (start : Int) (len : Nat) :
    lineSum (fun x => F x - F (x + 1)) start len = F start - F (start + len) := by
  induction len with
  | zero => simp [lineSum]
  | succ len ih =>
    rw [lineSum, ih, show start + ((len + 1 : Nat) : Int) = start + len + 1 by omega]
    omega

private theorem lineSum_const (c : Int) (start : Int) (len : Nat) :
    lineSum (fun _ => c) start len = (len : Int) * c := by
  induction len with
  | zero => simp [lineSum]
  | succ len ih => rw [lineSum, ih]; grind

private theorem lineSum_append (f : Int → Int) (start : Int) (m n : Nat) :
    lineSum f start (m + n) = lineSum f start m + lineSum f (start + m) n := by
  induction n with
  | zero => simp [lineSum]
  | succ n ih =>
    rw [show m + (n + 1) = m + n + 1 by omega, lineSum, lineSum, ih,
      show start + ((m + n : Nat) : Int) = start + m + n by omega]
    omega

private theorem lagSquareBudget_nonneg (marked : Nat → Int → Bool) (d R N : Nat) :
    0 ≤ lagSquareBudget marked d R N := by
  induction N with
  | zero => simp [lagSquareBudget]
  | succ n ih =>
    rw [lagSquareBudget]
    have hsum : 0 ≤ lineSum (fun x => lagRelease marked d n x * lagRelease marked d n x)
        (-(R : Int)) (2 * R) :=
      lineSum_nonneg _ _ (fun _ _ => sq_nonneg _)
    omega

/-! ### Section 2: Single-column Lorenz linearization, single-site projection, and periodicity equivalence -/

private theorem lorenzPhi_diff_eq_tail (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lorenzPhi marked d n (x - 1) - lorenzPhi marked d n x = lagTail marked d n (x - 1) := by
  induction n with
  | zero =>
    unfold lorenzPhi lagTail
    have aux (c : Int) :
        max 0 (c - (x - 1)) - max 0 (c - x) = if x - 1 < c then 1 else 0 := by
      by_cases h : x - 1 < c
      · simp only [h, ite_true]
        rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega)]
        omega
      · simp only [h, ite_false]
        rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
        omega
    have h1 := aux (-(d : Int))
    have h2 := aux (d : Int)
    omega
  | succ n ih =>
    change (2 * lorenzPhi marked d n (x - 1) + lagRelease marked d n (x - 1)) -
      (2 * lorenzPhi marked d n x + lagRelease marked d n x) =
      2 * lagTail marked d n (x - 1) + lagRelease marked d n (x - 1) -
        lagRelease marked d n (x - 1 + 1)
    rw [show x - 1 + 1 = x by omega]
    omega

private theorem lorenzPhi_second_diff_eq_mass (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lorenzPhi marked d n (x - 1) + lorenzPhi marked d n (x + 1) - 2 * lorenzPhi marked d n x =
      lagMass marked d n x := by
  have h1 := lorenzPhi_diff_eq_tail marked d n x
  have h2 := lorenzPhi_diff_eq_tail marked d n (x + 1)
  rw [show x + 1 - 1 = x by omega] at h2
  have h3 := lagTail_difference marked d n x
  omega

private theorem lorenzPhi_step (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lorenzPhi marked d (n + 1) x =
      if marked n x then lorenzPhi marked d n (x - 1) + lorenzPhi marked d n (x + 1)
      else 2 * lorenzPhi marked d n x := by
  have h := lorenzPhi_second_diff_eq_mass marked d n x
  change 2 * lorenzPhi marked d n x + lagRelease marked d n x = _
  cases m : marked n x <;> simp [lagRelease, m] <;> omega

private theorem lorenzPhi_zero_eq_two_Phi0 (marked : Nat → Int → Bool) (n : Nat) (x : Int) :
    lorenzPhi marked 0 n x = 2 * lorenzPhi0 marked n x := by
  induction n generalizing x with
  | zero =>
    unfold lorenzPhi lorenzPhi0
    simp
    omega
  | succ n ih =>
    rw [lorenzPhi_step, lorenzPhi0, ih (x - 1), ih (x + 1), ih x]
    cases marked n x <;> simp <;> omega

private theorem lorenzPhi_right_zero (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (edge : ((d + n : Nat) : Int) ≤ x) : lorenzPhi marked d n x = 0 := by
  induction n with
  | zero =>
    unfold lorenzPhi
    rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
    decide
  | succ n ih =>
    change 2 * lorenzPhi marked d n x + lagRelease marked d n x = 0
    rw [ih (by omega), lagRelease_support marked d n x (.inr (by omega))]
    decide

private theorem lorenzPhi_left_linear (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (edge : x ≤ -((d + n : Nat) : Int)) : lorenzPhi marked d n x = lagScale n * (-x) := by
  induction n with
  | zero =>
    unfold lorenzPhi
    rw [show lagScale 0 = 2 by rfl]
    rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega)]
    omega
  | succ n ih =>
    change 2 * lorenzPhi marked d n x + lagRelease marked d n x = 2 * lagScale n * (-x)
    rw [ih (by omega), lagRelease_support marked d n x (.inl (by omega))]
    grind

private theorem mass_Phi_point_step (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    lagMass marked d (n + 1) x * lorenzPhi marked d (n + 1) x =
      4 * (lagMass marked d n x * lorenzPhi marked d n x) + 2 * lagPointCost marked d n x +
        (2 * lagRelease marked d n (x - 1) * lorenzPhi marked d n x -
          2 * lagRelease marked d n x * lorenzPhi marked d n (x - 1) +
          lagRelease marked d n (x - 1) * lagRelease marked d n x) -
        (2 * lagRelease marked d n x * lorenzPhi marked d n (x + 1) -
          2 * lagRelease marked d n (x + 1) * lorenzPhi marked d n x +
          lagRelease marked d n x * lagRelease marked d n (x + 1)) := by
  have hstep : lorenzPhi marked d (n + 1) x =
      2 * lorenzPhi marked d n x + lagRelease marked d n x := rfl
  have hm := lagMass_step marked d n x
  have hsd := lorenzPhi_second_diff_eq_mass marked d n x
  have ham := lagRelease_mul_mass marked d n x
  unfold lagPointCost
  rw [hstep, hm]
  grind

private theorem boxCost_eq_two_mass_Phi (marked : Nat → Int → Bool) (d R N : Nat)
    (fit : d + N ≤ R) :
    lagBoxCost marked d R N + (d : Int) * lagWeight N =
      2 * lineSum (fun x => lagMass marked d N x * lorenzPhi marked d N x) (-(R : Int)) (2 * R) := by
  induction N with
  | zero =>
    unfold lagBoxCost lagCumulative lagWeight
    simp only [Int.zero_add]
    have hsplit : lineSum (fun x => lagMass marked d 0 x * lorenzPhi marked d 0 x) (-(R : Int)) (2 * R) =
        lineSum (fun x => if x = -(d : Int) then 2 * (d : Int) else 0) (-(R : Int)) (2 * R) := by
      refine lineSum_congr _ _ (fun i _ => ?_)
      generalize -(R : Int) + (i : Int) = x; unfold lagMass lorenzPhi
      by_cases hneg : x = -(d : Int)
      · subst hneg; by_cases hd : d = 0
        · subst hd; simp
        · simp [show -(d : Int) ≠ (d : Int) by omega]; rw [Int.max_eq_right (by omega)]; omega
      · by_cases hpos : x = (d : Int)
        · subst hpos; simp [hneg, Int.max_eq_left (by omega : -(d : Int) - (d : Int) ≤ 0)]
        · simp [hneg, hpos]
    have hpoint : ∀ (start : Int) (len : Nat) (t v : Int),
        lineSum (fun x => if x = t then v else 0) start len =
          if start ≤ t ∧ t < start + len then v else 0 := by
      intro start len t v; induction len with
      | zero => simp [lineSum]; intro h1 h2; omega
      | succ len ih => rw [lineSum, ih]; split <;> split <;> split <;> omega
    rw [hsplit, hpoint]; by_cases hd : d = 0
    · subst hd; simp
    · split <;> omega
  | succ n ih =>
    have prev := ih (by omega)
    let F : Int → Int := fun x =>
      2 * lagRelease marked d n (x - 1) * lorenzPhi marked d n x -
        2 * lagRelease marked d n x * lorenzPhi marked d n (x - 1) +
        lagRelease marked d n (x - 1) * lagRelease marked d n x
    have hcongr : lineSum (fun x => lagMass marked d (n + 1) x * lorenzPhi marked d (n + 1) x) (-(R : Int)) (2 * R) =
        lineSum (fun x => (4 * (lagMass marked d n x * lorenzPhi marked d n x) +
          2 * lagPointCost marked d n x) + (F x - F (x + 1))) (-(R : Int)) (2 * R) := by
      refine lineSum_congr _ _ (fun i _ => ?_)
      have h := mass_Phi_point_step marked d n (-(R : Int) + (i : Int))
      dsimp [F]; rw [show -(R : Int) + (i : Int) + 1 - 1 = -(R : Int) + (i : Int) by omega]; omega
    have hsum : lineSum (fun x => lagMass marked d (n + 1) x * lorenzPhi marked d (n + 1) x) (-(R : Int)) (2 * R) =
        4 * lineSum (fun x => lagMass marked d n x * lorenzPhi marked d n x) (-(R : Int)) (2 * R) +
          2 * lagCost marked d (-(R : Int)) (2 * R) n + (F (-(R : Int)) - F (-(R : Int) + ((2 * R : Nat) : Int))) := by
      rw [hcongr, lineSum_add, lineSum_add, lineSum_mul_left, lineSum_mul_left, lineSum_telescope]; rfl
    have hFL : F (-(R : Int)) = 0 := by
      dsimp [F]
      rw [lagRelease_support marked d n (-(R : Int) - 1) (.inl (by omega)),
        lagRelease_support marked d n (-(R : Int)) (.inl (by omega))]; simp
    have hFR : F (-(R : Int) + ((2 * R : Nat) : Int)) = 0 := by
      rw [show -(R : Int) + ((2 * R : Nat) : Int) = (R : Int) by omega]; dsimp [F]
      rw [lagRelease_support marked d n (R : Int) (.inr (by omega)),
        lorenzPhi_right_zero marked d n (R : Int) (by omega)]; simp
    rw [hFL, hFR, Int.sub_self, Int.add_zero] at hsum
    unfold lagBoxCost at prev ⊢; rw [lagCumulative, lagWeight]; grind

private theorem squareBudget_le_boxCost (marked : Nat → Int → Bool) (d R N : Nat) :
    lagSquareBudget marked d R N ≤ lagBoxCost marked d R N := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have hstep : lineSum (fun x => lagRelease marked d n x * lagRelease marked d n x) (-(R : Int)) (2 * R) ≤
        lagCost marked d (-(R : Int)) (2 * R) n := by
      unfold lagCost; apply lineSum_le; intro x _ _; unfold lagPointCost
      have := Int.mul_nonneg (lagRelease_nonneg marked d n x) (lagRelease_nonneg marked d n (x + 1)); omega
    unfold lagBoxCost at ih ⊢; rw [lagSquareBudget, lagCumulative]; omega

private theorem boxCost_le_two_squareBudget (marked : Nat → Int → Bool) (d R N : Nat)
    (fit : d + N ≤ R) :
    lagBoxCost marked d R N ≤ 2 * lagSquareBudget marked d R N := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    let sq : Int → Int := fun x => lagRelease marked d n x * lagRelease marked d n x
    have h1 : lineSum (fun x => 2 * lagPointCost marked d n x) (-(R : Int)) (2 * R) ≤
        lineSum (fun x => 4 * sq x + (-sq x - -sq (x + 1))) (-(R : Int)) (2 * R) := by
      apply lineSum_le; intro x _ _; unfold lagPointCost; dsimp [sq]
      have := sq_nonneg (lagRelease marked d n x - lagRelease marked d n (x + 1)); grind
    rw [lineSum_mul_left, lineSum_add, lineSum_mul_left, lineSum_telescope] at h1
    have hL : sq (-(R : Int)) = 0 := by dsimp [sq]; rw [lagRelease_support marked d n _ (.inl (by omega))]; simp
    have hR : sq (-(R : Int) + ((2 * R : Nat) : Int)) = 0 := by
      rw [show -(R : Int) + ((2 * R : Nat) : Int) = (R : Int) by omega]
      dsimp [sq]; rw [lagRelease_support marked d n _ (.inr (by omega))]; simp
    rw [hL, hR] at h1
    have prev := ih (by omega); unfold lagBoxCost at prev ⊢; rw [lagSquareBudget, lagCumulative]; unfold lagCost; dsimp [sq] at h1; omega

private theorem lorenzPhi_sub_init_eq_localTime (marked : Nat → Int → Bool) (d N : Nat) (x : Int) :
    lorenzPhi marked d N x - lagPow2 N * lorenzPhi marked d 0 x = lagLocalTime marked d N x := by
  induction N with
  | zero => simp [lagPow2, lagLocalTime]
  | succ n ih =>
    change (2 * lorenzPhi marked d n x + lagRelease marked d n x) -
      (2 * lagPow2 n) * lorenzPhi marked d 0 x =
      2 * lagLocalTime marked d n x + lagRelease marked d n x
    grind

private theorem lorenzPhi_between_two_Phi0 (marked : Nat → Int → Bool) (d N : Nat) (x : Int) :
    2 * lorenzPhi0 marked N x ≤ lorenzPhi marked d N x ∧
      lorenzPhi marked d N x ≤ 2 * lorenzPhi0 marked N x + (d : Int) * lagPow2 N := by
  induction N generalizing x with
  | zero =>
    unfold lorenzPhi lorenzPhi0 lagPow2
    constructor <;> omega
  | succ n ih =>
    rw [lorenzPhi_step, lorenzPhi0, lagPow2]
    have l := ih (x - 1)
    have r := ih (x + 1)
    have c := ih x
    cases marked n x <;> simp <;> grind

private theorem lorenzPhi0_sub_init_bounds (marked : Nat → Int → Bool) (N : Nat) (x : Int) :
    0 ≤ lorenzPhi0 marked N x - lagPow2 N * max 0 (-x) ∧
      lorenzPhi0 marked N x - lagPow2 N * max 0 (-x) ≤ lorenzPhi0 marked N 0 := by
  constructor
  · induction N generalizing x with
    | zero => simp [lorenzPhi0, lagPow2]
    | succ n ih =>
      rw [lorenzPhi0, lagPow2]
      have l := ih (x - 1); have r := ih (x + 1); have c := ih x; have hpos := lagPow2_pos n
      have hmul := Int.mul_le_mul_of_nonneg_left (show 2 * max 0 (-x) ≤ max 0 (-(x - 1)) + max 0 (-(x + 1)) by omega) (by omega : 0 ≤ lagPow2 n)
      cases marked n x <;> simp <;> grind
  · have hwalk_pos : ∀ k : Nat, lorenzPhi0 marked N (k : Int) - lagPow2 N * max 0 (-(k : Int)) ≤ lorenzPhi0 marked N 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hd := lorenzPhi_diff_eq_tail marked 0 N ((k : Int) + 1)
        rw [lorenzPhi_zero_eq_two_Phi0, lorenzPhi_zero_eq_two_Phi0, show (k : Int) + 1 - 1 = (k : Int) by omega] at hd
        have hb := (lagTail_bounds marked 0 N (k : Int)).1
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, Int.max_eq_left (by omega), Int.mul_zero, Int.sub_zero]
        rw [Int.max_eq_left (by omega), Int.mul_zero, Int.sub_zero] at ih; omega
    have hwalk_neg : ∀ k : Nat, lorenzPhi0 marked N (-(k : Int)) - lagPow2 N * max 0 (-(-(k : Int))) ≤ lorenzPhi0 marked N 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hd := lorenzPhi_diff_eq_tail marked 0 N (-(k : Int))
        rw [lorenzPhi_zero_eq_two_Phi0, lorenzPhi_zero_eq_two_Phi0] at hd
        have hb := (lagTail_bounds marked 0 N (-(k : Int) - 1)).2; rw [lagScale_eq_two_pow2] at hb
        rw [show -((k + 1 : Nat) : Int) = -(k : Int) - 1 by omega, Int.max_eq_right (by omega)]
        rw [Int.max_eq_right (by omega)] at ih; grind
    by_cases hx : 0 ≤ x
    · rw [show x = (x.toNat : Int) by omega]; exact hwalk_pos x.toNat
    · rw [show x = -((-x).toNat : Int) by omega]; exact hwalk_neg (-x).toNat

private theorem lagMass_total_sum (marked : Nat → Int → Bool) (d R N : Nat) (fit : d + N ≤ R) :
    lineSum (lagMass marked d N) (-(R : Int)) (2 * R + 1) = lagScale N := by
  have hcongr :
      lineSum (lagMass marked d N) (-(R : Int)) (2 * R + 1) =
        lineSum (fun x => lagTail marked d N (x - 1) - lagTail marked d N x)
          (-(R : Int)) (2 * R + 1) :=
    lineSum_congr _ _ (fun i _ => (lagTail_difference marked d N _).symm)
  rw [hcongr]
  have htel :
      lineSum (fun x => lagTail marked d N (x - 1) - lagTail marked d N x)
          (-(R : Int)) (2 * R + 1) =
        lagTail marked d N (-(R : Int) - 1) -
          lagTail marked d N (-(R : Int) + ((2 * R + 1 : Nat) : Int) - 1) := by
    have ht := lineSum_telescope (fun x => lagTail marked d N (x - 1)) (-(R : Int)) (2 * R + 1)
    have hc :
        lineSum (fun x => lagTail marked d N (x - 1) - lagTail marked d N x)
            (-(R : Int)) (2 * R + 1) =
          lineSum (fun x => lagTail marked d N (x - 1) - lagTail marked d N ((x + 1) - 1))
            (-(R : Int)) (2 * R + 1) :=
      lineSum_congr _ _ (fun i _ => by rw [show -(R : Int) + (i : Int) + 1 - 1 = -(R : Int) + (i : Int) by omega])
    rw [hc, ht]
  rw [htel, show -(R : Int) + ((2 * R + 1 : Nat) : Int) - 1 = (R : Int) by omega]
  rw [lagTail_left_full marked d N (-(R : Int) - 1) (by omega),
    lagTail_right_zero marked d N (R : Int) (by omega)]
  omega

private theorem lagMass_first_moment_zero (marked : Nat → Int → Bool) (d R N : Nat)
    (fit : d + N ≤ R) :
    lineSum (fun x => x * lagMass marked d N x) (-(R : Int)) (2 * R + 1) = 0 := by
  let F : Int → Int := fun x => x * lagTail marked d N (x - 1) + lorenzPhi marked d N x
  have hcongr :
      lineSum (fun x => x * lagMass marked d N x) (-(R : Int)) (2 * R + 1) =
        lineSum (fun x => F x - F (x + 1)) (-(R : Int)) (2 * R + 1) := by
    refine lineSum_congr _ _ (fun i _ => ?_)
    generalize -(R : Int) + (i : Int) = x
    have ht := lagTail_difference marked d N x
    have hp := lorenzPhi_diff_eq_tail marked d N (x + 1)
    rw [show x + 1 - 1 = x by omega] at hp
    dsimp [F]
    rw [show x + 1 - 1 = x by omega, ← ht]
    have hpx : lorenzPhi marked d N (x + 1) = lorenzPhi marked d N x - lagTail marked d N x := by
      omega
    rw [hpx]
    grind
  rw [hcongr, lineSum_telescope, show -(R : Int) + ((2 * R + 1 : Nat) : Int) = (R : Int) + 1 by omega]
  dsimp [F]
  rw [show (R : Int) + 1 - 1 = (R : Int) by omega]
  rw [lagTail_left_full marked d N (-(R : Int) - 1) (by omega),
    lorenzPhi_left_linear marked d N (-(R : Int)) (by omega),
    lagTail_right_zero marked d N (R : Int) (by omega),
    lorenzPhi_right_zero marked d N ((R : Int) + 1) (by omega)]
  grind

private theorem lagMass_pos_part_sum (marked : Nat → Int → Bool) (d R N : Nat) (fit : d + N ≤ R) :
    lineSum (fun x => max 0 x * lagMass marked d N x) (-(R : Int)) (2 * R + 1) = lorenzPhi marked d N 0 := by
  let F : Int → Int := fun x => max 0 x * lagTail marked d N (x - 1) +
    (if 0 ≤ x then lorenzPhi marked d N x else lorenzPhi marked d N 0)
  have hcongr : lineSum (fun x => max 0 x * lagMass marked d N x) (-(R : Int)) (2 * R + 1) =
      lineSum (fun x => F x - F (x + 1)) (-(R : Int)) (2 * R + 1) := by
    refine lineSum_congr _ _ (fun i _ => ?_); generalize -(R : Int) + (i : Int) = x
    have ht := lagTail_difference marked d N x
    have hp := lorenzPhi_diff_eq_tail marked d N (x + 1); rw [show x + 1 - 1 = x by omega] at hp
    dsimp [F]; rw [show x + 1 - 1 = x by omega]
    by_cases hx : 0 ≤ x
    · simp only [hx, show 0 ≤ x + 1 by omega, ite_true]
      rw [Int.max_eq_right hx, Int.max_eq_right (by omega), ← ht,
        show lorenzPhi marked d N (x + 1) = lorenzPhi marked d N x - lagTail marked d N x by omega]; grind
    · by_cases hx1 : x = -1
      · subst hx1; rw [Int.max_eq_left (by omega : (-1 : Int) ≤ 0)]; simp
      · simp only [hx, show ¬ 0 ≤ x + 1 by omega, ite_false]
        rw [Int.max_eq_left (by omega : x ≤ 0), Int.max_eq_left (by omega : x + 1 ≤ 0)]; simp
  rw [hcongr, lineSum_telescope, show -(R : Int) + ((2 * R + 1 : Nat) : Int) = (R : Int) + 1 by omega]
  dsimp [F]; rw [show (R : Int) + 1 - 1 = (R : Int) by omega,
    lagTail_right_zero marked d N (R : Int) (by omega), lorenzPhi_right_zero marked d N ((R : Int) + 1) (by omega)]
  by_cases hR : R = 0
  · subst hR; simp
  · simp [hR, show (0 : Int) ≤ (R : Int) + 1 by omega]; rw [Int.max_eq_left (by omega : -(R : Int) ≤ 0)]; simp

private theorem lagMass_neg_part_sum (marked : Nat → Int → Bool) (d R N : Nat) (fit : d + N ≤ R) :
    lineSum (fun x => max 0 (-x) * lagMass marked d N x) (-(R : Int)) (2 * R + 1) = lorenzPhi marked d N 0 := by
  have h1 := lagMass_pos_part_sum marked d R N fit
  have h2 := lagMass_first_moment_zero marked d R N fit
  have h3 : lineSum (fun x => max 0 x * lagMass marked d N x - max 0 (-x) * lagMass marked d N x)
      (-(R : Int)) (2 * R + 1) = lineSum (fun x => x * lagMass marked d N x) (-(R : Int)) (2 * R + 1) := by
    refine lineSum_congr _ _ (fun i _ => ?_); generalize -(R : Int) + (i : Int) = x
    by_cases hx : 0 ≤ x
    · rw [Int.max_eq_right hx, Int.max_eq_left (by omega : -x ≤ 0)]; simp
    · rw [Int.max_eq_left (by omega : x ≤ 0), Int.max_eq_right (by omega : 0 ≤ -x)]; grind
  rw [lineSum_sub, h1, h2] at h3; omega

private theorem lorenzPhi_support_line_ge (marked : Nat → Int → Bool) (d N : Nat) (x : Int) :
    lorenzPhi marked d N 0 - lagTail marked d N 0 * x ≤ lorenzPhi marked d N x := by
  have hpos : ∀ k : Nat,
      lorenzPhi marked d N 0 - lagTail marked d N 0 * (k : Int) ≤ lorenzPhi marked d N (k : Int) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := lorenzPhi_diff_eq_tail marked d N ((k + 1 : Nat) : Int)
      rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega] at hd
      have ha := lagTail_antitone marked d N (x := 0) (y := (k : Int)) (by omega)
      grind
  have hneg : ∀ k : Nat,
      lorenzPhi marked d N 0 - lagTail marked d N 0 * (-(k : Int)) ≤
        lorenzPhi marked d N (-(k : Int)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := lorenzPhi_diff_eq_tail marked d N (-(k : Int))
      rw [show -(k : Int) - 1 = -((k + 1 : Nat) : Int) by omega] at hd
      have ha := lagTail_antitone marked d N (x := -((k + 1 : Nat) : Int)) (y := 0) (by omega)
      grind
  by_cases hx : 0 ≤ x
  · have eq : x = (x.toNat : Int) := by omega
    rw [eq]; exact hpos x.toNat
  · have eq : x = -((-x).toNat : Int) := by omega
    rw [eq]; exact hneg (-x).toNat

private theorem lorenzPhi_upper_linear (marked : Nat → Int → Bool) (d N : Nat) (x : Int) :
    lorenzPhi marked d N x ≤ lorenzPhi marked d N 0 + lagScale N * max 0 (-x) := by
  have hpos : ∀ k : Nat, lorenzPhi marked d N (k : Int) ≤ lorenzPhi marked d N 0 := by
    intro k
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih =>
      have hd := lorenzPhi_diff_eq_tail marked d N ((k + 1 : Nat) : Int)
      rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega] at hd
      have hb := (lagTail_bounds marked d N (k : Int)).1
      omega
  have hneg : ∀ k : Nat,
      lorenzPhi marked d N (-(k : Int)) ≤ lorenzPhi marked d N 0 + lagScale N * (k : Int) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := lorenzPhi_diff_eq_tail marked d N (-(k : Int))
      rw [show -(k : Int) - 1 = -((k + 1 : Nat) : Int) by omega] at hd
      have hb := (lagTail_bounds marked d N (-((k + 1 : Nat) : Int))).2
      grind
  by_cases hx : 0 ≤ x
  · have eq : x = (x.toNat : Int) := by omega
    rw [eq, Int.max_eq_left (by omega : -(x.toNat : Int) ≤ 0)]
    have := hpos x.toNat
    omega
  · have eq : x = -((-x).toNat : Int) := by omega
    rw [eq, Int.max_eq_right (by omega : 0 ≤ -(-((-x).toNat : Int)))]
    have := hneg (-x).toNat
    grind

private theorem boxCost_localTime_brackets (marked : Nat → Int → Bool) (d R N : Nat)
    (fit : d + N ≤ R) :
    2 * lagLocalTime marked d N 0 * lagScale N ≤ lagBoxCost marked d R N ∧
      lagBoxCost marked d R N ≤ (d : Int) * lagWeight N + 4 * lagLocalTime marked d N 0 * lagScale N := by
  have hbox := boxCost_eq_two_mass_Phi marked d R N fit
  have hsum_ext :
      lineSum (fun x => lagMass marked d N x * lorenzPhi marked d N x) (-(R : Int)) (2 * R + 1) =
        lineSum (fun x => lagMass marked d N x * lorenzPhi marked d N x) (-(R : Int)) (2 * R) := by
    rw [lineSum, show -(R : Int) + ((2 * R : Nat) : Int) = (R : Int) by omega,
      lorenzPhi_right_zero marked d N (R : Int) (by omega)]
    simp
  have htot := lagMass_total_sum marked d R N fit
  have hfm := lagMass_first_moment_zero marked d R N fit
  have hneg := lagMass_neg_part_sum marked d R N fit
  have hloc := lorenzPhi_sub_init_eq_localTime marked d N 0
  have hPhi0_init : lorenzPhi marked d 0 0 = (d : Int) := by
    unfold lorenzPhi
    rw [Int.max_eq_left (by omega : -(d : Int) - 0 ≤ 0),
      Int.max_eq_right (by omega : 0 ≤ (d : Int) - 0)]
    omega
  rw [hPhi0_init] at hloc
  have hsc := lagScale_eq_two_pow2 N
  have hw := lagWeight_eq_scale_sq N
  have hPhi_scale : 2 * lorenzPhi marked d N 0 * lagScale N =
      2 * lagLocalTime marked d N 0 * lagScale N + (d : Int) * lagWeight N := by
    have h1 : lorenzPhi marked d N 0 = lagLocalTime marked d N 0 + lagPow2 N * (d : Int) := by omega
    rw [h1, hw, hsc]; grind
  constructor
  · have hlo :
        lineSum (fun x => lorenzPhi marked d N 0 * lagMass marked d N x -
            lagTail marked d N 0 * (x * lagMass marked d N x)) (-(R : Int)) (2 * R + 1) ≤
          lineSum (fun x => lagMass marked d N x * lorenzPhi marked d N x)
            (-(R : Int)) (2 * R + 1) := by
      apply lineSum_le
      intro x _ _
      have hsup := lorenzPhi_support_line_ge marked d N x
      have hmul := Int.mul_le_mul_of_nonneg_left hsup (lagMass_nonneg marked d N x)
      grind
    rw [lineSum_sub, lineSum_mul_left, lineSum_mul_left, htot, hfm, hsum_ext] at hlo
    have h2 : 2 * (lorenzPhi marked d N 0 * lagScale N) = 2 * lorenzPhi marked d N 0 * lagScale N := by
      grind
    omega
  · have hhi :
        lineSum (fun x => lagMass marked d N x * lorenzPhi marked d N x) (-(R : Int)) (2 * R + 1) ≤
          lineSum (fun x => lorenzPhi marked d N 0 * lagMass marked d N x +
            lagScale N * (max 0 (-x) * lagMass marked d N x)) (-(R : Int)) (2 * R + 1) := by
      apply lineSum_le
      intro x _ _
      have hup := lorenzPhi_upper_linear marked d N x
      have hmul := Int.mul_le_mul_of_nonneg_left hup (lagMass_nonneg marked d N x)
      grind
    rw [lineSum_add, lineSum_mul_left, lineSum_mul_left, htot, hneg, hsum_ext] at hhi
    have h2 : 2 * (lorenzPhi marked d N 0 * lagScale N + lagScale N * lorenzPhi marked d N 0) =
        2 * (2 * lorenzPhi marked d N 0 * lagScale N) := by grind
    have h3 : 2 * (2 * lagLocalTime marked d N 0 * lagScale N) =
        4 * lagLocalTime marked d N 0 * lagScale N := by grind
    omega

private theorem boxCost_Phi0_brackets_mask (marked : Nat → Int → Bool) (d R N : Nat)
    (fit : d + N ≤ R) :
    8 * lorenzPhi0 marked N 0 * lagPow2 N - (d : Int) * lagWeight N ≤ lagBoxCost marked d R N ∧
      lagBoxCost marked d R N ≤ 16 * lorenzPhi0 marked N 0 * lagPow2 N + (d : Int) * lagWeight N := by
  have hb := boxCost_localTime_brackets marked d R N fit
  have hbt := lorenzPhi_between_two_Phi0 marked d N 0
  have hloc := lorenzPhi_sub_init_eq_localTime marked d N 0
  have hPhi0_init : lorenzPhi marked d 0 0 = (d : Int) := by
    unfold lorenzPhi
    rw [Int.max_eq_left (by omega : -(d : Int) - 0 ≤ 0),
      Int.max_eq_right (by omega : 0 ≤ (d : Int) - 0)]
    omega
  rw [hPhi0_init] at hloc
  have hsc := lagScale_eq_two_pow2 N
  have hw := lagWeight_eq_scale_sq N
  have hpos := lagPow2_pos N
  have hsc_pos : 0 ≤ lagScale N := by omega
  constructor
  · have h1 : 2 * lorenzPhi0 marked N 0 - (d : Int) * lagPow2 N ≤ lagLocalTime marked d N 0 := by
      grind
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ 2 * lagScale N)
    have h3 : (2 * lorenzPhi0 marked N 0 - (d : Int) * lagPow2 N) * (2 * lagScale N) =
        8 * lorenzPhi0 marked N 0 * lagPow2 N - (d : Int) * lagWeight N := by
      rw [hw, hsc]; grind
    have h4 : lagLocalTime marked d N 0 * (2 * lagScale N) =
        2 * lagLocalTime marked d N 0 * lagScale N := by grind
    omega
  · have h1 : lagLocalTime marked d N 0 ≤ 2 * lorenzPhi0 marked N 0 := by grind
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ 4 * lagScale N)
    have h3 : (2 * lorenzPhi0 marked N 0) * (4 * lagScale N) =
        16 * lorenzPhi0 marked N 0 * lagPow2 N := by
      rw [hsc]; grind
    have h4 : lagLocalTime marked d N 0 * (4 * lagScale N) =
        4 * lagLocalTime marked d N 0 * lagScale N := by grind
    omega

/-- Single-column Lorenz linearization brackets for `lagSquareBudget` on any spacetime mask
`marked : Nat → Int → Bool`: for all `d + N ≤ R`,
`8 * lorenzPhi0 marked N 0 * lagPow2 N - d * lagWeight N ≤ 2 * lagSquareBudget marked d R N`
and `lagSquareBudget marked d R N ≤ 16 * lorenzPhi0 marked N 0 * lagPow2 N + d * lagWeight N`. -/
theorem squareBudget_Phi0_brackets (marked : Nat → Int → Bool) (d R N : Nat) (fit : d + N ≤ R) :
    8 * lorenzPhi0 marked N 0 * lagPow2 N - (d : Int) * lagWeight N ≤
        2 * lagSquareBudget marked d R N ∧
      lagSquareBudget marked d R N ≤
        16 * lorenzPhi0 marked N 0 * lagPow2 N + (d : Int) * lagWeight N := by
  have hb := boxCost_Phi0_brackets_mask marked d R N fit
  have hlo := boxCost_le_two_squareBudget marked d R N fit
  have hhi := squareBudget_le_boxCost marked d R N
  omega

private theorem localTime_step_lip (marked : Nat → Int → Bool) (d N : Nat) (x : Int) :
    -lagScale N ≤ lagLocalTime marked d N (x - 1) - lagLocalTime marked d N x ∧
      lagLocalTime marked d N (x - 1) - lagLocalTime marked d N x ≤ lagScale N := by
  have h1 := lorenzPhi_sub_init_eq_localTime marked d N (x - 1)
  have h2 := lorenzPhi_sub_init_eq_localTime marked d N x
  have hdN := lorenzPhi_diff_eq_tail marked d N x
  have hd0 := lorenzPhi_diff_eq_tail marked d 0 x
  have hbN := lagTail_bounds marked d N (x - 1)
  have hb0 := lagTail_bounds marked d 0 (x - 1)
  have hsc := lagScale_eq_two_pow2 N
  have hpos := lagPow2_pos N
  have h0lo : 0 ≤ lagPow2 N * lagTail marked d 0 (x - 1) :=
    Int.mul_nonneg (by omega) hb0.1
  have h0hi : lagPow2 N * lagTail marked d 0 (x - 1) ≤ lagScale N := by
    have hm := Int.mul_le_mul_of_nonneg_left hb0.2 (by omega : 0 ≤ lagPow2 N)
    change lagPow2 N * lagTail marked d 0 (x - 1) ≤ lagPow2 N * 2 at hm
    omega
  have hdiff : lagLocalTime marked d N (x - 1) - lagLocalTime marked d N x =
      lagTail marked d N (x - 1) - lagPow2 N * lagTail marked d 0 (x - 1) := by
    grind
  omega

/-- Single-site Lipschitz projection of local time on any spacetime mask
`marked : Nat → Int → Bool`: for any column `x0`,
`|lagLocalTime marked d N x0 - lagLocalTime marked d N 0| ≤ 2 * |x0| * lagPow2 N`. -/
theorem single_site_projection (marked : Nat → Int → Bool) (d N : Nat) (x0 : Int) :
    -(2 * (x0.natAbs : Int) * lagPow2 N) ≤
        lagLocalTime marked d N x0 - lagLocalTime marked d N 0 ∧
      lagLocalTime marked d N x0 - lagLocalTime marked d N 0 ≤
        2 * (x0.natAbs : Int) * lagPow2 N := by
  have hsc := lagScale_eq_two_pow2 N
  have hpos : ∀ k : Nat,
      -((k : Int) * lagScale N) ≤
        lagLocalTime marked d N (k : Int) - lagLocalTime marked d N 0 ∧
      lagLocalTime marked d N (k : Int) - lagLocalTime marked d N 0 ≤
        (k : Int) * lagScale N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := localTime_step_lip marked d N ((k + 1 : Nat) : Int)
      rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega] at hl
      grind
  have hneg : ∀ k : Nat,
      -((k : Int) * lagScale N) ≤
        lagLocalTime marked d N (-(k : Int)) - lagLocalTime marked d N 0 ∧
      lagLocalTime marked d N (-(k : Int)) - lagLocalTime marked d N 0 ≤
        (k : Int) * lagScale N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := localTime_step_lip marked d N (-(k : Int))
      rw [show -(k : Int) - 1 = -((k + 1 : Nat) : Int) by omega] at hl
      grind
  by_cases hx : 0 ≤ x0
  · have eq : x0 = (x0.natAbs : Int) := by omega
    have hb := hpos x0.natAbs
    rw [← eq, hsc] at hb
    rcases hb with ⟨h1, h2⟩
    constructor <;> grind
  · have eq : x0 = -(x0.natAbs : Int) := by omega
    have hb := hneg x0.natAbs
    rw [← eq, hsc] at hb
    rcases hb with ⟨h1, h2⟩
    constructor <;> grind

private theorem lorenzPhi0_growth_bound (marked : Nat → Int → Bool) (n : Nat) (x : Int) :
    lorenzPhi0 marked n x ≤ lagPow2 n * (max 0 (-x) + (n : Int)) := by
  induction n generalizing x with
  | zero => simp [lorenzPhi0, lagPow2]
  | succ n ih =>
    rw [lorenzPhi0, lagPow2]
    have l := ih (x - 1)
    have r := ih (x + 1)
    have c := ih x
    have hpos := lagPow2_pos n
    have htri : max 0 (-(x - 1)) + max 0 (-(x + 1)) ≤ 2 * max 0 (-x) + 2 := by omega
    cases marked n x <;> simp
    · grind
    · have hm := Int.mul_le_mul_of_nonneg_left htri (by omega : 0 ≤ lagPow2 n)
      grind

private theorem lorenzPhi0_bounded_of_silent (marked : Nat → Int → Bool)
    (y : Int) (T : Nat) (silent : ∀ t ≥ T, marked t y = false) :
    ∃ C : Nat, ∀ N : Nat, lorenzPhi0 marked N 0 ≤ (C : Int) * lagPow2 N := by
  let B : Int := (T : Int) + (y.natAbs : Int)
  have hbarrier : ∀ k : Nat, ∀ x : Int,
      lorenzPhi0 marked (T + k) x ≤ lagPow2 (T + k) * (max 0 (y - x) + B) := by
    intro k
    induction k with
    | zero =>
      intro x
      have hg := lorenzPhi0_growth_bound marked T x
      have hpos := lagPow2_pos T
      have hcmp : max 0 (-x) + (T : Int) ≤ max 0 (y - x) + B := by dsimp [B]; omega
      exact Int.le_trans hg (Int.mul_le_mul_of_nonneg_left hcmp (by omega))
    | succ k ih =>
      intro x
      rw [← Nat.add_assoc, lorenzPhi0, lagPow2]
      by_cases hxy : x = y
      · subst hxy
        rw [silent (T + k) (by omega)]
        simp
        have hc := ih x
        grind
      · have hlin : max 0 (y - (x - 1)) + max 0 (y - (x + 1)) = 2 * max 0 (y - x) := by omega
        have l := ih (x - 1)
        have r := ih (x + 1)
        have c := ih x
        cases marked (T + k) x <;> simp
        · grind
        · have hsum : lagPow2 (T + k) * (max 0 (y - (x - 1)) + B) +
              lagPow2 (T + k) * (max 0 (y - (x + 1)) + B) =
              2 * lagPow2 (T + k) * (max 0 (y - x) + B) := by
            have := Int.mul_add (lagPow2 (T + k)) (max 0 (y - (x - 1)) + B)
              (max 0 (y - (x + 1)) + B)
            grind
          omega
  refine ⟨T + 2 * y.natAbs, ?_⟩
  intro N
  have hpos := lagPow2_pos N
  by_cases hN : N ≤ T
  · have hg := lorenzPhi0_growth_bound marked N 0
    simp at hg
    have hcmp : (N : Int) ≤ ((T + 2 * y.natAbs : Nat) : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hcmp (by omega : 0 ≤ lagPow2 N)
    grind
  · have h := hbarrier (N - T) 0
    rw [show T + (N - T) = N by omega] at h
    have hcmp : max 0 (y - 0) + B ≤ ((T + 2 * y.natAbs : Nat) : Int) := by dsimp [B]; omega
    have hm := Int.mul_le_mul_of_nonneg_left hcmp (by omega : 0 ≤ lagPow2 N)
    grind

private theorem lagMass_wait_mono (marked : Nat → Int → Bool) (d : Nat) (x : Int)
    (n0 k : Nat) (wait : ∀ j < k, marked (n0 + j) x = false) :
    lagPow2 k * lagMass marked d n0 x ≤ lagMass marked d (n0 + k) x := by
  induction k with
  | zero => simp [lagPow2]
  | succ k ih =>
    have prev := ih (fun j hj => wait j (by omega))
    have hstep := lagMass_step marked d (n0 + k) x
    have hsilent := wait k (by omega)
    have hl := lagRelease_nonneg marked d (n0 + k) (x - 1)
    have hr := lagRelease_nonneg marked d (n0 + k) (x + 1)
    have hax : lagRelease marked d (n0 + k) x = 0 := by simp [lagRelease, hsilent]
    rw [← Nat.add_assoc, hstep, hax, lagPow2]
    grind

private theorem localTime_mono_step (marked : Nat → Int → Bool) (d : Nat) (x : Int)
    (n0 k : Nat) :
    lagPow2 k * lagLocalTime marked d n0 x ≤ lagLocalTime marked d (n0 + k) x := by
  induction k with
  | zero => simp [lagPow2]
  | succ k ih =>
    rw [← Nat.add_assoc, lagLocalTime, lagPow2]
    have ha := lagRelease_nonneg marked d (n0 + k) x
    grind

private theorem localTime_slab_release (marked : Nat → Int → Bool) (d : Nat) (x : Int)
    (n0 n1 : Nat) (hfire : ∃ t, n0 ≤ t ∧ t < n1 ∧ marked t x = true) :
    lagPow2 (n1 - n0) * lagMass marked d n0 x ≤
      2 * (lagLocalTime marked d n1 x - lagPow2 (n1 - n0) * lagLocalTime marked d n0 x) := by
  have hfirst : ∀ m : Nat, (∃ j < m, marked (n0 + j) x = true) →
      ∃ j < m, marked (n0 + j) x = true ∧ ∀ i < j, marked (n0 + i) x = false := by
    intro m; induction m with
    | zero => rintro ⟨j, hj, _⟩; omega
    | succ m ih =>
      intro hex
      by_cases hprev : ∃ j < m, marked (n0 + j) x = true
      · obtain ⟨j, hj, hf, hw⟩ := ih hprev; exact ⟨j, by omega, hf, hw⟩
      · obtain ⟨j, hj, hf⟩ := hex
        have hjeq : j = m := Classical.byContradiction fun hne => hprev ⟨j, by omega, hf⟩
        rw [hjeq] at hf
        refine ⟨m, by omega, hf, fun i hi => ?_⟩
        cases hm : marked (n0 + i) x
        · rfl
        · exact absurd ⟨i, by omega, hm⟩ hprev
  obtain ⟨t, hlo, hhi, hmt⟩ := hfire
  obtain ⟨j, hj, hmj, hwait⟩ := hfirst (n1 - n0)
    ⟨t - n0, by omega, by rw [show n0 + (t - n0) = t by omega]; exact hmt⟩
  have hmass := lagMass_wait_mono marked d x n0 j hwait
  have h1 := localTime_mono_step marked d x n0 j
  have h2 : 2 * lagLocalTime marked d (n0 + j) x + lagMass marked d (n0 + j) x =
      lagLocalTime marked d (n0 + j + 1) x := by rw [lagLocalTime]; simp [lagRelease, hmj]
  have h3 := localTime_mono_step marked d x (n0 + j + 1) (n1 - (n0 + j + 1))
  rw [show n0 + j + 1 + (n1 - (n0 + j + 1)) = n1 by omega] at h3
  have hsc1 : 2 * lagPow2 (n1 - (n0 + j + 1)) * lagPow2 j = lagPow2 (n1 - n0) := by
    rw [Int.mul_assoc, ← lagPow2_add, show n1 - (n0 + j + 1) + j = n1 - n0 - 1 by omega,
      show 2 * lagPow2 (n1 - n0 - 1) = lagPow2 ((n1 - n0 - 1) + 1) from rfl,
      show n1 - n0 - 1 + 1 = n1 - n0 by omega]
  have hpos := lagPow2_pos (n1 - (n0 + j + 1))
  have hmul1 := Int.mul_le_mul_of_nonneg_left hmass (by omega : 0 ≤ 2 * lagPow2 (n1 - (n0 + j + 1)))
  have hmul2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ 2 * lagPow2 (n1 - (n0 + j + 1)))
  have hmul3 : 2 * lagPow2 (n1 - (n0 + j + 1)) * lagLocalTime marked d (n0 + j + 1) x ≤
      2 * lagLocalTime marked d n1 x := by
    have := Int.mul_le_mul_of_nonneg_left h3 (by omega : 0 ≤ (2 : Int)); grind
  have hcomb : 2 * lagPow2 (n1 - (n0 + j + 1)) * lagLocalTime marked d (n0 + j + 1) x =
      2 * (2 * lagPow2 (n1 - (n0 + j + 1)) * lagLocalTime marked d (n0 + j) x) +
        2 * lagPow2 (n1 - (n0 + j + 1)) * lagMass marked d (n0 + j) x := by rw [← h2]; grind
  rw [← Int.mul_assoc, hsc1] at hmul1 hmul2; omega

private theorem lagMass_box_tightness (marked : Nat → Int → Bool) (C R n : Nat)
    (hC : lorenzPhi0 marked n 0 ≤ (C : Int) * lagPow2 n) (hR : 4 * C + 1 ≤ R) :
    lagPow2 n ≤ lineSum (lagMass marked 0 n) (-(R : Int) + 1) (2 * R - 1) := by
  let B : Nat := max R (n + 1)
  have htot := lagMass_total_sum marked 0 B n (by dsimp [B]; omega)
  have hpos_sum := lagMass_pos_part_sum marked 0 B n (by dsimp [B]; omega)
  have hneg := lagMass_neg_part_sum marked 0 B n (by dsimp [B]; omega)
  have habs_sum : lineSum (fun x => (x.natAbs : Int) * lagMass marked 0 n x) (-(B : Int)) (2 * B + 1) =
      4 * lorenzPhi0 marked n 0 := by
    have hc := lineSum_congr (-(B : Int)) (2 * B + 1) (f := fun x => (x.natAbs : Int) * lagMass marked 0 n x)
      (g := fun x => max 0 x * lagMass marked 0 n x + max 0 (-x) * lagMass marked 0 n x)
      (fun i _ => by have h : ((-(B : Int) + (i : Int)).natAbs : Int) = max 0 (-(B : Int) + (i : Int)) + max 0 (-(-(B : Int) + (i : Int))) := by omega
                     grind)
    rw [hc, lineSum_add, hpos_sum, hneg, lorenzPhi_zero_eq_two_Phi0]; omega
  have hout : (R : Int) * lineSum (fun x => if R ≤ x.natAbs then lagMass marked 0 n x else 0) (-(B : Int)) (2 * B + 1) ≤
      lineSum (fun x => (x.natAbs : Int) * lagMass marked 0 n x) (-(B : Int)) (2 * B + 1) := by
    rw [← lineSum_mul_left]; apply lineSum_le; intro x _ _
    have hnn := lagMass_nonneg marked 0 n x
    split
    · next h => exact Int.mul_le_mul_of_nonneg_right (by omega) hnn
    · rw [Int.mul_zero]; exact Int.mul_nonneg (by omega) hnn
  have hsplit : lineSum (lagMass marked 0 n) (-(B : Int)) (2 * B + 1) =
      lineSum (fun x => if R ≤ x.natAbs then lagMass marked 0 n x else 0) (-(B : Int)) (2 * B + 1) +
      lineSum (fun x => if x.natAbs < R then lagMass marked 0 n x else 0) (-(B : Int)) (2 * B + 1) := by
    rw [← lineSum_add]; refine lineSum_congr _ _ (fun i _ => ?_); generalize -(B : Int) + (i : Int) = x
    by_cases h : R ≤ x.natAbs <;> simp [h, show (x.natAbs < R) ↔ ¬ (R ≤ x.natAbs) by omega]
  have hin_eq : lineSum (fun x => if x.natAbs < R then lagMass marked 0 n x else 0) (-(B : Int)) (2 * B + 1) =
      lineSum (lagMass marked 0 n) (-(R : Int) + 1) (2 * R - 1) := by
    let pad : Nat := B - R + 1
    rw [show 2 * B + 1 = pad + (2 * R - 1) + pad by dsimp [pad, B]; omega, lineSum_append, lineSum_append]
    have hzero1 : lineSum (fun x => if x.natAbs < R then lagMass marked 0 n x else 0) (-(B : Int)) pad = 0 := by
      rw [lineSum_congr _ _ (g := fun _ => 0) (fun i hi => ite_eq_right (by dsimp [pad, B] at hi ⊢; omega))]; exact lineSum_zero _ _
    have hzero2 : lineSum (fun x => if x.natAbs < R then lagMass marked 0 n x else 0)
        (-(B : Int) + ((pad + (2 * R - 1) : Nat) : Int)) pad = 0 := by
      rw [lineSum_congr _ _ (g := fun _ => 0) (fun i hi => ite_eq_right (by dsimp [pad, B]; omega))]; exact lineSum_zero _ _
    have hmid : lineSum (fun x => if x.natAbs < R then lagMass marked 0 n x else 0) (-(B : Int) + (pad : Int)) (2 * R - 1) =
        lineSum (lagMass marked 0 n) (-(R : Int) + 1) (2 * R - 1) := by
      rw [show -(B : Int) + (pad : Int) = -(R : Int) + 1 by dsimp [pad, B]; omega]
      exact lineSum_congr _ _ (fun i hi => ite_eq_left (by omega))
    rw [hzero1, hzero2, hmid]; omega
  rw [htot, hin_eq] at hsplit; rw [habs_sum] at hout
  have hsc := lagScale_eq_two_pow2 n; have hpos := lagPow2_pos n
  have h4C : 4 * lorenzPhi0 marked n 0 ≤ (R : Int) * lagPow2 n := by
    have := Int.mul_le_mul_of_nonneg_right (show 4 * (C : Int) ≤ (R : Int) by omega) (by omega : 0 ≤ lagPow2 n); grind
  have hR_in : (R : Int) * lagPow2 n ≤ (R : Int) * lineSum (lagMass marked 0 n) (-(R : Int) + 1) (2 * R - 1) := by
    have h1 := Int.le_trans hout h4C
    have h2 : (R : Int) * lagScale n =
        (R : Int) * lineSum (fun x => if R ≤ x.natAbs then lagMass marked 0 n x else 0) (-(B : Int)) (2 * B + 1) +
        (R : Int) * lineSum (lagMass marked 0 n) (-(R : Int) + 1) (2 * R - 1) := by rw [hsplit]; grind
    rw [hsc] at h2; grind
  apply Classical.byContradiction; intro hlt
  have := Int.mul_pos (show 0 < (R : Int) by omega)
    (by omega : 0 < lagPow2 n - lineSum (lagMass marked 0 n) (-(R : Int) + 1) (2 * R - 1)); grind

private theorem next_slab_exists (marked : Nat → Int → Bool) (start : Int) (len n0 : Nat)
    (active : ∀ x : Int, start ≤ x → x < start + len → ∀ T : Nat, ∃ t ≥ T, marked t x = true) :
    ∃ n1 : Nat, n0 < n1 ∧ ∀ x : Int, start ≤ x → x < start + len →
      ∃ t, n0 ≤ t ∧ t < n1 ∧ marked t x = true := by
  induction len with
  | zero => exact ⟨n0 + 1, by omega, fun _ _ _ => by omega⟩
  | succ len ih =>
    obtain ⟨n1, hn1, hprev⟩ := ih (fun x lo hi => active x lo (by omega))
    obtain ⟨t, ht, hmt⟩ := active (start + len) (by omega) (by omega) n0
    refine ⟨max n1 (t + 1), by omega, fun x lo hi => ?_⟩
    by_cases eq : x = start + (len : Int)
    · subst eq; exact ⟨t, ht, by omega, hmt⟩
    · obtain ⟨s, hs1, hs2, hms⟩ := hprev x lo (by omega); exact ⟨s, hs1, by omega, hms⟩

private theorem lorenzPhi0_bounded_iff_eventually_silent (marked : Nat → Int → Bool) :
    (∃ C : Nat, ∀ N : Nat, lorenzPhi0 marked N 0 ≤ (C : Int) * lagPow2 N) ↔
      (∃ y : Int, ∃ T : Nat, ∀ t ≥ T, marked t y = false) := by
  constructor
  · rintro ⟨C, hC⟩
    apply Classical.byContradiction; intro hno
    have hactive : ∀ y : Int, ∀ T : Nat, ∃ t ≥ T, marked t y = true := fun y T =>
      Classical.byContradiction fun hnone => hno ⟨y, T, fun t ht => by
        cases hm : marked t y with
        | false => rfl
        | true => exact absurd ⟨t, ht, hm⟩ hnone⟩
    let R : Nat := 4 * C + 1
    let Lbox : Nat → Int := fun n => lineSum (lagLocalTime marked 0 n) (-(R : Int) + 1) (2 * R - 1)
    have hslab : ∀ k : Nat, ∃ n : Nat, (k : Int) * lagPow2 n ≤ 2 * Lbox n := by
      intro k; induction k with
      | zero =>
        refine ⟨0, ?_⟩; dsimp [Lbox]
        rw [lineSum_congr _ _ (g := fun _ => 0) (fun _ _ => rfl), lineSum_zero]; simp
      | succ k ih =>
        obtain ⟨n0, hn0⟩ := ih
        obtain ⟨n1, hlt, hfires⟩ := next_slab_exists marked (-(R : Int) + 1) (2 * R - 1) n0
          (fun x _ _ => hactive x)
        refine ⟨n1, ?_⟩
        have hsum_rel : lagPow2 (n1 - n0) * lineSum (lagMass marked 0 n0) (-(R : Int) + 1) (2 * R - 1) ≤
            2 * (Lbox n1 - lagPow2 (n1 - n0) * Lbox n0) := by
          dsimp [Lbox]; rw [← lineSum_mul_left, ← lineSum_mul_left, ← lineSum_sub, ← lineSum_mul_left]
          apply lineSum_le; intro x lo hi; exact localTime_slab_release marked 0 x n0 n1 (hfires x lo hi)
        have htight := lagMass_box_tightness marked C R n0 (hC n0) (by dsimp [R]; omega)
        have hpos_diff := lagPow2_pos (n1 - n0)
        have hsc_mul : lagPow2 (n1 - n0) * lagPow2 n0 = lagPow2 n1 := by
          rw [← lagPow2_add, show n1 - n0 + n0 = n1 by omega]
        have hm1 := Int.mul_le_mul_of_nonneg_left htight (by omega : 0 ≤ lagPow2 (n1 - n0))
        have hm2 := Int.mul_le_mul_of_nonneg_left hn0 (by omega : 0 ≤ lagPow2 (n1 - n0))
        have hk_mul : lagPow2 (n1 - n0) * ((k : Int) * lagPow2 n0) = (k : Int) * lagPow2 n1 := by rw [← hsc_mul]; grind
        have h2L : lagPow2 (n1 - n0) * (2 * Lbox n0) = 2 * (lagPow2 (n1 - n0) * Lbox n0) := by grind
        rw [hsc_mul] at hm1; rw [hk_mul, h2L] at hm2; grind
    have hLbox_upper : ∀ n : Nat, Lbox n ≤ ((2 * R - 1 : Nat) : Int) * (2 * (C : Int) * lagPow2 n) := by
      intro n; dsimp [Lbox]
      rw [← lineSum_const (2 * (C : Int) * lagPow2 n) (-(R : Int) + 1) (2 * R - 1)]
      apply lineSum_le; intro x _ _
      have hloc := lorenzPhi_sub_init_eq_localTime marked 0 n x
      rw [lorenzPhi_zero_eq_two_Phi0, lorenzPhi_zero_eq_two_Phi0] at hloc
      have hb := (lorenzPhi0_sub_init_bounds marked n x).2; have hcn := hC n
      have hinit : lorenzPhi0 marked 0 x = max 0 (-x) := rfl; rw [hinit] at hloc; grind
    obtain ⟨n, hlo⟩ := hslab (4 * C * (2 * R - 1) + 1)
    have hhi := hLbox_upper n; have hpos := lagPow2_pos n
    have hbad : (((4 * C * (2 * R - 1) + 1 : Nat) : Int) -
        2 * ((2 * R - 1 : Nat) : Int) * (2 * (C : Int))) * lagPow2 n ≤ 0 := by grind
    have h1 : (((4 * C * (2 * R - 1) + 1 : Nat) : Int) -
        2 * ((2 * R - 1 : Nat) : Int) * (2 * (C : Int))) = 1 := by grind
    rw [h1, Int.one_mul] at hbad; omega
  · rintro ⟨y, T, hsilent⟩; exact lorenzPhi0_bounded_of_silent marked y T hsilent

/-- Exact periodicity equivalence for single-column Lorenz ironing on every Rule 30 evolution
`evol x`: `lorenzPhi0 (lagMask x p h) N 0 ≤ C * lagPow2 N` uniformly in `N` for some `C` if and
only if some column `y` of `evol x` is eventually `p`-periodic. -/
theorem Phi0_bounded_iff_eventually_periodic_column (x : Int → Bool) (p h : Nat) :
    (∃ C : Nat, ∀ N : Nat, lorenzPhi0 (lagMask x p h) N 0 ≤ (C : Int) * lagPow2 N) ↔
      (∃ y : Int, ∃ T : Nat, ∀ t ≥ T, evol x (t + p) y = evol x t y) := by
  rw [lorenzPhi0_bounded_iff_eventually_silent]
  constructor
  · rintro ⟨y, T, hsilent⟩
    refine ⟨y, h + T, ?_⟩
    intro t ht
    have hs := hsilent (t - h) (by omega)
    unfold lagMask at hs
    rw [show h + (t - h) = t by omega] at hs
    cases h1 : evol x t y <;> cases h2 : evol x (t + p) y <;> simp [h1, h2] at hs ⊢
  · rintro ⟨y, T, hper⟩
    refine ⟨y, T, ?_⟩
    intro t ht
    unfold lagMask
    rw [hper (h + t) (by omega)]
    cases evol x (h + t) y <;> decide

/-! ### Section 3: Deterministic frontier crossing -/

private theorem frontierR_le_init (marked : Nat → Int → Bool) (d n : Nat) :
    lagFrontierR marked d n ≤ (d : Int) := by
  induction n with
  | zero => simp [lagFrontierR]
  | succ n ih =>
    rw [lagFrontierR]
    split <;> omega

private theorem frontierL_le_of_silent (marked : Nat → Int → Bool) (d : Nat) (y : Int) (N : Nat)
    (hinit : -(d : Int) ≤ y) (hsil : ∀ n < N, marked n y = false) :
    lagFrontierL marked d N ≤ y := by
  induction N with
  | zero => exact hinit
  | succ n ih =>
    have prev := ih (fun k hk => hsil k (by omega))
    rw [lagFrontierL]
    by_cases heq : lagFrontierL marked d n = y
    · rw [heq, hsil n (by omega)]; simp
    · split <;> omega

private theorem frontierR_ge_of_silent (marked : Nat → Int → Bool) (d : Nat) (y : Int) (N : Nat)
    (hinit : y ≤ (d : Int)) (hsil : ∀ n < N, marked n y = false) :
    y ≤ lagFrontierR marked d N := by
  induction N with
  | zero => exact hinit
  | succ n ih =>
    have prev := ih (fun k hk => hsil k (by omega))
    rw [lagFrontierR]
    by_cases heq : lagFrontierR marked d n = y
    · rw [heq, hsil n (by omega)]; simp
    · split <;> omega

private theorem frontierL_mono (marked : Nat → Int → Bool) (d m n : Nat) (h : m ≤ n) :
    lagFrontierL marked d m ≤ lagFrontierL marked d n := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih =>
    rw [lagFrontierL]
    split <;> omega

private theorem frontierL_unbounded_of_no_silent (marked : Nat → Int → Bool) (d : Nat)
    (hact : ∀ x : Int, ∀ T : Nat, ∃ n ≥ T, marked n x = true) (k : Nat) :
    ∃ N : Nat, -(d : Int) + (k : Int) ≤ lagFrontierL marked d N := by
  induction k with
  | zero => exact ⟨0, by simp [lagFrontierL]⟩
  | succ k ih =>
    obtain ⟨N0, hN0⟩ := ih
    by_cases hgt : -(d : Int) + ((k + 1 : Nat) : Int) ≤ lagFrontierL marked d N0
    · exact ⟨N0, hgt⟩
    · have heq : lagFrontierL marked d N0 = -(d : Int) + (k : Int) := by omega
      obtain ⟨n, hn, hmark⟩ := hact (-(d : Int) + (k : Int)) N0
      have hle := frontierL_mono marked d N0 n hn
      by_cases halready : -(d : Int) + ((k + 1 : Nat) : Int) ≤ lagFrontierL marked d n
      · exact ⟨n, halready⟩
      · have heqn : lagFrontierL marked d n = -(d : Int) + (k : Int) := by omega
        refine ⟨n + 1, ?_⟩
        rw [lagFrontierL, heqn, hmark]
        simp only [ite_true]
        omega

/-- Deterministic frontier-crossing equivalence for every Rule 30 evolution `evol x`:
for any lag `p`, every launch `h` eventually achieves `lagFrontierR < lagFrontierL` if and only if
no column `y` of `evol x` is eventually `p`-periodic. -/
theorem frontier_crossing_iff_no_eventually_periodic_column (x : Int → Bool) (p : Nat) :
    (∀ h : Nat, ∃ N : Nat,
      lagFrontierR (lagMask x p h) (h + p) N < lagFrontierL (lagMask x p h) (h + p) N) ↔
    (∀ y : Int, ¬ (∃ T : Nat, ∀ t ≥ T, evol x (t + p) y = evol x t y)) := by
  constructor
  · intro hcross y ⟨T, hper⟩
    let h := T + y.natAbs
    obtain ⟨N, hN⟩ := hcross h
    have hsil : ∀ n < N, lagMask x p h n y = false := by
      intro n _
      unfold lagMask
      rw [hper (h + n) (by dsimp [h]; omega)]
      cases evol x (h + n) y <;> decide
    have hL := frontierL_le_of_silent (lagMask x p h) (h + p) y N (by dsimp [h]; omega) hsil
    have hR := frontierR_ge_of_silent (lagMask x p h) (h + p) y N (by dsimp [h]; omega) hsil
    omega
  · intro hnoper h
    have hact : ∀ z : Int, ∀ T : Nat, ∃ n ≥ T, lagMask x p h n z = true := by
      intro z T
      exact Classical.byContradiction fun hall => by
        apply hnoper z
        refine ⟨h + T, fun t ht => ?_⟩
        have hfalse : lagMask x p h (t - h) z = false := by
          cases hm : lagMask x p h (t - h) z
          · rfl
          · exfalso; exact hall ⟨t - h, by omega, hm⟩
        unfold lagMask at hfalse
        rw [show h + (t - h) = t by omega] at hfalse
        cases h1 : evol x t z <;> cases h2 : evol x (t + p) z <;> simp [h1, h2] at hfalse ⊢
    obtain ⟨N, hN⟩ := frontierL_unbounded_of_no_silent (lagMask x p h) (h + p) hact (2 * (h + p) + 1)
    have hRb := frontierR_le_init (lagMask x p h) (h + p) N
    exact ⟨N, by omega⟩

/-! ### Section 4: Parabolic barrier, constant-run cap, and unconditional `p = 1` rates -/

private theorem lorenzPhi0_step_nondec (marked : Nat → Int → Bool) (n : Nat) (x : Int) :
    2 * lorenzPhi0 marked n x ≤ lorenzPhi0 marked (n + 1) x := by
  have h0 := lorenzPhi_zero_eq_two_Phi0 marked n x
  have h1 := lorenzPhi_zero_eq_two_Phi0 marked (n + 1) x
  have hs : lorenzPhi marked 0 (n + 1) x = 2 * lorenzPhi marked 0 n x + lagRelease marked 0 n x :=
    rfl
  have ha := lagRelease_nonneg marked 0 n x
  omega

private theorem lorenzPhi0_mono_time (marked : Nat → Int → Bool) {s t : Nat} (hst : s ≤ t)
    (x : Int) :
    lagPow2 (t - s) * lorenzPhi0 marked s x ≤ lorenzPhi0 marked t x := by
  obtain ⟨k, rfl⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  rw [show s + k - s = k by omega]
  induction k with
  | zero => simp [lagPow2]
  | succ k ih =>
    rw [show s + (k + 1) = (s + k) + 1 by omega, lagPow2]
    have hstep := lorenzPhi0_step_nondec marked (s + k) x
    have hmul : 2 * (lagPow2 k * lorenzPhi0 marked s x) ≤ 2 * lorenzPhi0 marked (s + k) x := by
      omega
    rw [Int.mul_assoc]
    exact Int.le_trans hmul hstep

private theorem lorenzPhi0_ge_init (marked : Nat → Int → Bool) (n : Nat) (x : Int) :
    lagPow2 n * max 0 (-x) ≤ lorenzPhi0 marked n x := by
  have h := lorenzPhi0_mono_time marked (Nat.zero_le n) x
  simpa [lorenzPhi0] using h

private theorem lorenzPhi0_nonneg (marked : Nat → Int → Bool) (n : Nat) (x : Int) :
    0 ≤ lorenzPhi0 marked n x := by
  have h := lorenzPhi0_ge_init marked n x
  have hp := lagPow2_pos n
  have hmax : 0 ≤ max 0 (-x) := Int.le_max_left 0 (-x)
  have hmul : 0 ≤ lagPow2 n * max 0 (-x) := Int.mul_nonneg (by omega) hmax
  omega

private theorem PNum_symm (p q x : Int) (hp : 0 ≤ p) :
    PNum p q (-x) - 8 * p * q * x = PNum p q x := by
  unfold PNum
  by_cases h1 : q * x ≤ -2 * p
  · have hneg : q * -x = -(q * x) := by grind
    have h1' : 2 * p ≤ q * -x := by omega
    by_cases h2' : q * -x ≤ -2 * p
    · have hp0 : p = 0 := by omega
      have hqx0 : q * x = 0 := by omega
      simp only [h1, h2', ↓reduceIte]
      grind
    · simp only [h1, h1', h2', ↓reduceIte]
      grind
  · by_cases h2 : 2 * p ≤ q * x
    · have h2' : q * -x ≤ -2 * p := by grind
      simp only [h1, h2, h2', ↓reduceIte]
      grind
    · have h1' : ¬ q * -x ≤ -2 * p := by grind
      have h2' : ¬ 2 * p ≤ q * -x := by grind
      simp only [h1, h2, h1', h2', ↓reduceIte]
      grind

private theorem PNum_nonneg (p q x : Int) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ PNum p q x := by
  unfold PNum
  split
  · rename_i h1
    have hmul : 0 ≤ 8 * p * q := by
      have := Int.mul_pos hp hq; grind
    have hx : x ≤ 0 := by
      by_cases hle : x ≤ 0
      · exact hle
      · have : 0 < q * x := Int.mul_pos hq (by omega)
        omega
    have := Int.mul_nonneg hmul (show 0 ≤ -x by omega)
    grind
  · split
    · exact Int.le_refl 0
    · exact sq_nonneg (2 * p - q * x)

private theorem PNum_inner (p q x : Int) (hlo : -2 * p ≤ q * x) (hhi : q * x ≤ 2 * p) :
    PNum p q x = (2 * p - q * x) * (2 * p - q * x) := by
  unfold PNum
  by_cases h1 : q * x ≤ -2 * p
  · have heq : q * x = -2 * p := by omega
    simp only [h1, ↓reduceIte]
    grind
  · by_cases h2 : 2 * p ≤ q * x
    · have heq : q * x = 2 * p := by omega
      simp only [h1, h2, ↓reduceIte]
      grind
    · simp only [h1, h2, ↓reduceIte]

private theorem parabolic_concavity_identity (p q a : Int) :
    4 * p * p * (q * (2 * p + q)) *
      ((4 * p * p + q * q) * (a + q) * (a + q) - 2 * (2 * p * a + q * q) * (2 * p * a + q * q)) =
    2 * p * (q - a) * ((4 * p * p + q * q) * q * q * (2 * p - q) * (2 * p - q)) +
      (2 * p * a + q * q) * (8 * p * p * q * q * (2 * p - q) * (2 * p - q)) +
      (4 * p * p - q * q) * (2 * p * a + q * q) * (2 * p * (q - a)) * (q * (2 * p + q)) := by
  grind

private theorem parabolic_advance_nonneg (p q x : Int)
    (hq : 0 < q) (hH : q ≤ 2 * p) (hx0 : 0 ≤ x)
    (hin : nextQ p q * x < 2 * nextP p q) :
    PNum (nextP p q) (nextQ p q) x ≤ 2 * nextP p q * (PNum p q (x - 1) + PNum p q (x + 1)) := by
  have hp : 0 < p := by omega
  have hp' : 0 < nextP p q := by unfold nextP; have := Int.mul_pos hp hp; have := Int.mul_pos hq hq; grind
  have hq' : 0 < nextQ p q := by unfold nextQ; have := Int.mul_pos hp hq; grind
  have hqx_nn : 0 ≤ nextQ p q * x := Int.mul_nonneg (by omega) hx0
  rw [PNum_inner (nextP p q) (nextQ p q) x (by omega) (by omega)]
  by_cases hcase : q * (x + 1) ≤ 2 * p
  · have hqx : 0 ≤ q * x := Int.mul_nonneg (by omega) hx0
    rw [PNum_inner p q (x - 1) (by grind) (by grind), PNum_inner p q (x + 1) (by grind) hcase]
    have hid : 2 * nextP p q * ((2 * p - q * (x - 1)) * (2 * p - q * (x - 1)) +
        (2 * p - q * (x + 1)) * (2 * p - q * (x + 1))) -
        (2 * nextP p q - nextQ p q * x) * (2 * nextP p q - nextQ p q * x) =
        4 * (q * q * x) * (q * q * x) := by unfold nextP nextQ; grind
    have := sq_nonneg (q * q * x); grind
  · have hR_nn : 0 ≤ PNum p q (x + 1) := PNum_nonneg p q (x + 1) hp hq
    have ha_hi : 2 * p - q * x < q := by grind
    have ha_lo : 0 < 2 * p * (2 * p - q * x) + q * q := by unfold nextP nextQ at hin; grind
    have hxm1_hi : q * (x - 1) ≤ 2 * p := by
      have h1 : 2 * p * (q * (x - 1) - 2 * p) < q * q - 2 * p * q := by unfold nextP nextQ at hin; grind
      have h2 : q * q - 2 * p * q ≤ 0 := by have := Int.mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ 2 * p - q by omega); grind
      by_cases hle : q * (x - 1) ≤ 2 * p
      · exact hle
      · have := Int.mul_pos (show 0 < 2 * p by omega) (show 0 < q * (x - 1) - 2 * p by omega); omega
    have hL := PNum_inner p q (x - 1) (by have := Int.mul_nonneg (show 0 ≤ q by omega) hx0; grind) hxm1_hi
    let aVal : Int := 2 * p - q * x
    have hF_nn : 0 ≤ (4 * p * p + q * q) * (aVal + q) * (aVal + q) -
        2 * (2 * p * aVal + q * q) * (2 * p * aVal + q * q) := by
      have hid := parabolic_concavity_identity p q aVal
      have t1 : 0 ≤ 2 * p * (q - aVal) := Int.mul_nonneg (by omega) (by dsimp [aVal]; omega)
      have t2 : 0 ≤ 2 * p * aVal + q * q := by dsimp [aVal]; omega
      have hsq1 := sq_nonneg (2 * p - q); have hqq := sq_nonneg q; have hpp := sq_nonneg p
      have hdiff : 0 ≤ 4 * p * p - q * q := by have := Int.mul_nonneg (show 0 ≤ 2 * p - q by omega) (show 0 ≤ 2 * p + q by omega); grind
      have hq2pq : 0 < q * (2 * p + q) := Int.mul_pos hq (by omega)
      have term1 : 0 ≤ 2 * p * (q - aVal) * ((4 * p * p + q * q) * q * q * (2 * p - q) * (2 * p - q)) := by
        have hA : 0 ≤ (4 * p * p + q * q) * q * q := by have := Int.mul_nonneg (show 0 ≤ 4 * p * p + q * q by grind) hqq; grind
        exact Int.mul_nonneg t1 (by have := Int.mul_nonneg hA hsq1; grind)
      have term2 : 0 ≤ (2 * p * aVal + q * q) * (8 * p * p * q * q * (2 * p - q) * (2 * p - q)) := by
        have hA : 0 ≤ 8 * p * p * q * q := by have := Int.mul_nonneg hpp hqq; grind
        exact Int.mul_nonneg t2 (by have := Int.mul_nonneg hA hsq1; grind)
      have term3 : 0 ≤ (4 * p * p - q * q) * (2 * p * aVal + q * q) * (2 * p * (q - aVal)) * (q * (2 * p + q)) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdiff t2) t1) (by omega)
      have hScalePos : 0 < 4 * p * p * (q * (2 * p + q)) := Int.mul_pos (by have := Int.mul_pos hp hp; grind) hq2pq
      by_cases hnn : 0 ≤ (4 * p * p + q * q) * (aVal + q) * (aVal + q) - 2 * (2 * p * aVal + q * q) * (2 * p * aVal + q * q)
      · exact hnn
      · have := Int.mul_neg_of_pos_of_neg hScalePos
          (show (4 * p * p + q * q) * (aVal + q) * (aVal + q) - 2 * (2 * p * aVal + q * q) * (2 * p * aVal + q * q) < 0 by omega); grind
    have hMain : (2 * nextP p q - nextQ p q * x) * (2 * nextP p q - nextQ p q * x) ≤
        2 * nextP p q * ((2 * p - q * (x - 1)) * (2 * p - q * (x - 1))) := by
      have : 2 * nextP p q * ((2 * p - q * (x - 1)) * (2 * p - q * (x - 1))) -
          (2 * nextP p q - nextQ p q * x) * (2 * nextP p q - nextQ p q * x) =
          2 * ((4 * p * p + q * q) * (aVal + q) * (aVal + q) -
            2 * (2 * p * aVal + q * q) * (2 * p * aVal + q * q)) := by unfold nextP nextQ; dsimp [aVal]; grind
      omega
    rw [hL]; have := Int.mul_nonneg (show 0 ≤ 2 * nextP p q by omega) hR_nn; grind

private theorem parabolic_advance_int (p q x : Int)
    (hq : 0 < q) (hH : q ≤ 2 * p)
    (hlo : -2 * nextP p q < nextQ p q * x) (hhi : nextQ p q * x < 2 * nextP p q) :
    PNum (nextP p q) (nextQ p q) x ≤ 2 * nextP p q * (PNum p q (x - 1) + PNum p q (x + 1)) := by
  by_cases hx : 0 ≤ x
  · exact parabolic_advance_nonneg p q x hq hH hx hhi
  · have hp : 0 ≤ p := by omega
    have hp' : 0 ≤ nextP p q := by
      unfold nextP; have := sq_nonneg p; have := sq_nonneg q; grind
    have hsym := parabolic_advance_nonneg p q (-x) hq hH (by omega) (by grind)
    have s0 := PNum_symm (nextP p q) (nextQ p q) x hp'
    have sL := PNum_symm p q (x - 1) hp
    have sR := PNum_symm p q (x + 1) hp
    rw [show -(x - 1) = -x + 1 by omega] at sL
    rw [show -(x + 1) = -x - 1 by omega] at sR
    have hbal : 8 * nextP p q * nextQ p q * x =
        2 * nextP p q * (8 * p * q * (x - 1) + 8 * p * q * (x + 1)) := by
      unfold nextQ; grind
    have hsum : PNum p q (x - 1) + PNum p q (x + 1) =
        (PNum p q (-x - 1) + PNum p q (-x + 1)) - (8 * p * q * (x - 1) + 8 * p * q * (x + 1)) := by
      omega
    have hmul : 2 * nextP p q * (PNum p q (x - 1) + PNum p q (x + 1)) =
        2 * nextP p q * (PNum p q (-x - 1) + PNum p q (-x + 1)) -
        2 * nextP p q * (8 * p * q * (x - 1) + 8 * p * q * (x + 1)) := by
      rw [hsum]; grind
    omega

private theorem HDen_pos_and_half (j : Nat) :
    0 < HDen j ∧ HDen j ≤ 2 * HNum j := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hq, hH⟩ := ih
    have hp : 0 < HNum j := by omega
    refine ⟨?_, ?_⟩
    · change 0 < 4 * HNum j * HDen j
      have := Int.mul_pos hp hq; grind
    · change 4 * HNum j * HDen j ≤ 2 * (4 * HNum j * HNum j + HDen j * HDen j)
      have hsq := sq_nonneg (2 * HNum j - HDen j)
      have hpp := sq_nonneg (HNum j)
      have hqq := sq_nonneg (HDen j)
      have hid : 2 * (4 * HNum j * HNum j + HDen j * HDen j) - 4 * HNum j * HDen j =
          (2 * HNum j - HDen j) * (2 * HNum j - HDen j) + 4 * (HNum j * HNum j) +
            HDen j * HDen j := by grind
      omega

private theorem parabolic_H_sq_lower (j : Nat) :
    ((2 * j + 1 : Nat) : Int) * (HDen j * HDen j) ≤ 4 * (HNum j * HNum j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    change ((2 * (j + 1) + 1 : Nat) : Int) *
      (nextQ (HNum j) (HDen j) * nextQ (HNum j) (HDen j)) ≤
      4 * (nextP (HNum j) (HDen j) * nextP (HNum j) (HDen j))
    unfold nextP nextQ
    have hpp : 0 ≤ 16 * (HNum j * HNum j) := by
      have := sq_nonneg (HNum j); omega
    have hmul := Int.mul_le_mul_of_nonneg_left ih hpp
    have hq4 : 0 ≤ (HDen j * HDen j) * (HDen j * HDen j) := sq_nonneg (HDen j * HDen j)
    grind

private theorem parabolic_H_upper (j : Nat) :
    2 * HNum j ≤ ((j + 1 : Nat) : Int) * HDen j := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 2 * nextP (HNum j) (HDen j) ≤ ((j + 2 : Nat) : Int) * nextQ (HNum j) (HDen j)
    unfold nextP nextQ
    have ⟨hq, hH⟩ := HDen_pos_and_half j
    have hp : 0 < HNum j := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left ih (show 0 ≤ 4 * HNum j by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left hH (show 0 ≤ 2 * HDen j by omega)
    grind

private theorem phi0_slab_advance (marked : Nat → Int → Bool) (p q : Int) (s s' : Nat)
    (hq : 0 < q) (hH : q ≤ 2 * p) (hle : s ≤ s')
    (hbase : ∀ x : Int, lagPow2 s * PNum p q x ≤ 8 * p * q * lorenzPhi0 marked s x)
    (hact : ∀ x : Int, -2 * nextP p q < nextQ p q * x → nextQ p q * x < 2 * nextP p q →
      ∃ t, s ≤ t ∧ t < s' ∧ marked t x = true) :
    ∀ x : Int, lagPow2 s' * PNum (nextP p q) (nextQ p q) x ≤
      8 * nextP p q * nextQ p q * lorenzPhi0 marked s' x := by
  intro x
  have hp : 0 < p := by omega
  have hp' : 0 < nextP p q := by unfold nextP; have := Int.mul_pos hp hp; have := Int.mul_pos hq hq; grind
  have hq' : 0 < nextQ p q := by unfold nextQ; have := Int.mul_pos hp hq; grind
  have h8pq' : 0 < 8 * nextP p q * nextQ p q := by have := Int.mul_pos hp' hq'; grind
  by_cases hlo : nextQ p q * x ≤ -2 * nextP p q
  · unfold PNum; simp only [hlo, ↓reduceIte]
    have hxneg : x < 0 := by by_cases hlt : x < 0; exact hlt; have := Int.mul_nonneg (show 0 ≤ nextQ p q by omega) (by omega : 0 ≤ x); omega
    have hinit := lorenzPhi0_ge_init marked s' x; rw [Int.max_eq_right (by omega : 0 ≤ -x)] at hinit
    have := Int.mul_le_mul_of_nonneg_left hinit (by omega : 0 ≤ 8 * nextP p q * nextQ p q); grind
  · by_cases hhi : 2 * nextP p q ≤ nextQ p q * x
    · unfold PNum; simp only [hlo, hhi, ↓reduceIte, Int.mul_zero]
      exact Int.mul_nonneg (by omega) (lorenzPhi0_nonneg marked s' x)
    · obtain ⟨t, hst, hts', hmt⟩ := hact x (by omega) (by omega)
      have hUp := lorenzPhi0_mono_time marked (show t + 1 ≤ s' by omega) x
      rw [show lorenzPhi0 marked (t + 1) x = lorenzPhi0 marked t (x - 1) + lorenzPhi0 marked t (x + 1) by simp [lorenzPhi0, hmt]] at hUp
      have hDownL := lorenzPhi0_mono_time marked hst (x - 1)
      have hDownR := lorenzPhi0_mono_time marked hst (x + 1)
      have hPow1 : lagPow2 (s' - (t + 1)) * lagPow2 (t - s) = lagPow2 (s' - s - 1) := by
        rw [← lagPow2_add, show s' - (t + 1) + (t - s) = s' - s - 1 by omega]
      have hComb1 : lagPow2 (s' - s - 1) * (lorenzPhi0 marked s (x - 1) + lorenzPhi0 marked s (x + 1)) ≤ lorenzPhi0 marked s' x := by
        have hmul := Int.mul_le_mul_of_nonneg_left (show lagPow2 (t - s) * (lorenzPhi0 marked s (x - 1) + lorenzPhi0 marked s (x + 1)) ≤
            lorenzPhi0 marked t (x - 1) + lorenzPhi0 marked t (x + 1) by grind)
          (show 0 ≤ lagPow2 (s' - (t + 1)) by have := lagPow2_pos (s' - (t + 1)); omega)
        rw [← Int.mul_assoc, hPow1] at hmul; exact Int.le_trans hmul hUp
      have hAdv := parabolic_advance_int p q x hq hH (by omega) (by omega)
      have hBaseSum : lagPow2 s * (PNum p q (x - 1) + PNum p q (x + 1)) ≤
          8 * p * q * (lorenzPhi0 marked s (x - 1) + lorenzPhi0 marked s (x + 1)) := by
        have := hbase (x - 1); have := hbase (x + 1); grind
      have hPow2 : lagPow2 (s' - s - 1) * 2 * lagPow2 s = lagPow2 s' := by
        have hstep2 : lagPow2 (s' - s - 1) * 2 = lagPow2 (s' - s) := by
          conv => rhs; rw [show s' - s = (s' - s - 1) + 1 by omega, lagPow2]
          exact Int.mul_comm _ _
        rw [hstep2, ← lagPow2_add, show s' - s + s = s' by omega]
      have hStep1 := Int.mul_le_mul_of_nonneg_left hAdv (show 0 ≤ lagPow2 s' by have := lagPow2_pos s'; omega)
      have hStep2 := Int.mul_le_mul_of_nonneg_left hBaseSum
        (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 2 * nextP p q by omega)
          (show 0 ≤ lagPow2 (s' - s - 1) by have := lagPow2_pos (s' - s - 1); omega)) (by decide : (0 : Int) ≤ 2))
      have hStep3 := Int.mul_le_mul_of_nonneg_left hComb1 (show 0 ≤ 8 * nextP p q * nextQ p q by omega)
      have hRe1 : lagPow2 s' * (2 * nextP p q * (PNum p q (x - 1) + PNum p q (x + 1))) =
          2 * nextP p q * lagPow2 (s' - s - 1) * 2 * (lagPow2 s * (PNum p q (x - 1) + PNum p q (x + 1))) := by rw [← hPow2]; grind
      have hRe2 : 2 * nextP p q * lagPow2 (s' - s - 1) * 2 * (8 * p * q * (lorenzPhi0 marked s (x - 1) + lorenzPhi0 marked s (x + 1))) =
          8 * nextP p q * nextQ p q * (lagPow2 (s' - s - 1) * (lorenzPhi0 marked s (x - 1) + lorenzPhi0 marked s (x + 1))) := by unfold nextQ; grind
      rw [hRe1] at hStep1; rw [hRe2] at hStep2
      exact Int.le_trans hStep1 (Int.le_trans hStep2 hStep3)

private theorem phi0_base_half (marked : Nat → Int → Bool) (s0 : Nat)
    (hfire0 : ∃ t < s0, marked t 0 = true) :
    ∀ x : Int, lagPow2 s0 * PNum (HNum 0) (HDen 0) x ≤
      8 * HNum 0 * HDen 0 * lorenzPhi0 marked s0 x := by
  intro x
  change lagPow2 s0 * PNum 1 2 x ≤ 16 * lorenzPhi0 marked s0 x
  unfold PNum
  by_cases h1 : 2 * x ≤ -2
  · simp only [show (2 : Int) * x ≤ -2 * 1 by omega, ↓reduceIte]
    have hinit := lorenzPhi0_ge_init marked s0 x
    rw [Int.max_eq_right (by omega : 0 ≤ -x)] at hinit
    grind
  · by_cases h2 : 2 ≤ 2 * x
    · simp only [show ¬ ((2 : Int) * x ≤ -2 * 1) by omega, show (2 : Int) * 1 ≤ 2 * x by omega,
        ↓reduceIte, Int.mul_zero]
      have := lorenzPhi0_nonneg marked s0 x; omega
    · have hx0 : x = 0 := by omega
      subst hx0
      simp only [show ¬ ((2 : Int) * 0 ≤ -2 * 1) by omega,
        show ¬ ((2 : Int) * 1 ≤ 2 * 0) by omega, ↓reduceIte]
      obtain ⟨t, hts0, hmt⟩ := hfire0
      have hstep : lorenzPhi0 marked (t + 1) 0 =
          lorenzPhi0 marked t (-1) + lorenzPhi0 marked t 1 := by
        simp [lorenzPhi0, hmt]
      have hUp := lorenzPhi0_mono_time marked (show t + 1 ≤ s0 by omega) 0
      rw [hstep] at hUp
      have hm1 : lagPow2 t ≤ lorenzPhi0 marked t (-1) := by
        have := lorenzPhi0_ge_init marked t (-1)
        rw [Int.max_eq_right (by decide : (0 : Int) ≤ -(-1)),
          show -(-1 : Int) = 1 by decide, Int.mul_one] at this
        exact this
      have hp1 : 0 ≤ lorenzPhi0 marked t 1 := lorenzPhi0_nonneg marked t 1
      have hPow : lagPow2 (s0 - (t + 1)) * lagPow2 t * 2 = lagPow2 s0 := by
        rw [← lagPow2_add, show s0 - (t + 1) + t = s0 - 1 by omega]
        have hs0 : s0 = (s0 - 1) + 1 := by omega
        conv => rhs; rw [hs0, lagPow2]
        exact Int.mul_comm _ _
      have hmul := Int.mul_le_mul_of_nonneg_left
        (show lagPow2 t ≤ lorenzPhi0 marked t (-1) + lorenzPhi0 marked t 1 by omega)
        (show 0 ≤ lagPow2 (s0 - (t + 1)) by have := lagPow2_pos (s0 - (t + 1)); omega)
      have hle : lagPow2 (s0 - (t + 1)) * lagPow2 t ≤ lorenzPhi0 marked s0 0 :=
        Int.le_trans hmul hUp
      have hfour : (2 * (1 : Int) - 2 * 0) * (2 * 1 - 2 * 0) = 4 := rfl
      rw [hfour]
      have h8 : lagPow2 s0 * 4 = 8 * (lagPow2 (s0 - (t + 1)) * lagPow2 t) := by rw [← hPow]; grind
      have hi : 0 ≤ lagPow2 (s0 - (t + 1)) * lagPow2 t :=
        Int.mul_nonneg (by have := lagPow2_pos (s0 - (t + 1)); omega)
          (by have := lagPow2_pos t; omega)
      omega

private theorem phi0_adaptive_slabs (marked : Nat → Int → Bool) (s : Nat → Nat)
    (hmono : ∀ j, s j ≤ s (j + 1))
    (hbase : ∃ t < s 0, marked t 0 = true)
    (hslab : ∀ j, ∀ x : Int, -((j + 1 : Nat) : Int) ≤ x → x ≤ ((j + 1 : Nat) : Int) →
      ∃ t, s j ≤ t ∧ t < s (j + 1) ∧ marked t x = true) :
    ∀ U : Nat, ∀ x : Int,
      lagPow2 (s U) * PNum (HNum U) (HDen U) x ≤
        8 * HNum U * HDen U * lorenzPhi0 marked (s U) x := by
  intro U
  induction U with
  | zero => exact phi0_base_half marked (s 0) hbase
  | succ j ih =>
    have ⟨hq, hH⟩ := HDen_pos_and_half j
    apply phi0_slab_advance marked (HNum j) (HDen j) (s j) (s (j + 1)) hq hH (hmono j) ih
    intro x hlo hhi
    have hup := parabolic_H_upper (j + 1)
    change 2 * nextP (HNum j) (HDen j) ≤ ((j + 2 : Nat) : Int) * nextQ (HNum j) (HDen j) at hup
    have hq' : 0 < nextQ (HNum j) (HDen j) := (HDen_pos_and_half (j + 1)).1
    have hx_lo : -((j + 1 : Nat) : Int) ≤ x := by
      by_cases hle : -((j + 1 : Nat) : Int) ≤ x
      · exact hle
      · have h1 : nextQ (HNum j) (HDen j) * x ≤
            nextQ (HNum j) (HDen j) * (-((j + 2 : Nat) : Int)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        grind
    have hx_hi : x ≤ ((j + 1 : Nat) : Int) := by
      by_cases hle : x ≤ ((j + 1 : Nat) : Int)
      · exact hle
      · have h1 : nextQ (HNum j) (HDen j) * ((j + 2 : Nat) : Int) ≤
            nextQ (HNum j) (HDen j) * x :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        grind
    exact hslab j x hx_lo hx_hi

private theorem squareBudget_parabolic_slab_lower (marked : Nat → Int → Bool) (d R N U : Nat)
    (fit : d + N ≤ R)
    (hbar : lagPow2 N * PNum (HNum U) (HDen U) 0 ≤ 8 * HNum U * HDen U * lorenzPhi0 marked N 0) :
    ((2 * U + 1 : Nat) : Int) * (lagWeight N * lagWeight N) ≤
      4 * ((2 * lagSquareBudget marked d R N + (d : Int) * lagWeight N) *
           (2 * lagSquareBudget marked d R N + (d : Int) * lagWeight N)) := by
  have ⟨hq, hH⟩ := HDen_pos_and_half U
  have hp : 0 < HNum U := by omega
  have hP0 : PNum (HNum U) (HDen U) 0 = 4 * HNum U * HNum U := by
    have := PNum_inner (HNum U) (HDen U) 0 (by omega) (by omega)
    grind
  rw [hP0] at hbar
  have hlin : lagPow2 N * HNum U ≤ 2 * HDen U * lorenzPhi0 marked N 0 := by
    by_cases hle : lagPow2 N * HNum U ≤ 2 * HDen U * lorenzPhi0 marked N 0
    · exact hle
    · have h1 : 4 * HNum U * (2 * HDen U * lorenzPhi0 marked N 0) <
          4 * HNum U * (lagPow2 N * HNum U) :=
        Int.mul_lt_mul_of_pos_left (by omega) (by omega)
      grind
  have hnn : 0 ≤ lagPow2 N * HNum U :=
    Int.mul_nonneg (show 0 ≤ lagPow2 N by have := lagPow2_pos N; omega) (by omega)
  have hsq : (lagPow2 N * HNum U) * (lagPow2 N * HNum U) ≤
      (2 * HDen U * lorenzPhi0 marked N 0) * (2 * HDen U * lorenzPhi0 marked N 0) :=
    Int.mul_le_mul hlin hlin hnn (by omega)
  have hHsq := parabolic_H_sq_lower U
  have hPow2Sq : 0 ≤ lagPow2 N * lagPow2 N := sq_nonneg (lagPow2 N)
  have h1 := Int.mul_le_mul_of_nonneg_left hHsq hPow2Sq
  have hqSqPos : 0 < HDen U * HDen U := Int.mul_pos hq hq
  have hPhiSq : ((2 * U + 1 : Nat) : Int) * (lagPow2 N * lagPow2 N) ≤
      16 * (lorenzPhi0 marked N 0 * lorenzPhi0 marked N 0) := by
    by_cases hok : ((2 * U + 1 : Nat) : Int) * (lagPow2 N * lagPow2 N) ≤
        16 * (lorenzPhi0 marked N 0 * lorenzPhi0 marked N 0)
    · exact hok
    · have h2 : (HDen U * HDen U) * (16 * (lorenzPhi0 marked N 0 * lorenzPhi0 marked N 0)) <
          (HDen U * HDen U) * (((2 * U + 1 : Nat) : Int) * (lagPow2 N * lagPow2 N)) :=
        Int.mul_lt_mul_of_pos_left (by omega) hqSqPos
      grind
  have hBlin : 8 * lagPow2 N * lorenzPhi0 marked N 0 ≤
      2 * lagSquareBudget marked d R N + (d : Int) * lagWeight N := by
    have h := (squareBudget_Phi0_brackets marked d R N fit).1
    grind
  have hBnn : 0 ≤ 8 * lagPow2 N * lorenzPhi0 marked N 0 := by
    have h1 := lagPow2_pos N
    have h2 := lorenzPhi0_nonneg marked N 0
    have := Int.mul_nonneg (show 0 ≤ 8 * lagPow2 N by omega) h2
    grind
  have hmul := Int.mul_le_mul hBlin hBlin hBnn (by omega)
  have hsc := Int.mul_le_mul_of_nonneg_left hPhiSq (show 0 ≤ 16 * (lagPow2 N * lagPow2 N) by omega)
  have hL : ((2 * U + 1 : Nat) : Int) * (lagWeight N * lagWeight N) =
      16 * (lagPow2 N * lagPow2 N) * (((2 * U + 1 : Nat) : Int) * (lagPow2 N * lagPow2 N)) := by
    rw [lagWeight_eq_four_pow2_sq]; grind
  have hM : 16 * (lagPow2 N * lagPow2 N) * (16 * (lorenzPhi0 marked N 0 * lorenzPhi0 marked N 0)) =
      4 * ((8 * lagPow2 N * lorenzPhi0 marked N 0) * (8 * lagPow2 N * lorenzPhi0 marked N 0)) := by
    grind
  rw [hL]
  exact Int.le_trans hsc (by rw [hM]; exact Int.mul_le_mul_of_nonneg_left hmul (by decide))

private theorem no_long_constant_run (t : Nat) (z : Int) (b : Bool) (hge : -(t : Int) ≤ z)
    (hconst : ∀ r ≤ 3 * (z + (t : Int)).toNat + 4, cell (t + r) z = b) : False := by
  let W : Nat := (z + (t : Int)).toNat
  have hW : (W : Int) = z + (t : Int) := by dsimp [W]; omega
  cases b
  · by_cases hhit : ∃ L ≤ W + 1, cell (t + L) (z + 1) = true
    · obtain ⟨L, hLW, hLtrue⟩ := hhit
      have hlatch : ∀ k, L + k ≤ 3 * W + 4 → cell (t + (L + k)) (z + 1) = true := by
        intro k
        induction k with
        | zero => intro _; simpa using hLtrue
        | succ k ih =>
          intro hk
          rw [show t + (L + (k + 1)) = (t + (L + k)) + 1 by omega]
          show rule (cell (t + (L + k)) (z + 1 - 1)) (cell (t + (L + k)) (z + 1))
            (cell (t + (L + k)) (z + 1 + 1)) = true
          rw [show z + 1 - 1 = z by omega, hconst (L + k) (by omega), ih (by omega)]
          rfl
      refine window_jen_col (t₁ := t + L) (t₂ := t + L + 1) (i := z) (W + L + 1) (by omega)
        (by omega) (fun s hs => ?_) (fun s hs => ?_)
      · rw [show t + L + s = t + (L + s) by omega,
          show t + L + 1 + s = t + (L + s + 1) by omega,
          hconst (L + s) (by omega), hconst (L + s + 1) (by omega)]
      · unfold orCol
        rw [show t + L + s = t + (L + s) by omega,
          show t + L + 1 + s = t + (L + (s + 1)) by omega,
          hlatch s (by omega), hlatch (s + 1) (by omega), Bool.or_true, Bool.or_true]
    · have hwhite1 : ∀ r ≤ W + 1, cell (t + r) (z + 1) = false := by
        intro r hr
        cases hv : cell (t + r) (z + 1)
        · rfl
        · exfalso; exact hhit ⟨r, hr, hv⟩
      refine window_jen_col (t₁ := t) (t₂ := t + 1) (i := z) (W + 1) (by omega)
        (by omega) (fun s hs => ?_) (fun s hs => ?_)
      · rw [show t + 1 + s = t + (s + 1) by omega,
          hconst s (by omega), hconst (s + 1) (by omega)]
      · unfold orCol
        rw [show t + 1 + s = t + (s + 1) by omega,
          hconst s (by omega), hconst (s + 1) (by omega),
          hwhite1 s (by omega), hwhite1 (s + 1) (by omega)]
  · refine window_jen_col (t₁ := t) (t₂ := t + 1) (i := z) (W + 1) (by omega)
      (by omega) (fun s hs => ?_) (fun s hs => ?_)
    · rw [show t + 1 + s = t + (s + 1) by omega,
        hconst s (by omega), hconst (s + 1) (by omega)]
    · unfold orCol
      rw [show t + 1 + s = t + (s + 1) by omega,
        hconst s (by omega), hconst (s + 1) (by omega), Bool.true_or, Bool.true_or]

private theorem p1_active_in_window (t : Nat) (z : Int) (hge : -(t : Int) ≤ z) :
    ∃ r < 3 * (z + (t : Int)).toNat + 4, lagMask seed 1 0 (t + r) z = true := by
  apply Classical.byContradiction
  intro hnone
  have hstay : ∀ r < 3 * (z + (t : Int)).toNat + 4, cell (t + r + 1) z = cell (t + r) z := by
    intro r hr
    have hnot : lagMask seed 1 0 (t + r) z ≠ true := fun h => hnone ⟨r, hr, h⟩
    unfold lagMask at hnot
    simp only [Nat.zero_add, evol_seed] at hnot
    cases hc1 : cell (t + r) z <;> cases hc2 : cell (t + r + 1) z <;> simp [hc1, hc2] at hnot ⊢
  have hconst : ∀ r ≤ 3 * (z + (t : Int)).toNat + 4, cell (t + r) z = cell t z := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [show t + (r + 1) = t + r + 1 by omega, hstay r (by omega)]
      exact ih (by omega)
  exact no_long_constant_run t z (cell t z) hge hconst

private theorem adaptiveSlab_closed_form (h j : Nat) :
    3 * lagAdaptiveSlab h j + 3 * h + 3 * j + 8 = (12 * h + 20) * 4 ^ j := by
  induction j with
  | zero => simp [lagAdaptiveSlab]; omega
  | succ j ih =>
    rw [lagAdaptiveSlab, Nat.pow_succ]
    have hmul : (12 * h + 20) * (4 ^ j * 4) = 4 * ((12 * h + 20) * 4 ^ j) := by
      rw [Nat.mul_comm (4 ^ j) 4, ← Nat.mul_assoc, Nat.mul_comm (12 * h + 20) 4, Nat.mul_assoc]
    omega

private theorem adaptiveSlab_mono (h j : Nat) :
    lagAdaptiveSlab h j ≤ lagAdaptiveSlab h (j + 1) := by
  rw [lagAdaptiveSlab]; omega

private theorem adaptiveSlab_ge_index (h j : Nat) : j ≤ lagAdaptiveSlab h j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => rw [lagAdaptiveSlab]; omega

private theorem p1_adaptive_slab_base (h : Nat) :
    ∃ t < lagAdaptiveSlab h 0, lagMask seed 1 h t 0 = true := by
  obtain ⟨r, hr, hact⟩ := p1_active_in_window h 0 (by omega)
  refine ⟨r, ?_, ?_⟩
  · rw [lagAdaptiveSlab]; omega
  · simpa [lagMask, Nat.zero_add] using hact

private theorem p1_adaptive_slab_active (h j : Nat) (x : Int)
    (hlo : -((j + 1 : Nat) : Int) ≤ x) (hhi : x ≤ ((j + 1 : Nat) : Int)) :
    ∃ t, lagAdaptiveSlab h j ≤ t ∧ t < lagAdaptiveSlab h (j + 1) ∧ lagMask seed 1 h t x = true := by
  let t0 := h + lagAdaptiveSlab h j
  by_cases hge : -(t0 : Int) ≤ x
  · obtain ⟨r, hr, hact⟩ := p1_active_in_window t0 x hge
    refine ⟨lagAdaptiveSlab h j + r, by omega, ?_, ?_⟩
    · rw [lagAdaptiveSlab]
      have hW : (x + (t0 : Int)).toNat ≤ h + lagAdaptiveSlab h j + j + 1 := by dsimp [t0]; omega
      omega
    · unfold lagMask at hact ⊢
      simpa [t0, Nat.zero_add, Nat.add_assoc] using hact
  · let thit : Nat := x.natAbs
    have hhit_eq : -(thit : Int) = x := by dsimp [thit]; omega
    have hgt : t0 < thit := by dsimp [thit]; omega
    have hle_j : thit ≤ j + 1 := by dsimp [thit]; omega
    have hs_ge : j + 2 ≤ lagAdaptiveSlab h (j + 1) := by
      rw [lagAdaptiveSlab]; omega
    refine ⟨thit - 1 - h, ?_, ?_, ?_⟩
    · dsimp [t0] at hgt; omega
    · omega
    · unfold lagMask
      rw [evol_seed, evol_seed,
        show h + (thit - 1 - h) = thit - 1 by dsimp [t0] at hgt; omega,
        show thit - 1 + 1 = thit by omega]
      have h0 : cell (thit - 1) x = false := cell_eq_false_of_lt (thit - 1) x (by omega)
      have h1 : cell thit x = true := by
        rw [← hhit_eq]; exact cell_left_edge thit
      rw [h0, h1]
      rfl

/-- Unconditional all-launch `p = 1` parabolic divergence rate on the single-black-cell Rule 30
evolution `evol seed`: for every launch height `h`, the slab schedule `lagAdaptiveSlab h` obeys the
closed form `3 * lagAdaptiveSlab h U + 3 * h + 3 * U + 8 = (12 * h + 20) * 4 ^ U`, every enclosing
radius `R ≥ h + 1 + lagAdaptiveSlab h U` satisfies
`(2 * U + 1) * (lagWeight (lagAdaptiveSlab h U))^2 ≤ 4 * (2 * lagSquareBudget (lagMask seed 1 h) (h + 1) R (lagAdaptiveSlab h U) + (h + 1) * lagWeight (lagAdaptiveSlab h U))^2`,
and `lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N` exceeds `K * lagWeight N` for
arbitrarily large `N`. -/
theorem p1_squareBudget_explicit_rate (h : Nat) :
    (∀ U : Nat, 3 * lagAdaptiveSlab h U + 3 * h + 3 * U + 8 = (12 * h + 20) * 4 ^ U) ∧
    (∀ U R : Nat, h + 1 + lagAdaptiveSlab h U ≤ R →
      ((2 * U + 1 : Nat) : Int) *
          (lagWeight (lagAdaptiveSlab h U) * lagWeight (lagAdaptiveSlab h U)) ≤
        4 * ((2 * lagSquareBudget (lagMask seed 1 h) (h + 1) R (lagAdaptiveSlab h U) +
                ((h + 1 : Nat) : Int) * lagWeight (lagAdaptiveSlab h U)) *
             (2 * lagSquareBudget (lagMask seed 1 h) (h + 1) R (lagAdaptiveSlab h U) +
                ((h + 1 : Nat) : Int) * lagWeight (lagAdaptiveSlab h U)))) ∧
    (∀ K N₀ : Nat, ∃ N ≥ N₀,
      (K : Int) * lagWeight N < lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N) := by
  have hrate : ∀ U R : Nat, h + 1 + lagAdaptiveSlab h U ≤ R →
      ((2 * U + 1 : Nat) : Int) *
          (lagWeight (lagAdaptiveSlab h U) * lagWeight (lagAdaptiveSlab h U)) ≤
        4 * ((2 * lagSquareBudget (lagMask seed 1 h) (h + 1) R (lagAdaptiveSlab h U) +
                ((h + 1 : Nat) : Int) * lagWeight (lagAdaptiveSlab h U)) *
             (2 * lagSquareBudget (lagMask seed 1 h) (h + 1) R (lagAdaptiveSlab h U) +
                ((h + 1 : Nat) : Int) * lagWeight (lagAdaptiveSlab h U))) :=
    fun U R fit =>
      squareBudget_parabolic_slab_lower (lagMask seed 1 h) (h + 1) R (lagAdaptiveSlab h U) U fit
        (phi0_adaptive_slabs (lagMask seed 1 h) (lagAdaptiveSlab h) (adaptiveSlab_mono h)
          (p1_adaptive_slab_base h) (p1_adaptive_slab_active h) U 0)
  refine ⟨adaptiveSlab_closed_form h, hrate, ?_⟩
  intro K N₀
  let M : Nat := 2 * K + h + 1
  let U : Nat := max N₀ (2 * M * M)
  let N : Nat := lagAdaptiveSlab h U
  refine ⟨N, Nat.le_trans (Nat.le_max_left N₀ (2 * M * M)) (adaptiveSlab_ge_index h U), ?_⟩
  have hUrate := hrate U (h + 1 + N) (Nat.le_refl _)
  have hwPos : 0 < lagWeight N := lagWeight_pos N
  have hBnn : 0 ≤ lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N :=
    lagSquareBudget_nonneg (lagMask seed 1 h) (h + 1) (h + 1 + N) N
  by_cases hgt : (K : Int) * lagWeight N < lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N
  · exact hgt
  · have hle : lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N ≤ (K : Int) * lagWeight N := by
      omega
    have hsmall : 2 * lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N +
        ((h + 1 : Nat) : Int) * lagWeight N ≤ (M : Int) * lagWeight N := by
      have : (M : Int) = 2 * (K : Int) + ((h + 1 : Nat) : Int) := by dsimp [M]; omega
      rw [this]; grind
    have hnn : 0 ≤ 2 * lagSquareBudget (lagMask seed 1 h) (h + 1) (h + 1 + N) N +
        ((h + 1 : Nat) : Int) * lagWeight N := by
      have : 0 ≤ ((h + 1 : Nat) : Int) * lagWeight N := Int.mul_nonneg (by omega) (by omega)
      omega
    have hsq := Int.mul_le_mul hsmall hsmall hnn (by omega)
    have hU : 2 * M * M ≤ U := Nat.le_max_right N₀ (2 * M * M)
    have h2MM : ((2 * M * M : Nat) : Int) = 2 * ((M : Int) * (M : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]; grind
    have h4M : 4 * ((M : Int) * (M : Int)) < ((2 * U + 1 : Nat) : Int) := by omega
    have hwSqPos : 0 < lagWeight N * lagWeight N := Int.mul_pos hwPos hwPos
    have hlt := Int.mul_lt_mul_of_pos_right h4M hwSqPos
    grind

private theorem minJump_one_lip (marked : Nat → Int → Bool) (t rem : Nat) (x : Int) :
    lagMinJump marked t rem x ≤ lagMinJump marked t rem (x + 1) + 1 ∧
    lagMinJump marked t rem (x + 1) ≤ lagMinJump marked t rem x + 1 := by
  induction rem generalizing t x with
  | zero => simp [lagMinJump]
  | succ rem ih =>
    have hL := ih (t + 1) (x - 1)
    rw [show x - 1 + 1 = x by omega] at hL
    have hM := ih (t + 1) x
    have hR := ih (t + 1) (x + 1)
    rw [lagMinJump, lagMinJump]
    rw [show x + 1 - 1 = x by omega]
    cases marked t x <;> cases marked t (x + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hM
    · constructor <;> omega
    · constructor <;> omega
    · constructor <;> omega

private theorem minJump_step_le (marked : Nat → Int → Bool) (t rem : Nat) (x : Int) :
    lagMinJump marked (t + 1) rem x ≤ lagMinJump marked t (rem + 1) x := by
  rw [lagMinJump]
  cases marked t x
  · exact Nat.le_refl _
  · simp only [↓reduceIte]
    have hL := (minJump_one_lip marked (t + 1) rem (x - 1)).2
    rw [show x - 1 + 1 = x by omega] at hL
    have hR := (minJump_one_lip marked (t + 1) rem x).1
    omega

private theorem minJump_ge_future (marked : Nat → Int → Bool) (t1 t2 N : Nat)
    (h12 : t1 ≤ t2) (h2N : t2 ≤ N) (x : Int) :
    lagMinJump marked t2 (N - t2) x ≤ lagMinJump marked t1 (N - t1) x := by
  obtain ⟨k, rfl⟩ : ∃ k, t2 = t1 + k := ⟨t2 - t1, by omega⟩
  clear h12
  induction k generalizing t1 with
  | zero => simp
  | succ k ih =>
    have hstep := minJump_step_le marked t1 (N - (t1 + 1)) x
    rw [show N - (t1 + 1) + 1 = N - t1 by omega] at hstep
    have hrest := ih (t1 + 1) (by omega)
    rw [show t1 + 1 + k = t1 + (k + 1) by omega] at hrest
    exact Nat.le_trans hrest hstep

private theorem p1_cone_slab_active (t : Nat) (z : Int)
    (hlo : -((t + 1 : Nat) : Int) ≤ z) (hhi : z ≤ ((t + 1 : Nat) : Int)) :
    ∃ s, t ≤ s ∧ s < 7 * t + 6 ∧ lagMask seed 1 0 s z = true := by
  by_cases hL : z = -((t + 1 : Nat) : Int)
  · refine ⟨t, Nat.le_refl t, by omega, ?_⟩
    unfold lagMask
    rw [Nat.zero_add, evol_seed, evol_seed, hL, cell_eq_false_of_lt t _ (by omega),
      cell_left_edge (t + 1)]
    rfl
  · by_cases hR : z = ((t + 1 : Nat) : Int)
    · refine ⟨t, Nat.le_refl t, by omega, ?_⟩
      unfold lagMask
      rw [Nat.zero_add, evol_seed, evol_seed, hR, cell_eq_false_of_gt t _ (by omega),
        cell_right_edge (t + 1)]
      rfl
    · obtain ⟨r, hr, hact⟩ := p1_active_in_window t z (by omega)
      refine ⟨t + r, by omega, ?_, hact⟩
      have hW : (z + (t : Int)).toNat ≤ 2 * t := by omega
      omega

/-- Unconditional base-7 logarithmic cone lower bound for the 1-Lipschitz min-jump dynamic
program at `p = 1` on `evol seed`: whenever `7 ^ k ≤ N + 1`, for every `r ≤ k` and every
starting site `x` with `-7 ^ (k - r) ≤ x ≤ 7 ^ (k - r)`,
`r ≤ lagMinJump (lagMask seed 1 0) (7 ^ (k - r) - 1) (N - (7 ^ (k - r) - 1)) x`.
Taking `r = k` yields `k ≤ lagMinJump (lagMask seed 1 0) 0 N x` for `-1 ≤ x ≤ 1`. -/
theorem p1_minJump_log7_rate (N k : Nat) (hN : 7 ^ k ≤ N + 1) :
    ∀ r ≤ k, ∀ x : Int, -((7 ^ (k - r) : Nat) : Int) ≤ x → x ≤ ((7 ^ (k - r) : Nat) : Int) →
      r ≤ lagMinJump (lagMask seed 1 0) (7 ^ (k - r) - 1) (N - (7 ^ (k - r) - 1)) x := by
  intro r
  induction r with
  | zero =>
    intro _ x _ _
    exact Nat.zero_le _
  | succ r ih =>
    intro hrk x hlo hhi
    let j := k - (r + 1)
    have hj_succ : j + 1 = k - r := by dsimp [j]; omega
    have hpow_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by decide)
    have hpow_succ : 7 ^ (j + 1) = 7 * 7 ^ j := by rw [Nat.pow_succ]; omega
    have hpow_le : 7 ^ (j + 1) ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    let t1 := 7 ^ j - 1
    let t2 := 7 ^ (j + 1) - 1
    have ht1_eq : t1 + 1 = 7 ^ j := by dsimp [t1]; omega
    have ht2_eq : t2 = 7 * t1 + 6 := by dsimp [t1, t2]; omega
    obtain ⟨s, hs1, hs2, hms⟩ := p1_cone_slab_active t1 x
      (by dsimp [j] at ht1_eq; omega) (by dsimp [j] at ht1_eq; omega)
    have hs_lt_t2 : s < t2 := by omega
    have hsN : s < N := by dsimp [t2] at hs_lt_t2; omega
    have hUp := minJump_ge_future (lagMask seed 1 0) t1 s N hs1 (by omega) x
    have hfire : lagMinJump (lagMask seed 1 0) s (N - s) x =
        1 + min (lagMinJump (lagMask seed 1 0) (s + 1) (N - (s + 1)) (x - 1))
                (lagMinJump (lagMask seed 1 0) (s + 1) (N - (s + 1)) (x + 1)) := by
      rw [show N - s = (N - (s + 1)) + 1 by omega, lagMinJump]
      simp [hms]
    have hDownL := minJump_ge_future (lagMask seed 1 0) (s + 1) t2 N (by omega)
      (by dsimp [t2]; omega) (x - 1)
    have hDownR := minJump_ge_future (lagMask seed 1 0) (s + 1) t2 N (by omega)
      (by dsimp [t2]; omega) (x + 1)
    have hIHL := ih (by omega) (x - 1)
      (by rw [← hj_succ, hpow_succ]; have : -((7 ^ j : Nat) : Int) ≤ x := hlo; omega)
      (by rw [← hj_succ, hpow_succ]; have : x ≤ ((7 ^ j : Nat) : Int) := hhi; omega)
    have hIHR := ih (by omega) (x + 1)
      (by rw [← hj_succ, hpow_succ]; have : -((7 ^ j : Nat) : Int) ≤ x := hlo; omega)
      (by rw [← hj_succ, hpow_succ]; have : x ≤ ((7 ^ j : Nat) : Int) := hhi; omega)
    rw [← hj_succ] at hIHL hIHR
    change r + 1 ≤ lagMinJump (lagMask seed 1 0) t1 (N - t1) x
    change r ≤ lagMinJump (lagMask seed 1 0) t2 (N - t2) (x - 1) at hIHL
    change r ≤ lagMinJump (lagMask seed 1 0) t2 (N - t2) (x + 1) at hIHR
    omega

/-! ### Section 5: Moving-diagonal wedge-blindness barrier (`Control D_K`) -/

private theorem ctrl_ordinary (K : Nat) (target : Nat → Bool) (t : Nat) (x : Int)
    (safe : ¬(2 * K + 2 ≤ t + 1 ∧ x = -(K : Int))) :
    ctrlHistory K target (t + 1) x = evol (ctrlHistory K target t) 1 x := by
  rw [ctrlHistory]
  by_cases late : 2 * K + 2 ≤ t + 1
  · have safeSite : x ≠ -(K : Int) := fun edit => safe ⟨late, edit⟩
    simp [late, ctrlReplace, safeSite]
  · simp [late]

private theorem ctrl_initial_row (K : Nat) (target : Nat → Bool) (t : Nat) (early : t < 2 * K + 2) :
    ctrlHistory K target t = cell t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [ctrl_ordinary K target t x (by omega), ih (by omega)]
    rfl

private theorem ctrl_left_crystal_wedge (K : Nat) (target : Nat → Bool) (t : Nat) (x : Int)
    (fit : (t : Int) + x ≤ (K : Int) + 1) :
    ctrlHistory K target t x = cell t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [ctrl_ordinary K target t x (by omega)]
    change rule (ctrlHistory K target t (x - 1)) (ctrlHistory K target t x)
        (ctrlHistory K target t (x + 1)) =
      rule (cell t (x - 1)) (cell t x) (cell t (x + 1))
    rw [ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

private theorem ctrl_right_dyadic_wedge (K : Nat) (target : Nat → Bool) (t : Nat) (x : Int)
    (fit : (t : Int) - x ≤ (3 * K + 1 : Int)) :
    ctrlHistory K target t x = cell t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [ctrl_ordinary K target t x (by omega)]
    change rule (ctrlHistory K target t (x - 1)) (ctrlHistory K target t x)
        (ctrlHistory K target t (x + 1)) =
      rule (cell t (x - 1)) (cell t x) (cell t (x + 1))
    rw [ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

private theorem evol_ctrlReplace_center (K : Nat) (target : Bool) (row : Int → Bool) :
    evol (ctrlReplace K target row) K 0 = target := by
  by_cases ht : target = evol row K 0
  · rw [ht]
    apply evol_window
    intro q _ _
    simp [ctrlReplace]
    intro hq
    rw [hq]
  · have hf : target = !(evol row K 0) := by
      exact Bool.eq_not_of_ne ht
    refine (evol_flip_leftmost (x := row) (x' := ctrlReplace K target row) K 0 ?_ ?_).trans hf.symm
    · intro q hq _
      simp [ctrlReplace, show q ≠ -(K : Int) by omega]
    · rw [hf]
      simp [ctrlReplace]

private theorem ctrlHistory_eq_evol_right (K : Nat) (target : Nat → Bool) (r : Nat) :
    ∀ k : Nat, ∀ x : Int, -(K : Int) + (k : Int) ≤ x →
      ctrlHistory K target (r + k) x = evol (ctrlHistory K target r) k x := by
  intro k
  induction k with
  | zero =>
    intro x _
    rfl
  | succ k ih =>
    intro x hx
    rw [show r + (k + 1) = (r + k) + 1 by omega]
    rw [ctrl_ordinary K target (r + k) x (by omega)]
    change rule (ctrlHistory K target (r + k) (x - 1)) (ctrlHistory K target (r + k) x)
        (ctrlHistory K target (r + k) (x + 1)) =
      rule (evol (ctrlHistory K target r) k (x - 1)) (evol (ctrlHistory K target r) k x)
        (evol (ctrlHistory K target r) k (x + 1))
    rw [ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

private theorem ctrl_forced_center_from (K : Nat) (target : Nat → Bool) (t : Nat)
    (late : 3 * K + 2 ≤ t) :
    ctrlHistory K target t 0 = target t := by
  let r := t - K
  have htr : r + K = t := by dsimp [r]; omega
  rw [← htr, ctrlHistory_eq_evol_right K target r K 0 (by omega)]
  cases hr : r with
  | zero => omega
  | succ r' =>
    have hrep : ctrlHistory K target (r' + 1) =
        ctrlReplace K (target (r' + 1 + K)) (evol (ctrlHistory K target r') 1) := by
      rw [ctrlHistory]
      simp [show 2 * K + 2 ≤ r' + 1 by omega]
    rw [hrep]
    exact evol_ctrlReplace_center K (target (r' + 1 + K)) (evol (ctrlHistory K target r') 1)

private theorem ctrl_exact_cone (K : Nat) (target : Nat → Bool) (t : Nat) :
    ctrlHistory K target t (-(t : Int)) = true ∧
      ctrlHistory K target t (t : Int) = true ∧
      (∀ x, x < -(t : Int) ∨ (t : Int) < x → ctrlHistory K target t x = false) := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, fun x out => ?_⟩
    change decide (x = 0) = false
    exact decide_eq_false (by omega)
  | succ t ih =>
    obtain ⟨hL, hR, hOut⟩ := ih
    refine ⟨?_, ?_, fun x out => ?_⟩
    · rw [ctrl_ordinary K target t _ (by omega)]
      change rule (ctrlHistory K target t (-((t + 1 : Nat) : Int) - 1))
        (ctrlHistory K target t (-((t + 1 : Nat) : Int)))
        (ctrlHistory K target t (-((t + 1 : Nat) : Int) + 1)) = true
      rw [hOut _ (by omega), hOut _ (by omega),
        show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, hL]
      decide
    · rw [ctrl_ordinary K target t _ (by omega)]
      change rule (ctrlHistory K target t (((t + 1 : Nat) : Int) - 1))
        (ctrlHistory K target t ((t + 1 : Nat) : Int))
        (ctrlHistory K target t (((t + 1 : Nat) : Int) + 1)) = true
      rw [show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega, hR,
        hOut _ (by omega), hOut _ (by omega)]
      decide
    · rw [ctrl_ordinary K target t _ (by omega)]
      change rule (ctrlHistory K target t (x - 1)) (ctrlHistory K target t x)
        (ctrlHistory K target t (x + 1)) = false
      rw [hOut _ (by omega), hOut _ (by omega), hOut _ (by omega)]
      decide

private theorem siteBudget_nonneg (marked : Nat → Int → Bool) (d n : Nat) (x : Int) :
    0 ≤ lagSiteBudget marked d x n := by
  induction n with
  | zero => change 0 ≤ (0 : Int); decide
  | succ n ih =>
    rw [lagSiteBudget]
    have hs := sq_nonneg (lagRelease marked d n x)
    omega

private theorem siteBudget_support (marked : Nat → Int → Bool) (d n : Nat) (x : Int)
    (out : x < -((d + n : Nat) : Int) ∨ ((d + n : Nat) : Int) < x) :
    lagSiteBudget marked d x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lagSiteBudget]
    have hp : lagSiteBudget marked d x n = 0 := by
      apply ih
      rcases out with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have ha : lagRelease marked d n x = 0 :=
      lagRelease_support marked d n x (by rcases out with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    rw [hp, ha]
    decide

private theorem squareBudget_eq_lineSum_siteBudget (marked : Nat → Int → Bool) (d R N : Nat) :
    lagSquareBudget marked d R N = lineSum (fun x => lagSiteBudget marked d x N) (-(R : Int)) (2 * R) := by
  induction N with
  | zero =>
    rw [lagSquareBudget]
    symm
    induction (2 * R) with
    | zero => rfl
    | succ k ih => rw [lineSum, ih, lagSiteBudget, Int.add_zero]
  | succ n ih =>
    rw [lagSquareBudget, ih]
    have hfun : (fun x => lagSiteBudget marked d x (n + 1)) =
        (fun x => 4 * lagSiteBudget marked d x n +
          4 * (lagRelease marked d n x * lagRelease marked d n x)) := by
      funext x; rfl
    rw [hfun, lineSum_add, lineSum_mul_left, lineSum_mul_left]

private theorem keptSquares_le_squareBudget (marked : Nat → Int → Bool) (keep : Int → Bool)
    (d N : Nat) :
    lagKeptSquares marked keep d (d + N) N ≤ lagSquareBudget marked d (d + N) N := by
  let R := d + N
  unfold lagKeptSquares
  rw [squareBudget_eq_lineSum_siteBudget]
  have hle := lineSum_le (-(R : Int)) (2 * R + 1) (f := fun x => if keep x then lagSiteBudget marked d x N else 0)
    (g := fun x => lagSiteBudget marked d x N) (fun x _ _ => by
      split
      · exact Int.le_refl _
      · exact siteBudget_nonneg marked d N x)
  have heq : lineSum (fun x => lagSiteBudget marked d x N) (-(R : Int)) (2 * R + 1) =
      lineSum (fun x => lagSiteBudget marked d x N) (-(R : Int)) (2 * R) := by
    rw [lineSum, show -(R : Int) + ((2 * R : Nat) : Int) = (R : Int) by omega]
    have hzero : lagSiteBudget marked d (R : Int) N = 0 := by
      induction N with
      | zero => rfl
      | succ n _ =>
        rw [lagSiteBudget, siteBudget_support marked d n (R : Int) (.inr (by dsimp [R]; omega)),
          lagRelease_support marked d n (R : Int) (.inr (by dsimp [R]; omega))]
        decide
    rw [hzero, Int.add_zero]
  rwa [heq] at hle

private theorem lorenzPhi0_frozen_from (marked : Nat → Int → Bool) (T0 : Nat)
    (silent : ∀ n, T0 ≤ n → marked n 0 = false) (n : Nat) (late : T0 ≤ n) :
    lorenzPhi0 marked n 0 = lagPow2 (n - T0) * lorenzPhi0 marked T0 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le late
  clear late
  rw [show T0 + k - T0 = k by omega]
  induction k with
  | zero => simp [lagPow2]
  | succ k ih =>
    rw [← Nat.add_assoc, lorenzPhi0, silent (T0 + k) (by omega), ite_eq_right (by decide),
      ih, lagPow2, Int.mul_assoc]

/-- The controlled history agrees with `cell` for `t < 2*K + 2` and throughout each region
`t + x ≤ K + 1` or `t - x ≤ 3*K + 1`. It preserves the black tips and white exterior.
For a target repeating at lag `p`, its center repeats at that lag from `3*K + 2`.
Put `T = 3*K + 2 - h` with natural subtraction. From `T` onward the potential divided
by `2^N` is constant. For radius `h + p + N`, the total and outside-strip budgets
divided by `lagWeight N` are each at most `h + p + 4*T`. -/
theorem control_DK_wedge_barrier_master (K p h : Nat)
    (target : Nat → Bool) (periodic : ∀ t, target (t + p) = target t) :
    (∀ t : Nat, t < 2 * K + 2 → ctrlHistory K target t = cell t) ∧
    (∀ (t : Nat) (x : Int), (t : Int) + x ≤ (K : Int) + 1 → ctrlHistory K target t x = cell t x) ∧
    (∀ (t : Nat) (x : Int), (t : Int) - x ≤ (3 * K + 1 : Int) → ctrlHistory K target t x = cell t x) ∧
    (∀ (t : Nat) (x : Int), x ≠ -(K : Int) →
      ctrlHistory K target (t + 1) x = evol (ctrlHistory K target t) 1 x) ∧
    (∀ t : Nat, ctrlHistory K target t (-(t : Int)) = true ∧
      ctrlHistory K target t (t : Int) = true ∧
      (∀ x, x < -(t : Int) ∨ (t : Int) < x → ctrlHistory K target t x = false)) ∧
    (∀ t : Nat, 3 * K + 2 ≤ t → ctrlHistory K target (t + p) 0 = ctrlHistory K target t 0) ∧
    (∀ n : Nat, 3 * K + 2 - h ≤ n →
      lorenzPhi0 (ctrlLagMask K target p h) n 0 =
        lagPow2 (n - (3 * K + 2 - h)) * lorenzPhi0 (ctrlLagMask K target p h) (3 * K + 2 - h) 0) ∧
    (∀ N : Nat,
      lagSquareBudget (ctrlLagMask K target p h) (h + p) (h + p + N) N ≤
        ((h + p + 4 * (3 * K + 2 - h) : Nat) : Int) * lagWeight N ∧
      lagKeptSquares (ctrlLagMask K target p h) (outsideStrip K) (h + p) (h + p + N) N ≤
        ((h + p + 4 * (3 * K + 2 - h) : Nat) : Int) * lagWeight N) := by
  let M := ctrlLagMask K target p h
  let T0 := 3 * K + 2 - h
  have hper : ∀ t : Nat, 3 * K + 2 ≤ t → ctrlHistory K target (t + p) 0 = ctrlHistory K target t 0 := by
    intro t ht
    rw [ctrl_forced_center_from K target (t + p) (by omega),
      ctrl_forced_center_from K target t ht, periodic t]
  have hsilent : ∀ n : Nat, T0 ≤ n → M n 0 = false := by
    intro n hn
    change xor (ctrlHistory K target (h + n) 0) (ctrlHistory K target (h + n + p) 0) = false
    rw [hper (h + n) (by dsimp [T0] at hn; omega)]
    cases ctrlHistory K target (h + n) 0 <;> decide
  have hfrozen : ∀ n : Nat, T0 ≤ n → lorenzPhi0 M n 0 = lagPow2 (n - T0) * lorenzPhi0 M T0 0 :=
    lorenzPhi0_frozen_from M T0 hsilent
  refine ⟨ctrl_initial_row K target, ctrl_left_crystal_wedge K target,
    ctrl_right_dyadic_wedge K target,
    fun t x hne => ctrl_ordinary K target t x (fun hbad => hne hbad.2),
    ctrl_exact_cone K target, hper, hfrozen, fun N => ?_⟩
  have hphi_le : lorenzPhi0 M N 0 ≤ (T0 : Int) * lagPow2 N := by
    have hpos := lagPow2_pos N
    by_cases hN : N ≤ T0
    · have hg := lorenzPhi0_growth_bound M N 0
      simp only [Int.neg_zero, Int.max_self, Int.zero_add] at hg
      have hm := Int.mul_le_mul_of_nonneg_left (show (N : Int) ≤ (T0 : Int) by omega) (by omega : 0 ≤ lagPow2 N)
      grind
    · have hf := hfrozen N (by omega)
      have hg := lorenzPhi0_growth_bound M T0 0
      simp only [Int.neg_zero, Int.max_self, Int.zero_add] at hg
      have hm := Int.mul_le_mul_of_nonneg_left hg (by have := lagPow2_pos (N - T0); omega : 0 ≤ lagPow2 (N - T0))
      have hsc : lagPow2 (N - T0) * lagPow2 T0 = lagPow2 N := by
        rw [← lagPow2_add, show N - T0 + T0 = N by omega]
      rw [hf]
      have hmul : lagPow2 (N - T0) * (lagPow2 T0 * (T0 : Int)) = (T0 : Int) * lagPow2 N := by
        rw [← hsc]; grind
      rw [hmul] at hm; exact hm
  have hbr := (squareBudget_Phi0_brackets M (h + p) (h + p + N) N (Nat.le_refl _)).2
  have hsq : lagSquareBudget M (h + p) (h + p + N) N ≤
      ((h + p + 4 * T0 : Nat) : Int) * lagWeight N := by
    have hm := Int.mul_le_mul_of_nonneg_right hphi_le (by have := lagPow2_pos N; omega : 0 ≤ 16 * lagPow2 N)
    rw [lagWeight_eq_four_pow2_sq] at hbr ⊢
    grind
  exact ⟨hsq, Int.le_trans (keptSquares_le_squareBudget M (outsideStrip K) (h + p) N) hsq⟩

end Ruliology.CellularAutomata.Rule30LagCollisionParabolicAndLorenz
