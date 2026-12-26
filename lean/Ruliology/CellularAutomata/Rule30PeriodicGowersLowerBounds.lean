module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30P2Bridge

/-!
# Periodic cyclic Gowers lower bounds for Rule 30

Integer-scaled cyclic Gowers sums `gowersSum d N s` on `Z / N Z` built on
`Rule30P2Bridge.sumTo`, with phase-seam-immune lower bounds for eventually periodic `±1`-valued
sequences, a sufficient Gowers-uniformity criterion for `Rule30Prize.Problem1`, and a multiple-`N`
lower bound for purely periodic `±1`-valued sequences with an exact `d = 2, P = 4` realized Rule 30
equality witness.

1. All-`N` eventually periodic lower bound (`eventually_periodic_gowers_all_N_lower_bound`):
   For every fixed `d ≥ 2`, setting `q := 2 ^ (d - 1)`, every `±1`-valued sequence `s : Nat → Int`
   that is `P`-periodic from index `T0` onward (`P ≥ 1`) satisfies, for every `N > 2 * T0` (with
   no divisibility condition `P ∣ N`),
   `((q + 1) * P) * N ^ q * gowersSum d N s + ((q + 1) * P) * N ^ (q + d) ≥ N ^ d * (N - 2 * T0) ^ (q + 1)`.
   Consequently, for fixed `d ≥ 2`, if for every `P ≥ 1` and `T0 : Nat` there exists `N > 2 * T0`
   at which the center-column spin sequence `t ↦ if center t then -1 else 1` strictly reverses
   this inequality, then `Rule30Prize.Problem1` holds. This sufficient condition remains open.

2. Multiple-`N` purely periodic lower bound and `d = 2, P = 4` witness
   (`pure_periodic_gowers_multiple_N_sharp_bound`):
   For every purely `P`-periodic `±1`-valued sequence `s` (`P ≥ 1`), every `m ≥ 1`, and every
   `d ≥ 1`,
   `(P ^ (d - 1) - (P - 1) ^ (d - 1)) * (m * P) ^ (d + 1) ≤ P ^ (d - 1) * gowersSum d (m * P) s`.
   At `d = 2, P = 4`, `Rule30Realization.realize` constructs a bi-infinite Rule 30 configuration
   `x : Int → Bool` (distinct from the single-cell seed) whose column `0` repeats `(0, 0, 0, 1)`
   and attains exact equality for every `m ≥ 1`. Sharpness for general `(P, d)` is not claimed.

Rule 30 Prize Problems 1 and 2 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodicGowersLowerBounds
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize (center Problem1)
open Ruliology.CellularAutomata.Rule30Realization (evol realize)
open Ruliology.CellularAutomata.Rule30P2Bridge
  (sumTo sumTo_succ sumTo_add sumTo_congr sumTo_nonneg sumTo_mul_left sumTo_le_sumTo
   mul_self_nonneg sumTo_sq_le)

-- ============================================================================
-- Section 1: Cyclic Multiplicative Derivatives and Integer-Scaled Gowers Sums
-- ============================================================================

/-- Cyclic multiplicative derivative `(deltaShift N h f) x = f x * f ((x + h) % N)`. -/
def deltaShift (N h : Nat) (f : Nat → Int) (x : Nat) : Int :=
  f x * f ((x + h) % N)

/-- Integer-scaled cyclic Gowers sum on `Z / N Z`:
`gowersSum 0 N f = sumTo f N`, `gowersSum 1 N f = (sumTo f N) ^ 2`, and
`gowersSum (d + 2) N f = sumTo (fun h => gowersSum (d + 1) N (deltaShift N h f)) N`. -/
def gowersSum : Nat → Nat → (Nat → Int) → Int
  | 0, N, f => sumTo f N
  | 1, N, f => sumTo f N * sumTo f N
  | d + 2, N, f => sumTo (fun h => gowersSum (d + 1) N (deltaShift N h f)) N

private theorem sumTo_add_fn (f g : Nat → Int) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo_succ, ih]; omega

private theorem sumTo_const (c : Int) (n : Nat) : sumTo (fun _ => c) n = (n : Int) * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo_succ, ih]; push_cast; grind

private theorem sumTo_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumTo (fun i => sumTo (fun j => f i j) m) n =
    sumTo (fun j => sumTo (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [sumTo]
    exact (by simpa using sumTo_const 0 m : sumTo (fun _ => (0 : Int)) m = 0).symm
  | succ n ih => simp only [sumTo_succ, ih, ← sumTo_add_fn]

private theorem sumTo_split_head (f : Nat → Int) (n : Nat) :
    sumTo f (n + 1) = f 0 + sumTo (fun k => f (k + 1)) n := by
  have h := sumTo_add f 1 n
  have h1 : 1 + n = n + 1 := Nat.add_comm 1 n
  rw [h1] at h
  rw [h]
  simp only [sumTo, Int.zero_add]
  congr 1
  apply sumTo_congr
  intro i _
  rw [Nat.add_comm 1 i]

private theorem sumTo_mod_shift (N s : Nat) (hN : 1 ≤ N) (g : Nat → Int) :
    sumTo (fun x => g ((x + s) % N)) N = sumTo g N := by
  induction s with
  | zero =>
    apply sumTo_congr; intro x hx; rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
  | succ s ih =>
    have h1 : ∀ f : Nat → Int, sumTo (fun x => f ((x + 1) % N)) N = sumTo f N := by
      intro f
      cases N with
      | zero => omega
      | succ N' =>
        have hsplit1 : sumTo (fun x => f ((x + 1) % (N' + 1))) (N' + 1) =
            sumTo (fun x => f (x + 1)) N' + f 0 := by
          rw [sumTo_succ]
          have hlast : (N' + 1) % (N' + 1) = 0 := Nat.mod_self _
          rw [hlast]
          congr 1
          apply sumTo_congr; intro x hx
          rw [Nat.mod_eq_of_lt (by omega : x + 1 < N' + 1)]
        rw [hsplit1, sumTo_split_head f N', Int.add_comm]
    have hstep : (fun x => g ((x + (s + 1)) % N)) = (fun x => g ((((x + 1) % N) + s) % N)) := by
      funext x
      have : (x + (s + 1)) % N = (((x + 1) % N) + s) % N := by
        rw [Nat.add_mod ((x + 1) % N), Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rw [this]
    rw [hstep, h1 (fun y => g ((y + s) % N)), ih]

-- ============================================================================
-- Section 2: Gowers Nonnegativity, Cauchy-Schwarz Monotonicity & Symmetries
-- ============================================================================

private theorem gowers_square_identity_and_monotonicity (N : Nat) (hN : 1 ≤ N) (g : Nat → Int) :
    (∀ k : Nat, 1 ≤ k → 0 ≤ gowersSum k N g) ∧
    (∀ k : Nat, 2 ≤ k →
      gowersSum (k - 1) N g * gowersSum (k - 1) N g ≤ (N : Int) ^ (k - 1) * gowersSum k N g) := by
  have hnn : ∀ (k : Nat) (f : Nat → Int), 1 ≤ k → 0 ≤ gowersSum k N f := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      cases k with
      | zero => intro f _; exact mul_self_nonneg _
      | succ k' =>
        intro f _
        simp only [gowersSum]
        exact sumTo_nonneg _ N (fun h => ih (deltaShift N h f) (by omega))
  have hmono : ∀ (k : Nat) (f : Nat → Int), 2 ≤ k →
      gowersSum (k - 1) N f * gowersSum (k - 1) N f ≤ (N : Int) ^ (k - 1) * gowersSum k N f := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      cases k with
      | zero => intro _ h; omega
      | succ k' =>
        cases k' with
        | zero =>
          intro f _
          simp only [show 2 - 1 = 1 by omega, Int.pow_one, gowersSum]
          have hsum_A : sumTo (fun h => sumTo (deltaShift N h f) N) N = sumTo f N * sumTo f N := by
            rw [sumTo_swap]
            have hinner : ∀ x, x < N → sumTo (fun h => deltaShift N h f x) N = f x * sumTo f N := by
              intro x _
              dsimp only [deltaShift]
              rw [sumTo_mul_left]
              have hcomm : (fun h => f ((x + h) % N)) = (fun h => f ((h + x) % N)) := by
                funext h; rw [Nat.add_comm]
              rw [hcomm, sumTo_mod_shift N x hN f]
            rw [sumTo_congr _ _ N hinner]
            have hmul_r : ∀ (m : Nat) (a : Nat → Int) (c : Int),
                sumTo (fun x => a x * c) m = sumTo a m * c := by
              intro m a c
              induction m with
              | zero => simp [sumTo]
              | succ m ihm => simp only [sumTo_succ, ihm, Int.add_mul]
            rw [hmul_r]
          rw [← hsum_A]
          exact sumTo_sq_le (fun h => sumTo (deltaShift N h f) N) N
        | succ k'' =>
          intro f _
          have hcs := sumTo_sq_le (fun h => gowersSum (k'' + 1) N (deltaShift N h f)) N
          have hsum_ih : sumTo (fun h => gowersSum (k'' + 1) N (deltaShift N h f) * gowersSum (k'' + 1) N (deltaShift N h f)) N ≤
              (N : Int) ^ (k'' + 1) * gowersSum (k'' + 3) N f := by
            simp only [gowersSum]
            rw [← sumTo_mul_left]
            exact sumTo_le_sumTo _ _ N (fun h _ => ih (deltaShift N h f) (by omega))
          have hmul := Int.mul_le_mul_of_nonneg_left hsum_ih (by omega : (0 : Int) ≤ (N : Int))
          have hpow : (N : Int) * (N : Int) ^ (k'' + 1) = (N : Int) ^ (k'' + 2) := by
            rw [Int.pow_succ (N : Int) (k'' + 1), Int.mul_comm]
          have hsub : k'' + 3 - 1 = k'' + 2 := by omega
          rw [hsub]
          calc gowersSum (k'' + 2) N f * gowersSum (k'' + 2) N f
              = sumTo (fun h => gowersSum (k'' + 1) N (deltaShift N h f)) N *
                sumTo (fun h => gowersSum (k'' + 1) N (deltaShift N h f)) N := rfl
            _ ≤ (N : Int) * sumTo (fun h => gowersSum (k'' + 1) N (deltaShift N h f) * gowersSum (k'' + 1) N (deltaShift N h f)) N := hcs
            _ ≤ (N : Int) * ((N : Int) ^ (k'' + 1) * gowersSum (k'' + 3) N f) := hmul
            _ = (N : Int) ^ (k'' + 2) * gowersSum (k'' + 3) N f := by rw [← Int.mul_assoc, hpow]
  exact ⟨fun k hk => hnn k g hk, fun k hk => hmono k g hk⟩

private theorem gowersSum_ge_mean_pow (N : Nat) (hN : 1 ≤ N) (r : Nat) (hr : 1 ≤ r) (f : Nat → Int) :
    (sumTo f N) ^ (2 ^ r) * (N : Int) ^ (r + 1) ≤ (N : Int) ^ (2 ^ r) * gowersSum r N f := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [gowersSum, Int.pow_succ]
      grind
    | succ r' =>
      have hih := ih (by omega)
      have hmono := (gowers_square_identity_and_monotonicity N hN f).2 (r' + 2) (by omega)
      simp only [show r' + 2 - 1 = r' + 1 by omega] at hmono
      have hlhs_nn : 0 ≤ (sumTo f N) ^ (2 ^ (r' + 1)) * (N : Int) ^ (r' + 2) := by
        have heven : 0 ≤ (sumTo f N) ^ (2 ^ (r' + 1)) := by
          have hsq : (sumTo f N) ^ (2 ^ (r' + 1)) = (sumTo f N) ^ (2 ^ r') * (sumTo f N) ^ (2 ^ r') := by
            rw [Nat.pow_succ, Nat.mul_two, Int.pow_add]
          rw [hsq]; exact mul_self_nonneg _
        exact Int.mul_nonneg heven (Int.pow_nonneg (by omega))
      have hsq := Int.mul_le_mul hih hih hlhs_nn (Int.le_trans hlhs_nn hih)
      have hmul_m := Int.mul_le_mul_of_nonneg_left hmono (Int.pow_nonneg (by omega : (0 : Int) ≤ (N : Int)) : 0 ≤ (N : Int) ^ (2 ^ (r' + 2)))
      have hpow_f : (sumTo f N) ^ (2 ^ (r' + 1)) * (sumTo f N) ^ (2 ^ (r' + 1)) = (sumTo f N) ^ (2 ^ (r' + 2)) := by
        rw [← Int.pow_add, ← Nat.mul_two, ← Nat.pow_succ]
      have hpow_N1 : (N : Int) ^ (2 ^ (r' + 1)) * (N : Int) ^ (2 ^ (r' + 1)) = (N : Int) ^ (2 ^ (r' + 2)) := by
        rw [← Int.pow_add, ← Nat.mul_two, ← Nat.pow_succ]
      have hpow_N2 : (N : Int) ^ (r' + 2) * (N : Int) ^ (r' + 2) = (N : Int) ^ (r' + 1) * (N : Int) ^ (r' + 3) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
      have hcomb : (N : Int) ^ (r' + 1) * ((sumTo f N) ^ (2 ^ (r' + 2)) * (N : Int) ^ (r' + 3)) ≤
          (N : Int) ^ (r' + 1) * ((N : Int) ^ (2 ^ (r' + 2)) * gowersSum (r' + 2) N f) := by
        calc (N : Int) ^ (r' + 1) * ((sumTo f N) ^ (2 ^ (r' + 2)) * (N : Int) ^ (r' + 3))
            = ((sumTo f N) ^ (2 ^ (r' + 1)) * (N : Int) ^ (r' + 2)) *
              ((sumTo f N) ^ (2 ^ (r' + 1)) * (N : Int) ^ (r' + 2)) := by
                have := hpow_f; have := hpow_N2; grind
          _ ≤ ((N : Int) ^ (2 ^ (r' + 1)) * gowersSum (r' + 1) N f) *
              ((N : Int) ^ (2 ^ (r' + 1)) * gowersSum (r' + 1) N f) := hsq
          _ = (N : Int) ^ (2 ^ (r' + 2)) * (gowersSum (r' + 1) N f * gowersSum (r' + 1) N f) := by
                have := hpow_N1; grind
          _ ≤ (N : Int) ^ (2 ^ (r' + 2)) * ((N : Int) ^ (r' + 1) * gowersSum (r' + 2) N f) := hmul_m
          _ = (N : Int) ^ (r' + 1) * ((N : Int) ^ (2 ^ (r' + 2)) * gowersSum (r' + 2) N f) := by grind
      exact Int.le_of_mul_le_mul_left hcomb (Int.pow_pos (by omega))

private theorem gowersSum_mod_shift (N s : Nat) (hN : 1 ≤ N) (r : Nat) (f : Nat → Int) :
    gowersSum r N (fun x => f ((x + s) % N)) = gowersSum r N f := by
  induction r generalizing f with
  | zero => exact sumTo_mod_shift N s hN f
  | succ r ih =>
    cases r with
    | zero =>
      simp only [gowersSum, sumTo_mod_shift N s hN f]
    | succ r' =>
      simp only [gowersSum]
      apply sumTo_congr; intro h _
      have hdelta : deltaShift N h (fun x => f ((x + s) % N)) =
          (fun x => deltaShift N h f ((x + s) % N)) := by
        funext x; dsimp only [deltaShift]
        congr 2
        rw [Nat.add_mod ((x + s) % N), Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((x + h) % N), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hdelta, ih (deltaShift N h f)]

private theorem gowersSum_congr (N r : Nat) (hN : 1 ≤ N) {f g : Nat → Int}
    (h : ∀ x, x < N → f x = g x) : gowersSum r N f = gowersSum r N g := by
  induction r generalizing f g with
  | zero => exact sumTo_congr f g N h
  | succ r ih =>
    cases r with
    | zero => simp only [gowersSum, sumTo_congr f g N h]
    | succ r' =>
      simp only [gowersSum]
      apply sumTo_congr; intro s _
      apply ih
      intro x hx
      dsimp only [deltaShift]
      rw [h x hx, h ((x + s) % N) (Nat.mod_lt _ (by omega))]

private theorem gowersSum_delta_symm (N h : Nat) (hh1 : 1 ≤ h) (hhN : h < N)
    (r : Nat) (s : Nat → Int) :
    gowersSum r N (deltaShift N (N - h) s) = gowersSum r N (deltaShift N h s) := by
  have hN : 1 ≤ N := by omega
  rw [← gowersSum_mod_shift N (N - h) hN r (deltaShift N h s)]
  apply gowersSum_congr N r hN
  intro x hx
  dsimp only [deltaShift]
  have hback : ((x + (N - h)) % N + h) % N = x := by
    rw [Nat.add_mod ((x + (N - h)) % N), Nat.mod_mod, ← Nat.add_mod]
    have : x + (N - h) + h = x + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rw [hback, Int.mul_comm]

private theorem gowersSum_const_one (N r : Nat) (hr : 1 ≤ r) :
    gowersSum r N (fun _ => 1) = (N : Int) ^ (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      show (sumTo (fun _ => (1 : Int)) N) * (sumTo (fun _ => (1 : Int)) N) = (N : Int) ^ 2
      rw [sumTo_const, Int.mul_one, Int.pow_succ (N : Int) 1, Int.pow_one]
    | succ r' =>
      simp only [gowersSum]
      have h1 : ∀ h, h < N → gowersSum (r' + 1) N (deltaShift N h (fun _ => 1)) = (N : Int) ^ (r' + 2) := by
        intro h _
        have hd : deltaShift N h (fun _ => (1 : Int)) = fun _ => 1 := by funext x; simp [deltaShift]
        rw [hd, ih (by omega)]
      rw [sumTo_congr _ _ N h1, sumTo_const, Int.pow_succ (N : Int) (r' + 2), Int.mul_comm]

-- ============================================================================
-- Section 3: All-N Phase-Seam-Immune Eventually Periodic Lower Bound
-- ============================================================================

private theorem int_pow_sub_le_mul (a b : Int) (hb0 : 0 ≤ b) (hba : b ≤ a) (q : Nat) :
    a ^ (q + 1) - b ^ (q + 1) ≤ ((q + 1 : Nat) : Int) * (a - b) * a ^ q := by
  induction q with
  | zero => simp only [Nat.zero_add, Int.pow_one, Int.pow_zero, Int.mul_one]; omega
  | succ q ih =>
    have ha0 : 0 ≤ a := Int.le_trans hb0 hba
    have hstep : a ^ (q + 2) - b ^ (q + 2) = (a - b) * a ^ (q + 1) + b * (a ^ (q + 1) - b ^ (q + 1)) := by
      rw [Int.pow_succ a (q + 1), Int.pow_succ b (q + 1)]; grind
    have hmul_b : b * (a ^ (q + 1) - b ^ (q + 1)) ≤ a * (((q + 1 : Nat) : Int) * (a - b) * a ^ q) := by
      have h1 := Int.mul_le_mul_of_nonneg_left ih hb0
      have hnn : 0 ≤ ((q + 1 : Nat) : Int) * (a - b) * a ^ q :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.pow_nonneg ha0)
      have h2 := Int.mul_le_mul_of_nonneg_right hba hnn
      exact Int.le_trans h1 h2
    have hcomb : (a - b) * a ^ (q + 1) + a * (((q + 1 : Nat) : Int) * (a - b) * a ^ q) =
        ((q + 2 : Nat) : Int) * (a - b) * a ^ (q + 1) := by
      rw [Int.pow_succ a q]; grind
    calc a ^ (q + 2) - b ^ (q + 2)
        = (a - b) * a ^ (q + 1) + b * (a ^ (q + 1) - b ^ (q + 1)) := hstep
      _ ≤ (a - b) * a ^ (q + 1) + a * (((q + 1 : Nat) : Int) * (a - b) * a ^ q) := Int.add_le_add_left hmul_b _
      _ = ((q + 2 : Nat) : Int) * (a - b) * a ^ (q + 1) := hcomb

private theorem discrete_riemann_pow_lb (M S q : Nat) (hM : 1 ≤ M) (hS : 1 ≤ S) :
    (M : Int) ^ (q + 1) ≤
      ((q + 1 : Nat) : Int) * (S : Int) * sumTo (fun k => ((M - k * S : Nat) : Int) ^ q) ((M - 1) / S + 1) := by
  have htel : ∀ (n : Nat), n ≤ (M - 1) / S + 1 →
      (M : Int) ^ (q + 1) - ((M - n * S : Nat) : Int) ^ (q + 1) ≤
      ((q + 1 : Nat) : Int) * (S : Int) * sumTo (fun k => ((M - k * S : Nat) : Int) ^ q) n := by
    intro n hn
    induction n with
    | zero => simp [sumTo]
    | succ n ih =>
      have hih := ih (by omega)
      simp only [sumTo_succ, Int.mul_add]
      let a : Int := ((M - n * S : Nat) : Int)
      let b : Int := ((M - (n + 1) * S : Nat) : Int)
      have hba : b ≤ a := by
        dsimp only [a, b]
        have : n * S ≤ (n + 1) * S := Nat.mul_le_mul_right S (by omega)
        omega
      have hdiff_le : a - b ≤ (S : Int) := by dsimp only [a, b]; rw [Nat.succ_mul]; omega
      have hstep := int_pow_sub_le_mul a b (by dsimp only [b]; omega) hba q
      have hmul_S : ((q + 1 : Nat) : Int) * (a - b) * a ^ q ≤ ((q + 1 : Nat) : Int) * (S : Int) * a ^ q := by
        have hnn : 0 ≤ ((q + 1 : Nat) : Int) * a ^ q :=
          Int.mul_nonneg (by omega) (Int.pow_nonneg (by dsimp only [a]; omega))
        have h := Int.mul_le_mul_of_nonneg_right hdiff_le hnn
        grind
      have hstep' : a ^ (q + 1) - b ^ (q + 1) ≤ ((q + 1 : Nat) : Int) * (S : Int) * a ^ q :=
        Int.le_trans hstep hmul_S
      dsimp only [a, b] at hstep'
      omega
  have hfinal := htel ((M - 1) / S + 1) (Nat.le_refl _)
  have hzero : M - ((M - 1) / S + 1) * S = 0 := by
    have hdiv := Nat.div_add_mod (M - 1) S
    have hmod := Nat.mod_lt (M - 1) (by omega : 0 < S)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((M - 1) / S) S]; omega
  rw [hzero] at hfinal
  have hz0 : ((0 : Nat) : Int) ^ (q + 1) = 0 := by simp [Int.pow_succ]
  rw [hz0, Int.sub_zero] at hfinal
  exact hfinal

private theorem sumTo_delta_multiple_lb (s : Nat → Int) (hpm : ∀ t, s t * s t = 1)
    (P T0 N k : Nat) (hper : ∀ t, T0 ≤ t → s (t + P) = s t)
    (hkP : 2 * k * P + 2 * T0 ≤ N) :
    ((N - 2 * T0 - 2 * k * P : Nat) : Int) ≤ sumTo (deltaShift N (k * P) s) N := by
  have hper_k : ∀ (k' t : Nat), T0 ≤ t → s (t + k' * P) = s t := by
    intro k'
    induction k' with
    | zero => intro t _; simp
    | succ k' ihk =>
      intro t ht
      have : t + (k' + 1) * P = (t + k' * P) + P := by rw [Nat.succ_mul]; omega
      rw [this, hper (t + k' * P) (by omega), ihk t ht]
  have hpt : ∀ x, x < N →
      (if T0 ≤ x ∧ x + k * P < N then (1 : Int) else -1) ≤ deltaShift N (k * P) s x := by
    intro x hx
    dsimp only [deltaShift]
    by_cases hgood : T0 ≤ x ∧ x + k * P < N
    · simp only [hgood]
      rw [Nat.mod_eq_of_lt hgood.2, hper_k k x hgood.1, hpm x]
      exact Int.le_refl 1
    · simp only [hgood, ↓reduceIte]
      have h1 : s x = 1 ∨ s x = -1 := by
        have : (s x - 1) * (s x + 1) = 0 := by have := hpm x; grind
        rcases Int.mul_eq_zero.mp this with h' | h'
        · left; omega
        · right; omega
      have h2 : s ((x + k * P) % N) = 1 ∨ s ((x + k * P) % N) = -1 := by
        have : (s ((x + k * P) % N) - 1) * (s ((x + k * P) % N) + 1) = 0 := by
          have := hpm ((x + k * P) % N); grind
        rcases Int.mul_eq_zero.mp this with h' | h'
        · left; omega
        · right; omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> omega
  have hsum_le := sumTo_le_sumTo _ _ N hpt
  have hkP_le : k * P ≤ N := by
    have : k * P ≤ 2 * k * P := by
      have h1 : 1 * (k * P) ≤ 2 * (k * P) := Nat.mul_le_mul_right (k * P) (by omega)
      have h2 : 2 * (k * P) = 2 * k * P := by rw [Nat.mul_assoc]
      omega
    omega
  have heval : ∀ n : Nat, n ≤ N →
      sumTo (fun x => if T0 ≤ x ∧ x + k * P < N then (1 : Int) else -1) n =
      if n ≤ T0 then -(n : Int)
      else if n + k * P ≤ N then ((n : Int) - 2 * (T0 : Int))
      else (2 * ((N - k * P : Nat) : Int) - 2 * (T0 : Int) - (n : Int)) := by
    intro n hn
    induction n with
    | zero => simp [sumTo]
    | succ n ihn =>
      rw [sumTo_succ, ihn (by omega)]
      by_cases h1 : n + 1 ≤ T0
      · have h2 : n ≤ T0 := by omega
        have hnot : ¬(T0 ≤ n ∧ n + k * P < N) := by omega
        simp [h1, h2, hnot]; omega
      · by_cases h2 : n ≤ T0
        · have hne : n = T0 := by omega
          have h2kp : 2 * k * P = 2 * (k * P) := Nat.mul_assoc 2 k P
          rw [hne]
          have h1' : ¬(T0 + 1 ≤ T0) := by omega
          have hgood : T0 ≤ T0 ∧ T0 + k * P < N := ⟨Nat.le_refl _, by omega⟩
          have hle : T0 + 1 + k * P ≤ N := by omega
          simp [h1', hgood, hle]; omega
        · by_cases h3 : n + 1 + k * P ≤ N
          · have h3' : n + k * P ≤ N := by omega
            have hgood : T0 ≤ n ∧ n + k * P < N := ⟨by omega, by omega⟩
            simp [h1, h2, h3, h3', hgood]; omega
          · by_cases h3' : n + k * P ≤ N
            · have heq : n + k * P = N := by omega
              have hnot : ¬(T0 ≤ n ∧ n + k * P < N) := by omega
              simp [h1, h2, h3, h3', hnot]; omega
            · have hnot : ¬(T0 ≤ n ∧ n + k * P < N) := by omega
              simp [h1, h2, h3, h3', hnot]; omega
  have hN_eval := heval N (Nat.le_refl N)
  by_cases hT0 : N ≤ T0
  · omega
  · by_cases hk0 : k * P = 0
    · simp only [hT0, show N + k * P ≤ N by omega, ↓reduceIte] at hN_eval
      have hcast : ((N - 2 * T0 - 2 * k * P : Nat) : Int) = (N : Int) - 2 * (T0 : Int) := by
        have : 2 * k * P = 2 * (k * P) := by rw [Nat.mul_assoc]
        rw [this, hk0]; omega
      rw [hcast, ← hN_eval]; exact hsum_le
    · have hnot : ¬(N + k * P ≤ N) := by omega
      simp only [hT0, hnot, ↓reduceIte] at hN_eval
      have hcast : ((N - 2 * T0 - 2 * k * P : Nat) : Int) =
          2 * ((N - k * P : Nat) : Int) - 2 * (T0 : Int) - (N : Int) := by
        have : 2 * k * P = 2 * (k * P) := by rw [Nat.mul_assoc]
        omega
      rw [hcast, ← hN_eval]; exact hsum_le

private def inSym (P N : Nat) : Nat → Nat → Bool
  | 0, h => h == 0
  | r + 1, h => inSym P N r h || (h == (r + 1) * P) || (h == N - (r + 1) * P)

private theorem eventually_periodic_gowers_all_N_core
    (s : Nat → Int) (hpm : ∀ t, s t * s t = 1)
    (P T0 N : Nat) (hP : 1 ≤ P) (hN : 2 * T0 < N)
    (hper : ∀ t, T0 ≤ t → s (t + P) = s t)
    (d : Nat) (hd : 2 ≤ d) :
    let q := 2 ^ (d - 1)
    ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ q * gowersSum d N s +
      ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ (q + d) ≥
      (N : Int) ^ d * ((N - 2 * T0 : Nat) : Int) ^ (q + 1) := by
  intro q
  have hN1 : 1 ≤ N := by omega
  let M : Nat := N - 2 * T0
  let S : Nat := 2 * P
  let K : Nat := (M - 1) / S
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hGd_extract :
      2 * sumTo (fun k => gowersSum (d - 1) N (deltaShift N (k * P) s)) (K + 1) - (N : Int) ^ d ≤
      gowersSum d N s := by
    have hGd_def : gowersSum d N s = sumTo (fun h => gowersSum (d - 1) N (deltaShift N h s)) N := by
      cases d with
      | zero => omega
      | succ d' =>
        cases d' with
        | zero => omega
        | succ d'' => rfl
    rw [hGd_def]
    let f : Nat → Int := fun h => gowersSum (d - 1) N (deltaShift N h s)
    have hf_nn : ∀ h, 0 ≤ f h := fun h => (gowers_square_identity_and_monotonicity N hN1 _).1 (d - 1) (by omega)
    have hK_bound : 2 * K * P ≤ M - 1 := by
      dsimp only [K, S]
      have hdiv := Nat.div_mul_le_self (M - 1) (2 * P)
      have : 2 * ((M - 1) / (2 * P)) * P = ((M - 1) / (2 * P)) * (2 * P) := by grind
      omega
    have hinSym_false : ∀ (r h : Nat),
        inSym P N r h = true → h = 0 ∨ ∃ k, k < r ∧ (h = (k + 1) * P ∨ h = N - (k + 1) * P) := by
      intro r
      induction r with
      | zero =>
        intro h ht; left; exact eq_of_beq ht
      | succ r ihr =>
        intro h ht
        simp only [inSym, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (hprev | h1) | h2
        · rcases ihr h hprev with h0 | ⟨k, hk, hl⟩
          · exact Or.inl h0
          · exact Or.inr ⟨k, by omega, hl⟩
        · exact Or.inr ⟨r, Nat.lt_succ_self r, Or.inl h1⟩
        · exact Or.inr ⟨r, Nat.lt_succ_self r, Or.inr h2⟩
    have hsingle : ∀ (idx : Nat), idx < N → sumTo (fun h => if h == idx then f h else 0) N = f idx := by
      intro idx hidx
      have hgen : ∀ (n : Nat), sumTo (fun h => if h == idx then f h else 0) n = if idx < n then f idx else 0 := by
        intro n
        induction n with
        | zero => simp [sumTo]
        | succ n ihn =>
          simp only [sumTo_succ, ihn]
          by_cases h1 : n = idx
          · subst h1; simp
          · by_cases h2 : idx < n
            · simp [beq_false_of_ne h1, h2, show idx < n + 1 by omega]
            · simp [beq_false_of_ne h1, h2, show ¬(idx < n + 1) by omega]
      rw [hgen N]; simp [hidx]
    have hind : ∀ (r : Nat), r ≤ K →
        f 0 + sumTo (fun k => f ((k + 1) * P) + f (N - (k + 1) * P)) r ≤
        sumTo (fun h => if inSym P N r h then f h else 0) N := by
      intro r hr
      induction r with
      | zero =>
        simp only [sumTo, Int.add_zero]
        have h0 : sumTo (fun h => if inSym P N 0 h then f h else 0) N = f 0 := hsingle 0 (by omega)
        rw [h0]; exact Int.le_refl _
      | succ r ihr =>
        have hih := ihr (by omega)
        simp only [sumTo_succ]
        let a1 := (r + 1) * P
        let a2 := N - (r + 1) * P
        have ha1_pos : 0 < a1 := Nat.mul_pos (by omega) (by omega)
        have h2a1 : 2 * (r + 1) * P = (r + 1) * P + (r + 1) * P := by grind
        have h2a1_le : 2 * (r + 1) * P ≤ 2 * K * P := Nat.mul_le_mul_right P (by omega)
        have ha1_lt : a1 < a2 := by dsimp only [a1, a2, M] at *; omega
        have ha2_lt : a2 < N := by dsimp only [a2]; omega
        have ha1_not_prev : inSym P N r a1 = false := by
          cases h' : inSym P N r a1
          · rfl
          · exfalso
            rcases hinSym_false r a1 h' with h0 | ⟨k, hk, h1 | h2⟩
            · omega
            · dsimp only [a1] at h1
              have : (k + 1) * P < (r + 1) * P := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
            · dsimp only [a1, M] at *
              have : (k + 1) * P < (r + 1) * P := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
        have ha2_not_prev : inSym P N r a2 = false := by
          cases h' : inSym P N r a2
          · rfl
          · exfalso
            rcases hinSym_false r a2 h' with h0 | ⟨k, hk, h1 | h2⟩
            · omega
            · dsimp only [a2, M] at *
              have : (k + 1) * P < (r + 1) * P := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
            · dsimp only [a2, M] at *
              have : (k + 1) * P < (r + 1) * P := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
              omega
        have hpt : ∀ h, h < N →
            (if inSym P N (r + 1) h then f h else 0) =
            (if inSym P N r h then f h else 0) + (if h == a1 then f h else 0) + (if h == a2 then f h else 0) := by
          intro h _
          have hstep : inSym P N (r + 1) h = (inSym P N r h || h == a1 || h == a2) := rfl
          rw [hstep]
          by_cases hA : h = a1
          · rw [hA, ha1_not_prev, beq_self_eq_true, beq_false_of_ne (by omega : a1 ≠ a2)]; simp
          · by_cases hB : h = a2
            · rw [hB, ha2_not_prev, beq_false_of_ne (by omega : a2 ≠ a1), beq_self_eq_true]; simp
            · rw [beq_false_of_ne hA, beq_false_of_ne hB]
              cases inSym P N r h <;> simp
        have hsplit : sumTo (fun h => if inSym P N (r + 1) h then f h else 0) N =
            sumTo (fun h => if inSym P N r h then f h else 0) N + f a1 + f a2 := by
          rw [sumTo_congr _ _ N hpt, sumTo_add_fn, sumTo_add_fn, hsingle a1 (by omega), hsingle a2 ha2_lt]
        rw [hsplit]
        dsimp only [a1, a2]
        omega
    have hindK := hind K (Nat.le_refl K)
    have hle_full : sumTo (fun h => if inSym P N K h then f h else 0) N ≤ sumTo f N :=
      sumTo_le_sumTo _ _ N (fun h _ => by cases inSym P N K h <;> simp [hf_nn h])
    have hsym_sum : sumTo (fun k => f ((k + 1) * P) + f (N - (k + 1) * P)) K =
        2 * sumTo (fun k => f ((k + 1) * P)) K := by
      have hrew : ∀ k, k < K → f ((k + 1) * P) + f (N - (k + 1) * P) = 2 * f ((k + 1) * P) := by
        intro k hk
        have hpos_k : 1 ≤ (k + 1) * P := Nat.mul_pos (by omega) (by omega)
        have hlt_k : (k + 1) * P < N := by
          have h1 : 2 * (k + 1) * P ≤ 2 * K * P := Nat.mul_le_mul_right P (by omega)
          have h2 : 2 * (k + 1) * P = (k + 1) * P + (k + 1) * P := by grind
          dsimp only [M] at *; omega
        have hs := gowersSum_delta_symm N ((k + 1) * P) hpos_k hlt_k (d - 1) s
        dsimp only [f]; rw [hs]; omega
      rw [sumTo_congr _ _ K hrew, sumTo_mul_left]
    have hf0 : f 0 = (N : Int) ^ d := by
      dsimp only [f]
      have hd0 : ∀ x, x < N → deltaShift N 0 s x = 1 := by
        intro x hx; dsimp only [deltaShift]; rw [Nat.add_zero, Nat.mod_eq_of_lt hx, hpm x]
      rw [gowersSum_congr N (d - 1) hN1 hd0, gowersSum_const_one N (d - 1) (by omega)]
      congr 1; omega
    have hhead : sumTo (fun k => f (k * P)) (K + 1) = f 0 + sumTo (fun k => f ((k + 1) * P)) K := by
      have h := sumTo_split_head (fun k => f (k * P)) K
      simpa [Nat.zero_mul] using h
    rw [hsym_sum] at hindK
    have hcomb : 2 * sumTo (fun k => f (k * P)) (K + 1) - (N : Int) ^ d =
        f 0 + 2 * sumTo (fun k => f ((k + 1) * P)) K := by rw [hhead, hf0]; omega
    rw [hcomb]
    exact Int.le_trans hindK hle_full
  have hterm_lb : ∀ k, k < K + 1 →
      ((M - k * S : Nat) : Int) ^ q * (N : Int) ^ d ≤
      (N : Int) ^ q * gowersSum (d - 1) N (deltaShift N (k * P) s) := by
    intro k hk
    have hkP : 2 * k * P + 2 * T0 ≤ N := by
      have h1 : k ≤ K := by omega
      have hdiv := Nat.div_mul_le_self (M - 1) (2 * P)
      have h2 : 2 * k * P ≤ ((M - 1) / (2 * P)) * (2 * P) := by
        have h3 : k * (2 * P) ≤ ((M - 1) / (2 * P)) * (2 * P) := Nat.mul_le_mul_right (2 * P) h1
        have h4 : 2 * k * P = k * (2 * P) := by grind
        omega
      omega
    have hmean := sumTo_delta_multiple_lb s hpm P T0 N k hper hkP
    have hsub_eq : N - 2 * T0 - 2 * k * P = M - k * S := by
      dsimp only [M, S]
      have : 2 * k * P = k * (2 * P) := by grind
      rw [this]
    rw [hsub_eq] at hmean
    have hpow_le : ((M - k * S : Nat) : Int) ^ q ≤ (sumTo (deltaShift N (k * P) s) N) ^ q := by
      have hnn : (0 : Int) ≤ ((M - k * S : Nat) : Int) := by omega
      have hmono_pow : ∀ (a b : Int) (e : Nat), 0 ≤ a → a ≤ b → a ^ e ≤ b ^ e := by
        intro a b e ha hab
        induction e with
        | zero => simp
        | succ e ihe =>
          rw [Int.pow_succ, Int.pow_succ]
          exact Int.mul_le_mul ihe hab ha (Int.pow_nonneg (Int.le_trans ha hab))
      exact hmono_pow _ _ q hnn hmean
    have hmul_N := Int.mul_le_mul_of_nonneg_right hpow_le (Int.pow_nonneg (by omega : (0 : Int) ≤ (N : Int)) : 0 ≤ (N : Int) ^ d)
    have hgm := gowersSum_ge_mean_pow N hN1 (d - 1) (by omega) (deltaShift N (k * P) s)
    have hd_eq : d - 1 + 1 = d := by omega
    rw [hd_eq] at hgm
    exact Int.le_trans hmul_N hgm
  have hsum_terms :
      sumTo (fun k => ((M - k * S : Nat) : Int) ^ q) (K + 1) * (N : Int) ^ d ≤
      (N : Int) ^ q * sumTo (fun k => gowersSum (d - 1) N (deltaShift N (k * P) s)) (K + 1) := by
    have hmul_r : ∀ (n : Nat) (a : Nat → Int) (c : Int), sumTo (fun k => a k * c) n = sumTo a n * c := by
      intro n a c
      induction n with
      | zero => simp [sumTo]
      | succ n ihn => simp only [sumTo_succ, ihn, Int.add_mul]
    rw [← hmul_r, ← sumTo_mul_left]
    exact sumTo_le_sumTo _ _ (K + 1) hterm_lb
  have hriem := discrete_riemann_pow_lb M S q hM1 hS
  have hriem_N := Int.mul_le_mul_of_nonneg_left hriem (Int.pow_nonneg (by omega : (0 : Int) ≤ (N : Int)) : 0 ≤ (N : Int) ^ d)
  have hcoef_nn : 0 ≤ ((q + 1 : Nat) : Int) * (P : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hsum_mul := Int.mul_le_mul_of_nonneg_left hsum_terms (Int.mul_nonneg hcoef_nn (by omega : (0 : Int) ≤ 2))
  have hGd_mul := Int.mul_le_mul_of_nonneg_left hGd_extract
    (Int.mul_nonneg hcoef_nn (Int.pow_nonneg (by omega : (0 : Int) ≤ (N : Int)) : 0 ≤ (N : Int) ^ q))
  have hpow_qd : (N : Int) ^ q * (N : Int) ^ d = (N : Int) ^ (q + d) := by rw [← Int.pow_add]
  have hS_cast : (S : Int) = 2 * (P : Int) := by dsimp only [S]; omega
  calc (N : Int) ^ d * ((M : Int) ^ (q + 1))
      ≤ (N : Int) ^ d * (((q + 1 : Nat) : Int) * (S : Int) * sumTo (fun k => ((M - k * S : Nat) : Int) ^ q) (K + 1)) := hriem_N
    _ = ((q + 1 : Nat) : Int) * (P : Int) * 2 * (sumTo (fun k => ((M - k * S : Nat) : Int) ^ q) (K + 1) * (N : Int) ^ d) := by
          rw [hS_cast]; grind
    _ ≤ ((q + 1 : Nat) : Int) * (P : Int) * 2 * ((N : Int) ^ q * sumTo (fun k => gowersSum (d - 1) N (deltaShift N (k * P) s)) (K + 1)) := hsum_mul
    _ = ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ q * (2 * sumTo (fun k => gowersSum (d - 1) N (deltaShift N (k * P) s)) (K + 1) - (N : Int) ^ d) +
        ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ (q + d) := by
          have := hpow_qd; grind
    _ ≤ ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ q * gowersSum d N s +
        ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ (q + d) := Int.add_le_add_right hGd_mul _

/-- Phase-seam-immune all-`N` Gowers lower bound for eventually `P`-periodic `±1`-valued
sequences (without assuming `P ∣ N`), together with the resulting sufficient criterion for
`Rule30Prize.Problem1`. For every fixed `d ≥ 2`, setting `q := 2 ^ (d - 1)`:
1. If `s : Nat → Int` satisfies `∀ t, s t * s t = 1` and `∀ t ≥ T0, s (t + P) = s t` with
   `1 ≤ P` and `2 * T0 < N`, then
   `((q + 1) * P) * N ^ q * gowersSum d N s + ((q + 1) * P) * N ^ (q + d) ≥ N ^ d * (N - 2 * T0) ^ (q + 1)`.
2. Consequently, if for every `P ≥ 1` and `T0 : Nat` there exists `N > 2 * T0` where
   `t ↦ if center t then -1 else 1` strictly reverses that inequality, then `Rule30Prize.Problem1` holds.
   Whether this sufficient antecedent holds for `center` remains open. -/
theorem eventually_periodic_gowers_all_N_lower_bound (d : Nat) (hd : 2 ≤ d) :
    let q := 2 ^ (d - 1)
    (∀ (s : Nat → Int), (∀ t, s t * s t = 1) →
      ∀ (P T0 N : Nat), 1 ≤ P → 2 * T0 < N →
      (∀ t, T0 ≤ t → s (t + P) = s t) →
      ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ q * gowersSum d N s +
        ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ (q + d) ≥
        (N : Int) ^ d * ((N - 2 * T0 : Nat) : Int) ^ (q + 1)) ∧
    ((∀ (P T0 : Nat), 1 ≤ P → ∃ N : Nat, 2 * T0 < N ∧
        ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ q *
          gowersSum d N (fun t => if center t then -1 else 1) +
        ((q + 1 : Nat) : Int) * (P : Int) * (N : Int) ^ (q + d) <
        (N : Int) ^ d * ((N - 2 * T0 : Nat) : Int) ^ (q + 1)) → Problem1) := by
  intro q
  refine ⟨fun s hpm P T0 N hP hN hper =>
    eventually_periodic_gowers_all_N_core s hpm P T0 N hP hN hper d hd, ?_⟩
  intro hsmall hep
  rcases hep with ⟨T0, P, hP, hper⟩
  rcases hsmall P T0 hP with ⟨N, hN, hlt⟩
  have hpm : ∀ t, (if Rule30Prize.center t then (-1 : Int) else 1) *
      (if Rule30Prize.center t then -1 else 1) = 1 := by
    intro t; cases Rule30Prize.center t <;> rfl
  have hper_spin : ∀ t, T0 ≤ t →
      (if Rule30Prize.center (t + P) then (-1 : Int) else 1) = (if Rule30Prize.center t then -1 else 1) := by
    intro t ht; rw [hper t ht]
  have hlb := eventually_periodic_gowers_all_N_core (fun t => if Rule30Prize.center t then -1 else 1)
    hpm P T0 N hP hN hper_spin d hd
  dsimp only [q] at hlt
  dsimp only at hlb
  omega

-- ============================================================================
-- Section 4: Multiple-N Purely Periodic Lower Bound & Realized (d=2, P=4) Witness
-- ============================================================================

/-- Multiple-`N` (`N = m * P`) Gowers lower bound for purely `P`-periodic `±1`-valued sequences,
together with an exact all-`m` equality witness at `d = 2, P = 4` on one constructed bi-infinite
Rule 30 configuration:
1. For every `s : Nat → Int` with `∀ t, s t * s t = 1`, `P ≥ 1`, `m ≥ 1`, `∀ t, s (t + P) = s t`,
   and `d ≥ 1`:
   `(P ^ (d - 1) - (P - 1) ^ (d - 1)) * (m * P) ^ (d + 1) ≤ P ^ (d - 1) * gowersSum d (m * P) s`.
2. At `d = 2, P = 4`, there exists `x : Int → Bool` (constructed via `Rule30Realization.realize`,
   distinct from the single-cell seed) whose column `0` evolution `t ↦ evol x t 0` is purely
   `4`-periodic and attains exact equality
   `4 ^ 1 * gowersSum 2 (m * 4) (fun t => if evol x t 0 then -1 else 1) = (4 ^ 1 - 3 ^ 1) * (m * 4) ^ 3`
   for every `m ≥ 1`. Sharpness is proved only for this `(d = 2, P = 4)` witness. -/
theorem pure_periodic_gowers_multiple_N_sharp_bound :
    (∀ (s : Nat → Int), (∀ t, s t * s t = 1) →
      ∀ (P m : Nat), 1 ≤ P → 1 ≤ m →
      (∀ t, s (t + P) = s t) →
      ∀ (d : Nat), 1 ≤ d →
      ((P : Int) ^ (d - 1) - ((P - 1 : Nat) : Int) ^ (d - 1)) * ((m * P : Nat) : Int) ^ (d + 1) ≤
        (P : Int) ^ (d - 1) * gowersSum d (m * P) s) ∧
    (∃ x : Int → Bool, (∀ t, evol x (t + 4) 0 = evol x t 0) ∧
      ∀ m : Nat, 1 ≤ m →
        (4 : Int) ^ 1 * gowersSum 2 (m * 4) (fun t => if evol x t 0 then -1 else 1) =
          ((4 : Int) ^ 1 - (3 : Int) ^ 1) * ((m * 4 : Nat) : Int) ^ 3) := by
  constructor
  · intro s hpm P m hP hm hper d hd
    have hN1 : 1 ≤ m * P := Nat.mul_pos (by omega) (by omega)
    have hper_mod_P : ∀ (f : Nat → Int), (∀ t, f (t + P) = f t) → ∀ t, f (t % P) = f t := by
      intro f hf t
      have hdiv : ∀ q r, f (r + q * P) = f r := by
        intro q r
        induction q with
        | zero => simp
        | succ q ihq =>
          have : r + (q + 1) * P = (r + q * P) + P := by rw [Nat.succ_mul]; omega
          rw [this, hf, ihq]
      have hdecomp := Nat.div_add_mod t P
      have h1 : t = t % P + (t / P) * P := by rw [Nat.mul_comm]; omega
      conv => rhs; rw [h1]
      exact (hdiv (t / P) (t % P)).symm
    have hgen : ∀ (d' : Nat) (f : Nat → Int), 1 ≤ d' → (∀ t, f t * f t = 1) → (∀ t, f (t + P) = f t) →
        ((P : Int) ^ (d' - 1) - ((P - 1 : Nat) : Int) ^ (d' - 1)) * ((m * P : Nat) : Int) ^ (d' + 1) ≤
        (P : Int) ^ (d' - 1) * gowersSum d' (m * P) f := by
      intro d'
      induction d' with
      | zero => intro _ h _ _; omega
      | succ d' ih =>
        cases d' with
        | zero =>
          intro f _ _ _
          simp only [Nat.sub_self, Int.pow_zero, Int.sub_self, Int.zero_mul, Int.one_mul]
          exact (gowers_square_identity_and_monotonicity (m * P) hN1 f).1 1 (Nat.le_refl 1)
        | succ d'' =>
          intro f _ hfpm hfper
          simp only [show d'' + 2 - 1 = d'' + 1 by omega]
          have hGd : gowersSum (d'' + 2) (m * P) f =
              sumTo (fun h => gowersSum (d'' + 1) (m * P) (deltaShift (m * P) h f)) (m * P) := rfl
          rw [hGd, ← sumTo_mul_left]
          have hpt : ∀ h, h < m * P →
              (if h % P = 0 then (P : Int) ^ (d'' + 1) * ((m * P : Nat) : Int) ^ (d'' + 2)
               else (P : Int) * (((P : Int) ^ d'' - ((P - 1 : Nat) : Int) ^ d'') * ((m * P : Nat) : Int) ^ (d'' + 2))) ≤
              (P : Int) ^ (d'' + 1) * gowersSum (d'' + 1) (m * P) (deltaShift (m * P) h f) := by
            intro h _
            by_cases hdiv : h % P = 0
            · simp only [hdiv, ↓reduceIte]
              have h1 : ∀ x, x < m * P → deltaShift (m * P) h f x = 1 := by
                intro x _
                dsimp only [deltaShift]
                have hmod : ((x + h) % (m * P)) % P = x % P := by
                  have hdvd : P ∣ m * P := ⟨m, Nat.mul_comm m P⟩
                  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hdiv, Nat.add_zero, Nat.mod_mod]
                rw [← hper_mod_P f hfper ((x + h) % (m * P)), hmod, hper_mod_P f hfper x, hfpm x]
              rw [gowersSum_congr (m * P) (d'' + 1) hN1 h1, gowersSum_const_one (m * P) (d'' + 1) (by omega)]
              exact Int.le_refl _
            · simp only [hdiv, ↓reduceIte]
              have hdf_pm : ∀ t, deltaShift (m * P) h f t * deltaShift (m * P) h f t = 1 := by
                intro t; dsimp only [deltaShift]
                have h1 := hfpm t; have h2 := hfpm ((t + h) % (m * P)); grind
              have hdf_per : ∀ t, deltaShift (m * P) h f (t + P) = deltaShift (m * P) h f t := by
                intro t; dsimp only [deltaShift]
                rw [hfper t]
                congr 1
                have hmod : ((t + P + h) % (m * P)) % P = ((t + h) % (m * P)) % P := by
                  have hdvd : P ∣ m * P := ⟨m, Nat.mul_comm m P⟩
                  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
                  have : t + P + h = (t + h) + P := by omega
                  rw [this, Nat.add_mod_right]
                rw [← hper_mod_P f hfper ((t + P + h) % (m * P)), hmod, hper_mod_P f hfper]
              have hih := ih (deltaShift (m * P) h f) (by omega) hdf_pm hdf_per
              simp only [show d'' + 1 - 1 = d'' by omega] at hih
              have hmul := Int.mul_le_mul_of_nonneg_left hih (by omega : (0 : Int) ≤ (P : Int))
              rw [Int.pow_succ (P : Int) d'']
              grind
          have hsum_le := sumTo_le_sumTo _ _ (m * P) hpt
          have hcount_mul : ∀ (q : Nat),
              sumTo (fun h => if h % P = 0 then (1 : Int) else 0) (q * P) = (q : Int) := by
            intro q
            induction q with
            | zero => simp [sumTo]
            | succ q ihq =>
              have hstep : ∀ (r : Nat), r ≤ P →
                  sumTo (fun h => if h % P = 0 then (1 : Int) else 0) (q * P + r) =
                  (q : Int) + (if 1 ≤ r then 1 else 0) := by
                intro r hr
                induction r with
                | zero => simp [ihq]
                | succ r ihr =>
                  have hadd : q * P + (r + 1) = (q * P + r) + 1 := by omega
                  rw [hadd, sumTo_succ, ihr (by omega)]
                  cases r with
                  | zero => simp
                  | succ r' =>
                    have hne' : (r' + 1) % P ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
                    simp [hne']
              have := hstep P (Nat.le_refl P)
              rw [Nat.succ_mul]
              simpa [hP] using this
          let A : Int := (P : Int) ^ (d'' + 1) * ((m * P : Nat) : Int) ^ (d'' + 2)
          let B : Int := (P : Int) * (((P : Int) ^ d'' - ((P - 1 : Nat) : Int) ^ d'') * ((m * P : Nat) : Int) ^ (d'' + 2))
          have hsum_eval : sumTo (fun h => if h % P = 0 then A else B) (m * P) =
              (m : Int) * A + (((m * P : Nat) : Int) - (m : Int)) * B := by
            have hrew : ∀ h, h < m * P → (if h % P = 0 then A else B) = B + (A - B) * (if h % P = 0 then (1 : Int) else 0) := by
              intro h _; split <;> grind
            rw [sumTo_congr _ _ (m * P) hrew, sumTo_add_fn, sumTo_const, sumTo_mul_left, hcount_mul m]
            grind
          have halg : (m : Int) * A + (((m * P : Nat) : Int) - (m : Int)) * B =
              ((P : Int) ^ (d'' + 1) - ((P - 1 : Nat) : Int) ^ (d'' + 1)) * ((m * P : Nat) : Int) ^ (d'' + 3) := by
            dsimp only [A, B]
            have hPm1 : ((P - 1 : Nat) : Int) = (P : Int) - 1 := by omega
            have hmP : ((m * P : Nat) : Int) = (m : Int) * (P : Int) := Int.natCast_mul m P
            rw [Int.pow_succ ((m * P : Nat) : Int) (d'' + 2),
                Int.pow_succ (P : Int) d'',
                Int.pow_succ ((P - 1 : Nat) : Int) d'',
                hPm1, hmP]
            grind
          rw [hsum_eval, halg] at hsum_le
          exact hsum_le
    exact hgen d s hd hpm hper
  · let c4 : Nat → Bool := fun t => decide (t % 4 = 3)
    let x4 : Int → Bool := Rule30Realization.conf (fun _ => false) c4
    have hx4 : ∀ t, evol x4 t 0 = c4 t := (realize (fun _ => false) c4).2
    refine ⟨x4, fun t => ?_, fun m hm => ?_⟩
    · rw [hx4 (t + 4), hx4 t]; dsimp only [c4]; simp [Nat.add_mod_right]
    · let s4 : Nat → Int := fun t => if c4 t then -1 else 1
      have hs4_eq : (fun t => if evol x4 t 0 then (-1 : Int) else 1) = s4 := by
        funext t; simp only [s4, hx4 t]
      rw [hs4_eq]
      have hdelta_sum : ∀ h : Nat, h < m * 4 →
          sumTo (deltaShift (m * 4) h s4) (m * 4) = if h % 4 = 0 then ((m * 4 : Nat) : Int) else 0 := by
        intro h _
        have hblock : ∀ (q : Nat),
            sumTo (deltaShift (m * 4) h s4) (q * 4) = if h % 4 = 0 then ((q * 4 : Nat) : Int) else 0 := by
          intro q
          induction q with
          | zero => simp [sumTo]
          | succ q ihq =>
            have hstep : (q + 1) * 4 = q * 4 + 4 := by omega
            rw [hstep]
            simp only [sumTo_succ, ihq]
            have hval : ∀ r : Nat, deltaShift (m * 4) h s4 (q * 4 + r) =
                (if decide (r % 4 = 3) then (-1 : Int) else 1) *
                (if decide ((r + h % 4) % 4 = 3) then -1 else 1) := by
              intro r
              dsimp only [deltaShift, s4, c4]
              have h1 : (q * 4 + r) % 4 = r % 4 := by
                rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
              have h2 : ((q * 4 + r + h) % (m * 4)) % 4 = (r + h % 4) % 4 := by
                have hdvd : 4 ∣ m * 4 := ⟨m, Nat.mul_comm m 4⟩
                rw [Nat.mod_mod_of_dvd _ hdvd]
                omega
              simp only [h1, h2]
            have h0 := hval 0; have h1 := hval 1; have h2 := hval 2; have h3 := hval 3
            simp only [Nat.add_zero] at h0
            rw [show q * 4 + 3 = q * 4 + 2 + 1 by omega] at h3
            rw [show q * 4 + 2 = q * 4 + 1 + 1 by omega] at h2 h3
            rw [h0, h1, h2, h3]
            have hmod4 : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 := by omega
            rcases hmod4 with hm4 | hm4 | hm4 | hm4 <;> simp [hm4] <;> omega
        exact hblock m
      have hGd : gowersSum 2 (m * 4) s4 = sumTo (fun h =>
          if h % 4 = 0 then ((m * 4 : Nat) : Int) * ((m * 4 : Nat) : Int) else 0) (m * 4) := by
        simp only [gowersSum]
        apply sumTo_congr; intro h hh
        rw [hdelta_sum h hh]
        split <;> simp
      rw [hGd]
      have hcount : ∀ (q : Nat) (C : Int),
          sumTo (fun h => if h % 4 = 0 then C else 0) (q * 4) = (q : Int) * C := by
        intro q C
        induction q with
        | zero => simp [sumTo]
        | succ q ihq =>
          have hstep : (q + 1) * 4 = q * 4 + 4 := by omega
          rw [hstep]
          simp only [sumTo_succ, ihq]
          have h0 : (q * 4) % 4 = 0 := Nat.mul_mod_left q 4
          have h1 : (q * 4 + 1) % 4 = 1 := by omega
          have h2 : (q * 4 + 2) % 4 = 2 := by omega
          have h3 : (q * 4 + 3) % 4 = 3 := by omega
          rw [show q * 4 + 1 + 1 = q * 4 + 2 by omega, show q * 4 + 2 + 1 = q * 4 + 3 by omega,
              h0, h1, h2, h3]
          simp; grind
      rw [hcount m (((m * 4 : Nat) : Int) * ((m * 4 : Nat) : Int))]
      have hm4 : ((m * 4 : Nat) : Int) = (m : Int) * 4 := Int.natCast_mul m 4
      rw [Int.pow_succ ((m * 4 : Nat) : Int) 2, Int.pow_succ ((m * 4 : Nat) : Int) 1,
          Int.pow_one, Int.pow_one, Int.pow_one, hm4]
      grind

-- ============================================================================
-- Section 5: Finite Calibration Checks (Non-Vacuity Verification)
-- ============================================================================

private example :
    gowersSum 2 4 (fun t => if decide (t % 4 = 3) then -1 else 1) = 16 ∧
    gowersSum 2 3 (fun t => if t % 2 = 1 then -1 else 1) = 11 := by
  decide

end Ruliology.CellularAutomata.Rule30PeriodicGowersLowerBounds
