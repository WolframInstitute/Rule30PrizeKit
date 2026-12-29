module

public import Ruliology.CellularAutomata.Rule30CheckerboardLock

/-!
# Rule 30 on the checkerboard: backward screening cones, two-cell and well-separated lock entry

This module extends `Rule30CheckerboardLock` (including its `zbl_*` theorems on the zero-boundary
left half `zrow`, `stripe` of `Rule30ZeroBoundary`) and complements `Rule30CheckerboardDynamics`.
`Rule30CheckerboardLock` proved that rule 30 is a bijection on finite perturbations of the
checkerboard `cb` and that every locked row stays locked along all predecessors with its left front
moving at four cells per step (`lock_pre`, `lock_run`, `front_exact`, `zbl_lock_run`,
`zbl_front_exact`), leaving entry into the lock open.

Here we establish:

1. Backward causal screening cones (`PreChain`, `preChain_clean_cone`, `preChain_screened_agree`,
   `lockAt_transfer_of_cb_gap`, `lock_transfer_of_cb_gap`, `evol_lock_of_screened_cluster`,
   `zrow_zlock_of_screened_stripe_gap`). Along any `t`-step predecessor chain valid on columns
   `i ≤ B`, a buffer of `3 * t + 2` consecutive checkerboard cells `(c, c + 3 * t + 2]` shrinks to
   the two adjacent checkerboard cells `{c + 1 - t, c + 2 - t}` after `t` backward steps, so two
   chains matching at `i ≤ c` and carrying that buffer agree on `i ≤ c + 2 - t` at time `0`,
   regardless of anything to the right of `c + 3 * t + 2` (including arbitrary infinite tails or a
   zero boundary wall). Whenever `L + t + 7 ≤ c`, lock status at `L` transfers across the buffer.
2. All-position single-cell and unbounded two-cell lock entry (`single_cell_even_lock`,
   `single_cell_odd_lock`, `screened_single_cell_even_locked`, `screened_single_cell_odd_locked`,
   `two_cell_perturbation_enters_lock`, `two_cell_preimage_locked_ge_19`,
   `two_cell_preimage_front_exact`, `screened_two_cell_locked`). Every single-cell perturbation
   `flip1 A` enters the lock in 10 steps at `A - 22` (`A` even) or 11 steps at `A - 23` (`A` odd),
   and the same holds for any whole-line configuration with a 32-cell (even) or 35-cell (odd)
   checkerboard buffer to the right of `A`. Every two-cell perturbation `flip2 A B` (`A < B`, with
   no width bound) enters the lock within 19 backward steps: far pairs (`B - A ≥ 33` for even `A`,
   `B - A ≥ 36` for odd `A`) follow from the screened single-cell cone, and the 67 near pairs
   (`32 + 35`) are checked by the kernel; combining this with Section 1 transfers lock entry to any
   whole-line configuration with leftmost perturbed pair `A < B` followed by a 59-cell checkerboard
   buffer `[B + 1, B + 59]`. The step bounds 11 (single cell) and 19 (two cells) are sharp
   (`single_cell_not_locked_at_10`, `two_cell_not_locked_at_18`).
3. Arbitrary-cell-count well-separated multi-cell lock entry (`sepGap`, `WellSeparated`,
   `flipList`, `wellSeparated_even_preimage_locked_ge_10`,
   `wellSeparated_odd_preimage_locked_ge_11`, `wellSeparated_preimage_locked_ge_11`,
   `wellSeparated_perturbation_enters_lock`, `wellSeparated_preimage_front_exact`). Derived purely
   symbolically from the screened single-cell cones with no additional finite checks: every
   nonempty perturbation `flipList (a :: rest)` of any number of cells and arbitrary total width
   whose consecutive gaps are at least 33 after even positions and at least 36 after odd positions
   enters `Lock` in 10 steps at `a - 22` (`a` even) or 11 steps at `a - 23` (`a` odd), and
   propagates its left front at four cells per step along all earlier predecessors.

Whether every finite perturbation of arbitrary width enters `Lock`, and Rule 30 Prize Problems 1
to 3, remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30CheckerboardPerturbationCones

open Rule30Jen Rule30Realization Rule30ZeroBoundary Rule30CheckerboardLock

/-! ### Section 1: `3 * t + 2` backward checkerboard screening cones -/

/-- A `t`-step chain of rule-30 predecessors valid on columns `i ≤ B`. -/
def PreChain (B : Int) (t : Nat) (xs : Nat → Int → Bool) : Prop :=
  ∀ s, s < t → Pre B (xs s) (xs (s + 1))

theorem preChain_evol (x : Int → Bool) (B : Int) (t : Nat) : PreChain B t (evol x) :=
  fun s _ => (preAll_evol x s).pre B

theorem preChain_zrow (z : Nat → Bool) (t : Nat) :
    PreChain (-1) t (fun s => onLine (zrow z s)) :=
  fun s _ => pre_zrow z s

/-- Two predecessors of images that agree on `i ≤ c`, agreeing at `c` and `c + 1`, agree on all
`i ≤ c + 1`. -/
theorem pre_agree_left_of_eq (x x' y y' : Int → Bool) (c : Int)
    (h : Pre c x y) (h' : Pre c x' y') (hy : ∀ i, i ≤ c → y i = y' i)
    (h0 : x c = x' c) (h1 : x (c + 1) = x' (c + 1)) :
    ∀ i, i ≤ c + 1 → x i = x' i := by
  have h'y : Pre c x' y := fun i hi => by rw [hy i hi]; exact h' i hi
  intro i hi
  by_cases hc : i = c + 1
  · rw [hc]; exact h1
  · have := (pre_agree_left x x' y c h h'y h0 h1 (c - i).toNat).1
    rwa [show c - ((c - i).toNat : Int) = i by omega] at this

/-- Shrinking clean cone: along a `t`-step `PreChain B t xs`, a checkerboard stretch of length
`3 * t + 2` on `(c, c + 3 * t + 2]` (`c + 3 * t + 2 ≤ B`) stays checkerboard on
`[c + 1 - s, c + 3 * t + 2 - 4 * s]` after `s` backward steps (`s ≤ t`). -/
theorem preChain_clean_cone (B : Int) (t : Nat) (xs : Nat → Int → Bool) (c : Int)
    (hchain : PreChain B t xs) (hB : c + 3 * (t : Int) + 2 ≤ B)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i) :
    ∀ s : Nat, s ≤ t → ∀ j : Int,
      c + 1 - (s : Int) ≤ j → j ≤ c + 3 * (t : Int) + 2 - 4 * (s : Int) →
      xs (t - s) j = cb j
  | 0, _, j, hj1, hj2 => by
    simp only [Nat.sub_zero, Int.natCast_zero, Int.sub_zero, Int.mul_zero] at hj1 hj2 ⊢
    exact hgap j (by omega) (by omega)
  | s + 1, hs, j, hj1, hj2 => by
    have ih := preChain_clean_cone B t xs c hchain hB hgap s (by omega)
    have hstep : Pre B (xs (t - (s + 1))) (xs (t - s)) := by
      have hpre := hchain (t - (s + 1)) (by omega)
      rwa [show t - (s + 1) + 1 = t - s by omega] at hpre
    exact pre_clean_cell (xs (t - (s + 1))) (xs (t - s)) j
      (fun k hk => hstep k (by omega))
      (fun k hk1 hk2 => ih k (by omega) (by omega))

private theorem preChain_screened_agree_step (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool)
    (c : Int) (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i) :
    ∀ s : Nat, s ≤ t → ∀ i : Int, i ≤ c + 2 - (s : Int) → xs (t - s) i = xs' (t - s) i
  | 0, _, i, hi => by
    simp only [Nat.sub_zero, Int.natCast_zero, Int.sub_zero] at hi ⊢
    by_cases hle : i ≤ c
    · exact hleft i hle
    · rw [hgap i (by omega) (by omega), hgap' i (by omega) (by omega)]
  | s + 1, hs, i, hi => by
    have ih := preChain_screened_agree_step B t xs xs' c hchain hchain' hB hleft hgap hgap' s (by omega)
    have hc1 := preChain_clean_cone B t xs c hchain hB hgap (s + 1) hs
    have hc2 := preChain_clean_cone B t xs' c hchain' hB hgap' (s + 1) hs
    have hstep : Pre B (xs (t - (s + 1))) (xs (t - s)) := by
      have hpre := hchain (t - (s + 1)) (by omega)
      rwa [show t - (s + 1) + 1 = t - s by omega] at hpre
    have hstep' : Pre B (xs' (t - (s + 1))) (xs' (t - s)) := by
      have hpre := hchain' (t - (s + 1)) (by omega)
      rwa [show t - (s + 1) + 1 = t - s by omega] at hpre
    let c' : Int := c + 1 - ((s + 1 : Nat) : Int)
    have h0 : xs (t - (s + 1)) c' = xs' (t - (s + 1)) c' := by
      rw [hc1 c' (by omega) (by omega), hc2 c' (by omega) (by omega)]
    have h1 : xs (t - (s + 1)) (c' + 1) = xs' (t - (s + 1)) (c' + 1) := by
      rw [hc1 (c' + 1) (by omega) (by omega), hc2 (c' + 1) (by omega) (by omega)]
    exact pre_agree_left_of_eq (xs (t - (s + 1))) (xs' (t - (s + 1))) (xs (t - s)) (xs' (t - s))
      c' (fun k hk => hstep k (by omega)) (fun k hk => hstep' k (by omega))
      (fun k hk => ih k (by omega)) h0 h1 i (by omega)

/-- Universal backward causal screening theorem: if two `t`-step `PreChain B` chains agree for all
`i ≤ c` at time `t` and both equal `cb` on the `3 * t + 2` cells `(c, c + 3 * t + 2]`
(`c + 3 * t + 2 ≤ B`), then they agree on all `i ≤ c + 2 - t` at time `0`, regardless of their
values for `i > c + 3 * t + 2`. -/
theorem preChain_screened_agree (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool) (c : Int)
    (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i) :
    ∀ i : Int, i ≤ c + 2 - (t : Int) → xs 0 i = xs' 0 i := by
  have h := preChain_screened_agree_step B t xs xs' c hchain hchain' hB hleft hgap hgap' t (Nat.le_refl t)
  simpa only [Nat.sub_self] using h

/-- `LockAt a y L` depends only on `y` at columns `i ≤ L + 9`. -/
theorem lockAt_of_agree_left {a : Bool} {y y' : Int → Bool} {L : Int}
    (h : LockAt a y' L) (heq : ∀ i, i ≤ L + 9 → y i = y' i) : LockAt a y L := by
  obtain ⟨h2, hclean, hword⟩ := h
  refine ⟨h2, fun i hi => ?_, fun k hk => ?_⟩
  · rw [heq i (by omega)]; exact hclean i hi
  · rw [heq (L + k) (by omega)]; exact hword k hk

/-- `Lock y L` depends only on `y` at columns `i ≤ L + 9`. -/
theorem lock_of_agree_left {y y' : Int → Bool} {L : Int}
    (h : Lock y' L) (heq : ∀ i, i ≤ L + 9 → y i = y' i) : Lock y L := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, lockAt_of_agree_left ha heq⟩

/-- Transfer of `LockAt` across a `3 * t + 2` checkerboard buffer whenever `L + t + 7 ≤ c`. -/
theorem lockAt_transfer_of_cb_gap (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool) (c L : Int)
    (a : Bool) (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B) (hLc : L + (t : Int) + 7 ≤ c)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i)
    (hlock : LockAt a (xs' 0) L) : LockAt a (xs 0) L := by
  have hag := preChain_screened_agree B t xs xs' c hchain hchain' hB hleft hgap hgap'
  exact lockAt_of_agree_left hlock (fun i hi => hag i (by omega))

/-- Transfer of `Lock` across a `3 * t + 2` checkerboard buffer whenever `L + t + 7 ≤ c`. -/
theorem lock_transfer_of_cb_gap (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool) (c L : Int)
    (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B) (hLc : L + (t : Int) + 7 ≤ c)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i)
    (hlock : Lock (xs' 0) L) : Lock (xs 0) L := by
  obtain ⟨a, ha⟩ := hlock
  exact ⟨a, lockAt_transfer_of_cb_gap B t xs xs' c L a hchain hchain' hB hLc hleft hgap hgap' ha⟩

/-- Whole-line lock transfer across a `3 * t + 2` checkerboard buffer: `x` may have an arbitrary
infinite right tail beyond `c + 3 * t + 2` at time `t`. -/
theorem evol_lock_of_screened_cluster (t : Nat) (x x' : Int → Bool) (c L : Int)
    (hLc : L + (t : Int) + 7 ≤ c)
    (hleft : ∀ i, i ≤ c → evol x t i = evol x' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → evol x t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → evol x' t i = cb i)
    (hlock : Lock x' L) : Lock x L :=
  lock_transfer_of_cb_gap (c + 3 * (t : Int) + 2) t (evol x) (evol x') c L
    (preChain_evol x _ t) (preChain_evol x' _ t) (Int.le_refl _) hLc hleft hgap hgap' hlock

/-- Zero-boundary left-half lock transfer across a `3 * t + 2` stripe buffer: if `zrow z t` matches
a whole-line reference `evol x' t` at depths `k ≥ d` and both equal `stripe` on the `3 * t + 2`
depths `[d - (3 * t + 2), d - 1]` (with `3 * t + 3 ≤ d`, allowing arbitrary cells at depths
`1 .. d - 3 * t - 3` near the zero wall), then `Lock x' (-m)` (`d + t + 7 ≤ m`) transfers to
`ZLock (zrow z 0) m` and pins the exact front of `z` at depth `m`. -/
theorem zrow_zlock_of_screened_stripe_gap (z : Nat → Bool) (x' : Int → Bool) (t d m : Nat)
    (hd : 3 * t + 3 ≤ d) (hm : d + t + 7 ≤ m)
    (hleft : ∀ k, d ≤ k → zrow z t k = evol x' t (-(k : Int)))
    (hgap : ∀ k, d - (3 * t + 2) ≤ k → k < d → zrow z t k = stripe k)
    (hgap' : ∀ k, d - (3 * t + 2) ≤ k → k < d → evol x' t (-(k : Int)) = stripe k)
    (hlock : Lock x' (-(m : Int))) :
    ZLock (zrow z 0) m ∧ (∀ k, m < k → z k = stripe k) ∧ z m = !stripe m := by
  have hL : Lock (onLine (zrow z 0)) (-(m : Int)) :=
    lock_transfer_of_cb_gap (-1) t (fun s => onLine (zrow z s)) (evol x') (-(d : Int)) (-(m : Int))
      (preChain_zrow z t) (preChain_evol x' (-1) t) (by omega) (by omega)
      (fun i hi => by
        obtain ⟨k, rfl⟩ : ∃ k : Nat, i = -(k : Int) := ⟨(-i).toNat, by omega⟩
        rw [onLine_neg _ (zrow_wall z t)]
        exact hleft k (by omega))
      (fun i hi1 hi2 => by
        obtain ⟨k, rfl⟩ : ∃ k : Nat, i = -(k : Int) := ⟨(-i).toNat, by omega⟩
        rw [onLine_neg _ (zrow_wall z t), cb_neg]
        exact hgap k (by omega) (by omega))
      (fun i hi1 hi2 => by
        obtain ⟨k, rfl⟩ : ∃ k : Nat, i = -(k : Int) := ⟨(-i).toNat, by omega⟩
        rw [cb_neg]
        exact hgap' k (by omega) (by omega))
      hlock
  obtain ⟨a, ha⟩ := hL
  have hzlock : ZLock (zrow z 0) m :=
    ⟨a, (zlockAt_iff a (zrow z 0) (zrow_wall z 0) m (by omega)).mpr ha⟩
  have hfront := zbl_front_exact z 0 m (by omega) hzlock
  simp only [Nat.mul_zero, Nat.add_zero] at hfront
  exact ⟨hzlock, hfront⟩

/-! ### Translation invariance and iterated `pred` -/

/-- Spatial shift of a whole-line configuration by `d`. -/
def shiftCfg (d : Int) (y : Int → Bool) (i : Int) : Bool := y (i + d)

private theorem cb_add_even {d : Int} (hd : d % 2 = 0) (i : Int) : cb (i + d) = cb i := by
  rw [Int.add_comm]
  exact cb_even_add d hd i

theorem evol_shift (d : Int) (x : Int → Bool) :
    ∀ (t : Nat) (i : Int), evol (shiftCfg d x) t i = evol x t (i + d)
  | 0, _ => rfl
  | t + 1, i => by
    show rule (evol (shiftCfg d x) t (i - 1)) (evol (shiftCfg d x) t i)
        (evol (shiftCfg d x) t (i + 1)) =
      rule (evol x t (i + d - 1)) (evol x t (i + d)) (evol x t (i + d + 1))
    rw [evol_shift d x t, evol_shift d x t, evol_shift d x t,
      show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]

theorem lockAt_shift {a : Bool} {y : Int → Bool} {L d : Int} (hd : d % 2 = 0)
    (h : LockAt a y L) : LockAt a (shiftCfg d y) (L - d) := by
  obtain ⟨hL, hclean, hword⟩ := h
  refine ⟨by omega, fun i hi => ?_, fun k hk => ?_⟩
  · unfold shiftCfg
    rw [hclean (i + d) (by omega), cb_add_even hd]
  · unfold shiftCfg
    rw [show L - d + (k : Int) + d = L + (k : Int) by omega, hword k hk,
      show L + (k : Int) = L - d + (k : Int) + d by omega, cb_add_even hd]

theorem lock_shift {y : Int → Bool} {L d : Int} (hd : d % 2 = 0)
    (h : Lock y L) : Lock (shiftCfg d y) (L - d) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, lockAt_shift hd ha⟩

/-- Uniqueness of `t`-step preimages of a configuration that is `cb` right of `R`. -/
theorem evol_unique_of_cb_right :
    ∀ (t : Nat) (x x' : Int → Bool) (R : Int),
      evol x t = evol x' t → (∀ i, R < i → evol x t i = cb i) → x = x'
  | 0, _, _, _, h, _ => h
  | t + 1, x, x', R, h, hcb => by
    have hpre : evol x t = evol x' t :=
      pre_unique (evol x t) (evol x' t) (evol x (t + 1)) R
        (preAll_evol x t) (by rw [h]; exact preAll_evol x' t) hcb
    have hcb' : ∀ i, R - 1 < i → evol x t i = cb i := fun i hi =>
      pre_clean_right (evol x t) (evol x (t + 1)) R (preAll_evol x t) hcb i (by omega)
    exact evol_unique_of_cb_right t x x' (R - 1) hpre hcb'

/-- `t`-fold iterated backward `pred` starting from right endpoint `R`. -/
def iterPred (y : Int → Bool) (R : Int) : Nat → Int → Bool
  | 0 => y
  | t + 1 => pred (iterPred y R t) (R - (t : Int))

theorem iterPred_right (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) :
    ∀ (t : Nat) (i : Int), R - (t : Int) < i → iterPred y R t i = cb i
  | 0, i, hi => hy i (by omega)
  | t + 1, i, hi => pred_right (iterPred y R t) (R - (t : Int)) i (by omega)

theorem iterPred_preAll (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) (t : Nat) :
    PreAll (iterPred y R (t + 1)) (iterPred y R t) :=
  pred_pre (iterPred y R t) (R - (t : Int)) (iterPred_right y R hy t)

theorem evol_iterPred (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) :
    ∀ t : Nat, evol (iterPred y R t) t = y
  | 0 => rfl
  | t + 1 => by
    have hstep : evol (iterPred y R (t + 1)) 1 = iterPred y R t := by
      funext i
      exact (iterPred_preAll y R hy t i).symm
    have hshift : ∀ (u : Nat) (z : Int → Bool), evol z (u + 1) = evol (evol z 1) u := by
      intro u z
      induction u with
      | zero => rfl
      | succ u ih =>
        funext i
        show rule (evol z (u + 1) (i - 1)) (evol z (u + 1) i) (evol z (u + 1) (i + 1)) =
          rule (evol (evol z 1) u (i - 1)) (evol (evol z 1) u i) (evol (evol z 1) u (i + 1))
        rw [ih]
    rw [hshift t (iterPred y R (t + 1)), hstep]
    exact evol_iterPred y R hy t

theorem evol_add (x : Int → Bool) (u : Nat) :
    ∀ t : Nat, evol x (u + t) = evol (evol x u) t
  | 0 => rfl
  | t + 1 => by
    funext i
    show rule (evol x (u + t) (i - 1)) (evol x (u + t) i) (evol x (u + t) (i + 1)) =
      rule (evol (evol x u) t (i - 1)) (evol (evol x u) t i) (evol (evol x u) t (i + 1))
    rw [evol_add x u t]

/-! ### Bit-sliced `Nat` backward stepper and lock verifier -/

/-- All-ones bitmask of width `M`: bits `0, ..., M - 1` are `true`. -/
def allOnes (M : Nat) : Nat := (1 <<< M) - 1

theorem testBit_allOnes (M j : Nat) : (allOnes M).testBit j = decide (j < M) := by
  unfold allOnes
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Constant bit-plane equal to `b` on every lane `j < M`. -/
def cbP (ones : Nat) (b : Bool) : Nat := if b then ones else 0

theorem testBit_cbP {M j : Nat} (hj : j < M) (b : Bool) :
    (cbP (allOnes M) b).testBit j = b := by
  cases b <;> simp [cbP, testBit_allOnes, hj]

/-- One bit-sliced backward scan step (accumulating in reverse order). -/
def stepAux (ones : Nat) (p : Bool) (x0 x1 : Nat) : List Nat → List Nat → List Nat
  | [], acc =>
    let xn0 := cbP ones p ^^^ (x0 ||| x1)
    let xn1 := cbP ones (!p) ^^^ (xn0 ||| x0)
    let xn2 := cbP ones p ^^^ (xn1 ||| xn0)
    xn2 :: xn1 :: xn0 :: acc
  | yk :: rest, acc =>
    let xnew := yk ^^^ (x0 ||| x1)
    stepAux ones (!p) xnew x0 rest (xnew :: acc)

/-- One bit-sliced backward step on right-to-left planes `[y(R), ..., y(R - (n - 1))]`,
returning right-to-left planes `[x(R - 1), ..., x(R - (n + 3))]` of length `n + 3`. -/
def stepPlanes (ones : Nat) (pR : Bool) (planes : List Nat) : List Nat :=
  let x0 := cbP ones pR
  let x1 := cbP ones (!pR)
  (stepAux ones pR x0 x1 planes []).reverse

/-- `t`-fold iterated bit-sliced backward stepping. -/
def iterStep (ones : Nat) : Nat → Bool → List Nat → Bool × List Nat
  | 0, pR, ps => (pR, ps)
  | t + 1, pR, ps => iterStep ones t (!pR) (stepPlanes ones pR ps)

/-- Safe list lookup defaulting to `0`. -/
def getD0 : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getD0 xs k

theorem getD0_eq_getElem {xs : List Nat} {k : Nat} (hk : k < xs.length) :
    getD0 xs k = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by simpa using hk)

theorem getD0_eq_zero {xs : List Nat} {k : Nat} (hk : xs.length ≤ k) :
    getD0 xs k = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih (by simpa using hk)

/-- Convert right-to-left planes `[y(R), ..., y(Lmin)]` to left-to-right defect planes
`[y(Lmin) ^^ cb(Lmin), ..., y(R) ^^ cb(R)]`. -/
def rtlToLtrDiffs (ones : Nat) : Bool → List Nat → List Nat → List Nat
  | _, [], acc => acc
  | p, y :: ys, acc => rtlToLtrDiffs ones (!p) ys ((y ^^^ cbP ones p) :: acc)

/-- Scan left-to-right defect planes to accumulate the bitmask of lanes locked at some even
position `idx ≤ maxIdx`. -/
def scanLock (ones : Nat) (maxIdx : Nat) : Nat → Bool → Nat → Nat → List Nat → Nat
  | _, _, _, acc, [] => acc
  | idx, pPos, cleanLeft, acc, d0 :: rest =>
    let acc' :=
      if !pPos && decide (idx ≤ maxIdx) then
        let d1 := getD0 rest 0
        let d2 := getD0 rest 1
        let d3 := getD0 rest 2
        let d4 := getD0 rest 3
        let d5 := getD0 rest 4
        let d6 := getD0 rest 5
        let d7 := getD0 rest 6
        let d8 := getD0 rest 7
        let d9 := getD0 rest 8
        let lockHere :=
          cleanLeft &&&
          d0 &&& d1 &&& (ones ^^^ d2) &&&
          d3 &&& d4 &&& (ones ^^^ d5) &&&
          d6 &&& (ones ^^^ (d7 ^^^ d8)) &&& d9
        acc ||| lockHere
      else
        acc
    let cleanLeft' := cleanLeft &&& (ones ^^^ d0)
    scanLock ones maxIdx (idx + 1) (!pPos) cleanLeft' acc' rest

/-- Exact bit-plane representation invariant for a family `ys : Nat → Int → Bool` of `M`
configurations supported inside `[R - ps.length + 1, R]`. -/
def PlanesOk (M : Nat) (ys : Nat → Int → Bool) (R : Int) (ps : List Nat) : Prop :=
  (∀ j, j < M → ∀ i, R < i → ys j i = cb i) ∧
  (∀ j, j < M → ∀ i, i ≤ R - (ps.length : Int) → ys j i = cb i) ∧
  (∀ j, j < M → ∀ (k : Nat) (hk : k < ps.length), ps[k].testBit j = ys j (R - (k : Int)))

private theorem xor_not_left_parity (p : Bool) (n : Nat) :
    xor (!p) (decide (n % 2 = 1)) = xor p (decide ((n + 1) % 2 = 1)) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · have h1 : (n + 1) % 2 = 1 := by omega
    cases p <;> simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    cases p <;> simp [h, h1]

private theorem stepAux_spec (M j : Nat) (hj : j < M) (f : Nat → Bool) (s : Bool × Bool) :
    ∀ (ps acc : List Nat) (k : Nat) (p : Bool) (x0 x1 : Nat),
      acc.length = k →
      (∀ r (hr : r < acc.reverse.length), acc.reverse[r].testBit j = (back f (r + 1) s).1) →
      x0.testBit j = (back f k s).1 →
      x1.testBit j = (back f k s).2 →
      (∀ r (hr : r < ps.length), ps[r].testBit j = f (k + r)) →
      (∀ d : Nat, d < 3 → f (k + ps.length + d) = xor p (decide ((ps.length + d) % 2 = 1))) →
      (stepAux (allOnes M) p x0 x1 ps acc).reverse.length = k + ps.length + 3 ∧
      ∀ r (hr : r < (stepAux (allOnes M) p x0 x1 ps acc).reverse.length),
        (stepAux (allOnes M) p x0 x1 ps acc).reverse[r].testBit j = (back f (r + 1) s).1
  | [], acc, k, p, x0, x1, hlen, hacc, hx0, hx1, _, hf => by
    simp only [stepAux, List.length_nil, Nat.add_zero] at hf ⊢
    have hf0 : f k = p := by simpa using hf 0 (by omega)
    have hf1 : f (k + 1) = !p := by
      have := hf 1 (by omega); simpa using this
    have hf2 : f (k + 2) = p := by
      have := hf 2 (by omega); simpa using this
    have hrev :
        ((cbP (allOnes M) p ^^^ ((cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) |||
          (cbP (allOnes M) p ^^^ (x0 ||| x1)))) ::
         (cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) ::
         (cbP (allOnes M) p ^^^ (x0 ||| x1)) :: acc).reverse =
        acc.reverse ++
          [cbP (allOnes M) p ^^^ (x0 ||| x1),
           cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0),
           cbP (allOnes M) p ^^^ ((cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) |||
             (cbP (allOnes M) p ^^^ (x0 ||| x1)))] := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen' : acc.reverse.length = k := by simp [hlen]
    refine ⟨by rw [hrev, List.length_append, hlen']; rfl, ?_⟩
    intro r hr
    simp only [hrev] at hr ⊢
    by_cases hrk : r < acc.reverse.length
    · rw [List.getElem_append_left hrk]
      exact hacc r hrk
    · rw [List.getElem_append_right (by omega)]
      have hb1 : (cbP (allOnes M) p ^^^ (x0 ||| x1)).testBit j = (back f (k + 1) s).1 := by
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_cbP hj, hx0, hx1, ← hf0]
        rfl
      have hb2 :
          (cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)).testBit j =
            (back f (k + 2) s).1 := by
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_cbP hj, hb1, hx0, ← hf1]
        rfl
      have hb3 :
          (cbP (allOnes M) p ^^^ ((cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) |||
            (cbP (allOnes M) p ^^^ (x0 ||| x1)))).testBit j =
            (back f (k + 3) s).1 := by
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_cbP hj, hb2, hb1, ← hf2]
        rfl
      have hidx : r - acc.reverse.length < 3 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hr; omega
      have hcase : r - acc.reverse.length = 0 ∨ r - acc.reverse.length = 1 ∨ r - acc.reverse.length = 2 := by omega
      rcases hcase with h0 | h1 | h2
      · have hr_eq : r = k := by omega
        subst hr_eq
        simp only [h0, List.getElem_cons_zero]
        exact hb1
      · have hr_eq : r = k + 1 := by omega
        subst hr_eq
        simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hb2
      · have hr_eq : r = k + 2 := by omega
        subst hr_eq
        simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hb3
  | yk :: rest, acc, k, p, x0, x1, hlen, hacc, hx0, hx1, hps, hf => by
    simp only [stepAux, List.length_cons] at hf ⊢
    let xnew := yk ^^^ (x0 ||| x1)
    have hxnew : xnew.testBit j = (back f (k + 1) s).1 := by
      have hy0 := hps 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hy0
      show (yk ^^^ (x0 ||| x1)).testBit j = xor (f k) ((back f k s).1 || (back f k s).2)
      rw [Nat.testBit_xor, Nat.testBit_or, hy0, hx0, hx1]
    have hacc' : ∀ r (hr : r < (xnew :: acc).reverse.length),
        (xnew :: acc).reverse[r].testBit j = (back f (r + 1) s).1 := by
      intro r hr
      simp only [List.reverse_cons] at hr ⊢
      by_cases hrk : r < acc.reverse.length
      · rw [List.getElem_append_left hrk]
        exact hacc r hrk
      · rw [List.getElem_append_right (by omega)]
        have hr_eq : r = k := by
          rw [List.length_append, List.length_singleton, List.length_reverse, hlen] at hr
          rw [List.length_reverse, hlen] at hrk
          omega
        simp [hr_eq, hxnew]
    have hih := stepAux_spec M j hj f s rest (xnew :: acc) (k + 1) (!p) xnew x0
      (by simp [hlen]) hacc' hxnew hx0
      (fun r hr => by
        have := hps (r + 1) (by simpa using hr)
        have hidx : k + (r + 1) = k + 1 + r := by omega
        rwa [hidx] at this)
      (fun d hd => by
        rw [show k + 1 + rest.length + d = k + (rest.length + 1) + d by omega, hf d hd,
          xor_not_left_parity p (rest.length + d),
          show rest.length + d + 1 = rest.length + 1 + d by omega])
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hih

theorem stepPlanes_length (ones : Nat) (pR : Bool) (ps : List Nat) :
    (stepPlanes ones pR ps).length = ps.length + 3 := by
  unfold stepPlanes
  have haux : ∀ (l acc : List Nat) (p : Bool) (x0 x1 : Nat),
      (stepAux ones p x0 x1 l acc).length = acc.length + l.length + 3 := by
    intro l
    induction l with
    | nil => intro acc p x0 x1; simp [stepAux]
    | cons y rest ih =>
      intro acc p x0 x1
      simp only [stepAux, ih, List.length_cons]
      omega
  rw [List.length_reverse, haux, List.length_nil, Nat.zero_add]

theorem stepPlanes_ok (M : Nat) (ys : Nat → Int → Bool) (R : Int) (ps : List Nat)
    (hok : PlanesOk M ys R ps) :
    PlanesOk M (fun j => pred (ys j) R) (R - 1) (stepPlanes (allOnes M) (cb R) ps) := by
  obtain ⟨hR, hL, hbits⟩ := hok
  have hlen : (stepPlanes (allOnes M) (cb R) ps).length = ps.length + 3 :=
    stepPlanes_length _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j hj i hi
    exact pred_right (ys j) R i (by omega)
  · intro j hj i hi
    have hpre := pred_pre (ys j) R (hR j hj)
    exact pre_clean_left (pred (ys j) R) (ys j) (R - (ps.length : Int) + 1)
      (hpre.pre _) (fun k hk => hL j hj k (by omega)) i (by omega)
  · intro j hj k hk
    let f : Nat → Bool := fun n => ys j (R - (n : Int))
    have haux := stepAux_spec M j hj f (cb R, cb (R + 1)) ps [] 0 (cb R)
      (cbP (allOnes M) (cb R)) (cbP (allOnes M) (!cb R)) rfl
      (fun r hr => by simp at hr)
      (testBit_cbP hj (cb R))
      (by rw [testBit_cbP hj]; exact (cb_add_one R).symm)
      (fun r hr => by simpa [f] using hbits j hj r hr)
      (fun d _ => by
        simp only [Nat.zero_add, f]
        rw [hL j hj _ (by omega), cb_sub_nat]
        rfl)
    have hbit := haux.2 k (by simpa [stepPlanes] using hk)
    have hscan := pred_scan (ys j) R (k + 1)
    have hpred : (back f (k + 1) (cb R, cb (R + 1))).1 = pred (ys j) R (R - 1 - (k : Int)) := by
      have := congrArg Prod.fst hscan
      rw [show R - ((k + 1 : Nat) : Int) = R - 1 - (k : Int) by omega] at this
      exact this
    simpa [stepPlanes, hpred] using hbit

theorem iterStep_ok (M : Nat) (ys : Nat → Int → Bool) (R : Int) (ps : List Nat)
    (hok : PlanesOk M ys R ps) :
    ∀ t : Nat,
      (iterStep (allOnes M) t (cb R) ps).1 = cb (R - (t : Int)) ∧
      (iterStep (allOnes M) t (cb R) ps).2.length = ps.length + 3 * t ∧
      PlanesOk M (fun j => iterPred (ys j) R t) (R - (t : Int))
        (iterStep (allOnes M) t (cb R) ps).2
  | 0 => by
    simp only [iterStep, Int.natCast_zero, Int.sub_zero, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, trivial, hok⟩
  | t + 1 => by
    simp only [iterStep]
    have hstep := stepPlanes_ok M ys R ps hok
    have hcb : (!cb R) = cb (R - 1) := (cb_sub_one R).symm
    rw [hcb]
    have hih := iterStep_ok M (fun j => pred (ys j) R) (R - 1)
      (stepPlanes (allOnes M) (cb R) ps) hstep t
    have hlen : (stepPlanes (allOnes M) (cb R) ps).length = ps.length + 3 :=
      stepPlanes_length _ _ _
    have hpred_shift : ∀ (u : Nat) (y : Int → Bool) (R' : Int),
        iterPred (pred y R') (R' - 1) u = iterPred y R' (u + 1) := by
      intro u
      induction u with
      | zero => intro y R'; simp [iterPred]
      | succ u ih =>
        intro y R'
        show pred (iterPred (pred y R') (R' - 1) u) (R' - 1 - (u : Int)) =
          pred (iterPred y R' (u + 1)) (R' - ((u + 1 : Nat) : Int))
        rw [ih, show R' - 1 - (u : Int) = R' - ((u + 1 : Nat) : Int) by omega]
    have hsub : R - 1 - (t : Int) = R - ((t + 1 : Nat) : Int) := by omega
    refine ⟨by rw [hih.1, hsub], by rw [hih.2.1, hlen]; omega, ?_⟩
    have hok' := hih.2.2
    rw [hsub] at hok'
    have hfn : (fun j => iterPred (pred (ys j) R) (R - 1) t) =
        (fun j => iterPred (ys j) R (t + 1)) := by
      funext j; exact hpred_shift t (ys j) R
    rwa [hfn] at hok'

private theorem rtlToLtrDiffs_spec (M j : Nat) (hj : j < M) (y : Int → Bool) :
    ∀ (ps acc : List Nat) (R : Int),
      (∀ k (hk : k < ps.length), ps[k].testBit j = y (R - (k : Int))) →
      (∀ k (hk : k < acc.length), acc[k].testBit j = xor (y (R + 1 + (k : Int))) (cb (R + 1 + (k : Int)))) →
      (rtlToLtrDiffs (allOnes M) (cb R) ps acc).length = ps.length + acc.length ∧
      ∀ k (hk : k < (rtlToLtrDiffs (allOnes M) (cb R) ps acc).length),
        (rtlToLtrDiffs (allOnes M) (cb R) ps acc)[k].testBit j =
          xor (y (R - (ps.length : Int) + 1 + (k : Int)))
              (cb (R - (ps.length : Int) + 1 + (k : Int)))
  | [], acc, R, _, hacc => by
    simp only [rtlToLtrDiffs, List.length_nil, Nat.zero_add, Int.natCast_zero, Int.sub_zero]
    exact ⟨trivial, hacc⟩
  | p :: rest, acc, R, hps, hacc => by
    simp only [rtlToLtrDiffs, List.length_cons]
    have hcb : (!cb R) = cb (R - 1) := (cb_sub_one R).symm
    have hacc' : ∀ k (hk : k < ((p ^^^ cbP (allOnes M) (cb R)) :: acc).length),
        ((p ^^^ cbP (allOnes M) (cb R)) :: acc)[k].testBit j =
          xor (y (R - 1 + 1 + (k : Int))) (cb (R - 1 + 1 + (k : Int))) := by
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Int.natCast_zero, Int.add_zero,
          show R - 1 + 1 = R by omega]
        rw [Nat.testBit_xor, testBit_cbP hj]
        have hp0 := hps 0 (by simp)
        simp only [List.getElem_cons_zero, Int.natCast_zero, Int.sub_zero] at hp0
        rw [hp0]
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [show R - 1 + 1 + ((k + 1 : Nat) : Int) = R + 1 + (k : Int) by omega]
        exact hacc k (by simpa using hk)
    have hih := rtlToLtrDiffs_spec M j hj y rest ((p ^^^ cbP (allOnes M) (cb R)) :: acc) (R - 1)
      (fun k hk => by
        have := hps (k + 1) (by simpa using hk)
        have hpos : R - ((k + 1 : Nat) : Int) = R - 1 - (k : Int) := by omega
        rw [hpos] at this
        exact this)
      hacc'
    simp only [hcb]
    refine ⟨by rw [hih.1, List.length_cons]; omega, fun k hk => ?_⟩
    have := hih.2 k hk
    rwa [show R - 1 - (rest.length : Int) + 1 + (k : Int) =
      R - ((rest.length + 1 : Nat) : Int) + 1 + (k : Int) by omega] at this

private theorem lockAt_of_diff_bits {y : Int → Bool} {pos : Int} (h2 : pos % 2 = 0)
    (hclean : ∀ i, i < pos → y i = cb i)
    (hd : ∀ k : Nat, k < 10 →
      (xor (y (pos + (k : Int))) (cb (pos + (k : Int)))) = letter (xor (y (pos + 7)) (cb (pos + 7))) k) :
    LockAt (xor (y (pos + 7)) (cb (pos + 7))) y pos := by
  refine ⟨h2, hclean, fun k hk => ?_⟩
  have h := hd k hk
  cases hc : cb (pos + (k : Int)) <;> cases hy : y (pos + (k : Int)) <;>
    simp_all [Bool.xor_comm]

private theorem scanLock_sound (M j : Nat) (hj : j < M) (y : Int → Bool) (Lmin : Int)
    (maxIdx : Nat) :
    ∀ (ds : List Nat) (idx : Nat) (cleanLeft acc : Nat),
      (∀ k (hk : k < ds.length),
        ds[k].testBit j = xor (y (Lmin + (idx : Int) + (k : Int))) (cb (Lmin + (idx : Int) + (k : Int)))) →
      (∀ i, Lmin + (idx : Int) + (ds.length : Int) ≤ i → y i = cb i) →
      (cleanLeft.testBit j = true → ∀ i, i < Lmin + (idx : Int) → y i = cb i) →
      (acc.testBit j = true → ∃ L, Lock y L ∧ L ≤ Lmin + (maxIdx : Int)) →
      (scanLock (allOnes M) maxIdx idx (cb (Lmin + (idx : Int))) cleanLeft acc ds).testBit j = true →
      ∃ L, Lock y L ∧ L ≤ Lmin + (maxIdx : Int)
  | [], _, _, _, _, _, _, hacc, hres => hacc hres
  | d0 :: rest, idx, cleanLeft, acc, hds, hright, hclean, hacc, hres => by
    unfold scanLock at hres
    dsimp only at hres
    have hcb1 : (!cb (Lmin + (idx : Int))) = cb (Lmin + ((idx + 1 : Nat) : Int)) := by
      rw [show Lmin + ((idx + 1 : Nat) : Int) = Lmin + (idx : Int) + 1 by omega, cb_add_one]
    have hget : ∀ k : Nat, (getD0 (d0 :: rest) k).testBit j =
        xor (y (Lmin + (idx : Int) + (k : Int))) (cb (Lmin + (idx : Int) + (k : Int))) := by
      intro k
      by_cases hk : k < (d0 :: rest).length
      · rw [getD0_eq_getElem hk]; exact hds k hk
      · rw [getD0_eq_zero (by omega), Nat.zero_testBit, hright _ (by omega)]
        cases cb (Lmin + (idx : Int) + (k : Int)) <;> rfl
    have hget_rest : ∀ k : Nat, (getD0 rest k).testBit j =
        xor (y (Lmin + (idx : Int) + ((k + 1 : Nat) : Int)))
            (cb (Lmin + (idx : Int) + ((k + 1 : Nat) : Int))) := by
      intro k
      exact hget (k + 1)
    have hd0 : d0.testBit j = xor (y (Lmin + (idx : Int))) (cb (Lmin + (idx : Int))) := by
      simpa [getD0] using hget 0
    let acc' :=
      if !cb (Lmin + (idx : Int)) && decide (idx ≤ maxIdx) then
        let d1 := getD0 rest 0
        let d2 := getD0 rest 1
        let d3 := getD0 rest 2
        let d4 := getD0 rest 3
        let d5 := getD0 rest 4
        let d6 := getD0 rest 5
        let d7 := getD0 rest 6
        let d8 := getD0 rest 7
        let d9 := getD0 rest 8
        let lockHere :=
          cleanLeft &&&
          d0 &&& d1 &&& (allOnes M ^^^ d2) &&&
          d3 &&& d4 &&& (allOnes M ^^^ d5) &&&
          d6 &&& (allOnes M ^^^ (d7 ^^^ d8)) &&& d9
        acc ||| lockHere
      else
        acc
    have hacc' : acc'.testBit j = true → ∃ L, Lock y L ∧ L ≤ Lmin + (maxIdx : Int) := by
      intro hbit
      dsimp only [acc'] at hbit
      split at hbit
      · rename_i hcond
        rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hbit | hlock
        · exact hacc hbit
        · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hj, decide_true,
            Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true'] at hlock
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb78⟩, hb9⟩ := hlock
          have h2 : (Lmin + (idx : Int)) % 2 = 0 := by
            unfold cb at hcond
            have hmod : (Lmin + (idx : Int)) % 2 = 0 ∨ (Lmin + (idx : Int)) % 2 = 1 := by omega
            rcases hmod with hm | hm
            · exact hm
            · simp [hm] at hcond
          have hbit78 : (getD0 rest 6).testBit j = (getD0 rest 7).testBit j := by
            revert hb78
            cases (getD0 rest 6).testBit j <;> cases (getD0 rest 7).testBit j <;> decide
          refine ⟨Lmin + (idx : Int), ⟨_, lockAt_of_diff_bits h2 (hclean hcl) ?_⟩, by omega⟩
          intro k hk
          have h7eq : xor (y (Lmin + (idx : Int) + 7)) (cb (Lmin + (idx : Int) + 7)) =
              (getD0 rest 6).testBit j := by
            simpa using (hget_rest 6).symm
          rw [h7eq]
          match k with
          | 0 => simpa [letter, hd0] using hb0
          | 1 => simpa [letter, hget_rest 0] using hb1
          | 2 => simpa [letter, hget_rest 1] using hb2
          | 3 => simpa [letter, hget_rest 2] using hb3
          | 4 => simpa [letter, hget_rest 3] using hb4
          | 5 => simpa [letter, hget_rest 4] using hb5
          | 6 => simpa [letter, hget_rest 5] using hb6
          | 7 => simpa [letter] using (hget_rest 6).symm
          | 8 =>
            have h8' := hget_rest 7
            rw [← hbit78] at h8'
            simpa [letter] using h8'.symm
          | 9 => simpa [letter, hget_rest 8] using hb9
          | k + 10 => omega
      · exact hacc hbit
    have hclean' : (cleanLeft &&& (allOnes M ^^^ d0)).testBit j = true →
        ∀ i, i < Lmin + ((idx + 1 : Nat) : Int) → y i = cb i := by
      intro hcl' i hi
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hj, decide_true,
        Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true'] at hcl'
      by_cases hlt : i < Lmin + (idx : Int)
      · exact hclean hcl'.1 i hlt
      · have heq : i = Lmin + (idx : Int) := by omega
        subst heq
        have hd0f := hcl'.2
        rw [hd0] at hd0f
        revert hd0f
        cases y (Lmin + (idx : Int)) <;> cases cb (Lmin + (idx : Int)) <;> decide
    have hres' :
        (scanLock (allOnes M) maxIdx (idx + 1) (cb (Lmin + ((idx + 1 : Nat) : Int)))
          (cleanLeft &&& (allOnes M ^^^ d0)) acc' rest).testBit j = true := by
      rw [← hcb1]
      exact hres
    exact scanLock_sound M j hj y Lmin maxIdx rest (idx + 1)
      (cleanLeft &&& (allOnes M ^^^ d0)) acc'
      (fun k hk => by
        have := hds (k + 1) (by simpa using hk)
        have hpos : Lmin + (idx : Int) + ((k + 1 : Nat) : Int) =
            Lmin + ((idx + 1 : Nat) : Int) + (k : Int) := by omega
        rw [hpos] at this
        exact this)
      (fun i hi => hright i (by simp only [List.length_cons] at hi ⊢; omega))
      hclean' hacc' hres'

/-- Soundness theorem for the bit-sliced backward lock checker:
if `PlanesOk M ys R0 ps0` and `scanLock` after `T` steps returns `allOnes M`, then every lane
`j < M` satisfies `∃ L, Lock (iterPred (ys j) R0 T) L ∧ L ≤ R0 - (ps0.length + 4 * T) + 1 + maxIdx`. -/
theorem bitSliced_lock_sound (M T maxIdx : Nat) (ys : Nat → Int → Bool) (R0 : Int)
    (ps0 : List Nat) (hok : PlanesOk M ys R0 ps0)
    (hcheck :
      let ones := allOnes M
      let res := iterStep ones T (cb R0) ps0
      let diffs := rtlToLtrDiffs ones res.1 res.2 []
      let pLmin := cb (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1)
      scanLock ones maxIdx 0 pLmin ones 0 diffs == ones) :
    ∀ j, j < M →
      ∃ L, Lock (iterPred (ys j) R0 T) L ∧
        L ≤ R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (maxIdx : Int) := by
  intro j hj
  have hiter := iterStep_ok M ys R0 ps0 hok T
  let res := iterStep (allOnes M) T (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (T : Int)) := hiter.1
  have hlen : res.2.length = ps0.length + 3 * T := hiter.2.1
  have hokT : PlanesOk M (fun k => iterPred (ys k) R0 T) (R0 - (T : Int)) res.2 := hiter.2.2
  let Lmin : Int := R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1
  have hdiffs := rtlToLtrDiffs_spec M j hj (iterPred (ys j) R0 T) res.2 [] (R0 - (T : Int))
    (fun k hk => hokT.2.2 j hj k hk) (fun k hk => by simp at hk)
  have hscan_eq : scanLock (allOnes M) maxIdx 0 (cb Lmin) (allOnes M) 0
      (rtlToLtrDiffs (allOnes M) res.1 res.2 []) = allOnes M := by
    simpa [Lmin, res] using hcheck
  have hbit : (scanLock (allOnes M) maxIdx 0 (cb (Lmin + ((0 : Nat) : Int))) (allOnes M) 0
      (rtlToLtrDiffs (allOnes M) (cb (R0 - (T : Int))) res.2 [])).testBit j = true := by
    rw [Int.natCast_zero, Int.add_zero, ← hp1, hscan_eq, testBit_allOnes, decide_eq_true hj]
  exact scanLock_sound M j hj (iterPred (ys j) R0 T) Lmin maxIdx
    (rtlToLtrDiffs (allOnes M) (cb (R0 - (T : Int))) res.2 []) 0 (allOnes M) 0
    (fun k hk => by
      have := hdiffs.2 k hk
      simpa [Lmin, hlen, Int.add_zero] using this)
    (fun i hi => hokT.1 j hj i (by rw [hdiffs.1, hlen, List.length_nil] at hi; omega))
    (fun _ i hi => hokT.2.1 j hj i (by rw [hlen]; omega))
    (fun h0 => by simp at h0)
    hbit

/-! ### Single-lane exact lock / non-lock checkers (for single-cell & sharpness witnesses) -/

/-- Lane-0 bit at position `k` of a defect plane list. -/
def bit0 (ds : List Nat) (k : Nat) : Bool := (getD0 ds k).testBit 0

/-- Check that lane 0 is `false` on the first `idx` entries of `ds`. -/
def allZeroBefore0 : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, d :: rest => !d.testBit 0 && allZeroBefore0 k rest

theorem allZeroBefore0_sound : ∀ (idx : Nat) (ds : List Nat),
    allZeroBefore0 idx ds = true → ∀ k, k < idx → bit0 ds k = false
  | 0, _, _, _, hk => by omega
  | _ + 1, [], _, k, _ => by cases k <;> simp [bit0, getD0]
  | idx + 1, d :: rest, h, k, hk => by
    simp only [allZeroBefore0, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases k with
    | zero => exact h.1
    | succ k => exact allZeroBefore0_sound idx rest h.2 k (by omega)

/-- Check that lane 0 satisfies the 10-bit lock word at `idx` with even parity (`pPos = false`). -/
def lockWordOk1 (idx : Nat) (pPos : Bool) (ds : List Nat) : Bool :=
  !pPos &&
  bit0 ds idx && bit0 ds (idx + 1) && !bit0 ds (idx + 2) &&
  bit0 ds (idx + 3) && bit0 ds (idx + 4) && !bit0 ds (idx + 5) &&
  bit0 ds (idx + 6) && (bit0 ds (idx + 7) == bit0 ds (idx + 8)) &&
  bit0 ds (idx + 9)

/-- Check that lane 0 is locked at exact index `idx`. -/
def checkLockAt1 (idx : Nat) (pPos : Bool) (ds : List Nat) : Bool :=
  allZeroBefore0 idx ds && lockWordOk1 idx pPos ds

/-- Check that lane 0 has its leftmost defect at `idx` and fails the lock condition at `idx`. -/
def checkNotLocked1 (idx : Nat) (pPos : Bool) (ds : List Nat) : Bool :=
  allZeroBefore0 idx ds && bit0 ds idx && !lockWordOk1 idx pPos ds

theorem singleLane_lockAt_sound (T idx : Nat) (y : Int → Bool) (R0 : Int) (ps0 : List Nat)
    (hok : PlanesOk 1 (fun _ => y) R0 ps0)
    (hcheck :
      let res := iterStep (allOnes 1) T (cb R0) ps0
      let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
      let pPos := cb (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (idx : Int))
      checkLockAt1 idx pPos diffs = true) :
    Lock (iterPred y R0 T)
      (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (idx : Int)) := by
  have hiter := iterStep_ok 1 (fun _ => y) R0 ps0 hok T
  let res := iterStep (allOnes 1) T (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (T : Int)) := hiter.1
  have hlen : res.2.length = ps0.length + 3 * T := hiter.2.1
  have hokT := hiter.2.2
  let Lmin : Int := R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1
  let ds := rtlToLtrDiffs (allOnes 1) (cb (R0 - (T : Int))) res.2 []
  have hdiffs := rtlToLtrDiffs_spec 1 0 (by omega) (iterPred y R0 T) res.2 [] (R0 - (T : Int))
    (fun k hk => hokT.2.2 0 (by omega) k hk) (fun k hk => by simp at hk)
  have hget : ∀ k : Nat, bit0 ds k =
      xor (iterPred y R0 T (Lmin + (k : Int))) (cb (Lmin + (k : Int))) := by
    intro k
    unfold bit0
    by_cases hk : k < ds.length
    · rw [getD0_eq_getElem hk]
      have := hdiffs.2 k hk
      simpa [Lmin, hlen, ds] using this
    · rw [getD0_eq_zero (by omega), Nat.zero_testBit]
      have hlen_ds : ds.length = ps0.length + 3 * T := by
        simpa [ds, hlen] using hdiffs.1
      have hcb_r : iterPred y R0 T (Lmin + (k : Int)) = cb (Lmin + (k : Int)) :=
        hokT.1 0 (by omega) (Lmin + (k : Int)) (by dsimp only [Lmin]; omega)
      rw [hcb_r]
      cases cb (Lmin + (k : Int)) <;> rfl
  have hc : checkLockAt1 idx (cb (Lmin + (idx : Int))) ds = true := by
    simpa [Lmin, res, ds, hp1] using hcheck
  simp only [checkLockAt1, lockWordOk1, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨hzb, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb78⟩, hb9⟩⟩ := hc
  have h2 : (Lmin + (idx : Int)) % 2 = 0 := by
    unfold cb at hp
    have hmod : (Lmin + (idx : Int)) % 2 = 0 ∨ (Lmin + (idx : Int)) % 2 = 1 := by omega
    rcases hmod with hm | hm
    · exact hm
    · simp [hm] at hp
  have hclean : ∀ i, i < Lmin + (idx : Int) → iterPred y R0 T i = cb i := by
    intro i hi
    by_cases hlt : i < Lmin
    · exact hokT.2.1 0 (by omega) i (by rw [hlen]; omega)
    · let k : Nat := (i - Lmin).toNat
      have hk : k < idx := by omega
      have h0 := allZeroBefore0_sound idx ds hzb k hk
      have htb := hget k
      rw [h0, show Lmin + (k : Int) = i by omega] at htb
      revert htb
      cases iterPred y R0 T i <;> cases cb i <;> decide
  refine ⟨_, lockAt_of_diff_bits h2 hclean ?_⟩
  intro k hk
  have hgk : ∀ d : Nat, xor (iterPred y R0 T (Lmin + (idx : Int) + (d : Int)))
      (cb (Lmin + (idx : Int) + (d : Int))) = bit0 ds (idx + d) := by
    intro d
    rw [show Lmin + (idx : Int) + (d : Int) = Lmin + ((idx + d : Nat) : Int) by omega]
    exact (hget (idx + d)).symm
  have h7 : xor (iterPred y R0 T (Lmin + (idx : Int) + 7))
      (cb (Lmin + (idx : Int) + 7)) = bit0 ds (idx + 7) := hgk 7
  dsimp only [Lmin] at h7 hgk ⊢
  rw [h7]
  match k with
  | 0 => rw [hgk 0]; simp [letter, hb0]
  | 1 => rw [hgk 1]; simp [letter, hb1]
  | 2 => rw [hgk 2]; simp [letter, hb2]
  | 3 => rw [hgk 3]; simp [letter, hb3]
  | 4 => rw [hgk 4]; simp [letter, hb4]
  | 5 => rw [hgk 5]; simp [letter, hb5]
  | 6 => rw [hgk 6]; simp [letter, hb6]
  | 7 => rw [hgk 7]; rfl
  | 8 => rw [hgk 8, ← hb78]; rfl
  | 9 => rw [hgk 9]; simp [letter, hb9]
  | k + 10 => omega

theorem singleLane_notLocked_sound (T idx : Nat) (y : Int → Bool) (R0 : Int) (ps0 : List Nat)
    (hok : PlanesOk 1 (fun _ => y) R0 ps0)
    (hcheck :
      let res := iterStep (allOnes 1) T (cb R0) ps0
      let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
      let pPos := cb (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (idx : Int))
      checkNotLocked1 idx pPos diffs = true) :
    ¬ ∃ L, Lock (iterPred y R0 T) L := by
  have hiter := iterStep_ok 1 (fun _ => y) R0 ps0 hok T
  let res := iterStep (allOnes 1) T (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (T : Int)) := hiter.1
  have hlen : res.2.length = ps0.length + 3 * T := hiter.2.1
  have hokT := hiter.2.2
  let Lmin : Int := R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1
  let ds := rtlToLtrDiffs (allOnes 1) (cb (R0 - (T : Int))) res.2 []
  have hdiffs := rtlToLtrDiffs_spec 1 0 (by omega) (iterPred y R0 T) res.2 [] (R0 - (T : Int))
    (fun k hk => hokT.2.2 0 (by omega) k hk) (fun k hk => by simp at hk)
  have hget : ∀ k : Nat, bit0 ds k =
      xor (iterPred y R0 T (Lmin + (k : Int))) (cb (Lmin + (k : Int))) := by
    intro k
    unfold bit0
    by_cases hk : k < ds.length
    · rw [getD0_eq_getElem hk]
      have := hdiffs.2 k hk
      simpa [Lmin, hlen, ds] using this
    · rw [getD0_eq_zero (by omega), Nat.zero_testBit]
      have hlen_ds : ds.length = ps0.length + 3 * T := by
        simpa [ds, hlen] using hdiffs.1
      have hcb_r : iterPred y R0 T (Lmin + (k : Int)) = cb (Lmin + (k : Int)) :=
        hokT.1 0 (by omega) (Lmin + (k : Int)) (by dsimp only [Lmin]; omega)
      rw [hcb_r]
      cases cb (Lmin + (k : Int)) <;> rfl
  have hc : checkNotLocked1 idx (cb (Lmin + (idx : Int))) ds = true := by
    simpa [Lmin, res, ds, hp1] using hcheck
  simp only [checkNotLocked1, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hzb, hd_idx⟩, hfail⟩ := hc
  have hclean : ∀ i, i < Lmin + (idx : Int) → iterPred y R0 T i = cb i := by
    intro i hi
    by_cases hlt : i < Lmin
    · exact hokT.2.1 0 (by omega) i (by rw [hlen]; omega)
    · let k : Nat := (i - Lmin).toNat
      have hk : k < idx := by omega
      have h0 := allZeroBefore0_sound idx ds hzb k hk
      have htb := hget k
      rw [h0, show Lmin + (k : Int) = i by omega] at htb
      revert htb
      cases iterPred y R0 T i <;> cases cb i <;> decide
  have hflip : iterPred y R0 T (Lmin + (idx : Int)) = !cb (Lmin + (idx : Int)) := by
    have htb := hget idx
    rw [hd_idx] at htb
    revert htb
    cases iterPred y R0 T (Lmin + (idx : Int)) <;> cases cb (Lmin + (idx : Int)) <;> decide
  rintro ⟨L, hlock⟩
  have hfront := lock_front hlock
  have hL_eq : L = Lmin + (idx : Int) := by
    by_cases hEq : L = Lmin + (idx : Int)
    · exact hEq
    · exfalso
      rcases Int.lt_or_gt_of_ne hEq with hlt | hgt
      · have h1 := hclean L hlt
        have h2 := hfront.2
        rw [h1] at h2
        cases cb L <;> simp at h2
      · have h1 := hfront.1 (Lmin + (idx : Int)) hgt
        rw [h1] at hflip
        cases cb (Lmin + (idx : Int)) <;> simp at hflip
  subst hL_eq
  obtain ⟨a, h2, _, hword⟩ := hlock
  have hp_false : cb (Lmin + (idx : Int)) = false := by
    unfold cb; simp [h2]
  have hbit_eq : ∀ d : Nat, d < 10 → bit0 ds (idx + d) = letter a d := by
    intro d hd
    rw [hget (idx + d), show Lmin + ((idx + d : Nat) : Int) = Lmin + (idx : Int) + (d : Int) by omega,
      hword d hd]
    cases cb (Lmin + (idx : Int) + (d : Int)) <;> cases letter a d <;> rfl
  have hok_true : lockWordOk1 idx (cb (Lmin + (idx : Int))) ds = true := by
    unfold lockWordOk1
    have hb0 : bit0 ds idx = letter a 0 := by simpa using hbit_eq 0 (by omega)
    rw [hp_false, hb0, hbit_eq 1 (by omega), hbit_eq 2 (by omega),
      hbit_eq 3 (by omega), hbit_eq 4 (by omega), hbit_eq 5 (by omega), hbit_eq 6 (by omega),
      hbit_eq 7 (by omega), hbit_eq 8 (by omega), hbit_eq 9 (by omega)]
    cases a <;> rfl
  rw [hok_true] at hfail
  cases hfail

/-! ### Section 2: All-position single-cell and unbounded two-cell perturbations -/

/-- Single-cell perturbation of `cb` at position `A`. -/
def flip1 (A : Int) (i : Int) : Bool := if i = A then !cb i else cb i

/-- Two-cell perturbation of `cb` at positions `A` and `B`. -/
def flip2 (A B : Int) (i : Int) : Bool := if i = A ∨ i = B then !cb i else cb i

theorem flip1_shift (A d : Int) (hd : d % 2 = 0) :
    shiftCfg d (flip1 A) = flip1 (A - d) := by
  funext i
  unfold shiftCfg flip1
  split <;> split <;> first | omega | rw [cb_add_even hd]

theorem flip2_shift (A B d : Int) (hd : d % 2 = 0) :
    shiftCfg d (flip2 A B) = flip2 (A - d) (B - d) := by
  funext i
  unfold shiftCfg flip2
  split <;> split <;> first | omega | rw [cb_add_even hd]

private theorem flip1_0_planesOk : PlanesOk 1 (fun _ => flip1 0) 0 [1] := by
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip1; simp [show i ≠ 0 by omega]
  · simp only [List.length_cons, List.length_nil] at hi
    unfold flip1; simp [show i ≠ 0 by omega]
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hj0; subst hk0; simp [flip1, cb]

private theorem flip1_1_planesOk : PlanesOk 1 (fun _ => flip1 1) 1 [0] := by
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip1; simp [show i ≠ 1 by omega]
  · simp only [List.length_cons, List.length_nil] at hi
    unfold flip1; simp [show i ≠ 1 by omega]
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hj0; subst hk0; simp [flip1, cb]

private theorem check_flip1_0_lock10 :
    let res := iterStep (allOnes 1) 10 (cb 0) [1]
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((0 : Int) - (10 : Int) - ((1 + 3 * 10 : Nat) : Int) + 1 + (18 : Int))
    checkLockAt1 18 pPos diffs = true := by decide +kernel

private theorem check_flip1_1_lock11 :
    let res := iterStep (allOnes 1) 11 (cb 1) [0]
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((1 : Int) - (11 : Int) - ((1 + 3 * 11 : Nat) : Int) + 1 + (21 : Int))
    checkLockAt1 21 pPos diffs = true := by decide +kernel

private theorem check_flip1_1_notLock10 :
    let res := iterStep (allOnes 1) 10 (cb 1) [0]
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((1 : Int) - (10 : Int) - ((1 + 3 * 10 : Nat) : Int) + 1 + (21 : Int))
    checkNotLocked1 21 pPos diffs = true := by decide +kernel

private theorem flip1_0_iterPred_lock10 : Lock (iterPred (flip1 0) 0 10) (-22) := by
  have h := singleLane_lockAt_sound 10 18 (flip1 0) 0 [1] flip1_0_planesOk check_flip1_0_lock10
  simpa using h

private theorem flip1_1_iterPred_lock11 : Lock (iterPred (flip1 1) 1 11) (-22) := by
  have h := singleLane_lockAt_sound 11 21 (flip1 1) 1 [0] flip1_1_planesOk check_flip1_1_lock11
  simpa using h

/-- Every `t`-step preimage (`t ≥ 10`) of a single-cell perturbation at an even position `A` is
locked at `A - 22 - 4 * (t - 10)`. -/
theorem single_cell_even_lock (A : Int) (hA : A % 2 = 0) (t : Nat) (ht : 10 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flip1 A) :
    Lock x (A - 22 - 4 * ((t - 10 : Nat) : Int)) := by
  let x10 := evol x (t - 10)
  have he10 : evol x10 10 = flip1 A := by
    have := evol_add x (t - 10) 10
    rw [show t - 10 + 10 = t by omega, hevol] at this
    exact this.symm
  let ref := shiftCfg (-A) (iterPred (flip1 0) 0 10)
  have href_evol : evol ref 10 = flip1 A := by
    funext i
    rw [evol_shift (-A), evol_iterPred (flip1 0) 0 (fun j hj => by unfold flip1; simp [show j ≠ 0 by omega]) 10]
    have hsh := congrFun (flip1_shift 0 (-A) (by omega)) i
    simpa [shiftCfg] using hsh
  have hx10_eq : x10 = ref :=
    evol_unique_of_cb_right 10 x10 ref A (by rw [he10, href_evol])
      (fun i hi => by rw [he10]; unfold flip1; simp [show i ≠ A by omega])
  have hlock10 : Lock x10 (A - 22) := by
    rw [hx10_eq]
    have h := lock_shift (d := -A) (by omega) flip1_0_iterPred_lock10
    rwa [show (-22 : Int) - -A = A - 22 by omega] at h
  exact lock_run x (t - 10) (A - 22) hlock10

/-- Every `t`-step preimage (`t ≥ 11`) of a single-cell perturbation at an odd position `A` is
locked at `A - 23 - 4 * (t - 11)`. -/
theorem single_cell_odd_lock (A : Int) (hA : A % 2 = 1) (t : Nat) (ht : 11 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flip1 A) :
    Lock x (A - 23 - 4 * ((t - 11 : Nat) : Int)) := by
  let x11 := evol x (t - 11)
  have he11 : evol x11 11 = flip1 A := by
    have := evol_add x (t - 11) 11
    rw [show t - 11 + 11 = t by omega, hevol] at this
    exact this.symm
  let d : Int := 1 - A
  have hd : d % 2 = 0 := by omega
  let ref := shiftCfg d (iterPred (flip1 1) 1 11)
  have href_evol : evol ref 11 = flip1 A := by
    funext i
    rw [evol_shift d, evol_iterPred (flip1 1) 1 (fun j hj => by unfold flip1; simp [show j ≠ 1 by omega]) 11]
    have hsh := congrFun (flip1_shift 1 d hd) i
    have hA' : 1 - d = A := by omega
    simpa [shiftCfg, hA'] using hsh
  have hx11_eq : x11 = ref :=
    evol_unique_of_cb_right 11 x11 ref A (by rw [he11, href_evol])
      (fun i hi => by rw [he11]; unfold flip1; simp [show i ≠ A by omega])
  have hlock11 : Lock x11 (A - 23) := by
    rw [hx11_eq]
    have h := lock_shift (d := d) hd flip1_1_iterPred_lock11
    rwa [show (-22 : Int) - d = A - 23 by omega] at h
  exact lock_run x (t - 11) (A - 23) hlock11

/-- Screened single-cell cone (even anchor): for any whole-line configuration `x` (arbitrary right
tail allowed), if `evol x 10` is `cb` left of `A`, `!cb A` at `A`, and `cb` on `[A + 1, A + 32]`,
then `Lock x (A - 22)`. -/
theorem screened_single_cell_even_locked (A : Int) (hA : A % 2 = 0) (x : Int → Bool)
    (hleft : ∀ i, i < A → evol x 10 i = cb i)
    (hflip : evol x 10 A = !cb A)
    (hgap : ∀ i, A < i → i ≤ A + 32 → evol x 10 i = cb i) :
    Lock x (A - 22) := by
  let ref := shiftCfg (-A) (iterPred (flip1 0) 0 10)
  have href_evol : evol ref 10 = flip1 A := by
    funext i
    rw [evol_shift (-A), evol_iterPred (flip1 0) 0 (fun j hj => by unfold flip1; simp [show j ≠ 0 by omega]) 10]
    have hsh := congrFun (flip1_shift 0 (-A) (by omega)) i
    simpa [shiftCfg] using hsh
  have href_lock : Lock ref (A - 22) := by
    have h := lock_shift (d := -A) (by omega) flip1_0_iterPred_lock10
    rwa [show (-22 : Int) - -A = A - 22 by omega] at h
  exact evol_lock_of_screened_cluster 10 x ref A (A - 22) (by omega)
    (fun i hi => by
      rw [href_evol]; unfold flip1
      by_cases hEq : i = A
      · subst hEq; simp [hflip]
      · simp [hEq, hleft i (by omega)])
    (fun i h1 h2 => hgap i h1 (by omega))
    (fun i h1 _ => by rw [href_evol]; unfold flip1; simp [show i ≠ A by omega])
    href_lock

/-- Screened single-cell cone (odd anchor): for any whole-line configuration `x` (arbitrary right
tail allowed), if `evol x 11` is `cb` left of `A`, `!cb A` at `A`, and `cb` on `[A + 1, A + 35]`,
then `Lock x (A - 23)`. -/
theorem screened_single_cell_odd_locked (A : Int) (hA : A % 2 = 1) (x : Int → Bool)
    (hleft : ∀ i, i < A → evol x 11 i = cb i)
    (hflip : evol x 11 A = !cb A)
    (hgap : ∀ i, A < i → i ≤ A + 35 → evol x 11 i = cb i) :
    Lock x (A - 23) := by
  let d : Int := 1 - A
  have hd : d % 2 = 0 := by omega
  let ref := shiftCfg d (iterPred (flip1 1) 1 11)
  have href_evol : evol ref 11 = flip1 A := by
    funext i
    rw [evol_shift d, evol_iterPred (flip1 1) 1 (fun j hj => by unfold flip1; simp [show j ≠ 1 by omega]) 11]
    have hsh := congrFun (flip1_shift 1 d hd) i
    have hA' : 1 - d = A := by omega
    simpa [shiftCfg, hA'] using hsh
  have href_lock : Lock ref (A - 23) := by
    have h := lock_shift (d := d) hd flip1_1_iterPred_lock11
    rwa [show (-22 : Int) - d = A - 23 by omega] at h
  exact evol_lock_of_screened_cluster 11 x ref A (A - 23) (by omega)
    (fun i hi => by
      rw [href_evol]; unfold flip1
      by_cases hEq : i = A
      · subst hEq; simp [hflip]
      · simp [hEq, hleft i (by omega)])
    (fun i h1 h2 => hgap i h1 (by omega))
    (fun i h1 _ => by rw [href_evol]; unfold flip1; simp [show i ≠ A by omega])
    href_lock

/-- Sharpness of the 11-step single-cell lock entry bound: the unique 10-step preimage of
`flip1 1` is not locked at any position. -/
theorem single_cell_not_locked_at_10 (x : Int → Bool) (hevol : evol x 10 = flip1 1) :
    ¬ ∃ L, Lock x L := by
  have huniq : x = iterPred (flip1 1) 1 10 :=
    evol_unique_of_cb_right 10 x (iterPred (flip1 1) 1 10) 1
      (by rw [hevol, evol_iterPred (flip1 1) 1 (fun i hi => by unfold flip1; simp [show i ≠ 1 by omega]) 10])
      (fun i hi => by rw [hevol]; unfold flip1; simp [show i ≠ 1 by omega])
  rw [huniq]
  exact singleLane_notLocked_sound 10 21 (flip1 1) 1 [0] flip1_1_planesOk check_flip1_1_notLock10

/-! #### Near two-cell kernel verification (32 even cases + 35 odd cases) -/

/-- Build right-to-left planes for the `M` two-cell configurations `flip2 A (A + j + 1)`
(`0 ≤ j < M`), supported on `[A, A + M]`. -/
def initTwoCellAux (ones : Nat) : Nat → Nat → Bool → List Nat → List Nat
  | 0, _, _, acc => acc
  | rem + 1, k, pk, acc =>
    let diff := if k = 0 then ones else (1 <<< (k - 1))
    initTwoCellAux ones rem (k + 1) (!pk) ((diff ^^^ cbP ones pk) :: acc)

def initTwoCellPlanes (M : Nat) (pA : Bool) : List Nat :=
  initTwoCellAux (allOnes M) (M + 1) 0 pA []

private theorem initTwoCellAux_spec (M : Nat) (A : Int) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ j, j < M → ∀ r (hr : r < acc.length),
        acc[r].testBit j = flip2 A (A + (j : Int) + 1) (A + ((k - 1 - r : Nat) : Int))) →
      (initTwoCellAux (allOnes M) rem k (cb (A + (k : Int))) acc).length = k + rem ∧
      ∀ j, j < M → ∀ r (hr : r < (initTwoCellAux (allOnes M) rem k (cb (A + (k : Int))) acc).length),
        (initTwoCellAux (allOnes M) rem k (cb (A + (k : Int))) acc)[r].testBit j =
          flip2 A (A + (j : Int) + 1) (A + ((k + rem - 1 - r : Nat) : Int))
  | 0, k, acc, hlen, hacc => by
    simp only [initTwoCellAux, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | rem + 1, k, acc, hlen, hacc => by
    simp only [initTwoCellAux]
    have hcb1 : (!cb (A + (k : Int))) = cb (A + ((k + 1 : Nat) : Int)) := by
      rw [show A + ((k + 1 : Nat) : Int) = A + (k : Int) + 1 by omega, cb_add_one]
    let diff := if k = 0 then allOnes M else (1 <<< (k - 1))
    have hacc' : ∀ j, j < M → ∀ r (hr : r < ((diff ^^^ cbP (allOnes M) (cb (A + (k : Int)))) :: acc).length),
        ((diff ^^^ cbP (allOnes M) (cb (A + (k : Int)))) :: acc)[r].testBit j =
          flip2 A (A + (j : Int) + 1) (A + ((k + 1 - 1 - r : Nat) : Int)) := by
      intro j hj r hr
      cases r with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero,
          Nat.testBit_xor, testBit_cbP hj]
        unfold flip2
        by_cases hk0 : k = 0
        · subst hk0
          simp only [diff, ↓reduceIte, testBit_allOnes, hj, decide_true, Int.natCast_zero,
            Int.add_zero, true_or]
          cases cb A <;> rfl
        · simp only [diff, hk0, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          by_cases hkj : k - 1 = j
          · have heq : A + (k : Int) = A + (j : Int) + 1 := by omega
            simp only [hkj, decide_true, heq, or_true, ↓reduceIte]
            cases cb (A + (j : Int) + 1) <;> rfl
          · have hne1 : A + (k : Int) ≠ A := by omega
            have hne2 : A + (k : Int) ≠ A + (j : Int) + 1 := by omega
            simp only [hkj, decide_false, hne1, hne2, or_self, ↓reduceIte]
            cases cb (A + (k : Int)) <;> rfl
      | succ r =>
        simp only [List.getElem_cons_succ]
        rw [show k + 1 - 1 - (r + 1) = k - 1 - r by omega]
        exact hacc j hj r (by simpa using hr)
    have hih := initTwoCellAux_spec M A rem (k + 1)
      ((diff ^^^ cbP (allOnes M) (cb (A + (k : Int)))) :: acc) (by simp [hlen]) hacc'
    simp only [hcb1]
    refine ⟨by rw [hih.1]; omega, fun j hj r hr => ?_⟩
    have := hih.2 j hj r hr
    rwa [show k + 1 + rem = k + (rem + 1) by omega] at this

private theorem initTwoCellPlanes_ok (M : Nat) (A : Int) :
    (initTwoCellPlanes M (cb A)).length = M + 1 ∧
    PlanesOk M (fun j => flip2 A (A + (j : Int) + 1)) (A + (M : Int)) (initTwoCellPlanes M (cb A)) := by
  have hspec := initTwoCellAux_spec M A (M + 1) 0 [] rfl (fun _ _ _ hr => by simp at hr)
  have hlen : (initTwoCellPlanes M (cb A)).length = M + 1 := by
    simpa [initTwoCellPlanes, Int.natCast_zero, Int.add_zero] using hspec.1
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro j hj i hi
    unfold flip2; simp [show ¬ (i = A ∨ i = A + (j : Int) + 1) by omega]
  · intro j hj i hi
    rw [hlen] at hi
    unfold flip2; simp [show ¬ (i = A ∨ i = A + (j : Int) + 1) by omega]
  · intro j hj k hk
    have hbit := hspec.2 j hj k (by simpa [initTwoCellPlanes, Int.natCast_zero, Int.add_zero] using hk)
    rw [hlen] at hk
    have hpos : A + ((M - k : Nat) : Int) = A + (M : Int) - (k : Int) := by omega
    simpa [initTwoCellPlanes, Int.natCast_zero, Int.add_zero, hpos] using hbit

private theorem check_twoCell_even_32 :
    let ones := allOnes 32
    let ps0 := initTwoCellPlanes 32 (cb 0)
    let res := iterStep ones 18 (cb 32) ps0
    let diffs := rtlToLtrDiffs ones res.1 res.2 []
    let pLmin := cb ((32 : Int) - (18 : Int) - ((33 + 3 * 18 : Nat) : Int) + 1)
    scanLock ones 100 0 pLmin ones 0 diffs == ones := by decide +kernel

private theorem check_twoCell_odd_35 :
    let ones := allOnes 35
    let ps0 := initTwoCellPlanes 35 (cb 1)
    let res := iterStep ones 19 (cb 36) ps0
    let diffs := rtlToLtrDiffs ones res.1 res.2 []
    let pLmin := cb ((36 : Int) - (19 : Int) - ((36 + 3 * 19 : Nat) : Int) + 1)
    scanLock ones 120 0 pLmin ones 0 diffs == ones := by decide +kernel

private theorem twoCell_near_even_lock (j : Nat) (hj : j < 32) :
    ∃ L, Lock (iterPred (flip2 0 ((j : Int) + 1)) 32 18) L := by
  have hok := initTwoCellPlanes_ok 32 0
  have h := bitSliced_lock_sound 32 18 100 (fun k => flip2 0 (0 + (k : Int) + 1)) 32
    (initTwoCellPlanes 32 (cb 0)) (by simpa using hok.2) (by simpa [hok.1] using check_twoCell_even_32) j hj
  obtain ⟨L, hL, _⟩ := h
  exact ⟨L, by simpa using hL⟩

private theorem twoCell_near_odd_lock (j : Nat) (hj : j < 35) :
    ∃ L, Lock (iterPred (flip2 1 (1 + (j : Int) + 1)) 36 19) L := by
  have hok := initTwoCellPlanes_ok 35 1
  have h := bitSliced_lock_sound 35 19 120 (fun k => flip2 1 (1 + (k : Int) + 1)) 36
    (initTwoCellPlanes 35 (cb 1)) (by simpa using hok.2) (by simpa [hok.1] using check_twoCell_odd_35) j hj
  obtain ⟨L, hL, _⟩ := h
  exact ⟨L, by simpa using hL⟩

/-- Universal two-cell lock entry (no width bound): for every `A < B`, every `t`-step preimage
(`t ≥ 19`) of `flip2 A B` is locked. -/
theorem two_cell_preimage_locked_ge_19 (A B : Int) (hAB : A < B) (t : Nat) (ht : 19 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flip2 A B) :
    ∃ L, Lock x L := by
  have hpar : A % 2 = 0 ∨ A % 2 = 1 := by omega
  rcases hpar with hA | hA
  · by_cases hfar : A + 33 ≤ B
    · let x10 := evol x (t - 10)
      have he10 : evol x10 10 = flip2 A B := by
        have := evol_add x (t - 10) 10
        rw [show t - 10 + 10 = t by omega, hevol] at this
        exact this.symm
      have hlock10 : Lock x10 (A - 22) :=
        screened_single_cell_even_locked A hA x10
          (fun i hi => by rw [he10]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
          (by rw [he10]; unfold flip2; simp)
          (fun i h1 h2 => by rw [he10]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      exact ⟨A - 22 - 4 * ((t - 10 : Nat) : Int), lock_run x (t - 10) (A - 22) hlock10⟩
    · let j : Nat := (B - A - 1).toNat
      have hj : j < 32 := by omega
      obtain ⟨L0, hL0⟩ := twoCell_near_even_lock j hj
      let x18 := evol x (t - 18)
      have he18 : evol x18 18 = flip2 A B := by
        have := evol_add x (t - 18) 18
        rw [show t - 18 + 18 = t by omega, hevol] at this
        exact this.symm
      let ref := shiftCfg (-A) (iterPred (flip2 0 ((j : Int) + 1)) 32 18)
      have href_evol : evol ref 18 = flip2 A B := by
        funext i
        rw [evol_shift (-A), evol_iterPred (flip2 0 ((j : Int) + 1)) 32
          (fun k hk => by unfold flip2; simp [show ¬ (k = 0 ∨ k = (j : Int) + 1) by omega]) 18]
        have hsh := congrFun (flip2_shift 0 ((j : Int) + 1) (-A) (by omega)) i
        have hB_eq : (j : Int) + 1 - -A = B := by omega
        simpa [shiftCfg, hB_eq] using hsh
      have hx18_eq : x18 = ref :=
        evol_unique_of_cb_right 18 x18 ref B (by rw [he18, href_evol])
          (fun i hi => by rw [he18]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      have hlock18 : Lock x18 (L0 - -A) := by
        rw [hx18_eq]
        exact lock_shift (d := -A) (by omega) hL0
      exact ⟨L0 - -A - 4 * ((t - 18 : Nat) : Int), lock_run x (t - 18) (L0 - -A) hlock18⟩
  · by_cases hfar : A + 36 ≤ B
    · let x11 := evol x (t - 11)
      have he11 : evol x11 11 = flip2 A B := by
        have := evol_add x (t - 11) 11
        rw [show t - 11 + 11 = t by omega, hevol] at this
        exact this.symm
      have hlock11 : Lock x11 (A - 23) :=
        screened_single_cell_odd_locked A hA x11
          (fun i hi => by rw [he11]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
          (by rw [he11]; unfold flip2; simp)
          (fun i h1 h2 => by rw [he11]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      exact ⟨A - 23 - 4 * ((t - 11 : Nat) : Int), lock_run x (t - 11) (A - 23) hlock11⟩
    · let j : Nat := (B - A - 1).toNat
      have hj : j < 35 := by omega
      obtain ⟨L0, hL0⟩ := twoCell_near_odd_lock j hj
      let x19 := evol x (t - 19)
      have he19 : evol x19 19 = flip2 A B := by
        have := evol_add x (t - 19) 19
        rw [show t - 19 + 19 = t by omega, hevol] at this
        exact this.symm
      let d : Int := 1 - A
      have hd : d % 2 = 0 := by omega
      let ref := shiftCfg d (iterPred (flip2 1 (1 + (j : Int) + 1)) 36 19)
      have href_evol : evol ref 19 = flip2 A B := by
        funext i
        rw [evol_shift d, evol_iterPred (flip2 1 (1 + (j : Int) + 1)) 36
          (fun k hk => by unfold flip2; simp [show ¬ (k = 1 ∨ k = 1 + (j : Int) + 1) by omega]) 19]
        have hsh := congrFun (flip2_shift 1 (1 + (j : Int) + 1) d hd) i
        have hA_eq : 1 - d = A := by omega
        have hB_eq : 1 + (j : Int) + 1 - d = B := by omega
        simpa [shiftCfg, hA_eq, hB_eq] using hsh
      have hx19_eq : x19 = ref :=
        evol_unique_of_cb_right 19 x19 ref B (by rw [he19, href_evol])
          (fun i hi => by rw [he19]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      have hlock19 : Lock x19 (L0 - d) := by
        rw [hx19_eq]
        exact lock_shift (d := d) hd hL0
      exact ⟨L0 - d - 4 * ((t - 19 : Nat) : Int), lock_run x (t - 19) (L0 - d) hlock19⟩

/-- Existence of a locked 19-step preimage for every two-cell perturbation `flip2 A B` (`A < B`). -/
theorem two_cell_perturbation_enters_lock (A B : Int) (hAB : A < B) :
    ∃ x L, evol x 19 = flip2 A B ∧ Lock x L := by
  let x := iterPred (flip2 A B) B 19
  have he : evol x 19 = flip2 A B :=
    evol_iterPred (flip2 A B) B (fun i hi => by unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega]) 19
  obtain ⟨L, hL⟩ := two_cell_preimage_locked_ge_19 A B hAB 19 (Nat.le_refl 19) x he
  exact ⟨x, L, he, hL⟩

/-- Exact four-cells-per-step left front propagation along all earlier predecessors of every
two-cell perturbation `flip2 A B` (`A < B`). -/
theorem two_cell_preimage_front_exact (A B : Int) (hAB : A < B) (t : Nat) (ht : 19 ≤ t)
    (u : Nat) (x : Int → Bool) (hevol : evol x (u + t) = flip2 A B) :
    ∃ L, Lock (evol x u) L ∧
      (∀ i, i < L - 4 * (u : Int) → x i = cb i) ∧
      x (L - 4 * (u : Int)) = !cb (L - 4 * (u : Int)) := by
  have he : evol (evol x u) t = flip2 A B := by rw [← evol_add x u t, hevol]
  obtain ⟨L, hL⟩ := two_cell_preimage_locked_ge_19 A B hAB t ht (evol x u) he
  exact ⟨L, hL, front_exact x u L hL⟩

/-- If `evol x t` is `cb` strictly right of `B` and `Lock x L`, then `L + t + 9 ≤ B`. -/
theorem lock_pos_le_of_cb_right (t : Nat) (x : Int → Bool) (B L : Int)
    (hcb : ∀ i, B < i → evol x t i = cb i) (hlock : Lock x L) :
    L + (t : Int) + 9 ≤ B := by
  have hx : x = iterPred (evol x t) B t :=
    evol_unique_of_cb_right t x (iterPred (evol x t) B t) B
      (evol_iterPred (evol x t) B hcb t).symm hcb
  obtain ⟨a, _, _, hword⟩ := hlock
  have h9 : x (L + 9) = xor (cb (L + 9)) (letter a 9) := hword 9 (by omega)
  have hdiff : x (L + 9) ≠ cb (L + 9) := by
    rw [h9]; cases a <;> cases cb (L + 9) <;> decide
  by_cases hle : L + (t : Int) + 9 ≤ B
  · exact hle
  · exfalso
    have hclean : x (L + 9) = cb (L + 9) := by
      rw [hx]; exact iterPred_right (evol x t) B hcb t (L + 9) (by omega)
    exact hdiff hclean

/-- Screened two-cell cone: for any whole-line configuration `x` (arbitrary right tail allowed)
and any `t ≥ 19`, if `evol x t` is `cb` left of `A`, `!cb A` at `A`, `cb` on `(A, B)`, `!cb B`
at `B`, and `cb` on the 59-cell buffer `[B + 1, B + 59]`, then `x` is locked. -/
theorem screened_two_cell_locked (A B : Int) (hAB : A < B) (t : Nat) (ht : 19 ≤ t)
    (x : Int → Bool)
    (hleft : ∀ i, i < A → evol x t i = cb i)
    (hA : evol x t A = !cb A)
    (hmid : ∀ i, A < i → i < B → evol x t i = cb i)
    (hB : evol x t B = !cb B)
    (hgap : ∀ i, B < i → i ≤ B + 59 → evol x t i = cb i) :
    ∃ L, Lock x L := by
  let x19 := evol x (t - 19)
  have he19 : evol x19 19 = evol x t := by
    have := evol_add x (t - 19) 19
    rw [show t - 19 + 19 = t by omega] at this
    exact this.symm
  obtain ⟨ref, L, href_evol, href_lock⟩ := two_cell_perturbation_enters_lock A B hAB
  have hL : L + 19 + 9 ≤ B :=
    lock_pos_le_of_cb_right 19 ref B L
      (fun i hi => by rw [href_evol]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      href_lock
  have hx19 : Lock x19 L :=
    evol_lock_of_screened_cluster 19 x19 ref B L (by omega)
      (fun i hi => by
        rw [he19, href_evol]; unfold flip2
        by_cases hiA : i = A
        · subst hiA; simp [hA]
        · by_cases hiB : i = B
          · subst hiB; simp [hB]
          · simp only [hiA, hiB, or_self, ↓reduceIte]
            by_cases hlt : i < A
            · exact hleft i hlt
            · exact hmid i (by omega) (by omega))
      (fun i h1 h2 => by rw [he19]; exact hgap i h1 (by omega))
      (fun i h1 _ => by rw [href_evol]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      href_lock
  exact ⟨L - 4 * ((t - 19 : Nat) : Int), lock_run x (t - 19) L hx19⟩

/-! #### Sharpness of 19 for two-cell perturbations (`flip2 1 13` at `t = 18`) -/

private def flip2_1_13_planes : List Nat :=
  [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0]

private theorem flip2_1_13_planesOk :
    PlanesOk 1 (fun _ => flip2 1 13) 13 flip2_1_13_planes := by
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega]
  · simp only [flip2_1_13_planes, List.length_cons, List.length_nil] at hi
    unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega]
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [flip2_1_13_planes, List.length_cons, List.length_nil] at hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp [flip2_1_13_planes, flip2, cb]
    | k + 13 => omega

private theorem check_flip2_1_13_notLock18 :
    let res := iterStep (allOnes 1) 18 (cb 13) flip2_1_13_planes
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((13 : Int) - (18 : Int) - ((13 + 3 * 18 : Nat) : Int) + 1 + (37 : Int))
    checkNotLocked1 37 pPos diffs = true := by decide +kernel

/-- Sharpness of the 19-step two-cell lock entry bound: the unique 18-step preimage of
`flip2 1 13` is not locked at any position. -/
theorem two_cell_not_locked_at_18 (x : Int → Bool) (hevol : evol x 18 = flip2 1 13) :
    ¬ ∃ L, Lock x L := by
  have huniq : x = iterPred (flip2 1 13) 13 18 :=
    evol_unique_of_cb_right 18 x (iterPred (flip2 1 13) 13 18) 13
      (by rw [hevol, evol_iterPred (flip2 1 13) 13
        (fun i hi => by unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega]) 18])
      (fun i hi => by rw [hevol]; unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega])
  rw [huniq]
  exact singleLane_notLocked_sound 18 37 (flip2 1 13) 13 flip2_1_13_planes
    flip2_1_13_planesOk check_flip2_1_13_notLock18

/-! ### Section 3: Universal well-separated multi-cell lock entry (arbitrary cell count and width) -/

/-- Minimum separation gap required after position `a`: `33` when `a` is even, `36` when `a` is
odd. -/
def sepGap (a : Int) : Int := if a % 2 = 0 then 33 else 36

/-- A strictly increasing list of perturbed positions whose consecutive gaps are at least
`sepGap a` (`33` after an even cell, `36` after an odd cell). -/
inductive WellSeparated : List Int → Prop
  | nil : WellSeparated []
  | singleton (a : Int) : WellSeparated [a]
  | cons (a b : Int) (rest : List Int) :
      a + sepGap a ≤ b → WellSeparated (b :: rest) → WellSeparated (a :: b :: rest)

/-- Perturbation of `cb` flipping every position in `ps`. -/
def flipList (ps : List Int) (i : Int) : Bool := if i ∈ ps then !cb i else cb i

private theorem sepGap_ge_33 (a : Int) : 33 ≤ sepGap a := by
  unfold sepGap; split <;> omega

/-- Every tail element of a `WellSeparated (a :: rest)` list lies at distance at least `sepGap a`
to the right of `a`. -/
theorem wellSeparated_tail_ge : ∀ {a : Int} {rest : List Int},
    WellSeparated (a :: rest) → ∀ b, b ∈ rest → a + sepGap a ≤ b
  | _, [], _, _, hb => by simp at hb
  | a, c :: rs, hws, b, hb => by
    cases hws with
    | cons _ _ _ hstep hrest =>
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hmem
      · exact hstep
      · have hge := wellSeparated_tail_ge hrest b hmem
        have hpos := sepGap_ge_33 c
        omega

/-- Every `WellSeparated` list is strictly increasing, hence has no duplicate positions. -/
theorem wellSeparated_pairwise_lt : ∀ {ps : List Int}, WellSeparated ps → ps.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, hws => by
    cases hws with
    | cons _ _ _ hstep hrest =>
      refine List.pairwise_cons.mpr ⟨?_, wellSeparated_pairwise_lt hrest⟩
      intro x hx
      have hge := wellSeparated_tail_ge (WellSeparated.cons a b rest hstep hrest) x hx
      have hpos := sepGap_ge_33 a
      omega

theorem wellSeparated_nodup {ps : List Int} (hws : WellSeparated ps) : ps.Nodup :=
  (wellSeparated_pairwise_lt hws).imp (fun h => Int.ne_of_lt h)

private theorem exists_list_upper_bound : ∀ ps : List Int, ∃ R : Int, ∀ x, x ∈ ps → x ≤ R
  | [] => ⟨0, fun _ h => by simp at h⟩
  | a :: rest =>
    let ⟨R, hR⟩ := exists_list_upper_bound rest
    ⟨if a ≤ R then R else a, fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · split <;> omega
      · have := hR x hmem; split <;> omega⟩

/-- Every `t`-step preimage (`t ≥ 10`) of a nonempty well-separated perturbation with even leftmost
cell `a` is locked at `a - 22 - 4 * (t - 10)`, for any number of cells and any total width. -/
theorem wellSeparated_even_preimage_locked_ge_10 (a : Int) (rest : List Int)
    (hws : WellSeparated (a :: rest)) (ha : a % 2 = 0)
    (t : Nat) (ht : 10 ≤ t) (x : Int → Bool) (hevol : evol x t = flipList (a :: rest)) :
    Lock x (a - 22 - 4 * ((t - 10 : Nat) : Int)) := by
  let x10 := evol x (t - 10)
  have he10 : evol x10 10 = flipList (a :: rest) := by
    have := evol_add x (t - 10) 10
    rw [show t - 10 + 10 = t by omega, hevol] at this
    exact this.symm
  have hsep : sepGap a = 33 := by unfold sepGap; simp [ha]
  have hlock10 : Lock x10 (a - 22) :=
    screened_single_cell_even_locked a ha x10
      (fun i hi => by
        rw [he10]; unfold flipList
        have hnot : i ∉ a :: rest := by
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htail
          · omega
          · have := wellSeparated_tail_ge hws i htail; omega
        simp [hnot])
      (by rw [he10]; unfold flipList; simp)
      (fun i h1 h2 => by
        rw [he10]; unfold flipList
        have hnot : i ∉ a :: rest := by
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htail
          · omega
          · have := wellSeparated_tail_ge hws i htail; omega
        simp [hnot])
  exact lock_run x (t - 10) (a - 22) hlock10

/-- Every `t`-step preimage (`t ≥ 11`) of a nonempty well-separated perturbation with odd leftmost
cell `a` is locked at `a - 23 - 4 * (t - 11)`, for any number of cells and any total width. -/
theorem wellSeparated_odd_preimage_locked_ge_11 (a : Int) (rest : List Int)
    (hws : WellSeparated (a :: rest)) (ha : a % 2 = 1)
    (t : Nat) (ht : 11 ≤ t) (x : Int → Bool) (hevol : evol x t = flipList (a :: rest)) :
    Lock x (a - 23 - 4 * ((t - 11 : Nat) : Int)) := by
  let x11 := evol x (t - 11)
  have he11 : evol x11 11 = flipList (a :: rest) := by
    have := evol_add x (t - 11) 11
    rw [show t - 11 + 11 = t by omega, hevol] at this
    exact this.symm
  have hsep : sepGap a = 36 := by unfold sepGap; simp [show a % 2 ≠ 0 by omega]
  have hlock11 : Lock x11 (a - 23) :=
    screened_single_cell_odd_locked a ha x11
      (fun i hi => by
        rw [he11]; unfold flipList
        have hnot : i ∉ a :: rest := by
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htail
          · omega
          · have := wellSeparated_tail_ge hws i htail; omega
        simp [hnot])
      (by rw [he11]; unfold flipList; simp)
      (fun i h1 h2 => by
        rw [he11]; unfold flipList
        have hnot : i ∉ a :: rest := by
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htail
          · omega
          · have := wellSeparated_tail_ge hws i htail; omega
        simp [hnot])
  exact lock_run x (t - 11) (a - 23) hlock11

/-- Universal well-separated multi-cell lock entry (any number of cells, arbitrary width): every
`t`-step preimage (`t ≥ 11`) of `flipList (a :: rest)` with `WellSeparated (a :: rest)` is
locked. -/
theorem wellSeparated_preimage_locked_ge_11 (a : Int) (rest : List Int)
    (hws : WellSeparated (a :: rest)) (t : Nat) (ht : 11 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flipList (a :: rest)) :
    ∃ L, Lock x L := by
  have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hpar with ha | ha
  · exact ⟨a - 22 - 4 * ((t - 10 : Nat) : Int),
      wellSeparated_even_preimage_locked_ge_10 a rest hws ha t (by omega) x hevol⟩
  · exact ⟨a - 23 - 4 * ((t - 11 : Nat) : Int),
      wellSeparated_odd_preimage_locked_ge_11 a rest hws ha t ht x hevol⟩

/-- Existence of a locked 11-step preimage for every nonempty well-separated perturbation
`flipList (a :: rest)` of arbitrary cell count and width. -/
theorem wellSeparated_perturbation_enters_lock (a : Int) (rest : List Int)
    (hws : WellSeparated (a :: rest)) :
    ∃ x L, evol x 11 = flipList (a :: rest) ∧ Lock x L := by
  obtain ⟨R, hR⟩ := exists_list_upper_bound (a :: rest)
  let x := iterPred (flipList (a :: rest)) R 11
  have he : evol x 11 = flipList (a :: rest) :=
    evol_iterPred (flipList (a :: rest)) R (fun i hi => by
      unfold flipList
      have hnot : i ∉ a :: rest := fun hmem => by have := hR i hmem; omega
      simp [hnot]) 11
  obtain ⟨L, hL⟩ := wellSeparated_preimage_locked_ge_11 a rest hws 11 (Nat.le_refl 11) x he
  exact ⟨x, L, he, hL⟩

/-- Exact four-cells-per-step left front propagation along all earlier predecessors of every
nonempty well-separated perturbation `flipList (a :: rest)`. -/
theorem wellSeparated_preimage_front_exact (a : Int) (rest : List Int)
    (hws : WellSeparated (a :: rest)) (t : Nat) (ht : 11 ≤ t)
    (u : Nat) (x : Int → Bool) (hevol : evol x (u + t) = flipList (a :: rest)) :
    ∃ L, Lock (evol x u) L ∧
      (∀ i, i < L - 4 * (u : Int) → x i = cb i) ∧
      x (L - 4 * (u : Int)) = !cb (L - 4 * (u : Int)) := by
  have he : evol (evol x u) t = flipList (a :: rest) := by rw [← evol_add x u t, hevol]
  obtain ⟨L, hL⟩ := wellSeparated_preimage_locked_ge_11 a rest hws t ht (evol x u) he
  exact ⟨L, hL, front_exact x u L hL⟩

end Rule30CheckerboardPerturbationCones
end Ruliology.CellularAutomata
