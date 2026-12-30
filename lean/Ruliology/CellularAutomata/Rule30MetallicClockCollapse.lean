module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity
public import Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
public import Ruliology.CellularAutomata.Rule30SidewaysOrSensitization
public import Ruliology.CellularAutomata.Rule30EasternChannelBarriers

/-!
# Metallic-Ratio Eastern Strip Plateau and Constant-Size Width-8 Collapse on Periodic Odd-Black Clocks

This module analyzes the all-width eastern strip observer hierarchy
`Rule30EasternChannelAndEntropy.EasternStripObs K` and the full-line eastern channel
`Rule30EasternChannelAndEntropy.GenuineEasternObs` on periodic odd-black center clocks
`multiOddBlackClock a m n = (0^a 1^(2 * m + 1))^n` (specializing at `m = 0` to
`oddBlackClock a n = (0^a 1)^n`, the length-`n * (a + 1)` prefix of
`Rule30OddBlackMetallicCapacity.oddBlackClock a 0` and equal to
`Rule30PeriodicClockFork.repWord n (List.replicate a false ++ [true])`, with
`oddBlackClock 1 n = Rule30ZeroBoundaryBarriers.altWord n`). Together with the `K = 0`
characterization of `Rule30EasternChannelAndEntropy.easternStripObs_zero_width`, the module
establishes a width-1/2 metallic plateau (with width-2 invariance in `m`), width-3 drop, and
width-8 constant-size collapse across observer widths `K`:

1. Universal width-`2` `m`-invariant metallic-ratio exactness (`∀ a ≥ 1, ∀ m n : Nat`) and
   `m = 0` width-`1`/`2` exactness (`∀ a ≥ 1, ∀ K ∈ {1, 2}, ∀ n : Nat`):
   - Defines `multiClockBlock a m = 0^a 1^(2 * m + 1)`, `multiOddBlackClock a m n`,
     `multiObsBlock a m r = obsBlock (a + 2 * m) r` (`0 ≤ r ≤ a`), and the duplicate-free block
     observation language `multiMetallicObsWords a m n` of `n` concatenated monotone blocks in which
     `r = 0` cannot immediately follow a block with `r < a` (specializing at `m = 0` to
     `clockBlock a`, `oddBlackClock a n`, `obsBlock a r`, and `metallicObsWords a n`
     definitionally).
   - Proves `(multiMetallicObsWords a m n).Nodup` (`multiMetallicObsWords_nodup`), exact
     cardinality `(multiMetallicObsWords a m n).length = Rule30OddBlackMetallicCapacity.metallicCount a n`
     (`multiMetallicObsWords_length`), and `a ^ n ≤ metallicCount a n` (`pow_le_metallicCount`),
     with `metallicObsWords_nodup` and `metallicObsWords_length` as `m = 0` specializations.
   - Through the exact width-`K` subset-automaton bridge
     `Rule30EasternChannelBarriers.easternStripObs_iff_runMask_ne_zero`, proves
     `EasternStripObs 2 (multiOddBlackClock a m n) w ↔ w ∈ multiMetallicObsWords a m n` for every
     `a ≥ 1`, `m : Nat`, and `n : Nat` (`easternStripObs_two_multiOddBlackClock_iff`), and at
     `m = 0` proves `EasternStripObs K (oddBlackClock a n) m ↔ m ∈ metallicObsWords a n` for every
     `a ≥ 1`, `1 ≤ K ≤ 2`, and `n : Nat` (`easternStripObs_oddBlackClock_one_two_iff`), and hence
     `EasternStripObs 2 (oddBlackClock a n) m ↔ EasternStripObs 1 (oddBlackClock a n) m`
     (`easternStripObs_two_iff_one_oddBlackClock`). Compare the driven-west cover bound in
     `Rule30OddBlackMetallicCapacity.odd_black_metallic_trace_cover_and_bound` and the automaton
     counts in `Rule30PeriodicClockFork.words_multiPulse_exact_and_metallic`: here the same
     metallic count is attained exactly by `EasternStripObs 2` for all `m` and by
     `EasternStripObs 1` at `m = 0`.

2. Sharp width-`3` obstruction threshold (`a = 1` versus every `a ≥ 2`):
   - At `a = 1`, `oddBlackClock 1 n = altWord n` (`oddBlackClock_one_eq_altWord`), so
     `Rule30SidewaysOrSensitization.easternStripObs_altWord_iff_mem_altFibWords` implies that the
     plateau persists through `K = 3` (`easternStripObs_three_iff_one_oddBlackClock_one`).
   - For every `a ≥ 2`, width `K = 3` breaks the metallic plateau via the reachable post-block mask
     `0x54` after `r₁ = a - 1`: for every `a ≥ 3`, `obsBlock a (a - 1) ++ obsBlock a a` is admitted
     at `K = 2` and excluded at `K = 3` and in `GenuineEasternObs`
     (`not_easternStripObs_three_oddBlackClock_ge_three`); at `a = 2`,
     `obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0` is admitted at `K = 2` and excluded at `K = 3`
     and in `GenuineEasternObs` (`not_easternStripObs_three_oddBlackClock_two`), giving
     `metallic_plateau_broken_at_width_three` for every `a ≥ 2`.

3. Complete constant-size width-`8` and full-line channel collapse (`∀ a ≥ 10, ∀ n ≥ 2`):
   - Defines `lockedPairs a` and `lockedClockObsWords a n`, enumerating without duplicates the
     words whose block zero-run counts are `(r₁, r₂, 2, 2, ..., 2)` with `(r₁, r₂)` ranging over
     `(if a = 10 then [(3, 1)] else [])`, the `a - 3` pairs `(r₁, 2)` (`0 ≤ r₁ ≤ a - 4`), and the
     `11` boundary pairs `(a - 3, 1)`, `(a - 3, 2)`, `(a - 2, 2)`, `(a - 2, 5)`, `(a - 2, 6)`,
     `(a - 1, 1)`, `(a - 1, 2)`, `(a, 0)`, `(a, 1)`, `(a, 2)`, `(a, 3)`. This has length `19` at
     `a = 10` and `a + 8` for `a ≥ 11` (`lockedClockObsWords_nodup`, `lockedClockObsWords_length`).
   - Using `K = 8` (`256`-bit) subset-mask fixed-point and monotone over-approximation checks on a
     38-state `(c = 0, obs = 1)`-closed invariant mask (plus the `r₁ = 3` mask at `a = 10`), proves
     `EasternStripObs 8 (oddBlackClock a n) m → m ∈ lockedClockObsWords a n` for every `a ≥ 10` and
     `n ≥ 2` (`easternStripObs_eight_oddBlackClock_subset_locked`).
   - Using the period-4 left-diagonal recurrence `Rule30Diagonals.D` (`D_zero`, `D_one`, `D_step`;
     compare `Rule30Diagonals.D_periodic`) on diagonals `0 .. 9` for `t ≥ 5` together with
     `Rule30EasternChannelAndEntropy.genuineEasternObs_iff_rh`, constructs an explicit full-line
     right-half realization for every word in `lockedClockObsWords a n`, proving exact coincidence
     `GenuineEasternObs (oddBlackClock a n) m ↔ m ∈ lockedClockObsWords a n`
     (`genuineEasternObs_oddBlackClock_iff`) and all-`K ≥ 8` hierarchy collapse
     `EasternStripObs K (oddBlackClock a n) m ↔ GenuineEasternObs (oddBlackClock a n) m`
     (`easternStripObs_ge_eight_hierarchy_collapse`).
   - Combines Sections 1 and 3 into `oddBlackClock_constant_vs_metallic_separation`: for every
     `a ≥ 10`, `n ≥ 2`, and `1 ≤ K ≤ 2`, every duplicate-free list of genuine full-line
     observations has length at most `if a = 10 then 19 else a + 8`, while `EasternStripObs K`
     admits `metallicCount a n ≥ a ^ n` distinct words.

Finite kernel checks in this module are limited to small width-`1, 2, 3` mask transitions,
`28` fixed-width `K = 8` (`256`-bit) subset-mask transition and inclusion identities (checked via
`decide +kernel`), the `t = 5` base case and step transitions of the 10-diagonal single-seed
left-edge recurrence, the `a = 2, n = 3` membership witness
`obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0 ∈ metallicObsWords 2 3`, `10` finite `≤ 11`-cell
right-half evolution checks, and `2` finite `22`-step right-half simulation checks for
`(3, 1)` and `(3, 2)` at `a = 10` (`decide +kernel`). Whereas `Rule30Readiness` settles
single-black-tick (`r = 1`) runs across six wide runs of white gap `≥ 16` (and `≥ 10` from level
1), here on `(0^a 1)^n` every width-`≥ 8` strip and full-line evolution locks to `r_k = 2` from
block `3` onward for every `a ≥ 10` and `n ≥ 2` with exact total observation count `19` at `a = 10`
and `a + 8` for `a ≥ 11`. At strip width `K = 7` with `a = 11`, computed counts grow with `n`
(`24, 36, 48` words for `n = 2, 3, 4`; not proved in this module). Rule 30 Prize Problems 1 to 3
remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MetallicClockCollapse

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Diagonals (D D_zero D_one D_step)
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (altWord)
open Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity (metallicCount length_flatMap_const)
open Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
open Ruliology.CellularAutomata.Rule30SidewaysOrSensitization
open Ruliology.CellularAutomata.Rule30EasternChannelBarriers

/-! ## Definitions of Periodic Odd-Black Center Clocks and Block Observations -/

/-- One multi-pulse period `0^a 1^(2 * m + 1)` of length `a + (2 * m + 1)`. -/
def multiClockBlock (a m : Nat) : List Bool :=
  List.replicate a false ++ List.replicate (2 * m + 1) true

/-- The `n`-block periodic multi-pulse odd-black center word `(0^a 1^(2 * m + 1))^n` of length
`n * (a + (2 * m + 1))`, matching the length-`n * (a + 2 * m + 1)` prefix of
`Rule30OddBlackMetallicCapacity.oddBlackClock a m` and
`Rule30PeriodicClockFork.repWord n (multiClockBlock a m)`. -/
def multiOddBlackClock (a m n : Nat) : List Bool :=
  (List.replicate n (multiClockBlock a m)).flatten

/-- One period `0^a 1` of length `a + 1` of the odd-black center clock (`multiClockBlock a 0`). -/
def clockBlock (a : Nat) : List Bool := multiClockBlock a 0

/-- The `n`-block periodic odd-black center word `(0^a 1)^n` of length `n * (a + 1)`, equal to
`multiOddBlackClock a 0 n`, to the length-`n * (a + 1)` prefix of
`Rule30OddBlackMetallicCapacity.oddBlackClock a 0`, and to
`Rule30PeriodicClockFork.repWord n (List.replicate a false ++ [true])`. -/
def oddBlackClock (a n : Nat) : List Bool := multiOddBlackClock a 0 n

/-- One monotone observation block `0^r 1^(a + 1 - r)` of length `a + 1` (for `r ≤ a`). -/
def obsBlock (a r : Nat) : List Bool := List.replicate r false ++ List.replicate (a + 1 - r) true

/-- One multi-pulse monotone observation block `0^r 1^(a + 2 * m + 1 - r)` of length
`a + (2 * m + 1)` (for `r ≤ a`), equal to `obsBlock (a + 2 * m) r`. -/
def multiObsBlock (a m r : Nat) : List Bool := obsBlock (a + 2 * m) r

/-- Length of one multi-pulse clock period `multiClockBlock a m`. -/
theorem multiClockBlock_length (a m : Nat) :
    (multiClockBlock a m).length = a + (2 * m + 1) := by simp [multiClockBlock]

/-- At `n = 0`, `multiOddBlackClock a m 0` is empty. -/
theorem multiOddBlackClock_zero (a m : Nat) : multiOddBlackClock a m 0 = [] := rfl

/-- Unrolling lemma for `multiOddBlackClock a m (n + 1)`. -/
theorem multiOddBlackClock_succ (a m n : Nat) :
    multiOddBlackClock a m (n + 1) = multiClockBlock a m ++ multiOddBlackClock a m n := by
  simp [multiOddBlackClock, List.replicate_succ]

/-- Length of `multiOddBlackClock a m n`. -/
theorem multiOddBlackClock_length (a m n : Nat) :
    (multiOddBlackClock a m n).length = n * (a + (2 * m + 1)) := by
  induction n with
  | zero => simp [multiOddBlackClock]
  | succ n ih =>
    rw [multiOddBlackClock_succ, List.length_append, multiClockBlock_length, ih,
      Nat.add_comm, ← Nat.succ_mul]

private theorem clockBlock_length (a : Nat) : (clockBlock a).length = a + 1 :=
  multiClockBlock_length a 0
private theorem oddBlackClock_zero (a : Nat) : oddBlackClock a 0 = [] := rfl
private theorem oddBlackClock_succ (a n : Nat) :
    oddBlackClock a (n + 1) = clockBlock a ++ oddBlackClock a n :=
  multiOddBlackClock_succ a 0 n
private theorem oddBlackClock_length (a n : Nat) : (oddBlackClock a n).length = n * (a + 1) :=
  multiOddBlackClock_length a 0 n

theorem obsBlock_length (a r : Nat) (hr : r ≤ a) : (obsBlock a r).length = a + 1 := by
  simp [obsBlock]; omega

private theorem obsBlock_count_false (a r : Nat) : (obsBlock a r).count false = r := by
  simp [obsBlock, List.count_append, List.count_replicate]

theorem obsBlock_inj {a r₁ r₂ : Nat} (h : obsBlock a r₁ = obsBlock a r₂) : r₁ = r₂ := by
  simpa only [obsBlock_count_false] using congrArg (fun l => l.count false) h

/-- Length of one multi-pulse monotone observation block `multiObsBlock a m r` (for `r ≤ a`). -/
theorem multiObsBlock_length (a m r : Nat) (hr : r ≤ a) :
    (multiObsBlock a m r).length = a + (2 * m + 1) := by
  rw [multiObsBlock, obsBlock_length (a + 2 * m) r (by omega)]; omega

private theorem multiObsBlock_inj {a m r₁ r₂ : Nat}
    (h : multiObsBlock a m r₁ = multiObsBlock a m r₂) : r₁ = r₂ :=
  obsBlock_inj h

/-- At `a = 1`, `oddBlackClock 1 n` coincides identically with `Rule30ZeroBoundaryBarriers.altWord n`. -/
theorem oddBlackClock_one_eq_altWord (n : Nat) : oddBlackClock 1 n = altWord n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [oddBlackClock_succ, ih]; rfl

/-! ## Subset-Mask Iteration, Monotonicity, and Block Transitions on `clockBlock a` -/

/-- Iterate `Rule30EasternChannelBarriers.stepMask` `n` times under constant `(cBit, obsBit)`. -/
def iterTick (K : Nat) (cBit obsBit : Bool) : Nat → Nat → Nat
  | 0, mask => mask
  | n + 1, mask => iterTick K cBit obsBit n (stepMask K mask cBit obsBit)

theorem stepMask_zero {K : Nat} (hK : 1 ≤ K) (cBit obsBit : Bool) :
    stepMask K 0 cBit obsBit = 0 := by
  apply Nat.eq_of_testBit_eq; intro y
  cases h : (stepMask K 0 cBit obsBit).testBit y
  · simp
  · obtain ⟨_, _, _, hx, _, _⟩ := (stepMask_testBit_iff hK 0 cBit obsBit y).mp h; simp at hx

theorem iterTick_zero {K : Nat} (hK : 1 ≤ K) (cBit obsBit : Bool) :
    ∀ n, iterTick K cBit obsBit n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [iterTick, stepMask_zero hK, iterTick_zero hK cBit obsBit n]

theorem iterTick_add (K : Nat) (cBit obsBit : Bool) (m n mask : Nat) :
    iterTick K cBit obsBit (m + n) mask =
      iterTick K cBit obsBit n (iterTick K cBit obsBit m mask) := by
  induction m generalizing mask with
  | zero => simp [iterTick]
  | succ m ih => rw [Nat.succ_add, iterTick, iterTick, ih]

theorem iterTick_fixed {K M : Nat} {cBit obsBit : Bool}
    (hfix : stepMask K M cBit obsBit = M) :
    ∀ n, iterTick K cBit obsBit n M = M
  | 0 => rfl
  | n + 1 => by simp [iterTick, hfix, iterTick_fixed hfix n]

/-- Bitwise inclusion relation on `Nat` subset masks. -/
def maskSub (m₁ m₂ : Nat) : Prop := ∀ x, m₁.testBit x = true → m₂.testBit x = true

/-- Boolean bitwise inclusion test on `Nat` subset masks. -/
def maskSubBool (m₁ m₂ : Nat) : Bool := (m₁ &&& m₂) == m₁

theorem maskSub_refl (m : Nat) : maskSub m m := fun _ h => h
theorem maskSub_trans {m₁ m₂ m₃ : Nat} (h1 : maskSub m₁ m₂) (h2 : maskSub m₂ m₃) :
    maskSub m₁ m₃ := fun x hx => h2 x (h1 x hx)

theorem maskSub_of_subBool {m₁ m₂ : Nat} (h : maskSubBool m₁ m₂ = true) : maskSub m₁ m₂ := by
  simp only [maskSubBool, beq_iff_eq] at h
  intro x hx
  have h1 : (m₁ &&& m₂).testBit x = true := by rwa [h]
  rw [Nat.testBit_and, Bool.and_eq_true] at h1; exact h1.2

theorem maskSub_zero_eq {m : Nat} (h : maskSub m 0) : m = 0 := by
  apply Nat.eq_of_testBit_eq; intro x
  cases hx : m.testBit x
  · simp
  · have := h x hx; simp at this

theorem stepMask_sub_full {K : Nat} (hK : 1 ≤ K) (mask : Nat) (cBit obsBit : Bool) :
    maskSub (stepMask K mask cBit obsBit) (fullMask K) := by
  intro y hy
  have hylt := ((stepMask_testBit_iff hK mask cBit obsBit y).mp hy).1
  simp only [fullMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq]
  exact hylt

theorem iterTick_sub_full {K : Nat} (hK : 1 ≤ K) (cBit obsBit : Bool) :
    ∀ n, maskSub (iterTick K cBit obsBit n (fullMask K)) (fullMask K)
  | 0 => maskSub_refl _
  | n + 1 => by
    rw [iterTick_add, iterTick, iterTick]
    exact stepMask_sub_full hK _ cBit obsBit

theorem stepMask_mono {K m₁ m₂ : Nat} (hK : 1 ≤ K) (cBit obsBit : Bool) (h : maskSub m₁ m₂) :
    maskSub (stepMask K m₁ cBit obsBit) (stepMask K m₂ cBit obsBit) := by
  intro y hy
  obtain ⟨hylt, x, hxlt, hxm, hobs, he⟩ := (stepMask_testBit_iff hK m₁ cBit obsBit y).mp hy
  exact (stepMask_testBit_iff hK m₂ cBit obsBit y).mpr ⟨hylt, x, hxlt, h x hxm, hobs, he⟩

theorem iterTick_mono {K m₁ m₂ : Nat} (hK : 1 ≤ K) (cBit obsBit : Bool) (n : Nat)
    (h : maskSub m₁ m₂) :
    maskSub (iterTick K cBit obsBit n m₁) (iterTick K cBit obsBit n m₂) := by
  induction n generalizing m₁ m₂ with
  | zero => exact h
  | succ n ih => exact ih (stepMask_mono hK cBit obsBit h)

theorem iterTick_sub_of_closed {K U : Nat} (hK : 1 ≤ K) {cBit obsBit : Bool}
    (hcl : maskSub (stepMask K U cBit obsBit) U) :
    ∀ n, maskSub (iterTick K cBit obsBit n U) U
  | 0 => maskSub_refl U
  | n + 1 => maskSub_trans (iterTick_mono hK cBit obsBit n hcl) (iterTick_sub_of_closed hK hcl n)

theorem runMask_zero {K : Nat} (hK : 1 ≤ K) : ∀ (c m : List Bool), runMask K 0 c m = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, m :: ms => by simp only [runMask, stepMask_zero hK]; exact runMask_zero hK cs ms

theorem runMask_replicate (K init : Nat) (cBit obsBit : Bool) (n : Nat) :
    runMask K init (List.replicate n cBit) (List.replicate n obsBit) =
      iterTick K cBit obsBit n init := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, runMask, iterTick]
    exact ih (stepMask K init cBit obsBit)

private theorem list_eq_take_snoc {α : Type} (l : List α) (n : Nat) (hl : l.length = n + 1) :
    l = l.take n ++ [l[n]'(by omega)] := by
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _
  by_cases hin : i < n
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · have hieq : i = n := by omega
    subst i; rw [List.getElem_append_right (by simp; omega)]; simp [hl]

/-- One-block subset-mask transition across `multiClockBlock a m` and `multiObsBlock a m r`. -/
def stepMultiBlockMask (K mask a m r : Nat) : Nat :=
  iterTick K true true (2 * m + 1) (iterTick K false true (a - r) (iterTick K false false r mask))

private def stepBlockMask (K mask a r : Nat) : Nat :=
  stepMultiBlockMask K mask a 0 r

/-- Running `runMask` across `multiClockBlock a m` and `multiObsBlock a m r` reduces to
`stepMultiBlockMask`. -/
theorem runMask_multiClockBlock_multiObsBlock (K init a m r : Nat) (hr : r ≤ a) :
    runMask K init (multiClockBlock a m) (multiObsBlock a m r) =
      stepMultiBlockMask K init a m r := by
  have hc : multiClockBlock a m =
      List.replicate r false ++ List.replicate (a - r) false ++ List.replicate (2 * m + 1) true := by
    rw [multiClockBlock, List.replicate_append_replicate, show r + (a - r) = a by omega]
  have hw : multiObsBlock a m r =
      List.replicate r false ++ List.replicate (a - r) true ++ List.replicate (2 * m + 1) true := by
    rw [multiObsBlock, obsBlock, List.append_assoc, List.replicate_append_replicate,
      show a - r + (2 * m + 1) = a + 2 * m + 1 - r by omega]
  rw [hc, hw,
    runMask_append K init _ _ _ _ (by simp : (List.replicate r false ++ List.replicate (a - r) false).length =
      (List.replicate r false ++ List.replicate (a - r) true).length),
    runMask_append K init _ _ _ _ (by simp),
    runMask_replicate, runMask_replicate, runMask_replicate]
  rfl

private theorem runMask_clockBlock_obsBlock (K init a r : Nat) (hr : r ≤ a) :
    runMask K init (clockBlock a) (obsBlock a r) = stepBlockMask K init a r :=
  runMask_multiClockBlock_multiObsBlock K init a 0 r hr

theorem stepMask_true_false_zero {K : Nat} (hK : 1 ≤ K) (mask : Nat) :
    stepMask K mask true false = 0 := by
  apply Nat.eq_of_testBit_eq; intro y
  cases h : (stepMask K mask true false).testBit y
  · simp
  · obtain ⟨_, _, _, _, hobs, _⟩ := (stepMask_testBit_iff hK mask true false y).mp h; simp at hobs

private theorem runMask_black_all_true {K : Nat} (hK : 1 ≤ K) :
    ∀ (k init : Nat) (u : List Bool),
      u.length = k → runMask K init (List.replicate k true) u ≠ 0 →
      u = List.replicate k true
  | 0, _, u, hu, _ => List.eq_nil_of_length_eq_zero hu
  | k + 1, _, [], hu, _ => by simp at hu
  | k + 1, init, false :: us, _, hne => by
    simp only [List.replicate_succ, runMask, stepMask_true_false_zero hK] at hne
    exact False.elim (hne (runMask_zero hK _ _))
  | k + 1, init, true :: us, hu, hne => by
    simp only [List.replicate_succ, runMask] at hne
    rw [List.replicate_succ,
      runMask_black_all_true hK k (stepMask K init true true) us (by simpa using hu) hne]

private theorem stepMask_01_00_zero {K : Nat} (hK : 1 ≤ K) (mask : Nat) :
    stepMask K (stepMask K mask false true) false false = 0 := by
  apply Nat.eq_of_testBit_eq; intro y
  cases h : (stepMask K (stepMask K mask false true) false false).testBit y
  · simp
  · obtain ⟨_, x, _, hxmask, hx0, _⟩ := (stepMask_testBit_iff hK _ false false y).mp h
    obtain ⟨_, w, hwlt, _, hw0, hstep⟩ := (stepMask_testBit_iff hK mask false true x).mp hxmask
    simp only [Bool.false_or] at hx0 hw0
    have hbit0 : ∀ eBit : Bool, (stepConfig K w false eBit).testBit 0 = true := fun eBit => by
      have hb := stepConfig_testBit K w false eBit hwlt 0 (by omega)
      simp only [ite_true, hw0, rule, Bool.true_or, Bool.xor_true, Bool.not_false] at hb
      exact hb
    rcases hstep with rfl | rfl
    · rw [hbit0 false] at hx0; cases hx0
    · rw [hbit0 true] at hx0; cases hx0

theorem runMask_white_monotone {K : Nat} (hK : 1 ≤ K) :
    ∀ (n init : Nat) (w : List Bool),
      w.length = n → runMask K init (List.replicate n false) w ≠ 0 →
      ∃ r ≤ n, w = List.replicate r false ++ List.replicate (n - r) true
  | 0, _, w, hlen, _ => ⟨0, Nat.le_refl 0, List.eq_nil_of_length_eq_zero hlen⟩
  | n + 1, _, [], hlen, _ => by simp at hlen
  | n + 1, init, false :: ws, hlen, hne => by
    simp only [List.replicate_succ, runMask] at hne
    obtain ⟨r, hr, rfl⟩ := runMask_white_monotone hK n (stepMask K init false false)
      ws (by simpa using hlen) hne
    exact ⟨r + 1, Nat.succ_le_succ hr, by simp [List.replicate_succ]⟩
  | n + 1, init, true :: ws, hlen, hne => by
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.replicate_succ,
      List.cons.injEq, true_and]
    have hall : ∀ (k mask : Nat) (u : List Bool),
        u.length = k →
        runMask K (stepMask K mask false true) (List.replicate k false) u ≠ 0 →
        u = List.replicate k true := by
      intro k
      induction k with
      | zero => intro _ u hu _; exact List.eq_nil_of_length_eq_zero hu
      | succ k ih =>
        intro mask u hu hne'
        cases u with
        | nil => simp at hu
        | cons b us =>
          cases b
          · simp only [List.replicate_succ, runMask, stepMask_01_00_zero hK] at hne'
            exact False.elim (hne' (runMask_zero hK _ _))
          · simp only [List.replicate_succ, runMask] at hne'
            rw [List.replicate_succ, ih (stepMask K mask false true) us (by simpa using hu) hne']
    simp only [List.replicate_succ, runMask] at hne
    exact hall n init ws (by simpa using hlen) hne

/-- Characterization of non-vanishing `runMask` across one multi-pulse clock block
`multiClockBlock a m`. -/
theorem runMask_multiClockBlock_ne_zero_iff {K : Nat} (hK : 1 ≤ K) (init a m : Nat)
    (blk : List Bool) (hlen : blk.length = a + (2 * m + 1)) :
    runMask K init (multiClockBlock a m) blk ≠ 0 ↔
      ∃ r ≤ a, blk = multiObsBlock a m r ∧ stepMultiBlockMask K init a m r ≠ 0 := by
  constructor
  · intro hne
    have hdecomp : blk = blk.take a ++ blk.drop a := (List.take_append_drop a blk).symm
    have hwlen : (blk.take a).length = a := by simp [hlen]
    have hblen : (blk.drop a).length = 2 * m + 1 := by simp [hlen]
    rw [hdecomp, multiClockBlock,
      runMask_append K init _ _ _ _ (by rw [List.length_replicate, hwlen])] at hne
    have hneW : runMask K init (List.replicate a false) (blk.take a) ≠ 0 := fun hz => by
      rw [hz, runMask_zero hK] at hne; exact hne rfl
    obtain ⟨r, hr, hw_eq⟩ := runMask_white_monotone hK a init (blk.take a) hwlen hneW
    have hb_eq := runMask_black_all_true hK (2 * m + 1) _ (blk.drop a) hblen hne
    have hblk : blk = multiObsBlock a m r := by
      rw [hdecomp, hw_eq, hb_eq, multiObsBlock, obsBlock, List.append_assoc,
        List.replicate_append_replicate, show a - r + (2 * m + 1) = a + 2 * m + 1 - r by omega]
    refine ⟨r, hr, hblk, ?_⟩
    rw [← runMask_multiClockBlock_multiObsBlock K init a m r hr, ← hblk, hdecomp,
      multiClockBlock, runMask_append K init _ _ _ _ (by rw [List.length_replicate, hwlen])]
    exact hne
  · rintro ⟨r, hr, rfl, hne⟩
    rwa [runMask_multiClockBlock_multiObsBlock K init a m r hr]

private theorem runMask_clockBlock_ne_zero_iff {K : Nat} (hK : 1 ≤ K) (init a : Nat)
    (blk : List Bool) (hlen : blk.length = a + 1) :
    runMask K init (clockBlock a) blk ≠ 0 ↔
      ∃ r ≤ a, blk = obsBlock a r ∧ stepBlockMask K init a r ≠ 0 :=
  runMask_multiClockBlock_ne_zero_iff hK init a 0 blk hlen

private theorem stepBlockMask_mono {K m₁ m₂ : Nat} (hK : 1 ≤ K) (a r : Nat) (h : maskSub m₁ m₂) :
    maskSub (stepBlockMask K m₁ a r) (stepBlockMask K m₂ a r) :=
  stepMask_mono hK true true (iterTick_mono hK false true (a - r) (iterTick_mono hK false false r h))

/-! ## Section 1: Universal Width-`2` (`∀ m`) and Width-`1` (`m = 0`) Metallic-Ratio Exactness -/

/-- Recursive block-level enumerator for the metallic-ratio observation language on
`multiOddBlackClock a m n`, indexed by whether `r = 0` is forbidden (`forcedZero = true`). -/
def multiMetallicObsWordsFrom (a m : Nat) : Bool → Nat → List (List Bool)
  | _, 0 => [[]]
  | false, n + 1 =>
      (multiMetallicObsWordsFrom a m false n).map (multiObsBlock a m a ++ ·) ++
        (List.range a).flatMap (fun r =>
          (multiMetallicObsWordsFrom a m true n).map (multiObsBlock a m r ++ ·))
  | true, n + 1 =>
      (multiMetallicObsWordsFrom a m false n).map (multiObsBlock a m a ++ ·) ++
        (List.range (a - 1)).flatMap (fun i =>
          (multiMetallicObsWordsFrom a m true n).map (multiObsBlock a m (i + 1) ++ ·))

/-- Duplicate-free list of length-`n * (a + 2 * m + 1)` masked eastern observations on
`multiOddBlackClock a m n` consisting of `n` monotone blocks `multiObsBlock a m r` (`0 ≤ r ≤ a`)
in which `r = 0` cannot immediately follow a block with `r < a`. -/
def multiMetallicObsWords (a m n : Nat) : List (List Bool) :=
  multiMetallicObsWordsFrom a m false n

/-- Recursive block-level enumerator for `oddBlackClock a n` (`multiMetallicObsWordsFrom a 0`). -/
def metallicObsWordsFrom (a : Nat) : Bool → Nat → List (List Bool) :=
  multiMetallicObsWordsFrom a 0

/-- Explicit duplicate-free list of length-`n * (a + 1)` masked eastern observations on
`oddBlackClock a n` (`multiMetallicObsWords a 0 n`). -/
def metallicObsWords (a n : Nat) : List (List Bool) :=
  multiMetallicObsWords a 0 n

private theorem multiMetallicObsWordsFrom_step_lengths (a m n : Nat) :
    (multiMetallicObsWordsFrom a m false (n + 1)).length =
      (multiMetallicObsWordsFrom a m false n).length +
        a * (multiMetallicObsWordsFrom a m true n).length ∧
    (multiMetallicObsWordsFrom a m true (n + 1)).length =
      (multiMetallicObsWordsFrom a m false n).length +
        (a - 1) * (multiMetallicObsWordsFrom a m true n).length := by
  constructor
  · simp only [multiMetallicObsWordsFrom, List.length_append, List.length_map]
    rw [length_flatMap_const (List.range a) _ (multiMetallicObsWordsFrom a m true n).length
      (fun _ _ => by simp)]
    simp
  · simp only [multiMetallicObsWordsFrom, List.length_append, List.length_map]
    rw [length_flatMap_const (List.range (a - 1)) _ (multiMetallicObsWordsFrom a m true n).length
      (fun _ _ => by simp)]
    simp

/-- Exact cardinality of `multiMetallicObsWords a m n`: equals
`Rule30OddBlackMetallicCapacity.metallicCount a n`, independent of `m`. -/
theorem multiMetallicObsWords_length (a m n : Nat) (ha : 1 ≤ a) :
    (multiMetallicObsWords a m n).length = metallicCount a n := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hrec : ∀ k,
      (multiMetallicObsWordsFrom (a' + 1) m false (k + 2)).length =
        (a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m false (k + 1)).length +
          (multiMetallicObsWordsFrom (a' + 1) m false k).length := by
    intro k
    have h1 := multiMetallicObsWordsFrom_step_lengths (a' + 1) m k
    have h2 := (multiMetallicObsWordsFrom_step_lengths (a' + 1) m (k + 1)).1
    have hsub : a' + 1 - 1 = a' := by omega
    rw [hsub] at h1; rw [h2, h1.2, h1.1]
    have hdist : (a' + 1) * ((multiMetallicObsWordsFrom (a' + 1) m false k).length +
          a' * (multiMetallicObsWordsFrom (a' + 1) m true k).length) =
        (a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m false k).length +
          a' * ((a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m true k).length) := by
      rw [Nat.mul_add]; congr 1
      rw [← Nat.mul_assoc, Nat.mul_comm (a' + 1) a', Nat.mul_assoc]
    have hlin : (a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m false k).length =
        a' * (multiMetallicObsWordsFrom (a' + 1) m false k).length +
          (multiMetallicObsWordsFrom (a' + 1) m false k).length := by rw [Nat.add_mul, Nat.one_mul]
    have hdist2 : (a' + 1) * ((multiMetallicObsWordsFrom (a' + 1) m false k).length +
          (a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m true k).length) =
        ((multiMetallicObsWordsFrom (a' + 1) m false k).length +
          (a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m true k).length) +
        a' * (multiMetallicObsWordsFrom (a' + 1) m false k).length +
        a' * ((a' + 1) * (multiMetallicObsWordsFrom (a' + 1) m true k).length) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    rw [hdist, hdist2]; omega
  have hpair : ∀ k,
      (multiMetallicObsWordsFrom (a' + 1) m false k).length = metallicCount (a' + 1) k ∧
      (multiMetallicObsWordsFrom (a' + 1) m false (k + 1)).length = metallicCount (a' + 1) (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      have h1 := (multiMetallicObsWordsFrom_step_lengths (a' + 1) m 0).1
      simp [multiMetallicObsWordsFrom, metallicCount] at h1 ⊢; omega
    | succ k ih => refine ⟨ih.2, ?_⟩; rw [hrec k, ih.2, ih.1]; rfl
  exact (hpair n).1

/-- Exact cardinality of `metallicObsWords a n`: equals
`Rule30OddBlackMetallicCapacity.metallicCount a n`. -/
theorem metallicObsWords_length (a n : Nat) (ha : 1 ≤ a) :
    (metallicObsWords a n).length = metallicCount a n :=
  multiMetallicObsWords_length a 0 n ha

/-- Exponential lower bound on the metallic-ratio count: `a ^ n ≤ metallicCount a n`. -/
theorem pow_le_metallicCount (a n : Nat) : a ^ n ≤ metallicCount a n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => simp [metallicCount]
    | 1 => simp [metallicCount]
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      simp only [metallicCount]
      rw [Nat.pow_succ, Nat.mul_comm]
      have hmul := Nat.mul_le_mul_left a hk1; omega

/-- Prepending distinct observation blocks `obsBlock a (f i)` to a duplicate-free tail list
preserves `Nodup`. -/
theorem nodup_flatMap_obsBlock (a : Nat) (f : Nat → Nat)
    (hf_inj : ∀ i j, f i = f j → i = j) {xs : List Nat}
    (hf_le : ∀ i, i ∈ xs → f i ≤ a) (hxs : xs.Nodup)
    {tail : List (List Bool)} (htail : tail.Nodup) :
    (xs.flatMap (fun i => tail.map (obsBlock a (f i) ++ ·))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    have ⟨hx_not, hrest⟩ := List.nodup_cons.mp hxs
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_append_prefix _ htail,
      ih (fun i hi => hf_le i (by simp [hi])) hrest, fun u hu v hv huv => ?_⟩
    obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv'
    have hlen : (obsBlock a (f x)).length = (obsBlock a (f y)).length := by
      rw [obsBlock_length a (f x) (hf_le x (by simp)), obsBlock_length a (f y) (hf_le y (by simp [hy]))]
    exact hx_not (hf_inj x y (obsBlock_inj (List.append_inj huv hlen).1) ▸ hy)

private theorem multiMetallicObsWordsFrom_nodup (a m : Nat) :
    ∀ (n : Nat) (b : Bool), (multiMetallicObsWordsFrom a m b n).Nodup
  | 0, _ => by simp [multiMetallicObsWordsFrom]
  | n + 1, false => by
    simp only [multiMetallicObsWordsFrom, List.nodup_append]
    refine ⟨nodup_map_append_prefix _ (multiMetallicObsWordsFrom_nodup a m n false),
      nodup_flatMap_obsBlock (a + 2 * m) (fun i => i) (fun _ _ h => h)
        (fun i hi => by have := List.mem_range.mp hi; omega) List.nodup_range
        (multiMetallicObsWordsFrom_nodup a m n true),
      fun u hu v hv huv => ?_⟩
    obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨r, hr, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv'
    have hrlt : r < a := List.mem_range.mp hr
    have hlen : (multiObsBlock a m a).length = (multiObsBlock a m r).length := by
      rw [multiObsBlock_length a m a (Nat.le_refl a), multiObsBlock_length a m r (by omega)]
    have heq := multiObsBlock_inj (List.append_inj huv hlen).1; omega
  | n + 1, true => by
    simp only [multiMetallicObsWordsFrom, List.nodup_append]
    refine ⟨nodup_map_append_prefix _ (multiMetallicObsWordsFrom_nodup a m n false),
      nodup_flatMap_obsBlock (a + 2 * m) (· + 1) (fun _ _ h => by omega)
        (fun i hi => by have := List.mem_range.mp hi; omega) List.nodup_range
        (multiMetallicObsWordsFrom_nodup a m n true),
      fun u hu v hv huv => ?_⟩
    obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, hi, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv'
    have hilt : i < a - 1 := List.mem_range.mp hi
    have hlen : (multiObsBlock a m a).length = (multiObsBlock a m (i + 1)).length := by
      rw [multiObsBlock_length a m a (Nat.le_refl a), multiObsBlock_length a m (i + 1) (by omega)]
    have heq := multiObsBlock_inj (List.append_inj huv hlen).1; omega

/-- All words in `multiMetallicObsWords a m n` are pairwise distinct. -/
theorem multiMetallicObsWords_nodup (a m n : Nat) : (multiMetallicObsWords a m n).Nodup :=
  multiMetallicObsWordsFrom_nodup a m n false

/-- All words in `metallicObsWords a n` are pairwise distinct for every `a ≥ 1`. -/
theorem metallicObsWords_nodup (a n : Nat) (_ha : 1 ≤ a) : (metallicObsWords a n).Nodup :=
  multiMetallicObsWords_nodup a 0 n

/-! ### Exact Width-`1` and Width-`2` Block Transitions -/

/-- Width-`2` reachable post-block masks (`0xf` unconstrained, `0x5` with `col_1 = false`). -/
def metallicMask2 : Bool → Nat | false => 0xf | true => 0x5

theorem k1_step_3_00 : stepMask 1 3 false false = 3 := by decide
private theorem k1_step_1_00 : stepMask 1 1 false false = 3 := by decide
theorem k1_step_3_01 : stepMask 1 3 false true = 2 := by decide
theorem k1_step_2_01 : stepMask 1 2 false true = 2 := by decide
private theorem k1_step_1_01 : stepMask 1 1 false true = 0 := by decide
theorem k1_step_3_11 : stepMask 1 3 true true = 3 := by decide
theorem k1_step_2_11 : stepMask 1 2 true true = 1 := by decide

theorem k2_step_f_00 : stepMask 2 0xf false false = 0xd := by decide
theorem k2_step_d_00 : stepMask 2 0xd false false = 0xd := by decide
theorem k2_step_5_00 : stepMask 2 0x5 false false = 0xd := by decide
theorem k2_step_f_01 : stepMask 2 0xf false true = 0xa := by decide
theorem k2_step_d_01 : stepMask 2 0xd false true = 0x2 := by decide
theorem k2_step_2_01 : stepMask 2 0x2 false true = 0xa := by decide
theorem k2_step_a_01 : stepMask 2 0xa false true = 0xa := by decide
theorem k2_step_5_01 : stepMask 2 0x5 false true = 0 := by decide
theorem k2_step_d_11 : stepMask 2 0xd true true = 0xf := by decide
theorem k2_step_2_11 : stepMask 2 0x2 true true = 0x5 := by decide
theorem k2_step_a_11 : stepMask 2 0xa true true = 0x5 := by decide
private theorem k2_step_f_11 : stepMask 2 0xf true true = 0xf := by decide
private theorem k2_step_5_11 : stepMask 2 0x5 true true = 0xe := by decide
private theorem k2_step_e_11 : stepMask 2 0xe true true = 0x5 := by decide

private theorem k1_iter00_pos (b : Bool) (r : Nat) (hr : 1 ≤ r) :
    iterTick 1 false false r (fibMask1 b) = 3 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  cases b
  · simp only [fibMask1, iterTick, k1_step_3_00, iterTick_fixed k1_step_3_00]
  · simp only [fibMask1, iterTick, k1_step_1_00, iterTick_fixed k1_step_3_00]

theorem k1_iter01_pos (k : Nat) (hk : 1 ≤ k) :
    iterTick 1 false true k 3 = 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [iterTick, k1_step_3_01, iterTick_fixed k1_step_2_01]

private theorem stepBlockMask_def (K mask a r : Nat) :
    stepBlockMask K mask a r =
      stepMask K (iterTick K false true (a - r) (iterTick K false false r mask)) true true := rfl

private theorem stepBlockMask_one (a : Nat) (ha : 1 ≤ a) (b : Bool) (r : Nat) (hr : r ≤ a) :
    stepBlockMask 1 (fibMask1 b) a r =
      if r = a then fibMask1 false
      else if b && (r == 0) then 0
      else fibMask1 true := by
  rw [stepBlockMask_def]
  by_cases hra : r = a
  · subst hra
    rw [Nat.sub_self, iterTick, k1_iter00_pos b r ha, k1_step_3_11, ite_eq_left rfl]; rfl
  · simp only [hra, ↓reduceIte]
    have har : 1 ≤ a - r := by omega
    by_cases hr0 : r = 0
    · subst hr0
      cases b
      · simp [fibMask1, iterTick, k1_iter01_pos a ha, k1_step_2_11]
      · obtain ⟨k', hk'⟩ : ∃ k', a = k' + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.sub_zero, hk', fibMask1, iterTick, k1_step_1_01,
          iterTick_zero (by decide : 1 ≤ 1), stepMask_zero (by decide : 1 ≤ 1),
          Bool.true_and, beq_self_eq_true, ↓reduceIte]
    · have hbeq : (r == 0) = false := beq_false_of_ne hr0
      simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [k1_iter00_pos b r (by omega), k1_iter01_pos (a - r) har, k1_step_2_11]; rfl

theorem k2_iter00_pos (b : Bool) (r : Nat) (hr : 1 ≤ r) :
    iterTick 2 false false r (metallicMask2 b) = 0xd := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  cases b
  · simp only [metallicMask2, iterTick, k2_step_f_00, iterTick_fixed k2_step_d_00]
  · simp only [metallicMask2, iterTick, k2_step_5_00, iterTick_fixed k2_step_d_00]

theorem k2_iter01_f_pos (k : Nat) (hk : 1 ≤ k) :
    iterTick 2 false true k 0xf = 0xa := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [iterTick, k2_step_f_01, iterTick_fixed k2_step_a_01]

private theorem k2_iter11_even_5 : ∀ m, iterTick 2 true true (2 * m) 0x5 = 0x5
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, iterTick_add]
    simp [iterTick, k2_step_5_11, k2_step_e_11, k2_iter11_even_5 m]

private theorem k2_iter11_odd_d (m : Nat) :
    iterTick 2 true true (2 * m + 1) 0xd = 0xf := by
  rw [show 2 * m + 1 = 1 + 2 * m by omega, iterTick_add]
  simp [iterTick, k2_step_d_11, iterTick_fixed k2_step_f_11]

private theorem k2_iter11_odd_a (m : Nat) :
    iterTick 2 true true (2 * m + 1) 0xa = 0x5 := by
  rw [show 2 * m + 1 = 1 + 2 * m by omega, iterTick_add]
  simp [iterTick, k2_step_a_11, k2_iter11_even_5 m]

private theorem k2_iter11_odd_2 (m : Nat) :
    iterTick 2 true true (2 * m + 1) 0x2 = 0x5 := by
  rw [show 2 * m + 1 = 1 + 2 * m by omega, iterTick_add]
  simp [iterTick, k2_step_2_11, k2_iter11_even_5 m]

private theorem k2_iter01_d_odd (k m : Nat) (hk : 1 ≤ k) :
    iterTick 2 true true (2 * m + 1) (iterTick 2 false true k 0xd) = 0x5 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases k' with
  | zero =>
    rw [show iterTick 2 false true 1 0xd = 0x2 by rw [iterTick, k2_step_d_01, iterTick]]
    exact k2_iter11_odd_2 m
  | succ k'' =>
    rw [show iterTick 2 false true (k'' + 1 + 1) 0xd = 0xa by
      rw [iterTick, k2_step_d_01, iterTick, k2_step_2_01, iterTick_fixed k2_step_a_01]]
    exact k2_iter11_odd_a m

private theorem stepMultiBlockMask_two {a : Nat} (ha : 1 ≤ a) (m : Nat) (b : Bool) (r : Nat)
    (hr : r ≤ a) :
    stepMultiBlockMask 2 (metallicMask2 b) a m r =
      if r = a then metallicMask2 false
      else if b && (r == 0) then 0
      else metallicMask2 true := by
  unfold stepMultiBlockMask
  by_cases hra : r = a
  · subst hra
    rw [Nat.sub_self, iterTick, k2_iter00_pos b r ha, k2_iter11_odd_d m, ite_eq_left rfl]; rfl
  · simp only [hra, ↓reduceIte]
    have har : 1 ≤ a - r := by omega
    by_cases hr0 : r = 0
    · subst hr0
      cases b
      · simp only [Nat.sub_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, metallicMask2]
        rw [iterTick, k2_iter01_f_pos a ha, k2_iter11_odd_a m]
      · obtain ⟨k', hk'⟩ : ∃ k', a = k' + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.sub_zero, hk', Bool.true_and, beq_self_eq_true, ↓reduceIte, metallicMask2]
        rw [show iterTick 2 false false 0 5 = 5 from rfl,
          show iterTick 2 false true (k' + 1) 5 = 0 by
            rw [iterTick, k2_step_5_01, iterTick_zero (by decide : 1 ≤ 2)],
          iterTick_zero (by decide : 1 ≤ 2)]
    · have hbeq : (r == 0) = false := beq_false_of_ne hr0
      simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [k2_iter00_pos b r (by omega), k2_iter01_d_odd (a - r) m har]; rfl

private theorem mem_multiMetallicObsWordsFrom_iff_runMask (K : Nat) (hK : 1 ≤ K)
    (m : Nat) (maskOf : Bool → Nat) (hne : ∀ b, maskOf b ≠ 0) (a : Nat) (ha : 1 ≤ a)
    (hblk : ∀ b r, r ≤ a →
      stepMultiBlockMask K (maskOf b) a m r =
        if r = a then maskOf false else if b && (r == 0) then 0 else maskOf true) :
    ∀ (n : Nat) (b : Bool) (w : List Bool),
      w ∈ multiMetallicObsWordsFrom a m b n ↔
        w.length = n * (a + (2 * m + 1)) ∧
          runMask K (maskOf b) (multiOddBlackClock a m n) w ≠ 0
  | 0, b, w => by
    simp only [multiMetallicObsWordsFrom, List.mem_singleton, Nat.zero_mul,
      multiOddBlackClock_zero, runMask]
    exact ⟨fun h => h ▸ ⟨rfl, hne b⟩, fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | n + 1, b, w => by
    let blkLen := a + (2 * m + 1)
    have hsplit_len : (n + 1) * blkLen = blkLen + n * blkLen := by
      rw [Nat.succ_mul, Nat.add_comm]
    constructor
    · intro hmem
      have hjoin (r : Nat) (hr : r ≤ a) (next : Bool) (t : List Bool)
          (ht : t ∈ multiMetallicObsWordsFrom a m next n)
          (hstep : stepMultiBlockMask K (maskOf b) a m r = maskOf next) :
          (multiObsBlock a m r ++ t).length = (n + 1) * blkLen ∧
          runMask K (maskOf b) (multiOddBlackClock a m (n + 1))
            (multiObsBlock a m r ++ t) ≠ 0 := by
        obtain ⟨htlen, htne⟩ :=
          (mem_multiMetallicObsWordsFrom_iff_runMask K hK m maskOf hne a ha hblk n next t).mp ht
        refine ⟨by rw [List.length_append, multiObsBlock_length a m r hr, htlen, hsplit_len], ?_⟩
        rw [multiOddBlackClock_succ,
          runMask_append K _ _ _ _ _ (by rw [multiClockBlock_length, multiObsBlock_length a m r hr]),
          runMask_multiClockBlock_multiObsBlock K _ a m r hr, hstep]
        exact htne
      cases b
      · simp only [multiMetallicObsWordsFrom, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_range] at hmem
        rcases hmem with ⟨t, ht, rfl⟩ | ⟨r, hr, t, ht, rfl⟩
        · exact hjoin a (Nat.le_refl a) false t ht (by simp [hblk false a (Nat.le_refl a)])
        · exact hjoin r (by omega) true t ht (by simp [hblk false r (by omega), show r ≠ a by omega])
      · simp only [multiMetallicObsWordsFrom, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_range] at hmem
        rcases hmem with ⟨t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩
        · exact hjoin a (Nat.le_refl a) false t ht (by simp [hblk true a (Nat.le_refl a)])
        · exact hjoin (i + 1) (by omega) true t ht
            (by simp [hblk true (i + 1) (by omega), show i + 1 ≠ a by omega])
    · rintro ⟨hlen, hne'⟩
      have hlen' : w.length = blkLen + n * blkLen := hlen.trans hsplit_len
      have hdecomp : w = w.take blkLen ++ w.drop blkLen := (List.take_append_drop blkLen w).symm
      have htake_len : (w.take blkLen).length = blkLen := by simp [hlen']
      have hdrop_len : (w.drop blkLen).length = n * blkLen := by simp [hlen']
      rw [hdecomp, multiOddBlackClock_succ,
        runMask_append K _ _ _ _ _ (by rw [multiClockBlock_length, htake_len])] at hne'
      have hblk_ne : runMask K (maskOf b) (multiClockBlock a m) (w.take blkLen) ≠ 0 :=
        fun hz => by rw [hz, runMask_zero hK] at hne'; exact hne' rfl
      obtain ⟨r, hr, htake_eq, _⟩ :=
        (runMask_multiClockBlock_ne_zero_iff hK (maskOf b) a m (w.take blkLen) htake_len).mp hblk_ne
      rw [htake_eq, runMask_multiClockBlock_multiObsBlock K _ a m r hr, hblk b r hr] at hne'
      rw [hdecomp, htake_eq]
      by_cases hra : r = a
      · subst r
        simp only [ite_true] at hne'
        have ht := (mem_multiMetallicObsWordsFrom_iff_runMask K hK m maskOf hne a ha hblk n false
          (w.drop blkLen)).mpr ⟨hdrop_len, hne'⟩
        cases b <;> exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩)
      · simp only [hra, ↓reduceIte] at hne'
        cases b
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hne'
          have ht := (mem_multiMetallicObsWordsFrom_iff_runMask K hK m maskOf hne a ha hblk n true
            (w.drop blkLen)).mpr ⟨hdrop_len, hne'⟩
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨r, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨_, ht, rfl⟩⟩)
        · by_cases hr0 : r = 0
          · subst hr0; simp only [Bool.true_and, beq_self_eq_true, ↓reduceIte] at hne'
            exact False.elim (hne' (runMask_zero hK _ _))
          · have hbeq : (r == 0) = false := beq_false_of_ne hr0
            simp only [hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hne'
            have ht := (mem_multiMetallicObsWordsFrom_iff_runMask K hK m maskOf hne a ha hblk n true
              (w.drop blkLen)).mpr ⟨hdrop_len, hne'⟩
            refine List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨r - 1, List.mem_range.mpr (by omega), ?_⟩)
            rw [show r - 1 + 1 = r by omega]
            exact List.mem_map.mpr ⟨_, ht, rfl⟩

/-- Universal width-`2` `m`-invariant metallic exactness: for every `a ≥ 1`, every `m : Nat`
(`m = 0` and all `m ≥ 1`), and every `n : Nat`, `EasternStripObs 2 (multiOddBlackClock a m n) w`
holds if and only if `w ∈ multiMetallicObsWords a m n` (cardinality `metallicCount a n`,
bidirectional width-`2` strip exactness alongside the trace cover bound of
`Rule30OddBlackMetallicCapacity.odd_black_metallic_trace_cover_and_bound` and
`Rule30OddBlackMetallicCapacity.odd_black_east_reset`). -/
theorem easternStripObs_two_multiOddBlackClock_iff {a : Nat} (ha : 1 ≤ a) (m n : Nat)
    (w : List Bool) :
    EasternStripObs 2 (multiOddBlackClock a m n) w ↔ w ∈ multiMetallicObsWords a m n := by
  constructor
  · intro hobs
    have hlen : w.length = (multiOddBlackClock a m n).length := hobs.1
    have hne := (easternStripObs_iff_runMask_ne_zero 2 _ w hlen).mp hobs
    rw [multiOddBlackClock_length] at hlen
    exact (mem_multiMetallicObsWordsFrom_iff_runMask 2 (by decide) m metallicMask2
      (by intro b; cases b <;> decide) a ha (stepMultiBlockMask_two ha m) n false w).mpr
      ⟨hlen, hne⟩
  · intro hmem
    obtain ⟨hlen, hne⟩ := (mem_multiMetallicObsWordsFrom_iff_runMask 2 (by decide) m metallicMask2
      (by intro b; cases b <;> decide) a ha (stepMultiBlockMask_two ha m) n false w).mp hmem
    rw [← multiOddBlackClock_length a m n] at hlen
    exact (easternStripObs_iff_runMask_ne_zero 2 _ w hlen).mpr hne

/-- Exact width-`1` and width-`2` characterization across the entire `(a, n)` family (`m = 0`):
for every `a ≥ 1`, `1 ≤ K ≤ 2`, `n : Nat`, and `m`, `EasternStripObs K (oddBlackClock a n) m`
holds if and only if `m ∈ metallicObsWords a n`. -/
theorem easternStripObs_oddBlackClock_one_two_iff {a K : Nat} (ha : 1 ≤ a) (hK1 : 1 ≤ K)
    (hK2 : K ≤ 2) (n : Nat) (m : List Bool) :
    EasternStripObs K (oddBlackClock a n) m ↔ m ∈ metallicObsWords a n := by
  constructor
  · intro hKobs
    have h1obs := easternStripObs_anti hK1 _ m hKobs
    have hlen : m.length = (oddBlackClock a n).length := h1obs.1
    have h1 := (easternStripObs_iff_runMask_ne_zero 1 _ m hlen).mp h1obs
    rw [oddBlackClock_length] at hlen
    exact (mem_multiMetallicObsWordsFrom_iff_runMask 1 (by decide) 0 fibMask1
      (by intro b; cases b <;> decide) a ha (stepBlockMask_one a ha) n false m).mpr ⟨hlen, h1⟩
  · intro hmem
    exact easternStripObs_anti hK2 _ m
      ((easternStripObs_two_multiOddBlackClock_iff ha 0 n m).mpr hmem)

/-- Widening from width `1` to width `2` rejects no words on every `oddBlackClock a n` (`a ≥ 1`). -/
theorem easternStripObs_two_iff_one_oddBlackClock {a : Nat} (ha : 1 ≤ a) (n : Nat)
    (m : List Bool) :
    EasternStripObs 2 (oddBlackClock a n) m ↔ EasternStripObs 1 (oddBlackClock a n) m :=
  (easternStripObs_oddBlackClock_one_two_iff ha (by decide) (by decide) n m).trans
    (easternStripObs_oddBlackClock_one_two_iff ha (by decide) (by decide) n m).symm

/-! ## Section 2: Sharp Width-`3` Obstruction Threshold (`a = 1` vs `a ≥ 2`) -/

/-- At `a = 1`, the metallic plateau persists through width `K = 3` (via
`Rule30SidewaysOrSensitization.easternStripObs_altWord_iff_mem_altFibWords`). -/
theorem easternStripObs_three_iff_one_oddBlackClock_one (n : Nat) (m : List Bool) :
    EasternStripObs 3 (oddBlackClock 1 n) m ↔ EasternStripObs 1 (oddBlackClock 1 n) m := by
  rw [oddBlackClock_one_eq_altWord]
  exact (easternStripObs_altWord_iff_mem_altFibWords (by decide) (by decide) n m).trans
    (easternStripObs_altWord_iff_mem_altFibWords (by decide) (by decide) n m).symm

private theorem k3_step_ff_00 : stepMask 3 0xff false false = 0xd9 := by decide
private theorem k3_step_d9_00 : stepMask 3 0xd9 false false = 0x59 := by decide
private theorem k3_step_59_00 : stepMask 3 0x59 false false = 0x59 := by decide
private theorem k3_d9_01_11 : stepMask 3 (stepMask 3 0xd9 false true) true true = 0x54 := by decide
private theorem k3_59_01_11 : stepMask 3 (stepMask 3 0x59 false true) true true = 0x54 := by decide
private theorem k3_54_00_3 : iterTick 3 false false 3 0x54 = 0 := by decide
private theorem k3_54_blk2_2 : stepBlockMask 3 0x54 2 2 = 0x11 := by decide
private theorem k3_11_01 : stepMask 3 0x11 false true = 0 := by decide

private theorem k3_stepBlock_a_sub_one (a : Nat) (ha : 2 ≤ a) :
    stepBlockMask 3 0xff a (a - 1) = 0x54 := by
  rw [stepBlockMask_def]
  rw [show a - (a - 1) = 1 by omega]
  by_cases ha2 : a = 2
  · subst ha2; simp [iterTick, k3_step_ff_00, k3_d9_01_11]
  · obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 2 := ⟨a - 3, by omega⟩
    rw [hk]
    simp [iterTick, k3_step_ff_00, k3_step_d9_00, iterTick_fixed k3_step_59_00, k3_59_01_11]

/-- Universal width-`3` obstruction for every `a ≥ 3`: the 2-block word
`obsBlock a (a - 1) ++ obsBlock a a` is admitted at `K = 2` and excluded at `K = 3` and in
full-line evolutions. -/
theorem not_easternStripObs_three_oddBlackClock_ge_three {a : Nat} (ha : 3 ≤ a) :
    EasternStripObs 2 (oddBlackClock a 2) (obsBlock a (a - 1) ++ obsBlock a a) ∧
    ¬ EasternStripObs 3 (oddBlackClock a 2) (obsBlock a (a - 1) ++ obsBlock a a) ∧
    ¬ GenuineEasternObs (oddBlackClock a 2) (obsBlock a (a - 1) ++ obsBlock a a) := by
  let w := obsBlock a (a - 1) ++ obsBlock a a
  have h2 : EasternStripObs 2 (oddBlackClock a 2) w := by
    rw [easternStripObs_oddBlackClock_one_two_iff (by omega) (by decide) (by decide) 2 w]
    simp only [metallicObsWords, multiMetallicObsWords, multiMetallicObsWordsFrom,
      List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_singleton]
    right; refine ⟨a - 1, by omega, obsBlock a a, ?_, rfl⟩
    left; exact ⟨[], rfl, by simp [multiObsBlock]⟩
  have h3 : ¬ EasternStripObs 3 (oddBlackClock a 2) w := by
    intro hobs
    have hne := (easternStripObs_iff_runMask_ne_zero 3 _ w hobs.1).mp hobs
    have hclk : oddBlackClock a 2 = clockBlock a ++ clockBlock a := by
      simp [oddBlackClock, multiOddBlackClock, clockBlock, List.replicate_succ]
    rw [hclk, runMask_append 3 _ _ _ _ _ (by rw [clockBlock_length, obsBlock_length a (a - 1) (by omega)]),
      runMask_clockBlock_obsBlock 3 _ a (a - 1) (by omega),
      runMask_clockBlock_obsBlock 3 _ a a (Nat.le_refl a)] at hne
    change stepBlockMask 3 (stepBlockMask 3 0xff a (a - 1)) a a ≠ 0 at hne
    rw [k3_stepBlock_a_sub_one a (by omega)] at hne
    have hzero : stepBlockMask 3 0x54 a a = 0 := by
      rw [stepBlockMask_def, show a = 3 + (a - 3) by omega, iterTick_add, k3_54_00_3,
        iterTick_zero (by decide : 1 ≤ 3), iterTick_zero (by decide : 1 ≤ 3),
        stepMask_zero (by decide : 1 ≤ 3)]
    exact hne hzero
  exact ⟨h2, h3, fun hgen => h3 (easternStripObs_of_genuine 3 _ _ hgen)⟩

/-- Width-`3` obstruction at `a = 2`: the 3-block word
`obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0` is admitted at `K = 2` and excluded at `K = 3` and
in full-line evolutions. -/
theorem not_easternStripObs_three_oddBlackClock_two :
    EasternStripObs 2 (oddBlackClock 2 3) (obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0) ∧
    ¬ EasternStripObs 3 (oddBlackClock 2 3) (obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0) ∧
    ¬ GenuineEasternObs (oddBlackClock 2 3) (obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0) := by
  let w := obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0
  have h2 : EasternStripObs 2 (oddBlackClock 2 3) w := by
    rw [easternStripObs_oddBlackClock_one_two_iff (by decide) (by decide) (by decide) 3 w]
    decide
  have h3 : ¬ EasternStripObs 3 (oddBlackClock 2 3) w := by
    intro hobs
    have hne := (easternStripObs_iff_runMask_ne_zero 3 _ w hobs.1).mp hobs
    have hclk : oddBlackClock 2 3 = clockBlock 2 ++ clockBlock 2 ++ clockBlock 2 := by
      simp [oddBlackClock, multiOddBlackClock, clockBlock, List.replicate_succ, List.append_assoc]
    rw [hclk,
      runMask_append 3 _ _ _ _ _ (by simp [obsBlock, clockBlock, multiClockBlock]),
      runMask_append 3 _ _ _ _ _ (by simp [obsBlock, clockBlock, multiClockBlock]),
      runMask_clockBlock_obsBlock 3 _ 2 1 (by decide),
      runMask_clockBlock_obsBlock 3 _ 2 2 (by decide),
      runMask_clockBlock_obsBlock 3 _ 2 0 (by decide)] at hne
    change stepBlockMask 3 (stepBlockMask 3 (stepBlockMask 3 0xff 2 1) 2 2) 2 0 ≠ 0 at hne
    rw [k3_stepBlock_a_sub_one 2 (by decide), k3_54_blk2_2] at hne
    have hzero : stepBlockMask 3 0x11 2 0 = 0 := by
      rw [stepBlockMask_def]
      simp [iterTick, k3_11_01, stepMask_zero (by decide : 1 ≤ 3)]
    exact hne hzero
  exact ⟨h2, h3, fun hgen => h3 (easternStripObs_of_genuine 3 _ _ hgen)⟩

/-- Width `K = 3` breaks the metallic plateau for every `a ≥ 2` (contrasting with `a = 1`, where
the plateau persists through `K = 3`). -/
theorem metallic_plateau_broken_at_width_three {a : Nat} (ha : 2 ≤ a) :
    ∃ n m,
      EasternStripObs 2 (oddBlackClock a n) m ∧
      ¬ EasternStripObs 3 (oddBlackClock a n) m ∧
      ¬ GenuineEasternObs (oddBlackClock a n) m := by
  by_cases ha2 : a = 2
  · subst ha2
    exact ⟨3, obsBlock 2 1 ++ obsBlock 2 2 ++ obsBlock 2 0,
      not_easternStripObs_three_oddBlackClock_two⟩
  · exact ⟨2, obsBlock a (a - 1) ++ obsBlock a a,
      not_easternStripObs_three_oddBlackClock_ge_three (by omega)⟩

/-! ## Section 3: Complete Constant-Size Width-`8` and Full-Line Collapse (`a ≥ 10, n ≥ 2`) -/

/-- The admissible initial two-block zero-run pairs `(r₁, r₂)` for `a ≥ 10`: includes `(3, 1)`
when `a = 10` (`19` pairs total) and otherwise consists of `a + 8` pairs (`a ≥ 11`). -/
def lockedPairs (a : Nat) : List (Nat × Nat) :=
  (if a = 10 then [(3, 1)] else []) ++
  (List.range (a - 3)).map (fun r₁ => (r₁, 2)) ++
  [(a - 3, 1), (a - 3, 2),
   (a - 2, 2), (a - 2, 5), (a - 2, 6),
   (a - 1, 1), (a - 1, 2),
   (a, 0), (a, 1), (a, 2), (a, 3)]

/-- The `n`-block observation word with first two zero-run counts `(r₁, r₂)` followed by `n - 2`
locked blocks of zero-run count `2`. -/
def lockedWord (a n r₁ r₂ : Nat) : List Bool :=
  obsBlock a r₁ ++ obsBlock a r₂ ++ (List.replicate (n - 2) (obsBlock a 2)).flatten

/-- Explicit list of all locked eastern observation words on `oddBlackClock a n` (`a ≥ 10, n ≥ 2`):
length `19` at `a = 10` and `a + 8` for `a ≥ 11`. -/
def lockedClockObsWords (a n : Nat) : List (List Bool) :=
  (lockedPairs a).map (fun p => lockedWord a n p.1 p.2)

/-- Exact cardinality of `lockedClockObsWords a n` for `a ≥ 10`: `19` at `a = 10` and `a + 8`
for `a ≥ 11`. -/
theorem lockedClockObsWords_length {a : Nat} (ha : 10 ≤ a) (n : Nat) :
    (lockedClockObsWords a n).length = if a = 10 then 19 else a + 8 := by
  by_cases ha10 : a = 10
  · subst ha10; simp [lockedClockObsWords, lockedPairs]
  · simp [lockedClockObsWords, lockedPairs, ha10]; omega

private theorem lockedPairs_bounds {a : Nat} (ha : 10 ≤ a) {p : Nat × Nat}
    (hp : p ∈ lockedPairs a) : p.1 ≤ a ∧ p.2 ≤ a := by
  simp only [lockedPairs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (h10 | ⟨r, hr, rfl⟩) | h
  · by_cases ha10 : a = 10
    · simp only [ha10, ite_true, List.mem_singleton] at h10
      subst h10; exact ⟨by omega, by omega⟩
    · simp [ha10] at h10
  · exact ⟨by omega, by omega⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by omega⟩

private theorem lockedPairs_nodup {a : Nat} (ha : 10 ≤ a) : (lockedPairs a).Nodup := by
  have hbase :
      ((List.range (a - 3)).map (fun r₁ => (r₁, 2)) ++
        [(a - 3, 1), (a - 3, 2),
         (a - 2, 2), (a - 2, 5), (a - 2, 6),
         (a - 1, 1), (a - 1, 2),
         (a, 0), (a, 1), (a, 2), (a, 3)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Rule30Jen.nodup_map_of_inj _ List.nodup_range (fun _ _ _ _ h => (Prod.mk.inj h).1),
      ?_, fun x hx y hy hxy => ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        Prod.mk.injEq, List.nodup_nil, and_true]
      repeat' (first | apply And.intro | (intro h; omega))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hrlt : r < a - 3 := List.mem_range.mp hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hxy
      rcases hy with h | h | h | h | h | h | h | h | h | h | h <;>
        · have := (Prod.mk.inj h).1; omega
  unfold lockedPairs
  rw [List.append_assoc]
  by_cases ha10 : a = 10
  · subst ha10
    simp only [ite_true, List.singleton_append, List.nodup_cons]
    refine ⟨?_, hbase⟩
    decide
  · simp [ha10, hbase]

/-- All words in `lockedClockObsWords a n` are pairwise distinct for every `a ≥ 10`. -/
theorem lockedClockObsWords_nodup {a : Nat} (ha : 10 ≤ a) (n : Nat) :
    (lockedClockObsWords a n).Nodup := by
  apply Rule30Jen.nodup_map_of_inj _ (lockedPairs_nodup ha)
  intro p₁ hp₁ p₂ hp₂ heq
  have hb₁ := lockedPairs_bounds ha hp₁
  have hb₂ := lockedPairs_bounds ha hp₂
  simp only [lockedWord, List.append_assoc] at heq
  have h1 := List.append_inj heq (by rw [obsBlock_length a p₁.1 hb₁.1, obsBlock_length a p₂.1 hb₂.1])
  have h2 := List.append_inj h1.2 (by rw [obsBlock_length a p₁.2 hb₁.2, obsBlock_length a p₂.2 hb₂.2])
  exact Prod.ext (obsBlock_inj h1.1) (obsBlock_inj h2.1)

/-! ### Width-`8` (`256`-bit) Monotone Invariant Mask Closure -/

/-- Width-`8` mask after `4` `(c = 0, obs = 0)` ticks from `fullMask 8`. -/
def maskW4 : Nat :=
  0x848104001001001080900400108000108400041010810000809004000080001
/-- Width-`8` `(c = 0, obs = 0)` fixed-point mask reached after `6` ticks from `fullMask 8`. -/
def maskW6 : Nat :=
  0x840100001001001000100000108000108400001010010000001004000080001
/-- Width-`8` 38-state `(c = 0, obs = 1)`-closed invariant mask. -/
def maskU : Nat :=
  0x2028202820202028202800202020202820282028202000202028002020202028
/-- Width-`8` post-black-tick locked mask `stepMask 8 maskU true true`. -/
def maskP : Nat :=
  0x1010101010101010101000101010101010101010101000101010001010101010
/-- Width-`8` post-block mask after `r₁ = a - 3` (`a ≥ 9`). -/
def maskP3 : Nat :=
  0x4000400100000000400100010000000140004000000000004001000100000
/-- Width-`8` post-block mask after `r₁ = a - 2` (`a ≥ 8`). -/
def maskP2 : Nat :=
  0x100100001000000000010000100000001000000000010000000100001000
/-- Width-`8` post-block mask after `r₁ = a - 1` (`a ≥ 7`). -/
def maskP1 : Nat :=
  0x40000010000000004000001000000000000000100000000040000010
/-- Width-`8` post-block mask after `r₁ = a` (`a ≥ 6`). -/
def maskP0 : Nat :=
  0x1480200002002002100200000204010204800002020020001002008000040102

theorem k8_w4_eq : iterTick 8 false false 4 (fullMask 8) = maskW4 := by decide +kernel
theorem k8_w4_to_w6 : iterTick 8 false false 2 maskW4 = maskW6 := by decide +kernel
theorem k8_w6_fixed : stepMask 8 maskW6 false false = maskW6 := by decide +kernel
theorem k8_U_closed : maskSubBool (stepMask 8 maskU false true) maskU = true := by decide +kernel
theorem k8_P_eq : stepMask 8 maskU true true = maskP := by decide +kernel
theorem k8_P3_eq : stepMask 8 (iterTick 8 false true 3 maskW6) true true = maskP3 := by decide +kernel
theorem k8_P2_eq : stepMask 8 (iterTick 8 false true 2 maskW6) true true = maskP2 := by decide +kernel
theorem k8_P1_eq : stepMask 8 (iterTick 8 false true 1 maskW6) true true = maskP1 := by decide +kernel
theorem k8_P0_eq : stepMask 8 maskW6 true true = maskP0 := by decide +kernel

theorem k8_full_to_U : maskSubBool (iterTick 8 false true 8 (fullMask 8)) maskU = true := by decide +kernel
theorem k8_w4_to_U : maskSubBool (iterTick 8 false true 4 maskW4) maskU = true := by decide +kernel

theorem k8_P_r0_dead : stepMask 8 maskP false true = 0 := by decide +kernel
theorem k8_P_r1_dead : stepMask 8 (iterTick 8 false false 1 maskP) false true = 0 := by decide +kernel
theorem k8_P_r3_dead : iterTick 8 false false 3 maskP = 0 := by decide +kernel

theorem k8_P3_r0_dead : stepMask 8 maskP3 false true = 0 := by decide +kernel
theorem k8_P3_r3_dead : iterTick 8 false false 3 maskP3 = 0 := by decide +kernel

theorem k8_P2_r0_dead : stepMask 8 maskP2 false true = 0 := by decide +kernel
theorem k8_P2_r1_dead : stepMask 8 (iterTick 8 false false 1 maskP2) false true = 0 := by decide +kernel
theorem k8_P2_r3_dead : stepMask 8 (iterTick 8 false false 3 maskP2) false true = 0 := by decide +kernel
theorem k8_P2_r4_dead : stepMask 8 (iterTick 8 false false 4 maskP2) false true = 0 := by decide +kernel
theorem k8_P2_r7_dead : iterTick 8 false false 7 maskP2 = 0 := by decide +kernel

theorem k8_P1_r0_dead : stepMask 8 maskP1 false true = 0 := by decide +kernel
theorem k8_P1_r3_dead : iterTick 8 false false 3 maskP1 = 0 := by decide +kernel

theorem k8_P0_r4_dead : iterTick 8 false false 4 maskP0 = 0 := by decide +kernel

private def mask10R3 : Nat :=
  0x1014100400101014101400100010001410141004001000100014001000100014

private theorem k8_10_r3_eq : stepBlockMask 8 (fullMask 8) 10 3 = mask10R3 := by decide +kernel
private theorem k8_10_r3_r0_dead : stepMask 8 mask10R3 false true = 0 := by decide +kernel
private theorem k8_10_r3_r3_dead : iterTick 8 false false 3 mask10R3 = 0 := by decide +kernel
private theorem k8_P0_r3_to_P :
    maskSubBool (stepBlockMask 8 maskP0 10 3) maskP = true := by decide +kernel

theorem k8_iter00_ge6 (r : Nat) (hr : 6 ≤ r) :
    iterTick 8 false false r (fullMask 8) = maskW6 := by
  rw [show r = (4 + 2) + (r - 6) by omega, iterTick_add, iterTick_add,
    k8_w4_eq, k8_w4_to_w6, iterTick_fixed k8_w6_fixed]

private theorem k8_sub_P_of_sub_U {m a r k : Nat} (hk : k ≤ a - r)
    (hsub : maskSub (iterTick 8 false true k (iterTick 8 false false r m)) maskU) :
    maskSub (stepBlockMask 8 m a r) maskP := by
  rw [stepBlockMask_def, show a - r = k + (a - r - k) by omega, iterTick_add, ← k8_P_eq]
  exact stepMask_mono (by decide : 1 ≤ 8) true true
    (maskSub_trans (iterTick_mono (by decide : 1 ≤ 8) false true (a - r - k) hsub)
      (iterTick_sub_of_closed (by decide : 1 ≤ 8) (maskSub_of_subBool k8_U_closed) (a - r - k)))

private theorem k8_dead_of_step01_zero {m a r : Nat} (har : 1 ≤ a - r)
    (hz : stepMask 8 (iterTick 8 false false r m) false true = 0) :
    stepBlockMask 8 m a r = 0 := by
  rw [stepBlockMask_def, show a - r = 1 + (a - r - 1) by omega, iterTick_add]
  simp [iterTick, hz, iterTick_zero (by decide : 1 ≤ 8), stepMask_zero (by decide : 1 ≤ 8)]

private theorem k8_dead_of_iter00_zero {m a r k : Nat} (hr : k ≤ r)
    (hz : iterTick 8 false false k m = 0) :
    stepBlockMask 8 m a r = 0 := by
  rw [stepBlockMask_def, show r = k + (r - k) by omega, iterTick_add, hz,
    iterTick_zero (by decide : 1 ≤ 8), iterTick_zero (by decide : 1 ≤ 8),
    stepMask_zero (by decide : 1 ≤ 8)]

private theorem k8_block_to_P {M a r : Nat} (hr : r + 8 ≤ a ∨ (4 ≤ r ∧ r + 4 ≤ a))
    (hM : maskSub M (fullMask 8)) :
    maskSub (stepBlockMask 8 M a r) maskP := by
  rcases hr with h8 | ⟨h4, h4a⟩
  · have hle_full : maskSub (iterTick 8 false false r M) (fullMask 8) :=
      maskSub_trans (iterTick_mono (by decide : 1 ≤ 8) false false r hM)
        (iterTick_sub_full (by decide : 1 ≤ 8) false false r)
    exact k8_sub_P_of_sub_U (k := 8) (by omega)
      (maskSub_trans (iterTick_mono (by decide : 1 ≤ 8) false true 8 hle_full)
        (maskSub_of_subBool k8_full_to_U))
  · have hsubW4 : maskSub (iterTick 8 false false r M) maskW4 := by
      rw [show r = (r - 4) + 4 by omega, iterTick_add, ← k8_w4_eq]
      exact iterTick_mono (by decide : 1 ≤ 8) false false 4
        (maskSub_trans (iterTick_mono (by decide : 1 ≤ 8) false false (r - 4) hM)
          (iterTick_sub_full (by decide : 1 ≤ 8) false false (r - 4)))
    exact k8_sub_P_of_sub_U (k := 4) (by omega)
      (maskSub_trans (iterTick_mono (by decide : 1 ≤ 8) false true 4 hsubW4)
        (maskSub_of_subBool k8_w4_to_U))

private theorem k8_from_P {M a r : Nat} (ha : 10 ≤ a) (hM : maskSub M maskP)
    (hne : stepBlockMask 8 M a r ≠ 0) :
    r = 2 ∧ maskSub (stepBlockMask 8 M a r) maskP := by
  have hsub := stepBlockMask_mono (K := 8) (by decide) a r hM
  have hPne : stepBlockMask 8 maskP a r ≠ 0 := fun hz => hne (maskSub_zero_eq (hz ▸ hsub))
  by_cases hr3 : 3 ≤ r
  · exact False.elim (hPne (k8_dead_of_iter00_zero hr3 k8_P_r3_dead))
  · have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact False.elim (hPne (k8_dead_of_step01_zero (by omega) k8_P_r0_dead))
    · exact False.elim (hPne (k8_dead_of_step01_zero (by omega) k8_P_r1_dead))
    · exact ⟨rfl, maskSub_trans hsub
        (k8_block_to_P (Or.inl (by omega))
          (k8_P_eq ▸ stepMask_sub_full (by decide : 1 ≤ 8) maskU true true))⟩

private theorem k8_tail_from_P {a : Nat} (ha : 10 ≤ a) :
    ∀ (k M : Nat) (tail : List Bool),
      maskSub M maskP →
      tail.length = k * (a + 1) →
      runMask 8 M (oddBlackClock a k) tail ≠ 0 →
      tail = (List.replicate k (obsBlock a 2)).flatten
  | 0, _, tail, _, hlen, _ => List.eq_nil_of_length_eq_zero (by simpa using hlen)
  | k + 1, M, tail, hM, hlen, hne => by
    have hdecomp : tail = tail.take (a + 1) ++ tail.drop (a + 1) :=
      (List.take_append_drop (a + 1) tail).symm
    have htake_len : (tail.take (a + 1)).length = a + 1 := by
      simp; rw [Nat.succ_mul] at hlen; omega
    have hdrop_len : (tail.drop (a + 1)).length = k * (a + 1) := by
      simp; rw [Nat.succ_mul] at hlen; omega
    rw [hdecomp, oddBlackClock_succ,
      runMask_append 8 _ _ _ _ _ (by rw [clockBlock_length, htake_len])] at hne
    have hblk_ne : runMask 8 M (clockBlock a) (tail.take (a + 1)) ≠ 0 := fun hz => by
      rw [hz, runMask_zero (by decide : 1 ≤ 8)] at hne; exact hne rfl
    obtain ⟨r, hr, htake_eq, hr_ne⟩ :=
      (runMask_clockBlock_ne_zero_iff (by decide) M a (tail.take (a + 1)) htake_len).mp hblk_ne
    obtain ⟨rfl, hnext⟩ := k8_from_P ha hM hr_ne
    rw [htake_eq, runMask_clockBlock_obsBlock 8 M a 2 hr] at hne
    have htail := k8_tail_from_P ha k (stepBlockMask 8 M a 2) (tail.drop (a + 1))
      hnext hdrop_len hne
    rw [hdecomp, htake_eq, htail]; simp [List.replicate_succ]

private theorem k8_two_blocks_classify {a r₁ r₂ : Nat} (ha : 10 ≤ a) (hr₁ : r₁ ≤ a) (hr₂ : r₂ ≤ a)
    (hne : stepBlockMask 8 (stepBlockMask 8 (fullMask 8) a r₁) a r₂ ≠ 0) :
    (r₁, r₂) ∈ lockedPairs a ∧
      maskSub (stepBlockMask 8 (stepBlockMask 8 (fullMask 8) a r₁) a r₂) maskP := by
  have hstep1_sub : maskSub (stepBlockMask 8 (fullMask 8) a r₁) (fullMask 8) :=
    stepMask_sub_full (by decide : 1 ≤ 8) _ true true
  by_cases hle : r₁ ≤ a - 4
  · by_cases h10_3 : a = 10 ∧ r₁ = 3
    · obtain ⟨rfl, rfl⟩ := h10_3
      rw [k8_10_r3_eq] at hne hstep1_sub ⊢
      by_cases h3 : 3 ≤ r₂
      · exact False.elim (hne (k8_dead_of_iter00_zero h3 k8_10_r3_r3_dead))
      · have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
        rcases hc2 with rfl | rfl | rfl
        · exact False.elim (hne (k8_dead_of_step01_zero (by decide) k8_10_r3_r0_dead))
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by decide)) hstep1_sub⟩
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by decide)) hstep1_sub⟩
    · obtain ⟨rfl, hP⟩ :=
        k8_from_P ha (k8_block_to_P (by omega) (maskSub_refl (fullMask 8))) hne
      have hmem : (r₁, 2) ∈ lockedPairs a := by
        unfold lockedPairs
        rw [List.append_assoc]
        exact List.mem_append_right _
          (List.mem_append_left _ (List.mem_map.mpr ⟨r₁, List.mem_range.mpr (by omega), rfl⟩))
      exact ⟨hmem, hP⟩
  · have hcases : r₁ = a - 3 ∨ r₁ = a - 2 ∨ r₁ = a - 1 ∨ r₁ = a := by omega
    rcases hcases with hr1 | hr1 | hr1 | hr1
    · subst r₁
      have h1 : stepBlockMask 8 (fullMask 8) a (a - 3) = maskP3 := by
        rw [stepBlockMask_def, k8_iter00_ge6 (a - 3) (by omega), show a - (a - 3) = 3 by omega, k8_P3_eq]
      rw [h1] at hne hstep1_sub ⊢
      by_cases h3 : 3 ≤ r₂
      · exact False.elim (hne (k8_dead_of_iter00_zero h3 k8_P3_r3_dead))
      · have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
        rcases hc2 with rfl | rfl | rfl
        · exact False.elim (hne (k8_dead_of_step01_zero (by omega) k8_P3_r0_dead))
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
    · subst r₁
      have h1 : stepBlockMask 8 (fullMask 8) a (a - 2) = maskP2 := by
        rw [stepBlockMask_def, k8_iter00_ge6 (a - 2) (by omega), show a - (a - 2) = 2 by omega, k8_P2_eq]
      rw [h1] at hne hstep1_sub ⊢
      by_cases h7 : 7 ≤ r₂
      · exact False.elim (hne (k8_dead_of_iter00_zero h7 k8_P2_r7_dead))
      · have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 ∨ r₂ = 4 ∨ r₂ = 5 ∨ r₂ = 6 := by omega
        rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hne (k8_dead_of_step01_zero (by omega) k8_P2_r0_dead))
        · exact False.elim (hne (k8_dead_of_step01_zero (by omega) k8_P2_r1_dead))
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
        · exact False.elim (hne (k8_dead_of_step01_zero (by omega) k8_P2_r3_dead))
        · exact False.elim (hne (k8_dead_of_step01_zero (by omega) k8_P2_r4_dead))
        · exact ⟨by simp [lockedPairs], k8_block_to_P (by omega) hstep1_sub⟩
        · exact ⟨by simp [lockedPairs], k8_block_to_P (by omega) hstep1_sub⟩
    · subst r₁
      have h1 : stepBlockMask 8 (fullMask 8) a (a - 1) = maskP1 := by
        rw [stepBlockMask_def, k8_iter00_ge6 (a - 1) (by omega), show a - (a - 1) = 1 by omega, k8_P1_eq]
      rw [h1] at hne hstep1_sub ⊢
      by_cases h3 : 3 ≤ r₂
      · exact False.elim (hne (k8_dead_of_iter00_zero h3 k8_P1_r3_dead))
      · have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
        rcases hc2 with rfl | rfl | rfl
        · exact False.elim (hne (k8_dead_of_step01_zero (by omega) k8_P1_r0_dead))
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
    · subst r₁
      have h1 : stepBlockMask 8 (fullMask 8) a a = maskP0 := by
        rw [stepBlockMask_def, k8_iter00_ge6 a (by omega), Nat.sub_self, iterTick, k8_P0_eq]
      rw [h1] at hne hstep1_sub ⊢
      by_cases h4 : 4 ≤ r₂
      · exact False.elim (hne (k8_dead_of_iter00_zero h4 k8_P0_r4_dead))
      · have hc2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 ∨ r₂ = 3 := by omega
        rcases hc2 with rfl | rfl | rfl | rfl
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
        · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩
        · by_cases ha10 : a = 10
          · subst ha10; exact ⟨by simp [lockedPairs], maskSub_of_subBool k8_P0_r3_to_P⟩
          · exact ⟨by simp [lockedPairs], k8_block_to_P (Or.inl (by omega)) hstep1_sub⟩

/-- Width-`8` constant-size collapse upper bound for every `a ≥ 10` and `n ≥ 2`: every word
admitted by `EasternStripObs 8 (oddBlackClock a n)` belongs to `lockedClockObsWords a n`
(`19` words at `a = 10`, `a + 8` words for `a ≥ 11`). -/
theorem easternStripObs_eight_oddBlackClock_subset_locked {a n : Nat} (ha : 10 ≤ a)
    (hn : 2 ≤ n) (m : List Bool) :
    EasternStripObs 8 (oddBlackClock a n) m → m ∈ lockedClockObsWords a n := by
  intro hobs
  have hlen : m.length = (oddBlackClock a n).length := hobs.1
  have hne := (easternStripObs_iff_runMask_ne_zero 8 _ m hlen).mp hobs
  rw [oddBlackClock_length] at hlen
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hclk : oddBlackClock a (k + 2) = clockBlock a ++ clockBlock a ++ oddBlackClock a k := by
    rw [oddBlackClock_succ, oddBlackClock_succ, List.append_assoc]
  let b₁ := m.take (a + 1)
  let rest := m.drop (a + 1)
  let b₂ := rest.take (a + 1)
  let tail := rest.drop (a + 1)
  have hm_eq : m = b₁ ++ b₂ ++ tail := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hb₁_len : b₁.length = a + 1 := by
    simp [b₁, hlen]; have : 2 * (a + 1) ≤ (k + 2) * (a + 1) := Nat.mul_le_mul_right _ (by omega); omega
  have hrest_len : rest.length = (k + 1) * (a + 1) := by
    simp [rest, hlen]; rw [show k + 2 = (k + 1) + 1 by omega, Nat.succ_mul]; omega
  have hb₂_len : b₂.length = a + 1 := by simp [b₂, hrest_len]; rw [Nat.succ_mul]; omega
  have htail_len : tail.length = k * (a + 1) := by simp [tail, hrest_len]; rw [Nat.succ_mul]; omega
  rw [hm_eq, hclk,
    runMask_append 8 _ _ _ _ _ (by rw [List.length_append, List.length_append, clockBlock_length, hb₁_len, hb₂_len]),
    runMask_append 8 _ _ _ _ _ (by rw [clockBlock_length, hb₁_len])] at hne
  have hne12 : runMask 8 (runMask 8 (fullMask 8) (clockBlock a) b₁) (clockBlock a) b₂ ≠ 0 :=
    fun hz => by rw [hz, runMask_zero (by decide : 1 ≤ 8)] at hne; exact hne rfl
  have hne1 : runMask 8 (fullMask 8) (clockBlock a) b₁ ≠ 0 :=
    fun hz => by rw [hz, runMask_zero (by decide : 1 ≤ 8)] at hne12; exact hne12 rfl
  obtain ⟨r₁, hr₁, hb₁_eq, _⟩ :=
    (runMask_clockBlock_ne_zero_iff (by decide) (fullMask 8) a b₁ hb₁_len).mp hne1
  rw [hb₁_eq, runMask_clockBlock_obsBlock 8 (fullMask 8) a r₁ hr₁] at hne12 hne
  obtain ⟨r₂, hr₂, hb₂_eq, hne2⟩ :=
    (runMask_clockBlock_ne_zero_iff (by decide) (stepBlockMask 8 (fullMask 8) a r₁) a b₂ hb₂_len).mp hne12
  rw [hb₂_eq, runMask_clockBlock_obsBlock 8 _ a r₂ hr₂] at hne
  obtain ⟨hmem_pair, hsubP⟩ := k8_two_blocks_classify ha hr₁ hr₂ hne2
  have htail_eq := k8_tail_from_P ha k _ tail hsubP htail_len hne
  refine List.mem_map.mpr ⟨(r₁, r₂), hmem_pair, ?_⟩
  simp only [lockedWord, Nat.add_sub_cancel]; rw [hm_eq, hb₁_eq, hb₂_eq, htail_eq]

/-! ### Exact Full-Line Realization of All `a + 8` Trajectories via Single-Seed Left Diagonals -/

private def leftDiag10Formula (phase : Nat) : Nat → Bool
  | 0 => true | 1 => true | 2 => false
  | 3 => decide (phase % 2 = 1) | 4 => true
  | 5 => decide (phase % 2 = 1) | 6 => decide (phase % 2 = 1)
  | 7 => false | 8 => decide (phase % 4 < 2) | 9 => true | _ => false

private theorem leftDiag10_step_check :
    ∀ p : Fin 4, ∀ j : Fin 8,
      leftDiag10Formula ((p.1 + 1) % 4) (j.1 + 2) =
        xor (leftDiag10Formula p.1 j.1)
          (leftDiag10Formula p.1 (j.1 + 1) || leftDiag10Formula p.1 (j.1 + 2)) := by decide

private theorem leftDiag10_base5 :
    ∀ d : Fin 10, D d.1 5 = leftDiag10Formula (5 % 4) d.1 := by decide

private theorem leftDiag10_eq {t : Nat} (ht : 5 ≤ t) (d : Nat) (hd : d < 10) :
    D d t = leftDiag10Formula (t % 4) d := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 5 := ⟨t - 5, by omega⟩
  clear ht
  induction m generalizing d with
  | zero => exact leftDiag10_base5 ⟨d, hd⟩
  | succ m ih =>
    rw [show m + 1 + 5 = (m + 5) + 1 by omega]
    match d with
    | 0 => exact D_zero (m + 5 + 1)
    | 1 => exact D_one (m + 5)
    | j + 2 =>
      rw [D_step j (m + 5), ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]
      have hstep := leftDiag10_step_check ⟨(m + 5) % 4, Nat.mod_lt _ (by decide)⟩ ⟨j, by omega⟩
      simpa [show ((m + 5) % 4 + 1) % 4 = (m + 5 + 1) % 4 by omega] using hstep.symm

/-- One finite-cone step of a driven right-half prefix `row` under center bit `c`. -/
def simRhStep (c : Bool) (row : List Bool) : List Bool :=
  (List.range (row.length - 1)).map fun j =>
    rule (if j = 0 then c else row.getD (j - 1) false) (row.getD j false) (row.getD (j + 1) false)

private def simRhCol1 (row : List Bool) : List Bool → List Bool
  | [] => []
  | c :: cs => row.getD 0 false :: simRhCol1 (simRhStep c row) cs

theorem rh_eq_simRhStep (R : Int → Bool) (cFun : Nat → Bool) (t0 : Nat)
    (row : List Bool)
    (hagree : ∀ j, j < row.length → rh R cFun t0 ((j + 1 : Nat) : Int) = row.getD j false) :
    ∀ j, j < (simRhStep (cFun t0) row).length →
      rh R cFun (t0 + 1) ((j + 1 : Nat) : Int) = (simRhStep (cFun t0) row).getD j false := by
  intro j hj
  have hj' : j < row.length - 1 := by simpa [simRhStep] using hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  simp only [simRhStep, List.getElem_map, List.getElem_range]
  show rule (if ((j + 1 : Nat) : Int) = 1 then cFun t0 else rh R cFun t0 (((j + 1 : Nat) : Int) - 1))
      (rh R cFun t0 ((j + 1 : Nat) : Int))
      (rh R cFun t0 (((j + 1 : Nat) : Int) + 1)) = _
  have hM := hagree j (by omega)
  have hR : rh R cFun t0 (((j + 1 : Nat) : Int) + 1) = row.getD (j + 1) false := by
    simpa [show ((j + 1 : Nat) : Int) + 1 = ((j + 1 + 1 : Nat) : Int) by omega] using
      hagree (j + 1) (by omega)
  have hL : (if ((j + 1 : Nat) : Int) = 1 then cFun t0 else rh R cFun t0 (((j + 1 : Nat) : Int) - 1)) =
      if j = 0 then cFun t0 else row.getD (j - 1) false := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hne : ((j + 1 : Nat) : Int) ≠ 1 := by omega
      simp only [hne, hj0, ↓reduceIte]
      have h1 := hagree (j - 1) (by omega)
      rwa [show ((j - 1 + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) - 1 by omega] at h1
  rw [hL, hM, hR]

private theorem rh_col1_eq_simRhCol1 (R : Int → Bool) (cFun : Nat → Bool) :
    ∀ (cs : List Bool) (t0 : Nat) (row : List Bool),
      cs.length ≤ row.length →
      (∀ s, s < cs.length → cFun (t0 + s) = cs.getD s false) →
      (∀ j, j < row.length → rh R cFun t0 ((j + 1 : Nat) : Int) = row.getD j false) →
      ∀ s (_hs : s < cs.length),
        rh R cFun (t0 + s) 1 = (simRhCol1 row cs).getD s false
  | [], _, _, _, _, _, _, _hs => by simp at _hs
  | c :: cs, t0, row, hlen, hc, hagree, s, _hs => by
    cases s with
    | zero => simpa [simRhCol1] using hagree 0 (by simp at hlen; omega)
    | succ s =>
      have hc0 : cFun t0 = c := by simpa using hc 0 (by simp)
      have hnext_len : cs.length ≤ (simRhStep c row).length := by
        rw [simRhStep, List.length_map, List.length_range]; simp at hlen; omega
      have ih := rh_col1_eq_simRhCol1 R cFun cs (t0 + 1) (simRhStep c row) hnext_len
        (fun i hi => by
          have := hc (i + 1) (by simp; omega)
          simpa [show t0 + (i + 1) = t0 + 1 + i by omega, List.getD_eq_getElem?_getD] using this)
        (fun j hj => by rw [← hc0] at hj ⊢; exact rh_eq_simRhStep R cFun t0 row hagree j hj)
        s (by simp at _hs; omega)
      simpa [simRhCol1, show t0 + (s + 1) = t0 + 1 + s by omega,
        List.getD_eq_getElem?_getD] using ih

/-- An empty driven right half stays white at every site `p ≥ 1` up to time `t` whenever the
center column `cFun` is white on `0 .. t - 1`. -/
theorem rh_empty_before_black {cFun : Nat → Bool} :
    ∀ (t : Nat) (p : Int), 1 ≤ p → (∀ s < t, cFun s = false) →
      rh (fun _ => false) cFun t p = false
  | 0, _, _, _ => rfl
  | t + 1, p, hp, hc => by
    show rule (if p = 1 then cFun t else rh (fun _ => false) cFun t (p - 1))
        (rh (fun _ => false) cFun t p) (rh (fun _ => false) cFun t (p + 1)) = false
    rw [rh_empty_before_black t p hp (fun s hs => hc s (by omega)),
      rh_empty_before_black t (p + 1) (by omega) (fun s hs => hc s (by omega))]
    by_cases hp1 : p = 1
    · rw [ite_eq_left hp1, hc t (Nat.lt_succ_self t)]; rfl
    · rw [ite_eq_right hp1, rh_empty_before_black t (p - 1) (by omega) (fun s hs => hc s (by omega))]; rfl

private def shiftedCellSeed (p0 k : Nat) (q : Int) : Bool :=
  cell k (q - ((p0 + k : Nat) : Int))

private theorem rh_shiftedCellSeed_eq {p0 k : Nat} {cFun : Nat → Bool} :
    ∀ (t : Nat) (p : Int), 1 ≤ p → t < p0 → (∀ s < t, cFun s = false) →
      rh (shiftedCellSeed p0 k) cFun t p = cell (t + k) (p - ((p0 + k : Nat) : Int))
  | 0, p, _, _, _ => by simp [rh, shiftedCellSeed]
  | t + 1, p, hp, htp, hc => by
    rw [show t + 1 + k = (t + k) + 1 by omega]
    show rule (if p = 1 then cFun t else rh (shiftedCellSeed p0 k) cFun t (p - 1))
        (rh (shiftedCellSeed p0 k) cFun t p)
        (rh (shiftedCellSeed p0 k) cFun t (p + 1)) =
      rule (cell (t + k) (p - ((p0 + k : Nat) : Int) - 1))
        (cell (t + k) (p - ((p0 + k : Nat) : Int)))
        (cell (t + k) (p - ((p0 + k : Nat) : Int) + 1))
    rw [rh_shiftedCellSeed_eq t p hp (by omega) (fun s hs => hc s (by omega)),
      rh_shiftedCellSeed_eq t (p + 1) (by omega) (by omega) (fun s hs => hc s (by omega)),
      show p + 1 - ((p0 + k : Nat) : Int) = p - ((p0 + k : Nat) : Int) + 1 by omega]
    by_cases hp1 : p = 1
    · subst hp1
      have hL0 : cell (t + k) (1 - ((p0 + k : Nat) : Int) - 1) = false :=
        cell_eq_false_of_lt (t + k) _ (by omega)
      rw [ite_eq_left rfl, hc t (Nat.lt_succ_self t), hL0]
    · rw [ite_eq_right hp1,
        rh_shiftedCellSeed_eq t (p - 1) (by omega) (by omega) (fun s hs => hc s (by omega)),
        show p - 1 - ((p0 + k : Nat) : Int) = p - ((p0 + k : Nat) : Int) - 1 by omega]

private theorem oddBlackClock_getD (a n t : Nat) (ht : t < n * (a + 1)) :
    (oddBlackClock a n).getD t false = decide (t % (a + 1) = a) := by
  induction n generalizing t with
  | zero => simp at ht
  | succ n ih =>
    rw [oddBlackClock_succ]
    by_cases hlt : t < a + 1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [clockBlock_length]; exact hlt),
        Nat.mod_eq_of_lt hlt]
      by_cases hta : t < a
      · rw [clockBlock, multiClockBlock, List.getElem?_append_left (by simp; exact hta),
          List.getElem?_replicate, ite_eq_left hta, Option.getD_some]
        simp [show t ≠ a by omega]
      · have hteq : t = a := by omega
        subst hteq; simp [clockBlock, multiClockBlock]
    · have hge : (clockBlock a).length ≤ t := by rw [clockBlock_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, clockBlock_length]
      have hmod : (t - (a + 1)) % (a + 1) = t % (a + 1) := by
        have h1 : t = (t - (a + 1)) + (a + 1) := by omega
        conv => rhs; rw [h1, Nat.add_mod_right]
      rw [← List.getD_eq_getElem?_getD, ih (t - (a + 1)) (by rw [Nat.succ_mul] at ht; omega), hmod]

private theorem rh_shiftedCellSeed_block1_false {a n p0 k : Nat} (hn : 2 ≤ n)
    (t : Nat) (ht : t < a) (htp : t + 1 < p0) :
    rh (shiftedCellSeed p0 k) (fun s => (oddBlackClock a n).getD s false) t 1 = false := by
  rw [rh_shiftedCellSeed_eq t 1 (by decide) (by omega) (fun s hs => by
    rw [oddBlackClock_getD a n s (by have := Nat.mul_le_mul_right (a + 1) hn; omega),
      Nat.mod_eq_of_lt (by omega)]; simp [show s ≠ a by omega])]
  exact cell_eq_false_of_lt (t + k) _ (by omega)

private theorem rh_shiftedCellSeed_hit_true {a n p0 k : Nat} (hn : 2 ≤ n) (hp0 : 1 ≤ p0)
    (hp0a : p0 ≤ a) :
    rh (shiftedCellSeed p0 k) (fun s => (oddBlackClock a n).getD s false) (p0 - 1) 1 = true := by
  rw [rh_shiftedCellSeed_eq (p0 - 1) 1 (by decide) (by omega) (fun s hs => by
    rw [oddBlackClock_getD a n s (by have := Nat.mul_le_mul_right (a + 1) hn; omega),
      Nat.mod_eq_of_lt (by omega)]; simp [show s ≠ a by omega])]
  rw [show (1 : Int) - ((p0 + k : Nat) : Int) = (0 : Int) - ((p0 - 1 + k : Nat) : Int) by omega]
  exact D_zero (p0 - 1 + k)

private def leftRow10 (phase : Nat) : List Bool := (List.range 10).map (leftDiag10Formula phase)

private def simSpecCheck (d pad phase r₂ : Nat) : Bool :=
  let initRow := List.replicate pad false ++ leftRow10 phase
  let cSeq := List.replicate d false ++ [true] ++ List.replicate (r₂ + 1) false
  let out := simRhCol1 initRow cSeq
  (out.take d == List.replicate d true) &&
  (out.drop (d + 1) == List.replicate r₂ false ++ [true])

private theorem simSpec_all_pass :
    simSpecCheck 3 0 0 2 = true ∧ simSpecCheck 3 0 1 1 = true ∧
    simSpecCheck 2 0 0 2 = true ∧ simSpecCheck 2 0 1 5 = true ∧ simSpecCheck 2 0 3 6 = true ∧
    simSpecCheck 1 0 0 2 = true ∧ simSpecCheck 1 0 1 1 = true ∧
    simSpecCheck 0 0 0 2 = true ∧ simSpecCheck 0 0 1 3 = true ∧ simSpecCheck 0 1 0 1 = true := by
  decide

private theorem obsBlock_getD_lt {a r i : Nat} (hi : i < r) :
    (obsBlock a r).getD i false = false := by
  rw [obsBlock, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_replicate]; exact hi),
    List.getElem?_replicate, ite_eq_left hi]; rfl

private theorem obsBlock_getD_ge {a r i : Nat} (hri : r ≤ i) (hi : i < a + 1) :
    (obsBlock a r).getD i false = true := by
  rw [obsBlock, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_replicate]; exact hri),
    List.length_replicate, List.getElem?_replicate, ite_eq_left (by omega)]; rfl

private theorem rh_extract_locked_pair {a n : Nat} (ha : 10 ≤ a) (hn : 2 ≤ n) (R : Int → Bool) :
    ∃ q₁ q₂, (q₁, q₂) ∈ lockedPairs a ∧
      GenuineEasternObs (oddBlackClock a n) (lockedWord a n q₁ q₂) ∧
      (∀ i < a + 1,
        ((oddBlackClock a n).getD i false ||
          rh R (fun s => (oddBlackClock a n).getD s false) i 1) = (obsBlock a q₁).getD i false) ∧
      (∀ i < a + 1,
        ((oddBlackClock a n).getD (a + 1 + i) false ||
          rh R (fun s => (oddBlackClock a n).getD s false) (a + 1 + i) 1) =
        (obsBlock a q₂).getD i false) := by
  let c := oddBlackClock a n
  let cFun : Nat → Bool := fun t => c.getD t false
  let m : List Bool := (List.range c.length).map fun i => cFun i || rh R cFun i 1
  have hm_gen : GenuineEasternObs c m := by
    refine (genuineEasternObs_iff_rh c m).mpr ⟨by simp [m], R, fun i hi => ?_⟩
    have hilt : i < c.length := by simpa [m] using hi
    simp [m, cFun]
  have hm_mem : m ∈ lockedClockObsWords a n :=
    easternStripObs_eight_oddBlackClock_subset_locked ha hn m
      (easternStripObs_of_genuine 8 c m hm_gen)
  obtain ⟨⟨q₁, q₂⟩, hq_mem, hmq⟩ := List.mem_map.mp hm_mem
  have hqb := lockedPairs_bounds ha hq_mem
  have hlen_c : c.length = n * (a + 1) := oddBlackClock_length a n
  have h2_le : 2 * (a + 1) ≤ c.length := by rw [hlen_c]; exact Nat.mul_le_mul_right _ hn
  refine ⟨q₁, q₂, hq_mem, hmq ▸ hm_gen, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := congrArg (fun l => l.getD i false) hmq
    have hl : (lockedWord a n q₁ q₂).getD i false = (obsBlock a q₁).getD i false := by
      rw [lockedWord, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [obsBlock_length a q₁ hqb.1]; exact hi),
        ← List.getD_eq_getElem?_getD]
    have hm_i : m.getD i false = (cFun i || rh R cFun i 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [m]; omega)]
      simp [m]
    rw [hm_i, hl] at h1; exact h1.symm
  · have h1 := congrArg (fun l => l.getD (a + 1 + i) false) hmq
    have hlen1 : (obsBlock a q₁).length = a + 1 := obsBlock_length a q₁ hqb.1
    have hlen2 : (obsBlock a q₂).length = a + 1 := obsBlock_length a q₂ hqb.2
    have hl : (lockedWord a n q₁ q₂).getD (a + 1 + i) false = (obsBlock a q₂).getD i false := by
      rw [lockedWord, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen1, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    have hm_i : m.getD (a + 1 + i) false = (cFun (a + 1 + i) || rh R cFun (a + 1 + i) 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [m]; omega)]
      simp [m]
    rw [hm_i, hl] at h1; exact h1.symm

private theorem eq_run_of_block_obs {a n r q : Nat} (hn : 2 ≤ n) (hr : r ≤ a) (hq : q ≤ a)
    {off : Nat} (hoff : off = 0 ∨ off = a + 1) (R : Int → Bool)
    (hobs : ∀ i < a + 1,
      ((oddBlackClock a n).getD (off + i) false ||
        rh R (fun s => (oddBlackClock a n).getD s false) (off + i) 1) = (obsBlock a q).getD i false)
    (hlt : ∀ t < r, rh R (fun s => (oddBlackClock a n).getD s false) (off + t) 1 = false)
    (hge : r < a → rh R (fun s => (oddBlackClock a n).getD s false) (off + r) 1 = true) :
    q = r := by
  have h2_le : 2 * (a + 1) ≤ n * (a + 1) := Nat.mul_le_mul_right _ hn
  by_cases hqr : q < r
  · have ht := hobs q (by omega)
    rw [obsBlock_getD_ge (Nat.le_refl q) (by omega), hlt q hqr, Bool.or_false] at ht
    have hclk : (oddBlackClock a n).getD (off + q) false = false := by
      rw [oddBlackClock_getD a n (off + q) (by omega)]
      rcases hoff with rfl | rfl
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; simp [show q ≠ a by omega]
      · rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp [show q ≠ a by omega]
    rw [hclk] at ht; cases ht
  · by_cases hrq : r < q
    · have ht := hobs r (by omega)
      rw [obsBlock_getD_lt hrq, hge (by omega), Bool.or_true] at ht; cases ht
    · omega

private theorem realize_special_pair {a n d pad phase r₂ : Nat}
    (ha : 10 ≤ a) (hn : 2 ≤ n) (hd : d ≤ 3) (hpad : pad ≤ 1) (hph : phase < 4)
    (hr₂ : r₂ ≤ 6) (hfit : d + r₂ + 2 ≤ pad + 10)
    (hspec : simSpecCheck d pad phase r₂ = true) :
    GenuineEasternObs (oddBlackClock a n) (lockedWord a n (a - d) r₂) := by
  let T0 := a - d
  let p0 := T0 + 1 + pad
  let k := (phase + 4 - T0 % 4) % 4
  let R := shiftedCellSeed p0 k
  let cFun : Nat → Bool := fun s => (oddBlackClock a n).getD s false
  have hT0_ge5 : 5 ≤ T0 + k := by omega
  have hphase : (T0 + k) % 4 = phase := by omega
  let initRow := List.replicate pad false ++ leftRow10 phase
  have hrow_len : initRow.length = pad + 10 := by simp [initRow, leftRow10]
  have hagree : ∀ j, j < initRow.length → rh R cFun T0 ((j + 1 : Nat) : Int) = initRow.getD j false := by
    intro j hj
    rw [rh_shiftedCellSeed_eq T0 ((j + 1 : Nat) : Int) (by omega) (by omega) (fun s hs => by
      show (oddBlackClock a n).getD s false = false
      rw [oddBlackClock_getD a n s (by have := Nat.mul_le_mul_right (a + 1) hn; omega),
        Nat.mod_eq_of_lt (by omega)]; simp [show s ≠ a by omega])]
    by_cases hjp : j < pad
    · have hget : initRow.getD j false = false := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_replicate]; exact hjp),
          List.getElem?_replicate, ite_eq_left hjp]; rfl
      rw [hget]; exact cell_eq_false_of_lt (T0 + k) _ (by omega)
    · have hj10 : j - pad < 10 := by omega
      have hget : initRow.getD j false = leftDiag10Formula phase (j - pad) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.length_replicate,
          List.getElem?_eq_getElem (by simp [leftRow10]; exact hj10)]
        simp [leftRow10]
      rw [hget, ← hphase,
        show ((j + 1 : Nat) : Int) - ((p0 + k : Nat) : Int) =
          ((j - pad : Nat) : Int) - ((T0 + k : Nat) : Int) by omega]
      exact leftDiag10_eq hT0_ge5 (j - pad) hj10
  let cSeq := List.replicate d false ++ [true] ++ List.replicate (r₂ + 1) false
  have hcSeq_len : cSeq.length = d + 1 + (r₂ + 1) := by simp [cSeq]; omega
  have hc_match : ∀ s, s < cSeq.length → cFun (T0 + s) = cSeq.getD s false := by
    intro s hs
    have hlt_len : T0 + s < n * (a + 1) := by have := Nat.mul_le_mul_right (a + 1) hn; omega
    rw [show cFun (T0 + s) = decide ((T0 + s) % (a + 1) = a) from oddBlackClock_getD a n (T0 + s) hlt_len]
    by_cases hsd : s < d
    · rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD]
      have hget : cSeq[s]? = some false := by
        simp only [cSeq, List.append_assoc]
        rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hsd),
          List.getElem?_replicate, ite_eq_left hsd]
      rw [hget, Option.getD_some]; simp [show T0 + s ≠ a by omega]
    · by_cases hseq : s = d
      · subst hseq
        rw [show T0 + s = a by omega, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD]
        have hget : cSeq[s]? = some true := by
          simp only [cSeq, List.append_assoc]
          rw [List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_refl _),
            List.length_replicate, Nat.sub_self]; rfl
        rw [hget, Option.getD_some]; simp
      · rw [show T0 + s = (s - d - 1) + (a + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          List.getD_eq_getElem?_getD]
        have hsr : s - (d + 1) < r₂ + 1 := by omega
        have hget : cSeq[s]? = some false := by
          simp only [cSeq]
          rw [List.getElem?_append_right (by simp; omega), List.length_append,
            List.length_replicate, List.length_singleton, List.getElem?_replicate, ite_eq_left hsr]
        rw [hget, Option.getD_some]; simp [show s - d - 1 ≠ a by omega]
  have hsim := rh_col1_eq_simRhCol1 R cFun cSeq T0 initRow (by omega) hc_match hagree
  simp only [simSpecCheck, Bool.and_eq_true, beq_iff_eq] at hspec
  obtain ⟨htake_eq, hdrop_eq⟩ := hspec
  obtain ⟨q₁, q₂, hq_mem, hq_gen, hobs1, hobs2⟩ := rh_extract_locked_pair ha hn R
  have hqb := lockedPairs_bounds ha hq_mem
  have hq₁ : q₁ = a - d := by
    refine eq_run_of_block_obs hn (by omega) hqb.1 (Or.inl rfl) R (by simpa using hobs1) ?_ ?_
    · intro t ht
      simpa using rh_shiftedCellSeed_block1_false (k := k) hn t (by omega) (by omega)
    · intro hlt
      have hd_pos : 0 < d := by omega
      have h0 := hsim 0 (by omega)
      have hget0 : (simRhCol1 initRow cSeq).getD 0 false = true := by
        have h1 := congrArg (fun l => l[0]?) htake_eq
        rw [List.getElem?_take_of_lt hd_pos, List.getElem?_replicate, ite_eq_left hd_pos] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      rw [Nat.add_zero, hget0] at h0; rw [Nat.zero_add]; exact h0
  have hq₂ : q₂ = r₂ := by
    refine eq_run_of_block_obs hn (by omega) hqb.2 (Or.inr rfl) R hobs2 ?_ ?_
    · intro t ht
      have hs := hsim (d + 1 + t) (by omega)
      have hget : (simRhCol1 initRow cSeq).getD (d + 1 + t) false = false := by
        have h1 := congrArg (fun l => l[t]?) hdrop_eq
        rw [List.getElem?_drop, List.getElem?_append_left (by rw [List.length_replicate]; exact ht),
          List.getElem?_replicate, ite_eq_left ht] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      rw [show T0 + (d + 1 + t) = a + 1 + t by omega, hget] at hs; exact hs
    · intro _
      have hs := hsim (d + 1 + r₂) (by omega)
      have hget : (simRhCol1 initRow cSeq).getD (d + 1 + r₂) false = true := by
        have h1 := congrArg (fun l => l[r₂]?) hdrop_eq
        rw [List.getElem?_drop, List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_refl _),
          List.length_replicate, Nat.sub_self] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      rw [show T0 + (d + 1 + r₂) = a + 1 + r₂ by omega, hget] at hs; exact hs
  rwa [hq₁, hq₂] at hq_gen

private theorem realize_le_sub4 {a n r₁ : Nat} (ha : 10 ≤ a) (hn : 2 ≤ n) (hr₁ : r₁ ≤ a - 4)
    (hne10_3 : ¬ (a = 10 ∧ r₁ = 3)) :
    GenuineEasternObs (oddBlackClock a n) (lockedWord a n r₁ 2) := by
  let R := shiftedCellSeed (r₁ + 1) 0
  obtain ⟨q₁, q₂, hq_mem, hq_gen, hobs1, _⟩ := rh_extract_locked_pair ha hn R
  have hqb := lockedPairs_bounds ha hq_mem
  have hq₁ : q₁ = r₁ := by
    refine eq_run_of_block_obs hn (by omega) hqb.1 (Or.inl rfl) R (by simpa using hobs1) ?_ ?_
    · intro t ht
      simpa using rh_shiftedCellSeed_block1_false (k := 0) hn t (by omega) (by omega)
    · intro _
      simpa [Nat.add_sub_cancel] using
        rh_shiftedCellSeed_hit_true (a := a) (n := n) (p0 := r₁ + 1) (k := 0) hn (by omega) (by omega)
  have hq₂ : q₂ = 2 := by
    subst hq₁
    simp only [lockedPairs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with (h10 | ⟨_, _, h⟩) | h
    · by_cases ha10 : a = 10
      · simp only [ha10, ite_true, List.mem_singleton] at h10
        exact False.elim (hne10_3 ⟨ha10, (Prod.mk.inj h10).1⟩)
      · simp [ha10] at h10
    · exact (Prod.mk.inj h).2.symm
    · rcases h with h | h | h | h | h | h | h | h | h | h | h <;>
        · have := (Prod.mk.inj h).1; omega
  rwa [hq₁, hq₂] at hq_gen

private theorem realize_clock10_3_seed {n r₂ seedMask : Nat} (hn : 2 ≤ n)
    (hsim : List.zipWith (· || ·) (oddBlackClock 10 2)
        (simRhCol1 (decBoolList 22 seedMask) (oddBlackClock 10 2)) =
      obsBlock 10 3 ++ obsBlock 10 r₂) :
    GenuineEasternObs (oddBlackClock 10 n) (lockedWord 10 n 3 r₂) := by
  let c := oddBlackClock 10 n
  let cFun : Nat → Bool := fun t => c.getD t false
  let seed := decBoolList 22 seedMask
  let R : Int → Bool := fun q => if 1 ≤ q then seed.getD (q - 1).toNat false else false
  let m : List Bool := (List.range c.length).map fun i => cFun i || rh R cFun i 1
  have hm_gen : GenuineEasternObs c m := by
    refine (genuineEasternObs_iff_rh c m).mpr ⟨by simp [m], R, fun i hi => ?_⟩
    have hilt : i < c.length := by simpa [m] using hi
    simp [m, cFun]
  have hm_mem : m ∈ lockedClockObsWords 10 n :=
    easternStripObs_eight_oddBlackClock_subset_locked (Nat.le_refl 10) hn m
      (easternStripObs_of_genuine 8 c m hm_gen)
  obtain ⟨⟨q₁, q₂⟩, hq_mem, hmq⟩ := List.mem_map.mp hm_mem
  have hqb := lockedPairs_bounds (Nat.le_refl 10) hq_mem
  have hlen2 : (oddBlackClock 10 2).length = 22 := by decide
  have h2_le : 22 ≤ c.length := by
    rw [oddBlackClock_length]
    exact Nat.mul_le_mul_right 11 hn
  have hcol_len : (simRhCol1 seed (oddBlackClock 10 2)).length = 22 := by
    have haux : ∀ (row cs : List Bool), (simRhCol1 row cs).length = cs.length := by
      intro row cs; induction cs generalizing row with
      | nil => rfl
      | cons _ _ ih => simp [simRhCol1, ih]
    rw [haux, hlen2]
  have hpref : m.take 22 = obsBlock 10 3 ++ obsBlock 10 r₂ := by
    have hsim_eq := rh_col1_eq_simRhCol1 R cFun (oddBlackClock 10 2) 0 seed
      (by rw [decBoolList_length, hlen2]; exact Nat.le_refl 22)
      (fun s hs => by
        rw [hlen2] at hs
        rw [Nat.zero_add]
        change (oddBlackClock 10 n).getD s false = (oddBlackClock 10 2).getD s false
        rw [oddBlackClock_getD 10 n s (by rw [oddBlackClock_length] at h2_le; omega),
          oddBlackClock_getD 10 2 s (by omega)])
      (fun j _ => by
        simp only [rh, R, show (1 : Int) ≤ ((j + 1 : Nat) : Int) by omega, ite_true,
          show (((j + 1 : Nat) : Int) - 1).toNat = j by omega])
    rw [← hsim]
    apply List.ext_getElem (by
      rw [List.length_take, List.length_zipWith, hlen2, hcol_len]
      simp [m, h2_le])
    intro i hi1 hi2
    have hi22 : i < 22 := by simp [m, h2_le] at hi1; omega
    have hcol := hsim_eq i (by omega)
    rw [Nat.zero_add] at hcol
    have hc_i : cFun i = (oddBlackClock 10 2)[i]'(by omega) := by
      change (oddBlackClock 10 n).getD i false = _
      rw [oddBlackClock_getD 10 n i (by rw [oddBlackClock_length] at h2_le; omega)]
      have h2 := oddBlackClock_getD 10 2 i (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h2
      exact h2.symm
    rw [List.getElem_take]
    simp only [m, List.getElem_map, List.getElem_range, List.getElem_zipWith]
    rw [hcol, hc_i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
  have htake_q : (lockedWord 10 n q₁ q₂).take 22 = obsBlock 10 q₁ ++ obsBlock 10 q₂ := by
    unfold lockedWord
    have hlen12 : (obsBlock 10 q₁ ++ obsBlock 10 q₂).length = 22 := by
      rw [List.length_append, obsBlock_length 10 q₁ hqb.1, obsBlock_length 10 q₂ hqb.2]
    rw [List.take_append_of_le_length (by omega), ← hlen12, List.take_length]
  have heq : obsBlock 10 q₁ ++ obsBlock 10 q₂ = obsBlock 10 3 ++ obsBlock 10 r₂ := by
    rw [← htake_q, hmq, hpref]
  have hsplit := List.append_inj heq
    (by rw [obsBlock_length 10 q₁ hqb.1, obsBlock_length 10 3 (by decide)])
  rw [obsBlock_inj hsplit.1, obsBlock_inj hsplit.2] at hmq
  exact hmq ▸ hm_gen

private theorem clock10_3_seeds_pass :
    List.zipWith (· || ·) (oddBlackClock 10 2)
      (simRhCol1 (decBoolList 22 0x48) (oddBlackClock 10 2)) =
      obsBlock 10 3 ++ obsBlock 10 1 ∧
    List.zipWith (· || ·) (oddBlackClock 10 2)
      (simRhCol1 (decBoolList 22 0x8) (oddBlackClock 10 2)) =
      obsBlock 10 3 ++ obsBlock 10 2 := by
  decide +kernel

private theorem realize_empty_pair {a n : Nat} (ha : 10 ≤ a) (hn : 2 ≤ n) :
    GenuineEasternObs (oddBlackClock a n) (lockedWord a n a 0) := by
  let cFun : Nat → Bool := fun s => (oddBlackClock a n).getD s false
  have hc_lt : ∀ s < a, cFun s = false := fun s hs => by
    rw [show cFun s = decide (s % (a + 1) = a) from
        oddBlackClock_getD a n s (by have := Nat.mul_le_mul_right (a + 1) hn; omega),
      Nat.mod_eq_of_lt (by omega)]
    simp [show s ≠ a by omega]
  have hc_a : cFun a = true := by
    rw [show cFun a = decide (a % (a + 1) = a) from
        oddBlackClock_getD a n a (by have := Nat.mul_le_mul_right (a + 1) hn; omega),
      Nat.mod_eq_of_lt (by omega)]
    simp
  obtain ⟨q₁, q₂, hq_mem, hq_gen, hobs1, hobs2⟩ := rh_extract_locked_pair ha hn (fun _ => false)
  have hqb := lockedPairs_bounds ha hq_mem
  have hq₁ : q₁ = a :=
    eq_run_of_block_obs hn (Nat.le_refl a) hqb.1 (Or.inl rfl) (fun _ => false)
      (by simpa using hobs1)
      (fun t ht => by
        rw [Nat.zero_add]
        exact rh_empty_before_black t 1 (by decide) (fun s hs => hc_lt s (by omega)))
      (fun h => by omega)
  have hq₂ : q₂ = 0 := by
    refine eq_run_of_block_obs hn (Nat.zero_le a) hqb.2 (Or.inr rfl) (fun _ => false) hobs2
      (fun _ h => by omega) ?_
    intro _
    simp only [Nat.add_zero]
    show rule (if (1 : Int) = 1 then cFun a else rh (fun _ => false) cFun a 0)
        (rh (fun _ => false) cFun a 1) (rh (fun _ => false) cFun a 2) = true
    rw [ite_eq_left rfl, hc_a,
      rh_empty_before_black a 1 (by decide) hc_lt,
      rh_empty_before_black a 2 (by decide) hc_lt]; rfl
  rwa [hq₁, hq₂] at hq_gen

private theorem genuineEasternObs_oddBlackClock_of_mem_locked {a n : Nat} (ha : 10 ≤ a) (hn : 2 ≤ n)
    (m : List Bool) (hm : m ∈ lockedClockObsWords a n) :
    GenuineEasternObs (oddBlackClock a n) m := by
  obtain ⟨⟨r₁, r₂⟩, hp, rfl⟩ := List.mem_map.mp hm
  dsimp only
  simp only [lockedPairs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (h10 | ⟨r, hr, h⟩) | h
  · by_cases ha10 : a = 10
    · subst ha10
      simp only [ite_true, List.mem_singleton] at h10
      obtain ⟨h1, h2⟩ := Prod.mk.inj h10
      rw [h1, h2]
      exact realize_clock10_3_seed hn clock10_3_seeds_pass.1
    · simp [ha10] at h10
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [← h1, ← h2]
    by_cases h10_3 : a = 10 ∧ r = 3
    · obtain ⟨ha10, hr3⟩ := h10_3; subst ha10; subst hr3
      exact realize_clock10_3_seed hn clock10_3_seeds_pass.2
    · exact realize_le_sub4 ha hn (by omega) h10_3
  · obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := simSpec_all_pass
    rcases h with h | h | h | h | h | h | h | h | h | h | h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s2
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s1
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s3
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s4
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s5
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s7
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s6
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      exact realize_empty_pair ha hn
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      simpa using realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s10
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      simpa using realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s8
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
      simpa using realize_special_pair ha hn (by decide) (by decide) (by decide) (by decide) (by decide) s9

/-- Exact full-line characterization for every `a ≥ 10` and every `n ≥ 2`: the genuine full-line
masked eastern observations on `oddBlackClock a n` are precisely the words
`lockedClockObsWords a n` (`19` words at `a = 10`, `a + 8` words for `a ≥ 11`). -/
theorem genuineEasternObs_oddBlackClock_iff {a n : Nat} (ha : 10 ≤ a) (hn : 2 ≤ n)
    (m : List Bool) :
    GenuineEasternObs (oddBlackClock a n) m ↔ m ∈ lockedClockObsWords a n :=
  ⟨fun h => easternStripObs_eight_oddBlackClock_subset_locked ha hn m
      (easternStripObs_of_genuine 8 _ _ h),
   genuineEasternObs_oddBlackClock_of_mem_locked ha hn m⟩

/-- Complete hierarchy collapse from width `K = 8` onward for every `a ≥ 10` and `n ≥ 2`: the
width-`K` eastern strip observer coincides identically with the exact full-line eastern channel
`GenuineEasternObs`. -/
theorem easternStripObs_ge_eight_hierarchy_collapse {K a n : Nat} (hK : 8 ≤ K)
    (ha : 10 ≤ a) (hn : 2 ≤ n) (m : List Bool) :
    EasternStripObs K (oddBlackClock a n) m ↔ GenuineEasternObs (oddBlackClock a n) m :=
  ⟨fun h => (genuineEasternObs_oddBlackClock_iff ha hn m).mpr
      (easternStripObs_eight_oddBlackClock_subset_locked ha hn m
        (easternStripObs_anti hK _ _ h)),
   easternStripObs_of_genuine K _ _⟩

/-- Constant-versus-exponential separation between full-line (and width-`K ≥ 8`) observations and
width-`K ∈ {1, 2}` strip observations on `oddBlackClock a n`: for every `a ≥ 10`, `n ≥ 2`, and
`1 ≤ K ≤ 2`, every duplicate-free list `L` of genuine full-line observations has length at most
`19` when `a = 10` and `a + 8` when `a ≥ 11`, whereas `EasternStripObs K` admits the
duplicate-free list `metallicObsWords a n` of exact size `metallicCount a n ≥ a ^ n`. -/
theorem oddBlackClock_constant_vs_metallic_separation {a n K : Nat} (ha : 10 ≤ a) (hn : 2 ≤ n)
    (hK1 : 1 ≤ K) (hK2 : K ≤ 2) (L : List (List Bool))
    (hL_nodup : L.Nodup) (hL_gen : ∀ m ∈ L, GenuineEasternObs (oddBlackClock a n) m) :
    L.length ≤ (if a = 10 then 19 else a + 8) ∧
    ∃ S : List (List Bool),
      S.Nodup ∧
      (∀ m ∈ S, EasternStripObs K (oddBlackClock a n) m) ∧
      S.length = metallicCount a n ∧
      a ^ n ≤ S.length := by
  have hL_le : L.length ≤ (if a = 10 then 19 else a + 8) := by
    rw [← lockedClockObsWords_length ha n]
    exact Rule30Jen.length_le_of_subset hL_nodup
      (fun m hm => (genuineEasternObs_oddBlackClock_iff ha hn m).mp (hL_gen m hm))
  exact ⟨hL_le, metallicObsWords a n, metallicObsWords_nodup a n (by omega),
    fun m hm => (easternStripObs_oddBlackClock_one_two_iff (by omega) hK1 hK2 n m).mpr hm,
    metallicObsWords_length a n (by omega),
    by rw [metallicObsWords_length a n (by omega)]; exact pow_le_metallicCount a n⟩

end Ruliology.CellularAutomata.Rule30MetallicClockCollapse
