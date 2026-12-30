module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity
public import Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
public import Ruliology.CellularAutomata.Rule30EasternChannelBarriers
public import Ruliology.CellularAutomata.Rule30MetallicClockCollapse
public import Ruliology.CellularAutomata.Rule30SevenBlackWall

/-!
# Multi-Pulse Product Blowup, Non-Periodic Nine-Black Collapse, and Sharp Width-8 Threshold

This module builds directly on `Rule30MetallicClockCollapse` (which proves the `m`-invariant
width-`2` metallic-ratio theorem on `multiOddBlackClock a m n = (0^a 1^(2 * m + 1))^n` and the
unified `a ≥ 10` width-`8` and full-line collapse on `oddBlackClock a n = (0^a 1)^n`), on
`Rule30EasternChannelAndEntropy` (`zeroRunWords`, `easternStripObs_replicate_false`,
`easternStripObs_append_split`, `rh_single_lt`, `rh_single_col1_ge`), and on the five-cell strip
automaton in `Rule30SevenBlackWall` (which publicly imports `Rule30NineBlackWall`). It establishes
three results:

1. Multi-pulse width-`1` product blowup (`m ≥ 1`) and exponential separation from width `2`:
   - Defines the duplicate-free full product language `productObsWords a m n` of cardinality
     `(a + 1) ^ n` (`productObsWords_nodup`, `productObsWords_length`).
   - Proves `easternStripObs_one_multiOddBlackClock_iff`: for every `a : Nat`, every `m ≥ 1`
     (`2 * m + 1 ≥ 3` black center ticks per block), and every `n : Nat`,
     `EasternStripObs 1 (multiOddBlackClock a m n) w ↔ w ∈ productObsWords a m n` (at width `1`,
     two or more consecutive black ticks reset column `1` to `{false, true}`, erasing inter-block
     memory). Compare `Rule30PeriodicClockFork.words_multiPulse_exact_and_metallic` and
     `Rule30PeriodicClockFork.words_nodup_and_double_black_renewal` (which give the `(a + 1) ^ k`
     automaton count on `multiPulseWord` in `Rule30MaskedForkRate.words`).
   - Combines this with `Rule30MetallicClockCollapse.easternStripObs_two_multiOddBlackClock_iff`
     and submultiplicativity `metallicCount a (u + v) ≤ metallicCount a u * metallicCount a v` to
     prove `multiOddBlackClock_width_one_vs_two_exponential_separation`: for every `a ≥ 1`,
     `m ≥ 1`, and `k : Nat`, every duplicate-free list `L` of `EasternStripObs 2` (and hence
     `GenuineEasternObs`) words on `multiOddBlackClock a m (2 * k)` satisfies
     `L.length * ((a + 1) ^ 2) ^ k ≤ (productObsWords a m (2 * k)).length * (a ^ 2 + a + 1) ^ k`
     with `a ^ 2 + a + 1 < (a + 1) ^ 2`.

2. Non-periodic nine-black eastern collapse for every `K ≥ 5`:
   - Defines `NineBlackRunsAfter a c`: `c` starts with `0^a` (followed by a black cell when
     `a < c.length`), and every black run of `c` that ends within `c` has length at least `9`
     (later white runs are arbitrary and nothing is periodic).
   - Defines the duplicate-free `(a + 1)`-element observation list `nineBlackObsWords a c`
     (`nineBlackObsWords_nodup_and_length`): word `r` (`0 ≤ r ≤ a`) begins with `0^r 1^(a - r)`
     and has `c.getD i false || !c.getD (i - 1) false` for all `a ≤ i < c.length` (matching the
     law of `Rule30NineBlackWall.right_of_evol` after the first nine black ticks, and equal to
     `true` throughout the first nine black ticks).
   - Bridges `Rule30EasternChannelAndEntropy.stripEvol 5` directly to the five-cell mask
     transitions of `Rule30SevenBlackWall` (`u0` to `u8`, `l_white`, `a_white`, `mem_all`, `mem_L`,
     `mem_A`) with zero new mask constants to prove `easternStripObs_nineBlackRuns_tail` and
     `easternStripObs_five_nineBlackRuns_subset` (reusing `easternStripObs_append_split` and
     `easternStripObs_replicate_false` for the `0^a` prefix).
   - Realizes all `a + 1` words on the full line using `Rule30EasternChannelAndEntropy.rh_single_lt`,
     `rh_single_col1_ge`, `Rule30MetallicClockCollapse.rh_empty_before_black`, and
     `Rule30Realization.rh_congr` via `Rule30EasternChannelAndEntropy.genuineEasternObs_iff_rh`,
     establishing `genuineEasternObs_of_nineBlackRuns_iff` and `easternStripObs_of_nineBlackRuns_iff`
     for every `K ≥ 5`.
   - Derives `nineBlackClock_constant_collapse` for every periodic clock `(0^a 1^b)^n` with
     `b ≥ 9` and `n ≥ 1` (odd or even `b`), and `multiOddBlackClock_three_tier_hierarchy` for
     `multiOddBlackClock a m n` (`a ≥ 1`, `m ≥ 4`, `n ≥ 1`, `K ≥ 5`): sizes `(a + 1) ^ n` at
     `K = 1`, `metallicCount a n` at `K = 2`, and constant `a + 1` at `K ≥ 5` and in
     `GenuineEasternObs`.

3. Sharp `a = 9` versus `a ≥ 10` threshold at width `8` on `oddBlackClock a n = (0^a 1)^n`:
   - Proves `easternStripObs_eight_oddBlackClock_nine_exponential_lower`: from `8`-bit strip state
     `124 < 256`, two distinct 5-block deterministic strip self-loops `loop9Word0 ≠ loop9Word1`
     of equal length `50` return to `124` (`decide +kernel`), yielding `2 ^ k` pairwise distinct
     words in `EasternStripObs 8 (oddBlackClock 9 (5 * k))` for every `k : Nat`.
   - Combines this with `Rule30MetallicClockCollapse.easternStripObs_ge_eight_hierarchy_collapse`
     and `genuineEasternObs_oddBlackClock_iff` (which collapse every `a ≥ 10`, `n ≥ 2`, `K ≥ 8` to
     `19` words at `a = 10` and `a + 8` words for `a ≥ 11`) in
     `oddBlackClock_width_eight_threshold_dichotomy`.

Finite kernel checks added in this module are limited to `1` width-`1` mask transition
(`k1_step_1_11`), `2` deterministic `50`-step width-`8` strip self-loop checks together with
`loop9Word0.length = 50`, `loop9Word1.length = 50`, and `loop9Word0 ≠ loop9Word1`
(`decide +kernel`), and small finite side conditions (`(fullMask 8).testBit 124 = true`,
`(oddBlackClock 9 5).length = 50`, `1 ≤ 1`, `1 ≤ 5`, `1 ≤ 8`, `3 ≠ 0`, `124 < 2 ^ 8`, checked
via `decide`). Section 2 reuses the `32`-bit five-cell mask lemmas from `Rule30SevenBlackWall`
with zero new mask constants. Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MultiPulseMetallicCollapse

open Ruliology.CellularAutomata.Rule30Jen (length_le_of_subset)
open Ruliology.CellularAutomata.Rule30Realization (rh rh_congr)
open Ruliology.CellularAutomata.Rule30OddBlackMetallicCapacity
  (metallicCount length_flatMap_const)
open Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy
  (EasternStripObs GenuineEasternObs stripEvol stripEvol_zero_col
   easternStripObs_anti easternStripObs_of_genuine genuineEasternObs_iff_rh
   easternStripObs_append_split easternStripObs_replicate_false zeroRunWords
   rh_single_lt rh_single_col1_ge)
open Ruliology.CellularAutomata.Rule30EasternChannelBarriers
  (stepConfig stepConfig_lt fullMask stepMask runMask runMask_append stepMask_testBit_iff
   easternStripObs_iff_runMask_ne_zero decBoolList decBoolList_length nodup_map_append_prefix)
open Ruliology.CellularAutomata.Rule30MetallicClockCollapse
  (multiClockBlock multiOddBlackClock multiObsBlock oddBlackClock obsBlock
   multiClockBlock_length multiOddBlackClock_zero multiOddBlackClock_succ
   multiOddBlackClock_length multiObsBlock_length
   iterTick iterTick_fixed runMask_zero
   stepMultiBlockMask runMask_multiClockBlock_multiObsBlock runMask_multiClockBlock_ne_zero_iff
   multiMetallicObsWords multiMetallicObsWords_length easternStripObs_two_multiOddBlackClock_iff
   nodup_flatMap_obsBlock
   k1_step_3_00 k1_step_3_11 k1_step_2_11 k1_iter01_pos
   lockedClockObsWords lockedClockObsWords_nodup lockedClockObsWords_length
   genuineEasternObs_oddBlackClock_iff easternStripObs_ge_eight_hierarchy_collapse
   rh_empty_before_black)

/-! ## Section 1: Multi-Pulse `K = 1` Product Blowup (`m ≥ 1`) vs `K = 2` Metallic Invariance -/

/-- Full product language of `n`-fold concatenations of `multiObsBlock a m r` (`0 ≤ r ≤ a`). -/
def productObsWords (a m : Nat) : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (List.range (a + 1)).flatMap (fun r =>
        (productObsWords a m n).map (multiObsBlock a m r ++ ·))

/-- All words in `productObsWords a m n` are pairwise distinct. -/
theorem productObsWords_nodup (a m n : Nat) : (productObsWords a m n).Nodup := by
  induction n with
  | zero => simp [productObsWords]
  | succ n ih =>
    exact nodup_flatMap_obsBlock (a + 2 * m) (fun r => r) (fun _ _ h => h)
      (fun r hr => by have := List.mem_range.mp hr; omega) List.nodup_range ih

/-- Exact cardinality of `productObsWords a m n`: `(a + 1) ^ n`. -/
theorem productObsWords_length (a m n : Nat) : (productObsWords a m n).length = (a + 1) ^ n := by
  induction n with
  | zero => simp [productObsWords]
  | succ n ih =>
    simp only [productObsWords]
    rw [length_flatMap_const (List.range (a + 1)) _ (productObsWords a m n).length (fun _ _ => by simp),
      List.length_range, ih, Nat.pow_succ, Nat.mul_comm]

private theorem k1_step_1_11 : stepMask 1 1 true true = 3 := by decide

private theorem k1_iter11_2_ge2 (k : Nat) (hk : 2 ≤ k) :
    iterTick 1 true true k 2 = 3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  simp only [iterTick, k1_step_2_11, k1_step_1_11, iterTick_fixed k1_step_3_11]

private theorem stepMultiBlockMask_one_ge1 {a m r : Nat} (hm : 1 ≤ m) (hr : r ≤ a) :
    stepMultiBlockMask 1 3 a m r = 3 := by
  unfold stepMultiBlockMask
  rw [iterTick_fixed k1_step_3_00]
  by_cases hra : r = a
  · subst hra; rw [Nat.sub_self, iterTick, iterTick_fixed k1_step_3_11]
  · rw [k1_iter01_pos (a - r) (by omega), k1_iter11_2_ge2 (2 * m + 1) (by omega)]

private theorem mem_productObsWords_iff_runMask {a m : Nat} (hm : 1 ≤ m) :
    ∀ (n : Nat) (w : List Bool),
      w ∈ productObsWords a m n ↔
        w.length = n * (a + (2 * m + 1)) ∧
          runMask 1 3 (multiOddBlackClock a m n) w ≠ 0
  | 0, w => by
    simp only [productObsWords, List.mem_singleton, Nat.zero_mul, multiOddBlackClock_zero, runMask]
    exact ⟨fun h => h ▸ ⟨rfl, by decide⟩, fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | n + 1, w => by
    let blkLen := a + (2 * m + 1)
    have hsplit_len : (n + 1) * blkLen = blkLen + n * blkLen := by
      rw [Nat.succ_mul, Nat.add_comm]
    constructor
    · intro hmem
      simp only [productObsWords, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
      obtain ⟨r, hr, t, ht, rfl⟩ := hmem
      obtain ⟨htlen, htne⟩ := (mem_productObsWords_iff_runMask hm n t).mp ht
      refine ⟨by rw [List.length_append, multiObsBlock_length a m r (by omega), htlen, hsplit_len], ?_⟩
      rw [multiOddBlackClock_succ,
        runMask_append 1 _ _ _ _ _ (by rw [multiClockBlock_length, multiObsBlock_length a m r (by omega)]),
        runMask_multiClockBlock_multiObsBlock 1 _ a m r (by omega),
        stepMultiBlockMask_one_ge1 hm (by omega)]
      exact htne
    · rintro ⟨hlen, hne⟩
      have hlen' : w.length = blkLen + n * blkLen := hlen.trans hsplit_len
      have hdecomp : w = w.take blkLen ++ w.drop blkLen := (List.take_append_drop blkLen w).symm
      have htake_len : (w.take blkLen).length = blkLen := by simp [hlen']
      have hdrop_len : (w.drop blkLen).length = n * blkLen := by simp [hlen']
      rw [hdecomp, multiOddBlackClock_succ,
        runMask_append 1 _ _ _ _ _ (by rw [multiClockBlock_length, htake_len])] at hne
      have hblk_ne : runMask 1 3 (multiClockBlock a m) (w.take blkLen) ≠ 0 := fun hz => by
        rw [hz, runMask_zero (by decide : 1 ≤ 1)] at hne; exact hne rfl
      obtain ⟨r, hr, htake_eq, _⟩ :=
        (runMask_multiClockBlock_ne_zero_iff (by decide) 3 a m (w.take blkLen) htake_len).mp hblk_ne
      rw [htake_eq, runMask_multiClockBlock_multiObsBlock 1 _ a m r hr,
        stepMultiBlockMask_one_ge1 hm hr] at hne
      have ht := (mem_productObsWords_iff_runMask hm n (w.drop blkLen)).mpr ⟨hdrop_len, hne⟩
      rw [hdecomp, htake_eq]
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨_, ht, rfl⟩⟩

/-- Width-`1` product blowup for every multi-pulse clock (`a : Nat`, `m ≥ 1`): across
`2 * m + 1 ≥ 3` black center ticks, width-`1` inter-block memory is erased and
`EasternStripObs 1` admits all `(a + 1) ^ n` product words in `productObsWords a m n`
(bidirectional `EasternStripObs 1` counterpart of the `(a + 1) ^ k` automaton count in
`Rule30PeriodicClockFork.words_multiPulse_exact_and_metallic` and
`Rule30PeriodicClockFork.words_nodup_and_double_black_renewal`). -/
theorem easternStripObs_one_multiOddBlackClock_iff {a m : Nat} (hm : 1 ≤ m)
    (n : Nat) (w : List Bool) :
    EasternStripObs 1 (multiOddBlackClock a m n) w ↔ w ∈ productObsWords a m n := by
  constructor
  · intro hobs
    have hlen : w.length = (multiOddBlackClock a m n).length := hobs.1
    have hne := (easternStripObs_iff_runMask_ne_zero 1 _ w hlen).mp hobs
    rw [multiOddBlackClock_length] at hlen
    exact (mem_productObsWords_iff_runMask hm n w).mpr ⟨hlen, hne⟩
  · intro hmem
    obtain ⟨hlen, hne⟩ := (mem_productObsWords_iff_runMask hm n w).mp hmem
    rw [← multiOddBlackClock_length a m n] at hlen
    exact (easternStripObs_iff_runMask_ne_zero 1 _ w hlen).mpr hne

/-! ### Submultiplicativity of `metallicCount` and Exponential `K = 1` vs `K = 2` Separation -/

private theorem metallicCount_mono {a : Nat} (ha : 1 ≤ a) :
    ∀ n, metallicCount a n ≤ metallicCount a (n + 1)
  | 0 => by simp [metallicCount]
  | 1 => by
    simp only [metallicCount]
    have h1 : 1 * (a + 1) ≤ a * (a + 1) := Nat.mul_le_mul_right _ ha
    omega
  | n + 2 => by
    show a * metallicCount a (n + 1) + metallicCount a n ≤
      a * metallicCount a (n + 2) + metallicCount a (n + 1)
    have h1 : metallicCount a (n + 1) ≤ metallicCount a (n + 2) := metallicCount_mono ha (n + 1)
    have h2 := metallicCount_mono ha n
    have hmul := Nat.mul_le_mul_left a h1
    omega

private theorem metallicCount_succ_le {a : Nat} (ha : 1 ≤ a) :
    ∀ v, metallicCount a (v + 1) ≤ (a + 1) * metallicCount a v
  | 0 => by simp [metallicCount]
  | v + 1 => by
    simp only [metallicCount]
    have hm := metallicCount_mono ha v
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem metallicCount_add_le {a : Nat} (ha : 1 ≤ a) :
    ∀ u v, metallicCount a (u + v) ≤ metallicCount a u * metallicCount a v := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro v
    match u with
    | 0 => simp [metallicCount]
    | 1 =>
      rw [Nat.add_comm]; simpa [metallicCount] using metallicCount_succ_le ha v
    | u' + 2 =>
      rw [show u' + 2 + v = (u' + v) + 2 by omega]
      simp only [metallicCount]
      have h1 := ih (u' + 1) (by omega) v
      have h2 := ih u' (by omega) v
      rw [show u' + 1 + v = (u' + v) + 1 by omega] at h1
      have hm1 := Nat.mul_le_mul_left a h1
      rw [Nat.add_mul, Nat.mul_assoc]; omega

private theorem metallicCount_two_mul_le {a : Nat} (ha : 1 ≤ a) :
    ∀ k, metallicCount a (2 * k) ≤ (a ^ 2 + a + 1) ^ k
  | 0 => by simp [metallicCount]
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, Nat.pow_succ, Nat.mul_comm ((a ^ 2 + a + 1) ^ k)]
    have h2 : metallicCount a 2 = a ^ 2 + a + 1 := by
      simp [metallicCount, Nat.pow_two, Nat.mul_add]
    exact Nat.le_trans (metallicCount_add_le ha 2 (2 * k))
      (by rw [h2]; exact Nat.mul_le_mul_left (a ^ 2 + a + 1) (metallicCount_two_mul_le ha k))

/-- Three-parameter exponential separation between `EasternStripObs 1` and `EasternStripObs 2`
(and hence `GenuineEasternObs`) across all multi-pulse odd-black clocks (`a ≥ 1`, `m ≥ 1`):
on `multiOddBlackClock a m (2 * k)`, every duplicate-free list `L` of width-`2` observations
satisfies `L.length * ((a + 1) ^ 2) ^ k ≤ (productObsWords a m (2 * k)).length * (a ^ 2 + a + 1) ^ k`
with `a ^ 2 + a + 1 < (a + 1) ^ 2`, whereas `productObsWords a m (2 * k)` is duplicate-free and
realized at width `1`. -/
theorem multiOddBlackClock_width_one_vs_two_exponential_separation {a m : Nat} (ha : 1 ≤ a)
    (hm : 1 ≤ m) (k : Nat) (L : List (List Bool))
    (hL_nodup : L.Nodup)
    (hL_two : ∀ w ∈ L, EasternStripObs 2 (multiOddBlackClock a m (2 * k)) w) :
    L.length * ((a + 1) ^ 2) ^ k ≤
      (productObsWords a m (2 * k)).length * (a ^ 2 + a + 1) ^ k ∧
    a ^ 2 + a + 1 < (a + 1) ^ 2 ∧
    (productObsWords a m (2 * k)).Nodup ∧
    ∀ w ∈ productObsWords a m (2 * k), EasternStripObs 1 (multiOddBlackClock a m (2 * k)) w := by
  have hL_le_met : L.length ≤ metallicCount a (2 * k) := by
    rw [← multiMetallicObsWords_length a m (2 * k) ha]
    exact length_le_of_subset hL_nodup
      (fun w hw => (easternStripObs_two_multiOddBlackClock_iff ha m (2 * k) w).mp (hL_two w hw))
  have hL_le_pow : L.length ≤ (a ^ 2 + a + 1) ^ k :=
    Nat.le_trans hL_le_met (metallicCount_two_mul_le ha k)
  have hprod_len : (productObsWords a m (2 * k)).length = ((a + 1) ^ 2) ^ k := by
    rw [productObsWords_length, Nat.pow_mul]
  have hstrict : a ^ 2 + a + 1 < (a + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  refine ⟨?_, hstrict, productObsWords_nodup a m (2 * k),
    fun w hw => (easternStripObs_one_multiOddBlackClock_iff hm (2 * k) w).mpr hw⟩
  rw [hprod_len, Nat.mul_comm (((a + 1) ^ 2) ^ k)]
  exact Nat.mul_le_mul_right _ hL_le_pow

/-! ## Section 2: Non-Periodic Nine-Black Eastern Collapse (`K ≥ 5`) -/

/-- A finite center word `c` starts with `a` white cells (followed by a black cell when
`a < c.length`), and every black run of `c` that ends within `c` has length at least `9`
(later white runs are arbitrary, and nothing is periodic). -/
def NineBlackRunsAfter (a : Nat) (c : List Bool) : Prop :=
  a ≤ c.length ∧
  (∀ i, i < a → c.getD i false = false) ∧
  (a < c.length → c.getD a false = true) ∧
  (∀ i, i + 1 < c.length → c.getD i false = true → c.getD (i + 1) false = false →
    8 ≤ i ∧ ∀ s, s < 9 → c.getD (i - 8 + s) false = true)

/-- The `r`-th observation word (`0 ≤ r ≤ a`) on a word `c` with `NineBlackRunsAfter a c`:
prefix `0^r 1^(a - r)` followed by `c.getD i false || !c.getD (i - 1) false` for `a ≤ i < c.length`. -/
def nineBlackObsWord (a : Nat) (c : List Bool) (r : Nat) : List Bool :=
  List.replicate r false ++ List.replicate (a - r) true ++
    (List.range (c.length - a)).map (fun j => c.getD (a + j) false || !c.getD (a + j - 1) false)

/-- Explicit `(a + 1)`-element list of all eastern observations on a nine-black word `c` starting
with `0^a`. -/
def nineBlackObsWords (a : Nat) (c : List Bool) : List (List Bool) :=
  (List.range (a + 1)).map (nineBlackObsWord a c)

private theorem nineBlackObsWord_count_false_take (a : Nat) (c : List Bool) {r : Nat} (hr : r ≤ a) :
    ((nineBlackObsWord a c r).take a).count false = r := by
  have hpre : (List.replicate r false ++ List.replicate (a - r) true).length = a := by
    simp; omega
  have htake : (nineBlackObsWord a c r).take a =
      List.replicate r false ++ List.replicate (a - r) true := by
    rw [nineBlackObsWord, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  rw [htake]
  simp [List.count_append, List.count_replicate]

private theorem nineBlackObsWord_length (a : Nat) (c : List Bool) {r : Nat}
    (ha : a ≤ c.length) (hr : r ≤ a) :
    (nineBlackObsWord a c r).length = c.length := by
  simp [nineBlackObsWord]; omega

/-- `nineBlackObsWords a c` is duplicate-free and has exact length `a + 1`. -/
theorem nineBlackObsWords_nodup_and_length (a : Nat) (c : List Bool) :
    (nineBlackObsWords a c).Nodup ∧ (nineBlackObsWords a c).length = a + 1 := by
  refine ⟨Rule30Jen.nodup_map_of_inj _ List.nodup_range ?_, by simp [nineBlackObsWords]⟩
  intro r₁ hr₁ r₂ hr₂ heq
  have hr₁a : r₁ ≤ a := by have := List.mem_range.mp hr₁; omega
  have hr₂a : r₂ ≤ a := by have := List.mem_range.mp hr₂; omega
  have hcnt := congrArg (fun l => (l.take a).count false) heq
  simpa only [nineBlackObsWord_count_false_take a c hr₁a,
    nineBlackObsWord_count_false_take a c hr₂a] using hcnt

/-! ### Five-Cell Strip Bridge to `Rule30SevenBlackWall` -/

private def StripIn (m : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) : Prop :=
  Rule30SevenBlackWall.mem m
    (stripEvol 5 cExt e s₀ t 1) (stripEvol 5 cExt e s₀ t 2)
    (stripEvol 5 cExt e s₀ t 3) (stripEvol 5 cExt e s₀ t 4)
    (stripEvol 5 cExt e s₀ t 5) = true

private theorem strip_step_In {m m' : Nat} {b : Bool} (h : Rule30SevenBlackWall.StepOK m m' b)
    (cExt e s₀ : Nat → Bool) {t t' : Nat} (ht : t' = t + 1) (hb : cExt t = b)
    (hin : StripIn m cExt e s₀ t) : StripIn m' cExt e s₀ t' := by
  subst ht
  have h' := h (stripEvol 5 cExt e s₀ t 1) (stripEvol 5 cExt e s₀ t 2)
    (stripEvol 5 cExt e s₀ t 3) (stripEvol 5 cExt e s₀ t 4)
    (stripEvol 5 cExt e s₀ t 5) (stripEvol 5 cExt e s₀ t 6) hin
  rw [← hb] at h'
  unfold StripIn
  simp only [stripEvol, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
    show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 0 by decide,
    show (1 : Nat) ≤ 5 by decide, show (2 : Nat) ≤ 5 by decide, show (3 : Nat) ≤ 5 by decide,
    show (4 : Nat) ≤ 5 by decide, show (5 : Nat) ≤ 5 by decide, ↓reduceIte]
  rw [show (1 : Nat) - 1 = 0 by decide, show (2 : Nat) - 1 = 1 by decide,
    show (3 : Nat) - 1 = 2 by decide, show (4 : Nat) - 1 = 3 by decide,
    show (5 : Nat) - 1 = 4 by decide,
    show (1 : Nat) + 1 = 2 by decide, show (2 : Nat) + 1 = 3 by decide,
    show (3 : Nat) + 1 = 4 by decide, show (4 : Nat) + 1 = 5 by decide,
    show (5 : Nat) + 1 = 6 by decide, stripEvol_zero_col]
  exact h'

private theorem strip_nine_In (cExt e s₀ : Nat → Bool) (T : Nat)
    (hb : ∀ s, s < 9 → cExt (T + s) = true) :
    StripIn Rule30SevenBlackWall.mL cExt e s₀ (T + 9) := by
  have h0 : StripIn Rule30SevenBlackWall.mAll cExt e s₀ (T + 0) :=
    Rule30SevenBlackWall.mem_all _ _ _ _ _
  have h1 := strip_step_In Rule30SevenBlackWall.u0 cExt e s₀ (t' := T + 1) rfl (hb 0 (by omega)) h0
  have h2 := strip_step_In Rule30SevenBlackWall.u1 cExt e s₀ (t' := T + 2) rfl (hb 1 (by omega)) h1
  have h3 := strip_step_In Rule30SevenBlackWall.u2 cExt e s₀ (t' := T + 3) rfl (hb 2 (by omega)) h2
  have h4 := strip_step_In Rule30SevenBlackWall.u3 cExt e s₀ (t' := T + 4) rfl (hb 3 (by omega)) h3
  have h5 := strip_step_In Rule30SevenBlackWall.u4 cExt e s₀ (t' := T + 5) rfl (hb 4 (by omega)) h4
  have h6 := strip_step_In Rule30SevenBlackWall.u5 cExt e s₀ (t' := T + 6) rfl (hb 5 (by omega)) h5
  have h7 := strip_step_In Rule30SevenBlackWall.u6 cExt e s₀ (t' := T + 7) rfl (hb 6 (by omega)) h6
  have h8 := strip_step_In Rule30SevenBlackWall.u7 cExt e s₀ (t' := T + 8) rfl (hb 7 (by omega)) h7
  exact strip_step_In Rule30SevenBlackWall.u8 cExt e s₀ (t' := T + 9) rfl (hb 8 (by omega)) h8

private theorem strip_white_In (cExt e s₀ : Nat → Bool) (T : Nat)
    (hL : StripIn Rule30SevenBlackWall.mL cExt e s₀ T) :
    ∀ j, (∀ s, s ≤ j → cExt (T + s) = false) →
      StripIn Rule30SevenBlackWall.mA cExt e s₀ (T + j + 1)
  | 0, hw => strip_step_In Rule30SevenBlackWall.l_white cExt e s₀ rfl (hw 0 (Nat.le_refl 0)) hL
  | j + 1, hw =>
    strip_step_In Rule30SevenBlackWall.a_white cExt e s₀ rfl (hw (j + 1) (Nat.le_refl _))
      (strip_white_In cExt e s₀ T hL j (fun s hs => hw s (by omega)))

private theorem white_start_in_word {a : Nat} {c : List Bool}
    (hwhite : ∀ i, i < a → c.getD i false = false)
    (ha_true : a < c.length → c.getD a false = true) :
    ∀ k, a ≤ k → k < c.length → c.getD k false = false →
      ∃ m, a < m ∧ m ≤ k ∧ c.getD (m - 1) false = true ∧
        ∀ s, m ≤ s → s ≤ k → c.getD s false = false := by
  intro k
  induction k with
  | zero =>
    intro hak hk h0
    have ha0 : a = 0 := by omega
    subst ha0
    rw [ha_true hk] at h0
    cases h0
  | succ k ih =>
    intro hak hk h0
    by_cases hka : k < a
    · have haeq : a = k + 1 := by omega
      subst haeq
      rw [ha_true hk] at h0
      cases h0
    · cases hck : c.getD k false with
      | true =>
        refine ⟨k + 1, by omega, Nat.le_refl _, by simpa using hck, fun s hs1 hs2 => ?_⟩
        rw [show s = k + 1 by omega]; exact h0
      | false =>
        obtain ⟨m, hm1, hm2, hprev, hw⟩ := ih (by omega) (by omega) hck
        refine ⟨m, hm1, by omega, hprev, fun s hs1 hs2 => ?_⟩
        by_cases hlt : s ≤ k
        · exact hw s hs1 hlt
        · rw [show s = k + 1 by omega]; exact h0

private theorem stripEvol_five_col1_white_eq {a : Nat} {c : List Bool}
    (hc : NineBlackRunsAfter a c) (e s₀ : Nat → Bool)
    {k : Nat} (hk_ge : a ≤ k) (hk_lt : k < c.length) (hck : c.getD k false = false) :
    stripEvol 5 (fun t => c.getD t false) e s₀ k 1 = !c.getD (k - 1) false := by
  obtain ⟨_, hpre, ha_true, hruns⟩ := hc
  obtain ⟨m, hm_gt, hm_le, hm_prev, hm_white⟩ :=
    white_start_in_word hpre ha_true k hk_ge hk_lt hck
  obtain ⟨hm8, h9⟩ := hruns (m - 1) (by omega) hm_prev (by
    rw [show m - 1 + 1 = m by omega]; exact hm_white m (Nat.le_refl m) hm_le)
  have hL : StripIn Rule30SevenBlackWall.mL (fun t => c.getD t false) e s₀ m := by
    have h := strip_nine_In (fun t => c.getD t false) e s₀ (m - 9) (fun s hs => by
      rw [show m - 9 + s = m - 1 - 8 + s by omega]; exact h9 s hs)
    rwa [show m - 9 + 9 = m by omega] at h
  rcases Nat.eq_or_lt_of_le hm_le with heq | hlt
  · subst heq
    rw [Rule30SevenBlackWall.mem_L _ _ _ _ _ hL, hm_prev]; rfl
  · have hA : StripIn Rule30SevenBlackWall.mA (fun t => c.getD t false) e s₀ k := by
      have h := strip_white_In (fun t => c.getD t false) e s₀ m hL (k - m - 1) (fun s hs =>
        hm_white (m + s) (by omega) (by omega))
      rwa [show m + (k - m - 1) + 1 = k by omega] at h
    rw [Rule30SevenBlackWall.mem_A _ _ _ _ _ hA, hm_white (k - 1) (by omega) (by omega)]; rfl

/-- Post-prefix law for `EasternStripObs K c` (`K ≥ 5`) on any `c` satisfying `NineBlackRunsAfter a c`:
for every `a ≤ i < c.length` (and in particular after the first nine black ticks, `a + 9 ≤ i`),
the observed bit equals `c.getD i false || !c.getD (i - 1) false`. -/
theorem easternStripObs_nineBlackRuns_tail {K a : Nat} {c w : List Bool}
    (hK : 5 ≤ K) (hc : NineBlackRunsAfter a c) (hobs : EasternStripObs K c w)
    {i : Nat} (hi_ge : a ≤ i) (hi_lt : i < c.length) :
    w.getD i false = (c.getD i false || !c.getD (i - 1) false) := by
  have h5 := easternStripObs_anti hK c w hobs
  obtain ⟨hlen, e, s₀, hmatch⟩ := h5
  have hi_w : i < w.length := hlen.symm ▸ hi_lt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w, Option.getD_some, ← hmatch i hi_w]
  cases hci : c.getD i false with
  | true => simp
  | false =>
    simp only [Bool.false_or]
    exact stripEvol_five_col1_white_eq hc e s₀ hi_ge hi_lt hci

private theorem take_eq_replicate_false {a : Nat} {c : List Bool}
    (ha : a ≤ c.length) (hpre : ∀ i, i < a → c.getD i false = false) :
    c.take a = List.replicate a false := by
  apply List.ext_getElem (by simp [ha])
  intro i hi1 _
  have hia : i < a := by simp [ha] at hi1; omega
  have h := hpre i hia
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
  rw [List.getElem_take, List.getElem_replicate, h]

/-- Width-`5` upper bound for every finite word `c` satisfying `NineBlackRunsAfter a c`:
every word admitted by `EasternStripObs 5 c` belongs to `nineBlackObsWords a c`. -/
theorem easternStripObs_five_nineBlackRuns_subset {a : Nat} {c w : List Bool}
    (hc : NineBlackRunsAfter a c) :
    EasternStripObs 5 c w → w ∈ nineBlackObsWords a c := by
  intro hobs
  have hwlen : w.length = c.length := hobs.1
  have htake_c : c.take a = List.replicate a false := take_eq_replicate_false hc.1 hc.2.1
  have hsplit_obs : EasternStripObs 5 (c.take a ++ c.drop a) (w.take a ++ w.drop a) := by
    rwa [List.take_append_drop, List.take_append_drop]
  have hpref_obs : EasternStripObs 5 (List.replicate a false) (w.take a) := by
    rw [← htake_c]
    exact (easternStripObs_append_split 5 (by simp [hwlen, hc.1]) hsplit_obs).1
  have hpref_mem : w.take a ∈ zeroRunWords a :=
    (easternStripObs_replicate_false (by decide : 1 ≤ 5) a (w.take a)).mp hpref_obs
  obtain ⟨r, hr_mem, htake⟩ := List.mem_map.mp hpref_mem
  have hr : r ≤ a := by have := List.mem_range.mp hr_mem; omega
  refine List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), ?_⟩
  have hnlen : (nineBlackObsWord a c r).length = c.length :=
    nineBlackObsWord_length a c hc.1 hr
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  by_cases hia : i < a
  · have h1 := congrArg (fun l => l.getD i false) htake.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hia,
      List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
    have h2 : (nineBlackObsWord a c r).getD i false =
        (List.replicate r false ++ List.replicate (a - r) true).getD i false := by
      rw [nineBlackObsWord, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at h2
    exact (h1.trans h2.symm).symm
  · have htail := easternStripObs_nineBlackRuns_tail (Nat.le_refl 5) hc hobs
      (by omega : a ≤ i) (by omega : i < c.length)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some] at htail
    rw [htail]
    have hpre_len : (List.replicate r false ++ List.replicate (a - r) true).length = a := by
      simp; omega
    have hidx : (nineBlackObsWord a c r)[i] =
        (List.map (fun j => c.getD (a + j) false || !c.getD (a + j - 1) false)
          (List.range (c.length - a)))[i - (List.replicate r false ++ List.replicate (a - r) true).length]'(by
            simp [hpre_len]; omega) :=
      List.getElem_append_right (by omega)
    rw [hidx, List.getElem_map, List.getElem_range]
    have hadd : a + (i - (List.replicate r false ++ List.replicate (a - r) true).length) = i := by
      rw [hpre_len]; omega
    simp only [hadd]

/-! ### Full-Line Realization of All `a + 1` Words -/

/-- Exact full-line characterization for every finite center word `c` satisfying
`NineBlackRunsAfter a c` (arbitrary black runs of length `≥ 9`, arbitrary white runs, periodic or
not): `GenuineEasternObs c w` holds if and only if `w ∈ nineBlackObsWords a c` (`a + 1` words). -/
theorem genuineEasternObs_of_nineBlackRuns_iff {a : Nat} {c : List Bool}
    (hc : NineBlackRunsAfter a c) (w : List Bool) :
    GenuineEasternObs c w ↔ w ∈ nineBlackObsWords a c := by
  constructor
  · intro hgen
    exact easternStripObs_five_nineBlackRuns_subset hc (easternStripObs_of_genuine 5 c w hgen)
  · intro hmem
    obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp hmem
    have hr : r ≤ a := by have := List.mem_range.mp hr_mem; omega
    let cFun : Nat → Bool := fun t => c.getD t false
    let R : Int → Bool := if r < a then fun q => decide (q = (r + 1 : Int)) else fun _ => false
    let u : List Bool := (List.range c.length).map (fun i => cFun i || rh R cFun i 1)
    have hu_gen : GenuineEasternObs c u := by
      refine (genuineEasternObs_iff_rh c u).mpr ⟨by simp [u], R, fun i hi => ?_⟩
      have hilt : i < c.length := by simpa [u] using hi
      simp [u, cFun]
    have hu_mem : u ∈ nineBlackObsWords a c :=
      easternStripObs_five_nineBlackRuns_subset hc (easternStripObs_of_genuine 5 c u hu_gen)
    obtain ⟨q, hq_mem, huq⟩ := List.mem_map.mp hu_mem
    have hq : q ≤ a := by have := List.mem_range.mp hq_mem; omega
    have hqr : q = r := by
      have htake_u : u.take a = List.replicate r false ++ List.replicate (a - r) true := by
        apply List.ext_getElem (by simp [u, hc.1]; omega)
        intro i hi1 hi2
        have hia : i < a := by simp [u, hc.1] at hi1; omega
        rw [List.getElem_take]
        simp only [u, List.getElem_map, List.getElem_range]
        rw [show cFun i = false from hc.2.1 i hia, Bool.false_or]
        have hcongr := rh_congr R i (c := cFun) (c' := fun _ => false)
          (fun s hs => hc.2.1 s (by omega)) 1
        rw [hcongr]
        by_cases hra : r < a
        · simp only [R, hra, ite_true]
          by_cases hir : i < r
          · rw [rh_single_lt r i 1 (by decide) (by omega),
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
          · rw [rh_single_col1_ge r i (by omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
        · have hreq : r = a := by omega
          subst hreq
          simp only [R, Nat.lt_irrefl, ↓reduceIte]
          rw [rh_empty_before_black i 1 (by decide) (fun _ _ => rfl),
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hcnt := congrArg (fun l => (l.take a).count false) huq
      rw [nineBlackObsWord_count_false_take a c hq, htake_u] at hcnt
      simpa [List.count_append, List.count_replicate] using hcnt
    rw [hqr] at huq
    exact huq ▸ hu_gen

/-- Exact all-`K ≥ 5` characterization for every finite center word `c` satisfying
`NineBlackRunsAfter a c`: `EasternStripObs K c w` holds if and only if
`w ∈ nineBlackObsWords a c` (`a + 1` words), coinciding with `GenuineEasternObs c`. -/
theorem easternStripObs_of_nineBlackRuns_iff {K a : Nat} {c : List Bool}
    (hK : 5 ≤ K) (hc : NineBlackRunsAfter a c) (w : List Bool) :
    EasternStripObs K c w ↔ w ∈ nineBlackObsWords a c :=
  ⟨fun hobs => easternStripObs_five_nineBlackRuns_subset hc (easternStripObs_anti hK c w hobs),
   fun hmem => easternStripObs_of_genuine K c w
     ((genuineEasternObs_of_nineBlackRuns_iff hc w).mpr hmem)⟩

private theorem repClock_getD (a b n t : Nat) (ht : t < n * (a + b)) :
    ((List.replicate n (List.replicate a false ++ List.replicate b true)).flatten).getD t false =
      decide (a ≤ t % (a + b)) := by
  induction n generalizing t with
  | zero => simp at ht
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hlt : t < a + b
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; exact hlt), Nat.mod_eq_of_lt hlt]
      by_cases hta : t < a
      · rw [List.getElem?_append_left (by simp; exact hta), List.getElem?_replicate,
          ite_eq_left hta, Option.getD_some]
        simp [show ¬ a ≤ t by omega]
      · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
          List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some]
        simp [show a ≤ t by omega]
    · have hge : (List.replicate a false ++ List.replicate b true).length ≤ t := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        List.length_append, List.length_replicate, List.length_replicate,
        ← List.getD_eq_getElem?_getD,
        ih (t - (a + b)) (by rw [Nat.succ_mul] at ht; omega)]
      have hmod : (t - (a + b)) % (a + b) = t % (a + b) := by
        conv => rhs; rw [show t = (t - (a + b)) + (a + b) by omega, Nat.add_mod_right]
      rw [hmod]

private theorem nineBlackRunsAfter_repClock {a b n : Nat} (hb : 9 ≤ b) (hn : 1 ≤ n) :
    NineBlackRunsAfter a
      ((List.replicate n (List.replicate a false ++ List.replicate b true)).flatten) := by
  have hlen : ((List.replicate n (List.replicate a false ++ List.replicate b true)).flatten).length =
      n * (a + b) := by
    have haux : ∀ k, ((List.replicate k (List.replicate a false ++ List.replicate b true)).flatten).length =
        k * (a + b) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ, List.flatten_cons, List.length_append, ih,
          List.length_append, List.length_replicate, List.length_replicate, Nat.succ_mul, Nat.add_comm]
    exact haux n
  have hab_le : a + b ≤ n * (a + b) := by
    simpa using Nat.mul_le_mul_right (a + b) hn
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    rw [repClock_getD a b n i (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [show ¬ a ≤ i by omega]
  · intro _
    rw [repClock_getD a b n a (by omega), Nat.mod_eq_of_lt (by omega)]
    simp
  · intro i hi hci hci1
    rw [repClock_getD a b n i (by omega)] at hci
    rw [repClock_getD a b n (i + 1) (by omega)] at hci1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hci hci1
    have hmod_end : i % (a + b) = a + b - 1 := by
      have hdiv_i := Nat.div_add_mod i (a + b)
      have hlt_i := Nat.mod_lt i (by omega : 0 < a + b)
      by_cases hlast : i % (a + b) = a + b - 1
      · exact hlast
      · have hmod_succ : (i + 1) % (a + b) = i % (a + b) + 1 := by
          rw [show i + 1 = (a + b) * (i / (a + b)) + (i % (a + b) + 1) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
    have hi_ge8 : 8 ≤ i := by
      have hdiv := Nat.div_add_mod i (a + b)
      omega
    refine ⟨hi_ge8, fun s hs => ?_⟩
    rw [repClock_getD a b n (i - 8 + s) (by omega)]
    simp only [decide_eq_true_eq]
    have hdiv := Nat.div_add_mod i (a + b)
    have hrew : i - 8 + s = (a + b) * (i / (a + b)) + (a + b - 9 + s) := by omega
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Constant-size (`a + 1`) collapse for every periodic clock `(0^a 1^b)^n` with `b ≥ 9`
(odd or even `b`) and `n ≥ 1`, across all widths `K ≥ 5` and in `GenuineEasternObs`. -/
theorem nineBlackClock_constant_collapse {a b n K : Nat} (hb : 9 ≤ b) (hn : 1 ≤ n) (hK : 5 ≤ K) :
    let c := (List.replicate n (List.replicate a false ++ List.replicate b true)).flatten
    (∀ w, EasternStripObs K c w ↔ w ∈ nineBlackObsWords a c) ∧
    (∀ w, GenuineEasternObs c w ↔ w ∈ nineBlackObsWords a c) ∧
    (nineBlackObsWords a c).Nodup ∧
    (nineBlackObsWords a c).length = a + 1 := by
  intro c
  have hc : NineBlackRunsAfter a c := nineBlackRunsAfter_repClock hb hn
  exact ⟨easternStripObs_of_nineBlackRuns_iff hK hc,
    genuineEasternObs_of_nineBlackRuns_iff hc,
    nineBlackObsWords_nodup_and_length a c⟩

/-- Three-tier observer hierarchy on every multi-pulse clock `multiOddBlackClock a m n` with
`a ≥ 1`, `m ≥ 4` (`2 * m + 1 ≥ 9` black center ticks), `n ≥ 1`, and `K ≥ 5`: `EasternStripObs 1`
has size `(a + 1) ^ n`, `EasternStripObs 2` has size `metallicCount a n`, and every
`EasternStripObs K` (`K ≥ 5`) coincides with `GenuineEasternObs` at constant size `a + 1`. -/
theorem multiOddBlackClock_three_tier_hierarchy {a m n K : Nat}
    (ha : 1 ≤ a) (hm : 4 ≤ m) (hn : 1 ≤ n) (hK : 5 ≤ K) :
    (∀ w, EasternStripObs K (multiOddBlackClock a m n) w ↔
      GenuineEasternObs (multiOddBlackClock a m n) w) ∧
    (productObsWords a m n).length = (a + 1) ^ n ∧
    (multiMetallicObsWords a m n).length = metallicCount a n ∧
    (nineBlackObsWords a (multiOddBlackClock a m n)).length = a + 1 := by
  have hc : NineBlackRunsAfter a (multiOddBlackClock a m n) :=
    nineBlackRunsAfter_repClock (by omega : 9 ≤ 2 * m + 1) hn
  refine ⟨fun w => (easternStripObs_of_nineBlackRuns_iff hK hc w).trans
      (genuineEasternObs_of_nineBlackRuns_iff hc w).symm,
    productObsWords_length a m n,
    multiMetallicObsWords_length a m n ha,
    (nineBlackObsWords_nodup_and_length a (multiOddBlackClock a m n)).2⟩

/-! ## Section 3: Sharp `a = 9` vs `a ≥ 10` Width-`8` Threshold on `oddBlackClock a n` -/

/-- First 5-block observation word (`r`-sequence `(2, 1, 2, 2, 1)`, length `50`) forming a
width-`8` self-loop at state `124` on `oddBlackClock 9 5`. -/
def loop9Word0 : List Bool :=
  obsBlock 9 2 ++ obsBlock 9 1 ++ obsBlock 9 2 ++ obsBlock 9 2 ++ obsBlock 9 1

/-- Second 5-block observation word (`r`-sequence `(2, 1, 2, 1, 2)`, length `50`) forming a
distinct width-`8` self-loop at state `124` on `oddBlackClock 9 5`. -/
def loop9Word1 : List Bool :=
  obsBlock 9 2 ++ obsBlock 9 1 ++ obsBlock 9 2 ++ obsBlock 9 1 ++ obsBlock 9 2

/-- Duplicate-free list of `2 ^ k` words of length `50 * k` built by concatenating `k` choices
from `{loop9Word0, loop9Word1}`. -/
def dualLoop9Words : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      (dualLoop9Words k).map (loop9Word0 ++ ·) ++ (dualLoop9Words k).map (loop9Word1 ++ ·)

private def runDetStrip (K x : Nat) : List Bool → List Bool → Nat × List Bool
  | [], _ => (x, [])
  | _, [] => (x, [])
  | c :: cs, e :: es =>
      let (y, ws) := runDetStrip K (stepConfig K x c e) cs es
      (y, (c || x.testBit 0) :: ws)

private theorem runDetStrip_sound {K : Nat} (hK : 1 ≤ K) :
    ∀ (c e : List Bool) (x mask : Nat),
      e.length = c.length → x < 2 ^ K → mask.testBit x = true →
      let (y, w) := runDetStrip K x c e
      w.length = c.length ∧ y < 2 ^ K ∧ (runMask K mask c w).testBit y = true
  | [], [], x, mask, _, hx, hmx => by
    simp [runDetStrip, runMask, hx, hmx]
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | c :: cs, e :: es, x, mask, hlen, hx, hmx => by
    simp only [runDetStrip]
    have hx' : stepConfig K x c e < 2 ^ K := stepConfig_lt K x c e
    have hmx' : (stepMask K mask c (c || x.testBit 0)).testBit (stepConfig K x c e) = true :=
      (stepMask_testBit_iff hK mask c (c || x.testBit 0) _).mpr
        ⟨hx', x, hx, hmx, rfl, by cases e <;> simp⟩
    have ih := runDetStrip_sound hK cs es (stepConfig K x c e)
      (stepMask K mask c (c || x.testBit 0)) (by simpa using hlen) hx' hmx'
    dsimp only at ih ⊢
    refine ⟨by simp [ih.1], ih.2.1, ?_⟩
    simpa [runMask] using ih.2.2

private theorem loop9_det_check :
    runDetStrip 8 124 (oddBlackClock 9 5) (decBoolList 50 0x240202000800) = (124, loop9Word0) ∧
    runDetStrip 8 124 (oddBlackClock 9 5) (decBoolList 50 0x1200080001008) = (124, loop9Word1) ∧
    loop9Word0.length = 50 ∧ loop9Word1.length = 50 ∧ loop9Word0 ≠ loop9Word1 := by
  decide +kernel

private theorem dualLoop9Words_nodup_and_length :
    ∀ k, (dualLoop9Words k).Nodup ∧ (dualLoop9Words k).length = 2 ^ k
  | 0 => by simp [dualLoop9Words]
  | k + 1 => by
    obtain ⟨hnodup, hlen⟩ := dualLoop9Words_nodup_and_length k
    obtain ⟨_, _, hl0, hl1, hne⟩ := loop9_det_check
    refine ⟨?_, ?_⟩
    · simp only [dualLoop9Words, List.nodup_append]
      refine ⟨nodup_map_append_prefix _ hnodup, nodup_map_append_prefix _ hnodup,
        fun u hu v hv huv => ?_⟩
      obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨t₂, _, rfl⟩ := List.mem_map.mp hv
      exact hne (List.append_inj huv (by omega)).1
    · simp only [dualLoop9Words, List.length_append, List.length_map, hlen, Nat.pow_succ]
      omega

private theorem dualLoop9Words_reach (k : Nat) (w : List Bool) (hw : w ∈ dualLoop9Words k) :
    w.length = (oddBlackClock 9 (5 * k)).length ∧
      (runMask 8 (fullMask 8) (oddBlackClock 9 (5 * k)) w).testBit 124 = true := by
  have h124_full : (fullMask 8).testBit 124 = true := by decide
  have hstep_gen (mask : Nat) (hm : mask.testBit 124 = true) :
      (runMask 8 mask (oddBlackClock 9 5) loop9Word0).testBit 124 = true ∧
      (runMask 8 mask (oddBlackClock 9 5) loop9Word1).testBit 124 = true := by
    obtain ⟨hd0, hd1, _, _, _⟩ := loop9_det_check
    have hclk5 : (oddBlackClock 9 5).length = 50 := by decide
    have h0 := runDetStrip_sound (by decide : 1 ≤ 8) (oddBlackClock 9 5)
      (decBoolList 50 0x240202000800) 124 mask
      (by rw [decBoolList_length, hclk5]) (by decide) hm
    rw [hd0] at h0
    have h1 := runDetStrip_sound (by decide : 1 ≤ 8) (oddBlackClock 9 5)
      (decBoolList 50 0x1200080001008) 124 mask
      (by rw [decBoolList_length, hclk5]) (by decide) hm
    rw [hd1] at h1
    exact ⟨h0.2.2, h1.2.2⟩
  suffices ∀ (k mask : Nat) (w : List Bool),
      mask.testBit 124 = true → w ∈ dualLoop9Words k →
      w.length = (oddBlackClock 9 (5 * k)).length ∧
        (runMask 8 mask (oddBlackClock 9 (5 * k)) w).testBit 124 = true from
    this k (fullMask 8) w h124_full hw
  intro k
  induction k with
  | zero =>
    intro mask w hm hw
    simp only [dualLoop9Words, List.mem_singleton] at hw
    subst hw
    simp [oddBlackClock, multiOddBlackClock, runMask, hm]
  | succ k ih =>
    intro mask w hm hw
    obtain ⟨_, _, hl0, hl1, _⟩ := loop9_det_check
    have hclk_split : oddBlackClock 9 (5 * (k + 1)) =
        oddBlackClock 9 5 ++ oddBlackClock 9 (5 * k) := by
      unfold oddBlackClock multiOddBlackClock
      rw [show 5 * (k + 1) = 5 + 5 * k by omega, ← List.replicate_append_replicate,
        List.flatten_append]
    have hclk5 : (oddBlackClock 9 5).length = 50 := by decide
    simp only [dualLoop9Words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have hm' := (hstep_gen mask hm).1
      obtain ⟨htlen, htr⟩ := ih _ t hm' ht
      refine ⟨by rw [hclk_split, List.length_append, List.length_append, hl0, hclk5, htlen], ?_⟩
      rw [hclk_split, runMask_append 8 _ _ _ _ _ (by rw [hclk5, hl0])]
      exact htr
    · have hm' := (hstep_gen mask hm).2
      obtain ⟨htlen, htr⟩ := ih _ t hm' ht
      refine ⟨by rw [hclk_split, List.length_append, List.length_append, hl1, hclk5, htlen], ?_⟩
      rw [hclk_split, runMask_append 8 _ _ _ _ _ (by rw [hclk5, hl1])]
      exact htr

/-- Sharpness of the `a = 9` versus `a ≥ 10` width-`8` constant-collapse threshold: for every
`k : Nat`, `dualLoop9Words k` is a duplicate-free list of `2 ^ k` distinct words all admitted by
`EasternStripObs 8 (oddBlackClock 9 (5 * k))`, contrasting with constant size `19` at `a = 10`
(`Rule30MetallicClockCollapse.easternStripObs_ge_eight_hierarchy_collapse`). -/
theorem easternStripObs_eight_oddBlackClock_nine_exponential_lower (k : Nat) :
    (dualLoop9Words k).Nodup ∧
    (dualLoop9Words k).length = 2 ^ k ∧
    ∀ w ∈ dualLoop9Words k, EasternStripObs 8 (oddBlackClock 9 (5 * k)) w := by
  obtain ⟨hnodup, hlen⟩ := dualLoop9Words_nodup_and_length k
  refine ⟨hnodup, hlen, fun w hw => ?_⟩
  obtain ⟨hwlen, hbit⟩ := dualLoop9Words_reach k w hw
  refine (easternStripObs_iff_runMask_ne_zero 8 _ w hwlen).mpr (fun hz => ?_)
  rw [hz] at hbit
  simp at hbit

/-- Combined width-`8` threshold dichotomy on `oddBlackClock a n = (0^a 1)^n`: for every
`a ≥ 10`, `n ≥ 2`, and `K ≥ 8`, `EasternStripObs K (oddBlackClock a n)` collapses to
`GenuineEasternObs (oddBlackClock a n)` and equals `lockedClockObsWords a n` (constant size `19`
at `a = 10`, `a + 8` for `a ≥ 11`), whereas at `a = 9`, `EasternStripObs 8 (oddBlackClock 9 (5 * k))`
admits `2 ^ k` distinct words for every `k : Nat`. -/
theorem oddBlackClock_width_eight_threshold_dichotomy :
    (∀ {a n K : Nat}, 10 ≤ a → 2 ≤ n → 8 ≤ K →
      (∀ w, EasternStripObs K (oddBlackClock a n) w ↔ GenuineEasternObs (oddBlackClock a n) w) ∧
      (∀ w, GenuineEasternObs (oddBlackClock a n) w ↔ w ∈ lockedClockObsWords a n) ∧
      (lockedClockObsWords a n).Nodup ∧
      (lockedClockObsWords a n).length = (if a = 10 then 19 else a + 8)) ∧
    (∀ k : Nat,
      (dualLoop9Words k).Nodup ∧
      (dualLoop9Words k).length = 2 ^ k ∧
      ∀ w ∈ dualLoop9Words k, EasternStripObs 8 (oddBlackClock 9 (5 * k)) w) :=
  ⟨fun ha hn hK =>
    ⟨easternStripObs_ge_eight_hierarchy_collapse hK ha hn,
     genuineEasternObs_oddBlackClock_iff ha hn,
     lockedClockObsWords_nodup ha _,
     lockedClockObsWords_length ha _⟩,
   easternStripObs_eight_oddBlackClock_nine_exponential_lower⟩

end Ruliology.CellularAutomata.Rule30MultiPulseMetallicCollapse
