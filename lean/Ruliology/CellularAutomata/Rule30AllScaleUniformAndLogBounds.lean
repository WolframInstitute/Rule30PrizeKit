module

public import Ruliology.CellularAutomata.Rule30Problem3Bounds

/-!
# All-scale uniform step characterizations, sharp prefix-lookup machines, and multi-cut crossing bounds under Rule 30 Problem 3

Formalizes scale-uniform (`forall k >= 1`) lower and upper bounds on `Rule30Problem3.Machine`
with zero finite-table certificates over `Rule30Problem3Bounds`, connecting all-residue
dyadic non-constancy, prefix-lookup upper bounds, pointwise logarithmic step and head-excursion
bounds, and multi-cut crossing counts:

## Headlines

1. `all_scale_uniform_step_and_sharpness`: proves for every scale `k >= 1` and Boolean sequence
   `f` that `AllDyadicResiduesFlip k f` forces `k + 1 <= T n` on every `n >= 2^(k - 1)` for
   every machine `M` computing `f`, and constructs the explicit `2^(k + 1)`-state
   `prefixLookupMachine f k` achieving `k + 1` steps on all `n >= 2^k` whenever each dyadic
   residue class `c * 2^k + r` (`c >= 1`) is constant.
2. `all_scale_flip_implies_pointwise_log2_bounds`: proves for every `K : Nat` that
   `AllDyadicResiduesFlip k f` on `1 <= k <= K` forces `Nat.log2 n + 2 <= T n` for every
   `1 <= n < 2^K`, and that `forall k >= 1, AllDyadicResiduesFlip k f` forces
   `Nat.log2 n + 2 <= T n` at every input length `n >= 1`.
3. `all_scale_uniform_head_excursion_and_log2_bounds`: proves for every scale `k >= 1` that
   `AllDyadicResiduesFlip k f` forces every machine computing `f` in arbitrary time `T` to
   visit a cell `c.head >= k` before halting on every `n >= 2^(k - 1)`, and to visit
   `c.head >= Nat.log2 n + 1` at every input length `n >= 1`.
4. `all_scale_multi_cut_crossings_le_steps`: proves single-step cut-crossing uniqueness
   (`b = min c.head c'.head`) directly from `move_apply_bounds`, deducing that crossing every
   cut `0, 1, ..., k - 1` at least `L` times within `T n` steps forces `k * L <= T n` for
   every `k : Nat`.

## How the proofs work

- **All-scale uniform step bounds and `prefixLookupMachine`.** For any `n >= 2^(k - 1)`,
  `AllDyadicResiduesFlip k f` supplies two multipliers `c1, c2 >= 1` in the residue class
  `n % 2^k` where `f` disagrees, so `Rule30Problem3Bounds.time_gt_of_mod_two_pow_ne` forces
  `k + 1 <= T n`. Conversely, `prefixLookupMachine f k` encodes `(t, n % 2^t)` (`0 <= t <= k`)
  as `(2^t - 1) + (n % 2^t) < 2^(k + 1)`, reads cells `0 .. k - 1` in `k` steps, and halts at
  step `k + 1` with `f (2^k + (n % 2^k))`.
- **Pointwise logarithmic step and head-excursion bounds.** Setting `k = Nat.log2 n + 1` for
  `n >= 1` places `2^(k - 1) = 2^(Nat.log2 n) <= n` via `Nat.log2_self_le`, turning the
  per-scale time bound `k + 1 <= T n` and spatial excursion bound `c.head >= k` (via
  `computes_eq_of_mod_two_pow_of_scansBelow`) into `Nat.log2 n + 2 <= T n` and
  `c.head >= Nat.log2 n + 1` at every input length `n >= 1`.
- **Multi-cut crossing conservation.** Because `move_apply_bounds` restricts each step to
  `|c'.head - c.head| <= 1`, at most one integer cut `b = min c.head c'.head` is crossed per
  step; summing over `(List.range k).map Int.ofNat` yields `k * L <= T n`.

## Relation to the kit and scope

- Extends `Rule30Problem3Bounds.canon_window_time_ge_of_not_evPer_two_pow` and
  `Rule30Problem3Bounds.canon_window_rightSpan_ge_of_not_evPer_two_pow` (which guarantee a
  single slow input in `[2^(k - 1), 2^(k - 1) + 2^k)` from `not EvPer f (2^k)`) to the exact
  all-`k` uniform condition `AllDyadicResiduesFlip k f` required for pointwise time and
  head-excursion bounds across all `n >= 2^(k - 1)` and for `Nat.log2 n + 2 <= T n` at every
  input length `n >= 1`.
- All theorems hold unconditionally for arbitrary `f : Nat -> Bool` and all `k >= 1`;
  `Problem1` and `Problem3` for `Rule30Prize.center` remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllScaleUniformAndLogBounds
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds

/-! ### 1. All-Scale Dyadic Residue Non-Constancy and Sharp `k + 1` Prefix-Lookup Machines (Headline 1) -/

def AllDyadicResiduesFlip (k : Nat) (f : Nat -> Bool) : Prop :=
  forall r : Nat, r < 2 ^ k ->
    exists c1 c2 : Nat, 1 ≤ c1 ∧ 1 ≤ c2 ∧ f (c1 * 2 ^ k + r) ≠ f (c2 * 2 ^ k + r)

def decPrefAuxAs : Nat -> Nat -> Nat -> Nat × Nat
  | 0, t, rem => (t, rem)
  | fuel + 1, t, rem =>
    if rem < 2 ^ t then (t, rem)
    else decPrefAuxAs fuel (t + 1) (rem - 2 ^ t)

private theorem decPrefAuxAs_spec :
    forall (fuel t0 t acc : Nat), t0 ≤ t -> t ≤ t0 + fuel -> acc < 2 ^ t ->
      decPrefAuxAs fuel t0 ((2 ^ t - 1) + acc - (2 ^ t0 - 1)) = (t, acc)
  | 0, t0, t, acc, hle1, hle2, _ => by
    have hteq : t = t0 := by omega
    subst hteq
    dsimp only [decPrefAuxAs]
    congr 1; omega
  | fuel + 1, t0, t, acc, hle1, hle2, hacc => by
    dsimp only [decPrefAuxAs]
    by_cases hteq : t = t0
    · subst hteq
      have hlt : (2 ^ t - 1) + acc - (2 ^ t - 1) < 2 ^ t := by omega
      rw [ite_eq_left hlt]; congr 1; omega
    · have ht_gt : t0 < t := by omega
      have hp1 : 1 ≤ 2 ^ t0 := Nat.one_le_pow t0 2 (by decide)
      have hp2 : 2 ^ (t0 + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      have hp_succ : 2 ^ (t0 + 1) = 2 ^ t0 + 2 ^ t0 := by rw [Nat.pow_succ]; omega
      have hnlt : ¬ ((2 ^ t - 1) + acc - (2 ^ t0 - 1) < 2 ^ t0) := by omega
      rw [ite_eq_right hnlt]
      have hsub : (2 ^ t - 1) + acc - (2 ^ t0 - 1) - 2 ^ t0 = (2 ^ t - 1) + acc - (2 ^ (t0 + 1) - 1) := by omega
      rw [hsub]
      exact decPrefAuxAs_spec fuel (t0 + 1) t acc (by omega) (by omega) hacc

private theorem decPrefAuxAs_encode (k t acc : Nat) (ht : t ≤ k) (hacc : acc < 2 ^ t) :
    decPrefAuxAs (k + 1) 0 ((2 ^ t - 1) + acc) = (t, acc) := by
  have h0 := decPrefAuxAs_spec (k + 1) 0 t acc (Nat.zero_le t) (by omega) hacc
  simpa using h0

private theorem prefState_lt_as (k t acc : Nat) (ht : t ≤ k) (hacc : acc < 2 ^ t) :
    (2 ^ t - 1) + acc < 2 ^ (k + 1) := by
  have hp1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have hp2 : 2 ^ (t + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp_succ : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
  omega

def prefixLookupMachine (f : Nat -> Bool) (k : Nat) : Machine where
  q := 2 ^ (k + 1) - 1
  s := 0
  δ := fun st sym =>
    let pr := decPrefAuxAs (k + 1) 0 st.val
    let t := pr.1
    let acc := pr.2
    if ht : t < k then
      let bit := if sym.val == 2 then 2 ^ t else 0
      let acc' := acc % 2 ^ t + bit
      have hacc' : acc' < 2 ^ (t + 1) := by
        have hm : acc % 2 ^ t < 2 ^ t := Nat.mod_lt acc (Nat.two_pow_pos t)
        have hp : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
        dsimp only [acc', bit]; split <;> omega
      let idx := (2 ^ (t + 1) - 1) + acc'
      have hidx : idx < (2 ^ (k + 1) - 1) + 1 := by
        rw [Nat.sub_add_cancel (Nat.one_le_pow (k + 1) 2 (by decide))]
        exact prefState_lt_as k (t + 1) acc' (by omega) hacc'
      .inr (⟨idx, hidx⟩, sym, .right)
    else
      .inl (f (2 ^ k + acc))

private theorem testBit_eq_div_mod_as : forall (t n : Nat), n.testBit t = decide ((n / 2 ^ t) % 2 = 1)
  | 0, n => by rw [Nat.pow_zero, Nat.div_one]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | t + 1, n => by simp [Nat.testBit_succ]; rw [testBit_eq_div_mod_as, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, ← Nat.div_div_eq_div_mul]

private theorem mod_two_pow_succ_as (n t : Nat) :
    n % 2 ^ (t + 1) = n % 2 ^ t + (if n.testBit t then 2 ^ t else 0) := by
  rw [testBit_eq_div_mod_as]
  have hp : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
  have hdm : 2 ^ t * (n % (2 ^ t * 2) / 2 ^ t) + n % (2 ^ t * 2) % 2 ^ t = n % (2 ^ t * 2) := Nat.div_add_mod _ (2 ^ t)
  have hq : n % (2 ^ t * 2) / 2 ^ t = (n / 2 ^ t) % 2 := Nat.mod_mul_right_div_self n (2 ^ t) 2
  have hr : n % (2 ^ t * 2) % 2 ^ t = n % 2 ^ t := Nat.mod_mod_of_dvd n ⟨2, rfl⟩
  rw [hp, ← hdm, hq, hr]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ t) with h0 | h1m
  · simp [h0]
  · simp [h1m]; omega

private theorem prefixLookupMachine_delta_lt (f : Nat -> Bool) (k t n : Nat)
    (st : Fin ((prefixLookupMachine f k).q + 1))
    (sym : Fin ((prefixLookupMachine f k).s + 3))
    (ht_lt : t < k)
    (hdec : decPrefAuxAs (k + 1) 0 st.val = (t, n % 2 ^ t))
    (hbit : (if sym.val == 2 then 2 ^ t else 0) = (if n.testBit t then 2 ^ t else 0))
    (idx' : Nat) (hidx' : idx' < (prefixLookupMachine f k).q + 1)
    (hidx_eq : idx' = (2 ^ (t + 1) - 1) + ((n % 2 ^ t) % 2 ^ t + (if n.testBit t then 2 ^ t else 0))) :
    (prefixLookupMachine f k).δ st sym = .inr (⟨idx', hidx'⟩, sym, .right) := by
  have hlt_dec : (decPrefAuxAs (k + 1) 0 st.val).fst < k := by rw [hdec]; exact ht_lt
  dsimp only [prefixLookupMachine]
  rw [dite_eq_left hlt_dec]
  refine congrArg Sum.inr (Prod.ext (Fin.ext ?_) rfl)
  dsimp only
  rw [hdec]
  dsimp only
  rw [hbit, hidx_eq]

private theorem prefixLookupMachine_run_prefix (f : Nat -> Bool) {k n : Nat}
    (hk : 1 ≤ k) (hn : 2 ^ (k - 1) ≤ n) :
    forall t : Nat, t ≤ k ->
      exists c : Cfg (prefixLookupMachine f k),
        (prefixLookupMachine f k).run n t = .inr c ∧
        c.state.val = (2 ^ t - 1) + (n % 2 ^ t) ∧
        c.head = (t : Int) ∧
        c.tape = ((prefixLookupMachine f k).init n).tape
  | 0, _ => by
    refine ⟨(prefixLookupMachine f k).init n, rfl, ?_, rfl, rfl⟩
    dsimp only [Machine.init]; simp [Nat.mod_one]
  | t + 1, ht1 => by
    obtain ⟨c, hrun, hst, hhd, htp⟩ := prefixLookupMachine_run_prefix f hk hn t (by omega)
    have ht_lt : t < k := by omega
    have hmod_lt : n % 2 ^ t < 2 ^ t := Nat.mod_lt n (Nat.two_pow_pos t)
    have hdec : decPrefAuxAs (k + 1) 0 c.state.val = (t, n % 2 ^ t) := by
      rw [hst]; exact decPrefAuxAs_encode k t (n % 2 ^ t) (by omega) hmod_lt
    have hpow_le : 2 ^ t ≤ n := by
      have h1 : 2 ^ t ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcell : c.tape c.head = if n.testBit t then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
      rw [htp, hhd]; dsimp only [Machine.init]
      have hc : (0 : Int) ≤ (t : Int) ∧ 2 ^ (t : Int).toNat ≤ n := ⟨by omega, by simpa using hpow_le⟩
      rw [ite_eq_left hc]; simp
    have hbit_eq : (if (c.tape c.head).val == 2 then 2 ^ t else 0) = (if n.testBit t then 2 ^ t else 0) := by
      rw [hcell]; cases n.testBit t <;> rfl
    let idx' := (2 ^ (t + 1) - 1) + ((n % 2 ^ t) % 2 ^ t + (if n.testBit t then 2 ^ t else 0))
    have hidx' : idx' < (prefixLookupMachine f k).q + 1 := by
      dsimp only [prefixLookupMachine]; rw [Nat.sub_add_cancel (Nat.one_le_pow (k + 1) 2 (by decide))]
      have hacc_lt : (n % 2 ^ t) % 2 ^ t + (if n.testBit t then 2 ^ t else 0) < 2 ^ (t + 1) := by
        have hm : (n % 2 ^ t) % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
        have hp : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
        split <;> omega
      exact prefState_lt_as k (t + 1) _ (by omega) hacc_lt
    have hdelta : (prefixLookupMachine f k).δ c.state (c.tape c.head) = .inr (⟨idx', hidx'⟩, c.tape c.head, .right) :=
      prefixLookupMachine_delta_lt f k t n c.state (c.tape c.head) ht_lt hdec hbit_eq idx' hidx' rfl
    have hstep : c.step = .inr ⟨⟨idx', hidx'⟩, (t : Int) + 1, c.tape⟩ := by
      unfold Cfg.step; rw [hdelta]; dsimp only [Move.apply]
      congr 1; congr 1
      · rw [hhd]
      · funext i; by_cases hi : i = c.head
        · rw [ite_eq_left hi, hi]
        · rw [ite_eq_right hi]
    have hmod_step : n % 2 ^ (t + 1) = (n % 2 ^ t) % 2 ^ t + (if n.testBit t then 2 ^ t else 0) := by
      rw [Nat.mod_eq_of_lt hmod_lt, mod_two_pow_succ_as]
    refine ⟨⟨⟨idx', hidx'⟩, (t : Int) + 1, c.tape⟩, ?_, ?_, by dsimp only; omega, htp⟩
    · dsimp only [Machine.run]; rw [hrun]; exact hstep
    · dsimp only [idx']; rw [hmod_step]

/-- All-scale uniform step lower bound and sharp `k + 1` prefix-lookup upper bound: for every
`k >= 1` and `f : Nat -> Bool`, `AllDyadicResiduesFlip k f` forces `k + 1 <= T n` on every
`n >= 2^(k - 1)` for every machine `M` computing `f`, while `prefixLookupMachine f k` halts in
exact `k + 1` steps on all `n >= 2^k` whenever each dyadic residue class `c * 2^k + r` (`c >= 1`)
is constant (`all_scale_uniform_step_and_sharpness`). -/
theorem all_scale_uniform_step_and_sharpness :
    (forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat} {k : Nat},
      Computes M f T -> 1 ≤ k -> AllDyadicResiduesFlip k f ->
      forall n : Nat, 2 ^ (k - 1) ≤ n -> k + 1 ≤ T n) ∧
    (forall (f : Nat -> Bool) {k : Nat}, 1 ≤ k ->
      (forall r c : Nat, r < 2 ^ k -> 1 ≤ c -> f (c * 2 ^ k + r) = f (2 ^ k + r)) ->
      forall n : Nat, 2 ^ k ≤ n ->
        (prefixLookupMachine f k).run n (k + 1) = .inl (f n)) := by
  refine ⟨?_, ?_⟩
  · intro M f T k hM _hk hflip n hn
    have hstep_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    obtain ⟨c1, c2, hc1, hc2, hne⟩ := hflip (n % 2 ^ k) (Nat.mod_lt n hstep_pos)
    let r1 := c1 * 2 ^ k + n % 2 ^ k
    let r2 := c2 * 2 ^ k + n % 2 ^ k
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hr1_ge : 2 ^ (k - 1) ≤ r1 := by
      have hm : 1 * 2 ^ k ≤ c1 * 2 ^ k := Nat.mul_le_mul_right _ hc1
      dsimp only [r1]; omega
    have hr2_ge : 2 ^ (k - 1) ≤ r2 := by
      have hm : 1 * 2 ^ k ≤ c2 * 2 ^ k := Nat.mul_le_mul_right _ hc2
      dsimp only [r2]; omega
    have hmod1 : r1 % 2 ^ k = n % 2 ^ k := by
      dsimp only [r1]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt n hstep_pos)]
    have hmod2 : r2 % 2 ^ k = n % 2 ^ k := by
      dsimp only [r2]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt n hstep_pos)]
    exact time_gt_of_mod_two_pow_ne hM hr1_ge hr2_ge hn (hmod1.trans hmod2.symm) hmod1 hne
  · intro f k hk hconst n hnk
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨c, hrun, hst, _, _⟩ := prefixLookupMachine_run_prefix f hk (Nat.le_trans hpow_le hnk) k (Nat.le_refl k)
    have hmod_lt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hdec : decPrefAuxAs (k + 1) 0 c.state.val = (k, n % 2 ^ k) := by
      rw [hst]; exact decPrefAuxAs_encode k k (n % 2 ^ k) (Nat.le_refl k) hmod_lt
    have hnlt_dec : ¬ ((decPrefAuxAs (k + 1) 0 c.state.val).fst < k) := by rw [hdec]; exact Nat.lt_irrefl k
    have hdelta : (prefixLookupMachine f k).δ c.state (c.tape c.head) = .inl (f (2 ^ k + n % 2 ^ k)) := by
      unfold prefixLookupMachine; dsimp only
      rw [dite_eq_right hnlt_dec]
      rw [hdec]
    have hstep : c.step = .inl (f (2 ^ k + n % 2 ^ k)) := by
      unfold Cfg.step; rw [hdelta]
    have hrun_k1 : (prefixLookupMachine f k).run n (k + 1) = .inl (f (2 ^ k + n % 2 ^ k)) := by
      dsimp only [Machine.run]; rw [hrun]; exact hstep
    have hdiv_pos : 1 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (by simpa using hnk)
    rw [hrun_k1]; congr 1
    have hnd : n = (n / 2 ^ k) * 2 ^ k + n % 2 ^ k := by rw [Nat.mul_comm]; exact (Nat.div_add_mod n (2 ^ k)).symm
    conv => rhs; rw [hnd]
    exact (hconst (n % 2 ^ k) (n / 2 ^ k) hmod_lt hdiv_pos).symm

/-! ### 2. All-Scale Pointwise `Nat.log2 n + 2` Step Lower Bounds (Headline 2) -/

/-- Pointwise `Nat.log2 n + 2` step lower bound across bounded and unbounded scale regimes: if
`AllDyadicResiduesFlip k f` holds for `1 <= k <= K`, then `Nat.log2 n + 2 <= T n` for every
`1 <= n < 2^K`; if it holds for all `k >= 1`, then `Nat.log2 n + 2 <= T n` holds at every input
length `n >= 1` (`all_scale_flip_implies_pointwise_log2_bounds`). -/
theorem all_scale_flip_implies_pointwise_log2_bounds :
    (forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat} (K : Nat),
      Computes M f T ->
      (forall k : Nat, 1 ≤ k -> k ≤ K -> AllDyadicResiduesFlip k f) ->
      forall n : Nat, 1 ≤ n -> n < 2 ^ K -> n.log2 + 2 ≤ T n) ∧
    (forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat},
      Computes M f T ->
      (forall k : Nat, 1 ≤ k -> AllDyadicResiduesFlip k f) ->
      forall n : Nat, 1 ≤ n -> n.log2 + 2 ≤ T n) := by
  refine ⟨?_, ?_⟩
  · intro M f T K hM hall n hn1 hnK
    let k := n.log2 + 1
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hkK : k ≤ K := by
      refine Classical.byContradiction fun hgt => ?_
      have hleK : K ≤ n.log2 := by dsimp only [k] at hgt; omega
      have hp : 2 ^ K ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by decide) hleK
      have hlog : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
      omega
    have hpow : 2 ^ (k - 1) ≤ n := by
      have hsub : k - 1 = n.log2 := by dsimp only [k]; omega
      rw [hsub]; exact Nat.log2_self_le (by omega)
    have htk := all_scale_uniform_step_and_sharpness.1 hM hk1 (hall k hk1 hkK) n hpow
    dsimp only [k] at htk; omega
  · intro M f T hM hall n hn1
    let k := n.log2 + 1
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hpow : 2 ^ (k - 1) ≤ n := by
      have hsub : k - 1 = n.log2 := by dsimp only [k]; omega
      rw [hsub]; exact Nat.log2_self_le (by omega)
    have htk := all_scale_uniform_step_and_sharpness.1 hM hk1 (hall k hk1) n hpow
    dsimp only [k] at htk; omega

/-! ### 3. All-Scale Uniform Head-Excursion Lower Bounds (Headline 3) -/

private theorem head_ge_of_mod_two_pow_ne_as {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hM : Computes M f T) {r m n k : Nat}
    (hr : 2 ^ (k - 1) ≤ r) (hm : 2 ^ (k - 1) ≤ m) (hn : 2 ^ (k - 1) ≤ n)
    (hrm : r % 2 ^ k = m % 2 ^ k) (hrn : r % 2 ^ k = n % 2 ^ k) (hne : f r ≠ f m) :
    exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ (k : Int) ≤ c.head := by
  refine Classical.byContradiction fun hno => ?_
  have hscan : ScansBelow M n (T n) (k : Int) := by
    intro s hs c hrun
    exact Classical.byContradiction fun hge => hno ⟨s, hs, c, hrun, by omega⟩
  have hr1 := (computes_eq_of_mod_two_pow_of_scansBelow hM hr hn hrn hscan).2.1
  have hr2 := (computes_eq_of_mod_two_pow_of_scansBelow hM hm hn (hrm.symm.trans hrn) hscan).2.1
  exact hne (hr1.trans hr2.symm)

/-- All-scale uniform head-excursion lower bound: for every `k >= 1` and `f : Nat -> Bool`,
`AllDyadicResiduesFlip k f` forces every machine `M` computing `f` in time `T` to visit a cell
`c.head >= k` before halting on every `n >= 2^(k - 1)` (and `c.head >= Nat.log2 n + 1` at
every input length `n >= 1`, for arbitrary `T`) (`all_scale_uniform_head_excursion_and_log2_bounds`). -/
theorem all_scale_uniform_head_excursion_and_log2_bounds :
    (forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat} {k : Nat},
      Computes M f T -> 1 ≤ k -> AllDyadicResiduesFlip k f ->
      forall n : Nat, 2 ^ (k - 1) ≤ n ->
        exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ (k : Int) ≤ c.head) ∧
    (forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat},
      Computes M f T ->
      (forall k : Nat, 1 ≤ k -> AllDyadicResiduesFlip k f) ->
      forall n : Nat, 1 ≤ n ->
        exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ ((n.log2 + 1 : Nat) : Int) ≤ c.head) := by
  have hscale : forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat} {k : Nat},
      Computes M f T -> 1 ≤ k -> AllDyadicResiduesFlip k f ->
      forall n : Nat, 2 ^ (k - 1) ≤ n ->
        exists s : Nat, s < T n ∧ exists c : Cfg M, M.run n s = .inr c ∧ (k : Int) ≤ c.head := by
    intro M f T k hM _hk hflip n hn
    have hstep_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    obtain ⟨c1, c2, hc1, hc2, hne⟩ := hflip (n % 2 ^ k) (Nat.mod_lt n hstep_pos)
    let r1 := c1 * 2 ^ k + n % 2 ^ k
    let r2 := c2 * 2 ^ k + n % 2 ^ k
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hr1_ge : 2 ^ (k - 1) ≤ r1 := by
      have hm : 1 * 2 ^ k ≤ c1 * 2 ^ k := Nat.mul_le_mul_right _ hc1
      dsimp only [r1]; omega
    have hr2_ge : 2 ^ (k - 1) ≤ r2 := by
      have hm : 1 * 2 ^ k ≤ c2 * 2 ^ k := Nat.mul_le_mul_right _ hc2
      dsimp only [r2]; omega
    have hmod1 : r1 % 2 ^ k = n % 2 ^ k := by
      dsimp only [r1]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt n hstep_pos)]
    have hmod2 : r2 % 2 ^ k = n % 2 ^ k := by
      dsimp only [r2]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt n hstep_pos)]
    exact head_ge_of_mod_two_pow_ne_as hM hr1_ge hr2_ge hn (hmod1.trans hmod2.symm) hmod1 hne
  refine ⟨@hscale, ?_⟩
  intro M f T hM hall n hn1
  let k := n.log2 + 1
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hpow : 2 ^ (k - 1) ≤ n := by
    have hsub : k - 1 = n.log2 := by dsimp only [k]; omega
    rw [hsub]; exact Nat.log2_self_le (by omega)
  exact hscale hM hk1 (hall k hk1) n hpow

/-! ### 4. All-Scale Multi-Cut Crossing Conservation and `k * L <= T n` Step Bounds (Headline 4) -/

def crossesCutAs (b h1 h2 : Int) : Bool :=
  (decide (h1 ≤ b) && decide (b + 1 ≤ h2)) || (decide (h2 ≤ b) && decide (b + 1 ≤ h1))

def cutCrossingsAs {M : Machine} (b : Int) : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c =>
    match c.step with
    | .inl _ => 0
    | .inr c' => (if crossesCutAs b c.head c'.head then 1 else 0) + cutCrossingsAs b t c'

private def noDupAs {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ noDupAs xs

private def sumNatAs : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNatAs xs

private theorem sumNatAs_const : forall (xs : List Int) (c : Nat), sumNatAs (xs.map (fun _ => c)) = xs.length * c
  | [], _ => by simp [sumNatAs]
  | _ :: xs, c => by
    dsimp only [List.map, sumNatAs, List.length]
    rw [sumNatAs_const xs c, Nat.succ_mul]; omega

private theorem sumNatAs_le_map_mem (f g : Int -> Nat) :
    forall (xs : List Int), (forall x, x ∈ xs -> f x ≤ g x) -> sumNatAs (xs.map f) ≤ sumNatAs (xs.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    dsimp only [List.map, sumNatAs]
    have h1 := h x List.mem_cons_self
    have h2 := sumNatAs_le_map_mem f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem sumNatAs_map_add (f g : Int -> Nat) :
    forall xs : List Int, sumNatAs (xs.map (fun x => f x + g x)) = sumNatAs (xs.map f) + sumNatAs (xs.map g)
  | [] => rfl
  | x :: xs => by
    dsimp only [List.map, sumNatAs]
    rw [sumNatAs_map_add f g xs]; omega

private theorem crossesCutAs_unique {b1 b2 h1 h2 : Int} (hstep : h1 - 1 ≤ h2 ∧ h2 ≤ h1 + 1)
    (hc1 : crossesCutAs b1 h1 h2 = true) (hc2 : crossesCutAs b2 h1 h2 = true) : b1 = b2 := by
  unfold crossesCutAs at hc1 hc2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
  omega

private theorem sum_crossesCutAs_zero :
    forall (bs : List Int) {h1 h2 : Int}, (forall b, b ∈ bs -> crossesCutAs b h1 h2 = false) ->
      sumNatAs (bs.map (fun b => if crossesCutAs b h1 h2 then 1 else 0)) = 0
  | [], _, _, _ => rfl
  | b :: bs, h1, h2, hfalse => by
    dsimp only [List.map, sumNatAs]
    have hb0 : ¬ (crossesCutAs b h1 h2 = true) := by rw [hfalse b List.mem_cons_self]; decide
    rw [ite_eq_right hb0, Nat.zero_add]
    exact sum_crossesCutAs_zero bs (fun x hx => hfalse x (List.mem_cons_of_mem b hx))

private theorem sum_crossesCutAs_le_one {h1 h2 : Int} (hstep : h1 - 1 ≤ h2 ∧ h2 ≤ h1 + 1) :
    forall (bs : List Int), noDupAs bs ->
      sumNatAs (bs.map (fun b => if crossesCutAs b h1 h2 then 1 else 0)) ≤ 1
  | [], _ => Nat.zero_le 1
  | b :: bs, ⟨hna, hnd⟩ => by
    dsimp only [List.map, sumNatAs]
    by_cases hc : crossesCutAs b h1 h2 = true
    · rw [ite_eq_left hc]
      have hz := sum_crossesCutAs_zero bs (h1 := h1) (h2 := h2) (fun x hx => by
        cases hcx : crossesCutAs x h1 h2
        · rfl
        · have hbx := crossesCutAs_unique hstep hc hcx
          subst hbx; exact False.elim (hna hx))
      rw [hz]; omega
    · rw [ite_eq_right hc]
      have ih := sum_crossesCutAs_le_one hstep bs hnd
      omega

private theorem sum_cutCrossingsAs_le_steps {M : Machine} (bs : List Int) (hnd : noDupAs bs) :
    forall (t : Nat) (c : Cfg M), sumNatAs (bs.map (fun b => cutCrossingsAs b t c)) ≤ t
  | 0, c => by
    have heq : bs.map (fun b => cutCrossingsAs b 0 c) = bs.map (fun _ => 0) := by
      congr 1
    rw [heq, sumNatAs_const]; omega
  | t + 1, c => by
    cases hstep : c.step with
    | inl _ =>
      have heq : bs.map (fun b => cutCrossingsAs b (t + 1) c) = bs.map (fun _ => 0) := by
        congr 1; funext b; dsimp only [cutCrossingsAs]; rw [hstep]
      rw [heq, sumNatAs_const]; omega
    | inr c' =>
      have heq : bs.map (fun b => cutCrossingsAs b (t + 1) c) =
          bs.map (fun b => (if crossesCutAs b c.head c'.head then 1 else 0) + cutCrossingsAs b t c') := by
        congr 1; funext b; dsimp only [cutCrossingsAs]; rw [hstep]
      rw [heq, sumNatAs_map_add]
      have hbnd : c.head - 1 ≤ c'.head ∧ c'.head ≤ c.head + 1 := by
        unfold Cfg.step at hstep
        cases hdel : M.δ c.state (c.tape c.head) with
        | inl _ => rw [hdel] at hstep; nomatch hstep
        | inr triple =>
          rcases triple with ⟨p, a, d⟩
          rw [hdel] at hstep
          injection hstep with hcfg
          have hh : c'.head = d.apply c.head := by rw [← hcfg]
          rw [hh]; exact Rule30Problem3Bounds.move_apply_bounds d c.head
      have h1 := sum_crossesCutAs_le_one hbnd bs hnd
      have h2 := sum_cutCrossingsAs_le_steps bs hnd t c'
      omega

private theorem noDupAs_append {α : Type} : forall (l1 l2 : List α),
    noDupAs l1 -> noDupAs l2 -> (forall x, x ∈ l1 -> x ∉ l2) -> noDupAs (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, ⟨hna, h1⟩, h2, hdisj => by
    refine ⟨fun hmem => ?_, noDupAs_append l1 l2 h1 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hmem with hm1 | hm2
    · exact hna hm1
    · exact hdisj a List.mem_cons_self hm2

private theorem noDupAs_int_range : forall k : Nat, noDupAs ((List.range k).map Int.ofNat)
  | 0 => trivial
  | k + 1 => by
    rw [List.range_succ, List.map_append]
    refine noDupAs_append _ _ (noDupAs_int_range k) ⟨(fun h => nomatch h), trivial⟩ (fun a ha hb => ?_)
    rcases List.mem_map.mp ha with ⟨i, hi_eq⟩
    have hi : i ∈ List.range k := hi_eq.1
    have heq : Int.ofNat i = Int.ofNat k := hi_eq.2.trans (List.mem_singleton.mp hb)
    have hik : i = k := Int.ofNat.inj heq
    have hilt : i < k := List.mem_range.mp hi
    omega

/-- All-scale multi-cut crossing conservation and `k * L <= T n` step lower bound: at each step,
a Turing machine head crosses at most one integer cut `b = min c.head c'.head`; hence if `M`
crosses every cut `0, 1, ..., k - 1` at least `L` times on input `n` within `T n` steps, then
`k * L <= T n` for every `k : Nat` (`all_scale_multi_cut_crossings_le_steps`). -/
theorem all_scale_multi_cut_crossings_le_steps {M : Machine} {T : Nat -> Nat}
    (n k L : Nat)
    (hcuts : forall j : Nat, j < k -> L ≤ cutCrossingsAs (j : Int) (T n) (M.init n)) :
    k * L ≤ T n := by
  let bs := (List.range k).map Int.ofNat
  have hlen : bs.length = k := by simp [bs]
  have hsum := sum_cutCrossingsAs_le_steps bs (noDupAs_int_range k) (T n) (M.init n)
  have hlow : sumNatAs (bs.map (fun _ => L)) ≤ sumNatAs (bs.map (fun b => cutCrossingsAs b (T n) (M.init n))) := by
    refine sumNatAs_le_map_mem _ _ bs (fun b hmem => ?_)
    rcases List.mem_map.mp hmem with ⟨j, hj_eq⟩
    rw [← hj_eq.2]
    exact hcuts j (List.mem_range.mp hj_eq.1)
  rw [sumNatAs_const, hlen] at hlow
  omega

end Ruliology.CellularAutomata.Rule30AllScaleUniformAndLogBounds
