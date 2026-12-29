module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder
public import Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy

/-!
# Sideways OR-Gate Path Sensitization and the Strip-Channel Gap

This module analyzes the sideways eastward extension problem for Rule 30 as a Boolean OR-gate
path-sensitization constraint and establishes a width-`4` five-white obstruction and exponential
asymptotic separation between the finite-width eastern strip observers `EasternStripObs K` and the
full-line channel `GenuineEasternObs` of `Rule30EasternChannelAndEntropy` on alternating center
words `Rule30ZeroBoundaryBarriers.altWord n = (01)^n`.

1. Sideways `OR2`-gate path-sensitization trichotomy and constructive extension enumeration:
   - Stepping eastward from a column pair `(u, v)` to column `w` over `T` ticks under
     `Rule30Jen.rule p q r = xor p (q || r)` imposes `u[t] = xor v[t + 1] (v[t] || w[t])`
     (`ValidEastwardStep u v T w`, with out-of-range indices padded by `false` via `getD ... false`).
     Each tick `t` falls into one of three regimes (`EastwardGateRegime`): `sensitizedBuffer`
     (`v[t] = false`, forcing `w[t] = xor u[t] v[t + 1]`), `maskedFreeBit` (`v[t] = true` and
     `xor u[t] v[t + 1] = true`, admitting both bits for `w[t]`), and `unsatGateConflict`
     (`v[t] = true` and `xor u[t] v[t + 1] = false`, unsatisfiable).
   - Proves the tick-level equivalence (`eastward_tick_eq_iff_regime`), depth-1 westward
     left-inverse reconstruction (`westwardStep`, `westwardStep_left_inverse`, paralleling
     `Rule30AlternatingPreimageSync.inverse`), the partition identity
     `sensitizedCount + maskedFreeCount + conflictCount = T` (`regime_count_partition`), and a
     duplicate-free constructive enumerator `eastwardExtensions u v T` (`eastwardExtensions_nodup`,
     `mem_eastwardExtensions_iff`) of exact cardinality
     `if conflictCount u v T = 0 then 2 ^ maskedFreeCount u v T else 0`
     (`eastwardExtensions_length`, `validEastwardStep_exists_iff_conflictCount_zero`), contrasting
     column-to-column masked-gate freedom with the finite driven-east fiber doubling of
     `Rule30OddBlackMetallicCapacity.black_tick_fiber_doubling_and_image`.
   - Instantiates the law on every `Rule30CoincidentForks.IsR30` spacetime array, every
     `Rule30Realization.evol x` history, and the single-seed evolution `Rule30Jen.cell`
     (`isR30_col_mem_eastwardExtensions`, `isR30_conflictCount_zero`,
     `evol_col_mem_eastwardExtensions`, `singleton_col_mem_eastwardExtensions`).

2. Exact `K = 1, 2, 3` Fibonacci plateau versus minimal width-`4` five-white exclusion on
   `Rule30ZeroBoundaryBarriers.altWord n`:
   - On `altWord n = (01)^n`, the finite-width eastern strip observer `EasternStripObs K` is
     characterized via a general width-`K` subset-mask transition construction and the partial-DFA
     enumerator `dfaWords`.
   - For every `K` with `1 ≤ K ≤ 3`, every `n : Nat`, and every `m : List Bool`,
     `EasternStripObs K (altWord n) m ↔ m ∈ altFibWords n`
     (`easternStripObs_altWord_iff_mem_altFibWords`), where `altFibWords n` enumerates without
     duplicates the `Rule30PeriodTwoLadder.fib (n + 2)` words of length `2 * n` with `true` at odd
     ticks and no two consecutive `true`s at even ticks (`altFibWords_nodup`, `altFibWords_length`,
     `mem_altFibWords_iff`). This contrasts with the all-`K ≥ 1` collapse on `0^n` in
     `Rule30EasternChannelAndEntropy` and compares with the `n + 1` and metallic automaton counts in
     `Rule30PeriodicClockFork.words_multiPulse_exact_and_metallic`, `Rule30OneColumnCapacity`, and
     the alternating-arrival analysis in `Rule30AlternatingArrivals`.
   - At width `K = 4`, a six-mask subset transition (`0xffff`, `0x5515`, `0x3797`, `0x2787`,
     `0x2383`, `0x2282`) proves `EasternStripObs 4 (altWord n) m ↔ m ∈ altGap5Words n`
     (`easternStripObs_four_altWord_iff_mem_altGap5Words`), excluding five consecutive even `false`
     ticks (`altGap5Words_no_five_even_false`). In particular `altWord 5` is admitted at `K = 3`
     (`easternStripObs_three_altWord_five`) and excluded at `K = 4`
     (`not_easternStripObs_four_altWord_five`) and in full-line evolutions
     (`not_genuineEasternObs_altWord_five`), yielding
     `easternStripObs_four_altWord_subset_altGap5Words` and
     `genuineEasternObs_altWord_mem_altGap5Words`.

3. Exponential asymptotic separation between `GenuineEasternObs` and `EasternStripObs K` (`1 ≤ K ≤ 3`):
   - Proves `8 ^ n ≤ (altFibWords n).length * 5 ^ n` (`eight_pow_le_altFibWords_mul_five_pow`) and
     `(altGap5Words n).length * 12 ^ n ≤ 2 * 19 ^ n` (`altGap5Words_mul_twelve_pow_le`), combining
     them into `genuineEasternObs_altWord_exponential_separation`: for every `n : Nat`, every
     `1 ≤ K ≤ 3`, and every duplicate-free list `L` of `GenuineEasternObs (altWord n)` observations,
     there is a duplicate-free list `S` of `EasternStripObs K (altWord n)` observations satisfying
     `L.length * 96 ^ n ≤ 2 * S.length * 95 ^ n`.

Whereas `Rule30NoBeat.alternating_never_settles` (and `Rule30NoBeatComplete`) shows no 2-periodic
white-tick neighbor response survives at strip width `4` on `(10)^∞`, this module characterizes
the full (periodic and non-periodic) observation sets `EasternStripObs K (altWord n)`
(`fib (n + 2)` for `1 ≤ K ≤ 3` and the 6-state `altGap5Words n` excluding `altWord 5` at `K = 4`)
and proves the `(95 / 96) ^ n` full-line rate separation.

Rule 30 Prize Problems 1 to 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SidewaysOrSensitization

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30CoincidentForks
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (altWord altWord_length)
open Ruliology.CellularAutomata.Rule30PeriodTwoLadder (fib)
open Ruliology.CellularAutomata.Rule30EasternChannelAndEntropy

/-! ## Section 1: Sideways OR2-Gate Path-Sensitization Trichotomy and Eastward Extensions -/

/-- Three-way Boolean-circuit classification of `u_t = xor v_{t+1} (v_t || w_t)` at a single tick. -/
inductive EastwardGateRegime where
  | sensitizedBuffer
  | maskedFreeBit
  | unsatGateConflict
  deriving DecidableEq, Repr

/-- Single-tick gate regime determined by `(u_t, v_t, v_{t+1})`. -/
def gateRegime (u_t v_t v_t1 : Bool) : EastwardGateRegime :=
  if !v_t then .sensitizedBuffer else if xor u_t v_t1 then .maskedFreeBit else .unsatGateConflict

/-- Gate regime at tick `t` for column pair `(u, v)`. -/
def eastwardGateRegime (u v : List Bool) (t : Nat) : EastwardGateRegime :=
  gateRegime (u.getD t false) (v.getD t false) (v.getD (t + 1) false)

/-- Column `w` of length `T` is a valid eastward Rule 30 extension of `(u, v)` over `0 .. T - 1`.
Indices beyond `u.length` or `v.length` are padded with `false` via `getD ... false`. -/
def ValidEastwardStep (u v : List Bool) (T : Nat) (w : List Bool) : Prop :=
  w.length = T ∧
  ∀ t, t < T → u.getD t false = xor (v.getD (t + 1) false) (v.getD t false || w.getD t false)

/-- Tick-level characterization of the sideways Rule 30 equation by `gateRegime`. -/
theorem eastward_tick_eq_iff_regime (u_t v_t v_t1 w_t : Bool) :
    u_t = xor v_t1 (v_t || w_t) ↔
      match gateRegime u_t v_t v_t1 with
      | .sensitizedBuffer => w_t = xor u_t v_t1
      | .maskedFreeBit => True
      | .unsatGateConflict => False := by
  cases u_t <;> cases v_t <;> cases v_t1 <;> cases w_t <;> simp [gateRegime]

private theorem rule_eq_iff_left_xor (a b c d : Bool) :
    rule a b c = d ↔ a = xor d (b || c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Depth-1 westward left-inverse step recovering column `u` from `(v, w)` over `T` ticks,
paralleling `Rule30AlternatingPreimageSync.inverse`. -/
def westwardStep (v w : List Bool) (T : Nat) : List Bool :=
  (List.range T).map fun t => xor (v.getD (t + 1) false) (v.getD t false || w.getD t false)

/-- Depth-1 westward left-inverse recovery: any valid eastward extension `w` of `(u, v)` over `T`
ticks uniquely recovers `u.take T` via `westwardStep v w T`. -/
theorem westwardStep_left_inverse (u v w : List Bool) (T : Nat)
    (hu : T ≤ u.length) (hvalid : ValidEastwardStep u v T w) :
    westwardStep v w T = u.take T := by
  apply List.ext_getElem
  · simp [westwardStep, Nat.min_eq_left hu]
  · intro t ht1 _
    have ht : t < T := by simpa [westwardStep] using ht1
    simp only [westwardStep, List.getElem_map, List.getElem_range, List.getElem_take]
    exact (hvalid.2 t ht).symm.trans (by simp [List.getD_eq_getElem?_getD, show t < u.length by omega])

/-- Count of ticks `t < T` in a given `EastwardGateRegime`. -/
def countRegime (r : EastwardGateRegime) (u v : List Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countRegime r u v t + if eastwardGateRegime u v t = r then 1 else 0

/-- Number of sensitized-buffer ticks (`v[t] = false`) among `0 .. T - 1`. -/
def sensitizedCount (u v : List Bool) (T : Nat) : Nat := countRegime .sensitizedBuffer u v T

/-- Number of masked free-bit ticks (`v[t] = true ∧ xor u[t] v[t+1] = true`) among `0 .. T - 1`. -/
def maskedFreeCount (u v : List Bool) (T : Nat) : Nat := countRegime .maskedFreeBit u v T

/-- Number of unsatisfiable gate-conflict ticks (`v[t] = true ∧ xor u[t] v[t+1] = false`). -/
def conflictCount (u v : List Bool) (T : Nat) : Nat := countRegime .unsatGateConflict u v T

/-- Partition conservation across the three sideways gate regimes over `T` ticks. -/
theorem regime_count_partition (u v : List Bool) (T : Nat) :
    sensitizedCount u v T + maskedFreeCount u v T + conflictCount u v T = T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [sensitizedCount, maskedFreeCount, conflictCount, countRegime] at ih ⊢
    cases eastwardGateRegime u v t <;> simp <;> omega

/-- Constructive duplicate-free enumerator of all valid length-`T` eastward extensions of `(u, v)`. -/
def eastwardExtensions (u v : List Bool) : Nat → List (List Bool)
  | 0 => [[]]
  | t + 1 =>
    let prev := eastwardExtensions u v t
    match eastwardGateRegime u v t with
    | .sensitizedBuffer => prev.map (· ++ [xor (u.getD t false) (v.getD (t + 1) false)])
    | .maskedFreeBit => prev.map (· ++ [false]) ++ prev.map (· ++ [true])
    | .unsatGateConflict => []

private theorem nodup_map_snoc {l : List (List Bool)} (hl : l.Nodup) (b : Bool) :
    (l.map (· ++ [b])).Nodup :=
  Rule30Jen.nodup_map_of_inj _ hl (fun _ _ _ _ hxy => List.append_inj_left' hxy rfl)

/-- All enumerated eastward extensions are pairwise distinct. -/
theorem eastwardExtensions_nodup (u v : List Bool) (T : Nat) :
    (eastwardExtensions u v T).Nodup := by
  induction T with
  | zero => simp [eastwardExtensions]
  | succ t ih =>
    simp only [eastwardExtensions]
    cases eastwardGateRegime u v t
    · exact nodup_map_snoc ih _
    · rw [List.nodup_append]
      refine ⟨nodup_map_snoc ih false, nodup_map_snoc ih true, fun x hx y hy hxy => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact Bool.false_ne_true (List.cons.inj (List.append_inj_right' hxy rfl)).1
    · exact List.nodup_nil

private theorem validEastwardStep_snoc_iff (u v w' : List Bool) (t : Nat) (b : Bool) :
    ValidEastwardStep u v (t + 1) (w' ++ [b]) ↔
      ValidEastwardStep u v t w' ∧
        u.getD t false = xor (v.getD (t + 1) false) (v.getD t false || b) := by
  constructor
  · rintro ⟨hlen, hstep⟩
    have hw' : w'.length = t := by simp at hlen; omega
    refine ⟨⟨hw', fun i hi => ?_⟩, ?_⟩
    · have h := hstep i (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hw' ▸ hi)] using h
    · have h := hstep t (Nat.lt_succ_self t)
      simpa [List.getD_eq_getElem?_getD, ← hw'] using h
  · rintro ⟨⟨hw', hstep⟩, hlast⟩
    refine ⟨by simp [hw'], fun i hi => ?_⟩
    by_cases hit : i < t
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hw' ▸ hit)] using hstep i hit
    · have hieq : i = t := by omega
      subst i
      simpa [List.getD_eq_getElem?_getD, ← hw'] using hlast

private theorem list_eq_take_append_getD (w : List Bool) (t : Nat) (hlen : w.length = t + 1) :
    w = w.take t ++ [w.getD t false] := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 _
  by_cases hit : i < t
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · have hieq : i = t := by omega
    subst i
    rw [List.getElem_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, hlen]

/-- Soundness and completeness of `eastwardExtensions u v T`: `w ∈ eastwardExtensions u v T` if
and only if `ValidEastwardStep u v T w`. -/
theorem mem_eastwardExtensions_iff (u v : List Bool) (T : Nat) (w : List Bool) :
    w ∈ eastwardExtensions u v T ↔ ValidEastwardStep u v T w := by
  induction T generalizing w with
  | zero =>
    simp only [eastwardExtensions, List.mem_singleton, ValidEastwardStep]
    exact ⟨fun h => h ▸ ⟨rfl, fun _ ht => by omega⟩, fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | succ t ih =>
    constructor
    · intro hmem
      simp only [eastwardExtensions] at hmem
      cases hreg : eastwardGateRegime u v t <;> rw [hreg] at hmem
      · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hmem
        have hreg' : gateRegime (u.getD t false) (v.getD t false) (v.getD (t + 1) false) =
            .sensitizedBuffer := hreg
        exact (validEastwardStep_snoc_iff u v w' t _).mpr
          ⟨(ih w').mp hw', (eastward_tick_eq_iff_regime _ _ _ _).mpr (by rw [hreg'])⟩
      · have hreg' : gateRegime (u.getD t false) (v.getD t false) (v.getD (t + 1) false) =
            .maskedFreeBit := hreg
        rw [List.mem_append] at hmem
        rcases hmem with hmem | hmem <;>
        · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hmem
          exact (validEastwardStep_snoc_iff u v w' t _).mpr
            ⟨(ih w').mp hw', (eastward_tick_eq_iff_regime _ _ _ _).mpr (by rw [hreg']; trivial)⟩
      · cases hmem
    · intro hvalid
      have hw_eq := list_eq_take_append_getD w t hvalid.1
      rw [hw_eq] at hvalid ⊢
      obtain ⟨hw'_valid, hlast⟩ := (validEastwardStep_snoc_iff u v (w.take t) t (w.getD t false)).mp hvalid
      have hw'_mem := (ih (w.take t)).mpr hw'_valid
      have htick := (eastward_tick_eq_iff_regime _ _ _ _).mp hlast
      simp only [eastwardExtensions]
      cases hreg : eastwardGateRegime u v t
      · have hreg' : gateRegime (u.getD t false) (v.getD t false) (v.getD (t + 1) false) =
            .sensitizedBuffer := hreg
        rw [hreg'] at htick
        rw [htick]
        exact List.mem_map.mpr ⟨w.take t, hw'_mem, rfl⟩
      · rw [List.mem_append]
        cases w.getD t false
        · exact Or.inl (List.mem_map.mpr ⟨w.take t, hw'_mem, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨w.take t, hw'_mem, rfl⟩)
      · have hreg' : gateRegime (u.getD t false) (v.getD t false) (v.getD (t + 1) false) =
            .unsatGateConflict := hreg
        rw [hreg'] at htick
        exact False.elim htick

/-- Exact extension-count law: if `conflictCount u v T = 0`, there are `2 ^ maskedFreeCount u v T`
valid eastward extensions; otherwise `0`. -/
theorem eastwardExtensions_length (u v : List Bool) (T : Nat) :
    (eastwardExtensions u v T).length =
      if conflictCount u v T = 0 then 2 ^ maskedFreeCount u v T else 0 := by
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [eastwardExtensions, conflictCount, maskedFreeCount, countRegime] at ih ⊢
    have htri : eastwardGateRegime u v t = .sensitizedBuffer ∨
        eastwardGateRegime u v t = .maskedFreeBit ∨
        eastwardGateRegime u v t = .unsatGateConflict := by cases eastwardGateRegime u v t <;> simp
    rcases htri with hreg | hreg | hreg
    · simp only [hreg, List.length_map, reduceCtorEq, ↓reduceIte, Nat.add_zero]; exact ih
    · simp only [hreg, List.length_append, List.length_map, reduceCtorEq, ↓reduceIte, Nat.add_zero]
      rw [ih]
      by_cases hc : countRegime .unsatGateConflict u v t = 0
      · simp only [hc, ↓reduceIte, Nat.pow_succ]; omega
      · simp only [hc, ↓reduceIte]
    · simp only [hreg, List.length_nil, ↓reduceIte,
        show countRegime .unsatGateConflict u v t + 1 ≠ 0 by omega]

/-- Satisfiability criterion for one eastward step: a valid extension exists iff `conflictCount = 0`. -/
theorem validEastwardStep_exists_iff_conflictCount_zero (u v : List Bool) (T : Nat) :
    (∃ w, ValidEastwardStep u v T w) ↔ conflictCount u v T = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    have hmem := (mem_eastwardExtensions_iff u v T w).mpr hw
    have hne : (eastwardExtensions u v T).length ≠ 0 := fun h0 => by
      rw [List.eq_nil_of_length_eq_zero h0] at hmem; cases hmem
    rw [eastwardExtensions_length] at hne
    by_cases hc : conflictCount u v T = 0
    · exact hc
    · simp [hc] at hne
  · intro hc
    have hpos : 0 < (eastwardExtensions u v T).length := by
      rw [eastwardExtensions_length, ite_eq_left hc]; exact Nat.pow_pos (by decide : 0 < 2)
    cases hlist : eastwardExtensions u v T with
    | nil => simp [hlist] at hpos
    | cons w _ => exact ⟨w, (mem_eastwardExtensions_iff u v T w).mp (hlist ▸ List.mem_cons_self)⟩

/-- Length-`T` temporal prefix of column `p` in a spacetime array `X : Nat → Int → Bool`. -/
def colPrefix (X : Nat → Int → Bool) (p : Int) (T : Nat) : List Bool :=
  (List.range T).map fun t => X t p

/-- In every locally Rule 30 spacetime array `IsR30 X`, column `p + 1` satisfies
`ValidEastwardStep` over columns `(p - 1, p)`. -/
theorem isR30_validEastwardStep {X : Nat → Int → Bool} (hX : IsR30 X) (p : Int) (T : Nat) :
    ValidEastwardStep (colPrefix X (p - 1) T) (colPrefix X p (T + 1)) T (colPrefix X (p + 1) T) := by
  refine ⟨by simp [colPrefix], fun t ht => ?_⟩
  simp only [colPrefix, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range ht, List.getElem?_range (by omega : t + 1 < T + 1),
    List.getElem?_range (by omega : t < T + 1), Option.map_some, Option.getD_some]
  exact (rule_eq_iff_left_xor _ _ _ _).mp (hX t p).symm

/-- In every `IsR30 X`, column `p + 1` belongs to `eastwardExtensions` of `(p - 1, p)`. -/
theorem isR30_col_mem_eastwardExtensions {X : Nat → Int → Bool} (hX : IsR30 X) (p : Int) (T : Nat) :
    colPrefix X (p + 1) T ∈ eastwardExtensions (colPrefix X (p - 1) T) (colPrefix X p (T + 1)) T :=
  (mem_eastwardExtensions_iff _ _ _ _).mpr (isR30_validEastwardStep hX p T)

/-- In every `IsR30 X`, adjacent column pairs `(p - 1, p)` have zero eastward gate conflicts. -/
theorem isR30_conflictCount_zero {X : Nat → Int → Bool} (hX : IsR30 X) (p : Int) (T : Nat) :
    conflictCount (colPrefix X (p - 1) T) (colPrefix X p (T + 1)) T = 0 :=
  (validEastwardStep_exists_iff_conflictCount_zero _ _ _).mp
    ⟨colPrefix X (p + 1) T, isR30_validEastwardStep hX p T⟩

/-- Specialization to arbitrary initial configurations `Rule30Realization.evol x`. -/
theorem evol_col_mem_eastwardExtensions (x : Int → Bool) (p : Int) (T : Nat) :
    colPrefix (evol x) (p + 1) T ∈
      eastwardExtensions (colPrefix (evol x) (p - 1) T) (colPrefix (evol x) p (T + 1)) T :=
  isR30_col_mem_eastwardExtensions (fun _ _ => rfl) p T

/-- Specialization to the official single-seed Rule 30 evolution `Rule30Jen.cell` (column `0` is
`Rule30Prize.center`). -/
theorem singleton_col_mem_eastwardExtensions (p : Int) (T : Nat) :
    colPrefix cell (p + 1) T ∈
      eastwardExtensions (colPrefix cell (p - 1) T) (colPrefix cell p (T + 1)) T :=
  isR30_col_mem_eastwardExtensions (fun _ _ => rfl) p T

/-! ## Section 2: Exact K = 1, 2, 3 Fibonacci Plateau vs Width-4 Five-White Exclusion -/

private def altFun (t : Nat) : Bool := decide (t % 2 = 1)

private theorem getD_altWord (n i : Nat) (hi : i < 2 * n) :
    (altWord n).getD i false = altFun i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      change (altWord n).getD i false = _
      rw [ih i (by omega)]; simp only [altFun, show (i + 2) % 2 = i % 2 by omega]

private def expandEvenBits : List Bool → List Bool
  | [] => []
  | b :: bs => b :: true :: expandEvenBits bs

private def evenBits : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b :: _ :: rest => b :: evenBits rest

private theorem expandEvenBits_length (bs : List Bool) :
    (expandEvenBits bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [expandEvenBits, List.length_cons, ih]; omega

private theorem expandEvenBits_getElem_even (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    (expandEvenBits bs)[2 * k]'(by rw [expandEvenBits_length]; omega) = bs[k] := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons _ bs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa [expandEvenBits, show 2 * (k + 1) = 2 * k + 2 by omega] using ih k (by simp at hk; omega)

private theorem expandEvenBits_getElem_odd (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    (expandEvenBits bs)[2 * k + 1]'(by rw [expandEvenBits_length]; omega) = true := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons _ bs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simpa [expandEvenBits, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using
        ih k (by simp at hk; omega)

private theorem evenBits_length_of_two_mul : ∀ (n : Nat) (m : List Bool),
    m.length = 2 * n → (evenBits m).length = n
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | _ + 1, [_], h => by simp at h; omega
  | n + 1, _ :: _ :: rest, h => by
    simp only [evenBits, List.length_cons, evenBits_length_of_two_mul n rest (by simp at h; omega)]

private theorem expandEvenBits_evenBits : ∀ (n : Nat) (m : List Bool),
    m.length = 2 * n →
    (∀ k (hk : 2 * k + 1 < m.length), m[2 * k + 1] = true) →
    expandEvenBits (evenBits m) = m
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => by simp at h
  | _ + 1, [], h, _ => by simp at h
  | _ + 1, [_], h, _ => by simp at h; omega
  | n + 1, _ :: c :: rest, h, hodd => by
    have hc : c = true := by simpa using hodd 0 (by simp)
    subst hc
    simp only [evenBits, expandEvenBits, List.cons.injEq, true_and]
    exact expandEvenBits_evenBits n rest (by simp at h; omega) (fun k hk => by
      simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using hodd (k + 1) (by simp; omega))

/-! ### General width-`K` strip-state bitmask engine -/

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l a, P l → P (l ++ [a])) : ∀ l, P l := by
  suffices ∀ n (l : List α), l.length = n → P l from fun l => this l.length l rfl
  intro n
  induction n with
  | zero => intro l hl; exact List.eq_nil_of_length_eq_zero hl ▸ hnil
  | succ n ih =>
    intro l hl
    have hlast : l = l.take n ++ [l[n]'(by omega)] := by
      apply List.ext_getElem (by simp [hl])
      intro i hi1 _
      by_cases hin : i < n
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · have hieq : i = n := by omega
        subst i; rw [List.getElem_append_right (by simp; omega)]; simp [hl]
    rw [hlast]
    exact hsnoc (l.take n) (l[n]'(by omega)) (ih (l.take n) (by simp [hl]))

private theorem testBit_one_shiftLeft (z y : Nat) : (1 <<< z).testBit y = decide (y = z) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : y = z <;> simp [h, Ne.symm]

private def encodeBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => encodeBits f k ||| if f (k + 1) then 1 <<< k else 0

private theorem encodeBits_lt (f : Nat → Bool) : ∀ K, encodeBits f K < 2 ^ K
  | 0 => by show 0 < 1; decide
  | k + 1 => by
    have ih := encodeBits_lt f k
    have h2 : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0 < 2) (n := k); omega
    simp only [encodeBits]
    cases f (k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.or_zero]; omega
    · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.or_lt_two_pow (by omega) h2

private theorem testBit_eq_false_of_lt_two_pow {x K j : Nat} (hx : x < 2 ^ K) (hj : K ≤ j) :
    x.testBit j = false := by
  simp [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj))]

private theorem testBit_encodeBits (f : Nat → Bool) :
    ∀ K j, j < K → (encodeBits f K).testBit j = f (j + 1)
  | 0, _, hj => by omega
  | k + 1, j, hj => by
    simp only [encodeBits, Nat.testBit_or]
    cases hf : f (k + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false]
      by_cases hjk : j < k
      · exact testBit_encodeBits f k j hjk
      · have hjeq : j = k := by omega
        subst j; rw [hf, testBit_eq_false_of_lt_two_pow (encodeBits_lt f k) (Nat.le_refl k)]
    · simp only [↓reduceIte, testBit_one_shiftLeft]
      by_cases hjk : j < k
      · simp only [show j ≠ k by omega, decide_false, Bool.or_false]
        exact testBit_encodeBits f k j hjk
      · have hjeq : j = k := by omega
        subst j; simp [hf]

private theorem encodeBits_congr {f g : Nat → Bool} :
    ∀ K, (∀ i, 1 ≤ i → i ≤ K → f i = g i) → encodeBits f K = encodeBits g K
  | 0, _ => rfl
  | k + 1, h => by
    simp only [encodeBits]
    rw [encodeBits_congr k (fun i h1 h2 => h i h1 (by omega)), h (k + 1) (by omega) (Nat.le_refl _)]

private theorem encodeBits_testBit (x K : Nat) (hx : x < 2 ^ K) :
    encodeBits (fun i => x.testBit (i - 1)) K = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < K
  · rw [testBit_encodeBits _ K j hj, Nat.add_sub_cancel]
  · rw [testBit_eq_false_of_lt_two_pow (encodeBits_lt _ K) (by omega),
      testBit_eq_false_of_lt_two_pow hx (by omega)]

private def stripStepBit (K : Nat) (cBit : Bool) (x : Nat) (eBit : Bool) (j : Nat) : Bool :=
  rule (if j = 0 then cBit else x.testBit (j - 1)) (x.testBit j)
    (if j + 1 < K then x.testBit (j + 1) else eBit)

private def stripStepState (K : Nat) (cBit : Bool) (x : Nat) (eBit : Bool) : Nat :=
  encodeBits (fun i => stripStepBit K cBit x eBit (i - 1)) K

private def stripTwoStep (K : Nat) (x : Nat) (e0 e1 : Bool) : Nat :=
  stripStepState K true (stripStepState K false x e0) e1

private def stripState (K : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) : Nat :=
  encodeBits (fun i => stripEvol K cExt e s₀ t i) K

private theorem stripEvol_zero_col' (K : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) :
    stripEvol K cExt e s₀ t 0 = cExt t := by cases t <;> simp [stripEvol]

private theorem stripEvol_east_col' (K : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) :
    stripEvol K cExt e s₀ t (K + 1) = e t := by
  cases t <;> simp [stripEvol, show ¬ (K + 1 ≤ K) by omega]

private theorem stripState_succ (K : Nat) (cExt e s₀ : Nat → Bool) (t : Nat) :
    stripState K cExt e s₀ (t + 1) =
      stripStepState K (cExt t) (stripState K cExt e s₀ t) (e t) := by
  unfold stripState stripStepState
  apply encodeBits_congr K
  intro i h1 h2
  simp only [stripEvol, show i ≠ 0 by omega, ↓reduceIte, h2, stripStepBit]
  have hL : stripEvol K cExt e s₀ t (i - 1) =
      if i - 1 = 0 then cExt t else (encodeBits (fun i => stripEvol K cExt e s₀ t i) K).testBit (i - 1 - 1) := by
    by_cases hi1 : i - 1 = 0
    · rw [ite_eq_left hi1, hi1, stripEvol_zero_col']
    · rw [ite_eq_right hi1, testBit_encodeBits _ K (i - 1 - 1) (by omega), show i - 1 - 1 + 1 = i - 1 by omega]
  have hM : stripEvol K cExt e s₀ t i =
      (encodeBits (fun i => stripEvol K cExt e s₀ t i) K).testBit (i - 1) := by
    rw [testBit_encodeBits _ K (i - 1) (by omega), show i - 1 + 1 = i by omega]
  have hR : stripEvol K cExt e s₀ t (i + 1) =
      if i - 1 + 1 < K then (encodeBits (fun i => stripEvol K cExt e s₀ t i) K).testBit (i - 1 + 1)
      else e t := by
    by_cases hiK : i - 1 + 1 < K
    · rw [ite_eq_left hiK, testBit_encodeBits _ K (i - 1 + 1) hiK, show i - 1 + 1 + 1 = i + 1 by omega]
    · rw [ite_eq_right hiK, show i + 1 = K + 1 by omega, stripEvol_east_col']
  rw [hL, hM, hR]

private theorem stripState_two_step (K : Nat) (e s₀ : Nat → Bool) (k : Nat) :
    stripState K altFun e s₀ (2 * k + 2) =
      stripTwoStep K (stripState K altFun e s₀ (2 * k)) (e (2 * k)) (e (2 * k + 1)) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, stripState_succ, stripState_succ]
  simp only [altFun, show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
  rfl

private theorem stripEvol_congr_c (K : Nat) {c₁ c₂ : Nat → Bool} (e s₀ : Nat → Bool) :
    ∀ t, (∀ s, s ≤ t → c₁ s = c₂ s) → ∀ j, stripEvol K c₁ e s₀ t j = stripEvol K c₂ e s₀ t j
  | 0, h, j => by simp only [stripEvol]; split; exact h 0 (Nat.le_refl 0); rfl
  | t + 1, h, j => by
    simp only [stripEvol]
    split
    · exact h (t + 1) (Nat.le_refl _)
    · split
      · have ih := stripEvol_congr_c K e s₀ t (fun s hs => h s (by omega))
        rw [ih (j - 1), ih j, ih (j + 1)]
      · rfl

private theorem stripEvol_congr_e (K : Nat) (cExt : Nat → Bool) {e₁ e₂ : Nat → Bool} (s₀ : Nat → Bool) :
    ∀ t, (∀ s, s < t → e₁ s = e₂ s) →
      ∀ j, j ≤ K → stripEvol K cExt e₁ s₀ t j = stripEvol K cExt e₂ s₀ t j
  | 0, _, j, hj => by by_cases hj0 : j = 0 <;> simp [stripEvol, hj0, hj]
  | t + 1, h, j, hj => by
    by_cases hj0 : j = 0
    · simp [stripEvol, hj0]
    · simp only [stripEvol, hj0, ↓reduceIte, hj]
      have ih := stripEvol_congr_e K cExt s₀ t (fun s hs => h s (by omega))
      rw [ih (j - 1) (by omega), ih j hj]
      by_cases hjK : j + 1 ≤ K
      · rw [ih (j + 1) hjK]
      · rw [show j + 1 = K + 1 by omega, stripEvol_east_col', stripEvol_east_col', h t (Nat.lt_succ_self t)]

private def stepMaskAux (K mask : Nat) (b : Bool) : Nat → Nat
  | 0 => 0
  | x + 1 =>
    let acc := stepMaskAux K mask b x
    if mask.testBit x && (x.testBit 0 == b) then
      acc ||| (1 <<< stripTwoStep K x false false) ||| (1 <<< stripTwoStep K x false true)
          ||| (1 <<< stripTwoStep K x true false)  ||| (1 <<< stripTwoStep K x true true)
    else acc

private def stepMask (K mask : Nat) (b : Bool) : Nat := stepMaskAux K mask b (2 ^ K)

private def runMask (K init : Nat) (bs : List Bool) : Nat := bs.foldl (stepMask K) init

private theorem testBit_stepMaskAux_iff (K mask : Nat) (b : Bool) (y : Nat) :
    ∀ n, (stepMaskAux K mask b n).testBit y = true ↔
      ∃ x < n, mask.testBit x = true ∧ x.testBit 0 = b ∧
        ∃ e0 e1 : Bool, stripTwoStep K x e0 e1 = y
  | 0 => by simp [stepMaskAux]
  | x + 1 => by
    simp only [stepMaskAux]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
      rw [testBit_stepMaskAux_iff K mask b y x]
      constructor
      · intro h
        rcases h with (((⟨x', hx', h1, h2, h3⟩ | h00) | h01) | h10) | h11
        · exact ⟨x', by omega, h1, h2, h3⟩
        · exact ⟨x, Nat.lt_succ_self x, hcond.1, hcond.2, false, false, h00.symm⟩
        · exact ⟨x, Nat.lt_succ_self x, hcond.1, hcond.2, false, true, h01.symm⟩
        · exact ⟨x, Nat.lt_succ_self x, hcond.1, hcond.2, true, false, h10.symm⟩
        · exact ⟨x, Nat.lt_succ_self x, hcond.1, hcond.2, true, true, h11.symm⟩
      · rintro ⟨x', hx', h1, h2, e0, e1, hy⟩
        by_cases hlt : x' < x
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x', hlt, h1, h2, e0, e1, hy⟩)))
        · have hxeq : x' = x := by omega
          subst x'
          cases e0 <;> cases e1
          · exact Or.inl (Or.inl (Or.inl (Or.inr hy.symm)))
          · exact Or.inl (Or.inl (Or.inr hy.symm))
          · exact Or.inl (Or.inr hy.symm)
          · exact Or.inr hy.symm
    · rename_i hcond
      rw [testBit_stepMaskAux_iff K mask b y x]
      refine ⟨fun ⟨x', hx', h⟩ => ⟨x', by omega, h⟩, fun ⟨x', hx', h1, h2, h3⟩ => ?_⟩
      by_cases hlt : x' < x
      · exact ⟨x', hlt, h1, h2, h3⟩
      · have hxeq : x' = x := by omega
        subst x'; exact False.elim (hcond (by simp [h1, h2]))

private theorem stepMask_zero (K : Nat) (b : Bool) : stepMask K 0 b = 0 := by
  suffices ∀ n, stepMaskAux K 0 b n = 0 from this (2 ^ K)
  intro n; induction n with
  | zero => rfl
  | succ _ ih => simp [stepMaskAux, ih]

private theorem runMask_zero (K : Nat) (bs : List Bool) : runMask K 0 bs = 0 := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp only [runMask, List.foldl_cons, stepMask_zero]; exact ih

private theorem stripK_reach_exact (K : Nat) (hK : 1 ≤ K) (bs : List Bool) :
    ∀ y : Nat,
      (runMask K (2 ^ (2 ^ K) - 1) bs).testBit y = true ↔
        y < 2 ^ K ∧
        ∃ e s₀ : Nat → Bool,
          (∀ k (hk : k < bs.length), stripEvol K altFun e s₀ (2 * k) 1 = bs[k]) ∧
          stripState K altFun e s₀ (2 * bs.length) = y := by
  refine list_snoc_ind (P := fun bs => ∀ y : Nat,
      (runMask K (2 ^ (2 ^ K) - 1) bs).testBit y = true ↔
        y < 2 ^ K ∧
        ∃ e s₀ : Nat → Bool,
          (∀ k (hk : k < bs.length), stripEvol K altFun e s₀ (2 * k) 1 = bs[k]) ∧
          stripState K altFun e s₀ (2 * bs.length) = y) ?_ ?_ bs
  · intro y
    simp only [runMask, List.foldl_nil, Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
      List.length_nil, Nat.mul_zero]
    refine ⟨fun hy => ⟨hy, fun _ => false, fun j => if j = 0 then false else y.testBit (j - 1),
      fun _ hk => by omega, ?_⟩, fun ⟨hy, _⟩ => hy⟩
    unfold stripState
    rw [encodeBits_congr (g := fun i => y.testBit (i - 1)) K
        (fun i h1 h2 => by simp [stripEvol, show i ≠ 0 by omega, h2]),
      encodeBits_testBit y K hy]
  · intro bs b ih y
    simp only [runMask, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [stepMask, testBit_stepMaskAux_iff]
    constructor
    · rintro ⟨x, _, hxmask, hx0, e0, e1, hy⟩
      obtain ⟨_, e, s₀, hobs, hst⟩ := (ih x).mp hxmask
      let n := bs.length
      let e' : Nat → Bool := fun t => if t = 2 * n then e0 else if t = 2 * n + 1 then e1 else e t
      have hagree : ∀ t, t ≤ 2 * n → ∀ j, j ≤ K →
          stripEvol K altFun e' s₀ t j = stripEvol K altFun e s₀ t j := fun t ht j hj =>
        stripEvol_congr_e K altFun s₀ t (fun s hs => by
          simp only [e', show s ≠ 2 * n by omega, ↓reduceIte, show s ≠ 2 * n + 1 by omega]) j hj
      have hst' : stripState K altFun e' s₀ (2 * n) = x :=
        (encodeBits_congr K (fun i _ h2 => hagree (2 * n) (Nat.le_refl _) i h2)).trans hst
      refine ⟨hy ▸ encodeBits_lt _ K, e', s₀, fun k hk => ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hk
        by_cases hkn : k < n
        · rw [List.getElem_append_left hkn, hagree (2 * k) (by omega) 1 hK]; exact hobs k hkn
        · have hkeq : k = n := by omega
          subst k
          rw [List.getElem_append_right (Nat.le_refl n)]
          simp only [List.getElem_singleton]
          have hbit0 : (stripState K altFun e' s₀ (2 * n)).testBit 0 =
              stripEvol K altFun e' s₀ (2 * n) 1 := testBit_encodeBits _ K 0 (by omega)
          rw [← hbit0, hst', hx0]
      · simp only [List.length_append, List.length_singleton]
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, stripState_two_step, hst']
        have he0 : e' (2 * n) = e0 := by simp [e']
        have he1 : e' (2 * n + 1) = e1 := by simp [e']
        rw [he0, he1, hy]
    · rintro ⟨_, e, s₀, hobs, hst⟩
      let n := bs.length
      let x := stripState K altFun e s₀ (2 * n)
      refine ⟨x, encodeBits_lt _ K,
        (ih x).mpr ⟨encodeBits_lt _ K, e, s₀, fun k hk => ?_, rfl⟩, ?_,
        e (2 * n), e (2 * n + 1), ?_⟩
      · have h := hobs k (by simp; omega)
        rwa [List.getElem_append_left hk] at h
      · rw [show x.testBit 0 = stripEvol K altFun e s₀ (2 * n) 1 from testBit_encodeBits _ K 0 (by omega)]
        simpa [n] using hobs n (by simp [n])
      · rw [← stripState_two_step]
        simpa only [List.length_append, List.length_singleton, n,
          show 2 * (bs.length + 1) = 2 * bs.length + 2 by omega] using hst

private theorem easternStripObs_altWord_iff_runMask_ne_zero (K : Nat) (hK : 1 ≤ K)
    (n : Nat) (m : List Bool) :
    EasternStripObs K (altWord n) m ↔
      ∃ bs : List Bool, bs.length = n ∧ m = expandEvenBits bs ∧
        runMask K (2 ^ (2 ^ K) - 1) bs ≠ 0 := by
  constructor
  · rintro ⟨hlen, e, s₀, h⟩
    rw [altWord_length] at hlen
    have hodd : ∀ k (hk : 2 * k + 1 < m.length), m[2 * k + 1] = true := fun k hk => by
      have hi := h (2 * k + 1) hk; rw [getD_altWord n (2 * k + 1) (by omega)] at hi
      simpa [altFun] using hi.symm
    let bs := evenBits m
    have hm_eq : m = expandEvenBits bs := (expandEvenBits_evenBits n m hlen hodd).symm
    refine ⟨bs, evenBits_length_of_two_mul n m hlen, hm_eq, fun hzero => ?_⟩
    have hy : (runMask K (2 ^ (2 ^ K) - 1) bs).testBit (stripState K altFun e s₀ (2 * bs.length)) = true := by
      refine (stripK_reach_exact K hK bs _).mpr ⟨encodeBits_lt _ K, e, s₀, fun k hk => ?_, rfl⟩
      have h2k : 2 * k < m.length := by rw [hm_eq, expandEvenBits_length]; omega
      have hi := h (2 * k) h2k
      rw [getD_altWord n (2 * k) (by omega), show altFun (2 * k) = false by simp [altFun],
        Bool.false_or, stripEvol_congr_c K e s₀ (2 * k) (fun s hs => getD_altWord n s (by omega)) 1] at hi
      have hm2k : m[2 * k]'h2k = bs[k]'hk := by
        conv => lhs; simp only [hm_eq]
        exact expandEvenBits_getElem_even bs k hk
      exact hi.trans hm2k
    rw [hzero] at hy; simp at hy
  · rintro ⟨bs, hbs_len, rfl, hne⟩
    obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero hne
    obtain ⟨_, e, s₀, hobs, _⟩ := (stripK_reach_exact K hK bs y).mp hy
    refine ⟨by rw [expandEvenBits_length, altWord_length, hbs_len], e, s₀, fun i hi => ?_⟩
    have hi_len : i < 2 * n := by rw [expandEvenBits_length, hbs_len] at hi; exact hi
    rw [getD_altWord n i hi_len]
    by_cases hpar : i % 2 = 1
    · rw [show altFun i = true by simp [altFun, hpar], Bool.true_or]
      let k := i / 2
      have hk : k < bs.length := by omega
      have hieq : i = 2 * k + 1 := by omega
      simpa [hieq] using (expandEvenBits_getElem_odd bs k hk).symm
    · rw [show altFun i = false by simp [altFun, hpar], Bool.false_or]
      let k := i / 2
      have hk : k < bs.length := by omega
      have hieq : i = 2 * k := by omega
      have hcongr := stripEvol_congr_c K e s₀ (2 * k) (fun s hs => getD_altWord n s (by omega)) 1
      have hget := expandEvenBits_getElem_even bs k hk
      simpa [hieq] using hcongr.trans ((hobs k hk).trans hget.symm)

/-! ### Generic DFA word enumerator matching a subset-mask transition table -/

/-- Generic duplicate-free enumerator of expanded alternating observation words accepted by a
partial DFA `step : S → Bool → Option S` from state `s` over `n` even ticks. -/
def dfaWords {S : Type} (step : S → Bool → Option S) : S → Nat → List (List Bool)
  | _, 0 => [[]]
  | s, n + 1 =>
    (match step s false with | some s' => (dfaWords step s' n).map (false :: true :: ·) | none => []) ++
    (match step s true with | some s' => (dfaWords step s' n).map (true :: true :: ·) | none => [])

private theorem nodup_map_pair {l : List (List Bool)} (hl : l.Nodup) (a b : Bool) :
    (l.map (a :: b :: ·)).Nodup :=
  Rule30Jen.nodup_map_of_inj _ hl (fun _ _ _ _ hxy => (List.cons.inj (List.cons.inj hxy).2).2)

private theorem dfaWords_nodup {S : Type} (step : S → Bool → Option S) :
    ∀ (s : S) (n : Nat), (dfaWords step s n).Nodup
  | _, 0 => by simp [dfaWords]
  | s, n + 1 => by
    simp only [dfaWords, List.nodup_append]
    refine ⟨?_, ?_, fun x hx y hy => ?_⟩
    · cases step s false with
      | none => exact List.nodup_nil
      | some s' => exact nodup_map_pair (dfaWords_nodup step s' n) false true
    · cases step s true with
      | none => exact List.nodup_nil
      | some s' => exact nodup_map_pair (dfaWords_nodup step s' n) true true
    · cases h0 : step s false <;> rw [h0] at hx
      · cases hx
      · cases h1 : step s true <;> rw [h1] at hy
        · cases hy
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          intro h; cases h

private def dfaMaskNext {S : Type} (step : S → Bool → Option S) (maskOf : S → Nat)
    (s : S) (b : Bool) : Nat :=
  match step s b with | some s' => maskOf s' | none => 0

private theorem mem_dfaWords_iff_runMask {S : Type} (K : Nat) (step : S → Bool → Option S)
    (maskOf : S → Nat) (hnonzero : ∀ s, maskOf s ≠ 0)
    (hstep : ∀ s b, stepMask K (maskOf s) b = dfaMaskNext step maskOf s b) :
    ∀ (n : Nat) (s : S) (m : List Bool),
      m ∈ dfaWords step s n ↔
        ∃ bs : List Bool, bs.length = n ∧ m = expandEvenBits bs ∧ runMask K (maskOf s) bs ≠ 0
  | 0, s, m => by
    simp only [dfaWords, List.mem_singleton]
    exact ⟨fun h => h ▸ ⟨[], rfl, rfl, hnonzero s⟩,
      fun ⟨bs, hl, hm, _⟩ => by rw [List.eq_nil_of_length_eq_zero hl] at hm; exact hm⟩
  | n + 1, s, m => by
    simp only [dfaWords, List.mem_append]
    constructor
    · rintro (h0 | h1)
      · cases hs : step s false with
        | none => rw [hs] at h0; cases h0
        | some s' =>
          rw [hs] at h0
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h0
          obtain ⟨bs', hbs', rfl, hne⟩ := (mem_dfaWords_iff_runMask K step maskOf hnonzero hstep n s' m').mp hm'
          exact ⟨false :: bs', by simp [hbs'], rfl,
            by simpa only [runMask, List.foldl_cons, hstep s false, dfaMaskNext, hs] using hne⟩
      · cases hs : step s true with
        | none => rw [hs] at h1; cases h1
        | some s' =>
          rw [hs] at h1
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h1
          obtain ⟨bs', hbs', rfl, hne⟩ := (mem_dfaWords_iff_runMask K step maskOf hnonzero hstep n s' m').mp hm'
          exact ⟨true :: bs', by simp [hbs'], rfl,
            by simpa only [runMask, List.foldl_cons, hstep s true, dfaMaskNext, hs] using hne⟩
    · rintro ⟨bs, hlen, rfl, hne⟩
      cases bs with
      | nil => simp at hlen
      | cons b bs' =>
        have hbs' : bs'.length = n := by simpa using hlen
        cases b
        · left
          cases hs : step s false with
          | none =>
            exfalso; simp only [runMask, List.foldl_cons, hstep s false, dfaMaskNext, hs] at hne
            exact hne (runMask_zero K bs')
          | some s' =>
            exact List.mem_map.mpr ⟨expandEvenBits bs',
              (mem_dfaWords_iff_runMask K step maskOf hnonzero hstep n s' _).mpr
                ⟨bs', hbs', rfl, by simpa only [runMask, List.foldl_cons, hstep s false, dfaMaskNext, hs] using hne⟩, rfl⟩
        · right
          cases hs : step s true with
          | none =>
            exfalso; simp only [runMask, List.foldl_cons, hstep s true, dfaMaskNext, hs] at hne
            exact hne (runMask_zero K bs')
          | some s' =>
            exact List.mem_map.mpr ⟨expandEvenBits bs',
              (mem_dfaWords_iff_runMask K step maskOf hnonzero hstep n s' _).mpr
                ⟨bs', hbs', rfl, by simpa only [runMask, List.foldl_cons, hstep s true, dfaMaskNext, hs] using hne⟩, rfl⟩

/-! ### Exact `K = 1, 2, 3` Fibonacci plateau -/

/-- Two-state transition for no consecutive even `true`s (`prev = true` forbids `true`). -/
def fibStep : Bool → Bool → Option Bool
  | false, false => some false
  | false, true => some true
  | true, false => some false
  | true, true => none

/-- Duplicate-free enumeration of the `fib (n + 2)` length-`2 * n` masked eastern observation words
for `altWord n` having `true` at odd ticks and no two consecutive `true`s at even ticks. -/
def altFibWords (n : Nat) : List (List Bool) := dfaWords fibStep false n

/-- All words in `altFibWords n` are pairwise distinct. -/
theorem altFibWords_nodup (n : Nat) : (altFibWords n).Nodup := dfaWords_nodup fibStep false n

private theorem fibWords_length (n : Nat) :
    (dfaWords fibStep false n).length = fib (n + 2) ∧ (dfaWords fibStep true n).length = fib (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp only [dfaWords, fibStep, List.length_append, List.length_map, ih.1, ih.2]
      exact Nat.add_comm _ _
    · simp only [dfaWords, fibStep, List.length_append, List.length_map, List.length_nil, Nat.add_zero, ih.1]

/-- Exact cardinality of `altFibWords n`: `fib (n + 2)`. -/
theorem altFibWords_length (n : Nat) : (altFibWords n).length = fib (n + 2) := (fibWords_length n).1

private def fibMask1 : Bool → Nat | false => 3 | true => 1
private def fibMask3 : Bool → Nat | false => 0xb7 | true => 0x55

private theorem fibMask1_step : ∀ (s b : Bool),
    stepMask 1 (fibMask1 s) b = dfaMaskNext fibStep fibMask1 s b := by decide

private theorem fibMask3_step : ∀ (s b : Bool),
    stepMask 3 (fibMask3 s) b = dfaMaskNext fibStep fibMask3 s b := by decide

private theorem stepMask3_ff_eq_b7 : ∀ b : Bool, stepMask 3 0xff b = stepMask 3 0xb7 b := by decide

private theorem runMask3_ff_ne_zero_iff (bs : List Bool) :
    runMask 3 0xff bs ≠ 0 ↔ runMask 3 0xb7 bs ≠ 0 := by
  cases bs with
  | nil => decide
  | cons b _ => simp only [runMask, List.foldl_cons, stepMask3_ff_eq_b7 b]

/-- Combinatorial characterization of `altFibWords n`: length `2 * n`, `true` at all odd indices,
and no two consecutive `true`s at even indices. -/
theorem mem_altFibWords_iff (n : Nat) (m : List Bool) :
    m ∈ altFibWords n ↔
      m.length = 2 * n ∧
      (∀ k (hk : 2 * k + 1 < m.length), m[2 * k + 1] = true) ∧
      (∀ k (hk1 : 2 * k < m.length) (hk2 : 2 * (k + 1) < m.length),
        m[2 * k] = true → m[2 * (k + 1)] = false) := by
  have haux : ∀ (n : Nat) (prev : Bool) (m : List Bool),
      m ∈ dfaWords fibStep prev n ↔
        m.length = 2 * n ∧
        (∀ k (hk : 2 * k + 1 < m.length), m[2 * k + 1] = true) ∧
        (∀ k (hk1 : 2 * k < m.length) (hk2 : 2 * (k + 1) < m.length),
          m[2 * k] = true → m[2 * (k + 1)] = false) ∧
        (prev = true → ∀ h0 : 0 < m.length, m[0] = false) := by
    intro n
    induction n with
    | zero =>
      intro prev m
      simp only [dfaWords, List.mem_singleton]
      exact ⟨fun h => h ▸ ⟨rfl, fun _ h => by simp at h, fun _ h _ _ => by simp at h, fun _ h => by simp at h⟩,
        fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
    | succ n ih =>
      intro prev m
      constructor
      · intro hmem
        have hstep (b next : Bool) (m' : List Bool) (hbn : b = true → next = true)
            (hp : prev = true → b = false) (hm' : m' ∈ dfaWords fibStep next n) :
            (b :: true :: m').length = 2 * (n + 1) ∧
            (∀ k (hk : 2 * k + 1 < (b :: true :: m').length), (b :: true :: m')[2 * k + 1] = true) ∧
            (∀ k (hk1 : 2 * k < (b :: true :: m').length) (hk2 : 2 * (k + 1) < (b :: true :: m').length),
              (b :: true :: m')[2 * k] = true → (b :: true :: m')[2 * (k + 1)] = false) ∧
            (prev = true → ∀ h0 : 0 < (b :: true :: m').length, (b :: true :: m')[0] = false) := by
          obtain ⟨hl, hodd, hno, hfirst⟩ := (ih next m').mp hm'
          refine ⟨by simp [hl]; omega, fun k hk => ?_, fun k hk1 hk2 htk => ?_, fun h _ => hp h⟩
          · cases k with
            | zero => rfl
            | succ k => simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using hodd k (by simp at hk; omega)
          · cases k with
            | zero => exact hfirst (hbn htk) (by simp at hk2; omega)
            | succ k =>
              simpa [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega] using
                hno k (by simp at hk1; omega) (by simp at hk2; omega)
                  (by simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using htk)
        cases prev
        · simp only [dfaWords, fibStep, List.mem_append, List.mem_map] at hmem
          rcases hmem with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩
          · exact hstep false false m' (fun h => by cases h) (fun h => by cases h) hm'
          · exact hstep true true m' (fun _ => rfl) (fun h => by cases h) hm'
        · simp only [dfaWords, fibStep, List.append_nil, List.mem_map] at hmem
          obtain ⟨m', hm', rfl⟩ := hmem
          exact hstep false false m' (fun h => by cases h) (fun _ => rfl) hm'
      · rintro ⟨hl, hodd, hno, hfirst⟩
        match m with
        | [] => simp at hl
        | [_] => simp at hl; omega
        | b :: c :: rest =>
          have hc : c = true := by simpa using hodd 0 (by simp)
          subst hc
          have hrest_odd : ∀ k (hk : 2 * k + 1 < rest.length), rest[2 * k + 1] = true := fun k hk => by
            simpa [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega] using hodd (k + 1) (by simp; omega)
          have hrest_no : ∀ k (hk1 : 2 * k < rest.length) (hk2 : 2 * (k + 1) < rest.length),
              rest[2 * k] = true → rest[2 * (k + 1)] = false := fun k hk1 hk2 htk => by
            simpa [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega] using
              hno (k + 1) (by simp; omega) (by simp; omega)
                (by simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using htk)
          cases prev
          · simp only [dfaWords, fibStep, List.mem_append, List.mem_map]
            cases b
            · exact Or.inl ⟨rest, (ih false rest).mpr ⟨by simp at hl; omega, hrest_odd, hrest_no, fun h => by cases h⟩, rfl⟩
            · exact Or.inr ⟨rest, (ih true rest).mpr
                ⟨by simp at hl; omega, hrest_odd, hrest_no, fun _ _ => hno 0 (by simp) (by simp; omega) rfl⟩, rfl⟩
          · have hb : b = false := hfirst rfl (by simp)
            subst hb
            simp only [dfaWords, fibStep, List.append_nil, List.mem_map]
            exact ⟨rest, (ih false rest).mpr ⟨by simp at hl; omega, hrest_odd, hrest_no, fun h => by cases h⟩, rfl⟩
  simpa [altFibWords] using haux n false m

/-- Exact `K = 1, 2, 3` Fibonacci plateau on `altWord n`: for every observer width `1 ≤ K ≤ 3`,
the admitted masked eastern observations on `(01)^n` equal `altFibWords n`. -/
theorem easternStripObs_altWord_iff_mem_altFibWords {K : Nat} (hK1 : 1 ≤ K) (hK3 : K ≤ 3)
    (n : Nat) (m : List Bool) :
    EasternStripObs K (altWord n) m ↔ m ∈ altFibWords n := by
  constructor
  · intro hK
    obtain ⟨bs, hbs, rfl, hne⟩ :=
      (easternStripObs_altWord_iff_runMask_ne_zero 1 (by decide) n m).mp (easternStripObs_anti hK1 _ _ hK)
    exact (mem_dfaWords_iff_runMask 1 fibStep fibMask1 (by decide) fibMask1_step n false _).mpr ⟨bs, hbs, rfl, hne⟩
  · intro hmem
    obtain ⟨bs, hbs, rfl, hne⟩ :=
      (mem_dfaWords_iff_runMask 3 fibStep fibMask3 (by decide) fibMask3_step n false m).mp hmem
    exact easternStripObs_anti hK3 (altWord n) _
      ((easternStripObs_altWord_iff_runMask_ne_zero 3 (by decide) n _).mpr
        ⟨bs, hbs, rfl, (runMask3_ff_ne_zero_iff bs).mpr hne⟩)

/-! ### Exact `K = 4` five-white conflict obstruction and `altGap5Words` -/

/-- Six-state partial DFA for the `K = 4` alternating strip language (`0`: saw `1`, `1..4`: saw
`1..4` consecutive even `false`s, `5`: initial state). -/
def gap5Step : Fin 6 → Bool → Option (Fin 6)
  | ⟨0, _⟩, false => some ⟨1, by decide⟩ | ⟨0, _⟩, true => none
  | ⟨1, _⟩, false => some ⟨2, by decide⟩ | ⟨1, _⟩, true => some ⟨0, by decide⟩
  | ⟨2, _⟩, false => some ⟨3, by decide⟩ | ⟨2, _⟩, true => some ⟨0, by decide⟩
  | ⟨3, _⟩, false => some ⟨4, by decide⟩ | ⟨3, _⟩, true => some ⟨0, by decide⟩
  | ⟨4, _⟩, false => none                 | ⟨4, _⟩, true => some ⟨0, by decide⟩
  | ⟨5, _⟩, false => some ⟨1, by decide⟩ | ⟨5, _⟩, true => some ⟨0, by decide⟩

/-- Duplicate-free enumeration of the `K = 4` alternating observation words avoiding both consecutive
even `true`s and five consecutive even `false`s. -/
def altGap5Words (n : Nat) : List (List Bool) := dfaWords gap5Step ⟨5, by decide⟩ n

/-- All words in `altGap5Words n` are pairwise distinct. -/
theorem altGap5Words_nodup (n : Nat) : (altGap5Words n).Nodup := dfaWords_nodup gap5Step ⟨5, by decide⟩ n

private def gap5Mask : Fin 6 → Nat
  | ⟨0, _⟩ => 0x5515 | ⟨1, _⟩ => 0x3797 | ⟨2, _⟩ => 0x2787
  | ⟨3, _⟩ => 0x2383 | ⟨4, _⟩ => 0x2282 | ⟨5, _⟩ => 0xffff

private theorem gap5Mask_step : ∀ (s : Fin 6) (b : Bool),
    stepMask 4 (gap5Mask s) b = dfaMaskNext gap5Step gap5Mask s b := by decide

/-- Exact `K = 4` strip language on `altWord n`: `EasternStripObs 4 (altWord n) m ↔ m ∈ altGap5Words n`. -/
theorem easternStripObs_four_altWord_iff_mem_altGap5Words (n : Nat) (m : List Bool) :
    EasternStripObs 4 (altWord n) m ↔ m ∈ altGap5Words n := by
  rw [easternStripObs_altWord_iff_runMask_ne_zero 4 (by decide) n m]
  exact (mem_dfaWords_iff_runMask 4 gap5Step gap5Mask (by decide) gap5Mask_step n ⟨5, by decide⟩ m).symm

/-- Inclusion of `EasternStripObs 4 (altWord n)` inside `altGap5Words n`. -/
theorem easternStripObs_four_altWord_subset_altGap5Words (n : Nat) (m : List Bool) :
    EasternStripObs 4 (altWord n) m → m ∈ altGap5Words n :=
  (easternStripObs_four_altWord_iff_mem_altGap5Words n m).mp

/-- Every full-line genuine eastern observation on `altWord n` lies in `altGap5Words n`. -/
theorem genuineEasternObs_altWord_mem_altGap5Words (n : Nat) (m : List Bool) :
    GenuineEasternObs (altWord n) m → m ∈ altGap5Words n := fun h =>
  easternStripObs_four_altWord_subset_altGap5Words n m (easternStripObs_of_genuine 4 _ _ h)

/-- Inclusion of `altGap5Words n` inside `altFibWords n`. -/
theorem altGap5Words_subset_altFibWords (n : Nat) (m : List Bool) :
    m ∈ altGap5Words n → m ∈ altFibWords n := fun h =>
  (easternStripObs_altWord_iff_mem_altFibWords (by decide) (by decide) n m).mp
    (easternStripObs_anti (by decide : 3 ≤ 4) (altWord n) m
      ((easternStripObs_four_altWord_iff_mem_altGap5Words n m).mpr h))

private theorem runMask4_gap5_reach : ∀ pref : List Bool,
    runMask 4 0xffff pref = 0 ∨ ∃ s : Fin 6, runMask 4 0xffff pref = gap5Mask s := by
  refine list_snoc_ind (Or.inr ⟨⟨5, by decide⟩, rfl⟩) (fun pref b ih => ?_)
  simp only [runMask, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
  rcases ih with h0 | ⟨s, hs⟩
  · exact Or.inl (by rw [h0, stepMask_zero])
  · rw [hs, gap5Mask_step s b]; unfold dfaMaskNext
    cases gap5Step s b with | none => exact Or.inl rfl | some s' => exact Or.inr ⟨s', rfl⟩

private theorem runMask4_five_false_zero (s : Fin 6) :
    runMask 4 (gap5Mask s) [false, false, false, false, false] = 0 := by
  match s with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ =>
    simp only [runMask, List.foldl_cons, List.foldl_nil, gap5Mask_step, dfaMaskNext, gap5Step, stepMask_zero]

/-- Every word in `altGap5Words n` avoids five consecutive even `false` ticks. -/
theorem altGap5Words_no_five_even_false (n : Nat) (m : List Bool) (hm : m ∈ altGap5Words n) :
    ∀ k (hk4 : 2 * (k + 4) < m.length),
      ¬ (m[2 * k]'(by omega) = false ∧ m[2 * (k + 1)]'(by omega) = false ∧
         m[2 * (k + 2)]'(by omega) = false ∧ m[2 * (k + 3)]'(by omega) = false ∧
         m[2 * (k + 4)]'hk4 = false) := by
  obtain ⟨bs, _, rfl, hne⟩ :=
    (mem_dfaWords_iff_runMask 4 gap5Step gap5Mask (by decide) gap5Mask_step n ⟨5, by decide⟩ m).mp hm
  intro k hk4 ⟨h0, h1, h2, h3, h4⟩
  have hlen_eq := expandEvenBits_length bs
  have hb0 : bs[k]'(by omega) = false := (expandEvenBits_getElem_even bs k (by omega)).symm.trans h0
  have hb1 : bs[k + 1]'(by omega) = false := (expandEvenBits_getElem_even bs (k + 1) (by omega)).symm.trans h1
  have hb2 : bs[k + 2]'(by omega) = false := (expandEvenBits_getElem_even bs (k + 2) (by omega)).symm.trans h2
  have hb3 : bs[k + 3]'(by omega) = false := (expandEvenBits_getElem_even bs (k + 3) (by omega)).symm.trans h3
  have hb4 : bs[k + 4]'(by omega) = false := (expandEvenBits_getElem_even bs (k + 4) (by omega)).symm.trans h4
  have hsplit : bs = bs.take k ++ [false, false, false, false, false] ++ bs.drop (k + 5) := by
    apply List.ext_getElem (by simp; omega)
    intro i hi1 _
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
    · by_cases hi5 : i < k + 5
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        have htk : (bs.take k).length = k := by simp; omega
        have hcases : i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 ∨ i = k + 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [htk, hb0, hb1, hb2, hb3, hb4]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]; congr 1; simp; omega
  rw [hsplit] at hne
  have hfold : runMask 4 (gap5Mask ⟨5, by decide⟩)
      (bs.take k ++ [false, false, false, false, false] ++ bs.drop (k + 5)) =
      runMask 4 (runMask 4 (runMask 4 0xffff (bs.take k)) [false, false, false, false, false])
        (bs.drop (k + 5)) := by simp only [runMask, gap5Mask, List.foldl_append]
  rw [hfold] at hne
  have hz : runMask 4 (runMask 4 0xffff (bs.take k)) [false, false, false, false, false] = 0 := by
    rcases runMask4_gap5_reach (bs.take k) with h0 | ⟨s, hs⟩
    · rw [h0]; exact runMask_zero 4 _
    · rw [hs]; exact runMask4_five_false_zero s
  rw [hz] at hne; exact hne (runMask_zero 4 _)

/-- Positive width-`3` witness at `n = 5`: `altWord 5` is admitted by `EasternStripObs 3`. -/
theorem easternStripObs_three_altWord_five :
    EasternStripObs 3 (altWord 5) (altWord 5) :=
  (easternStripObs_altWord_iff_mem_altFibWords (by decide) (by decide) 5 (altWord 5)).mpr (by decide)

/-- Width-`4` five-white obstruction at `n = 5`: `altWord 5` is excluded by `EasternStripObs 4`. -/
theorem not_easternStripObs_four_altWord_five :
    ¬ EasternStripObs 4 (altWord 5) (altWord 5) := fun h =>
  (by decide : altWord 5 ∉ altGap5Words 5) (easternStripObs_four_altWord_subset_altGap5Words 5 _ h)

/-- Full-line five-white obstruction at `n = 5`: `altWord 5` is not a genuine eastern observation on
`altWord 5`. -/
theorem not_genuineEasternObs_altWord_five :
    ¬ GenuineEasternObs (altWord 5) (altWord 5) := fun h =>
  not_easternStripObs_four_altWord_five (easternStripObs_of_genuine 4 _ _ h)

/-! ## Section 3: Exponential Asymptotic Separation Between Full-Line and Width-3 Observers -/

/-- Exponential lower bound on the `K ∈ {1, 2, 3}` Fibonacci plateau:
`8 ^ n ≤ (altFibWords n).length * 5 ^ n` (growth rate at least `8 / 5 = 1.6`). -/
theorem eight_pow_le_altFibWords_mul_five_pow (n : Nat) :
    8 ^ n ≤ (altFibWords n).length * 5 ^ n := by
  rw [altFibWords_length]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hstep : 5 * 8 ^ (m + 1) + 25 * 8 ^ m ≤
          5 * (fib (m + 3) * 5 ^ (m + 1)) + 25 * (fib (m + 2) * 5 ^ m) :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 h1) (Nat.mul_le_mul_left 25 h0)
      have hlhs : 8 ^ (m + 2) ≤ 5 * 8 ^ (m + 1) + 25 * 8 ^ m := by
        rw [Nat.pow_succ 8 (m + 1), Nat.pow_succ 8 m]; omega
      have hrhs : 5 * (fib (m + 3) * 5 ^ (m + 1)) + 25 * (fib (m + 2) * 5 ^ m) =
          fib (m + 4) * 5 ^ (m + 2) := by
        have hfib : fib (m + 4) = fib (m + 3) + fib (m + 2) := Nat.add_comm (fib (m + 2)) (fib (m + 3))
        rw [hfib, Nat.add_mul, Nat.pow_succ 5 (m + 1)]
        have t1 : 5 * (fib (m + 3) * 5 ^ (m + 1)) = fib (m + 3) * (5 ^ (m + 1) * 5) := by
          rw [Nat.mul_comm (5 ^ (m + 1)) 5, ← Nat.mul_assoc, Nat.mul_comm 5, Nat.mul_assoc]
        have t2 : 25 * (fib (m + 2) * 5 ^ m) = fib (m + 2) * (5 ^ (m + 1) * 5) := by
          rw [Nat.pow_succ 5 m, Nat.mul_assoc (5 ^ m) 5 5, Nat.mul_comm (5 ^ m) (5 * 5),
            ← Nat.mul_assoc (fib (m + 2)), Nat.mul_comm (fib (m + 2)) (5 * 5), Nat.mul_assoc (5 * 5)]
        rw [t1, t2]
      exact Nat.le_trans hlhs (hrhs ▸ hstep)

private def gap5Len (s : Fin 6) (n : Nat) : Nat := (dfaWords gap5Step s n).length

private theorem gap5Len_zero_recurrence (k : Nat) :
    gap5Len ⟨0, by decide⟩ (k + 5) =
      gap5Len ⟨0, by decide⟩ k + gap5Len ⟨0, by decide⟩ (k + 1) +
      gap5Len ⟨0, by decide⟩ (k + 2) + gap5Len ⟨0, by decide⟩ (k + 3) := by
  simp only [gap5Len, dfaWords, gap5Step, List.length_append, List.length_map, List.length_nil,
    Nat.add_zero, Nat.zero_add]

private theorem altGap5Words_len_eq_zero_sum (m : Nat) :
    (altGap5Words (m + 1)).length = gap5Len ⟨0, by decide⟩ (m + 1) + gap5Len ⟨0, by decide⟩ m := by
  simp only [altGap5Words, gap5Len, dfaWords, gap5Step, List.length_append, List.length_map,
    List.length_nil, Nat.add_zero]

private theorem altGap5Words_len_recurrence (m : Nat) :
    (altGap5Words (m + 6)).length =
      (altGap5Words (m + 4)).length + (altGap5Words (m + 3)).length +
      (altGap5Words (m + 2)).length + (altGap5Words (m + 1)).length := by
  rw [altGap5Words_len_eq_zero_sum (m + 5), altGap5Words_len_eq_zero_sum (m + 3),
    altGap5Words_len_eq_zero_sum (m + 2), altGap5Words_len_eq_zero_sum (m + 1),
    altGap5Words_len_eq_zero_sum m, show m + 5 + 1 = (m + 1) + 5 by omega,
    gap5Len_zero_recurrence (m + 1), gap5Len_zero_recurrence m]
  rw [show m + 1 + 1 = m + 2 by omega, show m + 1 + 2 = m + 3 by omega,
    show m + 1 + 3 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega,
    show m + 3 + 1 = m + 4 by omega]
  omega

/-- Exponential upper bound on the `K = 4` (and hence full-line) alternating language:
`(altGap5Words n).length * 12 ^ n ≤ 2 * 19 ^ n` (growth rate at most `19 / 12 ≈ 1.58333`). -/
theorem altGap5Words_mul_twelve_pow_le (n : Nat) :
    (altGap5Words n).length * 12 ^ n ≤ 2 * 19 ^ n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [altGap5Words, dfaWords, gap5Step, List.length_append, List.length_map, List.length_nil]
      decide
    | m + 6 =>
      have h1 := ih (m + 1) (by omega); have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 3) (by omega); have h4 := ih (m + 4) (by omega)
      have hcoef : 19 ^ 3 * 12 ^ 2 + 19 ^ 2 * 12 ^ 3 + 19 * 12 ^ 4 + 12 ^ 5 ≤ 19 ^ 5 := by decide
      have t4 : (altGap5Words (m + 4)).length * 12 ^ (m + 6) ≤ (2 * 19 ^ (m + 4)) * 12 ^ 2 := by
        rw [show m + 6 = (m + 4) + 2 by omega, Nat.pow_add, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h4
      have t3 : (altGap5Words (m + 3)).length * 12 ^ (m + 6) ≤ (2 * 19 ^ (m + 3)) * 12 ^ 3 := by
        rw [show m + 6 = (m + 3) + 3 by omega, Nat.pow_add, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h3
      have t2 : (altGap5Words (m + 2)).length * 12 ^ (m + 6) ≤ (2 * 19 ^ (m + 2)) * 12 ^ 4 := by
        rw [show m + 6 = (m + 2) + 4 by omega, Nat.pow_add, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h2
      have t1 : (altGap5Words (m + 1)).length * 12 ^ (m + 6) ≤ (2 * 19 ^ (m + 1)) * 12 ^ 5 := by
        rw [show m + 6 = (m + 1) + 5 by omega, Nat.pow_add, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h1
      let B := 2 * 19 ^ (m + 1)
      have hrhs_eq : 2 * 19 ^ (m + 4) * 12 ^ 2 + 2 * 19 ^ (m + 3) * 12 ^ 3 +
          2 * 19 ^ (m + 2) * 12 ^ 4 + 2 * 19 ^ (m + 1) * 12 ^ 5 =
          B * (19 ^ 3 * 12 ^ 2 + 19 ^ 2 * 12 ^ 3 + 19 * 12 ^ 4 + 12 ^ 5) := by
        have e4 : 2 * 19 ^ (m + 4) * 12 ^ 2 = B * (19 ^ 3 * 12 ^ 2) := by
          rw [show m + 4 = (m + 1) + 3 by omega, Nat.pow_add]; simp only [B, Nat.mul_assoc]
        have e3 : 2 * 19 ^ (m + 3) * 12 ^ 3 = B * (19 ^ 2 * 12 ^ 3) := by
          rw [show m + 3 = (m + 1) + 2 by omega, Nat.pow_add]; simp only [B, Nat.mul_assoc]
        have e2 : 2 * 19 ^ (m + 2) * 12 ^ 4 = B * (19 * 12 ^ 4) := by
          rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_add, Nat.pow_one]; simp only [B, Nat.mul_assoc]
        rw [e4, e3, e2]; simp only [B, Nat.mul_add]
      have hfinal : B * (19 ^ 3 * 12 ^ 2 + 19 ^ 2 * 12 ^ 3 + 19 * 12 ^ 4 + 12 ^ 5) ≤ 2 * 19 ^ (m + 6) :=
        calc B * (19 ^ 3 * 12 ^ 2 + 19 ^ 2 * 12 ^ 3 + 19 * 12 ^ 4 + 12 ^ 5)
            ≤ B * 19 ^ 5 := Nat.mul_le_mul_left B hcoef
          _ = 2 * (19 ^ (m + 1) * 19 ^ 5) := by simp only [B, Nat.mul_assoc]
          _ = 2 * 19 ^ (m + 6) := by rw [← Nat.pow_add, show m + 1 + 5 = m + 6 by omega]
      have hsum : (altGap5Words (m + 4)).length * 12 ^ (m + 6) +
          (altGap5Words (m + 3)).length * 12 ^ (m + 6) +
          (altGap5Words (m + 2)).length * 12 ^ (m + 6) +
          (altGap5Words (m + 1)).length * 12 ^ (m + 6) ≤
          2 * 19 ^ (m + 4) * 12 ^ 2 + 2 * 19 ^ (m + 3) * 12 ^ 3 +
          2 * 19 ^ (m + 2) * 12 ^ 4 + 2 * 19 ^ (m + 1) * 12 ^ 5 := by omega
      rw [altGap5Words_len_recurrence m, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      exact Nat.le_trans hsum (by rw [hrhs_eq]; exact hfinal)

/-- Exponential asymptotic separation between full-line `GenuineEasternObs` and `EasternStripObs K`
for every `1 ≤ K ≤ 3`: on `altWord n`, every duplicate-free list `L` of genuine full-line eastern
observations is exponentially smaller than the duplicate-free width-`K` observation list
`S = altFibWords n`, with `L.length * 96 ^ n ≤ 2 * S.length * 95 ^ n`. -/
theorem genuineEasternObs_altWord_exponential_separation (n : Nat) {K : Nat}
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (L : List (List Bool))
    (hL_nodup : L.Nodup) (hL_gen : ∀ m, m ∈ L → GenuineEasternObs (altWord n) m) :
    ∃ S : List (List Bool),
      S.Nodup ∧
      (∀ m, m ∈ S → EasternStripObs K (altWord n) m) ∧
      L.length * 96 ^ n ≤ 2 * S.length * 95 ^ n := by
  refine ⟨altFibWords n, altFibWords_nodup n,
    fun m hm => (easternStripObs_altWord_iff_mem_altFibWords hK1 hK3 n m).mpr hm, ?_⟩
  have hL_le : L.length ≤ (altGap5Words n).length :=
    Rule30Jen.length_le_of_subset hL_nodup
      (fun m hm => genuineEasternObs_altWord_mem_altGap5Words n m (hL_gen m hm))
  have h96 : (96 : Nat) ^ n = 12 ^ n * 8 ^ n := by rw [show (96 : Nat) = 12 * 8 by decide, Nat.mul_pow]
  have h95 : (95 : Nat) ^ n = 19 ^ n * 5 ^ n := by rw [show (95 : Nat) = 19 * 5 by decide, Nat.mul_pow]
  calc
    L.length * 96 ^ n
        = (L.length * 12 ^ n) * 8 ^ n := by rw [h96, Nat.mul_assoc]
    _ ≤ ((altGap5Words n).length * 12 ^ n) * 8 ^ n :=
        Nat.mul_le_mul_right (8 ^ n) (Nat.mul_le_mul_right (12 ^ n) hL_le)
    _ ≤ (2 * 19 ^ n) * 8 ^ n := Nat.mul_le_mul_right (8 ^ n) (altGap5Words_mul_twelve_pow_le n)
    _ ≤ (2 * 19 ^ n) * ((altFibWords n).length * 5 ^ n) :=
        Nat.mul_le_mul_left (2 * 19 ^ n) (eight_pow_le_altFibWords_mul_five_pow n)
    _ = 2 * (altFibWords n).length * (19 ^ n * 5 ^ n) := by
        rw [Nat.mul_assoc 2 (19 ^ n), Nat.mul_left_comm (19 ^ n) (altFibWords n).length (5 ^ n),
          ← Nat.mul_assoc 2 (altFibWords n).length]
    _ = 2 * (altFibWords n).length * 95 ^ n := by rw [h95]

end Ruliology.CellularAutomata.Rule30SidewaysOrSensitization
