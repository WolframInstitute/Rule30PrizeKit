module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30CrossingSequences
public import Ruliology.CellularAutomata.Rule30ChiralMoveBounds
public import Ruliology.CellularAutomata.Rule30ReversalsAndMutations

/-!
# Crossing-diagram monoids, block-grid sweeps, and function-general crossing inequalities

This module formalizes compositional 4-port crossing diagrams, periodic shifted block-grid sweeps,
and function-general crossing and sweep-profile inequalities for deterministic one-tape Turing
machines (`Rule30Problem3.Machine`), building on `Rule30CrossingSequences` (`crossingSeq`,
`IsDyadicFoolingSet`, `geomSum`, `noDup_filter`, `sum_crossings_le_steps`,
`fooling_set_crossing_lower_bound`, `hennie_cut_and_paste_and_step_conservation`),
`Rule30ChiralMoveBounds`, `Rule30CrossingAndChiralEquivalences`, and `Rule30ReversalsAndMutations`
(and comparing with two-way crossing state counts in `Rule30ApexModels.two_way_crossing_states_ge`
and the single-function `m log m` bound `Rule30LogDepthCurves.eastCurve_every_scale`):

1. Compositional 4-port crossing-diagram monoid on unmutated tape segments (`ExitOutcome`,
   `CrossingDiagram`, `idDiagram`, `composeDiagram`, `iterDiagram`, `diagramOfSegment`):
   - `composeDiagram_id_left`, `composeDiagram_id_right`, and `composeDiagram_assoc`: `idDiagram Q`
     and bounded `2 * Q + 1` ping-pong composition form a monoid on `CrossingDiagram Q`, capturing
     the finite transition summary of two-way automata and read-only tape segments (cf. J. C.
     Shepherdson, The reduction of two-way automata to one-way automata, IBM J. Res. Dev. 3 (1959),
     198-200; compare two-way crossing state counts in `Rule30ApexModels.two_way_crossing_states_ge`).
   - `diagramOfSegment_sound` and `diagramOfSegment_split`: on any segment `[a, b]` (`a <= b`),
     `diagramOfSegment` predicts halting, left/right exit, and internal divergence under
     `ReadOnlyOn` and along zero-mutation runs, and splits homomorphically across any cut `b`
     with `a <= b < c`.
   - `crossingDiagram_finite_pigeonhole` and `readOnly_segment_splice_invariance`: at most
     `(2 * Q + 3) ^ (2 * Q)` crossing diagrams exist independent of segment width, and replacing
     initial binary digits on `[a, b]` (`0 <= a <= b`) by a patch with identical `diagramOfSegment`
     preserves the halting output when both runs perform zero mutations on `[a, b]`, or when the
     first does and the machine is `ReadOnlyOn` the patched segment.
   - `diagramOfConstSegment_eq_iterDiagram` and `constSegment_readOnly_halt_or_return_depth_le`: on
     any uniform-symbol segment `[a, a + k - 1]` (`k >= 1`), `diagramOfSegment` equals the monoid
     power `iterDiagram (singleCellDiagram M sym) k`, and whenever `k >= M.q + 1`, any halting,
     left-return, or confined-divergence outcome from left entry already occurs within the first
     `M.q + 1` cells `[a, a + M.q]`.

2. Shifted block-grid sweeps bridged to chiral and active-step counters (`gridCrossings`,
   `gridSweepTranscript`, `SweepProfile`):
   - `sum_gridCrossings_eq_chiral_moves`, `sum_gridCrossings_le_activeSteps`,
     `exists_grid_offset_crossings_le`, and `exists_sqrt_block_grid_sweeps`: summing periodic
     block-grid crossings over offsets `j < B` equals
     `Rule30ChiralMoveBounds.leftSteps t c + Rule30ChiralMoveBounds.rightSteps t c` and is bounded
     by `Rule30ReversalsAndMutations.activeSteps t c <= t`, so for `B = Nat.sqrt t + 1` some offset
     `j < B` has at most `Nat.sqrt t` total inter-block crossings across the entire tape (cf.
     J. E. Hopcroft and J. D. Ullman, Relations between time and tape complexities, J. ACM 15
     (1968), 414-427; M. S. Paterson, Tape bounds for time-bounded Turing machines, J. Comput.
     System Sci. 6 (1972), 116-124; and M. Dietzfelbinger, W. Maass, and G. Schnitger, The
     complexity of matrix transposition on
     one-tape off-line Turing machines, Theoret. Comput. Sci. 82 (1991), 113-129).
   - `exists_low_crossing_cut_in_interval`, `dyadic_interval_fooling_time_lower_bound`,
     `grid_parity_splice_and_step_conservation`, `sweepProfile_bound_and_sqrt_existence`,
     `sweep_profile_factorization_of_computes`, and `sweep_profile_fooling_bound`: builds on
     `Rule30CrossingSequences` (`crossingSeq`, `IsDyadicFoolingSet`, `geomSum`,
     `sum_crossings_le_steps`, `fooling_set_crossing_lower_bound`,
     `hennie_cut_and_paste_and_step_conservation`) for multi-cut Hennie double counting (F. C.
     Hennie, One-tape, off-line Turing machine computations, Information and Control 8 (1965),
     553-578) and checkerboard even/odd block splicing with exact step-sum conservation.

3. Function-general crossing and sweep-profile inequalities:
   - `input_window_hennie_bound_polylog_ceiling` and `not_hasWindowFoolingObstruction`: because
     inputs `n <= N` occupy at most `bitLen N` tape cells, for every function `f : Nat -> Bool` and
     every `Q >= 2` the multi-cut Hennie lower bound from `dyadic_interval_fooling_time_lower_bound`
     on any `S` bounded by `N` is at most `S.length * (bitLen N * bitLen N)` (compare
     `Rule30LogDepthCurves.eastCurve_every_scale`, a single-function `m log m` instance sitting
     under this `(bitLen N)^2` bound), so `¬ HasWindowFoolingObstruction f` holds for every
     `f : Nat -> Bool`.
   - `sweep_profile_capacity_exceeds_shell`,
     `all_functions_have_linear_time_block_grid_factorization`, and
     `all_functions_have_sqrt_block_grid_factorization`:
     for every `C >= 1`, `Q >= 1`, `m`, and `B > 0`, the sweep-profile slot count satisfies
     `2 ^ m < B * geomSum (2 * Q) ((C * 2 ^ (m + 1)) / B)`, so `HasBlockGridFactorization` holds
     for every function `f : Nat -> Bool` at both general `B` and `(Nat.sqrt U + 1, Nat.sqrt U)`
     with `U = C * 2 ^ (m + 1)`.

Prize Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Problem3CrossingDiagrams
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds
  (bitLen lt_two_pow_bitLen two_pow_le_of_lt_bitLen)
open Ruliology.CellularAutomata.Rule30CrossingSequences
open Ruliology.CellularAutomata.Rule30ChiralMoveBounds (leftSteps rightSteps)
open Ruliology.CellularAutomata.Rule30ReversalsAndMutations (activeSteps mutationSteps)

/-! ### 0. Finite Combinatorial Helpers & Generic Finite-State Stabilization -/

/-- Sum `f 0 + f 1 + ... + f (k - 1)`. -/
def sumFin (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumFin f k + f k

private theorem sumFin_add (f g : Nat → Nat) :
    ∀ k : Nat, sumFin f k + sumFin g k = sumFin (fun i => f i + g i) k
  | 0 => rfl
  | k + 1 => by
    simp only [sumFin]
    have ih := sumFin_add f g k
    omega

private theorem sumFin_le (f g : Nat → Nat) :
    ∀ {k : Nat}, (∀ i, i < k → f i ≤ g i) → sumFin f k ≤ sumFin g k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 0
  | succ k ih =>
    intro h
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumFin_const (c : Nat) : ∀ k : Nat, sumFin (fun _ => c) k = k * c
  | 0 => by simp [sumFin]
  | k + 1 => by
    simp only [sumFin, sumFin_const c k, Nat.succ_mul]

private theorem sumFin_zero_of_all_zero (f : Nat → Nat) :
    ∀ {k : Nat}, (∀ i, i < k → f i = 0) → sumFin f k = 0
  | 0, _ => rfl
  | k + 1, h => by
    simp only [sumFin]
    rw [sumFin_zero_of_all_zero f (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

private theorem sumFin_single : ∀ {k j : Nat}, j < k →
    sumFin (fun i => if i = j then 1 else 0) k = 1
  | 0, _, h => by omega
  | k + 1, j, h => by
    simp only [sumFin]
    by_cases hkj : k = j
    · subst hkj
      have h0 : sumFin (fun i => if i = k then 1 else 0) k = 0 :=
        sumFin_zero_of_all_zero _ (fun i hi => by rw [ite_eq_right (by omega)])
      rw [h0, ite_eq_left rfl]
    · rw [ite_eq_right hkj, sumFin_single (by omega : j < k)]

private theorem exists_min_sumFin (f : Nat → Nat) :
    ∀ {k : Nat}, 0 < k → ∃ j, j < k ∧ (∀ i, i < k → f j ≤ f i) ∧ k * f j ≤ sumFin f k
  | 0, h => by omega
  | 1, _ => ⟨0, by omega, fun i hi => by have h0 : i = 0 := (by omega); subst h0; exact Nat.le_refl _,
      by simp [sumFin]⟩
  | k + 2, _ => by
    obtain ⟨j0, hj0, hmin0, _⟩ := exists_min_sumFin f (k := k + 1) (by omega)
    by_cases hle : f j0 ≤ f (k + 1)
    · refine ⟨j0, by omega, fun i hi => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact hmin0 i hlt
        · exact hle
      · have hle_sum : sumFin (fun _ => f j0) (k + 2) ≤ sumFin f (k + 2) :=
          sumFin_le _ _ (fun i hi => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
            · exact hmin0 i hlt
            · exact hle)
        rwa [sumFin_const] at hle_sum
    · refine ⟨k + 1, by omega, fun i hi => ?_, ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · have := hmin0 i hlt; omega
        · exact Nat.le_refl _
      · have hle_sum : sumFin (fun _ => f (k + 1)) (k + 2) ≤ sumFin f (k + 2) :=
          sumFin_le _ _ (fun i hi => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
            · have := hmin0 i hlt; omega
            · exact Nat.le_refl _)
        rwa [sumFin_const] at hle_sum

private theorem allFin_len : ∀ N : Nat, (allFin N).length = N
  | 0 => rfl
  | N + 1 => by simp [allFin, allFin_len N]

private theorem mem_allFin_local : ∀ (N : Nat) (x : Fin N), x ∈ allFin N
  | 0, ⟨_, h⟩ => nomatch h
  | N + 1, ⟨0, _⟩ => List.mem_cons_self
  | N + 1, ⟨v + 1, hv⟩ => by
    dsimp only [allFin]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin_local N _, rfl⟩)

private theorem filter_neq_len_lt {α : Type} [DecidableEq α] :
    ∀ {ys : List α} {a : α}, a ∈ ys →
      (ys.filter (fun z => !decide (z = a))).length + 1 ≤ ys.length
  | [], _, h => nomatch h
  | y :: ys, a, h => by
    by_cases hya : y = a
    · subst hya
      simp only [List.filter, decide_true, Bool.not_true]
      have hle := List.length_filter_le (fun z => !decide (z = y)) ys
      dsimp only [List.length]; omega
    · simp only [List.filter, decide_eq_false hya, Bool.not_false]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hya
      · have ih := filter_neq_len_lt hmem
        dsimp only [List.length] at ih ⊢; omega

private theorem noDup_subset_len_le {α : Type} [DecidableEq α] :
    ∀ (us vs : List α), NoDup us → (∀ u, u ∈ us → u ∈ vs) → us.length ≤ vs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: us, vs, ⟨hna, hnd⟩, hsub => by
    have ha : a ∈ vs := hsub a List.mem_cons_self
    have hsub' : ∀ u, u ∈ us → u ∈ vs.filter (fun z => !decide (z = a)) := by
      intro u hu
      have huv := hsub u (List.mem_cons_of_mem a hu)
      have hne : u ≠ a := fun heq => hna (heq ▸ hu)
      exact List.mem_filter.mpr ⟨huv, by simp [hne]⟩
    have ih := noDup_subset_len_le us (vs.filter (fun z => !decide (z = a))) hnd hsub'
    have hlt := filter_neq_len_lt ha
    dsimp only [List.length]; omega

private theorem noDup_map_inj {α β : Type} (f : α → β) :
    ∀ {xs : List α}, NoDup xs →
      (∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) → NoDup (xs.map f)
  | [], _, _ => trivial
  | x :: xs, ⟨hnx, hnd⟩, hinj => by
    refine ⟨?_, noDup_map_inj f hnd (fun a b ha hb =>
      hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self hfy
    exact hnx (hyx ▸ hy)

private theorem sumNat_append : ∀ (xs ys : List Nat), sumNat (xs ++ ys) = sumNat xs + sumNat ys
  | [], ys => by simp [sumNat]
  | x :: xs, ys => by simp only [List.cons_append, sumNat, sumNat_append xs ys]; omega

private theorem sumNat_map_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α, sumNat (xs.map f) + sumNat (xs.map g) = sumNat (xs.map (fun x => f x + g x))
  | [] => rfl
  | x :: xs => by
    simp only [List.map, sumNat]
    have ih := sumNat_map_add f g xs
    omega

private theorem sumNat_map_le {α : Type} (f g : α → Nat) :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x ≤ g x) → sumNat (xs.map f) ≤ sumNat (xs.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have h0 := h x List.mem_cons_self
    have ih := sumNat_map_le f g (fun z hz => h z (List.mem_cons_of_mem x hz))
    dsimp only [List.map, sumNat]; omega

private theorem sumNat_map_const {α : Type} (c : Nat) :
    ∀ xs : List α, sumNat (xs.map (fun _ => c)) = xs.length * c
  | [] => by simp [sumNat]
  | _ :: xs => by
    simp only [List.map, List.length, sumNat, sumNat_map_const c xs, Nat.succ_mul]
    omega

private theorem sumNat_map_filter_add {α : Type} (f : α → Nat) (p : α → Bool) :
    ∀ xs : List α, sumNat ((xs.filter p).map f) + sumNat ((xs.filter (fun x => !p x)).map f) =
      sumNat (xs.map f)
  | [] => rfl
  | x :: xs => by
    have ih := sumNat_map_filter_add f p xs
    dsimp only [List.filter]
    cases hp : p x
    · simp only [Bool.not_false, List.map, sumNat]; omega
    · simp only [Bool.not_true, List.map, sumNat]; omega

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_add_not p xs
    dsimp only [List.filter]
    cases p x <;> simp only [Bool.not_false, Bool.not_true, List.length] <;> omega

private theorem sumNat_filter_neq_add {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ {ys : List α} {a : α}, a ∈ ys →
      f a + sumNat ((ys.filter (fun z => !decide (z = a))).map f) ≤ sumNat (ys.map f)
  | [], _, h => nomatch h
  | y :: ys, a, h => by
    by_cases hya : y = a
    · subst hya
      simp only [List.filter, decide_true, Bool.not_true, List.map, sumNat]
      have hle : sumNat ((ys.filter (fun z => !decide (z = y))).map f) ≤ sumNat (ys.map f) := by
        have := sumNat_map_filter_add f (fun z => !decide (z = y)) ys
        omega
      omega
    · simp only [List.filter, decide_eq_false hya, Bool.not_false, List.map, sumNat]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hya
      · have ih := sumNat_filter_neq_add f hmem
        omega

private theorem sumNat_map_le_of_noDup_sub {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (us vs : List α), NoDup us → (∀ u, u ∈ us → u ∈ vs) →
      sumNat (us.map f) ≤ sumNat (vs.map f)
  | [], _, _, _ => Nat.zero_le _
  | a :: us, vs, ⟨hna, hnd⟩, hsub => by
    have ha : a ∈ vs := hsub a List.mem_cons_self
    have hsub' : ∀ u, u ∈ us → u ∈ vs.filter (fun z => !decide (z = a)) := by
      intro u hu
      have huv := hsub u (List.mem_cons_of_mem a hu)
      have hne : u ≠ a := fun heq => hna (heq ▸ hu)
      exact List.mem_filter.mpr ⟨huv, by simp [hne]⟩
    have ih := sumNat_map_le_of_noDup_sub f us (vs.filter (fun z => !decide (z = a))) hnd hsub'
    have hrem := sumNat_filter_neq_add f ha
    dsimp only [List.map, sumNat]; omega

private theorem sumFin_sumNat_swap {α : Type} (g : Nat → α → Nat) :
    ∀ (k : Nat) (xs : List α),
      sumFin (fun i => sumNat (xs.map (g i))) k =
      sumNat (xs.map (fun x => sumFin (fun i => g i x) k))
  | 0, xs => by
    dsimp only [sumFin]
    have hz : xs.map (fun _ => 0) = xs.map (fun _ => 0) := rfl
    rw [sumNat_map_const 0 xs]; omega
  | k + 1, xs => by
    dsimp only [sumFin]
    rw [sumFin_sumNat_swap g k xs, sumNat_map_add]

private theorem sumFin_eq_sumNat_range (f : Nat → Nat) :
    ∀ k : Nat, sumFin f k = sumNat ((List.range k).map f)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, sumNat_append]
    dsimp only [sumFin, List.map, sumNat]
    rw [sumFin_eq_sumNat_range f k]; omega

private theorem fin_pigeonhole_local {N : Nat} (g : Nat → Fin N) :
    ∃ a b : Nat, a < b ∧ b ≤ N ∧ g a = g b := by
  refine Classical.byContradiction fun hnone => ?_
  have hnd : ∀ k : Nat, k ≤ N + 1 → NoDup ((List.range k).map g) := by
    intro k
    induction k with
    | zero => intros; trivial
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append]
      dsimp only [List.map]
      have ihm := ih (by omega)
      have hnot : g m ∉ (List.range m).map g := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩
        exact hnone ⟨a, m, List.mem_range.mp ha, by omega, heq⟩
      revert ihm hnot
      generalize (List.range m).map g = xs
      intro ihm hnot
      induction xs with
      | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => by nomatch h), trivial⟩
      | cons y ys ihxs =>
        rcases ihm with ⟨hny, hndy⟩
        dsimp only [List.cons_append, NoDup]
        refine ⟨?_, ihxs hndy (fun hm' => hnot (List.mem_cons_of_mem y hm'))⟩
        intro hm'
        rcases List.mem_append.mp hm' with h1 | h2
        · exact hny h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hnot List.mem_cons_self
          · nomatch h3
  have hle := noDup_subset_len_le ((List.range (N + 1)).map g) (allFin N)
    (hnd (N + 1) (Nat.le_refl _)) (fun x _ => mem_allFin_local N x)
  rw [List.length_map, List.length_range, allFin_len] at hle
  omega

private theorem pairFin_lt_local {A B : Nat} (x : Fin A) (y : Fin B) :
    x.val * B + y.val < A * B := by
  have hx : x.val + 1 ≤ A := x.isLt
  have hm := Nat.mul_le_mul_right B hx
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hy := y.isLt
  omega

private def pairFinLocal {A B : Nat} (x : Fin A) (y : Fin B) : Fin (A * B) :=
  ⟨x.val * B + y.val, pairFin_lt_local x y⟩

private theorem pairFinLocal_inj {A B : Nat} {x1 x2 : Fin A} {y1 y2 : Fin B}
    (heq : pairFinLocal x1 y1 = pairFinLocal x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hv : x1.val * B + y1.val = x2.val * B + y2.val := congrArg Fin.val heq
  have hy1 := y1.isLt
  have hy2 := y2.isLt
  have hx : x1.val = x2.val := by
    refine Classical.byContradiction fun hne => ?_
    by_cases hlt : x1.val < x2.val
    · have hm := Nat.mul_le_mul_right B (by omega : x1.val + 1 ≤ x2.val)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · have hm := Nat.mul_le_mul_right B (by omega : x2.val + 1 ≤ x1.val)
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rw [hx] at hv
  exact ⟨Fin.ext hx, Fin.ext (by omega)⟩

/-- Generic deterministic small-step runner returning either an exit outcome `.inl o` or an active
state `.inr s`. -/
def runStep {S O : Type} (step : S → O ⊕ S) : Nat → S → O ⊕ S
  | 0, s => .inr s
  | k + 1, s =>
    match step s with
    | .inl o => .inl o
    | .inr s' => runStep step k s'

private theorem runStep_add {S O : Type} (step : S → O ⊕ S) :
    ∀ (k1 k2 : Nat) (s : S),
      runStep step (k1 + k2) s =
        match runStep step k1 s with
        | .inl o => .inl o
        | .inr s' => runStep step k2 s'
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | k1 + 1, k2, s => by
    rw [Nat.succ_add]
    dsimp only [runStep]
    cases step s with
    | inl _ => rfl
    | inr s' => exact runStep_add step k1 k2 s'

private theorem runStep_inl_mono {S O : Type} (step : S → O ⊕ S) {k1 k2 : Nat} {s : S} {o : O}
    (h1 : runStep step k1 s = .inl o) (hle : k1 ≤ k2) : runStep step k2 s = .inl o := by
  have hadd := runStep_add step k1 (k2 - k1) s
  rw [Nat.add_sub_cancel' hle, h1] at hadd
  exact hadd

private theorem runStep_inl_unique {S O : Type} (step : S → O ⊕ S) {k1 k2 : Nat} {s : S} {o1 o2 : O}
    (h1 : runStep step k1 s = .inl o1) (h2 : runStep step k2 s = .inl o2) : o1 = o2 := by
  rcases Nat.le_total k1 k2 with hle | hle
  · have h := runStep_inl_mono step h1 hle
    rw [h2] at h; exact (Sum.inl.inj h).symm
  · have h := runStep_inl_mono step h2 hle
    rw [h1] at h; exact Sum.inl.inj h

private theorem runStep_repeat_forever {S O : Type} (step : S → O ⊕ S) {a d : Nat} {s sr : S}
    (hd : 1 ≤ d) (ha : runStep step a s = .inr sr) (had : runStep step (a + d) s = .inr sr) :
    ∀ K : Nat, ∃ sK : S, runStep step K s = .inr sK := by
  have hstep_d : runStep step d sr = .inr sr := by
    rw [runStep_add step a d s, ha] at had; exact had
  have hmul : ∀ m : Nat, runStep step (a + m * d) s = .inr sr := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, runStep_add step (a + m * d) d s, ih]
      exact hstep_d
  intro K
  have hle : K ≤ a + K * d := by
    have := Nat.mul_le_mul_left K hd; omega
  have htot := hmul K
  rw [show a + K * d = K + (a + K * d - K) by omega, runStep_add step K _ s] at htot
  cases hr : runStep step K s with
  | inl o => rw [hr] at htot; nomatch htot
  | inr sK => exact ⟨sK, rfl⟩

private theorem runStep_inv_preserve {S O : Type} (step : S → O ⊕ S) (Inv : S → Prop)
    (hpres : ∀ s, Inv s → ∀ s', step s = .inr s' → Inv s') :
    ∀ (k : Nat) {s s' : S}, Inv s → runStep step k s = .inr s' → Inv s'
  | 0, _, _, hI, hr => by injection hr with heq; subst heq; exact hI
  | k + 1, s, s', hI, hr => by
    dsimp only [runStep] at hr
    cases hs : step s with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr sm =>
      rw [hs] at hr
      exact runStep_inv_preserve step Inv hpres k (hpres s hI sm hs) hr

private theorem runStep_fin_stabilize {S O : Type} (step : S → O ⊕ S)
    (Inv : S → Prop) (N : Nat)
    (hpres : ∀ s, Inv s → ∀ s', step s = .inr s' → Inv s')
    (toFin : ∀ s, Inv s → Fin N)
    (hinj : ∀ s1 s2 (h1 : Inv s1) (h2 : Inv s2), toFin s1 h1 = toFin s2 h2 → s1 = s2)
    {s0 : S} (hI0 : Inv s0) {k : Nat} {o : O} (hk : runStep step k s0 = .inl o) :
    runStep step N s0 = .inl o := by
  cases hN : runStep step N s0 with
  | inl oN =>
    have heq := runStep_inl_unique step hN hk
    subst heq; rfl
  | inr sN =>
    exfalso
    have hact : ∀ u, u ≤ N → ∃ su : S, runStep step u s0 = .inr su ∧ Inv su := by
      intro u hu
      cases hru : runStep step u s0 with
      | inl o' =>
        have hbad := runStep_inl_mono step hru hu
        rw [hN] at hbad; nomatch hbad
      | inr su => exact ⟨su, rfl, runStep_inv_preserve step Inv hpres u hI0 hru⟩
    have hN_pos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hp
      · exact (toFin s0 hI0).elim0
      · exact hp
    let enc : Nat → Fin N := fun u =>
      if hu : u ≤ N then
        match hru : runStep step u s0 with
        | .inl _ => ⟨0, hN_pos⟩
        | .inr su => toFin su (runStep_inv_preserve step Inv hpres u hI0 hru)
      else ⟨0, hN_pos⟩
    obtain ⟨a, b, hab, hbN, heq⟩ := fin_pigeonhole_local enc
    have haN : a ≤ N := by omega
    obtain ⟨sa, hra, hIa⟩ := hact a haN
    obtain ⟨sb, hrb, hIb⟩ := hact b hbN
    have hea : enc a = toFin sa hIa := by
      dsimp only [enc]; rw [dite_eq_left haN]
      split
      · rename_i hbad; rw [hra] at hbad; nomatch hbad
      · rename_i su hsu; rw [hra] at hsu; injection hsu with hs; subst hs; rfl
    have heb : enc b = toFin sb hIb := by
      dsimp only [enc]; rw [dite_eq_left hbN]
      split
      · rename_i hbad; rw [hrb] at hbad; nomatch hbad
      · rename_i su hsu; rw [hrb] at hsu; injection hsu with hs; subst hs; rfl
    rw [hea, heb] at heq
    have hsab : sa = sb := hinj sa sb hIa hIb heq
    subst hsab
    rw [show b = a + (b - a) by omega] at hrb
    obtain ⟨sK, hrK⟩ := runStep_repeat_forever step (by omega) hra hrb k
    rw [hk] at hrK; nomatch hrK

private theorem runStep_fin_forever_of_inr {S O : Type} (step : S → O ⊕ S)
    (Inv : S → Prop) (N : Nat)
    (hpres : ∀ s, Inv s → ∀ s', step s = .inr s' → Inv s')
    (toFin : ∀ s, Inv s → Fin N)
    (hinj : ∀ s1 s2 (h1 : Inv s1) (h2 : Inv s2), toFin s1 h1 = toFin s2 h2 → s1 = s2)
    {s0 : S} (hI0 : Inv s0) {sN : S} (hN : runStep step N s0 = .inr sN) :
    ∀ K : Nat, ∃ sK : S, runStep step K s0 = .inr sK ∧ Inv sK := by
  intro K
  cases hrK : runStep step K s0 with
  | inl o =>
    have hbad := runStep_fin_stabilize step Inv N hpres toFin hinj hI0 hrK
    rw [hN] at hbad; nomatch hbad
  | inr sK => exact ⟨sK, rfl, runStep_inv_preserve step Inv hpres K hI0 hrK⟩

/-! ### 1. Compositional 4-Port Crossing-Diagram Monoid -/

/-- Outcome of entering a tape segment from its left or right boundary. -/
inductive ExitOutcome (Q : Nat) where
  | diverge
  | halt (ans : Bool)
  | exitLeft (q : Fin Q)
  | exitRight (q : Fin Q)
  deriving DecidableEq

/-- Four-port deterministic crossing diagram on `Q` states: `D false q` gives the outcome when
entering from the left endpoint in state `q`, and `D true q` when entering from the right endpoint
in state `q`. -/
abbrev CrossingDiagram (Q : Nat) : Type := Bool → Fin Q → ExitOutcome Q

/-- Identity 4-port crossing diagram (empty segment pass-through). -/
def idDiagram (Q : Nat) : CrossingDiagram Q
  | false, q => .exitRight q
  | true, q => .exitLeft q

/-- Single internal-boundary ping-pong transition between left diagram `D1` and right diagram `D2`.
`goingLeft = true` evaluates `D1 true q`; `goingLeft = false` evaluates `D2 false q`. -/
def pingPongStep {Q : Nat} (D1 D2 : CrossingDiagram Q) (st : Bool × Fin Q) :
    ExitOutcome Q ⊕ (Bool × Fin Q) :=
  if st.1 then
    match D1 true st.2 with
    | .diverge => .inl .diverge
    | .halt ans => .inl (.halt ans)
    | .exitLeft q' => .inl (.exitLeft q')
    | .exitRight q' => .inr (false, q')
  else
    match D2 false st.2 with
    | .diverge => .inl .diverge
    | .halt ans => .inl (.halt ans)
    | .exitRight q' => .inl (.exitRight q')
    | .exitLeft q' => .inr (true, q')

/-- Bounded ping-pong evaluation across the internal boundary between `D1` and `D2`. -/
def pingPong {Q : Nat} (D1 D2 : CrossingDiagram Q) : Nat → Bool → Fin Q → ExitOutcome Q
  | 0, _, _ => .diverge
  | k + 1, goingLeft, q =>
    if goingLeft then
      match D1 true q with
      | .diverge => .diverge
      | .halt ans => .halt ans
      | .exitLeft q' => .exitLeft q'
      | .exitRight q' => pingPong D1 D2 k false q'
    else
      match D2 false q with
      | .diverge => .diverge
      | .halt ans => .halt ans
      | .exitRight q' => .exitRight q'
      | .exitLeft q' => pingPong D1 D2 k true q'

/-- Compositional product of two adjacent crossing diagrams `D1` (left) and `D2` (right) using
`2 * Q + 1` ping-pong fuel across the internal cut. -/
def composeDiagram {Q : Nat} (D1 D2 : CrossingDiagram Q) : CrossingDiagram Q
  | false, q =>
    match D1 false q with
    | .diverge => .diverge
    | .halt ans => .halt ans
    | .exitLeft q' => .exitLeft q'
    | .exitRight q' => pingPong D1 D2 (2 * Q + 1) false q'
  | true, q =>
    match D2 true q with
    | .diverge => .diverge
    | .halt ans => .halt ans
    | .exitRight q' => .exitRight q'
    | .exitLeft q' => pingPong D1 D2 (2 * Q + 1) true q'

private theorem composeDiagram_false {Q : Nat} (D1 D2 : CrossingDiagram Q) (q : Fin Q) :
    composeDiagram D1 D2 false q =
      match D1 false q with
      | .diverge => .diverge
      | .halt ans => .halt ans
      | .exitLeft q' => .exitLeft q'
      | .exitRight q' => pingPong D1 D2 (2 * Q + 1) false q' := rfl

private theorem composeDiagram_true {Q : Nat} (D1 D2 : CrossingDiagram Q) (q : Fin Q) :
    composeDiagram D1 D2 true q =
      match D2 true q with
      | .diverge => .diverge
      | .halt ans => .halt ans
      | .exitRight q' => .exitRight q'
      | .exitLeft q' => pingPong D1 D2 (2 * Q + 1) true q' := rfl

private theorem pingPong_eq_runStep {Q : Nat} (D1 D2 : CrossingDiagram Q) :
    ∀ (k : Nat) (goingLeft : Bool) (q : Fin Q),
      pingPong D1 D2 k goingLeft q =
        match runStep (pingPongStep D1 D2) k (goingLeft, q) with
        | .inl o => o
        | .inr _ => .diverge
  | 0, _, _ => rfl
  | k + 1, true, q => by
    dsimp only [pingPong, runStep, pingPongStep]
    cases D1 true q with
    | diverge => rfl
    | halt ans => rfl
    | exitLeft q' => rfl
    | exitRight q' => exact pingPong_eq_runStep D1 D2 k false q'
  | k + 1, false, q => by
    dsimp only [pingPong, runStep, pingPongStep]
    cases D2 false q with
    | diverge => rfl
    | halt ans => rfl
    | exitRight q' => rfl
    | exitLeft q' => exact pingPong_eq_runStep D1 D2 k true q'

private def encodeBoolFin {Q : Nat} (st : Bool × Fin Q) : Fin (2 * Q) :=
  pairFinLocal (if st.1 then ⟨1, by omega⟩ else ⟨0, by omega⟩) st.2

private theorem encodeBoolFin_inj {Q : Nat} (s1 s2 : Bool × Fin Q)
    (heq : encodeBoolFin s1 = encodeBoolFin s2) : s1 = s2 := by
  obtain ⟨hb, hq⟩ := pairFinLocal_inj heq
  cases s1 with | mk b1 q1 =>
  cases s2 with | mk b2 q2 =>
  dsimp only at hb hq
  cases b1 <;> cases b2 <;> simp at hb <;> subst hq <;> rfl

private theorem pingPong_eq_iff {Q : Nat} (D1 D2 : CrossingDiagram Q)
    (goingLeft : Bool) (q : Fin Q) {o : ExitOutcome Q} (ho : o ≠ .diverge) :
    pingPong D1 D2 (2 * Q + 1) goingLeft q = o ↔
      ∃ k : Nat, runStep (pingPongStep D1 D2) k (goingLeft, q) = .inl o := by
  rw [pingPong_eq_runStep]
  constructor
  · intro h
    cases hr : runStep (pingPongStep D1 D2) (2 * Q + 1) (goingLeft, q) with
    | inl o' =>
      rw [hr] at h; subst h; exact ⟨2 * Q + 1, hr⟩
    | inr _ =>
      rw [hr] at h; exact absurd h.symm ho
  · rintro ⟨k, hk⟩
    have h2Q := runStep_fin_stabilize (pingPongStep D1 D2) (fun _ => True) (2 * Q)
      (fun _ _ _ _ => trivial) (fun st _ => encodeBoolFin st)
      (fun s1 s2 _ _ h => encodeBoolFin_inj s1 s2 h) trivial hk
    have h2Q1 := runStep_inl_mono (pingPongStep D1 D2) h2Q (by omega : 2 * Q ≤ 2 * Q + 1)
    rw [h2Q1]

private inductive Block3 where
  | b0 | b1 | b2

private def step3 {Q : Nat} (D1 D2 D3 : CrossingDiagram Q) :
    Block3 × Bool × Fin Q → ExitOutcome Q ⊕ (Block3 × Bool × Fin Q)
  | (.b0, side, q) =>
    match D1 side q with
    | .diverge => .inl .diverge
    | .halt ans => .inl (.halt ans)
    | .exitLeft q' => .inl (.exitLeft q')
    | .exitRight q' => .inr (.b1, false, q')
  | (.b1, side, q) =>
    match D2 side q with
    | .diverge => .inl .diverge
    | .halt ans => .inl (.halt ans)
    | .exitLeft q' => .inr (.b0, true, q')
    | .exitRight q' => .inr (.b2, false, q')
  | (.b2, side, q) =>
    match D3 side q with
    | .diverge => .inl .diverge
    | .halt ans => .inl (.halt ans)
    | .exitLeft q' => .inr (.b1, true, q')
    | .exitRight q' => .inl (.exitRight q')

private def entry3 {Q : Nat} (side : Bool) (q : Fin Q) : Block3 × Bool × Fin Q :=
  if side then (.b2, true, q) else (.b0, false, q)

private theorem pingPong_to_step3_left {Q : Nat} (D1 D2 D3 : CrossingDiagram Q) :
    ∀ (k : Nat) (goingLeft : Bool) (q : Fin Q) (o : ExitOutcome Q),
      runStep (pingPongStep D1 D2) k (goingLeft, q) = .inl o →
      let st0 : Block3 × Bool × Fin Q :=
        if goingLeft then (.b0, true, q) else (.b1, false, q)
      match o with
      | .exitRight q' => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inr (.b2, false, q')
      | _ => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inl o
  | 0, _, _, _, h => nomatch h
  | k + 1, true, q, o, h => by
    dsimp only [runStep, pingPongStep, ↓reduceIte] at h
    cases hD1 : D1 true q with
    | diverge =>
      rw [hD1] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]⟩
    | halt ans =>
      rw [hD1] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]⟩
    | exitLeft q' =>
      rw [hD1] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]⟩
    | exitRight q' =>
      rw [hD1] at h
      have ih := pingPong_to_step3_left D1 D2 D3 k false q' o h
      cases o with
      | diverge => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]; exact hm⟩
      | halt ans => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD1]; exact hm⟩
  | k + 1, false, q, o, h => by
    dsimp only [runStep, pingPongStep, Bool.false_eq_true, ↓reduceIte] at h
    cases hD2 : D2 false q with
    | diverge =>
      rw [hD2] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | halt ans =>
      rw [hD2] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | exitRight q' =>
      rw [hD2] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | exitLeft q' =>
      rw [hD2] at h
      have ih := pingPong_to_step3_left D1 D2 D3 k true q' o h
      cases o with
      | diverge => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩
      | halt ans => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩

private theorem compose12_to_step3 {Q : Nat} (D1 D2 D3 : CrossingDiagram Q)
    (side : Bool) (q : Fin Q) {o : ExitOutcome Q} (ho : o ≠ .diverge)
    (h : composeDiagram D1 D2 side q = o) :
    let st0 : Block3 × Bool × Fin Q :=
      if side then (.b1, true, q) else (.b0, false, q)
    match o with
    | .exitRight q' => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inr (.b2, false, q')
    | _ => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inl o := by
  cases side with
  | false =>
    dsimp only [composeDiagram] at h
    cases hD1 : D1 false q with
    | diverge => rw [hD1] at h; exact absurd h.symm ho
    | halt ans => rw [hD1] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD1]⟩
    | exitLeft q' => rw [hD1] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD1]⟩
    | exitRight q' =>
      rw [hD1] at h
      obtain ⟨k, hk⟩ := (pingPong_eq_iff D1 D2 false q' ho).mp h
      have hlift := pingPong_to_step3_left D1 D2 D3 k false q' o hk
      cases o with
      | diverge => exact absurd rfl ho
      | halt ans => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD1]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD1]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD1]; exact hm⟩
  | true =>
    dsimp only [composeDiagram] at h
    cases hD2 : D2 true q with
    | diverge => rw [hD2] at h; exact absurd h.symm ho
    | halt ans => rw [hD2] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]⟩
    | exitRight q' => rw [hD2] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]⟩
    | exitLeft q' =>
      rw [hD2] at h
      obtain ⟨k, hk⟩ := (pingPong_eq_iff D1 D2 true q' ho).mp h
      have hlift := pingPong_to_step3_left D1 D2 D3 k true q' o hk
      cases o with
      | diverge => exact absurd rfl ho
      | halt ans => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩

private theorem pingPong_to_step3_right {Q : Nat} (D1 D2 D3 : CrossingDiagram Q) :
    ∀ (k : Nat) (goingLeft : Bool) (q : Fin Q) (o : ExitOutcome Q),
      runStep (pingPongStep D2 D3) k (goingLeft, q) = .inl o →
      let st0 : Block3 × Bool × Fin Q :=
        if goingLeft then (.b1, true, q) else (.b2, false, q)
      match o with
      | .exitLeft q' => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inr (.b0, true, q')
      | _ => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inl o
  | 0, _, _, _, h => nomatch h
  | k + 1, true, q, o, h => by
    dsimp only [runStep, pingPongStep, ↓reduceIte] at h
    cases hD2 : D2 true q with
    | diverge =>
      rw [hD2] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]⟩
    | halt ans =>
      rw [hD2] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]⟩
    | exitLeft q' =>
      rw [hD2] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]⟩
    | exitRight q' =>
      rw [hD2] at h
      have ih := pingPong_to_step3_right D1 D2 D3 k false q' o h
      cases o with
      | diverge => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩
      | halt ans => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD2]; exact hm⟩
  | k + 1, false, q, o, h => by
    dsimp only [runStep, pingPongStep, Bool.false_eq_true, ↓reduceIte] at h
    cases hD3 : D3 false q with
    | diverge =>
      rw [hD3] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
    | halt ans =>
      rw [hD3] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
    | exitRight q' =>
      rw [hD3] at h; injection h with ho; subst ho
      exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
    | exitLeft q' =>
      rw [hD3] at h
      have ih := pingPong_to_step3_right D1 D2 D3 k true q' o h
      cases o with
      | diverge => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩
      | halt ans => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩

private theorem compose23_to_step3 {Q : Nat} (D1 D2 D3 : CrossingDiagram Q)
    (side : Bool) (q : Fin Q) {o : ExitOutcome Q} (ho : o ≠ .diverge)
    (h : composeDiagram D2 D3 side q = o) :
    let st0 : Block3 × Bool × Fin Q :=
      if side then (.b2, true, q) else (.b1, false, q)
    match o with
    | .exitLeft q' => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inr (.b0, true, q')
    | _ => ∃ m, runStep (step3 D1 D2 D3) m st0 = .inl o := by
  cases side with
  | false =>
    dsimp only [composeDiagram] at h
    cases hD2 : D2 false q with
    | diverge => rw [hD2] at h; exact absurd h.symm ho
    | halt ans => rw [hD2] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | exitLeft q' => rw [hD2] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | exitRight q' =>
      rw [hD2] at h
      obtain ⟨k, hk⟩ := (pingPong_eq_iff D2 D3 false q' ho).mp h
      have hlift := pingPong_to_step3_right D1 D2 D3 k false q' o hk
      cases o with
      | diverge => exact absurd rfl ho
      | halt ans => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩
  | true =>
    dsimp only [composeDiagram] at h
    cases hD3 : D3 true q with
    | diverge => rw [hD3] at h; exact absurd h.symm ho
    | halt ans => rw [hD3] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD3]⟩
    | exitRight q' => rw [hD3] at h; subst h; exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [hD3]⟩
    | exitLeft q' =>
      rw [hD3] at h
      obtain ⟨k, hk⟩ := (pingPong_eq_iff D2 D3 true q' ho).mp h
      have hlift := pingPong_to_step3_right D1 D2 D3 k true q' o hk
      cases o with
      | diverge => exact absurd rfl ho
      | halt ans => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD3]; exact hm⟩
      | exitLeft q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD3]; exact hm⟩
      | exitRight q'' => obtain ⟨m, hm⟩ := hlift; exact ⟨m + 1, by simp only [runStep, step3, ↓reduceIte]; rw [hD3]; exact hm⟩

private theorem step3_peel_left_block {Q : Nat} (D1 D2 D3 : CrossingDiagram Q) :
    ∀ (k : Nat) (goingLeft : Bool) (q : Fin Q) {o : ExitOutcome Q},
      o ≠ .diverge →
      runStep (step3 D1 D2 D3) k
        (if goingLeft then (.b0, true, q) else (.b1, false, q)) = .inl o →
      ((∀ q', o ≠ .exitRight q') ∧ pingPong D1 D2 (2 * Q + 1) goingLeft q = o) ∨
        (∃ (q' : Fin Q) (rem : Nat), rem < k ∧
          pingPong D1 D2 (2 * Q + 1) goingLeft q = .exitRight q' ∧
          runStep (step3 D1 D2 D3) rem (.b2, false, q') = .inl o)
  | 0, _, _, _, _, h => nomatch h
  | k + 1, true, q, o, ho, h => by
    simp only [runStep, step3, ↓reduceIte] at h
    cases hD1 : D1 true q with
    | diverge => rw [hD1] at h; injection h with hbad; exact absurd hbad.symm ho
    | halt ans =>
      rw [hD1] at h; injection h with hEq; subst hEq
      left
      refine ⟨(fun _ hbad => nomatch hbad), ?_⟩
      exact (pingPong_eq_iff D1 D2 true q ho).mpr ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]⟩
    | exitLeft q' =>
      rw [hD1] at h; injection h with hEq; subst hEq
      left
      refine ⟨(fun _ hbad => nomatch hbad), ?_⟩
      exact (pingPong_eq_iff D1 D2 true q ho).mpr ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]⟩
    | exitRight q' =>
      rw [hD1] at h
      rcases step3_peel_left_block D1 D2 D3 k false q' ho h with ⟨hnr, h1⟩ | ⟨q'', rem, hrem, hpp, hst⟩
      · left
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D1 D2 false q' ho).mp h1
        exact ⟨hnr, (pingPong_eq_iff D1 D2 true q ho).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]; exact hm⟩⟩
      · right
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D1 D2 false q' (by intro hbad; nomatch hbad)).mp hpp
        refine ⟨q'', rem, by omega, ?_, hst⟩
        exact (pingPong_eq_iff D1 D2 true q (by intro hbad; nomatch hbad)).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]; exact hm⟩
  | k + 1, false, q, o, ho, h => by
    simp only [runStep, step3, Bool.false_eq_true, ↓reduceIte] at h
    cases hD2 : D2 false q with
    | diverge => rw [hD2] at h; injection h with hbad; exact absurd hbad.symm ho
    | halt ans =>
      rw [hD2] at h; injection h with hEq; subst hEq
      left
      refine ⟨(fun _ hbad => nomatch hbad), ?_⟩
      exact (pingPong_eq_iff D1 D2 false q ho).mpr ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | exitRight q' =>
      rw [hD2] at h
      right
      refine ⟨q', k, Nat.lt_succ_self k, ?_, h⟩
      exact (pingPong_eq_iff D1 D2 false q (by intro hbad; nomatch hbad)).mpr
        ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD2]⟩
    | exitLeft q' =>
      rw [hD2] at h
      rcases step3_peel_left_block D1 D2 D3 k true q' ho h with ⟨hnr, h1⟩ | ⟨q'', rem, hrem, hpp, hst⟩
      · left
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D1 D2 true q' ho).mp h1
        exact ⟨hnr, (pingPong_eq_iff D1 D2 false q ho).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩⟩
      · right
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D1 D2 true q' (by intro hbad; nomatch hbad)).mp hpp
        refine ⟨q'', rem, by omega, ?_, hst⟩
        exact (pingPong_eq_iff D1 D2 false q (by intro hbad; nomatch hbad)).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD2]; exact hm⟩

private theorem step3_peel_right_block {Q : Nat} (D1 D2 D3 : CrossingDiagram Q) :
    ∀ (k : Nat) (goingLeft : Bool) (q : Fin Q) {o : ExitOutcome Q},
      o ≠ .diverge →
      runStep (step3 D1 D2 D3) k
        (if goingLeft then (.b1, true, q) else (.b2, false, q)) = .inl o →
      ((∀ q', o ≠ .exitLeft q') ∧ pingPong D2 D3 (2 * Q + 1) goingLeft q = o) ∨
        (∃ (q' : Fin Q) (rem : Nat), rem < k ∧
          pingPong D2 D3 (2 * Q + 1) goingLeft q = .exitLeft q' ∧
          runStep (step3 D1 D2 D3) rem (.b0, true, q') = .inl o)
  | 0, _, _, _, _, h => nomatch h
  | k + 1, true, q, o, ho, h => by
    simp only [runStep, step3, ↓reduceIte] at h
    cases hD2 : D2 true q with
    | diverge => rw [hD2] at h; injection h with hbad; exact absurd hbad.symm ho
    | halt ans =>
      rw [hD2] at h; injection h with hEq; subst hEq
      left
      refine ⟨(fun _ hbad => nomatch hbad), ?_⟩
      exact (pingPong_eq_iff D2 D3 true q ho).mpr ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD2]⟩
    | exitLeft q' =>
      rw [hD2] at h
      right
      refine ⟨q', k, Nat.lt_succ_self k, ?_, h⟩
      exact (pingPong_eq_iff D2 D3 true q (by intro hbad; nomatch hbad)).mpr
        ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD2]⟩
    | exitRight q' =>
      rw [hD2] at h
      rcases step3_peel_right_block D1 D2 D3 k false q' ho h with ⟨hnl, h1⟩ | ⟨q'', rem, hrem, hpp, hst⟩
      · left
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D2 D3 false q' ho).mp h1
        exact ⟨hnl, (pingPong_eq_iff D2 D3 true q ho).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD2]; exact hm⟩⟩
      · right
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D2 D3 false q' (by intro hbad; nomatch hbad)).mp hpp
        refine ⟨q'', rem, by omega, ?_, hst⟩
        exact (pingPong_eq_iff D2 D3 true q (by intro hbad; nomatch hbad)).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD2]; exact hm⟩
  | k + 1, false, q, o, ho, h => by
    simp only [runStep, step3, Bool.false_eq_true, ↓reduceIte] at h
    cases hD3 : D3 false q with
    | diverge => rw [hD3] at h; injection h with hbad; exact absurd hbad.symm ho
    | halt ans =>
      rw [hD3] at h; injection h with hEq; subst hEq
      left
      refine ⟨(fun _ hbad => nomatch hbad), ?_⟩
      exact (pingPong_eq_iff D2 D3 false q ho).mpr ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
    | exitRight q' =>
      rw [hD3] at h; injection h with hEq; subst hEq
      left
      refine ⟨(fun _ hbad => nomatch hbad), ?_⟩
      exact (pingPong_eq_iff D2 D3 false q ho).mpr ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
    | exitLeft q' =>
      rw [hD3] at h
      rcases step3_peel_right_block D1 D2 D3 k true q' ho h with ⟨hnl, h1⟩ | ⟨q'', rem, hrem, hpp, hst⟩
      · left
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D2 D3 true q' ho).mp h1
        exact ⟨hnl, (pingPong_eq_iff D2 D3 false q ho).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩⟩
      · right
        obtain ⟨m, hm⟩ := (pingPong_eq_iff D2 D3 true q' (by intro hbad; nomatch hbad)).mp hpp
        refine ⟨q'', rem, by omega, ?_, hst⟩
        exact (pingPong_eq_iff D2 D3 false q (by intro hbad; nomatch hbad)).mpr
          ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩

private theorem compose_left_iff_step3 {Q : Nat} (D1 D2 D3 : CrossingDiagram Q)
    (side : Bool) (q : Fin Q) {o : ExitOutcome Q} (ho : o ≠ .diverge) :
    composeDiagram (composeDiagram D1 D2) D3 side q = o ↔
      ∃ k, runStep (step3 D1 D2 D3) k (entry3 side q) = .inl o := by
  have hpp_fwd : ∀ (k : Nat) (goingLeft : Bool) (p : Fin Q),
      runStep (pingPongStep (composeDiagram D1 D2) D3) k (goingLeft, p) = .inl o →
      ∃ m, runStep (step3 D1 D2 D3) m
        (if goingLeft then (.b1, true, p) else (.b2, false, p)) = .inl o := by
    intro k
    induction k with
    | zero => intro _ _ h; nomatch h
    | succ k ih =>
      intro goingLeft p h
      cases goingLeft with
      | true =>
        dsimp only [runStep, pingPongStep, ↓reduceIte] at h
        cases h12 : composeDiagram D1 D2 true p with
        | diverge => rw [h12] at h; injection h with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [h12] at h; injection h with hEq; subst hEq
          exact compose12_to_step3 D1 D2 D3 true p ho h12
        | exitLeft q' =>
          rw [h12] at h; injection h with hEq; subst hEq
          exact compose12_to_step3 D1 D2 D3 true p ho h12
        | exitRight q' =>
          rw [h12] at h
          obtain ⟨m1, hm1⟩ := compose12_to_step3 D1 D2 D3 true p (by intro hb; nomatch hb) h12
          obtain ⟨m2, hm2⟩ := ih false q' h
          refine ⟨m1 + m2, ?_⟩
          simp only [↓reduceIte] at hm1 ⊢
          rw [runStep_add (step3 D1 D2 D3) m1 m2, hm1]; exact hm2
      | false =>
        dsimp only [runStep, pingPongStep, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : D3 false p with
        | diverge => rw [h3] at h; injection h with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [h3] at h; injection h with hEq; subst hEq
          exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [h3]⟩
        | exitRight q' =>
          rw [h3] at h; injection h with hEq; subst hEq
          exact ⟨1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [h3]⟩
        | exitLeft q' =>
          rw [h3] at h
          obtain ⟨m2, hm2⟩ := ih true q' h
          exact ⟨m2 + 1, by simp only [runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [h3]; exact hm2⟩
  have hpp_bwd : ∀ (n : Nat) (k : Nat), k ≤ n → ∀ (goingLeft : Bool) (p : Fin Q),
      runStep (step3 D1 D2 D3) k
        (if goingLeft then (.b1, true, p) else (.b2, false, p)) = .inl o →
      ∃ m, runStep (pingPongStep (composeDiagram D1 D2) D3) m (goingLeft, p) = .inl o := by
    intro n
    induction n with
    | zero =>
      intro k hk _ _ h; have hk0 : k = 0 := (by omega); subst hk0; nomatch h
    | succ n ih =>
      intro k hk goingLeft p h
      cases k with
      | zero => nomatch h
      | succ k' =>
        cases goingLeft with
        | true =>
          simp only [runStep, step3, ↓reduceIte] at h
          cases hD2 : D2 true p with
          | diverge => rw [hD2] at h; injection h with hbad; exact absurd hbad.symm ho
          | halt ans =>
            rw [hD2] at h; injection h with hEq; subst hEq
            have h12 : composeDiagram D1 D2 true p = .halt ans := by simp [composeDiagram, hD2]
            exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h12]⟩
          | exitRight q' =>
            rw [hD2] at h
            have h12 : composeDiagram D1 D2 true p = .exitRight q' := by simp [composeDiagram, hD2]
            obtain ⟨m, hm⟩ := ih k' (by omega) false q' h
            exact ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h12]; exact hm⟩
          | exitLeft q' =>
            rw [hD2] at h
            rcases step3_peel_left_block D1 D2 D3 k' true q' ho h with ⟨hnr, hdone⟩ | ⟨q'', rem, hrem, hpp, hst⟩
            · have h12 : composeDiagram D1 D2 true p = o := by simp [composeDiagram, hD2, hdone]
              cases o with
              | diverge => exact absurd rfl ho
              | halt ans => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h12]⟩
              | exitLeft q'' => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h12]⟩
              | exitRight q'' => exact absurd rfl (hnr q'')
            · have h12 : composeDiagram D1 D2 true p = .exitRight q'' := by simp [composeDiagram, hD2, hpp]
              obtain ⟨m, hm⟩ := ih rem (by omega) false q'' hst
              exact ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h12]; exact hm⟩
        | false =>
          simp only [runStep, step3, Bool.false_eq_true, ↓reduceIte] at h
          cases hD3 : D3 false p with
          | diverge => rw [hD3] at h; injection h with hbad; exact absurd hbad.symm ho
          | halt ans =>
            rw [hD3] at h; injection h with hEq; subst hEq
            exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
          | exitRight q' =>
            rw [hD3] at h; injection h with hEq; subst hEq
            exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]⟩
          | exitLeft q' =>
            rw [hD3] at h
            obtain ⟨m, hm⟩ := ih k' (by omega) true q' h
            exact ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [hD3]; exact hm⟩
  constructor
  · intro h
    cases side with
    | false =>
      rw [composeDiagram_false] at h
      cases h12 : composeDiagram D1 D2 false q with
      | diverge => rw [h12] at h; exact absurd h.symm ho
      | halt ans =>
        rw [h12] at h; subst h
        exact compose12_to_step3 D1 D2 D3 false q ho h12
      | exitLeft q' =>
        rw [h12] at h; subst h
        exact compose12_to_step3 D1 D2 D3 false q ho h12
      | exitRight q' =>
        rw [h12] at h
        obtain ⟨k, hk⟩ := (pingPong_eq_iff (composeDiagram D1 D2) D3 false q' ho).mp h
        obtain ⟨m1, hm1⟩ := compose12_to_step3 D1 D2 D3 false q (by intro hb; nomatch hb) h12
        obtain ⟨m2, hm2⟩ := hpp_fwd k false q' hk
        refine ⟨m1 + m2, ?_⟩
        simp only [entry3, Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
        rw [runStep_add (step3 D1 D2 D3) m1 m2, hm1]; exact hm2
    | true =>
      dsimp only [composeDiagram] at h
      cases h3 : D3 true q with
      | diverge => rw [h3] at h; exact absurd h.symm ho
      | halt ans => rw [h3] at h; subst h; exact ⟨1, by simp only [entry3, runStep, step3, ↓reduceIte]; rw [h3]⟩
      | exitRight q' => rw [h3] at h; subst h; exact ⟨1, by simp only [entry3, runStep, step3, ↓reduceIte]; rw [h3]⟩
      | exitLeft q' =>
        rw [h3] at h
        obtain ⟨k, hk⟩ := (pingPong_eq_iff (composeDiagram D1 D2) D3 true q' ho).mp h
        obtain ⟨m, hm⟩ := hpp_fwd k true q' hk
        exact ⟨m + 1, by simp only [entry3, runStep, step3, ↓reduceIte]; rw [h3]; exact hm⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero => nomatch hk
    | succ k' =>
      cases side with
      | false =>
        simp only [entry3, Bool.false_eq_true, ↓reduceIte, runStep, step3] at hk
        cases hD1 : D1 false q with
        | diverge => rw [hD1] at hk; injection hk with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [hD1] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD1]
        | exitLeft q' =>
          rw [hD1] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD1]
        | exitRight q' =>
          rw [hD1] at hk
          rcases step3_peel_left_block D1 D2 D3 k' false q' ho hk with ⟨hnr, hdone⟩ | ⟨q'', rem, _, hpp, hst⟩
          · have h12 : composeDiagram D1 D2 false q = o := by simp [composeDiagram, hD1, hdone]
            cases o with
            | diverge => exact absurd rfl ho
            | halt ans => rw [composeDiagram_false, h12]
            | exitLeft q'' => rw [composeDiagram_false, h12]
            | exitRight q'' => exact absurd rfl (hnr q'')
          · have h12 : composeDiagram D1 D2 false q = .exitRight q'' := by simp [composeDiagram, hD1, hpp]
            rw [composeDiagram_false, h12]
            exact (pingPong_eq_iff (composeDiagram D1 D2) D3 false q'' ho).mpr
              (hpp_bwd rem rem (Nat.le_refl _) false q'' hst)
      | true =>
        simp only [entry3, ↓reduceIte, runStep, step3] at hk
        cases hD3 : D3 true q with
        | diverge => rw [hD3] at hk; injection hk with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [hD3] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD3]
        | exitRight q' =>
          rw [hD3] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD3]
        | exitLeft q' =>
          rw [hD3] at hk
          dsimp only [composeDiagram]; rw [hD3]
          exact (pingPong_eq_iff (composeDiagram D1 D2) D3 true q' ho).mpr
            (hpp_bwd k' k' (Nat.le_refl _) true q' hk)

private theorem compose_right_iff_step3 {Q : Nat} (D1 D2 D3 : CrossingDiagram Q)
    (side : Bool) (q : Fin Q) {o : ExitOutcome Q} (ho : o ≠ .diverge) :
    composeDiagram D1 (composeDiagram D2 D3) side q = o ↔
      ∃ k, runStep (step3 D1 D2 D3) k (entry3 side q) = .inl o := by
  have hpp_fwd : ∀ (k : Nat) (goingLeft : Bool) (p : Fin Q),
      runStep (pingPongStep D1 (composeDiagram D2 D3)) k (goingLeft, p) = .inl o →
      ∃ m, runStep (step3 D1 D2 D3) m
        (if goingLeft then (.b0, true, p) else (.b1, false, p)) = .inl o := by
    intro k
    induction k with
    | zero => intro _ _ h; nomatch h
    | succ k ih =>
      intro goingLeft p h
      cases goingLeft with
      | true =>
        dsimp only [runStep, pingPongStep, ↓reduceIte] at h
        cases h1 : D1 true p with
        | diverge => rw [h1] at h; injection h with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [h1] at h; injection h with hEq; subst hEq
          exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [h1]⟩
        | exitLeft q' =>
          rw [h1] at h; injection h with hEq; subst hEq
          exact ⟨1, by simp only [runStep, step3, ↓reduceIte]; rw [h1]⟩
        | exitRight q' =>
          rw [h1] at h
          obtain ⟨m2, hm2⟩ := ih false q' h
          exact ⟨m2 + 1, by simp only [runStep, step3, ↓reduceIte]; rw [h1]; exact hm2⟩
      | false =>
        dsimp only [runStep, pingPongStep, Bool.false_eq_true, ↓reduceIte] at h
        cases h23 : composeDiagram D2 D3 false p with
        | diverge => rw [h23] at h; injection h with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [h23] at h; injection h with hEq; subst hEq
          exact compose23_to_step3 D1 D2 D3 false p ho h23
        | exitRight q' =>
          rw [h23] at h; injection h with hEq; subst hEq
          exact compose23_to_step3 D1 D2 D3 false p ho h23
        | exitLeft q' =>
          rw [h23] at h
          obtain ⟨m1, hm1⟩ := compose23_to_step3 D1 D2 D3 false p (by intro hb; nomatch hb) h23
          obtain ⟨m2, hm2⟩ := ih true q' h
          refine ⟨m1 + m2, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hm1 ⊢
          rw [runStep_add (step3 D1 D2 D3) m1 m2, hm1]; exact hm2
  have hpp_bwd : ∀ (n : Nat) (k : Nat), k ≤ n → ∀ (goingLeft : Bool) (p : Fin Q),
      runStep (step3 D1 D2 D3) k
        (if goingLeft then (.b0, true, p) else (.b1, false, p)) = .inl o →
      ∃ m, runStep (pingPongStep D1 (composeDiagram D2 D3)) m (goingLeft, p) = .inl o := by
    intro n
    induction n with
    | zero =>
      intro k hk _ _ h; have hk0 : k = 0 := (by omega); subst hk0; nomatch h
    | succ n ih =>
      intro k hk goingLeft p h
      cases k with
      | zero => nomatch h
      | succ k' =>
        cases goingLeft with
        | true =>
          simp only [runStep, step3, ↓reduceIte] at h
          cases hD1 : D1 true p with
          | diverge => rw [hD1] at h; injection h with hbad; exact absurd hbad.symm ho
          | halt ans =>
            rw [hD1] at h; injection h with hEq; subst hEq
            exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]⟩
          | exitLeft q' =>
            rw [hD1] at h; injection h with hEq; subst hEq
            exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]⟩
          | exitRight q' =>
            rw [hD1] at h
            obtain ⟨m, hm⟩ := ih k' (by omega) false q' h
            exact ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [hD1]; exact hm⟩
        | false =>
          simp only [runStep, step3, Bool.false_eq_true, ↓reduceIte] at h
          cases hD2 : D2 false p with
          | diverge => rw [hD2] at h; injection h with hbad; exact absurd hbad.symm ho
          | halt ans =>
            rw [hD2] at h; injection h with hEq; subst hEq
            have h23 : composeDiagram D2 D3 false p = .halt ans := by simp [composeDiagram, hD2]
            exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h23]⟩
          | exitLeft q' =>
            rw [hD2] at h
            have h23 : composeDiagram D2 D3 false p = .exitLeft q' := by simp [composeDiagram, hD2]
            obtain ⟨m, hm⟩ := ih k' (by omega) true q' h
            exact ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h23]; exact hm⟩
          | exitRight q' =>
            rw [hD2] at h
            rcases step3_peel_right_block D1 D2 D3 k' false q' ho h with ⟨hnl, hdone⟩ | ⟨q'', rem, hrem, hpp, hst⟩
            · have h23 : composeDiagram D2 D3 false p = o := by simp [composeDiagram, hD2, hdone]
              cases o with
              | diverge => exact absurd rfl ho
              | halt ans => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h23]⟩
              | exitRight q'' => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h23]⟩
              | exitLeft q'' => exact absurd rfl (hnl q'')
            · have h23 : composeDiagram D2 D3 false p = .exitLeft q'' := by simp [composeDiagram, hD2, hpp]
              obtain ⟨m, hm⟩ := ih rem (by omega) true q'' hst
              exact ⟨m + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h23]; exact hm⟩
  constructor
  · intro h
    cases side with
    | false =>
      dsimp only [composeDiagram] at h
      cases h1 : D1 false q with
      | diverge => rw [h1] at h; exact absurd h.symm ho
      | halt ans => rw [h1] at h; subst h; exact ⟨1, by simp only [entry3, runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [h1]⟩
      | exitLeft q' => rw [h1] at h; subst h; exact ⟨1, by simp only [entry3, runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [h1]⟩
      | exitRight q' =>
        rw [h1] at h
        obtain ⟨k, hk⟩ := (pingPong_eq_iff D1 (composeDiagram D2 D3) false q' ho).mp h
        obtain ⟨m, hm⟩ := hpp_fwd k false q' hk
        exact ⟨m + 1, by simp only [entry3, runStep, step3, ↓reduceIte, Bool.false_eq_true]; rw [h1]; exact hm⟩
    | true =>
      rw [composeDiagram_true] at h
      cases h23 : composeDiagram D2 D3 true q with
      | diverge => rw [h23] at h; exact absurd h.symm ho
      | halt ans =>
        rw [h23] at h; subst h
        exact compose23_to_step3 D1 D2 D3 true q ho h23
      | exitRight q' =>
        rw [h23] at h; subst h
        exact compose23_to_step3 D1 D2 D3 true q ho h23
      | exitLeft q' =>
        rw [h23] at h
        obtain ⟨k, hk⟩ := (pingPong_eq_iff D1 (composeDiagram D2 D3) true q' ho).mp h
        obtain ⟨m1, hm1⟩ := compose23_to_step3 D1 D2 D3 true q (by intro hb; nomatch hb) h23
        obtain ⟨m2, hm2⟩ := hpp_fwd k true q' hk
        refine ⟨m1 + m2, ?_⟩
        simp only [entry3, ↓reduceIte] at hm1 ⊢
        rw [runStep_add (step3 D1 D2 D3) m1 m2, hm1]; exact hm2
  · rintro ⟨k, hk⟩
    cases k with
    | zero => nomatch hk
    | succ k' =>
      cases side with
      | false =>
        simp only [entry3, Bool.false_eq_true, ↓reduceIte, runStep, step3] at hk
        cases hD1 : D1 false q with
        | diverge => rw [hD1] at hk; injection hk with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [hD1] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD1]
        | exitLeft q' =>
          rw [hD1] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD1]
        | exitRight q' =>
          rw [hD1] at hk
          dsimp only [composeDiagram]; rw [hD1]
          exact (pingPong_eq_iff D1 (composeDiagram D2 D3) false q' ho).mpr
            (hpp_bwd k' k' (Nat.le_refl _) false q' hk)
      | true =>
        simp only [entry3, ↓reduceIte, runStep, step3] at hk
        cases hD3 : D3 true q with
        | diverge => rw [hD3] at hk; injection hk with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [hD3] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD3]
        | exitRight q' =>
          rw [hD3] at hk; injection hk with hEq; subst hEq
          simp [composeDiagram, hD3]
        | exitLeft q' =>
          rw [hD3] at hk
          rcases step3_peel_right_block D1 D2 D3 k' true q' ho hk with ⟨hnl, hdone⟩ | ⟨q'', rem, _, hpp, hst⟩
          · have h23 : composeDiagram D2 D3 true q = o := by simp [composeDiagram, hD3, hdone]
            cases o with
            | diverge => exact absurd rfl ho
            | halt ans => rw [composeDiagram_true, h23]
            | exitRight q'' => rw [composeDiagram_true, h23]
            | exitLeft q'' => exact absurd rfl (hnl q'')
          · have h23 : composeDiagram D2 D3 true q = .exitLeft q'' := by simp [composeDiagram, hD3, hpp]
            rw [composeDiagram_true, h23]
            exact (pingPong_eq_iff D1 (composeDiagram D2 D3) true q'' ho).mpr
              (hpp_bwd rem rem (Nat.le_refl _) true q'' hst)

/-- Associativity of bounded `2 * Q + 1` crossing-diagram composition. -/
theorem composeDiagram_assoc {Q : Nat} (D1 D2 D3 : CrossingDiagram Q) :
    composeDiagram (composeDiagram D1 D2) D3 = composeDiagram D1 (composeDiagram D2 D3) := by
  funext side q
  have hiff : ∀ o : ExitOutcome Q, o ≠ .diverge →
      (composeDiagram (composeDiagram D1 D2) D3 side q = o ↔
       composeDiagram D1 (composeDiagram D2 D3) side q = o) := fun o ho =>
    (compose_left_iff_step3 D1 D2 D3 side q ho).trans (compose_right_iff_step3 D1 D2 D3 side q ho).symm
  cases hL : composeDiagram (composeDiagram D1 D2) D3 side q with
  | diverge =>
    cases hR : composeDiagram D1 (composeDiagram D2 D3) side q with
    | diverge => rfl
    | halt ans =>
      have h := (hiff (.halt ans) (by intro hb; nomatch hb)).mpr hR
      rw [hL] at h; nomatch h
    | exitLeft q' =>
      have h := (hiff (.exitLeft q') (by intro hb; nomatch hb)).mpr hR
      rw [hL] at h; nomatch h
    | exitRight q' =>
      have h := (hiff (.exitRight q') (by intro hb; nomatch hb)).mpr hR
      rw [hL] at h; nomatch h
  | halt ans => exact ((hiff (.halt ans) (by intro hb; nomatch hb)).mp hL).symm
  | exitLeft q' => exact ((hiff (.exitLeft q') (by intro hb; nomatch hb)).mp hL).symm
  | exitRight q' => exact ((hiff (.exitRight q') (by intro hb; nomatch hb)).mp hL).symm

/-- Left identity law for crossing-diagram composition. -/
theorem composeDiagram_id_left {Q : Nat} (D : CrossingDiagram Q) :
    composeDiagram (idDiagram Q) D = D := by
  funext side q
  have hQpos : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le q.val) q.isLt
  cases side with
  | false =>
    dsimp only [composeDiagram, idDiagram, pingPong]
    cases hD : D false q with
    | diverge => rfl
    | halt ans => rfl
    | exitRight q' => rfl
    | exitLeft q' =>
      obtain ⟨m, hm⟩ : ∃ m : Nat, 2 * Q = m + 1 := ⟨2 * Q - 1, by omega⟩
      rw [hm]
      rfl
  | true =>
    dsimp only [composeDiagram]
    cases hD : D true q with
    | diverge => rfl
    | halt ans => rfl
    | exitRight q' => rfl
    | exitLeft q' => rfl

/-- Right identity law for crossing-diagram composition. -/
theorem composeDiagram_id_right {Q : Nat} (D : CrossingDiagram Q) :
    composeDiagram D (idDiagram Q) = D := by
  funext side q
  have hQpos : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le q.val) q.isLt
  cases side with
  | false =>
    dsimp only [composeDiagram]
    cases hD : D false q with
    | diverge => rfl
    | halt ans => rfl
    | exitLeft q' => rfl
    | exitRight q' => rfl
  | true =>
    dsimp only [composeDiagram, idDiagram, pingPong]
    cases hD : D true q with
    | diverge => rfl
    | halt ans => rfl
    | exitLeft q' => rfl
    | exitRight q' =>
      obtain ⟨m, hm⟩ : ∃ m : Nat, 2 * Q = m + 1 := ⟨2 * Q - 1, by omega⟩
      rw [hm]
      rfl

/-- `k`-fold monoid power of a 4-port crossing diagram (`0 ↦ idDiagram Q`,
`k + 1 ↦ composeDiagram (iterDiagram D k) D`). -/
def iterDiagram {Q : Nat} (D : CrossingDiagram Q) : Nat → CrossingDiagram Q
  | 0 => idDiagram Q
  | k + 1 => composeDiagram (iterDiagram D k) D

/-! ### 2. `diagramOfSegment`: soundness, split, finite bound, and splice invariance -/

/-- `ReadOnlyOn M tape a b`: every non-halting transition on a symbol occurring in `[a, b]` writes
back that same symbol unchanged. -/
def ReadOnlyOn (M : Machine) (tape : Int → Fin (M.s + 3)) (a b : Int) : Prop :=
  ∀ (x : Int), a ≤ x → x ≤ b →
    ∀ (p p' : Fin (M.q + 1)) (sym : Fin (M.s + 3)) (d : Move),
      M.δ p (tape x) = .inr (p', sym, d) → sym = tape x

/-- Number of tape-mutating steps executed while the head lies inside `[a, b]`. -/
def segmentMutations {M : Machine} (a b : Int) : Nat → Cfg M → Nat
  | 0, _ => 0
  | t + 1, c =>
    match c.step with
    | .inl _ => 0
    | .inr c' =>
      (if a ≤ c.head ∧ c.head ≤ b ∧ c'.tape c.head ≠ c.tape c.head then 1 else 0) +
        segmentMutations a b t c'

/-- Single read-only step inside the tape segment `[a, b]`. -/
def segStep (M : Machine) (tape : Int → Fin (M.s + 3)) (a b : Int)
    (st : Fin (M.q + 1) × Int) : ExitOutcome (M.q + 1) ⊕ (Fin (M.q + 1) × Int) :=
  match M.δ st.1 (tape st.2) with
  | .inl ans => .inl (.halt ans)
  | .inr (p', _, d) =>
    let h' := d.apply st.2
    if h' < a then .inl (.exitLeft p')
    else if b < h' then .inl (.exitRight p')
    else .inr (p', h')

/-- Four-port crossing diagram extracted from `(M, tape)` on `[a, b]` using
`(M.q + 1) * ((b - a).toNat + 1) + 1` steps of `segStep`. -/
def diagramOfSegment (M : Machine) (tape : Int → Fin (M.s + 3)) (a b : Int) :
    CrossingDiagram (M.q + 1) :=
  let fuel := (M.q + 1) * ((b - a).toNat + 1) + 1
  fun enterFromRight q =>
    if a ≤ b then
      let startPos := if enterFromRight then b else a
      match runStep (segStep M tape a b) fuel (q, startPos) with
      | .inl out => out
      | .inr _ => .diverge
    else
      .diverge

private theorem segStep_inv (M : Machine) (tape : Int → Fin (M.s + 3)) (a b : Int)
    (st : Fin (M.q + 1) × Int) (_ : a ≤ st.2 ∧ st.2 ≤ b) (st' : Fin (M.q + 1) × Int)
    (h : segStep M tape a b st = .inr st') : a ≤ st'.2 ∧ st'.2 ≤ b := by
  dsimp only [segStep] at h
  cases hδ : M.δ st.1 (tape st.2) with
  | inl _ => rw [hδ] at h; nomatch h
  | inr trip =>
    rcases trip with ⟨p', _, d⟩
    rw [hδ] at h; dsimp only at h
    by_cases h1 : d.apply st.2 < a
    · rw [ite_eq_left h1] at h; nomatch h
    · rw [ite_eq_right h1] at h
      by_cases h2 : b < d.apply st.2
      · rw [ite_eq_left h2] at h; nomatch h
      · rw [ite_eq_right h2] at h; injection h with heq; subst heq; omega

private def encodeSegState (Q : Nat) (a b : Int) (st : Fin Q × Int) (h : a ≤ st.2 ∧ st.2 ≤ b) :
    Fin (Q * ((b - a).toNat + 1)) :=
  pairFinLocal st.1 ⟨(st.2 - a).toNat, by omega⟩

private theorem encodeSegState_inj (Q : Nat) (a b : Int)
    (s1 s2 : Fin Q × Int) (h1 : a ≤ s1.2 ∧ s1.2 ≤ b) (h2 : a ≤ s2.2 ∧ s2.2 ≤ b)
    (heq : encodeSegState Q a b s1 h1 = encodeSegState Q a b s2 h2) : s1 = s2 := by
  obtain ⟨hq, hp⟩ := pairFinLocal_inj heq
  have hv : (s1.2 - a).toNat = (s2.2 - a).toNat := congrArg Fin.val hp
  cases s1 with | mk q1 p1 =>
  cases s2 with | mk q2 p2 =>
  dsimp only at hq hv h1 h2
  have hpos : p1 = p2 := by omega
  subst hq; subst hpos; rfl

private theorem segStep_stabilize (M : Machine) (tape : Int → Fin (M.s + 3)) {a b : Int}
    (st0 : Fin (M.q + 1) × Int) (h0 : a ≤ st0.2 ∧ st0.2 ≤ b) {k : Nat} {o : ExitOutcome (M.q + 1)}
    (hk : runStep (segStep M tape a b) k st0 = .inl o) :
    runStep (segStep M tape a b) ((M.q + 1) * ((b - a).toNat + 1)) st0 = .inl o :=
  runStep_fin_stabilize (segStep M tape a b) (fun st => a ≤ st.2 ∧ st.2 ≤ b)
    ((M.q + 1) * ((b - a).toNat + 1))
    (segStep_inv M tape a b) (encodeSegState (M.q + 1) a b)
    (encodeSegState_inj (M.q + 1) a b) h0 hk

private theorem diagramOfSegment_eq_iff (M : Machine) (tape : Int → Fin (M.s + 3)) {a b : Int}
    (hab : a ≤ b) (side : Bool) (q : Fin (M.q + 1)) {o : ExitOutcome (M.q + 1)}
    (ho : o ≠ .diverge) :
    diagramOfSegment M tape a b side q = o ↔
      ∃ k : Nat, runStep (segStep M tape a b) k (q, if side then b else a) = .inl o := by
  dsimp only [diagramOfSegment]
  rw [ite_eq_left hab]
  constructor
  · intro h
    cases hr : runStep (segStep M tape a b) ((M.q + 1) * ((b - a).toNat + 1) + 1)
        (q, if side then b else a) with
    | inl o' => rw [hr] at h; subst h; exact ⟨_, hr⟩
    | inr _ => rw [hr] at h; exact absurd h.symm ho
  · rintro ⟨k, hk⟩
    have h0 : a ≤ (if side then b else a) ∧ (if side then b else a) ≤ b := by
      cases side <;> simp <;> omega
    have hstab := segStep_stabilize M tape (q, if side then b else a) h0 hk
    have hmono := runStep_inl_mono (segStep M tape a b) hstab (Nat.le_succ _)
    rw [hmono]

private theorem segStep_sub_to_full_left (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b c : Int} (hab : a ≤ b) (hbc : b < c) :
    ∀ (k : Nat) (st : Fin (M.q + 1) × Int) (o : ExitOutcome (M.q + 1)),
      a ≤ st.2 ∧ st.2 ≤ b →
      runStep (segStep M tape a b) k st = .inl o →
      match o with
      | .exitRight q' => ∃ m, runStep (segStep M tape a c) m st = .inr (q', b + 1)
      | _ => ∃ m, runStep (segStep M tape a c) m st = .inl o
  | 0, _, _, _, h => nomatch h
  | k + 1, st, o, hst, h => by
    dsimp only [runStep, segStep] at h
    cases hδ : M.δ st.1 (tape st.2) with
    | inl ans =>
      rw [hδ] at h; injection h with ho; subst ho
      exact ⟨1, by dsimp only [runStep, segStep]; rw [hδ]⟩
    | inr trip =>
      rcases trip with ⟨p', sym, d⟩
      rw [hδ] at h; dsimp only at h
      have hmv := move_apply_bounds d st.2
      by_cases hlt : d.apply st.2 < a
      · rw [ite_eq_left hlt] at h; injection h with ho; subst ho
        refine ⟨1, ?_⟩
        dsimp only [runStep, segStep]; rw [hδ]; dsimp only; rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt] at h
        by_cases hgt : b < d.apply st.2
        · rw [ite_eq_left hgt] at h; injection h with ho; subst ho
          have hpos : d.apply st.2 = b + 1 := by omega
          refine ⟨1, ?_⟩
          dsimp only [runStep, segStep]; rw [hδ]; dsimp only
          rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ (c < d.apply st.2)), hpos]
        · rw [ite_eq_right hgt] at h
          have ih := segStep_sub_to_full_left M tape hab hbc k (p', d.apply st.2) o (by omega) h
          have hstep1 : segStep M tape a c st = .inr (p', d.apply st.2) := by
            dsimp only [segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ (c < d.apply st.2))]
          cases o with
          | diverge => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩
          | halt ans => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩
          | exitLeft q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩
          | exitRight q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩

private theorem segStep_sub_to_full_right (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b c : Int} (hab : a ≤ b) (hbc : b < c) :
    ∀ (k : Nat) (st : Fin (M.q + 1) × Int) (o : ExitOutcome (M.q + 1)),
      b + 1 ≤ st.2 ∧ st.2 ≤ c →
      runStep (segStep M tape (b + 1) c) k st = .inl o →
      match o with
      | .exitLeft q' => ∃ m, runStep (segStep M tape a c) m st = .inr (q', b)
      | _ => ∃ m, runStep (segStep M tape a c) m st = .inl o
  | 0, _, _, _, h => nomatch h
  | k + 1, st, o, hst, h => by
    dsimp only [runStep, segStep] at h
    cases hδ : M.δ st.1 (tape st.2) with
    | inl ans =>
      rw [hδ] at h; injection h with ho; subst ho
      exact ⟨1, by dsimp only [runStep, segStep]; rw [hδ]⟩
    | inr trip =>
      rcases trip with ⟨p', sym, d⟩
      rw [hδ] at h; dsimp only at h
      have hmv := move_apply_bounds d st.2
      by_cases hlt : d.apply st.2 < b + 1
      · rw [ite_eq_left hlt] at h; injection h with ho; subst ho
        have hpos : d.apply st.2 = b := by omega
        refine ⟨1, ?_⟩
        dsimp only [runStep, segStep]; rw [hδ]; dsimp only
        rw [ite_eq_right (by omega : ¬ (d.apply st.2 < a)),
            ite_eq_right (by omega : ¬ (c < d.apply st.2)), hpos]
      · rw [ite_eq_right hlt] at h
        by_cases hgt : c < d.apply st.2
        · rw [ite_eq_left hgt] at h; injection h with ho; subst ho
          refine ⟨1, ?_⟩
          dsimp only [runStep, segStep]; rw [hδ]; dsimp only
          rw [ite_eq_right (by omega : ¬ (d.apply st.2 < a)), ite_eq_left hgt]
        · rw [ite_eq_right hgt] at h
          have ih := segStep_sub_to_full_right M tape hab hbc k (p', d.apply st.2) o (by omega) h
          have hstep1 : segStep M tape a c st = .inr (p', d.apply st.2) := by
            dsimp only [segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right (by omega : ¬ (d.apply st.2 < a)), ite_eq_right hgt]
          cases o with
          | diverge => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩
          | halt ans => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩
          | exitLeft q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩
          | exitRight q'' => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by dsimp only [runStep]; rw [hstep1]; exact hm⟩

private theorem segStep_peel_left (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b c : Int} (hab : a ≤ b) (hbc : b < c) :
    ∀ (k : Nat) (st : Fin (M.q + 1) × Int) {o : ExitOutcome (M.q + 1)},
      o ≠ .diverge → a ≤ st.2 ∧ st.2 ≤ b →
      runStep (segStep M tape a c) k st = .inl o →
      ((∀ q', o ≠ .exitRight q') ∧ ∃ m, runStep (segStep M tape a b) m st = .inl o) ∨
        (∃ (q' : Fin (M.q + 1)) (m rem : Nat), rem < k ∧
          runStep (segStep M tape a b) m st = .inl (.exitRight q') ∧
          runStep (segStep M tape a c) rem (q', b + 1) = .inl o)
  | 0, _, _, _, _, h => nomatch h
  | k + 1, st, o, ho, hst, h => by
    dsimp only [runStep, segStep] at h
    cases hδ : M.δ st.1 (tape st.2) with
    | inl ans =>
      rw [hδ] at h; injection h with hEq; subst hEq
      left
      exact ⟨(fun _ hb => nomatch hb), 1, by dsimp only [runStep, segStep]; rw [hδ]⟩
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h; dsimp only at h
      have hmv := move_apply_bounds d st.2
      by_cases hlt : d.apply st.2 < a
      · rw [ite_eq_left hlt] at h; injection h with hEq; subst hEq
        left
        refine ⟨(fun _ hb => nomatch hb), 1, ?_⟩
        dsimp only [runStep, segStep]; rw [hδ]; dsimp only; rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ (c < d.apply st.2))] at h
        by_cases hgt : b < d.apply st.2
        · have hpos : d.apply st.2 = b + 1 := by omega
          rw [hpos] at h
          right
          refine ⟨p', 1, k, Nat.lt_succ_self k, ?_, h⟩
          dsimp only [runStep, segStep]; rw [hδ]; dsimp only
          rw [ite_eq_right hlt, ite_eq_left hgt]
        · rcases segStep_peel_left M tape hab hbc k (p', d.apply st.2) ho (by omega) h with
              ⟨hnr, m, hm⟩ | ⟨q', m, rem, hrem, hm, hrem_run⟩
          · left
            refine ⟨hnr, m + 1, ?_⟩
            dsimp only [runStep, segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right hlt, ite_eq_right hgt]; exact hm
          · right
            refine ⟨q', m + 1, rem, by omega, ?_, hrem_run⟩
            dsimp only [runStep, segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right hlt, ite_eq_right hgt]; exact hm

private theorem segStep_peel_right (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b c : Int} (hab : a ≤ b) (hbc : b < c) :
    ∀ (k : Nat) (st : Fin (M.q + 1) × Int) {o : ExitOutcome (M.q + 1)},
      o ≠ .diverge → b + 1 ≤ st.2 ∧ st.2 ≤ c →
      runStep (segStep M tape a c) k st = .inl o →
      ((∀ q', o ≠ .exitLeft q') ∧ ∃ m, runStep (segStep M tape (b + 1) c) m st = .inl o) ∨
        (∃ (q' : Fin (M.q + 1)) (m rem : Nat), rem < k ∧
          runStep (segStep M tape (b + 1) c) m st = .inl (.exitLeft q') ∧
          runStep (segStep M tape a c) rem (q', b) = .inl o)
  | 0, _, _, _, _, h => nomatch h
  | k + 1, st, o, ho, hst, h => by
    dsimp only [runStep, segStep] at h
    cases hδ : M.δ st.1 (tape st.2) with
    | inl ans =>
      rw [hδ] at h; injection h with hEq; subst hEq
      left
      exact ⟨(fun _ hb => nomatch hb), 1, by dsimp only [runStep, segStep]; rw [hδ]⟩
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h; dsimp only at h
      have hmv := move_apply_bounds d st.2
      rw [ite_eq_right (by omega : ¬ (d.apply st.2 < a))] at h
      by_cases hgt : c < d.apply st.2
      · rw [ite_eq_left hgt] at h; injection h with hEq; subst hEq
        left
        refine ⟨(fun _ hb => nomatch hb), 1, ?_⟩
        dsimp only [runStep, segStep]; rw [hδ]; dsimp only
        rw [ite_eq_right (by omega : ¬ (d.apply st.2 < b + 1)), ite_eq_left hgt]
      · rw [ite_eq_right hgt] at h
        by_cases hlt : d.apply st.2 < b + 1
        · have hpos : d.apply st.2 = b := by omega
          rw [hpos] at h
          right
          refine ⟨p', 1, k, Nat.lt_succ_self k, ?_, h⟩
          dsimp only [runStep, segStep]; rw [hδ]; dsimp only; rw [ite_eq_left hlt]
        · rcases segStep_peel_right M tape hab hbc k (p', d.apply st.2) ho (by omega) h with
              ⟨hnl, m, hm⟩ | ⟨q', m, rem, hrem, hm, hrem_run⟩
          · left
            refine ⟨hnl, m + 1, ?_⟩
            dsimp only [runStep, segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right hlt, ite_eq_right hgt]; exact hm
          · right
            refine ⟨q', m + 1, rem, by omega, ?_, hrem_run⟩
            dsimp only [runStep, segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right hlt, ite_eq_right hgt]; exact hm

/-- Homomorphic splitting of `diagramOfSegment` across any interior cut `b` (`a <= b < c`). -/
theorem diagramOfSegment_split (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b c : Int} (hab : a ≤ b) (hbc : b < c) :
    diagramOfSegment M tape a c =
      composeDiagram (diagramOfSegment M tape a b) (diagramOfSegment M tape (b + 1) c) := by
  let D1 := diagramOfSegment M tape a b
  let D2 := diagramOfSegment M tape (b + 1) c
  have hbc' : b + 1 ≤ c := by omega
  have hac : a ≤ c := by omega
  have hpp_to_full : ∀ (k : Nat) (goingLeft : Bool) (p : Fin (M.q + 1))
      {o : ExitOutcome (M.q + 1)}, o ≠ .diverge →
      runStep (pingPongStep D1 D2) k (goingLeft, p) = .inl o →
      ∃ m, runStep (segStep M tape a c) m (p, if goingLeft then b else b + 1) = .inl o := by
    intro k
    induction k with
    | zero => intro _ _ _ _ h; nomatch h
    | succ k ih =>
      intro goingLeft p o ho h
      cases goingLeft with
      | true =>
        dsimp only [runStep, pingPongStep, ↓reduceIte] at h
        cases h1 : D1 true p with
        | diverge => rw [h1] at h; injection h with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [h1] at h; injection h with hEq; subst hEq
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hab true p ho).mp h1
          exact segStep_sub_to_full_left M tape hab hbc m1 (p, b) (.halt ans) (by omega) hm1
        | exitLeft q' =>
          rw [h1] at h; injection h with hEq; subst hEq
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hab true p ho).mp h1
          exact segStep_sub_to_full_left M tape hab hbc m1 (p, b) (.exitLeft q') (by omega) hm1
        | exitRight q' =>
          rw [h1] at h
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hab true p (by intro hb; nomatch hb)).mp h1
          obtain ⟨mL, hmL⟩ := segStep_sub_to_full_left M tape hab hbc m1 (p, b) (.exitRight q') (by omega) hm1
          obtain ⟨mR, hmR⟩ := ih false q' ho h
          refine ⟨mL + mR, ?_⟩
          simp only [↓reduceIte]
          rw [runStep_add (segStep M tape a c) mL mR, hmL]; exact hmR
      | false =>
        dsimp only [runStep, pingPongStep, Bool.false_eq_true, ↓reduceIte] at h
        cases h2 : D2 false p with
        | diverge => rw [h2] at h; injection h with hbad; exact absurd hbad.symm ho
        | halt ans =>
          rw [h2] at h; injection h with hEq; subst hEq
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hbc' false p ho).mp h2
          exact segStep_sub_to_full_right M tape hab hbc m1 (p, b + 1) (.halt ans) (by omega) hm1
        | exitRight q' =>
          rw [h2] at h; injection h with hEq; subst hEq
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hbc' false p ho).mp h2
          exact segStep_sub_to_full_right M tape hab hbc m1 (p, b + 1) (.exitRight q') (by omega) hm1
        | exitLeft q' =>
          rw [h2] at h
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hbc' false p (by intro hb; nomatch hb)).mp h2
          obtain ⟨mR, hmR⟩ := segStep_sub_to_full_right M tape hab hbc m1 (p, b + 1) (.exitLeft q') (by omega) hm1
          obtain ⟨mL, hmL⟩ := ih true q' ho h
          refine ⟨mR + mL, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [runStep_add (segStep M tape a c) mR mL, hmR]; exact hmL
  have hfull_to_pp : ∀ (n : Nat) (k : Nat), k ≤ n → ∀ (goingLeft : Bool) (p : Fin (M.q + 1))
      {o : ExitOutcome (M.q + 1)}, o ≠ .diverge →
      runStep (segStep M tape a c) k (p, if goingLeft then b else b + 1) = .inl o →
      ∃ m, runStep (pingPongStep D1 D2) m (goingLeft, p) = .inl o := by
    intro n
    induction n with
    | zero => intro k hk _ _ _ _ h; have hk0 : k = 0 := (by omega); subst hk0; nomatch h
    | succ n ih =>
      intro k hk goingLeft p o ho h
      cases goingLeft with
      | true =>
        rcases segStep_peel_left M tape hab hbc k (p, b) ho (by omega) h with
            ⟨hnr, m, hm⟩ | ⟨q', m, rem, hrem, hm, hrem_run⟩
        · have h1 : D1 true p = o := (diagramOfSegment_eq_iff M tape hab true p ho).mpr ⟨m, hm⟩
          cases o with
          | diverge => exact absurd rfl ho
          | halt ans => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h1]⟩
          | exitLeft q' => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h1]⟩
          | exitRight q' => exact absurd rfl (hnr q')
        · have h1 : D1 true p = .exitRight q' :=
            (diagramOfSegment_eq_iff M tape hab true p (by intro hb; nomatch hb)).mpr ⟨m, hm⟩
          obtain ⟨mp, hmp⟩ := ih rem (by omega) false q' ho hrem_run
          exact ⟨mp + 1, by simp only [runStep, pingPongStep, ↓reduceIte]; rw [h1]; exact hmp⟩
      | false =>
        rcases segStep_peel_right M tape hab hbc k (p, b + 1) ho (by omega) h with
            ⟨hnl, m, hm⟩ | ⟨q', m, rem, hrem, hm, hrem_run⟩
        · have h2 : D2 false p = o := (diagramOfSegment_eq_iff M tape hbc' false p ho).mpr ⟨m, hm⟩
          cases o with
          | diverge => exact absurd rfl ho
          | halt ans => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h2]⟩
          | exitRight q' => exact ⟨1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h2]⟩
          | exitLeft q' => exact absurd rfl (hnl q')
        · have h2 : D2 false p = .exitLeft q' :=
            (diagramOfSegment_eq_iff M tape hbc' false p (by intro hb; nomatch hb)).mpr ⟨m, hm⟩
          obtain ⟨mp, hmp⟩ := ih rem (by omega) true q' ho hrem_run
          exact ⟨mp + 1, by simp only [runStep, pingPongStep, ↓reduceIte, Bool.false_eq_true]; rw [h2]; exact hmp⟩
  have hiff : ∀ (side : Bool) (q : Fin (M.q + 1)) (o : ExitOutcome (M.q + 1)), o ≠ .diverge →
      (diagramOfSegment M tape a c side q = o ↔ composeDiagram D1 D2 side q = o) := by
    intro side q o ho
    rw [diagramOfSegment_eq_iff M tape hac side q ho]
    constructor
    · rintro ⟨k, hk⟩
      cases side with
      | false =>
        rcases segStep_peel_left M tape hab hbc k (q, a) ho (by omega) hk with
            ⟨hnr, m, hm⟩ | ⟨q', m, rem, _, hm, hrem_run⟩
        · have h1 : D1 false q = o := (diagramOfSegment_eq_iff M tape hab false q ho).mpr ⟨m, hm⟩
          cases o with
          | diverge => exact absurd rfl ho
          | halt ans => simp [composeDiagram, h1]
          | exitLeft q'' => simp [composeDiagram, h1]
          | exitRight q'' => exact absurd rfl (hnr q'')
        · have h1 : D1 false q = .exitRight q' :=
            (diagramOfSegment_eq_iff M tape hab false q (by intro hb; nomatch hb)).mpr ⟨m, hm⟩
          dsimp only [composeDiagram]; rw [h1]
          exact (pingPong_eq_iff D1 D2 false q' ho).mpr
            (hfull_to_pp rem rem (Nat.le_refl _) false q' ho hrem_run)
      | true =>
        rcases segStep_peel_right M tape hab hbc k (q, c) ho (by omega) hk with
            ⟨hnl, m, hm⟩ | ⟨q', m, rem, _, hm, hrem_run⟩
        · have h2 : D2 true q = o := (diagramOfSegment_eq_iff M tape hbc' true q ho).mpr ⟨m, hm⟩
          cases o with
          | diverge => exact absurd rfl ho
          | halt ans => simp [composeDiagram, h2]
          | exitRight q'' => simp [composeDiagram, h2]
          | exitLeft q'' => exact absurd rfl (hnl q'')
        · have h2 : D2 true q = .exitLeft q' :=
            (diagramOfSegment_eq_iff M tape hbc' true q (by intro hb; nomatch hb)).mpr ⟨m, hm⟩
          dsimp only [composeDiagram]; rw [h2]
          exact (pingPong_eq_iff D1 D2 true q' ho).mpr
            (hfull_to_pp rem rem (Nat.le_refl _) true q' ho hrem_run)
    · intro hcomp
      cases side with
      | false =>
        dsimp only [composeDiagram] at hcomp
        cases h1 : D1 false q with
        | diverge => rw [h1] at hcomp; exact absurd hcomp.symm ho
        | halt ans =>
          rw [h1] at hcomp; subst hcomp
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hab false q ho).mp h1
          exact segStep_sub_to_full_left M tape hab hbc m1 (q, a) (.halt ans) (by omega) hm1
        | exitLeft q' =>
          rw [h1] at hcomp; subst hcomp
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hab false q ho).mp h1
          exact segStep_sub_to_full_left M tape hab hbc m1 (q, a) (.exitLeft q') (by omega) hm1
        | exitRight q' =>
          rw [h1] at hcomp
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hab false q (by intro hb; nomatch hb)).mp h1
          obtain ⟨mL, hmL⟩ := segStep_sub_to_full_left M tape hab hbc m1 (q, a) (.exitRight q') (by omega) hm1
          obtain ⟨kp, hkp⟩ := (pingPong_eq_iff D1 D2 false q' ho).mp hcomp
          obtain ⟨mR, hmR⟩ := hpp_to_full kp false q' ho hkp
          refine ⟨mL + mR, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [runStep_add (segStep M tape a c) mL mR, hmL]; exact hmR
      | true =>
        dsimp only [composeDiagram] at hcomp
        cases h2 : D2 true q with
        | diverge => rw [h2] at hcomp; exact absurd hcomp.symm ho
        | halt ans =>
          rw [h2] at hcomp; subst hcomp
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hbc' true q ho).mp h2
          exact segStep_sub_to_full_right M tape hab hbc m1 (q, c) (.halt ans) (by omega) hm1
        | exitRight q' =>
          rw [h2] at hcomp; subst hcomp
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hbc' true q ho).mp h2
          exact segStep_sub_to_full_right M tape hab hbc m1 (q, c) (.exitRight q') (by omega) hm1
        | exitLeft q' =>
          rw [h2] at hcomp
          obtain ⟨m1, hm1⟩ := (diagramOfSegment_eq_iff M tape hbc' true q (by intro hb; nomatch hb)).mp h2
          obtain ⟨mR, hmR⟩ := segStep_sub_to_full_right M tape hab hbc m1 (q, c) (.exitLeft q') (by omega) hm1
          obtain ⟨kp, hkp⟩ := (pingPong_eq_iff D1 D2 true q' ho).mp hcomp
          obtain ⟨mL, hmL⟩ := hpp_to_full kp true q' ho hkp
          refine ⟨mR + mL, ?_⟩
          simp only [↓reduceIte]
          rw [runStep_add (segStep M tape a c) mR mL, hmR]; exact hmL
  funext side q
  cases hL : diagramOfSegment M tape a c side q with
  | diverge =>
    cases hR : composeDiagram D1 D2 side q with
    | diverge => rfl
    | halt ans => have h := (hiff side q _ (by intro hb; nomatch hb)).mpr hR; rw [hL] at h; nomatch h
    | exitLeft q' => have h := (hiff side q _ (by intro hb; nomatch hb)).mpr hR; rw [hL] at h; nomatch h
    | exitRight q' => have h := (hiff side q _ (by intro hb; nomatch hb)).mpr hR; rw [hL] at h; nomatch h
  | halt ans => exact ((hiff side q _ (by intro hb; nomatch hb)).mp hL).symm
  | exitLeft q' => exact ((hiff side q _ (by intro hb; nomatch hb)).mp hL).symm
  | exitRight q' => exact ((hiff side q _ (by intro hb; nomatch hb)).mp hL).symm

private theorem runStep_segStep_to_cfg {M : Machine} {tape : Int → Fin (M.s + 3)} {a b : Int}
    (hro : ReadOnlyOn M tape a b) :
    ∀ (k : Nat) (c : Cfg M),
      a ≤ c.head ∧ c.head ≤ b →
      (∀ x : Int, a ≤ x → x ≤ b → c.tape x = tape x) →
      match runStep (segStep M tape a b) k (c.state, c.head) with
      | .inl (.halt ans) => runCfg k c = .inl ans
      | .inl (.exitLeft q') => ∃ m, 1 ≤ m ∧ m ≤ k ∧ runSteps m c = some ⟨q', a - 1, c.tape⟩
      | .inl (.exitRight q') => ∃ m, 1 ≤ m ∧ m ≤ k ∧ runSteps m c = some ⟨q', b + 1, c.tape⟩
      | .inl .diverge => True
      | .inr (q', h') => runCfg k c = .inr ⟨q', h', c.tape⟩ ∧ a ≤ h' ∧ h' ≤ b
  | 0, c, hc, _ => by
    dsimp only [runStep, runCfg]; exact ⟨rfl, hc.1, hc.2⟩
  | k + 1, c, hc, hagree => by
    dsimp only [runStep, segStep]
    have hread : c.tape c.head = tape c.head := hagree c.head hc.1 hc.2
    cases hδ : M.δ c.state (tape c.head) with
    | inl ans =>
      have hcstep : c.step = .inl ans := by dsimp only [Cfg.step]; rw [hread, hδ]
      dsimp only [runCfg]; rw [hcstep]
    | inr trip =>
      rcases trip with ⟨p', sym, d⟩
      have hsym : sym = tape c.head := hro c.head hc.1 hc.2 c.state p' sym d hδ
      have hmv := move_apply_bounds d c.head
      have htape_same : (fun i => if i = c.head then sym else c.tape i) = c.tape := by
        funext i
        by_cases hi : i = c.head
        · subst hi; rw [ite_eq_left rfl, hsym, hread]
        · rw [ite_eq_right hi]
      have hcstep : c.step = .inr ⟨p', d.apply c.head, c.tape⟩ := by
        dsimp only [Cfg.step]; rw [hread, hδ]; dsimp only; rw [htape_same]
      dsimp only
      by_cases hlt : d.apply c.head < a
      · rw [ite_eq_left hlt]
        have hpos : d.apply c.head = a - 1 := by omega
        refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
        dsimp only [runSteps]; rw [hcstep, hpos]
      · rw [ite_eq_right hlt]
        by_cases hgt : b < d.apply c.head
        · rw [ite_eq_left hgt]
          have hpos : d.apply c.head = b + 1 := by omega
          refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
          dsimp only [runSteps]; rw [hcstep, hpos]
        · rw [ite_eq_right hgt]
          have ih := runStep_segStep_to_cfg hro k ⟨p', d.apply c.head, c.tape⟩ (by dsimp only; omega) hagree
          dsimp only
          cases hr : runStep (segStep M tape a b) k (p', d.apply c.head) with
          | inl o =>
            rw [hr] at ih
            cases o with
            | diverge => trivial
            | halt ans => dsimp only [runCfg]; rw [hcstep]; exact ih
            | exitLeft q' =>
              obtain ⟨m, hm1, hmk, hrm⟩ := ih
              refine ⟨m + 1, by omega, by omega, ?_⟩
              dsimp only [runSteps]; rw [hcstep]; exact hrm
            | exitRight q' =>
              obtain ⟨m, hm1, hmk, hrm⟩ := ih
              refine ⟨m + 1, by omega, by omega, ?_⟩
              dsimp only [runSteps]; rw [hcstep]; exact hrm
          | inr st' =>
            rw [hr] at ih
            rcases st' with ⟨q', h'⟩
            dsimp only [runCfg]; rw [hcstep]; exact ih

private theorem zero_mut_excursion {M : Machine} {a b : Int} :
    ∀ (T : Nat) (c : Cfg M) {ans : Bool},
      a ≤ c.head ∧ c.head ≤ b →
      runCfg T c = .inl ans →
      segmentMutations a b T c = 0 →
      (∃ m, runStep (segStep M c.tape a b) m (c.state, c.head) = .inl (.halt ans)) ∨
      (∃ (k : Nat) (q' : Fin (M.q + 1)) (c1 : Cfg M),
        1 ≤ k ∧ k < T ∧ runSteps k c = some c1 ∧ c1.tape = c.tape ∧ c1.state = q' ∧
        runCfg (T - k) c1 = .inl ans ∧ segmentMutations a b (T - k) c1 = 0 ∧
        ((c1.head = a - 1 ∧ ∃ m, runStep (segStep M c.tape a b) m (c.state, c.head) = .inl (.exitLeft q')) ∨
         (c1.head = b + 1 ∧ ∃ m, runStep (segStep M c.tape a b) m (c.state, c.head) = .inl (.exitRight q'))))
  | 0, _, _, _, hr, _ => nomatch hr
  | T + 1, c, ans, hc, hr, hmut => by
    dsimp only [runCfg, segmentMutations] at hr hmut
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl ans' =>
      have hcstep : c.step = .inl ans' := by dsimp only [Cfg.step]; rw [hδ]
      rw [hcstep] at hr; injection hr with hans; subst hans
      left
      exact ⟨1, by dsimp only [runStep, segStep]; rw [hδ]⟩
    | inr trip =>
      rcases trip with ⟨p', sym, d⟩
      let c' : Cfg M := ⟨p', d.apply c.head, fun i => if i = c.head then sym else c.tape i⟩
      have hcstep : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      rw [hcstep] at hr hmut; dsimp only at hr hmut
      have hsym : sym = c.tape c.head := by
        refine Classical.byContradiction fun hne => ?_
        have hcond : a ≤ c.head ∧ c.head ≤ b ∧ c'.tape c.head ≠ c.tape c.head := by
          refine ⟨hc.1, hc.2, ?_⟩
          dsimp only [c']; rw [ite_eq_left rfl]; exact hne
        rw [ite_eq_left hcond] at hmut; omega
      have htape_eq : c'.tape = c.tape := by
        funext i; dsimp only [c']
        by_cases hi : i = c.head
        · subst hi; rw [ite_eq_left rfl, hsym]
        · rw [ite_eq_right hi]
      have hmut' : segmentMutations a b T c' = 0 := by omega
      have hmv := move_apply_bounds d c.head
      have hTpos : 1 ≤ T := by
        cases T with
        | zero => nomatch hr
        | succ _ => omega
      by_cases hlt : d.apply c.head < a
      · have hpos : c'.head = a - 1 := by dsimp only [c']; omega
        right
        refine ⟨1, p', c', Nat.le_refl 1, by omega, by dsimp only [runSteps]; rw [hcstep],
          htape_eq, rfl, by simpa [show T + 1 - 1 = T by omega] using hr,
          by simpa [show T + 1 - 1 = T by omega] using hmut', Or.inl ⟨hpos, 1, ?_⟩⟩
        dsimp only [runStep, segStep]; rw [hδ]; dsimp only; rw [ite_eq_left hlt]
      · by_cases hgt : b < d.apply c.head
        · have hpos : c'.head = b + 1 := by dsimp only [c']; omega
          right
          refine ⟨1, p', c', Nat.le_refl 1, by omega, by dsimp only [runSteps]; rw [hcstep],
            htape_eq, rfl, by simpa [show T + 1 - 1 = T by omega] using hr,
            by simpa [show T + 1 - 1 = T by omega] using hmut', Or.inr ⟨hpos, 1, ?_⟩⟩
          dsimp only [runStep, segStep]; rw [hδ]; dsimp only
          rw [ite_eq_right hlt, ite_eq_left hgt]
        · have hstep_seg : segStep M c.tape a b (c.state, c.head) = .inr (p', d.apply c.head) := by
            dsimp only [segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right hlt, ite_eq_right hgt]
          rcases zero_mut_excursion T c' (by dsimp only [c']; omega) hr hmut' with
              ⟨m, hm⟩ | ⟨k, q', c1, hk1, hkT, hsteps, ht1, hst1, hr1, hm1, hex⟩
          · rw [htape_eq] at hm
            left
            exact ⟨m + 1, by dsimp only [runStep]; rw [hstep_seg]; exact hm⟩
          · right
            refine ⟨k + 1, q', c1, by omega, by omega, by dsimp only [runSteps]; rw [hcstep]; exact hsteps,
              ht1.trans htape_eq, hst1,
              by simpa [show T + 1 - (k + 1) = T - k by omega] using hr1,
              by simpa [show T + 1 - (k + 1) = T - k by omega] using hm1, ?_⟩
            rcases hex with ⟨hpos, m, hm⟩ | ⟨hpos, m, hm⟩
            · rw [htape_eq] at hm
              exact Or.inl ⟨hpos, m + 1, by dsimp only [runStep]; rw [hstep_seg]; exact hm⟩
            · rw [htape_eq] at hm
              exact Or.inr ⟨hpos, m + 1, by dsimp only [runStep]; rw [hstep_seg]; exact hm⟩

/-- Exact soundness of `diagramOfSegment` on `[a, b]` (`a <= b`):
(1) under `ReadOnlyOn M tape a b`, `diagramOfSegment` predicts halting, left/right exit within
    `(M.q + 1) * ((b - a).toNat + 1) + 1` steps, and eternal confined divergence;
(2) along any halting run with `segmentMutations a b T c = 0`, entering `[a, b]` from `a` or `b`
    halts or exits in exact agreement with `diagramOfSegment M c.tape a b`. -/
theorem diagramOfSegment_sound (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b : Int} (hab : a ≤ b) :
    (ReadOnlyOn M tape a b →
      ∀ (side : Bool) (c : Cfg M),
        c.head = (if side then b else a) →
        (∀ x : Int, a ≤ x → x ≤ b → c.tape x = tape x) →
        match diagramOfSegment M tape a b side c.state with
        | .halt ans => runCfg ((M.q + 1) * ((b - a).toNat + 1) + 1) c = .inl ans
        | .exitLeft q' =>
            ∃ k, 1 ≤ k ∧ k ≤ (M.q + 1) * ((b - a).toNat + 1) + 1 ∧
              runSteps k c = some ⟨q', a - 1, c.tape⟩
        | .exitRight q' =>
            ∃ k, 1 ≤ k ∧ k ≤ (M.q + 1) * ((b - a).toNat + 1) + 1 ∧
              runSteps k c = some ⟨q', b + 1, c.tape⟩
        | .diverge =>
            ∀ K : Nat, ∃ cK : Cfg M, runCfg K c = .inr cK ∧ a ≤ cK.head ∧ cK.head ≤ b) ∧
    (∀ (side : Bool) (T : Nat) (c : Cfg M) (ans : Bool),
      c.head = (if side then b else a) →
      runCfg T c = .inl ans →
      segmentMutations a b T c = 0 →
      diagramOfSegment M c.tape a b side c.state = .halt ans ∨
      ∃ (k : Nat) (q' : Fin (M.q + 1)) (c1 : Cfg M),
        1 ≤ k ∧ k < T ∧ runSteps k c = some c1 ∧ c1.tape = c.tape ∧ c1.state = q' ∧
        runCfg (T - k) c1 = .inl ans ∧ segmentMutations a b (T - k) c1 = 0 ∧
        ((c1.head = a - 1 ∧ diagramOfSegment M c.tape a b side c.state = .exitLeft q') ∨
         (c1.head = b + 1 ∧ diagramOfSegment M c.tape a b side c.state = .exitRight q'))) := by
  constructor
  · intro hro side c hhead hagree
    have hcb : a ≤ c.head ∧ c.head ≤ b := by rw [hhead]; cases side <;> simp <;> omega
    let N := (M.q + 1) * ((b - a).toNat + 1)
    have hrun := runStep_segStep_to_cfg hro (N + 1) c hcb hagree
    dsimp only [diagramOfSegment]
    rw [ite_eq_left hab, ← hhead]
    cases hr : runStep (segStep M tape a b) (N + 1) (c.state, c.head) with
    | inl o =>
      rw [hr] at hrun
      cases o with
      | diverge =>
        -- `segStep` never emits `.inl .diverge`.
        exfalso
        have hno : ∀ (k : Nat) (st : Fin (M.q + 1) × Int),
            runStep (segStep M tape a b) k st ≠ .inl .diverge := by
          intro k; induction k with
          | zero => intro _ h; nomatch h
          | succ k ih =>
            intro st h; dsimp only [runStep, segStep] at h
            cases hδ : M.δ st.1 (tape st.2) with
            | inl _ => rw [hδ] at h; nomatch h
            | inr trip =>
              rcases trip with ⟨p', _, d⟩; rw [hδ] at h; dsimp only at h
              by_cases h1 : d.apply st.2 < a
              · rw [ite_eq_left h1] at h; nomatch h
              · rw [ite_eq_right h1] at h
                by_cases h2 : b < d.apply st.2
                · rw [ite_eq_left h2] at h; nomatch h
                · rw [ite_eq_right h2] at h; exact ih (p', d.apply st.2) h
        exact hno (N + 1) (c.state, c.head) hr
      | halt ans => exact hrun
      | exitLeft q' => exact hrun
      | exitRight q' => exact hrun
    | inr st' =>
      intro K
      have hN_inr : ∃ sN, runStep (segStep M tape a b) N (c.state, c.head) = .inr sN := by
        cases hN : runStep (segStep M tape a b) N (c.state, c.head) with
        | inl o =>
          have hbad := runStep_inl_mono (segStep M tape a b) hN (Nat.le_succ N)
          rw [hr] at hbad; nomatch hbad
        | inr sN => exact ⟨sN, rfl⟩
      obtain ⟨sN, hsN⟩ := hN_inr
      obtain ⟨sK, hsK, _⟩ := runStep_fin_forever_of_inr (segStep M tape a b)
        (fun st => a ≤ st.2 ∧ st.2 ≤ b) N (segStep_inv M tape a b)
        (encodeSegState (M.q + 1) a b) (encodeSegState_inj (M.q + 1) a b) hcb hsN K
      have hK := runStep_segStep_to_cfg hro K c hcb hagree
      rw [hsK] at hK
      rcases sK with ⟨qK, hKpos⟩
      exact ⟨⟨qK, hKpos, c.tape⟩, hK.1, hK.2.1, hK.2.2⟩
  · intro side T c ans hhead hrun hmut
    have hcb : a ≤ c.head ∧ c.head ≤ b := by rw [hhead]; cases side <;> simp <;> omega
    rcases zero_mut_excursion T c hcb hrun hmut with
        ⟨m, hm⟩ | ⟨k, q', c1, hk1, hkT, hsteps, ht1, hst1, hr1, hm1, hex⟩
    · left
      rw [hhead] at hm
      exact (diagramOfSegment_eq_iff M c.tape hab side c.state (by intro hb; nomatch hb)).mpr ⟨m, hm⟩
    · right
      refine ⟨k, q', c1, hk1, hkT, hsteps, ht1, hst1, hr1, hm1, ?_⟩
      rcases hex with ⟨hpos, m, hm⟩ | ⟨hpos, m, hm⟩
      · rw [hhead] at hm
        exact Or.inl ⟨hpos,
          (diagramOfSegment_eq_iff M c.tape hab side c.state (by intro hb; nomatch hb)).mpr ⟨m, hm⟩⟩
      · rw [hhead] at hm
        exact Or.inr ⟨hpos,
          (diagramOfSegment_eq_iff M c.tape hab side c.state (by intro hb; nomatch hb)).mpr ⟨m, hm⟩⟩

/-- Injective encoding of `ExitOutcome Q` into `Fin (2 * Q + 3)`. -/
def encodeOutcome {Q : Nat} : ExitOutcome Q → Fin (2 * Q + 3)
  | .diverge => ⟨0, by omega⟩
  | .halt false => ⟨1, by omega⟩
  | .halt true => ⟨2, by omega⟩
  | .exitLeft q => ⟨3 + q.val, by have := q.isLt; omega⟩
  | .exitRight q => ⟨3 + Q + q.val, by have := q.isLt; omega⟩

private theorem encodeOutcome_inj {Q : Nat} {o1 o2 : ExitOutcome Q}
    (h : encodeOutcome o1 = encodeOutcome o2) : o1 = o2 := by
  have hv : (encodeOutcome o1).val = (encodeOutcome o2).val := congrArg Fin.val h
  cases o1 with
  | diverge =>
    cases o2 with
    | diverge => rfl
    | halt b => cases b <;> dsimp only [encodeOutcome] at hv <;> omega
    | exitLeft q => dsimp only [encodeOutcome] at hv; omega
    | exitRight q => dsimp only [encodeOutcome] at hv; omega
  | halt b1 =>
    cases o2 with
    | diverge => cases b1 <;> dsimp only [encodeOutcome] at hv <;> omega
    | halt b2 => cases b1 <;> cases b2 <;> dsimp only [encodeOutcome] at hv <;> first | rfl | omega
    | exitLeft q => cases b1 <;> dsimp only [encodeOutcome] at hv <;> omega
    | exitRight q => cases b1 <;> dsimp only [encodeOutcome] at hv <;> omega
  | exitLeft q1 =>
    cases o2 with
    | diverge => dsimp only [encodeOutcome] at hv; omega
    | halt b => cases b <;> dsimp only [encodeOutcome] at hv <;> omega
    | exitLeft q2 =>
      dsimp only [encodeOutcome] at hv
      have : q1 = q2 := Fin.ext (by omega)
      subst this; rfl
    | exitRight q2 =>
      have := q1.isLt; dsimp only [encodeOutcome] at hv; omega
  | exitRight q1 =>
    cases o2 with
    | diverge => dsimp only [encodeOutcome] at hv; omega
    | halt b => cases b <;> dsimp only [encodeOutcome] at hv <;> omega
    | exitLeft q2 =>
      have := q2.isLt; dsimp only [encodeOutcome] at hv; omega
    | exitRight q2 =>
      dsimp only [encodeOutcome] at hv
      have : q1 = q2 := Fin.ext (by omega)
      subst this; rfl

/-- Positional base-`B` encoding of a finite vector `Fin K -> Fin B` into `Fin (B ^ K)`. -/
def encodeVec (B : Nat) : ∀ K : Nat, (Fin K → Fin B) → Fin (B ^ K)
  | 0, _ => ⟨0, by rw [Nat.pow_zero]; exact Nat.zero_lt_one⟩
  | K + 1, f =>
    let tail := encodeVec B K (fun i => f ⟨i.val, by omega⟩)
    let head := f ⟨K, Nat.lt_succ_self K⟩
    ⟨tail.val * B + head.val, by
      rw [Nat.pow_succ]
      exact pairFin_lt_local tail head⟩

private theorem encodeVec_inj (B : Nat) : ∀ (K : Nat) (f g : Fin K → Fin B),
    encodeVec B K f = encodeVec B K g → ∀ i : Fin K, f i = g i
  | 0, _, _, _, i => i.elim0
  | K + 1, f, g, heq, i => by
    have hv : (encodeVec B K (fun j => f ⟨j.val, by omega⟩)).val * B + (f ⟨K, Nat.lt_succ_self K⟩).val =
              (encodeVec B K (fun j => g ⟨j.val, by omega⟩)).val * B + (g ⟨K, Nat.lt_succ_self K⟩).val :=
      congrArg Fin.val heq
    have hpair : pairFinLocal (encodeVec B K (fun j => f ⟨j.val, by omega⟩)) (f ⟨K, Nat.lt_succ_self K⟩) =
                 pairFinLocal (encodeVec B K (fun j => g ⟨j.val, by omega⟩)) (g ⟨K, Nat.lt_succ_self K⟩) :=
      Fin.ext hv
    obtain ⟨htail, hhead⟩ := pairFinLocal_inj hpair
    by_cases hi : i.val < K
    · exact encodeVec_inj B K _ _ htail ⟨i.val, hi⟩
    · have hik : i = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (by dsimp only; have hlt : i.val < K + 1 := i.isLt; omega)
      rw [hik]; exact hhead

/-- Injective encoding of `CrossingDiagram Q` into `Fin ((2 * Q + 3) ^ (2 * Q))`. -/
def encodeDiagram {Q : Nat} (D : CrossingDiagram Q) : Fin ((2 * Q + 3) ^ (2 * Q)) :=
  encodeVec (2 * Q + 3) (2 * Q) (fun i =>
    if h : i.val < Q then encodeOutcome (D false ⟨i.val, h⟩)
    else encodeOutcome (D true ⟨i.val - Q, by have := i.isLt; omega⟩))

/-- Finite monoid cardinality and pigeonhole bound for `CrossingDiagram Q`:
`encodeDiagram` is injective into `Fin ((2 * Q + 3) ^ (2 * Q))`, every sequence of crossing
diagrams collides within `(2 * Q + 3) ^ (2 * Q)`, and every duplicate-free list of crossing
diagrams has length at most `(2 * Q + 3) ^ (2 * Q)`. -/
theorem crossingDiagram_finite_pigeonhole (Q : Nat) :
    (∀ D1 D2 : CrossingDiagram Q, encodeDiagram D1 = encodeDiagram D2 → D1 = D2) ∧
    (∀ f : Nat → CrossingDiagram Q,
      ∃ i j : Nat, i < j ∧ j ≤ (2 * Q + 3) ^ (2 * Q) ∧ f i = f j) ∧
    (∀ ds : List (CrossingDiagram Q), NoDup ds → ds.length ≤ (2 * Q + 3) ^ (2 * Q)) := by
  have hinj : ∀ D1 D2 : CrossingDiagram Q, encodeDiagram D1 = encodeDiagram D2 → D1 = D2 := by
    intro D1 D2 heq
    have hvec := encodeVec_inj (2 * Q + 3) (2 * Q) _ _ heq
    funext side q
    cases side with
    | false =>
      have hi := hvec ⟨q.val, by have := q.isLt; omega⟩
      dsimp only at hi; rw [dite_eq_left q.isLt, dite_eq_left q.isLt] at hi
      exact encodeOutcome_inj hi
    | true =>
      have hi := hvec ⟨Q + q.val, by have := q.isLt; omega⟩
      dsimp only at hi
      have hnot : ¬ (Q + q.val < Q) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot] at hi
      have hsub : (⟨Q + q.val - Q, by omega⟩ : Fin Q) = q := Fin.ext (by dsimp only; omega)
      rw [hsub] at hi
      exact encodeOutcome_inj hi
  refine ⟨hinj, fun f => ?_, fun ds hnd => ?_⟩
  · obtain ⟨i, j, hij, hj, hcode⟩ := fin_pigeonhole_local (fun k => encodeDiagram (f k))
    exact ⟨i, j, hij, hj, hinj _ _ hcode⟩
  · have hnd_enc : NoDup (ds.map encodeDiagram) :=
      noDup_map_inj encodeDiagram hnd (fun _ _ _ _ h => hinj _ _ h)
    have hle := noDup_subset_len_le (ds.map encodeDiagram) (allFin ((2 * Q + 3) ^ (2 * Q)))
      hnd_enc (fun x _ => mem_allFin_local _ x)
    rwa [List.length_map, allFin_len] at hle

private theorem runSteps_chain_runCfg {M : Machine} :
    ∀ (k : Nat) (c0 c1 : Cfg M), runSteps k c0 = some c1 → ∀ rem : Nat,
      runCfg (k + rem) c0 = runCfg rem c1
  | 0, c0, c1, h, rem => by injection h with heq; subst heq; rw [Nat.zero_add]
  | k + 1, c0, c1, h, rem => by
    dsimp only [runSteps] at h
    rw [show (k + 1) + rem = (k + rem) + 1 by omega]
    dsimp only [runCfg]
    cases hs : c0.step with
    | inl _ => rw [hs] at h; nomatch h
    | inr c' => rw [hs] at h; exact runSteps_chain_runCfg k c' c1 h rem

private theorem readOnly_splice_one_sided_aux {M : Machine} {a b : Int} (hab : a ≤ b) :
    ∀ (N : Nat) (T : Nat), T ≤ N → ∀ (c1 c2 : Cfg M) (ans : Bool),
      c1.state = c2.state → c1.head = c2.head →
      (c1.head < a ∨ b < c1.head ∨ c1.head = a ∨ c1.head = b) →
      (∀ i : Int, i < a ∨ b < i → c1.tape i = c2.tape i) →
      diagramOfSegment M c1.tape a b = diagramOfSegment M c2.tape a b →
      runCfg T c1 = .inl ans →
      segmentMutations a b T c1 = 0 →
      ReadOnlyOn M c2.tape a b →
      ∃ T2 : Nat, runCfg T2 c2 = .inl ans
  | 0, T, hTN, c1, _, _, _, _, _, _, _, hr1, _, _ => by
    have hT0 : T = 0 := (by omega); subst hT0; nomatch hr1
  | N + 1, T, hTN, c1, c2, ans, hst, hhd, hpos, hout, hdiag, hr1, hmut1, hro2 => by
    cases T with
    | zero => nomatch hr1
    | succ T' =>
      by_cases hin : a ≤ c1.head ∧ c1.head ≤ b
      · have hside_ex : ∃ side : Bool, c1.head = (if side then b else a) := by
          rcases hpos with h1 | h2 | h3 | h4
          · omega
          · omega
          · exact ⟨false, h3⟩
          · exact ⟨true, h4⟩
        obtain ⟨side, hside⟩ := hside_ex
        rcases (diagramOfSegment_sound M c1.tape hab).2 side (T' + 1) c1 ans hside hr1 hmut1 with
            hD1_halt | ⟨k, q', c1', hk1, hkT, hsteps1, ht1, hst1, hr1', hm1', hex1⟩
        · have hD2_halt : diagramOfSegment M c2.tape a b side c2.state = .halt ans := by
            rw [← hst, ← hdiag, hD1_halt]
          have hsnd := (diagramOfSegment_sound M c2.tape hab).1 hro2 side c2 (hhd.symm.trans hside)
            (fun _ _ _ => rfl)
          rw [hD2_halt] at hsnd
          exact ⟨_, hsnd⟩
        · rcases hex1 with ⟨hpos1', hD1_exit⟩ | ⟨hpos1', hD1_exit⟩
          · have hD2_exit : diagramOfSegment M c2.tape a b side c2.state = .exitLeft q' := by
              rw [← hst, ← hdiag, hD1_exit]
            have hsnd := (diagramOfSegment_sound M c2.tape hab).1 hro2 side c2 (hhd.symm.trans hside)
              (fun _ _ _ => rfl)
            rw [hD2_exit] at hsnd
            obtain ⟨k2, _, _, hsteps2⟩ := hsnd
            obtain ⟨T2', hT2'⟩ := readOnly_splice_one_sided_aux hab N (T' + 1 - k) (by omega)
              c1' ⟨q', a - 1, c2.tape⟩ ans hst1 hpos1' (Or.inl (by omega))
              (fun i hi => by rw [ht1]; exact hout i hi)
              (by rw [ht1]; exact hdiag) hr1' hm1' hro2
            exact ⟨k2 + T2', (runSteps_chain_runCfg k2 c2 _ hsteps2 T2').trans hT2'⟩
          · have hD2_exit : diagramOfSegment M c2.tape a b side c2.state = .exitRight q' := by
              rw [← hst, ← hdiag, hD1_exit]
            have hsnd := (diagramOfSegment_sound M c2.tape hab).1 hro2 side c2 (hhd.symm.trans hside)
              (fun _ _ _ => rfl)
            rw [hD2_exit] at hsnd
            obtain ⟨k2, _, _, hsteps2⟩ := hsnd
            obtain ⟨T2', hT2'⟩ := readOnly_splice_one_sided_aux hab N (T' + 1 - k) (by omega)
              c1' ⟨q', b + 1, c2.tape⟩ ans hst1 hpos1' (Or.inr (Or.inl (by omega)))
              (fun i hi => by rw [ht1]; exact hout i hi)
              (by rw [ht1]; exact hdiag) hr1' hm1' hro2
            exact ⟨k2 + T2', (runSteps_chain_runCfg k2 c2 _ hsteps2 T2').trans hT2'⟩
      · have hout_h : c1.head < a ∨ b < c1.head := by omega
        have hread : c1.tape c1.head = c2.tape c2.head := by rw [← hhd]; exact hout c1.head hout_h
        dsimp only [runCfg, segmentMutations] at hr1 hmut1
        cases hδ : M.δ c1.state (c1.tape c1.head) with
        | inl ans' =>
          have hs1 : c1.step = .inl ans' := by dsimp only [Cfg.step]; rw [hδ]
          have hs2 : c2.step = .inl ans' := by dsimp only [Cfg.step]; rw [← hst, ← hread, hδ]
          rw [hs1] at hr1; injection hr1 with heq; subst heq
          exact ⟨1, by dsimp only [runCfg]; rw [hs2]⟩
        | inr trip =>
          rcases trip with ⟨p', sym, d⟩
          let c1' : Cfg M := ⟨p', d.apply c1.head, fun i => if i = c1.head then sym else c1.tape i⟩
          let c2' : Cfg M := ⟨p', d.apply c2.head, fun i => if i = c2.head then sym else c2.tape i⟩
          have hs1 : c1.step = .inr c1' := by dsimp only [Cfg.step]; rw [hδ]
          have hs2 : c2.step = .inr c2' := by dsimp only [Cfg.step]; rw [← hst, ← hread, hδ]
          rw [hs1] at hr1 hmut1; dsimp only at hr1 hmut1
          have hmut1' : segmentMutations a b T' c1' = 0 := by omega
          have hmv := move_apply_bounds d c1.head
          have hpos' : c1'.head < a ∨ b < c1'.head ∨ c1'.head = a ∨ c1'.head = b := by
            dsimp only [c1']; rcases hout_h with h1 | h2 <;> omega
          have hout' : ∀ i : Int, i < a ∨ b < i → c1'.tape i = c2'.tape i := by
            intro i hi; dsimp only [c1', c2']; rw [hhd]
            by_cases hie : i = c2.head
            · simp [hie]
            · simp [hie, hout i hi]
          have hseg1_eq : ∀ x, a ≤ x → x ≤ b → c1'.tape x = c1.tape x := by
            intro x hx1 hx2; dsimp only [c1']; exact ite_eq_right (by omega)
          have hseg2_eq : ∀ x, a ≤ x → x ≤ b → c2'.tape x = c2.tape x := by
            intro x hx1 hx2; dsimp only [c2']; exact ite_eq_right (by omega)
          have hdiag_congr : ∀ (tA tB : Int → Fin (M.s + 3)),
              (∀ x, a ≤ x → x ≤ b → tA x = tB x) →
              diagramOfSegment M tA a b = diagramOfSegment M tB a b := by
            intro tA tB hag
            have hstep_eq : ∀ (k : Nat) (st : Fin (M.q + 1) × Int),
                a ≤ st.2 ∧ st.2 ≤ b →
                runStep (segStep M tA a b) k st = runStep (segStep M tB a b) k st := by
              intro k; induction k with
              | zero => intro _ _; rfl
              | succ k ih =>
                intro st hst'
                dsimp only [runStep, segStep]
                rw [hag st.2 hst'.1 hst'.2]
                cases M.δ st.1 (tB st.2) with
                | inl _ => rfl
                | inr tr =>
                  rcases tr with ⟨q0, _, mv⟩; dsimp only
                  by_cases h1 : mv.apply st.2 < a
                  · simp [h1]
                  · simp only [h1, ↓reduceIte]
                    by_cases h2 : b < mv.apply st.2
                    · simp [h2]
                    · simp only [h2, ↓reduceIte]
                      exact ih (q0, mv.apply st.2) (by omega)
            funext side q
            dsimp only [diagramOfSegment]
            rw [ite_eq_left hab, ite_eq_left hab, hstep_eq _ _ (by cases side <;> simp <;> omega)]
          have hdiag' : diagramOfSegment M c1'.tape a b = diagramOfSegment M c2'.tape a b := by
            rw [hdiag_congr c1'.tape c1.tape hseg1_eq, hdiag, ← hdiag_congr c2'.tape c2.tape hseg2_eq]
          have hro2' : ReadOnlyOn M c2'.tape a b := by
            intro x hx1 hx2 p1 p2 s1 mv1 hδx
            rw [hseg2_eq x hx1 hx2] at hδx ⊢
            exact hro2 x hx1 hx2 p1 p2 s1 mv1 hδx
          obtain ⟨T2', hT2'⟩ := readOnly_splice_one_sided_aux hab N T' (by omega) c1' c2' ans
            rfl (by dsimp only [c1', c2']; rw [hhd]) hpos' hout' hdiag' hr1 hmut1' hro2'
          exact ⟨T2' + 1, by dsimp only [runCfg]; rw [hs2]; exact hT2'⟩

private theorem zero_mut_splice_two_sided_aux {M : Machine} {a b : Int} (hab : a ≤ b) :
    ∀ (N : Nat) (T1 T2 : Nat), T1 ≤ N → ∀ (c1 c2 : Cfg M) (ans1 ans2 : Bool),
      c1.state = c2.state → c1.head = c2.head →
      (c1.head < a ∨ b < c1.head ∨ c1.head = a ∨ c1.head = b) →
      (∀ i : Int, i < a ∨ b < i → c1.tape i = c2.tape i) →
      diagramOfSegment M c1.tape a b = diagramOfSegment M c2.tape a b →
      runCfg T1 c1 = .inl ans1 → runCfg T2 c2 = .inl ans2 →
      segmentMutations a b T1 c1 = 0 → segmentMutations a b T2 c2 = 0 →
      ans1 = ans2
  | 0, T1, _, hTN, c1, _, _, _, _, _, _, _, _, hr1, _, _, _ => by
    have hT0 : T1 = 0 := (by omega); subst hT0; nomatch hr1
  | N + 1, T1, T2, hTN, c1, c2, ans1, ans2, hst, hhd, hpos, hout, hdiag, hr1, hr2, hm1, hm2 => by
    cases T1 with
    | zero => nomatch hr1
    | succ T1' =>
      cases T2 with
      | zero => nomatch hr2
      | succ T2' =>
        by_cases hin : a ≤ c1.head ∧ c1.head ≤ b
        · have hside_ex : ∃ side : Bool, c1.head = (if side then b else a) := by
            rcases hpos with h1 | h2 | h3 | h4
            · omega
            · omega
            · exact ⟨false, h3⟩
            · exact ⟨true, h4⟩
          obtain ⟨side, hside⟩ := hside_ex
          have h1 := (diagramOfSegment_sound M c1.tape hab).2 side (T1' + 1) c1 ans1 hside hr1 hm1
          have h2 := (diagramOfSegment_sound M c2.tape hab).2 side (T2' + 1) c2 ans2
            (hhd.symm.trans hside) hr2 hm2
          have hDeq : diagramOfSegment M c1.tape a b side c1.state =
              diagramOfSegment M c2.tape a b side c2.state := by rw [hdiag, hst]
          rcases h1 with hD1 | ⟨k1, q1', c1', hk1, _, _, ht1, hst1, hr1', hm1', hex1⟩
          · rcases h2 with hD2 | ⟨_, _, _, _, _, _, _, _, _, _, hex2⟩
            · rw [hD1, hD2] at hDeq; injection hDeq
            · rcases hex2 with ⟨_, hD2⟩ | ⟨_, hD2⟩ <;> rw [hD1, hD2] at hDeq <;> nomatch hDeq
          · rcases h2 with hD2 | ⟨k2, q2', c2', _, _, _, ht2, hst2, hr2', hm2', hex2⟩
            · rcases hex1 with ⟨_, hD1⟩ | ⟨_, hD1⟩ <;> rw [hD1, hD2] at hDeq <;> nomatch hDeq
            · rcases hex1 with ⟨hp1, hD1⟩ | ⟨hp1, hD1⟩
              · rcases hex2 with ⟨hp2, hD2⟩ | ⟨_, hD2⟩
                · rw [hD1, hD2] at hDeq; injection hDeq with hqq
                  exact zero_mut_splice_two_sided_aux hab N (T1' + 1 - k1) (T2' + 1 - k2)
                    (by omega) c1' c2' ans1 ans2 (hst1.trans (hqq.trans hst2.symm))
                    (hp1.trans hp2.symm) (Or.inl (by omega))
                    (fun i hi => by rw [ht1, ht2]; exact hout i hi)
                    (by rw [ht1, ht2]; exact hdiag) hr1' hr2' hm1' hm2'
                · rw [hD1, hD2] at hDeq; nomatch hDeq
              · rcases hex2 with ⟨_, hD2⟩ | ⟨hp2, hD2⟩
                · rw [hD1, hD2] at hDeq; nomatch hDeq
                · rw [hD1, hD2] at hDeq; injection hDeq with hqq
                  exact zero_mut_splice_two_sided_aux hab N (T1' + 1 - k1) (T2' + 1 - k2)
                    (by omega) c1' c2' ans1 ans2 (hst1.trans (hqq.trans hst2.symm))
                    (hp1.trans hp2.symm) (Or.inr (Or.inl (by omega)))
                    (fun i hi => by rw [ht1, ht2]; exact hout i hi)
                    (by rw [ht1, ht2]; exact hdiag) hr1' hr2' hm1' hm2'
        · have hout_h : c1.head < a ∨ b < c1.head := by omega
          have hread : c1.tape c1.head = c2.tape c2.head := by rw [← hhd]; exact hout c1.head hout_h
          dsimp only [runCfg, segmentMutations] at hr1 hr2 hm1 hm2
          cases hδ : M.δ c1.state (c1.tape c1.head) with
          | inl ans' =>
            have hs1 : c1.step = .inl ans' := by dsimp only [Cfg.step]; rw [hδ]
            have hs2 : c2.step = .inl ans' := by dsimp only [Cfg.step]; rw [← hst, ← hread, hδ]
            rw [hs1] at hr1; rw [hs2] at hr2
            injection hr1 with e1; injection hr2 with e2; exact e1.symm.trans e2
          | inr trip =>
            rcases trip with ⟨p', sym, d⟩
            let c1' : Cfg M := ⟨p', d.apply c1.head, fun i => if i = c1.head then sym else c1.tape i⟩
            let c2' : Cfg M := ⟨p', d.apply c2.head, fun i => if i = c2.head then sym else c2.tape i⟩
            have hs1 : c1.step = .inr c1' := by dsimp only [Cfg.step]; rw [hδ]
            have hs2 : c2.step = .inr c2' := by dsimp only [Cfg.step]; rw [← hst, ← hread, hδ]
            rw [hs1] at hr1 hm1; rw [hs2] at hr2 hm2; dsimp only at hr1 hr2 hm1 hm2
            have hmv := move_apply_bounds d c1.head
            have hpos' : c1'.head < a ∨ b < c1'.head ∨ c1'.head = a ∨ c1'.head = b := by
              dsimp only [c1']; rcases hout_h with h1 | h2 <;> omega
            have hout' : ∀ i : Int, i < a ∨ b < i → c1'.tape i = c2'.tape i := by
              intro i hi; dsimp only [c1', c2']; rw [hhd]
              by_cases hie : i = c2.head
              · simp [hie]
              · simp [hie, hout i hi]
            have hdiag_congr : ∀ (tA tB : Int → Fin (M.s + 3)),
                (∀ x, a ≤ x → x ≤ b → tA x = tB x) →
                diagramOfSegment M tA a b = diagramOfSegment M tB a b := by
              intro tA tB hag
              have hstep_eq : ∀ (k : Nat) (st : Fin (M.q + 1) × Int),
                  a ≤ st.2 ∧ st.2 ≤ b →
                  runStep (segStep M tA a b) k st = runStep (segStep M tB a b) k st := by
                intro k; induction k with
                | zero => intro _ _; rfl
                | succ k ih =>
                  intro st hst'
                  dsimp only [runStep, segStep]
                  rw [hag st.2 hst'.1 hst'.2]
                  cases M.δ st.1 (tB st.2) with
                  | inl _ => rfl
                  | inr tr =>
                    rcases tr with ⟨q0, _, mv⟩; dsimp only
                    by_cases h1 : mv.apply st.2 < a
                    · simp [h1]
                    · simp only [h1, ↓reduceIte]
                      by_cases h2 : b < mv.apply st.2
                      · simp [h2]
                      · simp only [h2, ↓reduceIte]
                        exact ih (q0, mv.apply st.2) (by omega)
              funext side q; dsimp only [diagramOfSegment]
              rw [ite_eq_left hab, ite_eq_left hab, hstep_eq _ _ (by cases side <;> simp <;> omega)]
            have hdiag' : diagramOfSegment M c1'.tape a b = diagramOfSegment M c2'.tape a b := by
              rw [hdiag_congr c1'.tape c1.tape (fun x hx1 hx2 => by dsimp only [c1']; exact ite_eq_right (by omega)),
                  hdiag, ← hdiag_congr c2'.tape c2.tape (fun x hx1 hx2 => by dsimp only [c2']; exact ite_eq_right (by omega))]
            exact zero_mut_splice_two_sided_aux hab N T1' T2' (by omega) c1' c2' ans1 ans2
              rfl (by dsimp only [c1', c2']; rw [hhd]) hpos' hout' hdiag' hr1 hr2
              (by omega) (by omega)

/-- Read-only segment replacement invariance: if two inputs `n, n'` agree on initial tape cells
outside `[a, b]` (`0 <= a <= b`) and have identical `diagramOfSegment` on `[a, b]`, then:
(1) if `M` halts on `n` with zero mutations on `[a, b]` and `ReadOnlyOn M (M.init n').tape a b`,
    then `M` halts on `n'` with the same output;
(2) if `M` halts on both `n` and `n'` with zero mutations on `[a, b]`, both runs output the same
    answer. -/
theorem readOnly_segment_splice_invariance (M : Machine) {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b)
    {n n' : Nat}
    (hout : ∀ i : Int, i < a ∨ b < i → (M.init n).tape i = (M.init n').tape i)
    (hdiag : diagramOfSegment M (M.init n).tape a b = diagramOfSegment M (M.init n').tape a b) :
    (∀ (T : Nat) (ans : Bool),
      M.run n T = .inl ans → segmentMutations a b T (M.init n) = 0 →
      ReadOnlyOn M (M.init n').tape a b →
      ∃ T' : Nat, M.run n' T' = .inl ans) ∧
    (∀ (T1 T2 : Nat) (ans1 ans2 : Bool),
      M.run n T1 = .inl ans1 → M.run n' T2 = .inl ans2 →
      segmentMutations a b T1 (M.init n) = 0 → segmentMutations a b T2 (M.init n') = 0 →
      ans1 = ans2) := by
  have hpos0 : (M.init n).head < a ∨ b < (M.init n).head ∨ (M.init n).head = a ∨ (M.init n).head = b := by
    dsimp only [Machine.init]; omega
  constructor
  · intro T ans hrun hmut hro
    rw [run_eq_runCfg] at hrun
    obtain ⟨T', hT'⟩ := readOnly_splice_one_sided_aux hab T T (Nat.le_refl T)
      (M.init n) (M.init n') ans rfl rfl hpos0 hout hdiag hrun hmut hro
    exact ⟨T', (run_eq_runCfg M n' T').trans hT'⟩
  · intro T1 T2 ans1 ans2 hr1 hr2 hm1 hm2
    rw [run_eq_runCfg] at hr1 hr2
    exact zero_mut_splice_two_sided_aux hab T1 T1 T2 (Nat.le_refl T1)
      (M.init n) (M.init n') ans1 ans2 rfl rfl hpos0 hout hdiag hr1 hr2 hm1 hm2

/-- Bridge to `Rule30ReversalsAndMutations.mutationSteps`: mutations inside any tape segment
`[a, b]` are bounded by total tape mutations `mutationSteps t c` (so zero global mutations imply
zero mutations on every segment). -/
theorem segmentMutations_le_mutationSteps {M : Machine} (a b : Int) :
    ∀ (t : Nat) (c : Cfg M), segmentMutations a b t c ≤ mutationSteps t c
  | 0, _ => Nat.le_refl 0
  | t + 1, c => by
    dsimp only [segmentMutations, mutationSteps]
    cases c.step with
    | inl _ => exact Nat.le_refl 0
    | inr c' =>
      dsimp only
      have ih := segmentMutations_le_mutationSteps a b t c'
      by_cases hmut : c'.tape c.head ≠ c.tape c.head
      · rw [decide_eq_true hmut]
        by_cases hseg : a ≤ c.head ∧ c.head ≤ b ∧ c'.tape c.head ≠ c.tape c.head
        · rw [ite_eq_left hseg]; simp; omega
        · rw [ite_eq_right hseg]; simp; omega
      · have hnot : ¬ (a ≤ c.head ∧ c.head ≤ b ∧ c'.tape c.head ≠ c.tape c.head) := fun h => hmut h.2.2
        rw [decide_eq_false hmut, ite_eq_right hnot]; simp; omega

/-- Single-cell 4-port crossing diagram of `M` on a tape cell holding symbol `sym`. -/
def singleCellDiagram (M : Machine) (sym : Fin (M.s + 3)) : CrossingDiagram (M.q + 1) :=
  diagramOfSegment M (fun _ => sym) 0 0

private theorem segStep_single_const (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) (x : Int) (hx : tape x = sym) :
    ∀ (k : Nat) (q : Fin (M.q + 1)),
      runStep (segStep M tape x x) k (q, x) =
        match runStep (segStep M (fun _ => sym) 0 0) k (q, 0) with
        | .inl o => .inl o
        | .inr (p, _) => .inr (p, x)
  | 0, _ => rfl
  | k + 1, q => by
    dsimp only [runStep, segStep]
    rw [hx]
    cases hδ : M.δ q sym with
    | inl ans => rfl
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      cases d with
      | left =>
        simp only [Move.apply, show x - 1 < x by omega, show (0 : Int) - 1 < 0 by omega, ↓reduceIte]
      | stay =>
        simp only [Move.apply, show ¬ (x < x) by omega, show ¬ ((0 : Int) < 0) by omega, ↓reduceIte]
        exact segStep_single_const M tape sym x hx k p'
      | right =>
        simp only [Move.apply, show ¬ (x + 1 < x) by omega, show x < x + 1 by omega,
          show ¬ ((0 : Int) + 1 < 0) by omega, show (0 : Int) < 0 + 1 by omega, ↓reduceIte]

private theorem diagramOfSegment_single_const (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) (x : Int) (hx : tape x = sym) :
    diagramOfSegment M tape x x = singleCellDiagram M sym := by
  funext side q
  dsimp only [singleCellDiagram, diagramOfSegment]
  rw [ite_eq_left (Int.le_refl x), ite_eq_left (Int.le_refl 0)]
  have hsx : (if side then x else x) = x := by cases side <;> rfl
  have hs0 : (if side then (0 : Int) else 0) = 0 := by cases side <;> rfl
  have hsub : (x - x).toNat = ((0 : Int) - 0).toNat := by omega
  rw [hsx, hs0, hsub, segStep_single_const M tape sym x hx]
  cases runStep (segStep M (fun _ => sym) 0 0) ((M.q + 1) * (((0 : Int) - 0).toNat + 1) + 1) (q, 0) with
  | inl o => rfl
  | inr st => rcases st with ⟨_, _⟩; rfl

/-- On any uniform-symbol segment `[a, a + k - 1]` (`k >= 1`) where `tape x = sym`,
`diagramOfSegment` equals the `k`-fold monoid power `iterDiagram (singleCellDiagram M sym) k`. -/
theorem diagramOfConstSegment_eq_iterDiagram (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) (a : Int) :
    ∀ {k : Nat}, 1 ≤ k →
      (∀ x : Int, a ≤ x → x ≤ a + (k : Int) - 1 → tape x = sym) →
      diagramOfSegment M tape a (a + (k : Int) - 1) =
        iterDiagram (singleCellDiagram M sym) k
  | 0, hk, _ => by omega
  | 1, _, hconst => by
    have h1 : a + ((1 : Nat) : Int) - 1 = a := by omega
    rw [h1, diagramOfSegment_single_const M tape sym a (hconst a (Int.le_refl a) (by omega))]
    dsimp only [iterDiagram]
    exact (composeDiagram_id_left (singleCellDiagram M sym)).symm
  | k + 2, _, hconst => by
    have hsplit := diagramOfSegment_split M tape
      (a := a) (b := a + ((k + 1 : Nat) : Int) - 1) (c := a + ((k + 2 : Nat) : Int) - 1)
      (by omega) (by omega)
    have hnext : a + ((k + 1 : Nat) : Int) - 1 + 1 = a + ((k + 2 : Nat) : Int) - 1 := by omega
    rw [hsplit, hnext]
    have ih := diagramOfConstSegment_eq_iterDiagram M tape sym a (k := k + 1) (by omega)
      (fun x hx1 hx2 => hconst x hx1 (by omega))
    have hlast := diagramOfSegment_single_const M tape sym (a + ((k + 2 : Nat) : Int) - 1)
      (hconst _ (by omega) (Int.le_refl _))
    rw [ih, hlast]
    rfl

private def constStep (M : Machine) (sym : Fin (M.s + 3)) (st : Fin (M.q + 1) × Int) :
    Bool ⊕ (Fin (M.q + 1) × Int) :=
  match M.δ st.1 sym with
  | .inl ans => .inl ans
  | .inr (p', _, d) => .inr (p', d.apply st.2)

private theorem constStep_shift (M : Machine) (sym : Fin (M.s + 3)) :
    ∀ (k : Nat) (q : Fin (M.q + 1)) (x δ : Int),
      runStep (constStep M sym) k (q, x + δ) =
        match runStep (constStep M sym) k (q, x) with
        | .inl ans => .inl ans
        | .inr (p, y) => .inr (p, y + δ)
  | 0, _, _, _ => rfl
  | k + 1, q, x, δ => by
    dsimp only [runStep, constStep]
    cases hδ : M.δ q sym with
    | inl ans => rfl
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      dsimp only
      have hmv : d.apply (x + δ) = d.apply x + δ := by
        cases d <;> dsimp only [Move.apply] <;> omega
      rw [hmv]
      exact constStep_shift M sym k p' (d.apply x) δ

private theorem constStep_pos_bounds (M : Machine) (sym : Fin (M.s + 3)) :
    ∀ (k : Nat) (q q' : Fin (M.q + 1)) (x x' : Int),
      runStep (constStep M sym) k (q, x) = .inr (q', x') →
      x - (k : Int) ≤ x' ∧ x' ≤ x + (k : Int)
  | 0, _, _, x, x', h => by
    dsimp only [runStep] at h; injection h with heq; injection heq with _ hx; subst hx; omega
  | k + 1, q, q', x, x', h => by
    dsimp only [runStep, constStep] at h
    cases hδ : M.δ q sym with
    | inl _ => rw [hδ] at h; nomatch h
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h
      have ih := constStep_pos_bounds M sym k p' q' (d.apply x) x' h
      have hmv := move_apply_bounds d x
      omega

private theorem runStep_inr_prefix {S O : Type} (step : S → O ⊕ S) {k r : Nat}
    {st st' : S} (hrk : r ≤ k) (hk : runStep step k st = .inr st') :
    ∃ sr : S, runStep step r st = .inr sr := by
  cases hr : runStep step r st with
  | inr sr => exact ⟨sr, rfl⟩
  | inl o =>
    have hbad := runStep_inl_mono step hr hrk
    rw [hk] at hbad; nomatch hbad

private theorem segStep_inr_eq_constStep (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) {a b : Int}
    (hconst : ∀ x : Int, a ≤ x → x ≤ b → tape x = sym) :
    ∀ (k : Nat) (st st' : Fin (M.q + 1) × Int),
      a ≤ st.2 ∧ st.2 ≤ b →
      runStep (segStep M tape a b) k st = .inr st' →
      runStep (constStep M sym) k st = .inr st' ∧ a ≤ st'.2 ∧ st'.2 ≤ b
  | 0, st, st', hst, h => by
    dsimp only [runStep] at h ⊢; injection h with heq; subst heq; exact ⟨rfl, hst⟩
  | k + 1, st, st', hst, h => by
    dsimp only [runStep, segStep] at h
    rw [hconst st.2 hst.1 hst.2] at h
    cases hδ : M.δ st.1 sym with
    | inl _ => rw [hδ] at h; nomatch h
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h; dsimp only at h
      by_cases h1 : d.apply st.2 < a
      · rw [ite_eq_left h1] at h; nomatch h
      · rw [ite_eq_right h1] at h
        by_cases h2 : b < d.apply st.2
        · rw [ite_eq_left h2] at h; nomatch h
        · rw [ite_eq_right h2] at h
          have ih := segStep_inr_eq_constStep M tape sym hconst k (p', d.apply st.2) st' (by omega) h
          refine ⟨?_, ih.2⟩
          dsimp only [runStep, constStep]; rw [hδ]; exact ih.1

private theorem segStep_inl_to_constStep (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) {a b : Int}
    (hconst : ∀ x : Int, a ≤ x → x ≤ b → tape x = sym) :
    ∀ (k : Nat) (st : Fin (M.q + 1) × Int) (o : ExitOutcome (M.q + 1)),
      a ≤ st.2 ∧ st.2 ≤ b →
      runStep (segStep M tape a b) k st = .inl o →
      (∀ ans, o = .halt ans → runStep (constStep M sym) k st = .inl ans) ∧
      (∀ q', o = .exitLeft q' → ∃ m, 1 ≤ m ∧ m ≤ k ∧ runStep (constStep M sym) m st = .inr (q', a - 1))
  | 0, _, _, _, h => nomatch h
  | k + 1, st, o, hst, h => by
    dsimp only [runStep, segStep] at h
    rw [hconst st.2 hst.1 hst.2] at h
    cases hδ : M.δ st.1 sym with
    | inl ans =>
      rw [hδ] at h; injection h with ho; subst ho
      refine ⟨fun ans' heq => by injection heq with ha; subst ha; dsimp only [runStep, constStep]; rw [hδ],
              fun _ heq => nomatch heq⟩
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h; dsimp only at h
      have hmv := move_apply_bounds d st.2
      by_cases h1 : d.apply st.2 < a
      · rw [ite_eq_left h1] at h; injection h with ho; subst ho
        refine ⟨(fun _ heq => nomatch heq), fun q' heq => ?_⟩
        injection heq with hq; subst hq
        refine ⟨1, Nat.le_refl 1, by omega, ?_⟩
        dsimp only [runStep, constStep]; rw [hδ]; dsimp only
        have hpos : d.apply st.2 = a - 1 := by omega
        rw [hpos]
      · rw [ite_eq_right h1] at h
        by_cases h2 : b < d.apply st.2
        · rw [ite_eq_left h2] at h; injection h with ho; subst ho
          exact ⟨(fun _ heq => nomatch heq), (fun _ heq => nomatch heq)⟩
        · rw [ite_eq_right h2] at h
          obtain ⟨ihH, ihL⟩ := segStep_inl_to_constStep M tape sym hconst k (p', d.apply st.2) o (by omega) h
          refine ⟨fun ans heq => ?_, fun q' heq => ?_⟩
          · dsimp only [runStep, constStep]; rw [hδ]; exact ihH ans heq
          · obtain ⟨m, hm1, hmk, hrm⟩ := ihL q' heq
            refine ⟨m + 1, by omega, by omega, ?_⟩
            dsimp only [runStep, constStep]; rw [hδ]; exact hrm

private theorem segStep_restrict_inl_of_bound (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b' b : Int} (hab' : a ≤ b') (hb'b : b' ≤ b) :
    ∀ (k : Nat) (st : Fin (M.q + 1) × Int) (o : ExitOutcome (M.q + 1)),
      (∀ q', o ≠ .exitRight q') →
      a ≤ st.2 ∧ st.2 ≤ b' →
      runStep (segStep M tape a b) k st = .inl o →
      (∀ r sr, r < k → runStep (segStep M tape a b) r st = .inr sr → sr.2 ≤ b') →
      runStep (segStep M tape a b') k st = .inl o
  | 0, _, _, _, _, h, _ => nomatch h
  | k + 1, st, o, hnr, hst, h, hbd => by
    dsimp only [runStep, segStep] at h ⊢
    cases hδ : M.δ st.1 (tape st.2) with
    | inl ans => rw [hδ] at h; exact h
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h; dsimp only at h ⊢
      by_cases h1 : d.apply st.2 < a
      · rw [ite_eq_left h1] at h ⊢; exact h
      · rw [ite_eq_right h1] at h ⊢
        by_cases h2 : b < d.apply st.2
        · rw [ite_eq_left h2] at h; injection h with ho; exact absurd ho.symm (hnr p')
        · rw [ite_eq_right h2] at h
          cases k with
          | zero => dsimp only [runStep] at h; nomatch h
          | succ k' =>
            have h1_inr : runStep (segStep M tape a b) 1 st = .inr (p', d.apply st.2) := by
              dsimp only [runStep, segStep]; rw [hδ]; dsimp only
              rw [ite_eq_right h1, ite_eq_right h2]
            have hle_b' : d.apply st.2 ≤ b' := hbd 1 (p', d.apply st.2) (by omega) h1_inr
            rw [ite_eq_right (by omega : ¬ (b' < d.apply st.2))]
            refine segStep_restrict_inl_of_bound M tape hab' hb'b (k' + 1) (p', d.apply st.2) o hnr
              (by omega) h (fun r sr hrk hsr => ?_)
            have hstep1 : runStep (segStep M tape a b) (r + 1) st = .inr sr := by
              dsimp only [runStep, segStep]; rw [hδ]; dsimp only
              rw [ite_eq_right h1, ite_eq_right h2]; exact hsr
            exact hbd (r + 1) sr (by omega) hstep1

private theorem segStep_restrict_inr_of_bound (M : Machine) (tape : Int → Fin (M.s + 3))
    {a b' b : Int} (hab' : a ≤ b') (hb'b : b' ≤ b) :
    ∀ (k : Nat) (st st' : Fin (M.q + 1) × Int),
      a ≤ st.2 ∧ st.2 ≤ b' →
      runStep (segStep M tape a b) k st = .inr st' →
      (∀ r sr, r ≤ k → runStep (segStep M tape a b) r st = .inr sr → sr.2 ≤ b') →
      runStep (segStep M tape a b') k st = .inr st'
  | 0, _, _, _, h, _ => h
  | k + 1, st, st', hst, h, hbd => by
    dsimp only [runStep, segStep] at h ⊢
    cases hδ : M.δ st.1 (tape st.2) with
    | inl _ => rw [hδ] at h; nomatch h
    | inr trip =>
      rcases trip with ⟨p', _, d⟩
      rw [hδ] at h; dsimp only at h ⊢
      by_cases h1 : d.apply st.2 < a
      · rw [ite_eq_left h1] at h; nomatch h
      · rw [ite_eq_right h1] at h ⊢
        by_cases h2 : b < d.apply st.2
        · rw [ite_eq_left h2] at h; nomatch h
        · rw [ite_eq_right h2] at h
          have h1_inr : runStep (segStep M tape a b) 1 st = .inr (p', d.apply st.2) := by
            dsimp only [runStep, segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right h1, ite_eq_right h2]
          have hle_b' : d.apply st.2 ≤ b' := hbd 1 (p', d.apply st.2) (by omega) h1_inr
          rw [ite_eq_right (by omega : ¬ (b' < d.apply st.2))]
          refine segStep_restrict_inr_of_bound M tape hab' hb'b k (p', d.apply st.2) st'
            (by omega) h (fun r sr hrk hsr => ?_)
          have hstep1 : runStep (segStep M tape a b) (r + 1) st = .inr sr := by
            dsimp only [runStep, segStep]; rw [hδ]; dsimp only
            rw [ite_eq_right h1, ite_eq_right h2]; exact hsr
          exact hbd (r + 1) sr (by omega) hstep1

private theorem constStep_cycle_iter (M : Machine) (sym : Fin (M.s + 3))
    {q qi : Fin (M.q + 1)} {a xi xj : Int} {i P : Nat}
    (hi : runStep (constStep M sym) i (q, a) = .inr (qi, xi))
    (hj : runStep (constStep M sym) P (qi, xi) = .inr (qi, xj)) :
    ∀ m : Nat, runStep (constStep M sym) (i + m * P) (q, a) =
      .inr (qi, xi + (m : Int) * (xj - xi))
  | 0 => by simp only [Nat.zero_mul, Nat.add_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]; exact hi
  | m + 1 => by
    have ih := constStep_cycle_iter M sym hi hj m
    have heq : i + (m + 1) * P = (i + m * P) + P := by rw [Nat.succ_mul]; omega
    rw [heq, runStep_add (constStep M sym) (i + m * P) P, ih]
    dsimp only
    have hsh := constStep_shift M sym P qi xi ((m : Int) * (xj - xi))
    rw [hj] at hsh
    dsimp only at hsh
    rw [hsh]
    congr 2; rw [Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

private theorem constSegment_left_pos_le_q (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) {a b : Int}
    (hb : a + (M.q : Int) ≤ b)
    (hconst : ∀ x : Int, a ≤ x → x ≤ b → tape x = sym)
    (q : Fin (M.q + 1)) :
    ∀ (r : Nat) (sr : Fin (M.q + 1) × Int),
      runStep (segStep M tape a b) r (q, a) = .inr sr →
      ((∃ k o, (∀ q', o ≠ .exitRight q') ∧ o ≠ .diverge ∧
          runStep (segStep M tape a b) k (q, a) = .inl o) ∨
        (∀ t, ∃ st, runStep (segStep M tape a b) t (q, a) = .inr st)) →
      sr.2 ≤ a + (M.q : Int) := by
  intro r sr hsr hmode
  have hab : a ≤ b := by omega
  by_cases hrq : r ≤ M.q
  · have hcs := (segStep_inr_eq_constStep M tape sym hconst r (q, a) sr ⟨Int.le_refl a, hab⟩ hsr).1
    have hbd := constStep_pos_bounds M sym r q sr.1 a sr.2 hcs
    omega
  · have hstep_all : ∀ t, t ≤ M.q + 1 →
        ∃ st, runStep (segStep M tape a b) t (q, a) = .inr st ∧
              runStep (constStep M sym) t (q, a) = .inr st ∧
              a ≤ st.2 ∧ st.2 ≤ b := by
      intro t ht
      obtain ⟨st, hst⟩ := runStep_inr_prefix (segStep M tape a b) (by omega : t ≤ r) hsr
      have hcs := segStep_inr_eq_constStep M tape sym hconst t (q, a) st ⟨Int.le_refl a, hab⟩ hst
      exact ⟨st, hst, hcs.1, hcs.2.1, hcs.2.2⟩
    let g : Nat → Fin (M.q + 1) := fun t =>
      match runStep (constStep M sym) t (q, a) with
      | .inr (p, _) => p
      | .inl _ => q
    obtain ⟨i, j, hij, hjq, hgeq⟩ := fin_pigeonhole_local g
    obtain ⟨si, _, hci, hia, hib⟩ := hstep_all i (by omega)
    obtain ⟨sj, _, hcj, hja, hjb⟩ := hstep_all j hjq
    have hqeq : si.1 = sj.1 := by
      have h1 : g i = si.1 := by dsimp only [g]; rw [hci]
      have h2 : g j = sj.1 := by dsimp only [g]; rw [hcj]
      rw [← h1, ← h2, hgeq]
    let P := j - i
    have hPpos : 0 < P := by dsimp only [P]; omega
    have hPstep : runStep (constStep M sym) P (si.1, si.2) = .inr (si.1, sj.2) := by
      have hji : j = i + P := by dsimp only [P]; omega
      rw [hji, runStep_add (constStep M sym) i P, hci] at hcj
      dsimp only at hcj
      rcases si with ⟨si1, si2⟩
      rcases sj with ⟨sj1, sj2⟩
      dsimp only at hqeq hcj ⊢
      subst hqeq; exact hcj
    let Δ : Int := sj.2 - si.2
    have hiter : ∀ m : Nat, runStep (constStep M sym) (i + m * P) (q, a) =
        .inr (si.1, si.2 + (m : Int) * Δ) := constStep_cycle_iter M sym hci hPstep
    have hfull : ∀ (m u : Nat), u < P →
        ∃ su, runStep (constStep M sym) (i + u) (q, a) = .inr su ∧
              a ≤ su.2 ∧ su.2 ≤ b ∧
              runStep (constStep M sym) (i + m * P + u) (q, a) = .inr (su.1, su.2 + (m : Int) * Δ) := by
      intro m u hu
      obtain ⟨su, _, hcsu, hsua, hsub⟩ := hstep_all (i + u) (by dsimp only [P] at hu; omega)
      have hstep_u : runStep (constStep M sym) u (si.1, si.2) = .inr (su.1, su.2) := by
        rw [runStep_add (constStep M sym) i u, hci] at hcsu; exact hcsu
      refine ⟨su, hcsu, hsua, hsub, ?_⟩
      rw [runStep_add (constStep M sym) (i + m * P) u, hiter m]
      have hsh := constStep_shift M sym u si.1 si.2 ((m : Int) * Δ)
      rw [hstep_u] at hsh
      exact hsh
    have hΔ_le : Δ ≤ 0 := by
      refine Classical.byContradiction fun hgt => ?_
      have hΔpos : 1 ≤ Δ := by omega
      rcases hmode with ⟨k, o, hnr, hndiv, hk⟩ | hdiv
      · have hconst_all : ∀ t : Nat, ∃ st, runStep (constStep M sym) t (q, a) = .inr st ∧ a ≤ st.2 := by
          intro t
          by_cases hti : t < i
          · obtain ⟨st, _, hct, hta, _⟩ := hstep_all t (by omega)
            exact ⟨st, hct, hta⟩
          · let m := (t - i) / P
            let u := (t - i) % P
            have hu : u < P := Nat.mod_lt (t - i) hPpos
            have ht_eq : t = i + m * P + u := by
              have hdm := Nat.div_add_mod (t - i) P
              dsimp only [m, u]; rw [Nat.mul_comm]; omega
            obtain ⟨su, _, hsua, _, hrun⟩ := hfull m u hu
            rw [← ht_eq] at hrun
            refine ⟨(su.1, su.2 + (m : Int) * Δ), hrun, ?_⟩
            have hm0 : (0 : Int) ≤ (m : Int) * Δ := Int.mul_nonneg (Int.natCast_nonneg m) (by omega)
            omega
        obtain ⟨hH, hL⟩ := segStep_inl_to_constStep M tape sym hconst k (q, a) o ⟨Int.le_refl a, hab⟩ hk
        cases o with
        | diverge => exact absurd rfl hndiv
        | halt ans =>
          obtain ⟨st, hst, _⟩ := hconst_all k
          have := hH ans rfl; rw [hst] at this; nomatch this
        | exitLeft q' =>
          obtain ⟨m, _, _, hrm⟩ := hL q' rfl
          obtain ⟨st, hst, hsta⟩ := hconst_all m
          rw [hrm] at hst; injection hst with heq
          have hx : a - 1 = st.2 := congrArg Prod.snd heq
          omega
        | exitRight q' => exact absurd rfl (hnr q')
      · let m := (b - a).toNat + 1
        obtain ⟨st, hst⟩ := hdiv (i + m * P)
        have hcs := segStep_inr_eq_constStep M tape sym hconst (i + m * P) (q, a) st ⟨Int.le_refl a, hab⟩ hst
        have hit := hiter m
        rw [hcs.1] at hit; injection hit with heq
        have hx : st.2 = si.2 + (m : Int) * Δ := congrArg Prod.snd heq
        have hmΔ : (m : Int) ≤ (m : Int) * Δ := by
          have := Int.mul_le_mul_of_nonneg_left hΔpos (Int.natCast_nonneg m)
          omega
        dsimp only [m] at hmΔ hx
        omega
    have hprefix_le : ∀ t, t ≤ j → ∀ st, runStep (constStep M sym) t (q, a) = .inr st →
        st.2 ≤ a + (M.q : Int) := by
      intro t htj st hct
      have h1 := (constStep_pos_bounds M sym t q st.1 a st.2 hct).2
      have h2_step : runStep (constStep M sym) (j - t) st = .inr sj := by
        have hjt : j = t + (j - t) := by omega
        rw [hjt, runStep_add (constStep M sym) t (j - t), hct] at hcj; exact hcj
      have h2 := (constStep_pos_bounds M sym (j - t) st.1 sj.1 st.2 sj.2 h2_step).1
      have h3 := (constStep_pos_bounds M sym i q si.1 a si.2 hci).2
      dsimp only [Δ] at hΔ_le
      omega
    let m := (r - i) / P
    let u := (r - i) % P
    have hu : u < P := Nat.mod_lt (r - i) hPpos
    have hr_eq : r = i + m * P + u := by
      have hdm := Nat.div_add_mod (r - i) P
      dsimp only [m, u]; rw [Nat.mul_comm]; omega
    obtain ⟨su, hcsu, _, _, hrun⟩ := hfull m u hu
    rw [← hr_eq] at hrun
    have hcs_r := (segStep_inr_eq_constStep M tape sym hconst r (q, a) sr ⟨Int.le_refl a, hab⟩ hsr).1
    rw [hcs_r] at hrun; injection hrun with heq
    have hx : sr.2 = su.2 + (m : Int) * Δ := congrArg Prod.snd heq
    have hsu_le : su.2 ≤ a + (M.q : Int) := hprefix_le (i + u) (by dsimp only [P] at hu; omega) su hcsu
    have hmΔ : (m : Int) * Δ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) hΔ_le
    omega

/-- Uniform-symbol read-only horizon theorem (diagram and machine-run forms): on any segment
`[a, b]` of width at least `M.q + 1` (`a + M.q <= b`) where every cell holds symbol `sym`:
(1) if `diagramOfSegment M tape a b false q` is `.halt ans`, `.exitLeft q'`, or `.diverge`, then
    the prefix `[a, a + M.q]` already produces the exact same outcome;
(2) under `ReadOnlyOn M tape a b`, any run entering at `a` whose full-segment diagram is
    `.halt ans`, `.exitLeft q'`, or `.diverge` halts within `(M.q + 1) * (M.q + 1) + 1` steps,
    returns left to `a - 1` within `(M.q + 1) * (M.q + 1) + 1` steps, or diverges forever within
    `[a, a + M.q]`. -/
theorem constSegment_readOnly_halt_or_return_depth_le (M : Machine) (tape : Int → Fin (M.s + 3))
    (sym : Fin (M.s + 3)) {a b : Int}
    (hb : a + (M.q : Int) ≤ b)
    (hconst : ∀ x : Int, a ≤ x → x ≤ b → tape x = sym) :
    (∀ q : Fin (M.q + 1),
      (∀ ans : Bool,
        diagramOfSegment M tape a b false q = .halt ans →
          diagramOfSegment M tape a (a + (M.q : Int)) false q = .halt ans) ∧
      (∀ q' : Fin (M.q + 1),
        diagramOfSegment M tape a b false q = .exitLeft q' →
          diagramOfSegment M tape a (a + (M.q : Int)) false q = .exitLeft q') ∧
      (diagramOfSegment M tape a b false q = .diverge →
        diagramOfSegment M tape a (a + (M.q : Int)) false q = .diverge)) ∧
    (ReadOnlyOn M tape a b →
      ∀ c : Cfg M, c.head = a → (∀ x : Int, a ≤ x → x ≤ b → c.tape x = tape x) →
        (∀ ans : Bool,
          diagramOfSegment M tape a b false c.state = .halt ans →
            runCfg ((M.q + 1) * (M.q + 1) + 1) c = .inl ans) ∧
        (∀ q' : Fin (M.q + 1),
          diagramOfSegment M tape a b false c.state = .exitLeft q' →
            ∃ k, 1 ≤ k ∧ k ≤ (M.q + 1) * (M.q + 1) + 1 ∧
              runSteps k c = some ⟨q', a - 1, c.tape⟩) ∧
        (diagramOfSegment M tape a b false c.state = .diverge →
          ∀ K : Nat, ∃ cK : Cfg M, runCfg K c = .inr cK ∧ a ≤ cK.head ∧ cK.head ≤ a + (M.q : Int))) := by
  have hab : a ≤ b := by omega
  have hab' : a ≤ a + (M.q : Int) := by omega
  have hdiag : ∀ q : Fin (M.q + 1),
      (∀ ans : Bool,
        diagramOfSegment M tape a b false q = .halt ans →
          diagramOfSegment M tape a (a + (M.q : Int)) false q = .halt ans) ∧
      (∀ q' : Fin (M.q + 1),
        diagramOfSegment M tape a b false q = .exitLeft q' →
          diagramOfSegment M tape a (a + (M.q : Int)) false q = .exitLeft q') ∧
      (diagramOfSegment M tape a b false q = .diverge →
        diagramOfSegment M tape a (a + (M.q : Int)) false q = .diverge) := by
    intro q
    refine ⟨?_, ?_, ?_⟩
    · intro ans h
      obtain ⟨k, hk⟩ := (diagramOfSegment_eq_iff M tape hab false q (by intro hc; nomatch hc)).mp h
      have hres := segStep_restrict_inl_of_bound M tape hab' hb k (q, a) (.halt ans)
        (fun _ hc => nomatch hc) ⟨Int.le_refl a, hab'⟩ hk
        (fun r sr _ hsr => constSegment_left_pos_le_q M tape sym hb hconst q r sr hsr
          (Or.inl ⟨k, .halt ans, (fun _ hc => nomatch hc), (fun hc => nomatch hc), hk⟩))
      exact (diagramOfSegment_eq_iff M tape hab' false q (by intro hc; nomatch hc)).mpr ⟨k, hres⟩
    · intro q' h
      obtain ⟨k, hk⟩ := (diagramOfSegment_eq_iff M tape hab false q (by intro hc; nomatch hc)).mp h
      have hres := segStep_restrict_inl_of_bound M tape hab' hb k (q, a) (.exitLeft q')
        (fun _ hc => nomatch hc) ⟨Int.le_refl a, hab'⟩ hk
        (fun r sr _ hsr => constSegment_left_pos_le_q M tape sym hb hconst q r sr hsr
          (Or.inl ⟨k, .exitLeft q', (fun _ hc => nomatch hc), (fun hc => nomatch hc), hk⟩))
      exact (diagramOfSegment_eq_iff M tape hab' false q (by intro hc; nomatch hc)).mpr ⟨k, hres⟩
    · intro h
      have hdiv : ∀ t : Nat, ∃ st, runStep (segStep M tape a b) t (q, a) = .inr st := by
        intro t
        cases ht : runStep (segStep M tape a b) t (q, a) with
        | inr st => exact ⟨st, rfl⟩
        | inl o =>
          cases o with
          | diverge =>
            have hno : ∀ (k : Nat) (st : Fin (M.q + 1) × Int),
                runStep (segStep M tape a b) k st ≠ .inl .diverge := by
              intro k; induction k with
              | zero => intro _ hc; nomatch hc
              | succ k ih =>
                intro st hc; dsimp only [runStep, segStep] at hc
                cases hδ : M.δ st.1 (tape st.2) with
                | inl _ => rw [hδ] at hc; nomatch hc
                | inr trip =>
                  rcases trip with ⟨p', _, d⟩; rw [hδ] at hc; dsimp only at hc
                  by_cases h1 : d.apply st.2 < a
                  · rw [ite_eq_left h1] at hc; nomatch hc
                  · rw [ite_eq_right h1] at hc
                    by_cases h2 : b < d.apply st.2
                    · rw [ite_eq_left h2] at hc; nomatch hc
                    · rw [ite_eq_right h2] at hc; exact ih (p', d.apply st.2) hc
            exact absurd ht (hno t (q, a))
          | halt ans =>
            have hbad := (diagramOfSegment_eq_iff M tape hab false q (by intro hc; nomatch hc)).mpr ⟨t, ht⟩
            rw [h] at hbad; nomatch hbad
          | exitLeft q' =>
            have hbad := (diagramOfSegment_eq_iff M tape hab false q (by intro hc; nomatch hc)).mpr ⟨t, ht⟩
            rw [h] at hbad; nomatch hbad
          | exitRight q' =>
            have hbad := (diagramOfSegment_eq_iff M tape hab false q (by intro hc; nomatch hc)).mpr ⟨t, ht⟩
            rw [h] at hbad; nomatch hbad
      let fuel := (M.q + 1) * ((a + (M.q : Int) - a).toNat + 1) + 1
      obtain ⟨stF, hstF⟩ := hdiv fuel
      have hres := segStep_restrict_inr_of_bound M tape hab' hb fuel (q, a) stF
        ⟨Int.le_refl a, hab'⟩ hstF
        (fun r sr _ hsr => constSegment_left_pos_le_q M tape sym hb hconst q r sr hsr (Or.inr hdiv))
      dsimp only [diagramOfSegment]
      rw [ite_eq_left hab']
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [fuel] at hres
      rw [hres]
  refine ⟨hdiag, fun hro c hhead hagree => ?_⟩
  have hro' : ReadOnlyOn M tape a (a + (M.q : Int)) :=
    fun x hx1 hx2 => hro x hx1 (by omega)
  have hsound := (diagramOfSegment_sound M tape hab').1 hro' false c hhead
    (fun x hx1 hx2 => hagree x hx1 (by omega))
  have hwidth : (a + (M.q : Int) - a).toNat + 1 = M.q + 1 := by omega
  rw [hwidth] at hsound
  refine ⟨fun ans h => ?_, fun q' h => ?_, fun h => ?_⟩
  · have h' := (hdiag c.state).1 ans h
    rw [h'] at hsound; exact hsound
  · have h' := (hdiag c.state).2.1 q' h
    rw [h'] at hsound; exact hsound
  · have h' := (hdiag c.state).2.2 h
    rw [h'] at hsound; exact hsound

/-! ### 3. Block-grid crossings, chiral and active-step bridges, and input-cut inequalities -/

/-- Whether a single head move `h1 -> h2` crosses a periodic grid cut `x <-> x + 1` with
`Int.emod x B = j`. -/
def stepCrossesGrid (B j : Nat) (h1 h2 : Int) : Bool :=
  (decide (h2 = h1 + 1) && decide (Int.emod h1 (B : Int) = (j : Int))) ||
  (decide (h2 = h1 - 1) && decide (Int.emod (h1 - 1) (B : Int) = (j : Int)))

/-- Number of steps in a `t`-step run from `c` that cross a cut `x <-> x + 1` with
`Int.emod x B = j`. -/
def gridCrossings {M : Machine} (B j : Nat) : Nat → Cfg M → Nat
  | 0, _ => 0
  | t + 1, c =>
    match c.step with
    | .inl _ => 0
    | .inr c' => (if stepCrossesGrid B j c.head c'.head then 1 else 0) + gridCrossings B j t c'

private theorem step_head_cases_local {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    (c'.head = c.head - 1 ∨ c'.head = c.head ∨ c'.head = c.head + 1) ∧
    (∀ i : Int, i ≠ c.head → c'.tape i = c.tape i) := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl _ => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, d⟩; rw [hδ] at hs; injection hs with heq; subst heq
    refine ⟨by cases d <;> dsimp only [Move.apply] <;> omega, fun i hi => ?_⟩
    dsimp only; exact ite_eq_right hi

private theorem sumFin_emod_eq_one {B : Nat} (hB : 0 < B) (x : Int) :
    sumFin (fun j => if Int.emod x (B : Int) = (j : Int) then 1 else 0) B = 1 := by
  have hBne : (B : Int) ≠ 0 := by omega
  have hBpos : (0 : Int) < (B : Int) := by omega
  have hnn : 0 ≤ Int.emod x (B : Int) := Int.emod_nonneg x hBne
  have hlt : Int.emod x (B : Int) < (B : Int) := Int.emod_lt_of_pos x hBpos
  let r := (Int.emod x (B : Int)).toNat
  have hr_lt : r < B := by dsimp only [r]; omega
  have hr_eq : Int.emod x (B : Int) = (r : Int) := by dsimp only [r]; omega
  have hfn : ∀ j : Nat, (if Int.emod x (B : Int) = (j : Int) then 1 else 0) =
      (if j = r then 1 else 0) := by
    intro j
    by_cases hjr : j = r
    · subst hjr; rw [ite_eq_left hr_eq, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right hjr]
  have hsum : sumFin (fun j => if Int.emod x (B : Int) = (j : Int) then 1 else 0) B =
      sumFin (fun j => if j = r then 1 else 0) B := by
    refine Nat.le_antisymm (sumFin_le _ _ fun j _ => by rw [hfn j]; exact Nat.le_refl _)
      (sumFin_le _ _ fun j _ => by rw [hfn j]; exact Nat.le_refl _)
  rw [hsum, sumFin_single hr_lt]

/-- Grid-offset partition conservation bridged to `Rule30ChiralMoveBounds`: for every block width
`B > 0`, summing `gridCrossings B j t c` over all offsets `j < B` equals
`Rule30ChiralMoveBounds.leftSteps t c + Rule30ChiralMoveBounds.rightSteps t c`. This regroups by
cut residue modulo `B` the conservation `sumCrossingsCx = LeftStepsC + RightStepsC` of
`Rule30CrossingAndChiralEquivalences.crossing_conservation_and_hennie_product_bound`. -/
theorem sum_gridCrossings_eq_chiral_moves {M : Machine} {B : Nat} (hB : 0 < B) :
    ∀ (t : Nat) (c : Cfg M),
      sumFin (fun j => gridCrossings B j t c) B = leftSteps t c + rightSteps t c
  | 0, _ => sumFin_zero_of_all_zero _ (fun _ _ => rfl)
  | t + 1, c => by
    dsimp only [leftSteps, rightSteps, Rule30ChiralMoveBounds.moveSteps]
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b =>
      have hs : c.step = .inl b := by dsimp only [Cfg.step]; rw [hδ]
      exact sumFin_zero_of_all_zero _ (fun j _ => by dsimp only [gridCrossings]; rw [hs])
    | inr trip =>
      rcases trip with ⟨p, a, d⟩
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hs : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      have hfn : ∀ j, gridCrossings B j (t + 1) c =
          (if stepCrossesGrid B j c.head c'.head then 1 else 0) + gridCrossings B j t c' := by
        intro j; dsimp only [gridCrossings]; rw [hs]
      have hsplit : sumFin (fun j => gridCrossings B j (t + 1) c) B =
          sumFin (fun j => if stepCrossesGrid B j c.head c'.head then 1 else 0) B +
          sumFin (fun j => gridCrossings B j t c') B := by
        rw [sumFin_add]
        exact Nat.le_antisymm
          (sumFin_le _ _ fun j _ => by rw [hfn j]; exact Nat.le_refl _)
          (sumFin_le _ _ fun j _ => by rw [hfn j]; exact Nat.le_refl _)
      rw [hsplit, sum_gridCrossings_eq_chiral_moves hB t c']
      dsimp only [leftSteps, rightSteps]
      cases d with
      | left =>
        have hL : c'.head = c.head - 1 := rfl
        have hstep : ∀ j, (if stepCrossesGrid B j c.head c'.head then 1 else 0) =
            (if Int.emod (c.head - 1) (B : Int) = (j : Int) then 1 else 0) := by
          intro j
          by_cases he : Int.emod (c.head - 1) (B : Int) = (j : Int)
          · simp [stepCrossesGrid, hL, he]
          · simp [stepCrossesGrid, hL, he]; intro hbad; omega
        have h1 : sumFin (fun j => if stepCrossesGrid B j c.head c'.head then 1 else 0) B = 1 := by
          have heq : sumFin (fun j => if stepCrossesGrid B j c.head c'.head then 1 else 0) B =
              sumFin (fun j => if Int.emod (c.head - 1) (B : Int) = (j : Int) then 1 else 0) B :=
            Nat.le_antisymm
              (sumFin_le _ _ fun j _ => by rw [hstep j]; exact Nat.le_refl _)
              (sumFin_le _ _ fun j _ => by rw [hstep j]; exact Nat.le_refl _)
          rw [heq, sumFin_emod_eq_one hB (c.head - 1)]
        dsimp only [Rule30ChiralMoveBounds.isMoveEq, c']
        rw [h1]; omega
      | stay =>
        have hS : c'.head = c.head := rfl
        have h0 : sumFin (fun j => if stepCrossesGrid B j c.head c'.head then 1 else 0) B = 0 :=
          sumFin_zero_of_all_zero _ (fun j _ => by
            have hne1 : ¬ (c'.head = c.head + 1) := by omega
            have hne2 : ¬ (c'.head = c.head - 1) := by omega
            simp [stepCrossesGrid, hne1, hne2])
        dsimp only [Rule30ChiralMoveBounds.isMoveEq, c']
        rw [h0]; omega
      | right =>
        have hR : c'.head = c.head + 1 := rfl
        have hstep : ∀ j, (if stepCrossesGrid B j c.head c'.head then 1 else 0) =
            (if Int.emod c.head (B : Int) = (j : Int) then 1 else 0) := by
          intro j
          by_cases he : Int.emod c.head (B : Int) = (j : Int)
          · simp [stepCrossesGrid, hR, he]
          · simp [stepCrossesGrid, hR, he]; intro hbad; omega
        have h1 : sumFin (fun j => if stepCrossesGrid B j c.head c'.head then 1 else 0) B = 1 := by
          have heq : sumFin (fun j => if stepCrossesGrid B j c.head c'.head then 1 else 0) B =
              sumFin (fun j => if Int.emod c.head (B : Int) = (j : Int) then 1 else 0) B :=
            Nat.le_antisymm
              (sumFin_le _ _ fun j _ => by rw [hstep j]; exact Nat.le_refl _)
              (sumFin_le _ _ fun j _ => by rw [hstep j]; exact Nat.le_refl _)
          rw [heq, sumFin_emod_eq_one hB c.head]
        dsimp only [Rule30ChiralMoveBounds.isMoveEq, c']
        rw [h1]; omega

private theorem chiral_moves_le_activeSteps {M : Machine} :
    ∀ (t : Nat) (c : Cfg M), leftSteps t c + rightSteps t c ≤ activeSteps t c ∧ activeSteps t c ≤ t
  | 0, _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | t + 1, c => by
    dsimp only [leftSteps, rightSteps, Rule30ChiralMoveBounds.moveSteps, activeSteps, Cfg.step]
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => dsimp only; omega
    | inr trip =>
      rcases trip with ⟨p, a, d⟩
      dsimp only
      have ih := chiral_moves_le_activeSteps t ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      dsimp only [leftSteps, rightSteps] at ih
      cases d <;> dsimp only [Rule30ChiralMoveBounds.isMoveEq] <;> omega

/-- Total grid-crossing sum over all offsets `j < B` is bounded by
`Rule30ReversalsAndMutations.activeSteps t c` and by `t`. -/
theorem sum_gridCrossings_le_activeSteps {M : Machine} {B : Nat} (hB : 0 < B)
    (t : Nat) (c : Cfg M) :
    sumFin (fun j => gridCrossings B j t c) B ≤ activeSteps t c ∧ activeSteps t c ≤ t := by
  rw [sum_gridCrossings_eq_chiral_moves hB t c]
  exact chiral_moves_le_activeSteps t c

/-- General offset-averaging bound: for every block width `B > 0`, some offset `j < B` incurs at
most `t / B` inter-block crossings
(`B * gridCrossings B j t c <= leftSteps t c + rightSteps t c <= activeSteps t c <= t`). -/
theorem exists_grid_offset_crossings_le {M : Machine} {B : Nat} (hB : 0 < B) (t : Nat) (c : Cfg M) :
    ∃ j : Nat, j < B ∧
      B * gridCrossings B j t c ≤ leftSteps t c + rightSteps t c ∧
      B * gridCrossings B j t c ≤ activeSteps t c ∧
      B * gridCrossings B j t c ≤ t ∧
      gridCrossings B j t c ≤ t / B := by
  obtain ⟨j, hj, _, hmin⟩ := exists_min_sumFin (fun j => gridCrossings B j t c) hB
  rw [sum_gridCrossings_eq_chiral_moves hB t c] at hmin
  have hle := chiral_moves_le_activeSteps t c
  have hBa : B * gridCrossings B j t c ≤ activeSteps t c := Nat.le_trans hmin hle.1
  have hBt : B * gridCrossings B j t c ≤ t := Nat.le_trans hBa hle.2
  have hdiv : gridCrossings B j t c ≤ t / B := by
    have h1 := Nat.div_le_div_right (c := B) hBt
    rwa [Nat.mul_div_right _ hB] at h1
  exact ⟨j, hj, hmin, hBa, hBt, hdiv⟩

/-- General `O(sqrt T)` shifted block-grid sweep theorem: for every machine `M`, input `n`, and
step budget `t`, setting `B = Nat.sqrt t + 1` yields a grid offset `j < B` with at most `Nat.sqrt t`
total inter-block crossings across the entire tape over all `t` steps. -/
theorem exists_sqrt_block_grid_sweeps (M : Machine) (n t : Nat) :
    ∃ j : Nat, j < Nat.sqrt t + 1 ∧
      gridCrossings (Nat.sqrt t + 1) j t (M.init n) ≤ Nat.sqrt t := by
  let B := Nat.sqrt t + 1
  obtain ⟨j, hj, _, _, hBt, _⟩ := exists_grid_offset_crossings_le (B := B) (Nat.succ_pos _) t (M.init n)
  refine ⟨j, hj, ?_⟩
  refine Classical.byContradiction fun hgt => ?_
  have hge : B ≤ gridCrossings B j t (M.init n) := by dsimp only [B]; omega
  have hsq : B * B ≤ B * gridCrossings B j t (M.init n) := Nat.mul_le_mul_left B hge
  have hlt : t < B * B := Nat.lt_succ_sqrt t
  omega

private theorem noDup_cutsInterval (a : Int) (B : Nat) :
    NoDup ((List.range B).map (fun k : Nat => a + (k : Int))) := by
  induction B with
  | zero => trivial
  | succ m ih =>
    rw [List.range_succ, List.map_append]; dsimp only [List.map]
    have hnot : a + (m : Int) ∉ (List.range m).map (fun k : Nat => a + (k : Int)) := by
      intro hm; rcases List.mem_map.mp hm with ⟨k, hk, heq⟩
      have := List.mem_range.mp hk; omega
    revert ih hnot; generalize (List.range m).map (fun k : Nat => a + (k : Int)) = xs
    intro ihm hnot
    induction xs with
    | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => by nomatch h), trivial⟩
    | cons y ys ihxs =>
      rcases ihm with ⟨hny, hndy⟩
      dsimp only [List.cons_append, NoDup]
      refine ⟨?_, ihxs hndy (fun h => hnot (List.mem_cons_of_mem y h))⟩
      intro h; rcases List.mem_append.mp h with h1 | h2
      · exact hny h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hnot List.mem_cons_self
        · nomatch h3

/-- Window cut extraction: on any contiguous interval of `B > 0` cuts `[a, a + B)`, some cut `b`
in `[a, a + B)` satisfies `B * (crossingSeq b t c).length <= exactSteps t c <= t`. -/
theorem exists_low_crossing_cut_in_interval {M : Machine} (a : Int) {B : Nat} (hB : 0 < B)
    (t : Nat) (c : Cfg M) :
    ∃ b : Int, a ≤ b ∧ b < a + (B : Int) ∧
      B * (crossingSeq b t c).length ≤ exactSteps t c ∧
      B * (crossingSeq b t c).length ≤ t := by
  let bs := (List.range B).map (fun k : Nat => a + (k : Int))
  obtain ⟨hsum, hex⟩ := sum_crossings_le_steps bs (noDup_cutsInterval a B) t c
  have hsum_eq : sumFin (fun k => (crossingSeq (a + (k : Int)) t c).length) B =
      sumNat (bs.map (fun b => (crossingSeq b t c).length)) := by
    rw [sumFin_eq_sumNat_range]
    dsimp only [bs]; rw [List.map_map]; rfl
  obtain ⟨k, hk, _, hmin⟩ := exists_min_sumFin (fun k => (crossingSeq (a + (k : Int)) t c).length) hB
  rw [hsum_eq] at hmin
  refine ⟨a + (k : Int), by omega, by omega, Nat.le_trans hmin hsum, Nat.le_trans hmin (Nat.le_trans hsum hex)⟩

private theorem isDyadicFoolingSet_filter {f : Nat → Bool} {b : Nat} {pairs : List (Nat × Nat)}
    (p : Nat × Nat → Bool) (hf : IsDyadicFoolingSet f b pairs) :
    IsDyadicFoolingSet f b (pairs.filter p) := by
  rcases hf with ⟨hnd, hdom, hrect⟩
  refine ⟨Rule30CrossingSequences.noDup_filter p hnd, fun x hx => hdom x (List.mem_filter.mp hx).1,
    fun x y hx hy hne hfeq => hrect x y (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 hne hfeq⟩

private theorem dyadic_pair_input_inj (b : Nat) {p1 p2 : Nat × Nat}
    (h1 : p1.1 < 2 ^ (b + 1)) (h2 : p2.1 < 2 ^ (b + 1))
    (heq : p1.1 + 2 ^ (b + 1) * p1.2 = p2.1 + 2 ^ (b + 1) * p2.2) : p1 = p2 := by
  have hmod : p1.1 = p2.1 := by
    have hm1 : (p1.1 + 2 ^ (b + 1) * p1.2) % 2 ^ (b + 1) = p1.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have hm2 : (p2.1 + 2 ^ (b + 1) * p2.2) % 2 ^ (b + 1) = p2.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    rw [← hm1, heq, hm2]
  have hpos : 0 < 2 ^ (b + 1) := Nat.two_pow_pos (b + 1)
  have hmul : 2 ^ (b + 1) * p1.2 = 2 ^ (b + 1) * p2.2 := by omega
  have hv : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hpos hmul
  cases p1; cases p2; dsimp only at hmod hv; subst hmod; subst hv; rfl

/-- Multi-cut Hennie double-counting time lower bound: if `M` computes `f` within time `U` on a
test set `S`, and every cut `b = a + k` (`k < B`, `0 < B`) carries a dyadic fooling set `pairs`
of size at least `K` whose inputs lie in `S`, then averaging
`Rule30CrossingSequences.fooling_set_crossing_lower_bound` over the `B` cuts gives, for every
threshold `L`, `B * ((K - 2 * geomSum (M.q + 1) L) * (L + 1)) <= S.length * U`. -/
theorem dyadic_interval_fooling_time_lower_bound {M : Machine} {f : Nat → Bool} {T : Nat → Nat}
    (hcomp : Computes M f T) (S : List Nat) (a : Nat) {B : Nat} (hB : 0 < B)
    (K L U : Nat)
    (hU : ∀ n, n ∈ S → T n ≤ U)
    (hfool : ∀ k, k < B →
      ∃ pairs : List (Nat × Nat),
        IsDyadicFoolingSet f (a + k) pairs ∧
        K ≤ pairs.length ∧
        ∀ p, p ∈ pairs → p.1 + 2 ^ (a + k + 1) * p.2 ∈ S) :
    B * ((K - 2 * geomSum (M.q + 1) L) * (L + 1)) ≤ S.length * U := by
  let cost : Nat → Nat → Nat := fun k n => (crossingSeq ((a + k : Nat) : Int) (T n) (M.init n)).length
  have hrow : ∀ n, n ∈ S → sumFin (fun k => cost k n) B ≤ U := by
    intro n hn
    let bs := (List.range B).map (fun k : Nat => (a : Int) + (k : Int))
    obtain ⟨hsum, hex⟩ := sum_crossings_le_steps bs (noDup_cutsInterval (a : Int) B) (T n) (M.init n)
    have hsum_eq : sumFin (fun k => cost k n) B =
        sumNat (bs.map (fun b => (crossingSeq b (T n) (M.init n)).length)) := by
      rw [sumFin_eq_sumNat_range]; dsimp only [bs, cost]; rw [List.map_map]; congr 1
    rw [hsum_eq]
    exact Nat.le_trans hsum (Nat.le_trans hex (hU n hn))
  have hdouble : sumFin (fun k => sumNat (S.map (cost k))) B ≤ S.length * U := by
    rw [sumFin_sumNat_swap]
    calc sumNat (S.map (fun n => sumFin (fun k => cost k n) B))
        ≤ sumNat (S.map (fun _ => U)) := sumNat_map_le _ _ hrow
      _ = S.length * U := sumNat_map_const U S
  obtain ⟨k0, hk0, _, hmin⟩ := exists_min_sumFin (fun k => sumNat (S.map (cost k))) hB
  have hBsum : B * sumNat (S.map (cost k0)) ≤ S.length * U := Nat.le_trans hmin hdouble
  obtain ⟨pairs, hf0, hK, hsubS⟩ := hfool k0 hk0
  let b0 := a + k0
  let inp : Nat × Nat → Nat := fun p => p.1 + 2 ^ (b0 + 1) * p.2
  have hnd_inp : NoDup (pairs.map inp) :=
    noDup_map_inj inp hf0.1 (fun p1 p2 hp1 hp2 heq =>
      dyadic_pair_input_inj b0 (hf0.2.1 p1 hp1).1 (hf0.2.1 p2 hp2).1 heq)
  have hsub_sum : sumNat (pairs.map (fun p => cost k0 (inp p))) ≤ sumNat (S.map (cost k0)) := by
    have hmap : pairs.map (fun p => cost k0 (inp p)) = (pairs.map inp).map (cost k0) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact sumNat_map_le_of_noDup_sub (cost k0) (pairs.map inp) S hnd_inp (fun u hu => by
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hsubS p hp)
  let isShort : Nat × Nat → Bool := fun p => decide (cost k0 (inp p) ≤ L)
  let shortP := pairs.filter isShort
  let longP := pairs.filter (fun p => !isShort p)
  have hshort_le : shortP.length ≤ 2 * geomSum (M.q + 1) L :=
    fooling_set_crossing_lower_bound hcomp b0 shortP L (isDyadicFoolingSet_filter isShort hf0)
      (fun p hp => by
        have hfl := (List.mem_filter.mp hp).2
        dsimp only [isShort, cost, inp, b0] at hfl
        exact decide_eq_true_eq.mp hfl)
  have hlen_split := length_filter_add_not isShort pairs
  have hlong_ge : K - 2 * geomSum (M.q + 1) L ≤ longP.length := by
    dsimp only [shortP, longP] at hshort_le hlen_split ⊢; omega
  have hlong_sum : longP.length * (L + 1) ≤ sumNat (pairs.map (fun p => cost k0 (inp p))) := by
    have h1 : sumNat (longP.map (fun _ => L + 1)) ≤ sumNat (longP.map (fun p => cost k0 (inp p))) :=
      sumNat_map_le _ _ (fun p hp => by
        have hfl := (List.mem_filter.mp hp).2
        dsimp only [isShort] at hfl
        have hnot : ¬ (cost k0 (inp p) ≤ L) := by
          intro hle; rw [decide_eq_true hle] at hfl; nomatch hfl
        omega)
    rw [sumNat_map_const (L + 1) longP] at h1
    have hsplit := sumNat_map_filter_add (fun p => cost k0 (inp p)) isShort pairs
    dsimp only [longP] at h1 ⊢; omega
  have hcut_lb : (K - 2 * geomSum (M.q + 1) L) * (L + 1) ≤ sumNat (S.map (cost k0)) :=
    Nat.le_trans (Nat.mul_le_mul_right (L + 1) hlong_ge) (Nat.le_trans hlong_sum hsub_sum)
  exact Nat.le_trans (Nat.mul_le_mul_left B hcut_lb) hBsum

/-- Multi-scale cut-window fooling predicate: for every machine state count `Q >= 1` and linear
factor `C`, some duplicate-free test set `S` bounded by `N` admits a `B`-cut window `[a, a + B)`
whose dyadic fooling sets inside `S` exceed the linear time budget `C * (N + 1)`. -/
def HasWindowFoolingObstruction (f : Nat → Bool) : Prop :=
  ∀ (Q C : Nat), 1 ≤ Q →
    ∃ (N a B K L : Nat) (S : List Nat),
      0 < B ∧ NoDup S ∧ (∀ n, n ∈ S → n ≤ N) ∧
      (∀ k, k < B →
        ∃ pairs : List (Nat × Nat),
          IsDyadicFoolingSet f (a + k) pairs ∧
          K ≤ pairs.length ∧
          ∀ p, p ∈ pairs → p.1 + 2 ^ (a + k + 1) * p.2 ∈ S) ∧
      S.length * (C * (N + 1)) < B * ((K - 2 * geomSum Q L) * (L + 1))

private theorem geomSum_ge_two_pow_sub_one {Q : Nat} (hQ : 2 ≤ Q) :
    ∀ L : Nat, 2 ^ (L + 1) ≤ geomSum Q L + 1
  | 0 => by simp [geomSum]
  | L + 1 => by
    have ih := geomSum_ge_two_pow_sub_one hQ L
    have hpow : 2 ^ (L + 1) ≤ Q ^ (L + 1) := Nat.pow_le_pow_left hQ (L + 1)
    dsimp only [geomSum]
    rw [Nat.pow_succ]
    omega

private theorem lt_of_two_pow_lt_two_pow {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  refine Classical.byContradiction fun hge => ?_
  have hle : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Polylogarithmic ceiling for input-window Hennie crossing-sequence lower bounds: for every
`f : Nat -> Bool`, state count `Q >= 2`, duplicate-free set `S` bounded by `N`, and `B`-cut window
`[a, a + B)` of dyadic fooling sets of size at least `K` inside `S`, the multi-cut double-counting
lower bound from `dyadic_interval_fooling_time_lower_bound` is at most
`S.length * (bitLen N * bitLen N)` (giving at most `(bitLen N)^2` per input whenever `S` is
nonempty). -/
theorem input_window_hennie_bound_polylog_ceiling
    (f : Nat → Bool) {Q N a B K L : Nat} {S : List Nat}
    (hQ : 2 ≤ Q) (hB : 0 < B) (hnd : NoDup S) (hSN : ∀ n, n ∈ S → n ≤ N)
    (hfool : ∀ k, k < B →
      ∃ pairs : List (Nat × Nat),
        IsDyadicFoolingSet f (a + k) pairs ∧
        K ≤ pairs.length ∧
        ∀ p, p ∈ pairs → p.1 + 2 ^ (a + k + 1) * p.2 ∈ S) :
    B * ((K - 2 * geomSum Q L) * (L + 1)) ≤ S.length * (bitLen N * bitLen N) ∧
    (0 < S.length →
      (B * ((K - 2 * geomSum Q L) * (L + 1))) / S.length ≤ bitLen N * bitLen N) := by
  have hmain : B * ((K - 2 * geomSum Q L) * (L + 1)) ≤ S.length * (bitLen N * bitLen N) := by
    by_cases hpos : 2 * geomSum Q L < K
    · have hgeom_pos : 1 ≤ geomSum Q L := by
        have := geomSum_ge_two_pow_sub_one hQ L
        have h2 : 2 ≤ 2 ^ (L + 1) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos L)
          simpa using this
        omega
      have hK3 : 3 ≤ K := by omega
      obtain ⟨pairs0, hf0, hK0, hsub0⟩ := hfool 0 hB
      let inp0 : Nat × Nat → Nat := fun p => p.1 + 2 ^ (a + 0 + 1) * p.2
      have hnd0 : NoDup (pairs0.map inp0) :=
        noDup_map_inj inp0 hf0.1 (fun p1 p2 hp1 hp2 heq =>
          dyadic_pair_input_inj (a + 0) (hf0.2.1 p1 hp1).1 (hf0.2.1 p2 hp2).1 heq)
      have hK_le_S : K ≤ S.length := by
        have hle := noDup_subset_len_le (pairs0.map inp0) S hnd0 (fun u hu => by
          rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩; exact hsub0 p hp)
        rw [List.length_map] at hle
        omega
      have hS_le_N : S.length ≤ N + 1 := by
        have hle := noDup_subset_len_le S (List.range (N + 1)) hnd
          (fun n hn => List.mem_range.mpr (by have := hSN n hn; omega))
        rwa [List.length_range] at hle
      obtain ⟨pairsB, hfB, hKB, hsubB⟩ := hfool (B - 1) (by omega)
      have hB_le : B ≤ bitLen N := by
        cases hlist : pairsB with
        | nil => rw [hlist] at hKB; simp at hKB; omega
        | cons p ps =>
          have hp : p ∈ pairsB := by rw [hlist]; exact List.mem_cons_self
          have hp2 : 1 ≤ p.2 := (hfB.2.1 p hp).2
          have hpS : p.1 + 2 ^ (a + (B - 1) + 1) * p.2 ∈ S := hsubB p hp
          have hpN : p.1 + 2 ^ (a + (B - 1) + 1) * p.2 ≤ N := hSN _ hpS
          have hab_eq : a + (B - 1) + 1 = a + B := by omega
          rw [hab_eq] at hpN
          have hpow_le : 2 ^ (a + B) ≤ 2 ^ (a + B) * p.2 := by
            have := Nat.mul_le_mul_left (2 ^ (a + B)) hp2
            simpa using this
          have hlt : 2 ^ (a + B) < 2 ^ bitLen N := Nat.lt_of_le_of_lt (Nat.le_trans hpow_le (by omega)) (lt_two_pow_bitLen N)
          have hlt_exp := lt_of_two_pow_lt_two_pow hlt
          omega
      have hL_le : L + 1 ≤ bitLen N := by
        refine Classical.byContradiction fun hgt => ?_
        have hge : bitLen N + 1 ≤ L + 2 := by omega
        have hpow_ge : 2 ^ (bitLen N + 1) ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) hge
        have hgeom := geomSum_ge_two_pow_sub_one hQ L
        have hpow_le : 2 ^ (L + 2) ≤ N + 2 := by
          rw [Nat.pow_succ]
          omega
        have hNlt : N < 2 ^ bitLen N := lt_two_pow_bitLen N
        rw [Nat.pow_succ] at hpow_ge
        omega
      have hdiff_le : K - 2 * geomSum Q L ≤ S.length := by omega
      have hBL : B * (L + 1) ≤ bitLen N * bitLen N := Nat.mul_le_mul hB_le hL_le
      have hmul := Nat.mul_le_mul hdiff_le hBL
      have hrw : B * ((K - 2 * geomSum Q L) * (L + 1)) = (K - 2 * geomSum Q L) * (B * (L + 1)) := by
        rw [Nat.mul_left_comm]
      rw [hrw]
      exact hmul
    · have hzero : K - 2 * geomSum Q L = 0 := by omega
      rw [hzero]
      simp
  refine ⟨hmain, fun hS => ?_⟩
  have hdiv := Nat.div_le_div_right (c := S.length) hmain
  rwa [Nat.mul_comm S.length (bitLen N * bitLen N), Nat.mul_div_cancel _ hS] at hdiv

private theorem sq_succ_le_two_mul_two_pow_of_ge_four :
    ∀ d : Nat, 4 ≤ d → (d + 1) * (d + 1) ≤ 2 * 2 ^ d := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    intro h
    by_cases hd4 : d < 4
    · have hd3 : d = 3 := by omega
      subst hd3; decide
    · have ihd := ih (by omega)
      have hstep : (d + 1 + 1) * (d + 1 + 1) ≤ 2 * ((d + 1) * (d + 1)) := by
        have hsq : 2 ≤ d * d := by
          have := Nat.mul_le_mul (by omega : 4 ≤ d) (by omega : 4 ≤ d)
          omega
        have hexp1 : (d + 1 + 1) * (d + 1 + 1) = d * d + 4 * d + 4 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        have hexp2 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [hexp1, hexp2]; omega
      rw [Nat.pow_succ]
      omega

private theorem bitLen_sq_le_two_mul_succ (N : Nat) : bitLen N * bitLen N ≤ 2 * (N + 1) := by
  by_cases hN : N = 0
  · subst hN; simp [bitLen]
  · have hpos : 0 < bitLen N := by
      refine Classical.byContradiction fun h0 => ?_
      have hb0 : bitLen N = 0 := by omega
      have hlt := lt_two_pow_bitLen N
      rw [hb0] at hlt; simp at hlt; exact hN hlt
    let d := bitLen N - 1
    have hd_lt : d < bitLen N := by dsimp only [d]; omega
    have hpow : 2 ^ d ≤ N := two_pow_le_of_lt_bitLen hd_lt
    have hbl : bitLen N = d + 1 := by dsimp only [d]; omega
    rw [hbl]
    have hd_bound : (d + 1) * (d + 1) ≤ 2 * (2 ^ d + 1) := by
      match d with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | k + 4 =>
        have h4 := sq_succ_le_two_mul_two_pow_of_ge_four (k + 4) (by omega)
        omega
    omega

/-- Function-general input-cut fooling ceiling: `¬ HasWindowFoolingObstruction f` holds for
every function `f : Nat -> Bool` (already at `Q = 2, C = 2`), because input-window dyadic
fooling lower bounds are at most `S.length * (bitLen N)^2 <= S.length * (2 * (N + 1))`. -/
theorem not_hasWindowFoolingObstruction (f : Nat → Bool) :
    ¬ HasWindowFoolingObstruction f := by
  intro hobs
  obtain ⟨N, a, B, K, L, S, hB, hnd, hSN, hfool, hstrict⟩ := hobs 2 2 (by omega)
  have hceil := (input_window_hennie_bound_polylog_ceiling f (Q := 2) (L := L) (by omega) hB hnd hSN hfool).1
  have hlin : S.length * (bitLen N * bitLen N) ≤ S.length * (2 * (N + 1)) :=
    Nat.mul_le_mul_left S.length (bitLen_sq_le_two_mul_succ N)
  omega

/-! ### 4. Multi-Block Checkerboard Splicing and Linear-Time Block-Grid Factorizations -/

/-- Periodic block index containing tape cell `i` for block width `B` and cut offset `j`: block
`k` is `[k * B + j + 1, (k + 1) * B + j]`, bounded by cuts `k * B + j` and `(k + 1) * B + j`. -/
def blockIdx (B j : Nat) (i : Int) : Int :=
  Int.ediv (i - (j : Int) - 1) (B : Int)

/-- Parity predicate assigning alternating colors to adjacent width-`B` tape blocks. -/
def isEvenBlock (B j : Nat) (i : Int) : Bool :=
  decide (Int.emod (blockIdx B j i) 2 = 0)

/-- Checkerboard tape splice taking even blocks from `tEven` and odd blocks from `tOdd`. -/
def paritySpliceTape {α : Type} (B j : Nat) (tEven tOdd : Int → α) (i : Int) : α :=
  if isEvenBlock B j i then tEven i else tOdd i

/-- Checkerboard configuration splice activating `cEven` on even blocks and `cOdd` on odd blocks. -/
def paritySpliceCfg {M : Machine} (B j : Nat) (cEven cOdd : Cfg M) (evenActive : Bool) : Cfg M :=
  if evenActive then
    { state := cEven.state, head := cEven.head, tape := paritySpliceTape B j cEven.tape cOdd.tape }
  else
    { state := cOdd.state, head := cOdd.head, tape := paritySpliceTape B j cEven.tape cOdd.tape }

/-- Ordered sequence of `(isRight, state)` boundary events at periodic grid cuts `x = j (mod B)`. -/
def gridSweepTranscript {M : Machine} (B j : Nat) : Nat → Cfg M → List (Bool × Fin (M.q + 1))
  | 0, _ => []
  | t + 1, c =>
    match c.step with
    | .inl _ => []
    | .inr c' =>
      if c'.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int) then
        (true, c'.state) :: gridSweepTranscript B j t c'
      else if c'.head = c.head - 1 ∧ Int.emod (c.head - 1) (B : Int) = (j : Int) then
        (false, c'.state) :: gridSweepTranscript B j t c'
      else
        gridSweepTranscript B j t c'

/-- Whether the last active configuration in a `t`-step run lies in an even block. -/
def lastActiveEven {M : Machine} (B j : Nat) : Nat → Cfg M → Bool
  | 0, c => isEvenBlock B j c.head
  | t + 1, c =>
    match c.step with
    | .inl _ => isEvenBlock B j c.head
    | .inr c' => lastActiveEven B j t c'

private theorem gridSweepTranscript_length_eq {M : Machine} (B j : Nat) :
    ∀ (t : Nat) (c : Cfg M), (gridSweepTranscript B j t c).length = gridCrossings B j t c
  | 0, _ => rfl
  | t + 1, c => by
    dsimp only [gridSweepTranscript, gridCrossings]
    cases hs : c.step with
    | inl _ => rfl
    | inr c' =>
      dsimp only
      have ih := gridSweepTranscript_length_eq B j t c'
      by_cases hR : c'.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int)
      · rw [ite_eq_left hR]
        have hsc : stepCrossesGrid B j c.head c'.head = true := by
          dsimp only [stepCrossesGrid]; rw [decide_eq_true hR.1, decide_eq_true hR.2]; rfl
        rw [ite_eq_left hsc]; dsimp only [List.length]; omega
      · rw [ite_eq_right hR]
        by_cases hL : c'.head = c.head - 1 ∧ Int.emod (c.head - 1) (B : Int) = (j : Int)
        · rw [ite_eq_left hL]
          have hsc : stepCrossesGrid B j c.head c'.head = true := by
            dsimp only [stepCrossesGrid]; rw [decide_eq_true hL.1, decide_eq_true hL.2]
            simp
          rw [ite_eq_left hsc]; dsimp only [List.length]; omega
        · rw [ite_eq_right hL]
          have hsc : stepCrossesGrid B j c.head c'.head = false := by
            dsimp only [stepCrossesGrid]
            cases h1 : decide (c'.head = c.head + 1)
            · cases h2 : decide (c'.head = c.head - 1)
              · rfl
              · have h2' := decide_eq_true_eq.mp h2
                have hm : Int.emod (c.head - 1) (B : Int) ≠ (j : Int) := fun he => hL ⟨h2', he⟩
                rw [decide_eq_false hm]; rfl
            · have h1' := decide_eq_true_eq.mp h1
              have hm : Int.emod c.head (B : Int) ≠ (j : Int) := fun he => hR ⟨h1', he⟩
              rw [decide_eq_false hm, decide_eq_false (by omega : ¬ (c'.head = c.head - 1))]; rfl
          rw [hsc]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih

private theorem int_ediv_unique {B : Int} (hB : 0 < B) {q1 q2 r1 r2 : Int}
    (hr1 : 0 ≤ r1 ∧ r1 < B) (hr2 : 0 ≤ r2 ∧ r2 < B)
    (heq : B * q1 + r1 = B * q2 + r2) : q1 = q2 ∧ r1 = r2 := by
  have hq : q1 = q2 := by
    refine Classical.byContradiction fun hne => ?_
    by_cases hlt : q1 < q2
    · have h1 : q1 + 1 ≤ q2 := by omega
      have hmul : B * (q1 + 1) ≤ B * q2 := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul; omega
    · have h1 : q2 + 1 ≤ q1 := by omega
      have hmul : B * (q2 + 1) ≤ B * q1 := Int.mul_le_mul_of_nonneg_left h1 (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul; omega
  subst hq; exact ⟨rfl, by omega⟩

private theorem int_ediv_mul_add {B : Int} (hB : 0 < B) (k s : Int) (hs : 0 ≤ s ∧ s < B) :
    Int.ediv (B * k + s) B = k := by
  have hdiv : B * Int.ediv (B * k + s) B + Int.emod (B * k + s) B = B * k + s :=
    Int.mul_ediv_add_emod (B * k + s) B
  have hnn := Int.emod_nonneg (B * k + s) (by omega : B ≠ 0)
  have hlt := Int.emod_lt_of_pos (B * k + s) hB
  exact (int_ediv_unique hB ⟨hnn, hlt⟩ hs hdiv).1

private theorem blockIdx_succ_eq {B j : Nat} (hB : 0 < B) (hj : j < B) (x : Int) :
    (Int.emod x (B : Int) = (j : Int) →
      blockIdx B j (x + 1) = blockIdx B j x + 1 ∧
      x = (blockIdx B j x + 1) * (B : Int) + (j : Int) ∧
      isEvenBlock B j (x + 1) = !isEvenBlock B j x) ∧
    (Int.emod x (B : Int) ≠ (j : Int) →
      blockIdx B j (x + 1) = blockIdx B j x ∧
      isEvenBlock B j (x + 1) = isEvenBlock B j x) := by
  have hBpos : (0 : Int) < (B : Int) := by omega
  have hBne : (B : Int) ≠ 0 := by omega
  let q := Int.ediv x (B : Int)
  let r := Int.emod x (B : Int)
  have hqr : (B : Int) * q + r = x := Int.mul_ediv_add_emod x (B : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg x hBne
  have hr_lt : r < (B : Int) := Int.emod_lt_of_pos x hBpos
  constructor
  · intro heq
    have hx1 : x + 1 - (j : Int) - 1 = (B : Int) * q + 0 := by
      have : r = (j : Int) := heq; omega
    have hx0 : x - (j : Int) - 1 = (B : Int) * (q - 1) + ((B : Int) - 1) := by
      rw [Int.mul_sub, Int.mul_one]; have : r = (j : Int) := heq; omega
    have hb1 : blockIdx B j (x + 1) = q := by
      dsimp only [blockIdx]; rw [hx1]; exact int_ediv_mul_add hBpos q 0 (by omega)
    have hb0 : blockIdx B j x = q - 1 := by
      dsimp only [blockIdx]; rw [hx0]; exact int_ediv_mul_add hBpos (q - 1) ((B : Int) - 1) (by omega)
    have hmul_comm : (blockIdx B j x + 1) * (B : Int) = (B : Int) * q := by
      rw [hb0, show q - 1 + 1 = q by omega, Int.mul_comm]
    refine ⟨by omega, by rw [hmul_comm]; have : r = (j : Int) := heq; omega, ?_⟩
    dsimp only [isEvenBlock]; rw [hb1, hb0]
    have hq_nn : 0 ≤ Int.emod q 2 := Int.emod_nonneg q (by decide)
    have hq_lt : Int.emod q 2 < 2 := Int.emod_lt_of_pos q (by decide)
    have hq_div : 2 * Int.ediv q 2 + Int.emod q 2 = q := Int.mul_ediv_add_emod q 2
    have hq_mod : Int.emod q 2 = 0 ∨ Int.emod q 2 = 1 := by omega
    rcases hq_mod with h0 | h1
    · have hq1 : Int.emod (q - 1) 2 = 1 := by
        have hq' : q - 1 = 2 * (Int.ediv q 2 - 1) + 1 := by omega
        have hd : 2 * Int.ediv (q - 1) 2 + Int.emod (q - 1) 2 = 2 * (Int.ediv q 2 - 1) + 1 :=
          (Int.mul_ediv_add_emod (q - 1) 2).trans hq'
        exact (int_ediv_unique (by decide : (0 : Int) < 2)
          ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩ (by omega) hd).2
      rw [decide_eq_true h0, decide_eq_false (by omega)]; rfl
    · have hq1 : Int.emod (q - 1) 2 = 0 := by
        have hq' : q - 1 = 2 * Int.ediv q 2 + 0 := by omega
        have hd : 2 * Int.ediv (q - 1) 2 + Int.emod (q - 1) 2 = 2 * Int.ediv q 2 + 0 :=
          (Int.mul_ediv_add_emod (q - 1) 2).trans hq'
        exact (int_ediv_unique (by decide : (0 : Int) < 2)
          ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩ (by omega) hd).2
      rw [decide_eq_false (by omega), decide_eq_true hq1]; rfl
  · intro hne
    by_cases hgt : (j : Int) < r
    · have hx1 : x + 1 - (j : Int) - 1 = (B : Int) * q + (r - (j : Int)) := by omega
      have hx0 : x - (j : Int) - 1 = (B : Int) * q + (r - (j : Int) - 1) := by omega
      have hb1 : blockIdx B j (x + 1) = q := by
        dsimp only [blockIdx]; rw [hx1]; exact int_ediv_mul_add hBpos q (r - (j : Int)) (by omega)
      have hb0 : blockIdx B j x = q := by
        dsimp only [blockIdx]; rw [hx0]; exact int_ediv_mul_add hBpos q (r - (j : Int) - 1) (by omega)
      have heqb : blockIdx B j (x + 1) = blockIdx B j x := hb1.trans hb0.symm
      exact ⟨heqb, by dsimp only [isEvenBlock]; rw [heqb]⟩
    · have hlt : r < (j : Int) := by dsimp only [r] at hne ⊢; omega
      have hx1 : x + 1 - (j : Int) - 1 = (B : Int) * (q - 1) + ((B : Int) + r - (j : Int)) := by
        rw [Int.mul_sub, Int.mul_one]; omega
      have hx0 : x - (j : Int) - 1 = (B : Int) * (q - 1) + ((B : Int) + r - (j : Int) - 1) := by
        rw [Int.mul_sub, Int.mul_one]; omega
      have hb1 : blockIdx B j (x + 1) = q - 1 := by
        dsimp only [blockIdx]; rw [hx1]
        exact int_ediv_mul_add hBpos (q - 1) ((B : Int) + r - (j : Int)) (by omega)
      have hb0 : blockIdx B j x = q - 1 := by
        dsimp only [blockIdx]; rw [hx0]
        exact int_ediv_mul_add hBpos (q - 1) ((B : Int) + r - (j : Int) - 1) (by omega)
      have heqb : blockIdx B j (x + 1) = blockIdx B j x := hb1.trans hb0.symm
      exact ⟨heqb, by dsimp only [isEvenBlock]; rw [heqb]⟩

private theorem grid_halted_pad {M : Machine} (B j : Nat) :
    ∀ {t : Nat} {c : Cfg M} {out : Bool}, runCfg t c = .inl out → ∀ k : Nat,
      runCfg (t + k) c = .inl out ∧
      exactSteps (t + k) c = exactSteps t c ∧
      gridSweepTranscript B j (t + k) c = gridSweepTranscript B j t c ∧
      lastActiveEven B j (t + k) c = lastActiveEven B j t c
  | 0, _, _, h, _ => nomatch h
  | t + 1, c, out, h, k => by
    rw [show (t + 1) + k = (t + k) + 1 by omega]
    dsimp only [runCfg, exactSteps, gridSweepTranscript, lastActiveEven] at h ⊢
    cases hs : c.step with
    | inl b0 => rw [hs] at h; dsimp only at h ⊢; exact ⟨h, rfl, rfl, rfl⟩
    | inr c' =>
      rw [hs] at h; dsimp only at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := grid_halted_pad B j h k
      exact ⟨h1, by rw [h2], by rw [h3], h4⟩

private theorem grid_runSteps_chain {M : Machine} (B j : Nat) :
    ∀ (k : Nat) (c0 c1 : Cfg M), runSteps k c0 = some c1 → ∀ rem : Nat,
      runCfg (k + rem) c0 = runCfg rem c1 ∧
      exactSteps (k + rem) c0 = k + exactSteps rem c1 ∧
      gridSweepTranscript B j (k + rem) c0 =
        gridSweepTranscript B j k c0 ++ gridSweepTranscript B j rem c1 ∧
      (1 ≤ rem → lastActiveEven B j (k + rem) c0 = lastActiveEven B j rem c1)
  | 0, c0, c1, hs, rem => by
    injection hs with heq; subst heq; simp [Nat.zero_add, gridSweepTranscript]
  | k + 1, c0, c1, hs, rem => by
    dsimp only [runSteps] at hs
    rw [show (k + 1) + rem = (k + rem) + 1 by omega]
    dsimp only [runCfg, exactSteps, gridSweepTranscript, lastActiveEven]
    cases hst : c0.step with
    | inl _ => rw [hst] at hs; nomatch hs
    | inr c' =>
      rw [hst] at hs
      obtain ⟨h1, h2, h3, h4⟩ := grid_runSteps_chain B j k c' c1 hs rem
      refine ⟨h1, by change 1 + exactSteps (k + rem) c' = _; omega, ?_, h4⟩
      dsimp only
      by_cases hR : c'.head = c0.head + 1 ∧ Int.emod c0.head (B : Int) = (j : Int)
      · rw [ite_eq_left hR, ite_eq_left hR, h3]; rfl
      · rw [ite_eq_right hR, ite_eq_right hR]
        by_cases hL : c'.head = c0.head - 1 ∧ Int.emod (c0.head - 1) (B : Int) = (j : Int)
        · rw [ite_eq_left hL, ite_eq_left hL, h3]; rfl
        · rw [ite_eq_right hL, ite_eq_right hL, h3]

private theorem parity_excursion {M : Machine} {B j : Nat} (hB : 0 < B) (hj : j < B) (ev : Bool) :
    ∀ (t : Nat) (c : Cfg M) {out : Bool},
      isEvenBlock B j c.head = ev →
      runCfg t c = .inl out →
      ((gridSweepTranscript B j t c = [] ∧ lastActiveEven B j t c = ev ∧
        ∀ tOther : Int → Fin (M.s + 3),
          let tp := if ev then paritySpliceTape B j c.tape tOther else paritySpliceTape B j tOther c.tape
          let csp : Cfg M := { state := c.state, head := c.head, tape := tp }
          runCfg t csp = .inl out ∧
          exactSteps t csp = exactSteps t c ∧
          gridSweepTranscript B j t csp = [] ∧
          lastActiveEven B j t csp = ev) ∨
       (∃ (isRight : Bool) (q1 : Fin (M.q + 1)) (tr' : List (Bool × Fin (M.q + 1))) (k : Nat) (c1 : Cfg M),
          1 ≤ k ∧ k < t ∧
          gridSweepTranscript B j t c = (isRight, q1) :: tr' ∧
          c1.state = q1 ∧
          c1.head = (if isRight then (blockIdx B j c.head + 1) * (B : Int) + (j : Int) + 1
                     else blockIdx B j c.head * (B : Int) + (j : Int)) ∧
          isEvenBlock B j c1.head = !ev ∧
          (∀ i : Int, isEvenBlock B j i ≠ ev → c1.tape i = c.tape i) ∧
          runCfg (t - k) c1 = .inl out ∧
          exactSteps t c = k + exactSteps (t - k) c1 ∧
          gridSweepTranscript B j (t - k) c1 = tr' ∧
          lastActiveEven B j (t - k) c1 = lastActiveEven B j t c ∧
          ∀ tOther : Int → Fin (M.s + 3),
            let tp0 := if ev then paritySpliceTape B j c.tape tOther else paritySpliceTape B j tOther c.tape
            let tp1 := if ev then paritySpliceTape B j c1.tape tOther else paritySpliceTape B j tOther c1.tape
            let csp : Cfg M := { state := c.state, head := c.head, tape := tp0 }
            let csp1 : Cfg M := { state := q1, head := c1.head, tape := tp1 }
            runSteps k csp = some csp1 ∧ gridSweepTranscript B j k csp = [(isRight, q1)]))
  | 0, _, _, _, h => nomatch h
  | t + 1, c, out, hev, hrun => by
    dsimp only [runCfg] at hrun
    have htape_at_head : ∀ tOther : Int → Fin (M.s + 3),
        (if ev then paritySpliceTape B j c.tape tOther else paritySpliceTape B j tOther c.tape) c.head =
        c.tape c.head := by
      intro tOther; cases ev <;> simp [paritySpliceTape, hev]
    dsimp only [Cfg.step] at hrun
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b0 =>
      rw [hδ] at hrun; dsimp only at hrun; injection hrun with hb0; subst hb0
      left
      have hc_step : c.step = .inl b0 := by dsimp only [Cfg.step]; rw [hδ]
      refine ⟨by simp [gridSweepTranscript, hc_step], by simp [lastActiveEven, hc_step, hev], fun tOther => ?_⟩
      let tp := if ev then paritySpliceTape B j c.tape tOther else paritySpliceTape B j tOther c.tape
      let csp : Cfg M := { state := c.state, head := c.head, tape := tp }
      have hsp_step : csp.step = .inl b0 := by
        dsimp only [csp, tp, Cfg.step]; rw [htape_at_head tOther, hδ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [runCfg]; rw [hsp_step]
      · dsimp only [exactSteps]; rw [hc_step, hsp_step]
      · dsimp only [gridSweepTranscript]; rw [hsp_step]
      · dsimp only [lastActiveEven]; rw [hsp_step]; exact hev
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrun; dsimp only at hrun
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hc_step : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      have hsp_step : ∀ tOther : Int → Fin (M.s + 3),
          ({ state := c.state, head := c.head,
             tape := if ev then paritySpliceTape B j c.tape tOther else paritySpliceTape B j tOther c.tape : Cfg M }).step =
          .inr { state := p, head := d.apply c.head,
                 tape := if ev then paritySpliceTape B j c'.tape tOther else paritySpliceTape B j tOther c'.tape } := by
        intro tOther; dsimp only [Cfg.step]; rw [htape_at_head tOther, hδ]; change Sum.inr _ = Sum.inr _
        congr 1; congr 1; funext i
        cases ev with
        | true =>
          simp only [↓reduceIte, paritySpliceTape, c']
          by_cases hie : isEvenBlock B j i = true
          · simp [hie]
          · have hne : i ≠ c.head := fun heq => hie (by rw [heq]; exact hev)
            simp [hie, hne]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, paritySpliceTape, c']
          by_cases hie : isEvenBlock B j i = true
          · have hne : i ≠ c.head := fun heq => by rw [heq, hev] at hie; nomatch hie
            simp [hie, hne]
          · simp [hie]
      have h_other_unchanged : ∀ i : Int, isEvenBlock B j i ≠ ev → c'.tape i = c.tape i := by
        intro i hi; dsimp only [c']
        exact ite_eq_right (fun heq => hi (by rw [heq]; exact hev))
      have ht_pos : 1 ≤ t := by cases t with | zero => nomatch hrun | succ _ => omega
      by_cases hR : c'.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int)
      · obtain ⟨hb_succ, hx_eq, hev_flip⟩ := (blockIdx_succ_eq hB hj c.head).1 hR.2
        have hc'_head : c'.head = (blockIdx B j c.head + 1) * (B : Int) + (j : Int) + 1 := by omega
        have hc'_ev : isEvenBlock B j c'.head = !ev := by rw [hR.1, hev_flip, hev]
        right
        refine ⟨true, p, gridSweepTranscript B j t c', 1, c', Nat.le_refl 1, by omega,
          ?_, rfl, hc'_head, hc'_ev, h_other_unchanged,
          by simpa [show t + 1 - 1 = t by omega] using hrun,
          by dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show t + 1 - 1 = t by omega],
          by simp [show t + 1 - 1 = t by omega],
          by dsimp only [lastActiveEven]; rw [hc_step]; dsimp only; rw [show t + 1 - 1 = t by omega],
          fun tOther => ?_⟩
        · dsimp only [gridSweepTranscript]; rw [hc_step]; dsimp only; rw [ite_eq_left hR]
        · have hst := hsp_step tOther
          refine ⟨by dsimp only [runSteps]; rw [hst], ?_⟩
          dsimp only [gridSweepTranscript]; rw [hst]; dsimp only
          have hR' : d.apply c.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int) := hR
          rw [ite_eq_left hR']
      · by_cases hL : c'.head = c.head - 1 ∧ Int.emod (c.head - 1) (B : Int) = (j : Int)
        · obtain ⟨hb_succ, hx_eq, hev_flip⟩ := (blockIdx_succ_eq hB hj (c.head - 1)).1 hL.2
          have hsub : c.head - 1 + 1 = c.head := by omega
          rw [hsub] at hb_succ hev_flip
          have hblk_prev : blockIdx B j (c.head - 1) + 1 = blockIdx B j c.head := hb_succ.symm
          have hc'_head : c'.head = blockIdx B j c.head * (B : Int) + (j : Int) := by
            rw [hL.1, hx_eq, hblk_prev]
          have hc'_ev : isEvenBlock B j c'.head = !ev := by
            rw [hL.1]; rw [hev] at hev_flip; cases h1 : isEvenBlock B j (c.head - 1) <;> simp [h1] at hev_flip ⊢ <;> omega
          right
          refine ⟨false, p, gridSweepTranscript B j t c', 1, c', Nat.le_refl 1, by omega,
            ?_, rfl, hc'_head, hc'_ev, h_other_unchanged,
            by simpa [show t + 1 - 1 = t by omega] using hrun,
            by dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show t + 1 - 1 = t by omega],
            by simp [show t + 1 - 1 = t by omega],
            by dsimp only [lastActiveEven]; rw [hc_step]; dsimp only; rw [show t + 1 - 1 = t by omega],
            fun tOther => ?_⟩
          · dsimp only [gridSweepTranscript]; rw [hc_step]; dsimp only; rw [ite_eq_right hR, ite_eq_left hL]
          · have hst := hsp_step tOther
            refine ⟨by dsimp only [runSteps]; rw [hst], ?_⟩
            dsimp only [gridSweepTranscript]; rw [hst]; dsimp only
            have hR' : ¬ (d.apply c.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int)) := hR
            have hL' : d.apply c.head = c.head - 1 ∧ Int.emod (c.head - 1) (B : Int) = (j : Int) := hL
            rw [ite_eq_right hR', ite_eq_left hL']
        · have hsame_blk : blockIdx B j c'.head = blockIdx B j c.head ∧ isEvenBlock B j c'.head = ev := by
            obtain ⟨htri, _⟩ := step_head_cases_local hc_step
            rcases htri with hmL | hmS | hmR
            · have hne : Int.emod (c.head - 1) (B : Int) ≠ (j : Int) := fun he => hL ⟨hmL, he⟩
              obtain ⟨hb, he⟩ := (blockIdx_succ_eq hB hj (c.head - 1)).2 hne
              have hsub : c.head - 1 + 1 = c.head := by omega
              rw [hsub] at hb he
              exact ⟨by rw [hmL]; exact hb.symm, by rw [hmL, ← he, hev]⟩
            · exact ⟨by rw [hmS], by rw [hmS, hev]⟩
            · have hne : Int.emod c.head (B : Int) ≠ (j : Int) := fun he => hR ⟨hmR, he⟩
              obtain ⟨hb, he⟩ := (blockIdx_succ_eq hB hj c.head).2 hne
              exact ⟨by rw [hmR]; exact hb, by rw [hmR, he, hev]⟩
          rcases parity_excursion hB hj ev t c' hsame_blk.2 hrun with
              ⟨htr0, hle0, hsp0⟩ | ⟨isR, q1, tr', k, c1, hk1, hkt, htr1, hq1, hh1, hev1, hoth1, hr1, hex1, htr1', hle1, hsp1⟩
          · left
            refine ⟨by dsimp only [gridSweepTranscript]; rw [hc_step]; dsimp only; rw [ite_eq_right hR, ite_eq_right hL, htr0],
              by dsimp only [lastActiveEven]; rw [hc_step]; exact hle0, fun tOther => ?_⟩
            obtain ⟨sr, se, st, sl⟩ := hsp0 tOther
            have hst := hsp_step tOther
            refine ⟨?_, ?_, ?_, ?_⟩
            · dsimp only [runCfg]; rw [hst]; exact sr
            · dsimp only [exactSteps]; rw [hc_step, hst]; dsimp only [c'] at se ⊢; rw [se]
            · dsimp only [gridSweepTranscript]; rw [hst]; dsimp only
              have hR' : ¬ (d.apply c.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int)) := hR
              have hL' : ¬ (d.apply c.head = c.head - 1 ∧ Int.emod (c.head - 1) (B : Int) = (j : Int)) := hL
              rw [ite_eq_right hR', ite_eq_right hL']; exact st
            · dsimp only [lastActiveEven]; rw [hst]; exact sl
          · right
            refine ⟨isR, q1, tr', k + 1, c1, by omega, by omega,
              by dsimp only [gridSweepTranscript]; rw [hc_step]; dsimp only; rw [ite_eq_right hR, ite_eq_right hL, htr1],
              hq1, by rw [hsame_blk.1] at hh1; exact hh1, hev1,
              fun i hi => (hoth1 i hi).trans (h_other_unchanged i hi),
              by simpa [show t + 1 - (k + 1) = t - k by omega] using hr1,
              by dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show t + 1 - (k + 1) = t - k by omega, hex1]; omega,
              by simpa [show t + 1 - (k + 1) = t - k by omega] using htr1',
              by dsimp only [lastActiveEven]; rw [hc_step]; dsimp only; rw [show t + 1 - (k + 1) = t - k by omega]; exact hle1,
              fun tOther => ?_⟩
            obtain ⟨hrs, htr_k⟩ := hsp1 tOther
            have hst := hsp_step tOther
            refine ⟨by dsimp only [runSteps]; rw [hst]; exact hrs, ?_⟩
            dsimp only [gridSweepTranscript]; rw [hst]; dsimp only
            have hR' : ¬ (d.apply c.head = c.head + 1 ∧ Int.emod c.head (B : Int) = (j : Int)) := hR
            have hL' : ¬ (d.apply c.head = c.head - 1 ∧ Int.emod (c.head - 1) (B : Int) = (j : Int)) := hL
            rw [ite_eq_right hR', ite_eq_right hL']; exact htr_k

private theorem grid_parity_splice_induction {M : Machine} {B j : Nat} (hB : 0 < B) (hj : j < B) :
    ∀ (tr : List (Bool × Fin (M.q + 1))) (ev : Bool)
      (c1 c2 : Cfg M) (t1 t2 : Nat) (out1 out2 : Bool),
      blockIdx B j c1.head = blockIdx B j c2.head →
      isEvenBlock B j c1.head = ev →
      runCfg t1 c1 = .inl out1 → runCfg t2 c2 = .inl out2 →
      gridSweepTranscript B j t1 c1 = tr → gridSweepTranscript B j t2 c2 = tr →
      (let he := lastActiveEven B j t1 c1
       lastActiveEven B j t2 c2 = he ∧
       runCfg (t1 + t2) (paritySpliceCfg B j c1 c2 ev) = .inl (if he then out1 else out2) ∧
       runCfg (t1 + t2) (paritySpliceCfg B j c2 c1 ev) = .inl (if he then out2 else out1) ∧
       exactSteps (t1 + t2) (paritySpliceCfg B j c1 c2 ev) +
         exactSteps (t1 + t2) (paritySpliceCfg B j c2 c1 ev) =
         exactSteps t1 c1 + exactSteps t2 c2)
  | [], ev, c1, c2, t1, t2, out1, out2, hblk, hev1, hr1, hr2, htr1, htr2 => by
    have hev2 : isEvenBlock B j c2.head = ev := by
      dsimp only [isEvenBlock] at hev1 ⊢; rw [← hblk]; exact hev1
    rcases parity_excursion hB hj ev t1 c1 hev1 hr1 with ⟨_, hle1, hsp1⟩ | ⟨_, _, _, _, _, _, _, hbad, _⟩
    · rcases parity_excursion hB hj ev t2 c2 hev2 hr2 with ⟨_, hle2, hsp2⟩ | ⟨_, _, _, _, _, _, _, hbad, _⟩
      · cases ev with
        | true =>
          obtain ⟨sr12, se12, _, _⟩ := hsp1 c2.tape
          obtain ⟨sr21, se21, _, _⟩ := hsp2 c1.tape
          obtain ⟨pr12, pe12, _, _⟩ := grid_halted_pad B j sr12 t2
          obtain ⟨pr21, pe21, _, _⟩ := grid_halted_pad B j sr21 t1
          have heqt : t2 + t1 = t1 + t2 := by omega
          rw [heqt] at pr21 pe21
          dsimp only [paritySpliceCfg]; rw [hle1, hle2]
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simpa only [↓reduceIte] using pr12
          · simpa only [↓reduceIte] using pr21
          · simp only [↓reduceIte] at pe12 se12 pe21 se21 ⊢; rw [pe12, se12, pe21, se21]
        | false =>
          obtain ⟨sr21, se21, _, _⟩ := hsp1 c2.tape
          obtain ⟨sr12, se12, _, _⟩ := hsp2 c1.tape
          obtain ⟨pr12, pe12, _, _⟩ := grid_halted_pad B j sr12 t1
          obtain ⟨pr21, pe21, _, _⟩ := grid_halted_pad B j sr21 t2
          have heqt : t2 + t1 = t1 + t2 := by omega
          rw [heqt] at pr12 pe12
          dsimp only [paritySpliceCfg]; rw [hle1, hle2]
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simpa only [Bool.false_eq_true, ↓reduceIte] using pr12
          · simpa only [Bool.false_eq_true, ↓reduceIte] using pr21
          · simp only [Bool.false_eq_true, ↓reduceIte] at pe12 se12 pe21 se21 ⊢; rw [pe12, se12, pe21, se21]; omega
      · rw [htr2] at hbad; nomatch hbad
    · rw [htr1] at hbad; nomatch hbad
  | (isR, q) :: tr, ev, c1, c2, t1, t2, out1, out2, hblk, hev1, hr1, hr2, htr1, htr2 => by
    have hev2 : isEvenBlock B j c2.head = ev := by
      dsimp only [isEvenBlock] at hev1 ⊢; rw [← hblk]; exact hev1
    rcases parity_excursion hB hj ev t1 c1 hev1 hr1 with
        ⟨hbad, _⟩ | ⟨isR1, q1, tr1', k1, c1', hk1, hkt1, hqtr1, hq1, hh1, hev1', hoth1, hr1', hex1, htr1', hle1', hsp1⟩
    · rw [htr1] at hbad; nomatch hbad
    · rcases parity_excursion hB hj ev t2 c2 hev2 hr2 with
          ⟨hbad, _⟩ | ⟨isR2, q2, tr2', k2, c2', hk2, hkt2, hqtr2, hq2, hh2, hev2', hoth2, hr2', hex2, htr2', hle2', hsp2⟩
      · rw [htr2] at hbad; nomatch hbad
      · rw [htr1] at hqtr1; injection hqtr1 with hpair1 htr_eq1
        injection hpair1 with hr_eq1 hq_eq1; subst hr_eq1; subst hq_eq1; subst htr_eq1
        rw [htr2] at hqtr2; injection hqtr2 with hpair2 htr_eq2
        injection hpair2 with hr_eq2 hq_eq2; subst hr_eq2; subst hq_eq2; subst htr_eq2
        have hh_eq : c1'.head = c2'.head := by rw [hh1, hh2, hblk]
        have hblk' : blockIdx B j c1'.head = blockIdx B j c2'.head := by rw [hh_eq]
        have ih := grid_parity_splice_induction hB hj tr (!ev) c1' c2' (t1 - k1) (t2 - k2) out1 out2
          hblk' hev1' hr1' hr2' htr1' htr2'
        obtain ⟨ih_le, ih_r12, ih_r21, ih_ex⟩ := ih
        cases ev with
        | true =>
          have htape12 : paritySpliceTape B j c1'.tape c2.tape = paritySpliceTape B j c1'.tape c2'.tape := by
            funext i; dsimp only [paritySpliceTape]
            by_cases hi : isEvenBlock B j i = true
            · rw [ite_eq_left hi, ite_eq_left hi]
            · rw [ite_eq_right hi, ite_eq_right hi, hoth2 i hi]
          have htape21 : paritySpliceTape B j c2'.tape c1.tape = paritySpliceTape B j c2'.tape c1'.tape := by
            funext i; dsimp only [paritySpliceTape]
            by_cases hi : isEvenBlock B j i = true
            · rw [ite_eq_left hi, ite_eq_left hi]
            · rw [ite_eq_right hi, ite_eq_right hi, hoth1 i hi]
          obtain ⟨hrs12, _⟩ := hsp1 c2.tape
          obtain ⟨hrs21, _⟩ := hsp2 c1.tape
          have hmid12 : ({ state := q, head := c1'.head, tape := paritySpliceTape B j c1'.tape c2.tape : Cfg M }) =
              paritySpliceCfg B j c1' c2' false := by
            simp only [paritySpliceCfg, Bool.false_eq_true, ↓reduceIte, hq2, hh_eq, htape12]
          have hmid21 : ({ state := q, head := c2'.head, tape := paritySpliceTape B j c2'.tape c1.tape : Cfg M }) =
              paritySpliceCfg B j c2' c1' false := by
            simp only [paritySpliceCfg, Bool.false_eq_true, ↓reduceIte, hq1, ← hh_eq, htape21]
          have hsp_t12 : paritySpliceCfg B j c1 c2 true =
              { state := c1.state, head := c1.head, tape := paritySpliceTape B j c1.tape c2.tape } := rfl
          have hsp_t21 : paritySpliceCfg B j c2 c1 true =
              { state := c2.state, head := c2.head, tape := paritySpliceTape B j c2.tape c1.tape } := rfl
          simp only [↓reduceIte] at hrs12 hrs21
          rw [hmid12, ← hsp_t12] at hrs12
          rw [hmid21, ← hsp_t21] at hrs21
          obtain ⟨cr12, ce12, _, _⟩ := grid_runSteps_chain B j k1 (paritySpliceCfg B j c1 c2 true)
            (paritySpliceCfg B j c1' c2' false) hrs12 ((t1 - k1) + (t2 - k2))
          obtain ⟨cr21, ce21, _, _⟩ := grid_runSteps_chain B j k2 (paritySpliceCfg B j c2 c1 true)
            (paritySpliceCfg B j c2' c1' false) hrs21 ((t1 - k1) + (t2 - k2))
          have hr12_mid := cr12.trans ih_r12
          have hr21_mid := cr21.trans ih_r21
          obtain ⟨pr12, pe12, _, _⟩ := grid_halted_pad B j hr12_mid k2
          obtain ⟨pr21, pe21, _, _⟩ := grid_halted_pad B j hr21_mid k1
          have ht_eq1 : k1 + ((t1 - k1) + (t2 - k2)) + k2 = t1 + t2 := by omega
          have ht_eq2 : k2 + ((t1 - k1) + (t2 - k2)) + k1 = t1 + t2 := by omega
          rw [ht_eq1] at pr12 pe12; rw [ht_eq2] at pr21 pe21
          rw [← hle1', ← hle2']
          refine ⟨ih_le, pr12, pr21, ?_⟩
          simp only [Bool.not_true] at ih_ex
          rw [pe12, ce12, pe21, ce21, hex1, hex2]; omega
        | false =>
          have htape12 : paritySpliceTape B j c1.tape c2'.tape = paritySpliceTape B j c1'.tape c2'.tape := by
            funext i; dsimp only [paritySpliceTape]
            by_cases hi : isEvenBlock B j i = true
            · rw [ite_eq_left hi, ite_eq_left hi, hoth1 i (by rw [hi]; decide)]
            · rw [ite_eq_right hi, ite_eq_right hi]
          have htape21 : paritySpliceTape B j c2.tape c1'.tape = paritySpliceTape B j c2'.tape c1'.tape := by
            funext i; dsimp only [paritySpliceTape]
            by_cases hi : isEvenBlock B j i = true
            · rw [ite_eq_left hi, ite_eq_left hi, hoth2 i (by rw [hi]; decide)]
            · rw [ite_eq_right hi, ite_eq_right hi]
          obtain ⟨hrs21, _⟩ := hsp1 c2.tape
          obtain ⟨hrs12, _⟩ := hsp2 c1.tape
          have hmid12 : ({ state := q, head := c2'.head, tape := paritySpliceTape B j c1.tape c2'.tape : Cfg M }) =
              paritySpliceCfg B j c1' c2' true := by
            simp only [paritySpliceCfg, ↓reduceIte, hq1, ← hh_eq, htape12]
          have hmid21 : ({ state := q, head := c1'.head, tape := paritySpliceTape B j c2.tape c1'.tape : Cfg M }) =
              paritySpliceCfg B j c2' c1' true := by
            simp only [paritySpliceCfg, ↓reduceIte, hq2, hh_eq, htape21]
          have hsp_f12 : paritySpliceCfg B j c1 c2 false =
              { state := c2.state, head := c2.head, tape := paritySpliceTape B j c1.tape c2.tape } := rfl
          have hsp_f21 : paritySpliceCfg B j c2 c1 false =
              { state := c1.state, head := c1.head, tape := paritySpliceTape B j c2.tape c1.tape } := rfl
          simp only [Bool.false_eq_true, ↓reduceIte] at hrs12 hrs21
          rw [hmid12, ← hsp_f12] at hrs12
          rw [hmid21, ← hsp_f21] at hrs21
          obtain ⟨cr12, ce12, _, _⟩ := grid_runSteps_chain B j k2 (paritySpliceCfg B j c1 c2 false)
            (paritySpliceCfg B j c1' c2' true) hrs12 ((t1 - k1) + (t2 - k2))
          obtain ⟨cr21, ce21, _, _⟩ := grid_runSteps_chain B j k1 (paritySpliceCfg B j c2 c1 false)
            (paritySpliceCfg B j c2' c1' true) hrs21 ((t1 - k1) + (t2 - k2))
          have hr12_mid := cr12.trans ih_r12
          have hr21_mid := cr21.trans ih_r21
          obtain ⟨pr12, pe12, _, _⟩ := grid_halted_pad B j hr12_mid k1
          obtain ⟨pr21, pe21, _, _⟩ := grid_halted_pad B j hr21_mid k2
          have ht_eq1 : k2 + ((t1 - k1) + (t2 - k2)) + k1 = t1 + t2 := by omega
          have ht_eq2 : k1 + ((t1 - k1) + (t2 - k2)) + k2 = t1 + t2 := by omega
          rw [ht_eq1] at pr12 pe12; rw [ht_eq2] at pr21 pe21
          rw [← hle1', ← hle2']
          refine ⟨ih_le, pr12, pr21, ?_⟩
          simp only [Bool.not_false] at ih_ex
          rw [pe12, ce12, pe21, ce21, hex1, hex2]; omega

/-- Multi-block checkerboard splicing and exact step-sum conservation: any two halting runs from
configurations in the same width-`B` block with identical periodic grid-sweep transcript halt on
the same block parity, splice cleanly across alternating even/odd blocks within `t1 + t2` steps,
and conserve exact step sum. -/
theorem grid_parity_splice_and_step_conservation {M : Machine} {B j : Nat} (hB : 0 < B) (hj : j < B)
    (c1 c2 : Cfg M) (t1 t2 : Nat) (out1 out2 : Bool)
    (hblk : blockIdx B j c1.head = blockIdx B j c2.head)
    (hr1 : runCfg t1 c1 = .inl out1) (hr2 : runCfg t2 c2 = .inl out2)
    (htr : gridSweepTranscript B j t1 c1 = gridSweepTranscript B j t2 c2) :
    let ev0 := isEvenBlock B j c1.head
    let he := lastActiveEven B j t1 c1
    lastActiveEven B j t2 c2 = he ∧
    runCfg (t1 + t2) (paritySpliceCfg B j c1 c2 ev0) = .inl (if he then out1 else out2) ∧
    runCfg (t1 + t2) (paritySpliceCfg B j c2 c1 ev0) = .inl (if he then out2 else out1) ∧
    exactSteps (t1 + t2) (paritySpliceCfg B j c1 c2 ev0) +
      exactSteps (t1 + t2) (paritySpliceCfg B j c2 c1 ev0) =
      exactSteps t1 c1 + exactSteps t2 c2 :=
  grid_parity_splice_induction hB hj (gridSweepTranscript B j t1 c1) (isEvenBlock B j c1.head)
    c1 c2 t1 t2 out1 out2 hblk rfl hr1 hr2 rfl htr.symm

/-- Offline block-sweep boundary profile: a grid offset `offset : Fin B` paired with the ordered
boundary-crossing transcript `transcript : List (Bool × Fin Q)`. -/
structure SweepProfile (Q B : Nat) where
  offset : Fin B
  transcript : List (Bool × Fin Q)
  deriving DecidableEq

/-- Bit-vector builder from LSB offset `off` for `k` bits. -/
def buildBitsAux : Nat → Nat → (Nat → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, off, bit => (if bit off then 1 else 0) + 2 * buildBitsAux k (off + 1) bit

private theorem buildBitsAux_lt : ∀ (k off : Nat) (bit : Nat → Bool),
    buildBitsAux k off bit < 2 ^ k
  | 0, _, _ => by simp [buildBitsAux]
  | k + 1, off, bit => by
    dsimp only [buildBitsAux]; rw [Nat.pow_succ]
    have ih := buildBitsAux_lt k (off + 1) bit
    cases bit off <;> simp <;> omega

private theorem buildBitsAux_testBit : ∀ (k off i : Nat) (bit : Nat → Bool),
    (buildBitsAux k off bit).testBit i = (if i < k then bit (off + i) else false)
  | 0, _, i, _ => by simp [buildBitsAux]
  | k + 1, off, 0, bit => by
    dsimp only [buildBitsAux]; rw [Nat.testBit_zero, ite_eq_left (Nat.succ_pos k), Nat.add_zero]
    cases bit off <;> simp
  | k + 1, off, i + 1, bit => by
    dsimp only [buildBitsAux]; rw [Nat.testBit_succ]
    have hdiv : ((if bit off then 1 else 0) + 2 * buildBitsAux k (off + 1) bit) / 2 =
        buildBitsAux k (off + 1) bit := by cases bit off <;> simp <;> omega
    rw [hdiv, buildBitsAux_testBit k (off + 1) i bit]
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left (by omega : i + 1 < k + 1),
          show off + 1 + i = off + (i + 1) by omega]
    · rw [ite_eq_right hik, ite_eq_right (by omega : ¬ (i + 1 < k + 1))]

private theorem testBit_eq_true_of_shell {m n : Nat} (hlo : 2 ^ m ≤ n) (hhi : n < 2 ^ (m + 1)) :
    n.testBit m = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : n / 2 ^ m = 1 := by
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have h1 : 1 ≤ n / 2 ^ m := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
    have h2 : n / 2 ^ m < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.pow_succ] at hhi; omega)
    omega
  rw [hdiv]; rfl

private theorem two_pow_le_of_testBit_true {m n : Nat} (h : n.testBit m = true) : 2 ^ m ≤ n := by
  refine Classical.byContradiction fun hlt => ?_
  have hdiv : n / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
  nomatch h

/-- Checkerboard binary digit splice of two `(m + 1)`-bit inputs `n1, n2` in `[2^m, 2^(m+1))`
taking even width-`B` blocks (offset `j`) from `n1` and odd blocks from `n2`. -/
def paritySpliceNat (m B j n1 n2 : Nat) : Nat :=
  buildBitsAux (m + 1) 0 (fun i =>
    if isEvenBlock B j (i : Int) then n1.testBit i else n2.testBit i)

private theorem init_paritySpliceNat_eq (M : Machine) {m B j n1 n2 : Nat}
    (h1lo : 2 ^ m ≤ n1) (h1hi : n1 < 2 ^ (m + 1))
    (h2lo : 2 ^ m ≤ n2) (h2hi : n2 < 2 ^ (m + 1)) :
    2 ^ m ≤ paritySpliceNat m B j n1 n2 ∧
    paritySpliceNat m B j n1 n2 < 2 ^ (m + 1) ∧
    M.init (paritySpliceNat m B j n1 n2) =
      paritySpliceCfg B j (M.init n1) (M.init n2) (isEvenBlock B j 0) := by
  let s := paritySpliceNat m B j n1 n2
  have hs_hi : s < 2 ^ (m + 1) := buildBitsAux_lt (m + 1) 0 _
  have hs_bitm : s.testBit m = true := by
    dsimp only [s, paritySpliceNat]
    rw [buildBitsAux_testBit (m + 1) 0 m, ite_eq_left (Nat.lt_succ_self m), Nat.zero_add]
    have hb1 := testBit_eq_true_of_shell h1lo h1hi
    have hb2 := testBit_eq_true_of_shell h2lo h2hi
    cases isEvenBlock B j (m : Int) <;> simp [hb1, hb2]
  have hs_lo : 2 ^ m ≤ s := two_pow_le_of_testBit_true hs_bitm
  refine ⟨hs_lo, hs_hi, ?_⟩
  have hcfg : paritySpliceCfg B j (M.init n1) (M.init n2) (isEvenBlock B j 0) =
      { state := ⟨0, Nat.succ_pos _⟩, head := 0,
        tape := paritySpliceTape B j (M.init n1).tape (M.init n2).tape } := by
    cases isEvenBlock B j 0 <;> rfl
  rw [hcfg]
  dsimp only [Machine.init]
  congr 1; funext i; dsimp only [paritySpliceTape]
  by_cases hi0 : 0 ≤ i
  · by_cases him : i.toNat ≤ m
    · have hp_le : 2 ^ i.toNat ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) him
      have hcs : 0 ≤ i ∧ 2 ^ i.toNat ≤ s := ⟨hi0, Nat.le_trans hp_le hs_lo⟩
      have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n1 := ⟨hi0, Nat.le_trans hp_le h1lo⟩
      have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n2 := ⟨hi0, Nat.le_trans hp_le h2lo⟩
      have hbit : s.testBit i.toNat =
          if isEvenBlock B j i then n1.testBit i.toNat else n2.testBit i.toNat := by
        dsimp only [s, paritySpliceNat]
        rw [buildBitsAux_testBit (m + 1) 0 i.toNat, ite_eq_left (by omega : i.toNat < m + 1),
            Nat.zero_add, show ((i.toNat : Nat) : Int) = i by omega]
      rw [ite_eq_left hcs, ite_eq_left hc1, ite_eq_left hc2, hbit]
      cases isEvenBlock B j i <;> simp
    · have hp_ge : 2 ^ (m + 1) ≤ 2 ^ i.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have hns : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ s) := fun h => by omega
      have hn1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n1) := fun h => by omega
      have hn2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n2) := fun h => by omega
      rw [ite_eq_right hns, ite_eq_right hn1, ite_eq_right hn2]
      cases isEvenBlock B j i <;> rfl
  · have hns : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ s) := fun h => hi0 h.1
    have hn1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n1) := fun h => hi0 h.1
    have hn2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n2) := fun h => hi0 h.1
    rw [ite_eq_right hns, ite_eq_right hn1, ite_eq_right hn2]
    cases isEvenBlock B j i <;> rfl

/-- All words of exact length `k` over `Bool × Fin Q`. -/
private def allEventWords (Q : Nat) : Nat → List (List (Bool × Fin Q))
  | 0 => [[]]
  | k + 1 =>
    let alpha := (allFin Q).map (false, ·) ++ (allFin Q).map (true, ·)
    prependAll alpha (allEventWords Q k)

private def allEventWordsUpTo (Q : Nat) : Nat → List (List (Bool × Fin Q))
  | 0 => allEventWords Q 0
  | L + 1 => allEventWordsUpTo Q L ++ allEventWords Q (L + 1)

private theorem prependAll_len_local {α : Type} :
    ∀ (as : List α) (ws : List (List α)), (prependAll as ws).length = as.length * ws.length
  | [], _ => by simp [prependAll]
  | _ :: as, ws => by
    simp only [prependAll, List.length_append, List.length_map, prependAll_len_local as ws, List.length]
    rw [Nat.succ_mul]; omega

private theorem mem_prependAll_local {α : Type} {a : α} {w : List α} :
    ∀ {as : List α} {ws : List (List α)}, a ∈ as → w ∈ ws → (a :: w) ∈ prependAll as ws
  | [], _, ha, _ => nomatch ha
  | x :: as, ws, ha, hw => by
    dsimp only [prependAll]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    · exact List.mem_append_right _ (mem_prependAll_local hmem hw)

private theorem allEventWords_spec (Q : Nat) : ∀ k : Nat,
    (allEventWords Q k).length = (2 * Q) ^ k ∧
    ∀ w : List (Bool × Fin Q), w.length = k → w ∈ allEventWords Q k
  | 0 => ⟨rfl, fun w hw => by cases w with | nil => exact List.mem_cons_self | cons _ _ => simp at hw⟩
  | k + 1 => by
    obtain ⟨hlen, hmem⟩ := allEventWords_spec Q k
    refine ⟨?_, ?_⟩
    · dsimp only [allEventWords]
      rw [prependAll_len_local, List.length_append, List.length_map, List.length_map, allFin_len,
          hlen, Nat.pow_succ, Nat.mul_comm]
      have : Q + Q = 2 * Q := by omega
      rw [this]
    · intro w hw
      cases w with
      | nil => simp at hw
      | cons e ws =>
        dsimp only [allEventWords]
        have he_mem : e ∈ (allFin Q).map (false, ·) ++ (allFin Q).map (true, ·) := by
          rcases e with ⟨b, q⟩
          cases b
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨q, mem_allFin_local Q q, rfl⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨q, mem_allFin_local Q q, rfl⟩)
        exact mem_prependAll_local he_mem (hmem ws (by simp at hw; exact hw))

private theorem allEventWordsUpTo_spec (Q : Nat) : ∀ L : Nat,
    (allEventWordsUpTo Q L).length = geomSum (2 * Q) L ∧
    ∀ w : List (Bool × Fin Q), w.length ≤ L → w ∈ allEventWordsUpTo Q L
  | 0 => by
    obtain ⟨hlen, hmem⟩ := allEventWords_spec Q 0
    exact ⟨hlen, fun w hw => hmem w (by omega)⟩
  | L + 1 => by
    obtain ⟨ih_len, ih_mem⟩ := allEventWordsUpTo_spec Q L
    obtain ⟨k_len, k_mem⟩ := allEventWords_spec Q (L + 1)
    refine ⟨by dsimp only [allEventWordsUpTo, geomSum]; rw [List.length_append, ih_len, k_len], ?_⟩
    intro w hw; dsimp only [allEventWordsUpTo]
    by_cases hle : w.length ≤ L
    · exact List.mem_append_left _ (ih_mem w hle)
    · exact List.mem_append_right _ (k_mem w (by omega))

private def allProfilesUpTo (Q B L : Nat) : List (SweepProfile Q B) :=
  (allFin B).flatMap (fun j => (allEventWordsUpTo Q L).map (fun tr => ⟨j, tr⟩))

private theorem flatMap_const_len {α β : Type} (g : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x, x ∈ xs → (g x).length = K) → (xs.flatMap g).length = xs.length * K
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.length_append, List.length]
    rw [h x List.mem_cons_self, flatMap_const_len g K xs (fun y hy => h y (List.mem_cons_of_mem x hy)),
        Nat.succ_mul]
    omega

private theorem allProfilesUpTo_spec (Q B L : Nat) :
    (allProfilesUpTo Q B L).length = B * geomSum (2 * Q) L ∧
    ∀ p : SweepProfile Q B, p.transcript.length ≤ L → p ∈ allProfilesUpTo Q B L := by
  obtain ⟨wlen, wmem⟩ := allEventWordsUpTo_spec Q L
  constructor
  · dsimp only [allProfilesUpTo]
    rw [flatMap_const_len _ (geomSum (2 * Q) L) (allFin B) (fun _ _ => by rw [List.length_map, wlen]),
        allFin_len]
  · intro p hp
    dsimp only [allProfilesUpTo]
    exact List.mem_flatMap.mpr ⟨p.offset, mem_allFin_local B p.offset,
      List.mem_map.mpr ⟨p.transcript, wmem p.transcript hp, by cases p; rfl⟩⟩

/-- Finite cardinality bound for `SweepProfile Q B` of transcript length at most `L`, together with
existence of a `SweepProfile` of length at most `t / B` for every `B > 0` and at most `Nat.sqrt t`
at block width `B = Nat.sqrt t + 1`. -/
theorem sweepProfile_bound_and_sqrt_existence :
    (∀ (Q B L : Nat) (ps : List (SweepProfile Q B)),
      NoDup ps → (∀ p, p ∈ ps → p.transcript.length ≤ L) →
      ps.length ≤ B * geomSum (2 * Q) L) ∧
    (∀ (M : Machine) (n t B : Nat), 0 < B →
      ∃ p : SweepProfile (M.q + 1) B,
        p.transcript = gridSweepTranscript B p.offset.val t (M.init n) ∧
        p.transcript.length ≤ t / B) ∧
    (∀ (M : Machine) (n t : Nat),
      ∃ p : SweepProfile (M.q + 1) (Nat.sqrt t + 1),
        p.transcript = gridSweepTranscript (Nat.sqrt t + 1) p.offset.val t (M.init n) ∧
        p.transcript.length ≤ Nat.sqrt t) := by
  refine ⟨fun Q B L ps hnd hlen => ?_, fun M n t B hB => ?_, fun M n t => ?_⟩
  · obtain ⟨ulen, umem⟩ := allProfilesUpTo_spec Q B L
    have hle := noDup_subset_len_le ps (allProfilesUpTo Q B L) hnd (fun p hp => umem p (hlen p hp))
    rwa [ulen] at hle
  · obtain ⟨j, hj, _, _, _, hdiv⟩ := exists_grid_offset_crossings_le hB t (M.init n)
    refine ⟨⟨⟨j, hj⟩, gridSweepTranscript B j t (M.init n)⟩, rfl, ?_⟩
    rw [gridSweepTranscript_length_eq]; exact hdiv
  · obtain ⟨j, hj, hcr⟩ := exists_sqrt_block_grid_sweeps M n t
    refine ⟨⟨⟨j, hj⟩, gridSweepTranscript (Nat.sqrt t + 1) j t (M.init n)⟩, rfl, ?_⟩
    rw [gridSweepTranscript_length_eq]; exact hcr

private theorem indexOf_lt_of_mem {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {a : α}, a ∈ xs → ∃ idx : Fin xs.length, xs[idx.val] = a
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    by_cases hxa : x = a
    · subst hxa; exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · obtain ⟨⟨i, hi⟩, hget⟩ := indexOf_lt_of_mem hmem
        exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, hget⟩

/-- `(B, <= L)` block-grid factorization of `f` on the dyadic shell `[2^m, 2^(m+1))`: every input
in `[2^m, 2^(m+1))` is classified by a grid offset `j < B`, a transcript index in
`Fin (geomSum (2 * Q) L)`, and its Boolean output `f n`, such that equal classes are closed under
checkerboard block-parity splicing `paritySpliceNat m B j`. -/
def HasBlockGridFactorization (f : Nat → Bool) (m B L Q : Nat) : Prop :=
  ∃ (cls : Nat → Fin B × Fin (geomSum (2 * Q) L) × Bool),
    (∀ n, 2 ^ m ≤ n → n < 2 ^ (m + 1) → (cls n).2.2 = f n) ∧
    (∀ n1 n2, 2 ^ m ≤ n1 → n1 < 2 ^ (m + 1) → 2 ^ m ≤ n2 → n2 < 2 ^ (m + 1) →
      cls n1 = cls n2 →
      f (paritySpliceNat m B (cls n1).1.val n1 n2) = f n1 ∧
      f (paritySpliceNat m B (cls n1).1.val n2 n1) = f n1)

/-- Checkerboard block-parity fooling set inside `[2^m, 2^(m+1))` for block width `B`: no two
distinct elements with the same `f`-value are closed under `paritySpliceNat m B j` for any offset
`j < B`. -/
def IsCheckerboardFoolingSet (f : Nat → Bool) (m B : Nat) (S : List Nat) : Prop :=
  NoDup S ∧
  (∀ n, n ∈ S → 2 ^ m ≤ n ∧ n < 2 ^ (m + 1)) ∧
  (∀ n1 n2, n1 ∈ S → n2 ∈ S → n1 ≠ n2 → f n1 = f n2 →
    ∀ j, j < B →
      f (paritySpliceNat m B j n1 n2) ≠ f n1 ∨
      f (paritySpliceNat m B j n2 n1) ≠ f n1)

/-- Offline block-sweep factorization theorem: every machine `M` computing `f` within time `U` on
`[2^m, 2^(m+1))` induces a `(B, <= U / B)` checkerboard block-grid factorization for every `B > 0`,
and in particular a `(Nat.sqrt U + 1, <= Nat.sqrt U)` factorization. -/
theorem sweep_profile_factorization_of_computes {M : Machine} {f : Nat → Bool} {T : Nat → Nat}
    (hcomp : Computes M f T) (m U : Nat)
    (hU : ∀ n, 2 ^ m ≤ n → n < 2 ^ (m + 1) → T n ≤ U) :
    (∀ B : Nat, 0 < B → HasBlockGridFactorization f m B (U / B) (M.q + 1)) ∧
    HasBlockGridFactorization f m (Nat.sqrt U + 1) (Nat.sqrt U) (M.q + 1) := by
  have hgen : ∀ (B L : Nat), 0 < B →
      (∀ n, 2 ^ m ≤ n → n < 2 ^ (m + 1) →
        ∃ j : Nat, j < B ∧ gridCrossings B j (T n) (M.init n) ≤ L) →
      HasBlockGridFactorization f m B L (M.q + 1) := by
    intro B L hB hex
    let words := allEventWordsUpTo (M.q + 1) L
    have ⟨hwlen, hwmem⟩ := allEventWordsUpTo_spec (M.q + 1) L
    have hzero_len : 0 < geomSum (2 * (M.q + 1)) L := by
      have hpos : ∀ k : Nat, 0 < geomSum (2 * (M.q + 1)) k := by
        intro k; induction k with
        | zero => exact Nat.zero_lt_one
        | succ l ih => dsimp only [geomSum]; omega
      exact hpos L
    let assign : Nat → Fin B × Fin (geomSum (2 * (M.q + 1)) L) × Bool := fun n =>
      if h : 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) then
        let j := Classical.choose (hex n h.1 h.2)
        let hj := (Classical.choose_spec (hex n h.1 h.2)).1
        let hcr := (Classical.choose_spec (hex n h.1 h.2)).2
        let tr := gridSweepTranscript B j (T n) (M.init n)
        have htr_mem : tr ∈ words :=
          hwmem tr (by rw [gridSweepTranscript_length_eq]; exact hcr)
        let idx := Classical.choose (indexOf_lt_of_mem htr_mem)
        (⟨j, hj⟩, ⟨idx.val, by rw [← hwlen]; exact idx.isLt⟩, f n)
      else
        (⟨0, hB⟩, ⟨0, hzero_len⟩, f n)
    refine ⟨assign, fun n h1 h2 => by dsimp only [assign]; rw [dite_eq_left ⟨h1, h2⟩], ?_⟩
    intro n1 n2 h1lo h1hi h2lo h2hi heq
    have ha1 : assign n1 = _ := dite_eq_left ⟨h1lo, h1hi⟩
    have ha2 : assign n2 = _ := dite_eq_left ⟨h2lo, h2hi⟩
    let j1 := Classical.choose (hex n1 h1lo h1hi)
    have hj1 : j1 < B := (Classical.choose_spec (hex n1 h1lo h1hi)).1
    have hcr1 : gridCrossings B j1 (T n1) (M.init n1) ≤ L := (Classical.choose_spec (hex n1 h1lo h1hi)).2
    let j2 := Classical.choose (hex n2 h2lo h2hi)
    have hj2 : j2 < B := (Classical.choose_spec (hex n2 h2lo h2hi)).1
    have hcr2 : gridCrossings B j2 (T n2) (M.init n2) ≤ L := (Classical.choose_spec (hex n2 h2lo h2hi)).2
    have hj_eq : j1 = j2 := by
      have h1 : (assign n1).1.val = j1 := by dsimp only [assign]; rw [dite_eq_left ⟨h1lo, h1hi⟩]
      have h2 : (assign n2).1.val = j2 := by dsimp only [assign]; rw [dite_eq_left ⟨h2lo, h2hi⟩]
      rw [← h1, ← h2, heq]
    have hf_eq : f n1 = f n2 := by
      have h1 : (assign n1).2.2 = f n1 := by dsimp only [assign]; rw [dite_eq_left ⟨h1lo, h1hi⟩]
      have h2 : (assign n2).2.2 = f n2 := by dsimp only [assign]; rw [dite_eq_left ⟨h2lo, h2hi⟩]
      rw [← h1, ← h2, heq]
    have htr1_mem : gridSweepTranscript B j1 (T n1) (M.init n1) ∈ words :=
      hwmem _ (by rw [gridSweepTranscript_length_eq]; exact hcr1)
    have htr2_mem : gridSweepTranscript B j2 (T n2) (M.init n2) ∈ words :=
      hwmem _ (by rw [gridSweepTranscript_length_eq]; exact hcr2)
    let idx1 := Classical.choose (indexOf_lt_of_mem htr1_mem)
    let idx2 := Classical.choose (indexOf_lt_of_mem htr2_mem)
    have hget1 : words[idx1.val] = gridSweepTranscript B j1 (T n1) (M.init n1) :=
      Classical.choose_spec (indexOf_lt_of_mem htr1_mem)
    have hget2 : words[idx2.val] = gridSweepTranscript B j2 (T n2) (M.init n2) :=
      Classical.choose_spec (indexOf_lt_of_mem htr2_mem)
    have hidx_eq : idx1.val = idx2.val := by
      have h1 : (assign n1).2.1.val = idx1.val := by dsimp only [assign]; rw [dite_eq_left ⟨h1lo, h1hi⟩]
      have h2 : (assign n2).2.1.val = idx2.val := by dsimp only [assign]; rw [dite_eq_left ⟨h2lo, h2hi⟩]
      rw [← h1, ← h2, heq]
    have hget_eq : words[idx1.val] = words[idx2.val] := by simp only [hidx_eq]
    have htr_eq : gridSweepTranscript B j1 (T n1) (M.init n1) =
        gridSweepTranscript B j1 (T n2) (M.init n2) := by
      rw [← hget1, hget_eq, hget2, ← hj_eq]
    have hr1 : runCfg (T n1) (M.init n1) = .inl (f n1) := (run_eq_runCfg M n1 (T n1)).symm.trans (hcomp n1)
    have hr2 : runCfg (T n2) (M.init n2) = .inl (f n2) := (run_eq_runCfg M n2 (T n2)).symm.trans (hcomp n2)
    obtain ⟨_, hsp12, hsp21, _⟩ := grid_parity_splice_and_step_conservation hB hj1
      (M.init n1) (M.init n2) (T n1) (T n2) (f n1) (f n2) rfl hr1 hr2 htr_eq
    have hinit12 := (init_paritySpliceNat_eq M (B := B) (j := j1) h1lo h1hi h2lo h2hi).2.2
    have hinit21 := (init_paritySpliceNat_eq M (B := B) (j := j1) h2lo h2hi h1lo h1hi).2.2
    have hhd0 : (M.init n1).head = 0 := rfl
    rw [hhd0, ← hinit12, ← run_eq_runCfg M (paritySpliceNat m B j1 n1 n2), ← hf_eq] at hsp12
    rw [hhd0, ← hinit21, ← run_eq_runCfg M (paritySpliceNat m B j1 n2 n1), ← hf_eq] at hsp21
    have hout : (if lastActiveEven B j1 (T n1) (M.init n1) then f n1 else f n1) = f n1 := by
      cases lastActiveEven B j1 (T n1) (M.init n1) <;> rfl
    rw [hout] at hsp12 hsp21
    have hj_assign : (assign n1).1.val = j1 := by dsimp only [assign]; rw [dite_eq_left ⟨h1lo, h1hi⟩]
    rw [hj_assign]
    exact ⟨run_halted_unique (hcomp _) hsp12, run_halted_unique (hcomp _) hsp21⟩
  refine ⟨fun B hB => hgen B (U / B) hB (fun n h1 h2 => ?_), ?_⟩
  · obtain ⟨j, hj, _, _, _, hdiv⟩ := exists_grid_offset_crossings_le hB (T n) (M.init n)
    exact ⟨j, hj, Nat.le_trans hdiv (Nat.div_le_div_right (hU n h1 h2))⟩
  · refine hgen (Nat.sqrt U + 1) (Nat.sqrt U) (Nat.succ_pos _) (fun n h1 h2 => ?_)
    obtain ⟨j, hj, _, _, hBt, _⟩ := exists_grid_offset_crossings_le (B := Nat.sqrt U + 1)
      (Nat.succ_pos _) (T n) (M.init n)
    have hBU : (Nat.sqrt U + 1) * gridCrossings (Nat.sqrt U + 1) j (T n) (M.init n) ≤ U :=
      Nat.le_trans hBt (hU n h1 h2)
    refine ⟨j, hj, Classical.byContradiction fun hgt => ?_⟩
    have hge : Nat.sqrt U + 1 ≤ gridCrossings (Nat.sqrt U + 1) j (T n) (M.init n) := by omega
    have hsq := Nat.mul_le_mul_left (Nat.sqrt U + 1) hge
    have hlt : U < (Nat.sqrt U + 1) * (Nat.sqrt U + 1) := Nat.lt_succ_sqrt U
    have hle := Nat.le_trans hsq hBU
    omega

/-- Checkerboard sweep-profile fooling bound: any checkerboard fooling set `S` in `[2^m, 2^(m+1))`
for a machine running in time `<= U` on `[2^m, 2^(m+1))` has size at most
`2 * B * geomSum (2 * (M.q + 1)) (U / B)`, and at `B = Nat.sqrt U + 1` at most
`2 * (Nat.sqrt U + 1) * geomSum (2 * (M.q + 1)) (Nat.sqrt U)`. -/
theorem sweep_profile_fooling_bound {M : Machine} {f : Nat → Bool} {T : Nat → Nat}
    (hcomp : Computes M f T) (m U : Nat)
    (hU : ∀ n, 2 ^ m ≤ n → n < 2 ^ (m + 1) → T n ≤ U) :
    (∀ B : Nat, 0 < B → ∀ S : List Nat, IsCheckerboardFoolingSet f m B S →
      S.length ≤ 2 * B * geomSum (2 * (M.q + 1)) (U / B)) ∧
    (∀ S : List Nat, IsCheckerboardFoolingSet f m (Nat.sqrt U + 1) S →
      S.length ≤ 2 * (Nat.sqrt U + 1) * geomSum (2 * (M.q + 1)) (Nat.sqrt U)) := by
  have hcard : ∀ (B L : Nat), HasBlockGridFactorization f m B L (M.q + 1) →
      ∀ S : List Nat, IsCheckerboardFoolingSet f m B S →
      S.length ≤ 2 * B * geomSum (2 * (M.q + 1)) L := by
    intro B L ⟨cls, hcls_out, hcls_sp⟩ S ⟨hnd, hdom, hfool⟩
    let G := geomSum (2 * (M.q + 1)) L
    let code : Nat → Fin (2 * (B * G)) := fun n =>
      let c := cls n
      pairFinLocal (if c.2.2 then ⟨1, by omega⟩ else ⟨0, by omega⟩) (pairFinLocal c.1 c.2.1)
    have hinj : ∀ n1 n2, n1 ∈ S → n2 ∈ S → code n1 = code n2 → n1 = n2 := by
      intro n1 n2 hn1 hn2 heq
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨hb, hp⟩ := pairFinLocal_inj heq
      obtain ⟨hj, hidx⟩ := pairFinLocal_inj hp
      have hbout : (cls n1).2.2 = (cls n2).2.2 := by
        cases h1 : (cls n1).2.2 <;> cases h2 : (cls n2).2.2 <;> simp [h1, h2] at hb <;> rfl
      have hcls_eq : cls n1 = cls n2 := by
        rcases h1 : cls n1 with ⟨j1, i1, b1⟩
        rcases h2 : cls n2 with ⟨j2, i2, b2⟩
        rw [h1, h2] at hj hidx hbout
        dsimp only at hj hidx hbout
        subst hj; subst hidx; subst hbout; rfl
      obtain ⟨h1lo, h1hi⟩ := hdom n1 hn1
      obtain ⟨h2lo, h2hi⟩ := hdom n2 hn2
      have hfeq : f n1 = f n2 := by rw [← hcls_out n1 h1lo h1hi, ← hcls_out n2 h2lo h2hi, hcls_eq]
      obtain ⟨hs12, hs21⟩ := hcls_sp n1 n2 h1lo h1hi h2lo h2hi hcls_eq
      rcases hfool n1 n2 hn1 hn2 hne hfeq (cls n1).1.val (cls n1).1.isLt with hbad1 | hbad2
      · exact hbad1 hs12
      · exact hbad2 hs21
    have hnd_code : NoDup (S.map code) := noDup_map_inj code hnd hinj
    have hle := noDup_subset_len_le (S.map code) (allFin (2 * (B * G))) hnd_code
      (fun x _ => mem_allFin_local _ x)
    rw [List.length_map, allFin_len] at hle
    have hassoc : 2 * (B * G) = 2 * B * G := (Nat.mul_assoc 2 B G).symm
    rw [hassoc] at hle; exact hle
  obtain ⟨hgen, hsqrt⟩ := sweep_profile_factorization_of_computes hcomp m U hU
  exact ⟨fun B hB S hS => hcard B (U / B) (hgen B hB) S hS,
         fun S hS => hcard (Nat.sqrt U + 1) (Nat.sqrt U) hsqrt S hS⟩

private theorem geomSum_ge_succ {R : Nat} (hR : 1 ≤ R) : ∀ L : Nat, L + 1 ≤ geomSum R L
  | 0 => Nat.le_refl 1
  | L + 1 => by
    have ih := geomSum_ge_succ hR L
    have hpow : 1 ≤ R ^ (L + 1) := by
      have := Nat.pow_le_pow_left hR (L + 1)
      simpa using this
    dsimp only [geomSum]
    omega

/-- Function-general sweep-profile capacity overflow on every dyadic shell `[2^m, 2^(m+1))`: for
every linear factor `C >= 1`, state count `Q >= 1`, shell index `m`, and block width `B > 0`, the
number of `(offset, transcript)` slots available under linear time `C * 2^(m+1)` strictly exceeds
the shell size `2^m`, both without and with the output-bit factor of `2`. -/
theorem sweep_profile_capacity_exceeds_shell {C Q m B : Nat}
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hB : 0 < B) :
    2 ^ m < B * geomSum (2 * Q) ((C * 2 ^ (m + 1)) / B) ∧
    2 ^ m < 2 * B * geomSum (2 * Q) ((C * 2 ^ (m + 1)) / B) := by
  let U := C * 2 ^ (m + 1)
  have h2m_lt_U : 2 ^ m < U := by
    have h1 : 2 ^ m < 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos m; omega
    have h2 : 2 ^ (m + 1) ≤ U := by
      dsimp only [U]
      have := Nat.mul_le_mul_right (2 ^ (m + 1)) hC
      simpa using this
    omega
  have hU_lt : U < B * (U / B + 1) := by
    have hdm := Nat.div_add_mod U B
    have hmod := Nat.mod_lt U hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hge : U / B + 1 ≤ geomSum (2 * Q) (U / B) := geomSum_ge_succ (by omega) (U / B)
  have hBge : B * (U / B + 1) ≤ B * geomSum (2 * Q) (U / B) := Nat.mul_le_mul_left B hge
  have h1 : 2 ^ m < B * geomSum (2 * Q) (U / B) := Nat.lt_of_lt_of_le (Nat.lt_trans h2m_lt_U hU_lt) hBge
  dsimp only [U] at h1
  refine ⟨h1, ?_⟩
  rw [Nat.mul_assoc]
  omega

private theorem buildBitsAux_congr :
    ∀ (k off : Nat) (b1 b2 : Nat → Bool),
      (∀ i, off ≤ i → i < off + k → b1 i = b2 i) →
      buildBitsAux k off b1 = buildBitsAux k off b2
  | 0, _, _, _, _ => rfl
  | k + 1, off, b1, b2, h => by
    dsimp only [buildBitsAux]
    rw [h off (Nat.le_refl off) (by omega),
        buildBitsAux_congr k (off + 1) b1 b2 (fun i hi1 hi2 => h i (by omega) (by omega))]

private theorem buildBitsAux_testBit_div :
    ∀ (k off n : Nat), n / 2 ^ off < 2 ^ k →
      buildBitsAux k off (fun i => n.testBit i) = n / 2 ^ off
  | 0, off, n, hlt => by
    dsimp only [buildBitsAux]
    rw [Nat.pow_zero] at hlt
    exact (Nat.lt_one_iff.mp hlt).symm
  | k + 1, off, n, hlt => by
    dsimp only [buildBitsAux]
    have hdiv_eq : n / 2 ^ (off + 1) = (n / 2 ^ off) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hlt' : n / 2 ^ (off + 1) < 2 ^ k := by
      rw [hdiv_eq]
      rw [Nat.pow_succ] at hlt
      omega
    rw [buildBitsAux_testBit_div k (off + 1) n hlt', hdiv_eq]
    have htb : (if n.testBit off then 1 else 0) = (n / 2 ^ off) % 2 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      cases hmod : (n / 2 ^ off) % 2 with
      | zero => rfl
      | succ r =>
        have hr : (n / 2 ^ off) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hr0 : r = 0 := by omega
        subst hr0; rfl
    rw [htb]
    have hdm := Nat.div_add_mod (n / 2 ^ off) 2
    omega

private theorem paritySpliceNat_self {m B j n : Nat} (hhi : n < 2 ^ (m + 1)) :
    paritySpliceNat m B j n n = n := by
  dsimp only [paritySpliceNat]
  have hcongr : buildBitsAux (m + 1) 0 (fun i => if isEvenBlock B j (i : Int) then n.testBit i else n.testBit i) =
      buildBitsAux (m + 1) 0 (fun i => n.testBit i) :=
    buildBitsAux_congr (m + 1) 0 _ _ (fun i _ _ => by cases isEvenBlock B j (i : Int) <;> rfl)
  rw [hcongr]
  have hdiv : n / 2 ^ 0 < 2 ^ (m + 1) := by simpa using hhi
  have hres := buildBitsAux_testBit_div (m + 1) 0 n hdiv
  simpa using hres

private theorem hasBlockGridFactorization_of_capacity_gt
    (f : Nat → Bool) {Q m B L : Nat}
    (hQ : 1 ≤ Q) (hB : 0 < B) (hcap : 2 ^ m < B * geomSum (2 * Q) L) :
    HasBlockGridFactorization f m B L Q := by
  let G := geomSum (2 * Q) L
  have hGpos : 0 < G := Nat.lt_of_lt_of_le (Nat.succ_pos L) (geomSum_ge_succ (R := 2 * Q) (by omega) L)
  let cls : Nat → Fin B × Fin G × Bool := fun n =>
    if h : 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) then
      let k := n - 2 ^ m
      have hk_lt : k < B * G := by
        have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
        dsimp only [k, G] at *; omega
      have hdiv_lt : k / B < G := (Nat.div_lt_iff_lt_mul hB).mpr (by rw [Nat.mul_comm]; exact hk_lt)
      (⟨k % B, Nat.mod_lt k hB⟩, ⟨k / B, hdiv_lt⟩, f n)
    else
      (⟨0, hB⟩, ⟨0, hGpos⟩, f n)
  refine ⟨cls, fun n hlo hhi => by dsimp only [cls]; rw [dite_eq_left ⟨hlo, hhi⟩], ?_⟩
  intro n1 n2 h1lo h1hi h2lo h2hi heq
  have hmod : (n1 - 2 ^ m) % B = (n2 - 2 ^ m) % B := by
    have h1 : (cls n1).1.val = (n1 - 2 ^ m) % B := by dsimp only [cls]; rw [dite_eq_left ⟨h1lo, h1hi⟩]
    have h2 : (cls n2).1.val = (n2 - 2 ^ m) % B := by dsimp only [cls]; rw [dite_eq_left ⟨h2lo, h2hi⟩]
    rw [← h1, ← h2, heq]
  have hdiv : (n1 - 2 ^ m) / B = (n2 - 2 ^ m) / B := by
    have h1 : (cls n1).2.1.val = (n1 - 2 ^ m) / B := by dsimp only [cls]; rw [dite_eq_left ⟨h1lo, h1hi⟩]
    have h2 : (cls n2).2.1.val = (n2 - 2 ^ m) / B := by dsimp only [cls]; rw [dite_eq_left ⟨h2lo, h2hi⟩]
    rw [← h1, ← h2, heq]
  have hn_eq : n1 = n2 := by
    have hsub : n1 - 2 ^ m = n2 - 2 ^ m := by
      rw [← Nat.div_add_mod (n1 - 2 ^ m) B, ← Nat.div_add_mod (n2 - 2 ^ m) B, hdiv, hmod]
    omega
  subst hn_eq
  rw [paritySpliceNat_self h1hi]
  exact ⟨rfl, rfl⟩

/-- Function-general linear-time block-grid factorization: holds for every function
`f : Nat -> Bool`, linear factor `C >= 1`, state count `Q >= 1`, shell index `m`, and block width
`B > 0`, giving `HasBlockGridFactorization f m B ((C * 2^(m+1)) / B) Q` via an injective
assignment of inputs to distinct `(offset, transcript)` slots. -/
theorem all_functions_have_linear_time_block_grid_factorization
    (f : Nat → Bool) {C Q m B : Nat}
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hB : 0 < B) :
    HasBlockGridFactorization f m B ((C * 2 ^ (m + 1)) / B) Q :=
  hasBlockGridFactorization_of_capacity_gt f hQ hB (sweep_profile_capacity_exceeds_shell hC hQ hB).1

private theorem geomSum_mono (R : Nat) :
    ∀ {L1 L2 : Nat}, L1 ≤ L2 → geomSum R L1 ≤ geomSum R L2 := by
  intro L1 L2 hle
  induction L2 with
  | zero =>
    have h0 : L1 = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ k ih =>
    by_cases hk : L1 ≤ k
    · have h1 := ih hk
      dsimp only [geomSum]; omega
    · have heq : L1 = k + 1 := by omega
      subst heq; exact Nat.le_refl _

private theorem div_succ_sqrt_le_sqrt (U : Nat) : U / (Nat.sqrt U + 1) ≤ Nat.sqrt U := by
  let B := Nat.sqrt U + 1
  refine Classical.byContradiction fun hgt => ?_
  have hge : B ≤ U / B := by dsimp only [B]; omega
  have hmul : B * B ≤ B * (U / B) := Nat.mul_le_mul_left B hge
  have hle : B * (U / B) ≤ U := Nat.mul_div_le U B
  have hlt : U < B * B := Nat.lt_succ_sqrt U
  omega

/-- Balanced `(Nat.sqrt U + 1, Nat.sqrt U)` linear-time block-grid factorization matching
the second conjunct of `sweep_profile_factorization_of_computes` at `U = C * 2 ^ (m + 1)`;
holds for every function `f : Nat -> Bool`. -/
theorem all_functions_have_sqrt_block_grid_factorization
    (f : Nat → Bool) {C Q m : Nat}
    (hC : 1 ≤ C) (hQ : 1 ≤ Q) :
    HasBlockGridFactorization f m (Nat.sqrt (C * 2 ^ (m + 1)) + 1)
      (Nat.sqrt (C * 2 ^ (m + 1))) Q := by
  let U := C * 2 ^ (m + 1)
  let B := Nat.sqrt U + 1
  have hB : 0 < B := Nat.succ_pos _
  have hcap0 : 2 ^ m < B * geomSum (2 * Q) (U / B) :=
    (sweep_profile_capacity_exceeds_shell (B := B) hC hQ hB).1
  have hmono : geomSum (2 * Q) (U / B) ≤ geomSum (2 * Q) (Nat.sqrt U) :=
    geomSum_mono (2 * Q) (div_succ_sqrt_le_sqrt U)
  exact hasBlockGridFactorization_of_capacity_gt f hQ hB
    (Nat.lt_of_lt_of_le hcap0 (Nat.mul_le_mul_left B hmono))

/-- Instantiation of `not_hasWindowFoolingObstruction` and the linear-time
`HasBlockGridFactorization` inequalities at `f = Rule30Prize.center` under the step budget
`U = C * 2 ^ (m + 1)`; this is the `f = Rule30Prize.center` specialization of the preceding
function-general theorems and uses no property of Rule 30. -/
theorem center_linear_time_barriers {C Q m : Nat} (hC : 1 ≤ C) (hQ : 1 ≤ Q) :
    ¬ HasWindowFoolingObstruction Rule30Prize.center ∧
    ((∀ B : Nat, 0 < B →
        HasBlockGridFactorization Rule30Prize.center m B ((C * 2 ^ (m + 1)) / B) Q) ∧
      HasBlockGridFactorization Rule30Prize.center m
        (Nat.sqrt (C * 2 ^ (m + 1)) + 1) (Nat.sqrt (C * 2 ^ (m + 1))) Q) :=
  ⟨not_hasWindowFoolingObstruction Rule30Prize.center,
    ⟨fun _ hB => all_functions_have_linear_time_block_grid_factorization Rule30Prize.center hC hQ hB,
      all_functions_have_sqrt_block_grid_factorization Rule30Prize.center hC hQ⟩⟩

end Ruliology.CellularAutomata.Rule30Problem3CrossingDiagrams
