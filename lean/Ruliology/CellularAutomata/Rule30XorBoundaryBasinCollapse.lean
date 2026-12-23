module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30EtherThreeSkeleton
public import Ruliology.CellularAutomata.Rule30PeriodFourSkeleton
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
public import Ruliology.CellularAutomata.Rule30PeriodThreeBlockObservables
public import Ruliology.CellularAutomata.Rule30XorBoundaryLeftHalf
public import Ruliology.CellularAutomata.Rule30XorBoundaryDefectSlabs

/-!
# XOR-Boundary Unbranched Pair-Graph Basin Collapse, Slab Contraction at Eastern White Cells, and Coupled Eastern-Gate Relays

1. Finite-Graph Iterative Bi-Peeling Trap and Forward-Unbranched Core Periodicity (`∀ M, ∀ V₀, ∀ E`):
   - `biPeel`, `ForwardUnbranched`, `bipeel_subset_zero`, `bipeel_step_subset`, `bipeel_antitone`:
     monotone two-sided vertex pruning `V_{t+1} = {v ∈ V_t | (∃ u ∈ V_t, E u v) ∧ (∃ w ∈ V_t, E v w)}`.
   - `bipeel_mem_of_infinite_path`: every infinite directed path `π : Nat → Nat` in `(V₀, E)` remains
     inside `V_t` from index `t` onward (`∀ t m, t ≤ m → biPeel V₀ E t (π m)`).
   - `unbranched_bipeel_deterministic_tail`, `finite_bounded_repetition`,
     `eventuallyPeriodic_of_unbranched_bipeel`: whenever `V_{t_peel}` is forward-unbranched on a
     vertex set bounded by `M`, every infinite path in `(V₀, E)` is eventually periodic with
     transient `T < t_peel + M` and period `1 ≤ P ≤ M`.
   - `pairEncode`, `biPeelBool`, `biPeelBool_iff`, `forwardUnbranched_of_bool_check`: decidable
     Boolean reflection for finite off-diagonal pair graphs.

2. All-Column `FinSupp` Basin Collapse Across Off-Diagonal Pair-Graph Cycles (`∀ P, ∀ J, ∀ d`):
   - `BlockPairSystem`, `diagonal_invariant_all_col_agreement`: under zero forward splits, diagonal
     entry at block `m₁` forces all-time state agreement and, via `slab_two_sided_uniqueness`,
     all-column agreement `∀ k ≥ 1`.
   - `off_diagonal_dichotomy_of_unbranched_core`: any two admissible histories agreeing on
     `(c_d, c_{d+1})` either merge across all columns `k ≥ 1` or both emit eventually periodic
     depth-`1` columns.
   - `finSupp_all_col_agreement_of_unbranched_core`, `finSupp_equal_outer_edge_of_all_col_agreement`,
     `finSupp_equal_outer_edge_of_unbranched_core`: for any eventually periodic XOR input `J`,
     non-empty `FinSupp` on `L₁` eliminates every off-diagonal cycle and forces eventual all-column
     agreement with any admissible `L₂` (and equal outer support edge `m₁ = m₂` when `L₂` is also
     non-empty `FinSupp`).

3. Clearing at an Eastern White Cell, Defect-Slab Contraction, and Period-4 Constant-Column Laws (`∀ J, ∀ r, ∀ k`):
   - `local_defect_requires_eastern_black`, `defect_clears_at_eastern_white`,
     `slab_one_clears_at_eastern_white`, `slab_contracts_at_eastern_white`,
     `slab_permanent_clear_of_eastern_white_gap`, `slab_eastern_white_gap_bound`,
     `two_eastern_whites_shift_black_bound`: eastern white cells `c_{r+1}(t) = false` clear `δ_r(t)`,
     contract active `[1..r]` defect slabs into `[1..r - 1]`, tighten the depth-`1` extinction
     window from `r` to `r - 1` ticks (`max_ws_gap(r) ≤ r - 2`), and shift the eastern black-cell requirement one column westward under two consecutive white ticks.
   - `finSupp_srow_col_infinitely_often_white_and_black`, `finSupp_slab_contracts_infinitely_often`:
     under any eventually periodic `J`, every column `k ≥ 1` of any non-empty `FinSupp` start hits
     both `false` and `true` infinitely often, forcing infinitely many slab contractions.
   - `bare_0001_alternating_wall_ge_2`, `skeleton_0001_no11_no_eventually_const_col`,
     `silent_defect_0001_no11_clears_infinitely_often`, `bare_0111_alternating_wall_ge_3`:
     complete Period-4 constant-column classification on `0001^∞` (with and without `no11`) and `0111^∞`.

4. Coupled Eastern-Gate Relays and Sparse Single-Phase Laws Beyond Two-Column Jen (`∀ T, ∀ m`):
   - `srow_periodic_shift_slab_disagreement`: finitary `[1..r]` slab subword-separation bound for
     `P`-periodic `J` and outer support edge `M ≥ 1`.
   - `eastern_col2_relay_001`, `eastern_col2_relay_011`, `center_period_three_eastern_col2_phase_aperiodic`:
     under any Period-3 center column, a single `1`-in-`3` phase subsequence of non-adjacent eastern
     column `+2` is relayed across a forced white gate at column `+1` and cannot be eventually periodic.
   - `eastern_col2_relay_and_gate_0011`, `eastern_col2_col3_relay_0001`: sparse single-phase
     non-periodicity and gate constraints at eastern column `+2` under `0011^∞` and out to eastern
     columns `+2` and `+3` under `0001^∞`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30XorBoundaryBasinCollapse

open Rule30Jen (cell rule EventuallyPeriodic common_period periodic_mul cell_left
  cell_eq_false_of_lt cell_left_edge)
open Rule30Prize (center center_not_eventually_period_one)
open Rule30ZeroBoundary (FinSupp leftRow leftRow_fin)
open Rule30StripCertificates (allBelow allBelow_spec)
open Rule30Ether (wordAt w0001 w0011 w0111)
open Rule30EtherThree (fits3 wordAt3 w001 w011 wordAt3_001 wordAt3_011 effWord3
  normalize_period_three skeleton_001 skeleton_011 col_m1_001_skeleton
  col_m1_eq_not_p1_all_phases_011)
open Rule30PeriodFourSkeleton (effWord wordAt_effWord fits colPattern fits_0001 fits_0011
  wordAt_0001 wordAt_0011 wordAt_0111 skeleton_0011_explicit skeleton_0001_explicit
  no11_col_neg1_0001)
open Rule30PeriodThreeDecoderCollisions (pk pk_bit)
open Rule30PeriodThreeBlockObservables (pk_lt_pow2)
open Rule30XorBoundaryLeftHalf (srow srow_wall srow_zero_of_pos srow_succ_one
  srow_succ_ge_two srow_congr srow_shift cell_eq_srow_center srow_inv_two srow_inv_ge_two
  srecon shistory_eq_srecon slam srealization
  srow_edge srow_col_not_eventually_periodic srow_col_not_eventually_periodic_of_finSupp
  xorSilentDefect xor_agree_deeper_of_adjacent_agree
  srow_pinned_true_descends_ge_7 J0111 stream0111)
open Rule30XorBoundaryDefectSlabs (xor_eq_false_iff_eq J0001 stream0001 slabZero IsSlabFront
  slab_extinction_persists slab_front_exists_unique slab_zero_of_depth_one_clear_window
  slab_two_sided_uniqueness)

/-- Translation invariance of `EventuallyPeriodic`. -/
theorem eventuallyPeriodic_shift_iff {f : Nat → Bool} (k : Nat) :
    EventuallyPeriodic (fun n => f (n + k)) ↔ EventuallyPeriodic f := by
  constructor
  · rintro ⟨T, P, hP, h⟩
    refine ⟨T + k, P, hP, fun t ht => ?_⟩
    have e := h (t - k) (by omega)
    dsimp only at e
    rwa [show (t - k) + P + k = t + P by omega, show (t - k) + k = t by omega] at e
  · rintro ⟨T, P, hP, h⟩
    refine ⟨T, P, hP, fun n hn => ?_⟩
    dsimp only
    rw [show n + P + k = (n + k) + P by omega]
    exact h (n + k) (by omega)

/-- Negation invariance of `EventuallyPeriodic`. -/
theorem eventuallyPeriodic_not_iff {f : Nat → Bool} :
    EventuallyPeriodic (fun n => !f n) ↔ EventuallyPeriodic f := by
  constructor
  · rintro ⟨T, P, hP, h⟩
    refine ⟨T, P, hP, fun n hn => ?_⟩
    have e := h n hn
    dsimp only at e
    revert e; cases f (n + P) <;> cases f n <;> decide
  · rintro ⟨T, P, hP, h⟩
    refine ⟨T, P, hP, fun n hn => ?_⟩
    dsimp only
    rw [h n hn]


/-! ### Section 1: Finite-Graph Iterative Bi-Peeling and Forward-Unbranched Core Periodicity -/

/-- Iterative two-sided vertex pruning of a directed graph `(V₀, E)`. -/
def biPeel (V₀ : Nat → Prop) (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | 0, v => V₀ v
  | t + 1, v =>
      biPeel V₀ E t v ∧
      (∃ u : Nat, biPeel V₀ E t u ∧ E u v) ∧
      (∃ w : Nat, biPeel V₀ E t w ∧ E v w)

/-- Every vertex in `V` has at most one out-neighbor in `V`. -/
def ForwardUnbranched (V : Nat → Prop) (E : Nat → Nat → Prop) : Prop :=
  ∀ v w₁ w₂ : Nat, V v → V w₁ → V w₂ → E v w₁ → E v w₂ → w₁ = w₂

/-- Every bi-peeled round `V_t` is a subset of `V_{t - 1}`. -/
theorem bipeel_step_subset {V₀ : Nat → Prop} {E : Nat → Nat → Prop} {t v : Nat}
    (h : biPeel V₀ E (t + 1) v) : biPeel V₀ E t v :=
  h.1

/-- Every bi-peeled round `V_t` is contained in the initial vertex set `V₀`. -/
theorem bipeel_subset_zero {V₀ : Nat → Prop} {E : Nat → Nat → Prop} :
    ∀ {t v : Nat}, biPeel V₀ E t v → V₀ v
  | 0, _, h => h
  | _ + 1, _, h => bipeel_subset_zero h.1

/-- Monotonicity of iterative bi-peeling (`t₁ ≤ t₂ → V_{t₂} ⊆ V_{t₁}`). -/
theorem bipeel_antitone {V₀ : Nat → Prop} {E : Nat → Nat → Prop} :
    ∀ {t₁ t₂ v : Nat}, t₁ ≤ t₂ → biPeel V₀ E t₂ v → biPeel V₀ E t₁ v
  | t₁, 0, _, hle, hv => by
    have : t₁ = 0 := by omega
    subst this; exact hv
  | t₁, t₂ + 1, v, hle, hv => by
    by_cases he : t₁ = t₂ + 1
    · subst he; exact hv
    · exact bipeel_antitone (by omega) hv.1

/-- Every infinite directed path `π` in `(V₀, E)` lies inside `biPeel V₀ E t` for all indices `m ≥ t`. -/
theorem bipeel_mem_of_infinite_path (V₀ : Nat → Prop) (E : Nat → Nat → Prop) (π : Nat → Nat)
    (hV : ∀ m : Nat, V₀ (π m)) (hE : ∀ m : Nat, E (π m) (π (m + 1))) :
    ∀ t m : Nat, t ≤ m → biPeel V₀ E t (π m)
  | 0, m, _ => hV m
  | t + 1, m, htm => by
    have hm1 : (m - 1) + 1 = m := by omega
    refine ⟨bipeel_mem_of_infinite_path V₀ E π hV hE t m (by omega),
      ⟨π (m - 1), bipeel_mem_of_infinite_path V₀ E π hV hE t (m - 1) (by omega), ?_⟩,
      ⟨π (m + 1), bipeel_mem_of_infinite_path V₀ E π hV hE t (m + 1) (by omega), hE m⟩⟩
    simpa [hm1] using hE (m - 1)

/-- Once `biPeel V₀ E t_peel` is forward-unbranched, the tail of any infinite path from index
`t_peel` onward evolves deterministically from its current vertex. -/
theorem unbranched_bipeel_deterministic_tail {V₀ : Nat → Prop} {E : Nat → Nat → Prop}
    {t_peel : Nat} (hunbr : ForwardUnbranched (biPeel V₀ E t_peel) E)
    {π : Nat → Nat} (hV : ∀ m : Nat, V₀ (π m)) (hE : ∀ m : Nat, E (π m) (π (m + 1)))
    {m₁ m₂ : Nat} (hm₁ : t_peel ≤ m₁) (hm₂ : t_peel ≤ m₂) (heq : π m₁ = π m₂) :
    ∀ k : Nat, π (m₁ + k) = π (m₂ + k)
  | 0 => by simpa using heq
  | k + 1 => by
    have ih := unbranched_bipeel_deterministic_tail hunbr hV hE hm₁ hm₂ heq k
    have hv : biPeel V₀ E t_peel (π (m₁ + k)) :=
      bipeel_mem_of_infinite_path V₀ E π hV hE t_peel (m₁ + k) (by omega)
    have hw₁ : biPeel V₀ E t_peel (π (m₁ + k + 1)) :=
      bipeel_mem_of_infinite_path V₀ E π hV hE t_peel (m₁ + k + 1) (by omega)
    have hw₂ : biPeel V₀ E t_peel (π (m₂ + k + 1)) :=
      bipeel_mem_of_infinite_path V₀ E π hV hE t_peel (m₂ + k + 1) (by omega)
    have he₂ : E (π (m₁ + k)) (π (m₂ + k + 1)) := by
      rw [ih]; exact hE (m₂ + k)
    simpa [Nat.add_assoc] using hunbr (π (m₁ + k)) (π (m₁ + k + 1)) (π (m₂ + k + 1))
      hv hw₁ hw₂ (hE (m₁ + k)) he₂

/-- Elementary bounded-range repetition principle (`∀ M : Nat`, polynomial proof term). -/
theorem finite_bounded_repetition :
    ∀ (M : Nat) (f : Nat → Nat),
      (∀ i : Nat, i ≤ M → f i < M) →
      ∃ i j : Nat, i < j ∧ j ≤ M ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | M + 1, f, hf => by
    by_cases hlast : ∃ i : Nat, i < M + 1 ∧ f i = f (M + 1)
    · obtain ⟨i, hi, heq⟩ := hlast
      exact ⟨i, M + 1, hi, Nat.le_refl _, heq⟩
    · have hne : ∀ i : Nat, i ≤ M → f i ≠ f (M + 1) :=
        fun i hi he => hlast ⟨i, by omega, he⟩
      let g : Nat → Nat := fun i => if f i < f (M + 1) then f i else f i - 1
      have hg_lt : ∀ i : Nat, i ≤ M → g i < M := by
        intro i hi
        have hfi := hf i (by omega)
        have hfm := hf (M + 1) (Nat.le_refl _)
        have hni := hne i hi
        dsimp [g]
        split <;> omega
      obtain ⟨i, j, hij, hjM, hgeq⟩ := finite_bounded_repetition M g hg_lt
      refine ⟨i, j, hij, by omega, ?_⟩
      have hni := hne i (by omega)
      have hnj := hne j hjM
      dsimp [g] at hgeq
      by_cases hlt_i : f i < f (M + 1) <;> by_cases hlt_j : f j < f (M + 1) <;>
        simp only [hlt_i, hlt_j, ↓reduceIte] at hgeq <;> omega

/-- If `V₀` is bounded by `M` and `biPeel V₀ E t_peel` is forward-unbranched, then every infinite
path `π` in `(V₀, E)` is eventually periodic with transient `< t_peel + M` and period `1 ≤ P ≤ M`. -/
theorem eventuallyPeriodic_of_unbranched_bipeel {M t_peel : Nat}
    {V₀ : Nat → Prop} {E : Nat → Nat → Prop}
    (hbound : ∀ v : Nat, V₀ v → v < M)
    (hunbr : ForwardUnbranched (biPeel V₀ E t_peel) E)
    (π : Nat → Nat) (hV : ∀ m : Nat, V₀ (π m)) (hE : ∀ m : Nat, E (π m) (π (m + 1))) :
    ∃ T P : Nat, t_peel ≤ T ∧ T < t_peel + M ∧ 1 ≤ P ∧ P ≤ M ∧
      ∀ m : Nat, T ≤ m → π (m + P) = π m := by
  obtain ⟨i, j, hij, hjM, heq⟩ := finite_bounded_repetition M (fun k => π (t_peel + k))
    (fun k _ => hbound _ (hV (t_peel + k)))
  have hMpos : 1 ≤ M := by
    have := hbound _ (hV 0); omega
  let T := t_peel + i
  let P := j - i
  refine ⟨T, P, by dsimp [T]; omega, by dsimp [T]; omega, by dsimp [P]; omega, by dsimp [P]; omega,
    fun m hm => ?_⟩
  have htail := unbranched_bipeel_deterministic_tail hunbr hV hE
    (m₁ := T + P) (m₂ := T) (by dsimp [T, P]; omega) (by dsimp [T]; omega)
    (by dsimp [T, P]; rw [show t_peel + i + (j - i) = t_peel + j by omega]; exact heq.symm)
    (m - T)
  simpa [show T + P + (m - T) = m + P by omega, show T + (m - T) = m by omega] using htail

/-- Ordered pair encoding `x * N + y` into `[0, N * N)`. -/
def pairEncode (N x y : Nat) : Nat := x * N + y

theorem pairEncode_lt {N x y : Nat} (hx : x < N) (hy : y < N) :
    pairEncode N x y < N * N := by
  unfold pairEncode
  have h1 : (x + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem pairEncode_inj {N x₁ y₁ x₂ y₂ : Nat} (hy₁ : y₁ < N) (hy₂ : y₂ < N)
    (heq : pairEncode N x₁ y₁ = pairEncode N x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  unfold pairEncode at heq
  have hN : 0 < N := by omega
  have hmod : (x₁ * N + y₁) % N = (x₂ * N + y₂) % N := congrArg (· % N) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hmod
  subst hmod
  have hcancel : x₁ * N = x₂ * N := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hN hcancel, rfl⟩

/-- Bounded existential Boolean scan over `[0, n)`. -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyBelow n f

theorem anyBelow_eq_true_iff (n : Nat) (f : Nat → Bool) :
    anyBelow n f = true ↔ ∃ i : Nat, i < n ∧ f i = true := by
  induction n with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨_, hi, _⟩; omega
  | succ n ih =>
    unfold anyBelow
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (hfn | ⟨i, hi, hfi⟩)
      · exact ⟨n, by omega, hfn⟩
      · exact ⟨i, by omega, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      by_cases hie : i = n
      · subst hie; exact Or.inl hfi
      · exact Or.inr ⟨i, by omega, hfi⟩

/-- Computable iterative bi-peeling over `{0, ..., M - 1}`. -/
def biPeelBool (M : Nat) (v0 : Nat → Bool) (edge : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, v => decide (v < M) && v0 v
  | t + 1, v =>
      biPeelBool M v0 edge t v &&
      anyBelow M (fun u => biPeelBool M v0 edge t u && edge u v) &&
      anyBelow M (fun w => biPeelBool M v0 edge t w && edge v w)

/-- Exact equivalence between `biPeelBool` and `biPeel` on an `M`-bounded vertex set. -/
theorem biPeelBool_iff (M : Nat) (v0 : Nat → Bool) (edge : Nat → Nat → Bool) :
    ∀ t v : Nat,
      biPeelBool M v0 edge t v = true ↔
        biPeel (fun x => x < M ∧ v0 x = true) (fun x y => edge x y = true) t v
  | 0, v => by
    simp [biPeelBool, biPeel, Bool.and_eq_true]
  | t + 1, v => by
    unfold biPeelBool biPeel
    rw [Bool.and_eq_true, Bool.and_eq_true,
        anyBelow_eq_true_iff, anyBelow_eq_true_iff, biPeelBool_iff M v0 edge t]
    constructor
    · rintro ⟨⟨hvt, ⟨u, _, hu⟩⟩, ⟨w, _, hw⟩⟩
      rw [Bool.and_eq_true] at hu hw
      exact ⟨hvt, ⟨u, (biPeelBool_iff M v0 edge t u).1 hu.1, hu.2⟩,
                  ⟨w, (biPeelBool_iff M v0 edge t w).1 hw.1, hw.2⟩⟩
    · rintro ⟨hvt, ⟨u, hut, huv⟩, ⟨w, hwt, hvw⟩⟩
      have huM : u < M := (bipeel_subset_zero hut).1
      have hwM : w < M := (bipeel_subset_zero hwt).1
      refine ⟨⟨hvt, ⟨u, huM, ?_⟩⟩, ⟨w, hwM, ?_⟩⟩
      · rw [Bool.and_eq_true]; exact ⟨(biPeelBool_iff M v0 edge t u).2 hut, huv⟩
      · rw [Bool.and_eq_true]; exact ⟨(biPeelBool_iff M v0 edge t w).2 hwt, hvw⟩

/-- Computable check that `V = {v < M | mem v = true}` is forward-unbranched under `edge`. -/
def checkForwardUnbranchedBool (M : Nat) (mem : Nat → Bool) (edge : Nat → Nat → Bool) : Bool :=
  allBelow (fun v =>
    !mem v ||
      allBelow (fun w₁ =>
        !(mem w₁ && edge v w₁) ||
          allBelow (fun w₂ =>
            !(mem w₂ && edge v w₂) || decide (w₁ = w₂)) M) M) M

/-- Soundness of `checkForwardUnbranchedBool` for `biPeel`. -/
theorem forwardUnbranched_of_bool_check (M t_peel : Nat) (v0 : Nat → Bool)
    (edge : Nat → Nat → Bool)
    (hok : checkForwardUnbranchedBool M (biPeelBool M v0 edge t_peel) edge = true) :
    ForwardUnbranched
      (biPeel (fun x => x < M ∧ v0 x = true) (fun x y => edge x y = true) t_peel)
      (fun x y => edge x y = true) := by
  intro v w₁ w₂ hv hw₁ hw₂ he₁ he₂
  have hvM : v < M := (bipeel_subset_zero hv).1
  have hw₁M : w₁ < M := (bipeel_subset_zero hw₁).1
  have hw₂M : w₂ < M := (bipeel_subset_zero hw₂).1
  let mem := biPeelBool M v0 edge t_peel
  have hvb : mem v = true := (biPeelBool_iff M v0 edge t_peel v).2 hv
  have hw₁b : mem w₁ = true := (biPeelBool_iff M v0 edge t_peel w₁).2 hw₁
  have hw₂b : mem w₂ = true := (biPeelBool_iff M v0 edge t_peel w₂).2 hw₂
  have hok' : checkForwardUnbranchedBool M mem edge = true := hok
  unfold checkForwardUnbranchedBool at hok'
  have s1 := allBelow_spec hok' v hvM
  rw [hvb] at s1
  simp only [Bool.not_true, Bool.false_or] at s1
  have s2 := allBelow_spec s1 w₁ hw₁M
  rw [hw₁b, he₁] at s2
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at s2
  have s3 := allBelow_spec s2 w₂ hw₂M
  rw [hw₂b, he₂] at s3
  simpa using s3


/-! ### Section 2: Zero-Forward-Split Diagonal Invariance and `FinSupp` All-Column Basin Collapse -/

/-- Block-level state encoding and off-diagonal pair-graph specification for `srow J` at period `P`
and observation depth `(d, d + 1)`. -/
structure BlockPairSystem (J : Nat → Bool) (P d N : Nat) where
  Admissible : (Nat → Bool) → Prop
  stateAt : (Nat → Bool) → Nat → Nat
  readLag : Nat
  readout : Nat → Nat → Bool
  E_off : Nat → Nat → Prop
  hP : 1 ≤ P
  hd : 1 ≤ d
  state_lt : ∀ L : Nat → Bool, Admissible L → ∀ m : Nat, stateAt L m < N
  readout_spec : ∀ L : Nat → Bool, Admissible L → ∀ m i : Nat, i < P →
    srow J L (P * (m + readLag) + i) 1 = readout (stateAt L m) i
  diag_step : ∀ L₁ L₂ : Nat → Bool, ∀ m : Nat,
    Admissible L₁ → Admissible L₂ →
    stateAt L₁ m = stateAt L₂ m →
    (∀ i : Nat, i < P → srow J L₁ (P * m + i) (d + 1) = srow J L₂ (P * m + i) (d + 1)) →
    stateAt L₁ (m + 1) = stateAt L₂ (m + 1)
  off_edge : ∀ L₁ L₂ : Nat → Bool, ∀ m : Nat,
    Admissible L₁ → Admissible L₂ →
    stateAt L₁ m ≠ stateAt L₂ m →
    stateAt L₁ (m + 1) ≠ stateAt L₂ (m + 1) →
    (∀ i : Nat, i < P →
      srow J L₁ (P * m + i) d = srow J L₂ (P * m + i) d ∧
      srow J L₁ (P * m + i) (d + 1) = srow J L₂ (P * m + i) (d + 1)) →
    E_off (pairEncode N (stateAt L₁ m) (stateAt L₂ m))
          (pairEncode N (stateAt L₁ (m + 1)) (stateAt L₂ (m + 1)))

/-- Off-diagonal vertex set `{(x, y) ∈ [0, N)^2 | x ≠ y}` encoded via `pairEncode N`. -/
def OffDiagSet (N : Nat) (v : Nat) : Prop :=
  ∃ x y : Nat, x < N ∧ y < N ∧ x ≠ y ∧ v = pairEncode N x y

theorem offDiagSet_lt {N v : Nat} (hv : OffDiagSet N v) : v < N * N := by
  obtain ⟨x, y, hx, hy, _, rfl⟩ := hv
  exact pairEncode_lt hx hy

/-- Once two admissible histories hit the state diagonal `stateAt L₁ m₁ = stateAt L₂ m₁` while
`(c_d, c_{d+1})` agree from `P * m₁` onward, zero forward splits keep them on the diagonal for all
`m ≥ m₁` and `slab_two_sided_uniqueness` clears the `[1..d - 1]` defect slab, forcing
agreement on every column `k ≥ 1` from `P * (m₁ + readLag)` onward. -/
theorem diagonal_invariant_all_col_agreement {J : Nat → Bool} {P d N : Nat}
    (S : BlockPairSystem J P d N) {L₁ L₂ : Nat → Bool}
    (hA₁ : S.Admissible L₁) (hA₂ : S.Admissible L₂) (m₁ : Nat)
    (hdiag : S.stateAt L₁ m₁ = S.stateAt L₂ m₁)
    (hobs : ∀ t : Nat, P * m₁ ≤ t →
      srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    (∀ j : Nat, S.stateAt L₁ (m₁ + j) = S.stateAt L₂ (m₁ + j)) ∧
    (∀ u k : Nat, 1 ≤ k →
      srow J L₁ (P * (m₁ + S.readLag) + u) k = srow J L₂ (P * (m₁ + S.readLag) + u) k) := by
  have hst : ∀ j : Nat, S.stateAt L₁ (m₁ + j) = S.stateAt L₂ (m₁ + j) := by
    intro j
    induction j with
    | zero => simpa using hdiag
    | succ j ih =>
      rw [show m₁ + (j + 1) = (m₁ + j) + 1 by omega]
      exact S.diag_step L₁ L₂ (m₁ + j) hA₁ hA₂ ih (fun i _ =>
        (hobs (P * (m₁ + j) + i) (by
          have : P * m₁ ≤ P * (m₁ + j) := Nat.mul_le_mul_left P (by omega)
          omega)).2)
  refine ⟨hst, ?_⟩
  let t₀ := P * (m₁ + S.readLag)
  have hc1 : ∀ u : Nat, srow J L₁ (t₀ + u) 1 = srow J L₂ (t₀ + u) 1 := by
    intro u
    have hPpos : 0 < P := S.hP
    let j := u / P
    let i := u % P
    have hi : i < P := Nat.mod_lt u hPpos
    have hu_eq : t₀ + u = P * ((m₁ + j) + S.readLag) + i := by
      dsimp [t₀, j, i]
      have hdiv := (Nat.div_add_mod u P).symm
      have hm1 : P * (m₁ + S.readLag) = P * m₁ + P * S.readLag := Nat.mul_add P m₁ S.readLag
      have hm2 : P * ((m₁ + u / P) + S.readLag) = P * m₁ + P * (u / P) + P * S.readLag := by
        rw [Nat.mul_add, Nat.mul_add]
      omega
    rw [hu_eq, S.readout_spec L₁ hA₁ (m₁ + j) i hi, S.readout_spec L₂ hA₂ (m₁ + j) i hi, hst j]
  exact slab_two_sided_uniqueness J L₁ L₂ d t₀ S.hd
    (fun u => hobs (t₀ + u) (by
      dsimp [t₀]
      have : P * m₁ ≤ P * (m₁ + S.readLag) := Nat.mul_le_mul_left P (by omega)
      omega))
    (fun i _ => hc1 i)

/-- If the off-diagonal pair graph is forward-unbranched at bi-peeling round `t_peel`, any two
admissible histories agreeing on `(c_d, c_{d+1})` from `P * m₀` onward must either merge across
every column `k ≥ 1`, or both emit eventually periodic depth-`1` streams `c_1`. -/
theorem off_diagonal_dichotomy_of_unbranched_core {J : Nat → Bool} {P d N t_peel : Nat}
    (S : BlockPairSystem J P d N)
    (hunbr : ForwardUnbranched (biPeel (OffDiagSet N) S.E_off t_peel) S.E_off)
    {L₁ L₂ : Nat → Bool} (hA₁ : S.Admissible L₁) (hA₂ : S.Admissible L₂) (m₀ : Nat)
    (hobs : ∀ t : Nat, P * m₀ ≤ t →
      srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    (∃ T_merge : Nat, ∀ u k : Nat, 1 ≤ k →
      srow J L₁ (T_merge + u) k = srow J L₂ (T_merge + u) k) ∨
    (EventuallyPeriodic (fun t => srow J L₁ t 1) ∧
     EventuallyPeriodic (fun t => srow J L₂ t 1)) := by
  by_cases hhit : ∃ n : Nat, S.stateAt L₁ (m₀ + n) = S.stateAt L₂ (m₀ + n)
  · obtain ⟨n, hn⟩ := hhit
    refine Or.inl ⟨P * ((m₀ + n) + S.readLag), ?_⟩
    exact (diagonal_invariant_all_col_agreement S hA₁ hA₂ (m₀ + n) hn (fun t ht =>
      hobs t (by
        have : P * m₀ ≤ P * (m₀ + n) := Nat.mul_le_mul_left P (by omega)
        omega))).2
  · right
    have hne : ∀ n : Nat, S.stateAt L₁ (m₀ + n) ≠ S.stateAt L₂ (m₀ + n) :=
      fun n he => hhit ⟨n, he⟩
    let π : Nat → Nat := fun n =>
      pairEncode N (S.stateAt L₁ (m₀ + n)) (S.stateAt L₂ (m₀ + n))
    have hV : ∀ n : Nat, OffDiagSet N (π n) := fun n =>
      ⟨S.stateAt L₁ (m₀ + n), S.stateAt L₂ (m₀ + n),
       S.state_lt L₁ hA₁ (m₀ + n), S.state_lt L₂ hA₂ (m₀ + n), hne n, rfl⟩
    have hE : ∀ n : Nat, S.E_off (π n) (π (n + 1)) := by
      intro n
      dsimp [π]
      rw [show m₀ + (n + 1) = (m₀ + n) + 1 by omega]
      exact S.off_edge L₁ L₂ (m₀ + n) hA₁ hA₂ (hne n)
        (by simpa [Nat.add_assoc] using hne (n + 1))
        (fun i _ => hobs (P * (m₀ + n) + i) (by
          have : P * m₀ ≤ P * (m₀ + n) := Nat.mul_le_mul_left P (by omega)
          omega))
    obtain ⟨Tp, Q, _, _, hQpos, _, hper⟩ :=
      eventuallyPeriodic_of_unbranched_bipeel (fun _ hv => offDiagSet_lt hv) hunbr π hV hE
    have hst_per : ∀ n : Nat, Tp ≤ n →
        S.stateAt L₁ (m₀ + (n + Q)) = S.stateAt L₁ (m₀ + n) ∧
        S.stateAt L₂ (m₀ + (n + Q)) = S.stateAt L₂ (m₀ + n) := by
      intro n hn
      exact pairEncode_inj (S.state_lt L₂ hA₂ (m₀ + (n + Q))) (S.state_lt L₂ hA₂ (m₀ + n)) (hper n hn)
    have hcol_per : ∀ L : Nat → Bool, S.Admissible L →
        (∀ n : Nat, Tp ≤ n → S.stateAt L (m₀ + (n + Q)) = S.stateAt L (m₀ + n)) →
        EventuallyPeriodic (fun t => srow J L t 1) := by
      intro L hA hsp
      let T_col := P * (m₀ + Tp + S.readLag)
      have hPQ : 0 < P * Q := Nat.mul_pos S.hP hQpos
      refine ⟨T_col, P * Q, hPQ, fun t ht => ?_⟩
      dsimp only
      let u := t - T_col
      let j := u / P
      let i := u % P
      have hi : i < P := Nat.mod_lt u S.hP
      have ht_eq : t = P * ((m₀ + (Tp + j)) + S.readLag) + i := by
        dsimp [T_col, u, j, i]
        have hdiv := (Nat.div_add_mod (t - P * (m₀ + Tp + S.readLag)) P).symm
        have hm1 : P * (m₀ + Tp + S.readLag) = P * m₀ + P * Tp + P * S.readLag := by
          rw [Nat.mul_add, Nat.mul_add]
        have hm2 : P * ((m₀ + (Tp + (t - P * (m₀ + Tp + S.readLag)) / P)) + S.readLag) =
            P * m₀ + P * Tp + P * ((t - P * (m₀ + Tp + S.readLag)) / P) + P * S.readLag := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
        omega
      have htQ_eq : t + P * Q = P * ((m₀ + (Tp + j + Q)) + S.readLag) + i := by
        rw [ht_eq]
        have : P * ((m₀ + (Tp + j + Q)) + S.readLag) =
            P * ((m₀ + (Tp + j)) + S.readLag) + P * Q := by
          rw [← Nat.mul_add]
          congr 1; omega
        omega
      rw [htQ_eq, ht_eq, S.readout_spec L hA _ i hi, S.readout_spec L hA _ i hi,
          show Tp + j + Q = (Tp + j) + Q by omega, hsp (Tp + j) (Nat.le_add_right Tp j)]
    exact ⟨hcol_per L₁ hA₁ (fun n hn => (hst_per n hn).1),
           hcol_per L₂ hA₂ (fun n hn => (hst_per n hn).2)⟩

/-- For any eventually periodic XOR input `J`, if `L₁` is non-empty `FinSupp` and `L₂` is any
admissible history (not assumed `FinSupp`) agreeing with `L₁` on `(c_d, c_{d+1})` from some tick
onward, then forward-unbranched bi-peeling annihilates every off-diagonal cycle and forces `L₁`
and `L₂` to agree eventually on every column `k ≥ 1`. -/
theorem finSupp_all_col_agreement_of_unbranched_core {J : Nat → Bool} {P d N t_peel : Nat}
    (S : BlockPairSystem J P d N) (hJ : EventuallyPeriodic J)
    (hunbr : ForwardUnbranched (biPeel (OffDiagSet N) S.E_off t_peel) S.E_off)
    {L₁ L₂ : Nat → Bool} (hfin₁ : FinSupp L₁) (hnz₁ : ∃ k : Nat, 1 ≤ k ∧ L₁ k = true)
    (hA₁ : S.Admissible L₁) (hA₂ : S.Admissible L₂)
    (hobs : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
      srow J L₁ t k = srow J L₂ t k := by
  obtain ⟨T₀, hT₀⟩ := hobs
  have hPm : T₀ ≤ P * T₀ := by
    have := Nat.mul_le_mul_right T₀ S.hP
    simpa using this
  rcases off_diagonal_dichotomy_of_unbranched_core S hunbr hA₁ hA₂ T₀
    (fun t ht => hT₀ t (by omega)) with ⟨T_merge, hmerge⟩ | ⟨hep₁, _⟩
  · refine ⟨T_merge, fun t ht k hk => ?_⟩
    simpa [show T_merge + (t - T_merge) = t by omega] using hmerge (t - T_merge) k hk
  · exact absurd hep₁ (srow_col_not_eventually_periodic_of_finSupp hfin₁ hnz₁ hJ 1 (Nat.le_refl 1))

/-- Eventual all-column agreement between two non-empty finitely supported histories forces
identical initial outer black-cell depths `m₁ = m₂`. -/
theorem finSupp_equal_outer_edge_of_all_col_agreement {J L₁ L₂ : Nat → Bool} {m₁ m₂ : Nat}
    (hm₁ : 1 ≤ m₁) (he₁ : L₁ m₁ = true) (hf₁ : ∀ k : Nat, m₁ < k → L₁ k = false)
    (hm₂ : 1 ≤ m₂) (he₂ : L₂ m₂ = true) (hf₂ : ∀ k : Nat, m₂ < k → L₂ k = false)
    (hmerge : ∃ T_merge : Nat, ∀ t : Nat, T_merge ≤ t → ∀ k : Nat, 1 ≤ k →
      srow J L₁ t k = srow J L₂ t k) :
    m₁ = m₂ := by
  obtain ⟨T, hT⟩ := hmerge
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have ha := hT T (Nat.le_refl T) (m₂ + T) (by omega)
    rw [(srow_edge J hm₁ he₁ hf₁ T).2 (m₂ + T) (by omega),
        (srow_edge J hm₂ he₂ hf₂ T).1] at ha
    cases ha
  · exact heq
  · have ha := hT T (Nat.le_refl T) (m₁ + T) (by omega)
    rw [(srow_edge J hm₁ he₁ hf₁ T).1,
        (srow_edge J hm₂ he₂ hf₂ T).2 (m₁ + T) (by omega)] at ha
    cases ha

/-- Corollary: under forward-unbranched bi-peeling and `EventuallyPeriodic J`, any two non-empty
finitely supported admissible starts agreeing eventually on `(c_d, c_{d+1})` share the exact same
outer support depth `m₁ = m₂`. -/
theorem finSupp_equal_outer_edge_of_unbranched_core {J : Nat → Bool} {P d N t_peel : Nat}
    (S : BlockPairSystem J P d N) (hJ : EventuallyPeriodic J)
    (hunbr : ForwardUnbranched (biPeel (OffDiagSet N) S.E_off t_peel) S.E_off)
    {L₁ L₂ : Nat → Bool} {m₁ m₂ : Nat}
    (hm₁ : 1 ≤ m₁) (he₁ : L₁ m₁ = true) (hf₁ : ∀ k : Nat, m₁ < k → L₁ k = false)
    (hm₂ : 1 ≤ m₂) (he₂ : L₂ m₂ = true) (hf₂ : ∀ k : Nat, m₂ < k → L₂ k = false)
    (hA₁ : S.Admissible L₁) (hA₂ : S.Admissible L₂)
    (hobs : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      srow J L₁ t d = srow J L₂ t d ∧ srow J L₁ t (d + 1) = srow J L₂ t (d + 1)) :
    m₁ = m₂ :=
  finSupp_equal_outer_edge_of_all_col_agreement hm₁ he₁ hf₁ hm₂ he₂ hf₂
    (finSupp_all_col_agreement_of_unbranched_core S hJ hunbr ⟨m₁, hf₁⟩ ⟨m₁, hm₁, he₁⟩ hA₁ hA₂ hobs)


/-! ### Section 3: Clearing at an Eastern White Cell, Defect-Slab Contraction, and Period-4 Constant-Column Laws -/

/-- Under local eastern agreement `δ_{r+1}(t) = δ_{r+1}(t+1) = δ_{r+2}(t) = false`, an active
difference `δ_r(t) = true` requires `c_{r+1}(L₁, t) = c_{r+1}(L₂, t) = true`. -/
theorem local_defect_requires_eastern_black (J L₁ L₂ : Nat → Bool) (r t : Nat) (hr : 1 ≤ r)
    (hs1 : xorSilentDefect J L₁ L₂ (r + 1) t = false)
    (hs2 : xorSilentDefect J L₁ L₂ (r + 1) (t + 1) = false)
    (hs3 : xorSilentDefect J L₁ L₂ (r + 2) t = false)
    (hact : xorSilentDefect J L₁ L₂ r t = true) :
    srow J L₁ t (r + 1) = true ∧ srow J L₂ t (r + 1) = true := by
  have e1 := (xor_eq_false_iff_eq _ _).1 hs1
  have e2 := (xor_eq_false_iff_eq _ _).1 hs2
  have e3 := (xor_eq_false_iff_eq _ _).1 hs3
  have i1 := srow_inv_ge_two J L₁ t (r + 1) (by omega)
  have i2 := srow_inv_ge_two J L₂ t (r + 1) (by omega)
  rw [show (r + 1) - 1 = r by omega] at i1 i2
  rw [← e3, ← e2, ← e1] at i2
  have heq_or : (srow J L₁ t (r + 1) || srow J L₁ t r) =
      (srow J L₁ t (r + 1) || srow J L₂ t r) := by
    have h4 := i1.symm.trans i2
    revert h4
    cases srow J L₁ (t + 1) (r + 1) <;>
      cases (srow J L₁ t (r + 1) || srow J L₁ t r) <;>
      cases (srow J L₁ t (r + 1) || srow J L₂ t r) <;> decide
  unfold xorSilentDefect at hact
  have h1t : srow J L₁ t (r + 1) = true := by
    revert heq_or hact
    cases srow J L₁ t (r + 1) <;> cases srow J L₁ t r <;> cases srow J L₂ t r <;> decide
  exact ⟨h1t, e1.symm.trans h1t⟩

/-- Under local eastern silence across `(r + 1, r + 2)` at ticks `(t, t + 1)`, any white cell
`c_{r+1}(t) = false` forces the top slab difference `δ_r(t)` to vanish. -/
theorem defect_clears_at_eastern_white (J L₁ L₂ : Nat → Bool) (r t : Nat) (hr : 1 ≤ r)
    (hs1 : xorSilentDefect J L₁ L₂ (r + 1) t = false)
    (hs2 : xorSilentDefect J L₁ L₂ (r + 1) (t + 1) = false)
    (hs3 : xorSilentDefect J L₁ L₂ (r + 2) t = false)
    (hwhite : srow J L₁ t (r + 1) = false) :
    xorSilentDefect J L₁ L₂ r t = false := by
  cases hd : xorSilentDefect J L₁ L₂ r t
  · rfl
  · have hblk := (local_defect_requires_eastern_black J L₁ L₂ r t hr hs1 hs2 hs3 hd).1
    rw [hwhite] at hblk; cases hblk

/-- If `(c_2, c_3)` agree from `t` onward, a single white cell `c_2(t) = false` permanently
clears the `[1..1]` defect slab for all `t + u`. -/
theorem slab_one_clears_at_eastern_white (J L₁ L₂ : Nat → Bool) (t : Nat)
    (heast : ∀ u : Nat,
      srow J L₁ (t + u) 2 = srow J L₂ (t + u) 2 ∧
      srow J L₁ (t + u) 3 = srow J L₂ (t + u) 3)
    (hwhite : srow J L₁ t 2 = false) :
    ∀ u : Nat, slabZero J L₁ L₂ 1 (t + u) := by
  have hq : xorSilentDefect J L₁ L₂ 1 t = false := by
    refine defect_clears_at_eastern_white J L₁ L₂ 1 t (Nat.le_refl 1) ?_ ?_ ?_ hwhite
    · unfold xorSilentDefect; rw [show t = t + 0 by omega, (heast 0).1, Bool.xor_self]
    · unfold xorSilentDefect; rw [(heast 1).1, Bool.xor_self]
    · unfold xorSilentDefect; rw [show t = t + 0 by omega, (heast 0).2, Bool.xor_self]
  refine slab_extinction_persists J L₁ L₂ 1 t (fun u => (heast u).1) (fun k hk1 hkr => ?_)
  have : k = 1 := by omega
  subst this; exact hq

/-- At any tick `t` with `c_{r+1}(t) = false` (under local eastern silence), `δ_r(t) = false` and
every active front of `[1..r]` lies inside `[1..r - 1]`. -/
theorem slab_contracts_at_eastern_white (J L₁ L₂ : Nat → Bool) (r t : Nat) (hr : 2 ≤ r)
    (hs1 : xorSilentDefect J L₁ L₂ (r + 1) t = false)
    (hs2 : xorSilentDefect J L₁ L₂ (r + 1) (t + 1) = false)
    (hs3 : xorSilentDefect J L₁ L₂ (r + 2) t = false)
    (hwhite : srow J L₁ t (r + 1) = false) :
    xorSilentDefect J L₁ L₂ r t = false ∧
      ∀ k : Nat, IsSlabFront J L₁ L₂ r t k → k ≤ r - 1 ∧ IsSlabFront J L₁ L₂ (r - 1) t k := by
  have hq := defect_clears_at_eastern_white J L₁ L₂ r t (by omega) hs1 hs2 hs3 hwhite
  refine ⟨hq, fun k hfk => ?_⟩
  obtain ⟨hk1, hkr, hlt, hkt⟩ := hfk
  have hne : k ≠ r := fun he => by subst he; rw [hq] at hkt; cases hkt
  exact ⟨by omega, hk1, by omega, hlt, hkt⟩

/-- At any eastern-white tick `c_{r+1}(t) = false` under eastern agreement on `(c_{r+1}, c_{r+2})`,
only `r - 1` consecutive clear depth-`1` ticks (down from `r`) suffice to permanently clear
the entire `[1..r]` defect slab. -/
theorem slab_permanent_clear_of_eastern_white_gap (J L₁ L₂ : Nat → Bool) (r t : Nat)
    (hr : 2 ≤ r)
    (heast : ∀ u : Nat,
      srow J L₁ (t + u) (r + 1) = srow J L₂ (t + u) (r + 1) ∧
      srow J L₁ (t + u) (r + 2) = srow J L₂ (t + u) (r + 2))
    (hwhite : srow J L₁ t (r + 1) = false)
    (hwin : ∀ i : Nat, i < r - 1 → xorSilentDefect J L₁ L₂ 1 (t + i) = false) :
    ∀ u : Nat, slabZero J L₁ L₂ r (t + u) := by
  have hq : xorSilentDefect J L₁ L₂ r t = false := by
    refine defect_clears_at_eastern_white J L₁ L₂ r t (by omega) ?_ ?_ ?_ hwhite
    · unfold xorSilentDefect; rw [show t = t + 0 by omega, (heast 0).1, Bool.xor_self]
    · unfold xorSilentDefect; rw [(heast 1).1, Bool.xor_self]
    · unfold xorSilentDefect; rw [show t = t + 0 by omega, (heast 0).2, Bool.xor_self]
  have hz_sub : slabZero J L₁ L₂ (r - 1) t :=
    slab_zero_of_depth_one_clear_window J L₁ L₂ (r - 1) t hwin
  refine slab_extinction_persists J L₁ L₂ r t (fun u => (heast u).1) (fun k hk1 hkr => ?_)
  by_cases hkr' : k ≤ r - 1
  · exact hz_sub k hk1 hkr'
  · have : k = r := by omega
    subst this; exact hq

/-- If a silent `[1..r]` slab experiences `c_{r+1}(t) = false` and remains active at some tick `t + u`,
then at least one depth-`1` difference occurs within `[t, t + r - 1)`. -/
theorem slab_eastern_white_gap_bound (J L₁ L₂ : Nat → Bool) (r t u : Nat) (hr : 2 ≤ r)
    (heast : ∀ v : Nat,
      srow J L₁ (t + v) (r + 1) = srow J L₂ (t + v) (r + 1) ∧
      srow J L₁ (t + v) (r + 2) = srow J L₂ (t + v) (r + 2))
    (hwhite : srow J L₁ t (r + 1) = false)
    (hact : ∃ k : Nat, 1 ≤ k ∧ k ≤ r ∧ xorSilentDefect J L₁ L₂ k (t + u) = true) :
    ∃ i : Nat, i < r - 1 ∧ xorSilentDefect J L₁ L₂ 1 (t + i) = true := by
  refine Classical.byContradiction fun hno => ?_
  have hwin : ∀ i : Nat, i < r - 1 → xorSilentDefect J L₁ L₂ 1 (t + i) = false := by
    intro i hi
    cases hs : xorSilentDefect J L₁ L₂ 1 (t + i)
    · rfl
    · exact absurd ⟨i, hi, hs⟩ hno
  obtain ⟨k, hk1, hkr, hkt⟩ := hact
  have hz := slab_permanent_clear_of_eastern_white_gap J L₁ L₂ r t hr heast hwhite hwin u k hk1 hkr
  rw [hkt] at hz; cases hz

/-- Two consecutive white cells `c_{r+1}(t) = c_{r+1}(t + 1) = false` under local eastern silence
clear `δ_r` at both `t` and `t + 1` and force column `r` to be black whenever column `r - 1` disagrees
(`δ_{r-1}(t) = true → c_r(t) = true`). -/
theorem two_eastern_whites_shift_black_bound (J L₁ L₂ : Nat → Bool) (r t : Nat) (hr : 2 ≤ r)
    (hd0 : xorSilentDefect J L₁ L₂ (r + 1) t = false)
    (hd1 : xorSilentDefect J L₁ L₂ (r + 1) (t + 1) = false)
    (hd2 : xorSilentDefect J L₁ L₂ (r + 1) (t + 2) = false)
    (he0 : xorSilentDefect J L₁ L₂ (r + 2) t = false)
    (he1 : xorSilentDefect J L₁ L₂ (r + 2) (t + 1) = false)
    (hw0 : srow J L₁ t (r + 1) = false)
    (hw1 : srow J L₁ (t + 1) (r + 1) = false) :
    xorSilentDefect J L₁ L₂ r t = false ∧
    xorSilentDefect J L₁ L₂ r (t + 1) = false ∧
    (xorSilentDefect J L₁ L₂ (r - 1) t = true →
      srow J L₁ t r = true ∧ srow J L₂ t r = true) := by
  have hq0 := defect_clears_at_eastern_white J L₁ L₂ r t (by omega) hd0 hd1 he0 hw0
  have hq1 := defect_clears_at_eastern_white J L₁ L₂ r (t + 1) (by omega) hd1 hd2 he1 hw1
  refine ⟨hq0, hq1, fun hdm1 => ?_⟩
  have hsh := local_defect_requires_eastern_black J L₁ L₂ (r - 1) t (by omega)
    (by simpa [show (r - 1) + 1 = r by omega] using hq0)
    (by simpa [show (r - 1) + 1 = r by omega] using hq1)
    (by simpa [show (r - 1) + 2 = r + 1 by omega] using hd0)
    hdm1
  simpa [show (r - 1) + 1 = r by omega] using hsh

/-- For any eventually periodic XOR input `J` and any non-empty `FinSupp` initial row `L`, every column
`k ≥ 1` visits both `false` and `true` infinitely often. -/
theorem finSupp_srow_col_infinitely_often_white_and_black {J L : Nat → Bool}
    (hfin : FinSupp L) (hnz : ∃ j : Nat, 1 ≤ j ∧ L j = true)
    (hJ : EventuallyPeriodic J) (k N : Nat) (hk : 1 ≤ k) :
    (∃ t : Nat, N ≤ t ∧ srow J L t k = false) ∧
    (∃ t : Nat, N ≤ t ∧ srow J L t k = true) := by
  have hnotep := srow_col_not_eventually_periodic_of_finSupp hfin hnz hJ k hk
  constructor
  · refine Classical.byContradiction fun hno => ?_
    have hall1 : ∀ t : Nat, N ≤ t → srow J L t k = true := by
      intro t ht
      cases hs : srow J L t k
      · exact absurd ⟨t, ht, hs⟩ hno
      · rfl
    exact hnotep ⟨N, 1, by decide, fun t ht => by dsimp only; rw [hall1 (t + 1) (by omega), hall1 t ht]⟩
  · refine Classical.byContradiction fun hno => ?_
    have hall0 : ∀ t : Nat, N ≤ t → srow J L t k = false := by
      intro t ht
      cases hs : srow J L t k
      · rfl
      · exact absurd ⟨t, ht, hs⟩ hno
    exact hnotep ⟨N, 1, by decide, fun t ht => by dsimp only; rw [hall0 (t + 1) (by omega), hall0 t ht]⟩

/-- For any eventually periodic `J`, any non-empty `FinSupp` start `L₁`, and any start `L₂` agreeing
with `L₁` on `(c_{r+1}, c_{r+2})` from `T₀` onward, the eastern boundary column `c_{r+1}` visits
`false` and clears `δ_r(t) = false` infinitely often. -/
theorem finSupp_slab_contracts_infinitely_often {J L₁ L₂ : Nat → Bool}
    (hfin₁ : FinSupp L₁) (hnz₁ : ∃ j : Nat, 1 ≤ j ∧ L₁ j = true)
    (hJ : EventuallyPeriodic J) (r T₀ N : Nat) (hr : 1 ≤ r)
    (heast : ∀ t : Nat, T₀ ≤ t →
      srow J L₁ t (r + 1) = srow J L₂ t (r + 1) ∧
      srow J L₁ t (r + 2) = srow J L₂ t (r + 2)) :
    ∃ t : Nat, N ≤ t ∧ T₀ ≤ t ∧
      srow J L₁ t (r + 1) = false ∧ xorSilentDefect J L₁ L₂ r t = false := by
  obtain ⟨t, ht, hw⟩ :=
    (finSupp_srow_col_infinitely_often_white_and_black hfin₁ hnz₁ hJ (r + 1) (max N T₀) (by omega)).1
  refine ⟨t, by omega, by omega, hw, ?_⟩
  refine defect_clears_at_eastern_white J L₁ L₂ r t hr ?_ ?_ ?_ hw
  · unfold xorSilentDefect; rw [(heast t (by omega)).1, Bool.xor_self]
  · unfold xorSilentDefect; rw [(heast (t + 1) (by omega)).1, Bool.xor_self]
  · unfold xorSilentDefect; rw [(heast t (by omega)).2, Bool.xor_self]

/-- Setting the phase-`1` bit identically to `true` (`c_1 = (0, 1, 0, 1)^∞`) under `J0001 ≡ false`
produces constant alternating columns `c_k(t) = decide (k % 2 = 0)` for every `k ≥ 2`. -/
theorem bare_0001_alternating_wall_ge_2 :
    let a := stream0001 (fun _ => true)
    let L := slam J0001 a
    (∀ t : Nat, srow J0001 L t 1 = a t) ∧
    (∀ k : Nat, 2 ≤ k → ∀ t : Nat, srow J0001 L t k = decide (k % 2 = 0)) := by
  intro a L
  refine ⟨(srealization J0001 a).1, ?_⟩
  have h1 : ∀ t : Nat, a t = decide (t % 2 = 1) := by
    intro t
    unfold a stream0001
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
      (have hm : t % 2 = (t % 4) % 2 := by omega
       rw [hm]; simp [h])
  have h2 : ∀ t : Nat, srecon J0001 a 2 t = true := by
    intro t
    show xor (a (t + 1)) (xor (a t) (J0001 t)) = true
    rw [h1 (t + 1), h1 t]
    unfold J0001
    rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;>
      (have h1p : (t + 1) % 2 = 1 - t % 2 := by omega
       rw [h1p, h]; decide)
  have h3 : ∀ t : Nat, srecon J0001 a 3 t = false := by
    intro t
    show xor (srecon J0001 a 2 (t + 1)) (srecon J0001 a 2 t || srecon J0001 a 1 t) = false
    rw [h2 (t + 1), h2 t, Bool.true_or]; rfl
  have hind : ∀ n : Nat,
      (∀ t : Nat, srecon J0001 a (n + 2) t = decide ((n + 2) % 2 = 0)) ∧
      (∀ t : Nat, srecon J0001 a (n + 3) t = decide ((n + 3) % 2 = 0)) := by
    intro n
    induction n with
    | zero => exact ⟨fun t => by simpa using h2 t, fun t => by simpa using h3 t⟩
    | succ n ih =>
      refine ⟨ih.2, fun t => ?_⟩
      show xor (srecon J0001 a (n + 3) (t + 1))
               (srecon J0001 a (n + 3) t || srecon J0001 a (n + 2) t) = _
      rw [ih.2 (t + 1), ih.2 t, ih.1 t]
      rcases (by omega : (n + 2) % 2 = 0 ∨ (n + 2) % 2 = 1) with h | h <;>
        (have h3p : (n + 3) % 2 = 1 - (n + 2) % 2 := by omega
         have h4p : (n + 1 + 3) % 2 = (n + 2) % 2 := by omega
         rw [h3p, h4p, h]; decide)
  intro k hk2 t
  rw [shistory_eq_srecon J0001 L k t, funext (srealization J0001 a).1]
  simpa [show (k - 2) + 2 = k by omega] using (hind (k - 2)).1 t

private def valid0001No11 (ph : Nat) (pu : Bool) (mask : Nat) : Bool :=
  let c1 := mask.testBit 0
  if ph = 0 then !c1
  else if ph = 1 then !(pu && c1)
  else if ph = 2 then !c1
  else c1

private def nextPu0001 (ph : Nat) (pu : Bool) (mask : Nat) : Bool :=
  if ph = 1 then mask.testBit 0 else pu

private def pinStep0001 (k : Nat) (b : Bool) (mask : Nat) : Nat :=
  pk (fun i =>
    if i = 0 then
      xor (if k = 2 then b else mask.testBit 1) (mask.testBit 0)
    else
      xor (if i + 2 = k then b else mask.testBit (i + 1))
          (mask.testBit i || mask.testBit (i - 1))) (k - 1)

private def survives0001No11 (k : Nat) (b : Bool) : Nat → Nat → Bool → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, ph, pu, mask =>
      valid0001No11 ph pu mask &&
        survives0001No11 k b n ((ph + 1) % 4) (nextPu0001 ph pu mask) (pinStep0001 k b mask)

private theorem pinned0001No11_dies_le_6 :
    ∀ k : Fin 5, ∀ ph : Fin 4, ∀ pu : Bool, ∀ m : Fin 32,
      survives0001No11 (k.val + 2) true 12 ph.val pu (m.val % 2 ^ (k.val + 1)) = false := by
  decide +kernel

private def encRow0001 (L : Nat → Bool) (t w : Nat) : Nat :=
  pk (fun i => srow J0001 L t (i + 1)) w

private theorem encRow0001_step_pinned (L : Nat → Bool) (k t : Nat) (b : Bool)
    (hk2 : 2 ≤ k) (hpin : srow J0001 L t k = b) :
    pinStep0001 k b (encRow0001 L t (k - 1)) = encRow0001 L (t + 1) (k - 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold pinStep0001
  conv => lhs; rw [pk_bit]
  conv => rhs; unfold encRow0001; rw [pk_bit]
  by_cases hi : i < k - 1
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, encRow0001, pk_bit, show 0 < k - 1 by omega, decide_true, Bool.true_and]
      rw [srow_succ_one]
      have hJ : J0001 t = false := rfl
      rw [hJ, Bool.xor_false]
      by_cases hk_eq2 : k = 2
      · subst hk_eq2; simp [hpin]
      · simp [hk_eq2, show 1 < k - 1 by omega]
    · simp only [hi0, ↓reduceIte, encRow0001, pk_bit, hi, show i - 1 < k - 1 by omega,
                 decide_true, Bool.true_and, show (i - 1) + 1 = i by omega]
      rw [srow_succ_ge_two J0001 L t (i + 1) (by omega), show (i + 1) - 1 = i by omega]
      by_cases hitop : i + 2 = k
      · rw [show i + 1 + 1 = k by omega]; simp [hpin]
      · simp [hitop, show i + 1 < k - 1 by omega]
  · simp [hi]

private def prevU0001 (L : Nat → Bool) (t : Nat) : Bool :=
  if t % 4 = 0 then (if 3 ≤ t then srow J0001 L (t - 3) 1 else false)
  else if t % 4 = 1 then (if 4 ≤ t then srow J0001 L (t - 4) 1 else false)
  else if t % 4 = 2 then srow J0001 L (t - 1) 1
  else srow J0001 L (t - 2) 1

private theorem survives0001No11_of_pinned (L : Nat → Bool) (k : Nat) (b : Bool) (hk2 : 2 ≤ k) :
    ∀ n t : Nat, 4 ≤ t →
      (∀ j : Nat, j < n →
        srow J0001 L (t + j) k = b ∧
        fits (colPattern w0001) ((t + j) % 4) (srow J0001 L (t + j) 1) = true ∧
        ((t + j) % 4 = 1 → (srow J0001 L (t + j - 4) 1 && srow J0001 L (t + j) 1) = false)) →
      survives0001No11 k b n (t % 4) (prevU0001 L t) (encRow0001 L t (k - 1)) = true
  | 0, _, _, _ => rfl
  | n + 1, t, ht4, h => by
    unfold survives0001No11
    obtain ⟨hp0, hf0, hno0⟩ := h 0 (by omega)
    rw [Nat.add_zero] at hp0 hf0 hno0
    have hv : valid0001No11 (t % 4) (prevU0001 L t) (encRow0001 L t (k - 1)) = true := by
      unfold valid0001No11 prevU0001 encRow0001
      rw [pk_bit]
      simp only [show 0 < k - 1 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rw [fits_0001] at hf0
      rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
      · simp only [e, ↓reduceIte, beq_iff_eq] at hf0 ⊢; simp [hf0]
      · have hn := hno0 e
        simp only [e, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, ht4]
        rw [hn]; rfl
      · simp only [e, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
                   ↓reduceIte, beq_iff_eq] at hf0 ⊢
        simp [hf0]
      · simp only [e, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
                   show (3 : Nat) ≠ 2 by decide, ↓reduceIte, beq_iff_eq] at hf0 ⊢
        exact hf0
    have hpu : nextPu0001 (t % 4) (prevU0001 L t) (encRow0001 L t (k - 1)) = prevU0001 L (t + 1) := by
      unfold nextPu0001 prevU0001 encRow0001
      rw [pk_bit]
      simp only [show 0 < k - 1 by omega, decide_true, Bool.true_and, Nat.zero_add]
      rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with e | e | e | e
      · have e1 : (t + 1) % 4 = 1 := by omega
        simp [e, e1, show 3 ≤ t by omega, show 4 ≤ t + 1 by omega,
              show (t + 1) - 4 = t - 3 by omega]
      · have e1 : (t + 1) % 4 = 2 := by omega
        simp [e, e1, show (t + 1) - 1 = t by omega]
      · have e1 : (t + 1) % 4 = 3 := by omega
        simp [e, e1, show (t + 1) - 2 = t - 1 by omega]
      · have e1 : (t + 1) % 4 = 0 := by omega
        simp [e, e1, show 3 ≤ t + 1 by omega, show (t + 1) - 3 = t - 2 by omega]
    rw [hv, Bool.true_and, hpu, encRow0001_step_pinned L k t b hk2 hp0,
        show (t % 4 + 1) % 4 = (t + 1) % 4 by omega]
    exact survives0001No11_of_pinned L k b hk2 n (t + 1) (by omega) (fun j hj => by
      rw [show (t + 1) + j = t + (j + 1) by omega]
      exact h (j + 1) (by omega))

private theorem no_const_col_0001_no11_le (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0001) (t % 4) (srow J0001 L t 1) = true ∧
      (t % 4 = 1 → srow J0001 L t 1 = true → srow J0001 L (t + 4) 1 = false)) :
    ∀ K k : Nat, 1 ≤ k → k ≤ K →
      ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0001 L t k = b) := by
  intro K
  induction K with
  | zero => intro _ hk1 hk0; omega
  | succ K ih =>
    intro k hk1 hkK
    by_cases hlt : k ≤ K
    · exact ih k hk1 hlt
    · have hke : k = K + 1 := by omega
      subst hke
      rintro ⟨T, b, hT⟩
      obtain ⟨T₀, hT₀⟩ := hskel
      rcases K with _ | m
      · let t₁ := 4 * (max T T₀ + 1) + 2
        have f2 := (hT₀ t₁ (by dsimp [t₁]; omega)).1
        have f3 := (hT₀ (t₁ + 1) (by dsimp [t₁]; omega)).1
        rw [show t₁ % 4 = 2 by dsimp [t₁]; omega, fits_0001] at f2
        rw [show (t₁ + 1) % 4 = 3 by dsimp [t₁]; omega, fits_0001] at f3
        have v2 : srow J0001 L t₁ 1 = false := by simpa using f2
        have v3 : srow J0001 L (t₁ + 1) 1 = true := by simpa using f3
        have e1 := hT t₁ (by dsimp [t₁]; omega)
        have e2 := hT (t₁ + 1) (by dsimp [t₁]; omega)
        rw [v2] at e1; rw [v3, ← e1] at e2; cases e2
      · cases b with
        | false =>
          rcases m with _ | r
          · let t₁ := 4 * (max T T₀ + 1) + 2
            have f2 := (hT₀ t₁ (by dsimp [t₁]; omega)).1
            have f3 := (hT₀ (t₁ + 1) (by dsimp [t₁]; omega)).1
            rw [show t₁ % 4 = 2 by dsimp [t₁]; omega, fits_0001] at f2
            rw [show (t₁ + 1) % 4 = 3 by dsimp [t₁]; omega, fits_0001] at f3
            have v2 : srow J0001 L t₁ 1 = false := by simpa using f2
            have v3 : srow J0001 L (t₁ + 1) 1 = true := by simpa using f3
            have c2 := hT t₁ (by dsimp [t₁]; omega)
            rw [srow_inv_two J0001 L t₁, v2, v3, show J0001 t₁ = false from rfl] at c2
            cases c2
          · have hmono : ∀ t : Nat, T ≤ t → srow J0001 L t (r + 2) = true →
                ∀ n : Nat, srow J0001 L (t + n) (r + 2) = true := by
              intro t ht h1 n
              induction n with
              | zero => rwa [Nat.add_zero]
              | succ n ihn =>
                rw [show t + (n + 1) = (t + n) + 1 by omega,
                    srow_succ_ge_two J0001 L (t + n) (r + 2) (by omega),
                    hT (t + n) (by omega), ihn, Bool.true_or]
                rfl
            by_cases hex : ∃ t : Nat, T ≤ t ∧ srow J0001 L t (r + 2) = true
            · obtain ⟨T₁, hT₁, ht1⟩ := hex
              exact ih (r + 2) (by omega) (by omega) ⟨T₁, true, fun t ht => by
                have := hmono T₁ hT₁ ht1 (t - T₁)
                rwa [show T₁ + (t - T₁) = t by omega] at this⟩
            · exact ih (r + 2) (by omega) (by omega) ⟨T, false, fun t ht => by
                cases hs : srow J0001 L t (r + 2)
                · rfl
                · exact absurd ⟨t, ht, hs⟩ hex⟩
        | true =>
          by_cases hle6 : m + 2 ≤ 6
          · let t₁ := max T T₀ + 4
            have hsurv := survives0001No11_of_pinned L (m + 2) true (by omega) 12 t₁ (by dsimp [t₁]; omega)
              (fun j _ => by
                refine ⟨hT (t₁ + j) (by dsimp [t₁]; omega),
                        (hT₀ (t₁ + j) (by dsimp [t₁]; omega)).1, fun hph => ?_⟩
                have hprev_ph : (t₁ + j - 4) % 4 = 1 := by omega
                have hno := (hT₀ (t₁ + j - 4) (by dsimp [t₁]; omega)).2 hprev_ph
                rw [show (t₁ + j - 4) + 4 = t₁ + j by dsimp [t₁]; omega] at hno
                cases hb1 : srow J0001 L (t₁ + j - 4) 1
                · rfl
                · rw [hno hb1]; rfl)
            have hlt : encRow0001 L t₁ (m + 1) < 2 ^ (m + 1) := pk_lt_pow2 _ (m + 1)
            have h32 : encRow0001 L t₁ (m + 1) < 32 := by
              have : 2 ^ (m + 1) ≤ 32 := by
                rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl <;> decide
              omega
            have hdie := pinned0001No11_dies_le_6 ⟨m, by omega⟩ ⟨t₁ % 4, by omega⟩
              (prevU0001 L t₁) ⟨encRow0001 L t₁ (m + 1), h32⟩
            dsimp only at hdie
            rw [Nat.mod_eq_of_lt hlt, show m + 1 = (m + 2) - 1 by omega] at hdie
            rw [hsurv] at hdie; cases hdie
          · have h7 : 7 ≤ m + 2 := by omega
            have hdesc := srow_pinned_true_descends_ge_7 J0001 L (m + 2) T h7 hT
            exact ih m (by omega) (by omega) ⟨T + 9, true, hdesc⟩

/-- Adding the coupled eastern `no11` exclusion (`c_1(4m+1) = true → c_1(4m+5) = false`) eliminates
the `k ≥ 2` alternating spatial wall and forbids eventually constant columns at every depth `k ≥ 1`. -/
theorem skeleton_0001_no11_no_eventually_const_col (L : Nat → Bool)
    (hskel : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0001) (t % 4) (srow J0001 L t 1) = true ∧
      (t % 4 = 1 → srow J0001 L t 1 = true → srow J0001 L (t + 4) 1 = false))
    (k : Nat) (hk : 1 ≤ k) :
    ¬ (∃ T : Nat, ∃ b : Bool, ∀ t : Nat, T ≤ t → srow J0001 L t k = b) :=
  no_const_col_0001_no11_le L hskel k k hk (Nat.le_refl k)

/-- On `0001^∞` with no adjacent black boundary pairs, any difference at column `r ≥ 1` silent on `(c_{r+1}, c_{r+2})` equals `false` infinitely often. -/
theorem silent_defect_0001_no11_clears_infinitely_often (L₁ L₂ : Nat → Bool) (r : Nat) (hr : 1 ≤ r)
    (hskel₁ : ∃ T₀ : Nat, ∀ t : Nat, T₀ ≤ t →
      fits (colPattern w0001) (t % 4) (srow J0001 L₁ t 1) = true ∧
      (t % 4 = 1 → srow J0001 L₁ t 1 = true → srow J0001 L₁ (t + 4) 1 = false))
    (heast : ∃ T₁ : Nat, ∀ t : Nat, T₁ ≤ t →
      srow J0001 L₁ t (r + 1) = srow J0001 L₂ t (r + 1) ∧
      srow J0001 L₁ t (r + 2) = srow J0001 L₂ t (r + 2)) :
    ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ xorSilentDefect J0001 L₁ L₂ r t = false := by
  intro N
  obtain ⟨T₁, hT₁⟩ := heast
  refine Classical.byContradiction fun hno => ?_
  have hall_on : ∀ t : Nat, max N T₁ ≤ t → xorSilentDefect J0001 L₁ L₂ r t = true := by
    intro t ht
    cases hs : xorSilentDefect J0001 L₁ L₂ r t
    · exact absurd ⟨t, by omega, hs⟩ hno
    · rfl
  refine skeleton_0001_no11_no_eventually_const_col L₁ hskel₁ (r + 1) (by omega)
    ⟨max N T₁, true, fun t ht => ?_⟩
  exact (local_defect_requires_eastern_black J0001 L₁ L₂ r t hr
    (by unfold xorSilentDefect; rw [(hT₁ t (by omega)).1, Bool.xor_self])
    (by unfold xorSilentDefect; rw [(hT₁ (t + 1) (by omega)).1, Bool.xor_self])
    (by unfold xorSilentDefect; rw [(hT₁ t (by omega)).2, Bool.xor_self])
    (hall_on t ht)).1

/-- Setting `u_m ≡ false` (`c_1 = (0, 0, 0, 1)^∞`) under `J0111` produces `c_2 = (0, 1, 0, 1)^∞` and
constant alternating columns `c_k(t) = decide (k % 2 = 1)` for every `k ≥ 3`. -/
theorem bare_0111_alternating_wall_ge_3 :
    let a := stream0111 (fun _ => false)
    let L := slam J0111 a
    (∀ t : Nat, srow J0111 L t 1 = a t) ∧
    (∀ k : Nat, 3 ≤ k → ∀ t : Nat, srow J0111 L t k = decide (k % 2 = 1)) := by
  intro a L
  refine ⟨(srealization J0111 a).1, ?_⟩
  have ha : ∀ t : Nat, a t = decide (t % 4 = 3) := by
    intro t
    unfold a stream0111
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;> simp [h]
  have h2 : ∀ t : Nat, srecon J0111 a 2 t = decide (t % 2 = 1) := by
    intro t
    show xor (a (t + 1)) (xor (a t) (J0111 t)) = decide (t % 2 = 1)
    rw [ha (t + 1), ha t]
    unfold J0111
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
      (have h1 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
       have h2m : t % 2 = (t % 4) % 2 := by omega
       rw [h1, h2m, h]; decide)
  have h3 : ∀ t : Nat, srecon J0111 a 3 t = true := by
    intro t
    show xor (srecon J0111 a 2 (t + 1)) (srecon J0111 a 2 t || a t) = true
    rw [h2 (t + 1), h2 t, ha t]
    rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with h | h | h | h <;>
      (have h2a : t % 2 = (t % 4) % 2 := by omega
       have h2b : (t + 1) % 2 = ((t % 4) + 1) % 2 := by omega
       rw [h2a, h2b, h]; decide)
  have h4 : ∀ t : Nat, srecon J0111 a 4 t = false := by
    intro t
    show xor (srecon J0111 a 3 (t + 1)) (srecon J0111 a 3 t || srecon J0111 a 2 t) = false
    rw [h3 (t + 1), h3 t, Bool.true_or]; rfl
  have hind : ∀ n : Nat,
      (∀ t : Nat, srecon J0111 a (n + 3) t = decide ((n + 3) % 2 = 1)) ∧
      (∀ t : Nat, srecon J0111 a (n + 4) t = decide ((n + 4) % 2 = 1)) := by
    intro n
    induction n with
    | zero => exact ⟨fun t => by simpa using h3 t, fun t => by simpa using h4 t⟩
    | succ n ih =>
      refine ⟨ih.2, fun t => ?_⟩
      show xor (srecon J0111 a (n + 4) (t + 1))
               (srecon J0111 a (n + 4) t || srecon J0111 a (n + 3) t) = _
      rw [ih.2 (t + 1), ih.2 t, ih.1 t]
      rcases (by omega : (n + 3) % 2 = 0 ∨ (n + 3) % 2 = 1) with h | h <;>
        (have h4p : (n + 4) % 2 = 1 - (n + 3) % 2 := by omega
         have h5p : (n + 1 + 4) % 2 = (n + 3) % 2 := by omega
         rw [h4p, h5p, h]; decide)
  intro k hk3 t
  rw [shistory_eq_srecon J0111 L k t, funext (srealization J0111 a).1]
  simpa [show (k - 3) + 3 = k by omega] using (hind (k - 3)).1 t


/-! ### Section 4: Coupled Eastern-Gate Transparent Relays and Sparse Single-Phase Laws Beyond Jen -/

/-- For any `P`-periodic XOR input `J` and any initial row `L` with outer black-cell edge `M ≥ 1`, no
two block starts `m₁ < m₂` can emit identical `(M + P * m₂)`-tick depth-`1` windows. -/
theorem srow_periodic_shift_slab_disagreement {J L : Nat → Bool} {P M : Nat}
    (hP : 1 ≤ P) (hJ : ∀ t : Nat, J (t + P) = J t)
    (hM : 1 ≤ M) (hedge : L M = true) (hfin : ∀ k : Nat, M < k → L k = false)
    {m₁ m₂ : Nat} (hlt : m₁ < m₂) :
    ∃ i : Nat, i < M + P * m₂ ∧
      srow J L (P * m₁ + i) 1 ≠ srow J L (P * m₂ + i) 1 := by
  have hJ_mul : ∀ n u : Nat, J (P * n + u) = J u := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [show P * (n + 1) + u = (P * n + u) + P by rw [Nat.mul_add, Nat.mul_one]; omega,
          hJ (P * n + u), ih u]
  let R₁ := srow J L (P * m₁)
  let R₂ := srow J L (P * m₂)
  have hsh₁ : ∀ u k : Nat, srow J R₁ u k = srow J L (P * m₁ + u) k := by
    intro u k
    rw [srow_shift J L (P * m₁) u k]
    exact (srow_congr (fun s => hJ_mul m₁ s) (fun _ _ => rfl) u k).symm
  have hsh₂ : ∀ u k : Nat, srow J R₂ u k = srow J L (P * m₂ + u) k := by
    intro u k
    rw [srow_shift J L (P * m₂) u k]
    exact (srow_congr (fun s => hJ_mul m₂ s) (fun _ _ => rfl) u k).symm
  refine Classical.byContradiction fun hno => ?_
  have hwin : ∀ i : Nat, i < M + P * m₂ → xorSilentDefect J R₁ R₂ 1 (0 + i) = false := by
    intro i hi
    rw [Nat.zero_add]
    unfold xorSilentDefect
    rw [hsh₁ i 1, hsh₂ i 1]
    have heq : srow J L (P * m₁ + i) 1 = srow J L (P * m₂ + i) 1 :=
      Classical.byContradiction fun hne => hno ⟨i, hi, hne⟩
    rw [heq, Bool.xor_self]
  have hz := slab_zero_of_depth_one_clear_window J R₁ R₂ (M + P * m₂) 0 hwin
    (M + P * m₂) (by omega) (Nat.le_refl _)
  unfold xorSilentDefect at hz
  rw [srow_zero_of_pos J R₁ (by omega), srow_zero_of_pos J R₂ (by omega)] at hz
  have hPm_lt : M + P * m₁ < M + P * m₂ := by
    have : P * m₁ < P * m₂ := Nat.mul_lt_mul_of_pos_left hlt hP
    omega
  have hr1 : R₁ (M + P * m₂) = false := (srow_edge J hM hedge hfin (P * m₁)).2 _ hPm_lt
  have hr2 : R₂ (M + P * m₂) = true := (srow_edge J hM hedge hfin (P * m₂)).1
  rw [hr1, hr2] at hz; cases hz

private theorem cell_neg1_subseq_not_ep (T P φ : Nat) (hP : 0 < P)
    (hfixed : ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      ∀ r : Nat, r < P → r ≠ φ → cell (T + P * m + r) (-1) = cell (T + P * M₀ + r) (-1))
    (hc : ∀ t : Nat, T ≤ t → center (t + P) = center t) :
    ¬ EventuallyPeriodic (fun m => cell (T + P * m + φ) (-1)) := by
  intro hsub
  obtain ⟨M₀, hM₀⟩ := hfixed
  obtain ⟨Tm, Q, hQ, hper_sub⟩ := hsub
  let T₁ := T + P * (max M₀ Tm + 1)
  have hT₁_pos : 1 ≤ T₁ := by
    dsimp [T₁]
    have := Nat.mul_pos hP (by omega : 0 < max M₀ Tm + 1)
    omega
  have hper_col : EventuallyPeriodic (fun u => cell (T₁ + u) (-1)) := by
    refine ⟨0, P * Q, Nat.mul_pos hP hQ, fun u _ => ?_⟩
    dsimp only
    let m := max M₀ Tm + 1 + u / P
    let r := u % P
    have hr : r < P := Nat.mod_lt u hP
    have hu_eq : T₁ + u = T + P * m + r := by
      dsimp [T₁, m, r]
      have hdiv := (Nat.div_add_mod u P).symm
      have hmul : P * (max M₀ Tm + 1 + u / P) = P * (max M₀ Tm + 1) + P * (u / P) :=
        Nat.mul_add P (max M₀ Tm + 1) (u / P)
      omega
    have huQ_eq : T₁ + (u + P * Q) = T + P * (m + Q) + r := by
      have h1 : P * (m + Q) = P * m + P * Q := Nat.mul_add P m Q
      omega
    rw [huQ_eq, hu_eq]
    have hm_ge_Tm : Tm ≤ m := by
      have : Tm ≤ max M₀ Tm := Nat.le_max_right M₀ Tm
      dsimp [m]; exact Nat.le_trans this (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
    have hm_ge_M0 : M₀ ≤ m := by
      have : M₀ ≤ max M₀ Tm := Nat.le_max_left M₀ Tm
      dsimp [m]; exact Nat.le_trans this (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))
    by_cases hrf : r = φ
    · subst hrf
      have hp := hper_sub m hm_ge_Tm
      dsimp only at hp
      exact hp
    · rw [hM₀ (m + Q) (Nat.le_trans hm_ge_M0 (Nat.le_add_right m Q)) r hr hrf,
          hM₀ m hm_ge_M0 r hr hrf]
  let Jc : Nat → Bool := fun u => center (T₁ + u) && center (T₁ + u + 1)
  have hJc : EventuallyPeriodic Jc := by
    refine ⟨0, P, hP, fun u _ => ?_⟩
    dsimp only [Jc]
    have e0 := hc (T₁ + u) (by dsimp [T₁]; omega)
    have e1 := hc (T₁ + u + 1) (by dsimp [T₁]; omega)
    rw [show T₁ + (u + P) + 1 = T₁ + u + 1 + P by omega,
        show T₁ + (u + P) = T₁ + u + P by omega, e0, e1]
  have hsrow_ep : EventuallyPeriodic (fun u => srow Jc (leftRow T₁) u 1) := by
    have heq : (fun u => srow Jc (leftRow T₁) u 1) = (fun u => cell (T₁ + u) (-1)) := by
      funext u
      exact (cell_eq_srow_center T₁ u 1 (Nat.le_refl 1)).symm
    rwa [heq]
  have hedge : leftRow T₁ T₁ = true := by
    show cell T₁ (-(T₁ : Int)) = true
    exact cell_left_edge T₁
  exact srow_col_not_eventually_periodic hT₁_pos hedge (leftRow_fin T₁) hJc 1 (Nat.le_refl 1) hsrow_ep

/-- If the center column is `001`-periodic from `T`, the forced white gate `cell (T + 3m) 1 = false`
relays `cell (T + 3m) 2` directly into `!cell (T + 3m + 1) (-1)`, making the sparse `1`-in-`3`
phase-`0` subsequence of eastern column `+2` non-eventually-periodic. -/
theorem eastern_col2_relay_001 (T : Nat)
    (h : ∀ t : Nat, T ≤ t → cell t 0 = wordAt3 w001 (t - T)) :
    (∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m → cell (T + 3 * m + 1) (-1) = !cell (T + 3 * m) 2) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + 3 * m) 2) := by
  obtain ⟨T', hT', hskel⟩ := col_m1_001_skeleton T h
  obtain ⟨T'', hT'', hs1⟩ := skeleton_001 T h
  let M₀ := (max T' T'' - T) + 1
  have hrel : ∀ m : Nat, M₀ ≤ m → cell (T + 3 * m + 1) (-1) = !cell (T + 3 * m) 2 := by
    intro m hm
    have ht' : T' ≤ T + 3 * m := by dsimp [M₀] at hm; omega
    have ht'' : T'' ≤ T + 3 * m := by dsimp [M₀] at hm; omega
    have hc1_0 : cell (T + 3 * m) 1 = false :=
      hs1 (T + 3 * m) ht'' (by rw [show T + 3 * m - T = 3 * m by omega]; omega)
    have hc0_0 : cell (T + 3 * m) 0 = false := by
      rw [h (T + 3 * m) (by omega), show T + 3 * m - T = 3 * m by omega, wordAt3_001]
      simp [show (3 * m) % 3 = 0 by omega]
    have hm1_1 : cell (T + 3 * m + 1) (-1) = !cell (T + 3 * m + 1) 1 :=
      (hskel (T + 3 * m + 1) (by omega)).2.1 (by rw [show T + 3 * m + 1 - T = 3 * m + 1 by omega]; omega)
    have hstep1 : cell (T + 3 * m + 1) 1 = cell (T + 3 * m) 2 := by
      show rule (cell (T + 3 * m) 0) (cell (T + 3 * m) 1) (cell (T + 3 * m) 2) = _
      rw [hc0_0, hc1_0]; cases cell (T + 3 * m) 2 <;> rfl
    rw [hm1_1, hstep1]
  refine ⟨⟨M₀, hrel⟩, fun hep2 => ?_⟩
  have hfixed : ∃ M₁ : Nat, ∀ m : Nat, M₁ ≤ m →
      ∀ r : Nat, r < 3 → r ≠ 1 → cell (T + 3 * m + r) (-1) = cell (T + 3 * M₁ + r) (-1) := by
    refine ⟨M₀, fun m hm r hr hne => ?_⟩
    rcases (by omega : r = 0 ∨ r = 2) with rfl | rfl
    · rw [(hskel (T + 3 * m + 0) (by dsimp [M₀] at hm; omega)).1 (by omega),
          (hskel (T + 3 * M₀ + 0) (by dsimp [M₀]; omega)).1 (by omega)]
    · rw [(hskel (T + 3 * m + 2) (by dsimp [M₀] at hm; omega)).2.2 (by omega),
          (hskel (T + 3 * M₀ + 2) (by dsimp [M₀]; omega)).2.2 (by omega)]
  have hc_per : ∀ t : Nat, T ≤ t → center (t + 3) = center t := by
    intro t ht
    show cell (t + 3) 0 = cell t 0
    rw [h (t + 3) (by omega), h t ht, wordAt3_001, wordAt3_001,
        show (t + 3 - T) % 3 = (t - T) % 3 by omega]
  obtain ⟨Ts, Ps, hPs, hps⟩ := eventuallyPeriodic_not_iff.2 hep2
  refine cell_neg1_subseq_not_ep T 3 1 (by decide) hfixed hc_per
    ⟨max M₀ Ts, Ps, hPs, fun m hm => ?_⟩
  dsimp only
  have hp := hps m (by omega)
  dsimp only at hp
  rw [hrel (m + Ps) (by omega), hrel m (by omega), hp]

/-- If the center column is `011`-periodic from `T`, the forced white gate `cell (T + 3m + 2) 1 = false`
relays `cell (T + 3m + 2) 2` into `cell (T + 3(m + 1)) (-1)`, making the sparse `1`-in-`3`
phase-`2` subsequence of eastern column `+2` non-eventually-periodic. -/
theorem eastern_col2_relay_011 (T : Nat)
    (h : ∀ t : Nat, T ≤ t → cell t 0 = wordAt3 w011 (t - T)) :
    (∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m → cell (T + 3 * (m + 1)) (-1) = cell (T + 3 * m + 2) 2) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + 3 * m + 2) 2) := by
  obtain ⟨T', hT', hcomp⟩ := col_m1_eq_not_p1_all_phases_011 T h
  obtain ⟨T'', hT'', hs1⟩ := skeleton_011 T h
  let M₀ := (max T' T'' - T) + 1
  have hrel : ∀ m : Nat, M₀ ≤ m → cell (T + 3 * (m + 1)) (-1) = cell (T + 3 * m + 2) 2 := by
    intro m hm
    have ht' : T' ≤ T + 3 * m + 2 := by dsimp [M₀] at hm; omega
    have ht'' : T'' ≤ T + 3 * m + 2 := by dsimp [M₀] at hm; omega
    have hc1_2 : cell (T + 3 * m + 2) 1 = false :=
      (hs1 (T + 3 * m + 2) ht'').2 (by rw [show T + 3 * m + 2 - T = 3 * m + 2 by omega]; omega)
    have hc0_2 : cell (T + 3 * m + 2) 0 = true := by
      rw [h (T + 3 * m + 2) (by omega), show T + 3 * m + 2 - T = 3 * m + 2 by omega, wordAt3_011]
      simp [show (3 * m + 2) % 3 = 2 by omega]
    have hm1_next : cell (T + 3 * (m + 1)) (-1) = !cell (T + 3 * (m + 1)) 1 :=
      hcomp (T + 3 * (m + 1)) (by omega)
    have hstep1 : cell (T + 3 * (m + 1)) 1 = !cell (T + 3 * m + 2) 2 := by
      rw [show T + 3 * (m + 1) = (T + 3 * m + 2) + 1 by omega]
      show rule (cell (T + 3 * m + 2) 0) (cell (T + 3 * m + 2) 1) (cell (T + 3 * m + 2) 2) = _
      rw [hc0_2, hc1_2]; cases cell (T + 3 * m + 2) 2 <;> rfl
    rw [hm1_next, hstep1, Bool.not_not]
  refine ⟨⟨M₀, hrel⟩, fun hep2 => ?_⟩
  have hfixed : ∃ M₁ : Nat, ∀ m : Nat, M₁ ≤ m →
      ∀ r : Nat, r < 3 → r ≠ 0 → cell (T + 3 * m + r) (-1) = cell (T + 3 * M₁ + r) (-1) := by
    refine ⟨M₀, fun m hm r hr hne => ?_⟩
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · rw [hcomp (T + 3 * m + 1) (by dsimp [M₀] at hm; omega),
          hcomp (T + 3 * M₀ + 1) (by dsimp [M₀]; omega),
          (hs1 (T + 3 * m + 1) (by dsimp [M₀] at hm; omega)).1 (by omega),
          (hs1 (T + 3 * M₀ + 1) (by dsimp [M₀]; omega)).1 (by omega)]
    · rw [hcomp (T + 3 * m + 2) (by dsimp [M₀] at hm; omega),
          hcomp (T + 3 * M₀ + 2) (by dsimp [M₀]; omega),
          (hs1 (T + 3 * m + 2) (by dsimp [M₀] at hm; omega)).2 (by omega),
          (hs1 (T + 3 * M₀ + 2) (by dsimp [M₀]; omega)).2 (by omega)]
  have hc_per : ∀ t : Nat, T ≤ t → center (t + 3) = center t := by
    intro t ht
    show cell (t + 3) 0 = cell t 0
    rw [h (t + 3) (by omega), h t ht, wordAt3_011, wordAt3_011,
        show (t + 3 - T) % 3 = (t - T) % 3 by omega]
  obtain ⟨Ts, Ps, hPs, hps⟩ := hep2
  have hshift : EventuallyPeriodic (fun m => cell (T + 3 * m + 0) (-1)) := by
    let g : Nat → Bool := fun n => cell (T + 3 * n + 0) (-1)
    change EventuallyPeriodic g
    rw [← eventuallyPeriodic_shift_iff 1]
    refine ⟨max M₀ Ts, Ps, hPs, fun m hm => ?_⟩
    dsimp only [g]
    simp only [Nat.add_zero]
    have hp := hps m (by omega)
    dsimp only at hp
    rw [show m + Ps + 1 = (m + Ps) + 1 by omega, hrel (m + Ps) (by omega), hrel m (by omega), hp]
  exact cell_neg1_subseq_not_ep T 3 0 (by decide) hfixed hc_per hshift

/-- If the center column has period `3` from `T` onward, there exists a single phase `φ < 3` whose
`1`-in-`3` subsequence `m ↦ cell (T + 3 * m + φ) 2` at non-adjacent eastern column `+2` is not
eventually periodic. -/
theorem center_period_three_eastern_col2_phase_aperiodic (T : Nat)
    (hper : ∀ t : Nat, T ≤ t → center (t + 3) = center t) :
    ∃ φ : Nat, φ < 3 ∧ ¬ EventuallyPeriodic (fun m => cell (T + 3 * m + φ) 2) := by
  rcases normalize_period_three hper with ⟨T', hTT', h001⟩ | ⟨T', hTT', h011⟩
  · have hnot := (eastern_col2_relay_001 T' h001).2
    let φ := (T' - T) % 3
    let q := (T' - T) / 3
    refine ⟨φ, by dsimp [φ]; omega, fun hep => hnot ?_⟩
    let g : Nat → Bool := fun n => cell (T + 3 * n + φ) 2
    have hrew : (fun m => cell (T' + 3 * m) 2) = (fun m => g (m + q)) := by
      funext m; dsimp [g, φ, q]; congr 1; omega
    rw [hrew, eventuallyPeriodic_shift_iff q]
    exact hep
  · have hnot := (eastern_col2_relay_011 T' h011).2
    let φ := (T' + 2 - T) % 3
    let q := (T' + 2 - T) / 3
    refine ⟨φ, by dsimp [φ]; omega, fun hep => hnot ?_⟩
    let g : Nat → Bool := fun n => cell (T + 3 * n + φ) 2
    have hrew : (fun m => cell (T' + 3 * m + 2) 2) = (fun m => g (m + q)) := by
      funext m; dsimp [g, φ, q]; congr 1; omega
    rw [hrew, eventuallyPeriodic_shift_iff q]
    exact hep

/-- If the center column is `0011`-periodic from `T`:
1. `(cell (T + 4m) 1 || cell (T + 4m) 2) = true` for all large `m`, forcing infinitely many
   phase-`0` black ticks `cell (T + 4m) 2 = true` at eastern column `+2`;
2. `cell (T + 4(m + 1)) (-1) = !cell (T + 4m + 3) 2` for all large `m`, forcing the sparse
   `1`-in-`4` phase-`3` subsequence of eastern column `+2` to be non-eventually-periodic. -/
theorem eastern_col2_relay_and_gate_0011 (T : Nat)
    (h : ∀ t : Nat, T ≤ t → cell t 0 = wordAt w0011 (t - T)) :
    (∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      (cell (T + 4 * m) 1 || cell (T + 4 * m) 2) = true ∧
      cell (T + 4 * (m + 1)) (-1) = !cell (T + 4 * m + 3) 2) ∧
    (∀ N : Nat, ∃ m : Nat, N ≤ m ∧ cell (T + 4 * m) 2 = true) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 3) 2) := by
  have hexp : ∀ t : Nat, T ≤ t → cell t 0 = decide (2 ≤ (t - T) % 4) := by
    intro t ht; rw [h t ht, wordAt_0011]
  obtain ⟨T', hT', hskel⟩ := skeleton_0011_explicit T hexp
  let M₀ := (T' - T) + 1
  have hgate_rel : ∀ m : Nat, M₀ ≤ m →
      (cell (T + 4 * m) 1 || cell (T + 4 * m) 2) = true ∧
      cell (T + 4 * (m + 1)) (-1) = !cell (T + 4 * m + 3) 2 := by
    intro m hm
    have ht0 : T' ≤ T + 4 * m := by dsimp [M₀] at hm; omega
    refine ⟨?_, ?_⟩
    · have hc1_1 : cell (T + 4 * m + 1) 1 = true :=
        ((hskel (T + 4 * m + 1) (by omega)).2.1 (by omega)).1
      have hc0_0 : cell (T + 4 * m) 0 = false := by
        rw [hexp (T + 4 * m) (by omega), show (T + 4 * m - T) % 4 = 0 by omega]; decide
      show (cell (T + 4 * m) 1 || cell (T + 4 * m) 2) = true
      have hstep : cell (T + 4 * m + 1) 1 =
          xor (cell (T + 4 * m) 0) (cell (T + 4 * m) 1 || cell (T + 4 * m) 2) := rfl
      rw [hc0_0, Bool.false_xor] at hstep
      exact hstep.symm.trans hc1_1
    · have hc1_3 : cell (T + 4 * m + 3) 1 = false :=
        ((hskel (T + 4 * m + 3) (by omega)).2.2.2 (by omega)).1
      have hc0_3 : cell (T + 4 * m + 3) 0 = true := by
        rw [hexp (T + 4 * m + 3) (by omega), show (T + 4 * m + 3 - T) % 4 = 3 by omega]; decide
      have hm1_4 : cell (T + 4 * (m + 1)) (-1) = cell (T + 4 * (m + 1)) 1 :=
        (hskel (T + 4 * (m + 1)) (by omega)).1 (by omega)
      have hstep : cell (T + 4 * (m + 1)) 1 = !cell (T + 4 * m + 3) 2 := by
        rw [show T + 4 * (m + 1) = (T + 4 * m + 3) + 1 by omega]
        show rule (cell (T + 4 * m + 3) 0) (cell (T + 4 * m + 3) 1) (cell (T + 4 * m + 3) 2) = _
        rw [hc0_3, hc1_3]; cases cell (T + 4 * m + 3) 2 <;> rfl
      rw [hm1_4, hstep]
  have hfixed : ∃ M₁ : Nat, ∀ m : Nat, M₁ ≤ m →
      ∀ r : Nat, r < 4 → r ≠ 0 → cell (T + 4 * m + r) (-1) = cell (T + 4 * M₁ + r) (-1) := by
    refine ⟨M₀, fun m hm r hr hne => ?_⟩
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
    · rw [((hskel (T + 4 * m + 1) (by dsimp [M₀] at hm; omega)).2.1 (by omega)).2,
          ((hskel (T + 4 * M₀ + 1) (by dsimp [M₀]; omega)).2.1 (by omega)).2]
    · rw [((hskel (T + 4 * m + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2,
          ((hskel (T + 4 * M₀ + 2) (by dsimp [M₀]; omega)).2.2.1 (by omega)).2]
    · rw [((hskel (T + 4 * m + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2,
          ((hskel (T + 4 * M₀ + 3) (by dsimp [M₀]; omega)).2.2.2 (by omega)).2]
  have hc_per : ∀ t : Nat, T ≤ t → center (t + 4) = center t := by
    intro t ht
    show cell (t + 4) 0 = cell t 0
    rw [hexp (t + 4) (by omega), hexp t ht, show (t + 4 - T) % 4 = (t - T) % 4 by omega]
  have hnot_m1 : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 0) (-1)) :=
    cell_neg1_subseq_not_ep T 4 0 (by decide) hfixed hc_per
  refine ⟨⟨M₀, hgate_rel⟩, ?_, ?_⟩
  · intro N
    refine Classical.byContradiction fun hno => ?_
    have hall0 : ∀ m : Nat, max N M₀ ≤ m → cell (T + 4 * m + 0) (-1) = true := by
      intro m hm
      simp only [Nat.add_zero]
      have h2f : cell (T + 4 * m) 2 = false := by
        cases hs : cell (T + 4 * m) 2
        · rfl
        · exact absurd ⟨m, by omega, hs⟩ hno
      have hg := (hgate_rel m (by omega)).1
      rw [h2f, Bool.or_false] at hg
      rw [(hskel (T + 4 * m) (by dsimp [M₀] at hm; omega)).1 (by omega)]
      exact hg
    exact hnot_m1 ⟨max N M₀, 1, by decide, fun m hm => by
      dsimp only; rw [hall0 (m + 1) (by omega), hall0 m hm]⟩
  · intro hep2
    obtain ⟨Ts, Ps, hPs, hps⟩ := eventuallyPeriodic_not_iff.2 hep2
    let g : Nat → Bool := fun n => cell (T + 4 * n + 0) (-1)
    have hg_ep : EventuallyPeriodic g := by
      rw [← eventuallyPeriodic_shift_iff 1]
      refine ⟨max M₀ Ts, Ps, hPs, fun m hm => ?_⟩
      dsimp only [g]
      simp only [Nat.add_zero]
      have hp := hps m (by omega)
      dsimp only at hp
      rw [show m + Ps + 1 = (m + Ps) + 1 by omega, (hgate_rel (m + Ps) (by omega)).2,
          (hgate_rel m (by omega)).2, hp]
    exact hnot_m1 hg_ep

/-- If the center column is `0001`-periodic from `T`:
1. `cell (T + 4m + 1) (-1) = cell (T + 4m) 2` and `cell (T + 4(m + 1)) 2 = !cell (T + 4m + 3) 3`
   for all large `m`;
2. Both sparse `1`-in-`4` subsequences `m ↦ cell (T + 4m) 2` (eastern column `+2`) and
   `m ↦ cell (T + 4m + 3) 3` (eastern column `+3`) are non-eventually-periodic;
3. Phase `3` of eastern column `+3` never repeats `false` across consecutive blocks
   (`cell (T + 4m + 3) 3 = false → cell (T + 4(m + 1) + 3) 3 = true`). -/
theorem eastern_col2_col3_relay_0001 (T : Nat)
    (h : ∀ t : Nat, T ≤ t → cell t 0 = wordAt w0001 (t - T)) :
    (∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m →
      cell (T + 4 * m + 1) (-1) = cell (T + 4 * m) 2 ∧
      cell (T + 4 * (m + 1)) 2 = !cell (T + 4 * m + 3) 3 ∧
      (cell (T + 4 * m + 3) 3 = false → cell (T + 4 * (m + 1) + 3) 3 = true)) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + 4 * m) 2) ∧
    ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 3) 3) := by
  have hexp : ∀ t : Nat, T ≤ t → cell t 0 = decide ((t - T) % 4 = 3) := by
    intro t ht; rw [h t ht, wordAt_0001]
  obtain ⟨T₁, hT₁, hskel⟩ := skeleton_0001_explicit T hexp
  obtain ⟨T₂, hT₂, hno11⟩ := no11_col_neg1_0001 T h
  let M₀ := (max T₁ T₂ - T) + 1
  have hrel2 : ∀ m : Nat, M₀ ≤ m → cell (T + 4 * m + 1) (-1) = cell (T + 4 * m) 2 := by
    intro m hm
    have ht0 : T₁ ≤ T + 4 * m := by dsimp [M₀] at hm; omega
    have hc1_0 : cell (T + 4 * m) 1 = false := (hskel (T + 4 * m) ht0).1 (by omega) |>.1
    have hc0_0 : cell (T + 4 * m) 0 = false := by
      rw [hexp (T + 4 * m) (by omega), show (T + 4 * m - T) % 4 = 0 by omega]; decide
    have hm1_1 : cell (T + 4 * m + 1) (-1) = cell (T + 4 * m + 1) 1 :=
      ((hskel (T + 4 * m + 1) (by omega)).2.1 (by omega)).2
    have hstep1 : cell (T + 4 * m + 1) 1 = cell (T + 4 * m) 2 := by
      show rule (cell (T + 4 * m) 0) (cell (T + 4 * m) 1) (cell (T + 4 * m) 2) = _
      rw [hc0_0, hc1_0]; cases cell (T + 4 * m) 2 <;> rfl
    rw [hm1_1, hstep1]
  have hrel3 : ∀ m : Nat, M₀ ≤ m → cell (T + 4 * (m + 1)) 2 = !cell (T + 4 * m + 3) 3 := by
    intro m hm
    have ht3 : T₁ ≤ T + 4 * m + 3 := by dsimp [M₀] at hm; omega
    obtain ⟨hc1_3, hc2_3, _⟩ := (hskel (T + 4 * m + 3) ht3).2.2.2 (by omega)
    rw [show T + 4 * (m + 1) = (T + 4 * m + 3) + 1 by omega]
    show rule (cell (T + 4 * m + 3) 1) (cell (T + 4 * m + 3) 2) (cell (T + 4 * m + 3) 3) = _
    rw [hc1_3, hc2_3]; cases cell (T + 4 * m + 3) 3 <;> rfl
  have hno00_3 : ∀ m : Nat, M₀ ≤ m →
      cell (T + 4 * m + 3) 3 = false → cell (T + 4 * (m + 1) + 3) 3 = true := by
    intro m hm h3f
    have hm1_a : cell (T + 4 * (m + 1) + 1) (-1) = true := by
      rw [hrel2 (m + 1) (by omega), hrel3 m hm, h3f]; rfl
    have hm1_b : cell (T + 4 * (m + 2) + 1) (-1) = false := by
      have := hno11 (T + 4 * (m + 1) + 1) (by dsimp [M₀] at hm; omega) (by omega) hm1_a
      simpa [show (T + 4 * (m + 1) + 1) + 4 = T + 4 * (m + 2) + 1 by omega] using this
    rw [hrel2 (m + 2) (by omega), hrel3 (m + 1) (by omega)] at hm1_b
    revert hm1_b; cases cell (T + 4 * (m + 1) + 3) 3 <;> simp
  have hfixed : ∃ M₁ : Nat, ∀ m : Nat, M₁ ≤ m →
      ∀ r : Nat, r < 4 → r ≠ 1 → cell (T + 4 * m + r) (-1) = cell (T + 4 * M₁ + r) (-1) := by
    refine ⟨M₀, fun m hm r hr hne => ?_⟩
    rcases (by omega : r = 0 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
    · rw [((hskel (T + 4 * m + 0) (by dsimp [M₀] at hm; omega)).1 (by omega)).2.2,
          ((hskel (T + 4 * M₀ + 0) (by dsimp [M₀]; omega)).1 (by omega)).2.2]
    · rw [((hskel (T + 4 * m + 2) (by dsimp [M₀] at hm; omega)).2.2.1 (by omega)).2,
          ((hskel (T + 4 * M₀ + 2) (by dsimp [M₀]; omega)).2.2.1 (by omega)).2]
    · rw [((hskel (T + 4 * m + 3) (by dsimp [M₀] at hm; omega)).2.2.2 (by omega)).2.2,
          ((hskel (T + 4 * M₀ + 3) (by dsimp [M₀]; omega)).2.2.2 (by omega)).2.2]
  have hc_per : ∀ t : Nat, T ≤ t → center (t + 4) = center t := by
    intro t ht
    show cell (t + 4) 0 = cell t 0
    rw [hexp (t + 4) (by omega), hexp t ht, show (t + 4 - T) % 4 = (t - T) % 4 by omega]
  have hnot_m1 : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 1) (-1)) :=
    cell_neg1_subseq_not_ep T 4 1 (by decide) hfixed hc_per
  have hnot_col2 : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m) 2) := by
    rintro ⟨Ts, Ps, hPs, hps⟩
    refine hnot_m1 ⟨max M₀ Ts, Ps, hPs, fun m hm => ?_⟩
    dsimp only
    have hp := hps m (by omega)
    dsimp only at hp
    rw [hrel2 (m + Ps) (by omega), hrel2 m (by omega), hp]
  have hnot_col3 : ¬ EventuallyPeriodic (fun m => cell (T + 4 * m + 3) 3) := by
    intro hep3
    obtain ⟨Ts, Ps, hPs, hps⟩ := eventuallyPeriodic_not_iff.2 hep3
    let g : Nat → Bool := fun n => cell (T + 4 * n) 2
    have hg_ep : EventuallyPeriodic g := by
      rw [← eventuallyPeriodic_shift_iff 1]
      refine ⟨max M₀ Ts, Ps, hPs, fun m hm => ?_⟩
      dsimp only [g]
      have hp := hps m (by omega)
      dsimp only at hp
      rw [show m + Ps + 1 = (m + Ps) + 1 by omega, hrel3 (m + Ps) (by omega),
          hrel3 m (by omega), hp]
    exact hnot_col2 hg_ep
  exact ⟨⟨M₀, fun m hm => ⟨hrel2 m hm, hrel3 m hm, hno00_3 m hm⟩⟩, hnot_col2, hnot_col3⟩

end Ruliology.CellularAutomata.Rule30XorBoundaryBasinCollapse
