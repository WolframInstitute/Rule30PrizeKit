module

public import Ruliology.CellularAutomata.Rule30MaskedHeadComplexity

/-!
# Rule 30: opposite-wall sideways perturbations, sharp first-white bounds, and period-2 head lag

This module studies column `-1` (the head `head c s t = L c s t (-1)` from
`Rule30ConstantWallComplexity`) of the driven left half `Rule30DrivenLeft.L c s` under opposite and
periodic boundary drivers:

1. All-time sideways Cauchy realization (`sidewaysGrid`, `ofSideways`):
   - `sidewaysGrid w h d t` solves the left-permutivity recurrence from column `0` (`w`) and
     column `-1` (`h`) to every depth `d` and time `t`. This is the `Rule30DrivenLeft.L` form,
     for an arbitrary OR-gate boundary driver `w`, of the all-time realizations
     `Rule30Realization.realize` (full line), `Rule30ZeroBoundary.realization` (white wall), and
     `Rule30XorBoundaryLeftHalf.srealization` (additive XOR boundary input `J`), extending the
     finite-prefix constructions `Rule30DrivenLeft.exists_prefix` and
     `Rule30DrivenLeft.barrier_exists` (`L_ofSideways_eq_sidewaysGrid`, `head_ofSideways`).
   - `eq_sidewaysGrid_of_head_eq` identifies any trajectory matching `h` on `[0, n)` with
     `sidewaysGrid` on the triangle `d + r ≤ n` via
     `Rule30DrivenLeft.L_neg_eq_of_col_neg1_window_eq`, and `left_half_unique_of_head_eq` derives
     infinite-horizon spatial uniqueness on `p < 0` from
     `Rule30DrivenLeft.init_prefix_eq_iff_col_neg1_prefix_eq`.
   - `outer_cap_realizable` grafts an arbitrary prescribed spatial cap on `p < -n` onto
     `ofSideways`, extending `Rule30DrivenLeft.barrier_exists` from a single black edge cell to any
     prescribed outer profile beyond depth `n`.

2. Opposite-wall perturbation laws and parity-exact sharp first-white / divergence bounds:
   - `opposite_wall_xor_col_neg_two` and `opposite_wall_xor_col_neg_three`: when `c₂ r = !c₁ r`
     (`r ≤ n`) and the heads agree on `[0, n)`, column `-2` differs by `!head c₁ s₁ r`
     (`r + 1 < n`) and column `-3` differs by `xor (head c₁ s₁ r) (head c₁ s₁ (r + 1))`
     (`r + 2 < n`).
   - One-step `t = 0` absorption and depth-3 difference identity: when `w 0 = true`,
     `sidewaysGrid_absorb_at_wall_true` (`d ≥ 2` when `h₁, h₂` agree on `t ≥ 1` and
     `h₁ 1 = false`) and `sidewaysGrid_xor_at_wall_true_col_three` (when `h₁, h₂` agree on
     `t ≥ 1` and `h₁ 1 = true`, depth `d = 3` at `t = 0` differs by `xor (h₁ 0) (h₂ 0)`), plus dual
     head-true wall absorption `sidewaysGrid_absorb_at_head_true` (`d ≥ 1` when `h 0 = true` and
     `w₁, w₂` agree on `t ≥ 1`).
   - Sharp opposite-wall divergence bounds reusing `Rule30MaskedHeadComplexity.firstWhiteBound`
     and `Rule30MaskedHeadComplexity.exists_head_false_le`: for every driver `c` and every finite
     nonzero start `s` with leftmost black cell `-m` (`m > 0`), `head c s` hits `false` at some
     `t ≤ firstWhiteBound m`. Hence on any opposite-wall head agreement past
     `firstWhiteBound m + 1`, the triangle agreement that `Rule30ConstantWallComplexity.rows_agree`
     propagates fails at column `-2` at some time offset `r ≤ firstWhiteBound m`
     (`exists_col_neg_two_ne_of_opposite_wall`), the same start `s` driven by `c` and `!c` disagrees
     on `head` at some `t ≤ firstWhiteBound m + 1`
     (`exists_head_ne_of_complement_driver_same_start`, `head_ne_of_complement_driver_same_start`),
     and opposite-wall trajectories agreeing on `head` over `[0, n)` (`firstWhiteBound m + 1 < n`)
     cannot agree on `[-n, -1]` (`opposite_wall_starts_disagree_on_window`).
   - Exact all-`m`, all-driver sharpness (`sharpStart_first_white_exact`,
     `sharpStart_complement_disagree_exact`): the explicit start `sharpStart m` attains
     `firstWhiteBound m` for the first white head cell and `firstWhiteBound m + 1` for the first
     `c`-versus-`!c` head disagreement at every `m ≥ 1` (both odd and even) and every driver `c`.

3. Period-`P` and period-2 conditional cross-phase lag reduction:
   - `same_phase_bounded_lag_of_eventually_periodic`: for any eventually `P`-periodic driver,
     same-phase head repeats (`i % P = j % P`) with bounded slack have bounded lag via
     `Rule30ConstantWallComplexity.bounded_lag_of_wall` (beside
     `Rule30ChiralVacuumDuality.return_barrier`, which gives the explicit aligned-phase repeat
     length bound `k < W + t + τ`).
   - `CrossPhaseBoundedLag` and `OddLagBounded` (both open): the period-2 complexity bounds in
     this section are conditional on `CrossPhaseBoundedLag` or `OddLagBounded`; assuming bounded
     lag on cross-phase (or odd-lag for `altWall`) repeats yields unbounded additive excess
     `n + K < factorCount (head c s) n`
     (`head_complexity_of_eventually_periodic_and_cross_phase_lag`,
     `altWall_head_complexity_of_odd_lag_bounded`,
     `eventually_altWall_head_complexity_of_odd_lag_bounded`,
     `altWall_head_not_bounded_excess_of_odd_lag_bounded`,
     `altWall_head_not_sturmian_of_odd_lag_bounded`).

Scope note: `Rule30OrbitWords.periodic_wall_gap` establishes `Packed` linear factor growth for
aligned `P`-tick blocks (`packets (head wall s) t P`) at aligned phases, rather than binary
factor-complexity excess `factorCount (head wall s) n - n → ∞` of the ungrouped binary head stream
for `P ≥ 2`. Section 3's period-2 binary complexity bounds remain conditional on the open
hypotheses `CrossPhaseBoundedLag` / `OddLagBounded`; binary head factor-complexity excess next to a
wall of period `≥ 2` without assuming `OddLagBounded` and Rule 30 Prize Problems 1, 2, and 3 remain
open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoWallComplexity

open Rule30Jen (rule EventuallyPeriodic)
open Rule30DrivenLeft (L L_col0 L_succ L_zero L_add edge col_neg_one_not_periodic
  light_cone L_neg_eq_of_col_neg1_window_eq init_prefix_eq_iff_col_neg1_prefix_eq)
open Rule30ZeroWallDiagonals (factorCount complexity_of_bounded_lag)
open Rule30ConstantWallComplexity (head sideways bounded_lag_of_wall factorCount_shift_le)
open Rule30MaskedHeadComplexity (firstWhiteBound exists_head_false_le)

/-! ### Section 1: All-time sideways Cauchy realization and outer-cap grafting -/

/-- Sideways Cauchy grid reconstructed from wall `w` (depth `0`) and head `h` (depth `1`) via
Rule 30 left permutivity (the `Rule30DrivenLeft.L` OR-wall counterpart of
`Rule30XorBoundaryLeftHalf.srealization`). -/
def sidewaysGrid (w h : Nat → Bool) : Nat → Nat → Bool
  | 0, t => w t
  | 1, t => h t
  | d + 2, t =>
    xor (sidewaysGrid w h (d + 1) (t + 1))
      (sidewaysGrid w h (d + 1) t || sidewaysGrid w h d t)

/-- Left-half start configuration extracted from time `t = 0` of `sidewaysGrid w h`. -/
def ofSideways (w h : Nat → Bool) (p : Int) : Bool :=
  if p ≤ 0 then sidewaysGrid w h (-p).toNat 0 else false

private theorem rule_xor_cancel (a b c : Bool) : rule (xor a (b || c)) b c = a := by
  unfold rule
  cases a <;> cases b <;> cases c <;> rfl

/-- Evolving `ofSideways w h` under driver `w` reproduces `sidewaysGrid w h` at every depth `d`
and time `t`. -/
theorem L_ofSideways_eq_sidewaysGrid (w h : Nat → Bool) :
    ∀ (t d : Nat), L w (ofSideways w h) t (-(d : Int)) = sidewaysGrid w h d t
  | 0, 0 => by
    rw [show -((0 : Nat) : Int) = 0 by omega, L_col0]
    rfl
  | 0, d + 1 => by
    rw [L_zero (by omega)]
    unfold ofSideways
    have hle : -((d + 1 : Nat) : Int) ≤ 0 := by omega
    have hto : (-(-((d + 1 : Nat) : Int))).toNat = d + 1 := by omega
    simp only [hle, ↓reduceIte, hto]
  | t + 1, 0 => by
    rw [show -((0 : Nat) : Int) = 0 by omega, L_col0]
    rfl
  | t + 1, d + 1 => by
    rw [L_succ (by omega),
      show -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) by omega,
      show -((d + 1 : Nat) : Int) + 1 = -(d : Int) by omega,
      L_ofSideways_eq_sidewaysGrid w h t (d + 2),
      L_ofSideways_eq_sidewaysGrid w h t (d + 1),
      L_ofSideways_eq_sidewaysGrid w h t d]
    exact rule_xor_cancel _ _ _

/-- All-time realization: `ofSideways w h` driven by `w` has head `h` at every step (the
`Rule30DrivenLeft.L` counterpart of `Rule30XorBoundaryLeftHalf.srealization`). -/
theorem head_ofSideways (w h : Nat → Bool) (t : Nat) :
    head w (ofSideways w h) t = h t := by
  unfold head
  simpa [sidewaysGrid] using L_ofSideways_eq_sidewaysGrid w h t 1

/-- Light-cone agreement with `sidewaysGrid`: if `head c s` matches `h` on `[0, n)`, then
`L c s r (-d)` equals `sidewaysGrid c h d r` on the triangle `d + r ≤ n`, derived directly from
`Rule30DrivenLeft.L_neg_eq_of_col_neg1_window_eq`. -/
theorem eq_sidewaysGrid_of_head_eq {c : Nat → Bool} {s : Int → Bool} {h : Nat → Bool} {n : Nat}
    (hhead : ∀ r, r < n → head c s r = h r) :
    ∀ d r, d + r ≤ n → L c s r (-(d : Int)) = sidewaysGrid c h d r
  | 0, r, _ => by
    rw [show -((0 : Nat) : Int) = 0 by omega, L_col0]
    rfl
  | d + 1, r, hdr => by
    have hwin := L_neg_eq_of_col_neg1_window_eq c s (ofSideways c h) d r
      (fun k _ hk2 => by
        change head c s k = head c (ofSideways c h) k
        rw [hhead k (by omega), head_ofSideways])
    rw [show -((d + 1 : Nat) : Int) = -(d : Int) - 1 by omega, hwin,
      show -(d : Int) - 1 = -((d + 1 : Nat) : Int) by omega]
    exact L_ofSideways_eq_sidewaysGrid c h r (d + 1)

/-- Infinite-horizon uniqueness on `p < 0`, derived directly from
`Rule30DrivenLeft.init_prefix_eq_iff_col_neg1_prefix_eq`. -/
theorem left_half_unique_of_head_eq {w : Nat → Bool} {s₁ s₂ : Int → Bool}
    (hhead : ∀ t, head w s₁ t = head w s₂ t) :
    ∀ d : Nat, 1 ≤ d → s₁ (-(d : Int)) = s₂ (-(d : Int)) := by
  intro d hd
  have hpre := (init_prefix_eq_iff_col_neg1_prefix_eq w s₁ s₂ (d - 1)).mpr
    (fun k _ => hhead k) (d - 1) (Nat.le_refl _)
  rwa [show -((d - 1 : Nat) : Int) - 1 = -(d : Int) by omega] at hpre

private theorem head_eq_of_start_eq_on {w : Nat → Bool} {s₁ s₂ : Int → Bool} {n : Nat}
    (h : ∀ p : Int, -(n : Int) ≤ p → p < 0 → s₁ p = s₂ p) :
    ∀ r, r < n → head w s₁ r = head w s₂ r := by
  intro r hr
  exact light_cone (c := w) (k := r) (fun p hp1 hp2 => h p (by omega) hp2)
    r (Nat.le_refl r) (-1) (by omega) (by omega)

/-- Outer-cap realizability (extending `Rule30DrivenLeft.barrier_exists` to an arbitrary outer
profile): for any driver `w`, target head `h`, length `n`, outer width `W₂ > n`, and cap `cap`
with leftmost black cell `-W₂`, grafting `cap` below `-n` onto `ofSideways w h` yields a finite
nonzero start `s₂` matching `cap` on all `p < -n` whose head under `w` matches `h` on `[0, n)`. -/
theorem outer_cap_realizable
    (w h : Nat → Bool) (n W₂ : Nat) (hW : n < W₂)
    (cap : Int → Bool)
    (hcap0 : ∀ p : Int, p < -(W₂ : Int) → cap p = false)
    (hcap1 : cap (-(W₂ : Int)) = true) :
    ∃ s₂ : Int → Bool,
      (∀ p : Int, p < -(W₂ : Int) → s₂ p = false) ∧
      s₂ (-(W₂ : Int)) = true ∧
      (∀ p : Int, p < -(n : Int) → s₂ p = cap p) ∧
      (∀ r, r < n → head w s₂ r = h r) := by
  let sBase : Int → Bool := ofSideways w h
  let s₂ : Int → Bool := fun p => if -(n : Int) ≤ p then sBase p else cap p
  refine ⟨s₂, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hnot : ¬ (-(n : Int) ≤ p) := by omega
    simp only [s₂, hnot, ↓reduceIte]
    exact hcap0 p hp
  · have hnot : ¬ (-(n : Int) ≤ -(W₂ : Int)) := by omega
    simp only [s₂, hnot, ↓reduceIte]
    exact hcap1
  · intro p hp
    have hnot : ¬ (-(n : Int) ≤ p) := by omega
    simp only [s₂, hnot, ↓reduceIte]
  · intro r hr
    have hloc := head_eq_of_start_eq_on (w := w) (s₁ := s₂) (s₂ := sBase) (n := n)
      (fun p hp1 _ => by simp only [s₂, hp1, ↓reduceIte]) r hr
    rw [hloc]
    exact head_ofSideways w h r

/-! ### Section 2: Opposite-wall perturbation laws and parity-exact sharp divergence bounds -/

private theorem xor_sideways_neg_two_bool (h1 h0 w0 : Bool) :
    xor (xor h1 (h0 || w0)) (xor h1 (h0 || !w0)) = !h0 := by
  cases h1 <;> cases h0 <;> cases w0 <;> rfl

private theorem xor_sideways_neg_three_bool (h2 h1 h0 w1 w0 : Bool) :
    xor
      (xor (xor h2 (h1 || w1)) ((xor h1 (h0 || w0)) || h0))
      (xor (xor h2 (h1 || !w1)) ((xor h1 (h0 || !w0)) || h0)) =
    xor h0 h1 := by
  cases h2 <;> cases h1 <;> cases h0 <;> cases w1 <;> cases w0 <;> rfl

/-- Closed-form opposite-wall perturbation at column `-2`: when `c₂ r = !c₁ r` (`r ≤ n`) and the
heads agree on `[0, n)`, column `-2` at time `r` (`r + 1 < n`) differs by `!head c₁ s₁ r`. -/
theorem opposite_wall_xor_col_neg_two {c₁ c₂ : Nat → Bool} {s₁ s₂ : Int → Bool} {n : Nat}
    (hwall : ∀ r, r ≤ n → c₂ r = !c₁ r)
    (hhead : ∀ r, r < n → head c₁ s₁ r = head c₂ s₂ r) :
    ∀ r, r + 1 < n → xor (L c₁ s₁ r (-2)) (L c₂ s₂ r (-2)) = !head c₁ s₁ r := by
  intro r hr
  have hs1 := sideways (c := c₁) (s := s₁) 0 r
  have hs2 := sideways (c := c₂) (s := s₂) 0 r
  simp only [show -((0 + 2 : Nat) : Int) = -2 by omega,
    show -((0 + 1 : Nat) : Int) = -1 by omega,
    show -((0 : Nat) : Int) = 0 by omega, L_col0] at hs1 hs2
  rw [hs1, hs2, show L c₁ s₁ (r + 1) (-1) = head c₁ s₁ (r + 1) from rfl,
    show L c₁ s₁ r (-1) = head c₁ s₁ r from rfl,
    show L c₂ s₂ (r + 1) (-1) = head c₂ s₂ (r + 1) from rfl,
    show L c₂ s₂ r (-1) = head c₂ s₂ r from rfl,
    ← hhead (r + 1) hr, ← hhead r (by omega), hwall r (by omega)]
  exact xor_sideways_neg_two_bool _ _ _

/-- Closed-form opposite-wall perturbation at column `-3`: when `c₂ r = !c₁ r` (`r ≤ n`) and the
heads agree on `[0, n)`, column `-3` at time `r` (`r + 2 < n`) differs by
`xor (head c₁ s₁ r) (head c₁ s₁ (r + 1))`. -/
theorem opposite_wall_xor_col_neg_three {c₁ c₂ : Nat → Bool} {s₁ s₂ : Int → Bool} {n : Nat}
    (hwall : ∀ r, r ≤ n → c₂ r = !c₁ r)
    (hhead : ∀ r, r < n → head c₁ s₁ r = head c₂ s₂ r) :
    ∀ r, r + 2 < n →
      xor (L c₁ s₁ r (-3)) (L c₂ s₂ r (-3)) = xor (head c₁ s₁ r) (head c₁ s₁ (r + 1)) := by
  intro r hr
  have h3a := sideways (c := c₁) (s := s₁) 1 r
  have h3b := sideways (c := c₂) (s := s₂) 1 r
  have h2a0 := sideways (c := c₁) (s := s₁) 0 r
  have h2b0 := sideways (c := c₂) (s := s₂) 0 r
  have h2a1 := sideways (c := c₁) (s := s₁) 0 (r + 1)
  have h2b1 := sideways (c := c₂) (s := s₂) 0 (r + 1)
  simp only [show -((1 + 2 : Nat) : Int) = -3 by omega,
    show -((1 + 1 : Nat) : Int) = -2 by omega,
    show -((0 + 1 : Nat) : Int) = -1 by omega,
    show -((0 : Nat) : Int) = 0 by omega, L_col0] at h3a h3b h2a0 h2b0 h2a1 h2b1
  rw [h3a, h3b, h2a0, h2b0, h2a1, h2b1]
  rw [show L c₁ s₁ (r + 1 + 1) (-1) = head c₁ s₁ (r + 2) from rfl,
    show L c₁ s₁ (r + 1) (-1) = head c₁ s₁ (r + 1) from rfl,
    show L c₁ s₁ r (-1) = head c₁ s₁ r from rfl,
    show L c₂ s₂ (r + 1 + 1) (-1) = head c₂ s₂ (r + 2) from rfl,
    show L c₂ s₂ (r + 1) (-1) = head c₂ s₂ (r + 1) from rfl,
    show L c₂ s₂ r (-1) = head c₂ s₂ r from rfl,
    ← hhead (r + 2) hr, ← hhead (r + 1) (by omega), ← hhead r (by omega),
    hwall (r + 1) (by omega), hwall r (by omega)]
  exact xor_sideways_neg_three_bool _ _ _ _ _

private theorem sidewaysGrid_eq_of_ge_one {w₁ w₂ h₁ h₂ : Nat → Bool}
    (hw : ∀ t, 1 ≤ t → w₁ t = w₂ t) (hh : ∀ t, 1 ≤ t → h₁ t = h₂ t) :
    ∀ d t, 1 ≤ t → sidewaysGrid w₁ h₁ d t = sidewaysGrid w₂ h₂ d t
  | 0, t, ht => hw t ht
  | 1, t, ht => hh t ht
  | d + 2, t, ht => by
    simp only [sidewaysGrid]
    rw [sidewaysGrid_eq_of_ge_one hw hh (d + 1) (t + 1) (by omega),
      sidewaysGrid_eq_of_ge_one hw hh (d + 1) t ht,
      sidewaysGrid_eq_of_ge_one hw hh d t ht]

private theorem sidewaysGrid_absorb_at_wall_true_col_two (w h₁ h₂ : Nat → Bool)
    (hw : w 0 = true) (h1 : h₁ 1 = h₂ 1) :
    sidewaysGrid w h₁ 2 0 = sidewaysGrid w h₂ 2 0 := by
  simp [sidewaysGrid, hw, h1]

/-- One-step true-wall pre-collision absorption for all depths `d ≥ 2`: when `w 0 = true`,
`h₁ 1 = false` (forcing depth `2` at `t = 0` to be `true`, shielding depth `3` from `h₁ 0`),
and `h₁ t = h₂ t` for all `t ≥ 1`, `sidewaysGrid w h₁ d 0 = sidewaysGrid w h₂ d 0` (`d ≥ 2`). -/
theorem sidewaysGrid_absorb_at_wall_true (w h₁ h₂ : Nat → Bool)
    (hw : w 0 = true) (hh1 : h₁ 1 = false) (hagree : ∀ t, 1 ≤ t → h₁ t = h₂ t) :
    ∀ d, 2 ≤ d → sidewaysGrid w h₁ d 0 = sidewaysGrid w h₂ d 0 := by
  have hge := sidewaysGrid_eq_of_ge_one (w₁ := w) (w₂ := w) (h₁ := h₁) (h₂ := h₂)
    (fun _ _ => rfl) hagree
  have h2a : sidewaysGrid w h₁ 2 0 = true := by simp [sidewaysGrid, hw, hh1]
  have h2b : sidewaysGrid w h₂ 2 0 = true := by
    rw [← sidewaysGrid_absorb_at_wall_true_col_two w h₁ h₂ hw (hagree 1 (Nat.le_refl 1)), h2a]
  have h3 : sidewaysGrid w h₁ 3 0 = sidewaysGrid w h₂ 3 0 := by
    show xor (sidewaysGrid w h₁ 2 1) (sidewaysGrid w h₁ 2 0 || sidewaysGrid w h₁ 1 0) =
      xor (sidewaysGrid w h₂ 2 1) (sidewaysGrid w h₂ 2 0 || sidewaysGrid w h₂ 1 0)
    rw [hge 2 1 (Nat.le_refl 1), h2a, h2b]
    simp
  have pair : ∀ k,
      sidewaysGrid w h₁ (k + 2) 0 = sidewaysGrid w h₂ (k + 2) 0 ∧
      sidewaysGrid w h₁ (k + 3) 0 = sidewaysGrid w h₂ (k + 3) 0 := by
    intro k
    induction k with
    | zero => exact ⟨h2a.trans h2b.symm, h3⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show xor (sidewaysGrid w h₁ (k + 3) 1)
          (sidewaysGrid w h₁ (k + 3) 0 || sidewaysGrid w h₁ (k + 2) 0) =
        xor (sidewaysGrid w h₂ (k + 3) 1)
          (sidewaysGrid w h₂ (k + 3) 0 || sidewaysGrid w h₂ (k + 2) 0)
      rw [hge (k + 3) 1 (Nat.le_refl 1), ih.2, ih.1]
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact (pair k).1

/-- Depth-`3` difference identity when `h₁ 1 = true`: if `w 0 = true`, `h₁ 1 = true`, and
`h₁, h₂` agree on all `t ≥ 1`, then `sidewaysGrid w h₁ 3 0` and `sidewaysGrid w h₂ 3 0` differ
by `xor (h₁ 0) (h₂ 0)` (so `h₁ 1 = false` in `sidewaysGrid_absorb_at_wall_true` is necessary). -/
theorem sidewaysGrid_xor_at_wall_true_col_three (w h₁ h₂ : Nat → Bool)
    (hw : w 0 = true) (hh1 : h₁ 1 = true) (hagree : ∀ t, 1 ≤ t → h₁ t = h₂ t) :
    xor (sidewaysGrid w h₁ 3 0) (sidewaysGrid w h₂ 3 0) = xor (h₁ 0) (h₂ 0) := by
  have hge := sidewaysGrid_eq_of_ge_one (w₁ := w) (w₂ := w) (h₁ := h₁) (h₂ := h₂)
    (fun _ _ => rfl) hagree
  have hh2 : h₂ 1 = true := by rw [← hagree 1 (Nat.le_refl 1), hh1]
  have h2a : sidewaysGrid w h₁ 2 0 = false := by simp [sidewaysGrid, hw, hh1]
  have h2b : sidewaysGrid w h₂ 2 0 = false := by simp [sidewaysGrid, hw, hh2]
  have hexp1 : sidewaysGrid w h₁ 3 0 = xor (sidewaysGrid w h₁ 2 1) (h₁ 0) := by
    show xor (sidewaysGrid w h₁ 2 1) (sidewaysGrid w h₁ 2 0 || sidewaysGrid w h₁ 1 0) = _
    rw [h2a]; rfl
  have hexp2 : sidewaysGrid w h₂ 3 0 = xor (sidewaysGrid w h₂ 2 1) (h₂ 0) := by
    show xor (sidewaysGrid w h₂ 2 1) (sidewaysGrid w h₂ 2 0 || sidewaysGrid w h₂ 1 0) = _
    rw [h2b]; rfl
  rw [hexp1, hexp2, ← hge 2 1 (Nat.le_refl 1)]
  cases sidewaysGrid w h₁ 2 1 <;> cases h₁ 0 <;> cases h₂ 0 <;> rfl

/-- Dual one-step head-true wall absorption: when `h 0 = true` and `w₁, w₂` agree on all `t ≥ 1`,
changing `w 0` does not change `sidewaysGrid w h d 0` at any depth `d ≥ 1`. -/
theorem sidewaysGrid_absorb_at_head_true (w₁ w₂ h : Nat → Bool)
    (hh : h 0 = true) (hw : ∀ t, 1 ≤ t → w₁ t = w₂ t) :
    ∀ d, 1 ≤ d → sidewaysGrid w₁ h d 0 = sidewaysGrid w₂ h d 0 := by
  have hge := sidewaysGrid_eq_of_ge_one hw (h₁ := h) (h₂ := h) (fun _ _ => rfl)
  have h1 : sidewaysGrid w₁ h 1 0 = sidewaysGrid w₂ h 1 0 := rfl
  have h2 : sidewaysGrid w₁ h 2 0 = sidewaysGrid w₂ h 2 0 := by simp [sidewaysGrid, hh]
  have pair : ∀ k,
      sidewaysGrid w₁ h (k + 1) 0 = sidewaysGrid w₂ h (k + 1) 0 ∧
      sidewaysGrid w₁ h (k + 2) 0 = sidewaysGrid w₂ h (k + 2) 0 := by
    intro k
    induction k with
    | zero => exact ⟨h1, h2⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show xor (sidewaysGrid w₁ h (k + 2) 1)
          (sidewaysGrid w₁ h (k + 2) 0 || sidewaysGrid w₁ h (k + 1) 0) =
        xor (sidewaysGrid w₂ h (k + 2) 1)
          (sidewaysGrid w₂ h (k + 2) 0 || sidewaysGrid w₂ h (k + 1) 0)
      rw [hge (k + 2) 1 (Nat.le_refl 1), ih.2, ih.1]
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  exact (pair k).1

/-- Breakdown of triangle agreement at column `-2` across opposite wall phases: whenever `(c₁, s₁)`
(finite nonzero start at `-m`) and `(c₂, s₂)` have opposite walls `c₂ r = !c₁ r` (`r ≤ n`) and
agreeing heads on `[0, n)` with `firstWhiteBound m + 1 < n`, the triangle agreement that
`Rule30ConstantWallComplexity.rows_agree` propagates under agreeing walls fails at column `-2` at
some time offset `r ≤ firstWhiteBound m`. -/
theorem exists_col_neg_two_ne_of_opposite_wall
    {c₁ c₂ : Nat → Bool} {s₁ s₂ : Int → Bool} {m n : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s₁ p = false) (hs1 : s₁ (-(m : Int)) = true)
    (hm : 0 < m) (hn : firstWhiteBound m + 1 < n)
    (hwall : ∀ r, r ≤ n → c₂ r = !c₁ r)
    (hhead : ∀ r, r < n → head c₁ s₁ r = head c₂ s₂ r) :
    ∃ r, r ≤ firstWhiteBound m ∧ head c₁ s₁ r = false ∧
      L c₁ s₁ r (-2) ≠ L c₂ s₂ r (-2) := by
  obtain ⟨r, hr, hfalse⟩ := exists_head_false_le (c := c₁) hs0 hs1 hm
  refine ⟨r, hr, hfalse, fun heq => ?_⟩
  have hxor := opposite_wall_xor_col_neg_two hwall hhead r (by omega)
  rw [heq, Bool.xor_self, hfalse] at hxor
  exact Bool.noConfusion hxor

private theorem rows_eq_on_of_head_all_true {c : Nat → Bool} {s : Int → Bool} {M : Nat}
    (htrue : ∀ t, t < M → head c s t = true) :
    ∀ t, t ≤ M → ∀ p : Int, p < 0 → L c s t p = L (fun k => !c k) s t p := by
  intro t
  induction t with
  | zero =>
    intro _ p hp
    rw [L_zero hp, L_zero hp]
  | succ t ih =>
    intro ht p hp
    have hprev := ih (by omega)
    rw [L_succ hp, L_succ hp, hprev (p - 1) (by omega), hprev p hp]
    by_cases hp1 : p + 1 < 0
    · rw [hprev (p + 1) hp1]
    · have hp0 : p = -1 := by omega
      subst hp0
      have hh1 : L c s t (-1) = true := htrue t (by omega)
      have hh2 : L (fun k => !c k) s t (-1) = true := by
        rw [← hprev (-1) (by omega)]; exact hh1
      rw [hh2]
      unfold rule
      simp

private theorem head_true_and_rows_eq_of_complement_agree {c : Nat → Bool} {s : Int → Bool}
    {N : Nat} (hagree : ∀ t, t ≤ N → head c s t = head (fun k => !c k) s t) :
    ∀ t, t < N →
      (∀ p : Int, p < 0 → L c s t p = L (fun k => !c k) s t p) ∧ head c s t = true := by
  have step : ∀ t, t < N →
      (∀ p : Int, p < 0 → L c s t p = L (fun k => !c k) s t p) →
      head c s t = true ∧
        ∀ p : Int, p < 0 → L c s (t + 1) p = L (fun k => !c k) s (t + 1) p := by
    intro t ht hrow
    have hxor : xor (L c s t (-2)) (L (fun k => !c k) s t (-2)) = !head c s t :=
      opposite_wall_xor_col_neg_two (c₁ := c) (c₂ := fun k => !c k) (s₁ := s) (s₂ := s)
        (n := N + 1) (fun _ _ => rfl) (fun r hr => hagree r (by omega)) t (by omega)
    rw [hrow (-2) (by omega), Bool.xor_self] at hxor
    have htrue : head c s t = true := by
      cases hh : head c s t
      · rw [hh] at hxor; exact Bool.noConfusion hxor
      · rfl
    refine ⟨htrue, fun p hp => ?_⟩
    rw [L_succ hp, L_succ hp, hrow (p - 1) (by omega), hrow p hp]
    by_cases hp1 : p + 1 < 0
    · rw [hrow (p + 1) hp1]
    · have hp0 : p = -1 := by omega
      subst hp0
      have hneg1 : L (fun k => !c k) s t (-1) = true := by
        rw [← hrow (-1) (by omega)]; exact htrue
      rw [hneg1]
      unfold rule
      simp
  intro t
  induction t with
  | zero =>
    intro h0
    have hrow0 : ∀ p : Int, p < 0 → L c s 0 p = L (fun k => !c k) s 0 p := by
      intro p hp; rw [L_zero hp, L_zero hp]
    exact ⟨hrow0, (step 0 h0 hrow0).1⟩
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hnext := step t (by omega) hprev.1
    exact ⟨hnext.2, (step (t + 1) ht hnext.2).1⟩

/-- Parity-exact same-start opposite-driver head distinguishability: for any driver `c` and any
finite nonzero start `s` with leftmost black cell `-m` (`m > 0`), the heads under `c` and `!c`
from `s` disagree at some `t ≤ firstWhiteBound m + 1` (`m + 2` for odd `m`, `m` for even `m`). -/
theorem exists_head_ne_of_complement_driver_same_start {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    ∃ t, t ≤ firstWhiteBound m + 1 ∧ head c s t ≠ head (fun k => !c k) s t := by
  refine Classical.byContradiction fun hno => ?_
  have hagree : ∀ t, t ≤ firstWhiteBound m + 1 → head c s t = head (fun k => !c k) s t := by
    intro t ht
    refine Classical.byContradiction fun hne => hno ⟨t, ht, hne⟩
  have htrue : ∀ t, t ≤ firstWhiteBound m → head c s t = true :=
    fun t ht => (head_true_and_rows_eq_of_complement_agree hagree t (by omega)).2
  obtain ⟨t, ht, hfalse⟩ := exists_head_false_le (c := c) hs0 hs1 hm
  have := htrue t ht
  rw [this] at hfalse
  exact Bool.noConfusion hfalse

/-- Same-start opposite-driver head distinguishability for every driver `c` and finite nonzero start `s`. -/
theorem head_ne_of_complement_driver_same_start {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    ¬ ∀ t, head c s t = head (fun t => !c t) s t := by
  intro hall
  obtain ⟨t, _, hne⟩ := exists_head_ne_of_complement_driver_same_start (c := c) hs0 hs1 hm
  exact hne (hall t)

/-- Base-row non-agreement across opposite walls: if `s₁` has leftmost black cell `-m` (`m > 0`) and
`head c s₁` agrees with `head (!c) s₂` on `[0, n)` for `firstWhiteBound m + 1 < n`, then `s₁` and
`s₂` cannot agree on `[-n, -1]`. -/
theorem opposite_wall_starts_disagree_on_window {c : Nat → Bool} {s₁ s₂ : Int → Bool}
    {m n : Nat} (hs0 : ∀ p : Int, p < -(m : Int) → s₁ p = false)
    (hs1 : s₁ (-(m : Int)) = true) (hm : 0 < m) (hn : firstWhiteBound m + 1 < n)
    (hhead : ∀ r, r < n → head c s₁ r = head (fun k => !c k) s₂ r) :
    ¬ (∀ p : Int, -(n : Int) ≤ p → p < 0 → s₁ p = s₂ p) := by
  intro hstart
  obtain ⟨t, ht, hne⟩ := exists_head_ne_of_complement_driver_same_start (c := c) hs0 hs1 hm
  have hloc := head_eq_of_start_eq_on (w := fun k => !c k) hstart t (by omega)
  exact hne ((hhead t (by omega)).trans hloc.symm)

/-- Explicit finite nonzero start with leftmost black cell `-m` (`m ≥ 1`) attaining both
`firstWhiteBound m` and `firstWhiteBound m + 1` for every driver `c`. -/
def sharpStart (m : Nat) (p : Int) : Bool :=
  if p = -(m : Int) then true
  else if -(m : Int) < p ∧ p < 0 then decide ((-p).toNat % 2 = 1)
  else false

/-- `sharpStart m` has cell `-m` black and vanishes left of `-m`. -/
theorem sharpStart_edge (m : Nat) :
    (∀ p : Int, p < -(m : Int) → sharpStart m p = false) ∧
    sharpStart m (-(m : Int)) = true := by
  refine ⟨fun p hp => ?_, ?_⟩
  · unfold sharpStart
    have h1 : p ≠ -(m : Int) := by omega
    have h2 : ¬ (-(m : Int) < p ∧ p < 0) := by omega
    simp [h1, h2]
  · unfold sharpStart
    simp

private theorem sharpStart_neg (m d : Nat) (hd : 1 ≤ d) :
    sharpStart m (-(d : Int)) =
      if d = m then true else if d < m then decide (d % 2 = 1) else false := by
  unfold sharpStart
  by_cases hdm : d = m
  · subst hdm; simp
  · have hne : -(d : Int) ≠ -(m : Int) := by omega
    by_cases hlt : d < m
    · have hin : -(m : Int) < -(d : Int) ∧ -(d : Int) < 0 := by omega
      simp [hne, hdm, hin, hlt]
      omega
    · simp [hne, hdm, hlt]

private theorem sharpStart_triangle (c : Nat → Bool) {m : Nat} (hm : 0 < m) :
    ∀ t d, 1 ≤ d →
      (d + t ≤ firstWhiteBound m →
        L c (sharpStart m) t (-(d : Int)) = decide (d % 2 = 1)) ∧
      (d + t = firstWhiteBound m + 1 →
        L c (sharpStart m) t (-(d : Int)) = !decide (d % 2 = 1)) := by
  intro t
  induction t with
  | zero =>
    intro d hd
    rw [L_zero (by omega), sharpStart_neg m d hd]
    refine ⟨fun hle => ?_, fun heq => ?_⟩
    · by_cases hodd : m % 2 = 1
      · have hfb : firstWhiteBound m = m + 1 := by simp [firstWhiteBound, hodd]
        by_cases hdm : d = m
        · subst hdm; simp [hodd]
        · by_cases hlt : d < m
          · simp [hdm, hlt]
          · have hdm1 : d = m + 1 := by omega
            subst hdm1
            have hev : (m + 1) % 2 = 0 := by omega
            have hnot1 : ¬ (m + 1 < m) := by omega
            simp [hnot1, hev]
      · have heven : m % 2 = 0 := by omega
        have hge2 : 2 ≤ m := by omega
        have hfb : firstWhiteBound m = m - 1 := by simp [firstWhiteBound, hodd]
        have hlt : d < m := by omega
        have hne : d ≠ m := by omega
        simp [hne, hlt]
    · by_cases hodd : m % 2 = 1
      · have hfb : firstWhiteBound m = m + 1 := by simp [firstWhiteBound, hodd]
        have hdm2 : d = m + 2 := by omega
        subst hdm2
        have hod2 : (m + 2) % 2 = 1 := by omega
        have hnot : ¬ (m + 2 < m) := by omega
        simp [hnot, hod2]
      · have heven : m % 2 = 0 := by omega
        have hge2 : 2 ≤ m := by omega
        have hfb : firstWhiteBound m = m - 1 := by simp [firstWhiteBound, hodd]
        have hdm : d = m := by omega
        subst hdm
        simp [heven]
  | succ t ih =>
    intro d hd
    rw [L_succ (by omega),
      show -(d : Int) - 1 = -((d + 1 : Nat) : Int) by omega,
      show -(d : Int) + 1 = -((d - 1 : Nat) : Int) by omega]
    refine ⟨fun hle => ?_, fun heq => ?_⟩
    · have hL := (ih (d + 1) (by omega)).1 (by omega)
      have hM := (ih d hd).1 (by omega)
      rw [hL, hM]
      by_cases hd1 : d = 1
      · subst hd1
        unfold rule; simp
      · have hR := (ih (d - 1) (by omega)).1 (by omega)
        rw [hR]
        have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · have ha : (d + 1) % 2 = 1 := by omega
          have hb : (d - 1) % 2 = 1 := by omega
          unfold rule; simp [h0, ha, hb]
        · have ha : (d + 1) % 2 = 0 := by omega
          have hb : (d - 1) % 2 = 0 := by omega
          unfold rule; simp [h1, ha, hb]
    · have hL := (ih (d + 1) (by omega)).2 (by omega)
      have hM := (ih d hd).1 (by omega)
      rw [hL, hM]
      by_cases hd1 : d = 1
      · subst hd1
        unfold rule; simp
      · have hR := (ih (d - 1) (by omega)).1 (by omega)
        rw [hR]
        have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · have ha : (d + 1) % 2 = 1 := by omega
          have hb : (d - 1) % 2 = 1 := by omega
          unfold rule; simp [h0, ha, hb]
        · have ha : (d + 1) % 2 = 0 := by omega
          have hb : (d - 1) % 2 = 0 := by omega
          unfold rule; simp [h1, ha, hb]

/-- Exact sharpness of `exists_head_false_le` across every width `m ≥ 1` (both odd and even) and
every driver `c`: `head c (sharpStart m)` stays `true` for all `t < firstWhiteBound m` and hits
`false` at `t = firstWhiteBound m`. -/
theorem sharpStart_first_white_exact (c : Nat → Bool) {m : Nat} (hm : 0 < m) :
    (∀ t, t < firstWhiteBound m → head c (sharpStart m) t = true) ∧
    head c (sharpStart m) (firstWhiteBound m) = false := by
  refine ⟨fun t ht => ?_, ?_⟩
  · have h := (sharpStart_triangle c hm t 1 (Nat.le_refl 1)).1 (by omega)
    simpa [head] using h
  · have h := (sharpStart_triangle c hm (firstWhiteBound m) 1 (Nat.le_refl 1)).2 (by omega)
    simpa [head] using h

/-- Exact sharpness of `exists_head_ne_of_complement_driver_same_start` across every width `m ≥ 1`
(both odd and even) and every driver `c`: `sharpStart m` produces identical heads under `c` and
`!c` for all `t < firstWhiteBound m + 1` and opposite heads at `t = firstWhiteBound m + 1`. -/
theorem sharpStart_complement_disagree_exact (c : Nat → Bool) {m : Nat} (hm : 0 < m) :
    (∀ t, t < firstWhiteBound m + 1 →
      head c (sharpStart m) t = head (fun k => !c k) (sharpStart m) t) ∧
    head c (sharpStart m) (firstWhiteBound m + 1) ≠
      head (fun k => !c k) (sharpStart m) (firstWhiteBound m + 1) := by
  have hw1 := sharpStart_first_white_exact c hm
  have hw2 := sharpStart_first_white_exact (fun k => !c k) hm
  let F := firstWhiteBound m
  have hrowF : ∀ p : Int, p < 0 →
      L c (sharpStart m) F p = L (fun k => !c k) (sharpStart m) F p :=
    rows_eq_on_of_head_all_true (c := c) (s := sharpStart m) (M := F) hw1.1 F (Nat.le_refl F)
  refine ⟨fun t ht => ?_, ?_⟩
  · by_cases hlt : t < F
    · rw [hw1.1 t hlt, hw2.1 t hlt]
    · have htF : t = F := by omega
      subst htF
      exact hrowF (-1) (by omega)
  · unfold head
    rw [L_succ (by omega), L_succ (by omega),
      show (-1 : Int) - 1 = -2 by omega, show (-1 : Int) + 1 = 0 by omega,
      L_col0, L_col0, hrowF (-2) (by omega)]
    have hf1 : L c (sharpStart m) F (-1) = false := hw1.2
    have hf2 : L (fun k => !c k) (sharpStart m) F (-1) = false := hw2.2
    rw [hf1, hf2]
    unfold rule
    cases L (fun k => !c k) (sharpStart m) F (-2) <;> cases c F <;> decide

/-! ### Section 3: Period-`P` and period-2 cross-phase lag reduction -/

private theorem periodic_add_mul {c : Nat → Bool} {T₀ P : Nat}
    (hc : ∀ t, T₀ ≤ t → c (t + P) = c t) :
    ∀ q t, T₀ ≤ t → c (t + q * P) = c t
  | 0, t, _ => by simp
  | q + 1, t, ht => by
    rw [show t + (q + 1) * P = (t + q * P) + P by rw [Nat.succ_mul, ← Nat.add_assoc],
      hc (t + q * P) (by omega), periodic_add_mul hc q t ht]

private theorem wall_eq_of_mod_eq {c : Nat → Bool} {T₀ P : Nat}
    (hc : ∀ t, T₀ ≤ t → c (t + P) = c t) {i j : Nat}
    (hi : T₀ ≤ i) (hij : i ≤ j) (hmod : i % P = j % P) :
    ∀ r, c (i + r) = c (j + r) := by
  intro r
  have hi_eq := Nat.div_add_mod i P
  have hj_eq := Nat.div_add_mod j P
  have hle_div : i / P ≤ j / P := Nat.div_le_div_right hij
  have hle_mul : (i / P) * P ≤ (j / P) * P := Nat.mul_le_mul_right P hle_div
  have hq : j = i + (j / P - i / P) * P := by
    rw [Nat.sub_mul, Nat.mul_comm P (i / P)] at *
    have h1 : P * (j / P) = (j / P) * P := Nat.mul_comm P (j / P)
    omega
  rw [hq, show i + (j / P - i / P) * P + r = (i + r) + (j / P - i / P) * P by omega]
  exact (periodic_add_mul hc (j / P - i / P) (i + r) (by omega)).symm

/-- Same-phase bounded lag for any eventually `P`-periodic driver, obtained directly from
`Rule30ConstantWallComplexity.bounded_lag_of_wall` (beside
`Rule30ChiralVacuumDuality.return_barrier`, which gives the explicit aligned-phase repeat length
bound `k < W + t + τ`). -/
theorem same_phase_bounded_lag_of_eventually_periodic {c : Nat → Bool} {s : Int → Bool}
    {m T₀ P : Nat} (hc : ∀ t, T₀ ≤ t → c (t + P) = c t)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    ∀ K, ∃ B, ∀ i j n, T₀ ≤ i → i < j → j ≤ n + K → i % P = j % P →
      (∀ r, r < n → head c s (i + r) = head c s (j + r)) → j - i ≤ B := by
  intro K
  obtain ⟨B, hB⟩ := bounded_lag_of_wall (c := c) hs0 hs1 hm K
  refine ⟨B, fun i j n hi hij hjn hmod hhead => ?_⟩
  exact hB i j n hij hjn (fun r _ => wall_eq_of_mod_eq hc hi (by omega) hmod r) hhead

/-- `CrossPhaseBoundedLag P c s` (open): bounded-slack head repeats at different phases modulo
`P` have bounded lag. Not established here for any driver of period at least `2`. -/
def CrossPhaseBoundedLag (P : Nat) (c : Nat → Bool) (s : Int → Bool) : Prop :=
  ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K → i % P ≠ j % P →
    (∀ r, r < n → head c s (i + r) = head c s (j + r)) → j - i ≤ B

/-- Period-2 alternating wall with phase `phase`: `altWall false` is `0101...` and `altWall true`
is `1010...`. -/
def altWall (phase : Bool) (t : Nat) : Bool :=
  xor phase (decide (t % 2 = 1))

private theorem altWall_periodic (phase : Bool) (t : Nat) :
    altWall phase (t + 2) = altWall phase t := by
  unfold altWall
  rw [show (t + 2) % 2 = t % 2 by omega]

/-- `OddLagBounded c s` (open): bounded-slack head repeats with odd lag `(j - i) % 2 = 1` have
bounded lag. Not established here for any start, including next to `altWall`. -/
def OddLagBounded (c : Nat → Bool) (s : Int → Bool) : Prop :=
  ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K → (j - i) % 2 = 1 →
    (∀ r, r < n → head c s (i + r) = head c s (j + r)) → j - i ≤ B

private theorem crossPhaseBoundedLag_two_of_oddLagBounded {c : Nat → Bool} {s : Int → Bool}
    (hodd : OddLagBounded c s) : CrossPhaseBoundedLag 2 c s := by
  intro K
  obtain ⟨B, hB⟩ := hodd K
  refine ⟨B, fun i j n hij hjn hmod hhead => hB i j n hij hjn (by omega) hhead⟩

/-- Conditional head complexity for an eventually `P`-periodic driver: combining the
same-phase bound with `CrossPhaseBoundedLag P c s` yields `factorCount (head c s) n - n → ∞`. -/
theorem head_complexity_of_eventually_periodic_and_cross_phase_lag {c : Nat → Bool}
    {s : Int → Bool} {m T₀ P : Nat} (hP : 0 < P) (hc : ∀ t, T₀ ≤ t → c (t + P) = c t)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hcross : CrossPhaseBoundedLag P c s) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (head c s) n := by
  have hnp : ¬ EventuallyPeriodic (head c s) :=
    col_neg_one_not_periodic hs0 hs1 hm ⟨T₀, P, hP, hc⟩
  refine complexity_of_bounded_lag hnp ?_
  intro K
  obtain ⟨B₁, hB₁⟩ := same_phase_bounded_lag_of_eventually_periodic hc hs0 hs1 hm (K + 2 * T₀)
  obtain ⟨B₂, hB₂⟩ := hcross K
  refine ⟨max (max (T₀ + K) B₁) B₂, fun i j n hij hjn hhead => ?_⟩
  have hm1 : T₀ + K ≤ max (max (T₀ + K) B₁) B₂ :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hm2 : B₁ ≤ max (max (T₀ + K) B₁) B₂ :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hm3 : B₂ ≤ max (max (T₀ + K) B₁) B₂ := Nat.le_max_right _ _
  by_cases hmod : i % P = j % P
  · by_cases hn : n ≤ T₀
    · omega
    · have hmod' : (i + T₀) % P = (j + T₀) % P := by
        rw [Nat.add_mod, hmod, ← Nat.add_mod]
      have hlag := hB₁ (i + T₀) (j + T₀) (n - T₀) (by omega) (by omega) (by omega) hmod'
        (fun r hr => by
          rw [show i + T₀ + r = i + (T₀ + r) by omega,
            show j + T₀ + r = j + (T₀ + r) by omega]
          exact hhead (T₀ + r) (by omega))
      omega
  · have hlag := hB₂ i j n hij hjn hmod hhead
    omega

/-- Period-2 specialization: under `OddLagBounded (altWall phase) s`, the head next to
`altWall phase` has unbounded additive factor-complexity excess. -/
theorem altWall_head_complexity_of_odd_lag_bounded {phase : Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hodd : OddLagBounded (altWall phase) s) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (head (altWall phase) s) n :=
  head_complexity_of_eventually_periodic_and_cross_phase_lag (T₀ := 0) (P := 2) (by decide)
    (fun t _ => altWall_periodic phase t) hs0 hs1 hm
    (crossPhaseBoundedLag_two_of_oddLagBounded hodd)

/-- Shifted period-2 specialization using `factorCount_shift_le`: if `c` agrees with
`altWall phase` from `T₀` on and `OddLagBounded` holds for the shifted trajectory from `T₀`, then
`factorCount (head c s) n - n → ∞`. -/
theorem eventually_altWall_head_complexity_of_odd_lag_bounded {c : Nat → Bool} {s : Int → Bool}
    {m T₀ : Nat} {phase : Bool} (hc : ∀ t, T₀ ≤ t → c t = altWall phase t)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m)
    (hodd : OddLagBounded (altWall (if T₀ % 2 = 0 then phase else !phase)) (L c s T₀)) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (head c s) n := by
  have hE := edge (c := c) hs0 hs1 hm T₀
  let phase' : Bool := if T₀ % 2 = 0 then phase else !phase
  have hdrv : (fun k => c (T₀ + k)) = altWall phase' := by
    funext k
    rw [hc (T₀ + k) (by omega)]
    unfold altWall phase'
    have hT : T₀ % 2 = 0 ∨ T₀ % 2 = 1 := by omega
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hT with hT | hT <;> rcases hk with hk | hk
    · have hsum : (T₀ + k) % 2 = 0 := by omega
      cases phase <;> simp [hT, hk, hsum]
    · have hsum : (T₀ + k) % 2 = 1 := by omega
      cases phase <;> simp [hT, hk, hsum]
    · have hsum : (T₀ + k) % 2 = 1 := by omega
      cases phase <;> simp [hT, hk, hsum]
    · have hsum : (T₀ + k) % 2 = 0 := by omega
      cases phase <;> simp [hT, hk, hsum]
  have hhead : (fun t => head c s (T₀ + t)) = head (altWall phase') (L c s T₀) := by
    funext t
    unfold head
    rw [L_add c s T₀ t (-1) (by omega), hdrv]
  intro K
  obtain ⟨N, hN⟩ := altWall_head_complexity_of_odd_lag_bounded (phase := phase')
    hE.1 hE.2 (by omega) hodd K
  refine ⟨N, fun n hn => ?_⟩
  have e := factorCount_shift_le (head c s) T₀ n
  rw [hhead] at e
  exact Nat.lt_of_lt_of_le (hN n hn) e

/-- Under `OddLagBounded (altWall phase) s`, `factorCount (head (altWall phase) s) n ≤ n + K`
cannot hold at infinitely many `n`. -/
theorem altWall_head_not_bounded_excess_of_odd_lag_bounded {phase : Bool} {s : Int → Bool}
    {m : Nat} (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hodd : OddLagBounded (altWall phase) s) (K : Nat) :
    ¬ ∀ N, ∃ n, N ≤ n ∧ factorCount (head (altWall phase) s) n ≤ n + K := by
  intro h
  obtain ⟨N, hN⟩ := altWall_head_complexity_of_odd_lag_bounded hs0 hs1 hm hodd K
  obtain ⟨n, hn, hle⟩ := h N
  have := hN n hn
  omega

/-- Under `OddLagBounded (altWall phase) s`, the head next to `altWall phase` is not Sturmian. -/
theorem altWall_head_not_sturmian_of_odd_lag_bounded {phase : Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hodd : OddLagBounded (altWall phase) s) :
    ¬ ∀ n, factorCount (head (altWall phase) s) n = n + 1 :=
  fun h => altWall_head_not_bounded_excess_of_odd_lag_bounded hs0 hs1 hm hodd 1
    fun N => ⟨N, Nat.le_refl N, Nat.le_of_eq (h N)⟩

end Rule30PeriodTwoWallComplexity
end Ruliology.CellularAutomata
