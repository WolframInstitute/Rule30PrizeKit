module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Vertical black-wall Lyapunov lock, `const_1` global collapse, vertical one-run ceilings, and zero-east SCC classification

Six theorems on bi-infinite Rule 30 evolutions `Rule30Realization.evol` and
right-driven finite boxes with a fixed black left wall (`leftWall = true`):

* `vertical_black_segment_propagation`: a black segment of length `L ≥ 7 * m + 2`
  starting at `(t0, x0)` forces at least `L - 7 * m` black ticks at `x0 + 2 * m` and
  at least `L - 7 * m - 1` white ticks one site west, both starting at `t0 + 9 * m`
  for `m ≥ 1`. Unlike the pulses in `Rule30PulseRelay.one_pair`, the segment need
  not end in white. The argument uses the same five-site potential as the private
  `five` in `Rule30CoalescenceDivergence`, encoded here on `Fin 32`.
* `const1_allM_inductive_global_collapse`: for every width `M ≥ 3`, the right-driven finite box
  `boxEvol` with fixed black left wall and arbitrary eastern drive `es : Nat → Bool` collapses into
  an exact inductive attractor `attractorList M` satisfying
  `attractorList (M + 2) = (attractorList M).map (fun s => false :: true :: s)`, of duplicate-free
  size `7` for odd `M` and `12` for even `M`, closed for either drive bit.
  Each member has a predecessor for some bit. Entry is guaranteed within `tConv M = 9 * ((M - 3) / 2) + (if M % 2 == 1 then 1 else 2)` ticks.
  Compare `Rule30CoalescenceDivergence.box_convergence`, which treats even widths `2 * r` under a
  fixed white eastern boundary.
* `const1_p1_8_universal_word_exclusion`: across all `71` canonical primitive binary necklaces of
  period `1` through `8`, `53` are excluded for all odd widths `M ≥ 3`, `61` for all even widths
  `M ≥ 4`, `51` for every width `M ≥ 3`, and `8` survive both parities; none of the `51` excluded
  words can be eventually emitted at the right boundary of any `boxEvol` orbit of width `M ≥ 3`.
* `biinfinite_east_and_west_vertical_one_run_ceilings`: in any evolution `evol x`, if column `0`
  has maximum black-run length `r1` and maximum white-run length `r0`, then vertical black runs
  have length at most `2 * m + r1` at `2 * m` and `2 * m + 1 + r0` at `2 * m + 1` (all `m`), and
  at most `7 * m + r1` at `-2 * m` and `7 * m + r0 + 1` at `-(2 * m - 1)` (all `m ≥ 1`, including
  `r1 = 0` and `r0 = 0`). Using `Rule30Realization.conf`, an explicit bi-infinite initial row `x`
  realizes `evol x t 0 = decide (t % 2 = 0)` (`r1 = r0 = 1`) with a vertical black run of length
  `9 = 7 * 1 + 1 + 1` at column `-1`.
* `zero_east_odd_wall_8state_scc_classification` and
  `zero_east_even_wall_16state_scc_classification`: for every `m ≥ 1`, any width-`(2 * m + 1)`
  box orbit (and any `evol x` with column `-(2 * m + 1)` eventually black) eventually emits
  `(0111)^∞` or a Golden-Mean sequence (no adjacent `11`), and every such sequence is realized by a
  width-`(2 * m + 1)` box orbit; for every `m ≥ 2`, any width-`(2 * m)` box orbit (and any `evol x`
  with column `-2 * m` eventually black) eventually emits `1^∞`, `(0011)^∞`, or a one-parity
  sequence, and every such sequence is realized by a width-`(2 * m)` box orbit.

Related catalog results on black runs in left-finite configurations appear in
`Rule30FiniteBlackRuns`, `Rule30NineBlackWall`, and `Rule30BlackRunLimit`. Rule 30 Prize
Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30VerticalOneWallCollapse

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization

private theorem eventually_const_of_antitone {f : Nat → Nat} (hf : ∀ t, f (t + 1) ≤ f t) :
    ∃ T, ∀ t, T ≤ t → f t = f T := by
  have hgen : ∀ bound : Nat, ∀ t0 : Nat, f t0 ≤ bound → ∃ T, t0 ≤ T ∧ ∀ t, T ≤ t → f t = f T := by
    intro bound
    induction bound with
    | zero =>
      intro t0 h0
      refine ⟨t0, Nat.le_refl _, fun t ht => ?_⟩
      have hle : ∀ k, f (t0 + k) ≤ f t0 := by
        intro k
        induction k with
        | zero => exact Nat.le_refl _
        | succ k ih => exact Nat.le_trans (hf (t0 + k)) ih
      have htk := hle (t - t0)
      rw [show t0 + (t - t0) = t by omega] at htk
      omega
    | succ b ih =>
      intro t0 hb
      by_cases hdrop : ∃ t1, t0 ≤ t1 ∧ f t1 ≤ b
      · obtain ⟨t1, ht1, hft1⟩ := hdrop
        obtain ⟨T, hT, hconst⟩ := ih t1 hft1
        exact ⟨T, Nat.le_trans ht1 hT, hconst⟩
      · refine ⟨t0, Nat.le_refl _, fun t ht => ?_⟩
        have hle : ∀ k, f (t0 + k) ≤ f t0 := by
          intro k
          induction k with
          | zero => exact Nat.le_refl _
          | succ k ihk => exact Nat.le_trans (hf (t0 + k)) ihk
        have htk := hle (t - t0)
        rw [show t0 + (t - t0) = t by omega] at htk
        have hgt : ¬ (f t ≤ b) := fun h => hdrop ⟨t, ht, h⟩
        have hgt0 : ¬ (f t0 ≤ b) := fun h => hdrop ⟨t0, Nat.le_refl _, h⟩
        omega
  obtain ⟨T, -, hT⟩ := hgen (f 0) 0 (Nat.le_refl _)
  exact ⟨T, hT⟩

/-! ### 32-state strict Lyapunov potential and vertical black-wall propagation -/

/-- Pack 5 booleans `(b1, b2, b3, b4, b5)` into `Fin 32`, with `b1` at bit 4 and `b5` at bit 0. -/
private def lyapPack5 (b1 b2 b3 b4 b5 : Bool) : Fin 32 :=
  ⟨(if b1 then 16 else 0) + (if b2 then 8 else 0) + (if b3 then 4 else 0) +
   (if b4 then 2 else 0) + (if b5 then 1 else 0),
   by cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

/-- One step of the 5-site window `(x0 + 1, ..., x0 + 5)` next to a black wall at `x0`
    with right exterior bit `r` at `x0 + 6`. -/
private def lyapStep (s : Fin 32) (r : Bool) : Fin 32 :=
  let b1 := s.val.testBit 4
  let b2 := s.val.testBit 3
  let b3 := s.val.testBit 2
  let b4 := s.val.testBit 1
  let b5 := s.val.testBit 0
  lyapPack5 (rule true b1 b2) (rule b1 b2 b3) (rule b2 b3 b4) (rule b3 b4 b5) (rule b4 b5 r)

/-- Target predicate: the first two cells to the right of the wall are `(false, true)`. -/
private def isTarget01 (s : Fin 32) : Bool :=
  !(s.val.testBit 4) && s.val.testBit 3

/-- Exact 32-state strict Lyapunov potential `Fin 32 → {0..9}`. -/
private def lyapPot (s : Fin 32) : Nat :=
  match s.val with
  | 0  => 2 | 1  => 2 | 2  => 6 | 3  => 6
  | 4  => 4 | 5  => 4 | 6  => 8 | 7  => 8
  | 8  => 0 | 9  => 0 | 10 => 0 | 11 => 0
  | 12 => 0 | 13 => 0 | 14 => 0 | 15 => 0
  | 16 => 1 | 17 => 1 | 18 => 1 | 19 => 1
  | 20 => 9 | 21 => 5 | 22 => 5 | 23 => 5
  | 24 => 5 | 25 => 9 | 26 => 7 | 27 => 7
  | 28 => 7 | 29 => 3 | 30 => 3 | 31 => 3
  | _  => 0

private theorem lyapPot_le_9 : ∀ s : Fin 32, lyapPot s ≤ 9 := by decide
private theorem lyapPot_zero_iff : ∀ s : Fin 32, lyapPot s = 0 ↔ isTarget01 s = true := by decide
private theorem lyapPot_target_inv : ∀ s : Fin 32, ∀ r : Bool,
    lyapPot s = 0 → lyapPot (lyapStep s r) = 0 := by decide
private theorem lyapPot_strict_dec : ∀ s : Fin 32, ∀ r : Bool,
    0 < lyapPot s → lyapPot (lyapStep s r) + 1 ≤ lyapPot s := by decide

private theorem lyapPack5_bit4 (b1 b2 b3 b4 b5 : Bool) : (lyapPack5 b1 b2 b3 b4 b5).val.testBit 4 = b1 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem lyapPack5_bit3 (b1 b2 b3 b4 b5 : Bool) : (lyapPack5 b1 b2 b3 b4 b5).val.testBit 3 = b2 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem lyapPack5_bit2 (b1 b2 b3 b4 b5 : Bool) : (lyapPack5 b1 b2 b3 b4 b5).val.testBit 2 = b3 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem lyapPack5_bit1 (b1 b2 b3 b4 b5 : Bool) : (lyapPack5 b1 b2 b3 b4 b5).val.testBit 1 = b4 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
private theorem lyapPack5_bit0 (b1 b2 b3 b4 b5 : Bool) : (lyapPack5 b1 b2 b3 b4 b5).val.testBit 0 = b5 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private def win5 (x : Int → Bool) (t : Nat) (x0 : Int) : Fin 32 :=
  lyapPack5 (evol x t (x0 + 1)) (evol x t (x0 + 2)) (evol x t (x0 + 3))
    (evol x t (x0 + 4)) (evol x t (x0 + 5))

private theorem win5_step (x : Int → Bool) {t : Nat} {x0 : Int} (hw : evol x t x0 = true) :
    win5 x (t + 1) x0 = lyapStep (win5 x t x0) (evol x t (x0 + 6)) := by
  unfold win5 lyapStep
  rw [lyapPack5_bit4, lyapPack5_bit3, lyapPack5_bit2, lyapPack5_bit1, lyapPack5_bit0]
  have h1 : evol x (t + 1) (x0 + 1) = rule true (evol x t (x0 + 1)) (evol x t (x0 + 2)) := by
    show rule (evol x t (x0 + 1 - 1)) (evol x t (x0 + 1)) (evol x t (x0 + 1 + 1)) = _
    rw [show x0 + 1 - 1 = x0 by omega, show x0 + 1 + 1 = x0 + 2 by omega, hw]
  have h2 : evol x (t + 1) (x0 + 2) = rule (evol x t (x0 + 1)) (evol x t (x0 + 2)) (evol x t (x0 + 3)) := by
    show rule (evol x t (x0 + 2 - 1)) (evol x t (x0 + 2)) (evol x t (x0 + 2 + 1)) = _
    rw [show x0 + 2 - 1 = x0 + 1 by omega, show x0 + 2 + 1 = x0 + 3 by omega]
  have h3 : evol x (t + 1) (x0 + 3) = rule (evol x t (x0 + 2)) (evol x t (x0 + 3)) (evol x t (x0 + 4)) := by
    show rule (evol x t (x0 + 3 - 1)) (evol x t (x0 + 3)) (evol x t (x0 + 3 + 1)) = _
    rw [show x0 + 3 - 1 = x0 + 2 by omega, show x0 + 3 + 1 = x0 + 4 by omega]
  have h4 : evol x (t + 1) (x0 + 4) = rule (evol x t (x0 + 3)) (evol x t (x0 + 4)) (evol x t (x0 + 5)) := by
    show rule (evol x t (x0 + 4 - 1)) (evol x t (x0 + 4)) (evol x t (x0 + 4 + 1)) = _
    rw [show x0 + 4 - 1 = x0 + 3 by omega, show x0 + 4 + 1 = x0 + 5 by omega]
  have h5 : evol x (t + 1) (x0 + 5) = rule (evol x t (x0 + 4)) (evol x t (x0 + 5)) (evol x t (x0 + 6)) := by
    show rule (evol x t (x0 + 5 - 1)) (evol x t (x0 + 5)) (evol x t (x0 + 5 + 1)) = _
    rw [show x0 + 5 - 1 = x0 + 4 by omega, show x0 + 5 + 1 = x0 + 6 by omega]
  rw [h1, h2, h3, h4, h5]

private theorem lyapPot_iter_le (s : Nat → Fin 32) (r : Nat → Bool)
    (hstep : ∀ k, s (k + 1) = lyapStep (s k) (r k)) :
    ∀ k, lyapPot (s k) ≤ 9 - k := by
  intro k
  induction k with
  | zero => exact lyapPot_le_9 (s 0)
  | succ k ih =>
    rw [hstep k]
    by_cases h0 : lyapPot (s k) = 0
    · rw [lyapPot_target_inv (s k) (r k) h0]; omega
    · have hdec := lyapPot_strict_dec (s k) (r k) (by omega)
      omega

private theorem vertical_one_wall_9tick_lock_aux (x : Int → Bool)
    (x0 : Int) (t0 L : Nat) (hL : 9 ≤ L)
    (hwall : ∀ k, k < L → evol x (t0 + k) x0 = true) :
    (∀ k, 9 ≤ k → k ≤ L → evol x (t0 + k) (x0 + 1) = false ∧ evol x (t0 + k) (x0 + 2) = true) ∧
    evol x (t0 + L + 1) (x0 + 2) = true ∧
    (∀ k, k < L - 7 → evol x (t0 + 9 + k) (x0 + 2) = true) := by
  have hpot : ∀ k, k ≤ L → lyapPot (win5 x (t0 + k) x0) ≤ 9 - k := by
    intro k hk
    induction k with
    | zero => exact lyapPot_le_9 _
    | succ k ih =>
      have hstep : win5 x (t0 + (k + 1)) x0 = lyapStep (win5 x (t0 + k) x0) (evol x (t0 + k) (x0 + 6)) := by
        rw [show t0 + (k + 1) = (t0 + k) + 1 by omega]
        exact win5_step x (hwall k (by omega))
      rw [hstep]
      have ihk := ih (by omega)
      by_cases h0 : lyapPot (win5 x (t0 + k) x0) = 0
      · rw [lyapPot_target_inv _ _ h0]; omega
      · have hdec := lyapPot_strict_dec (win5 x (t0 + k) x0) (evol x (t0 + k) (x0 + 6)) (by omega)
        omega
  have hlock : ∀ k, 9 ≤ k → k ≤ L → evol x (t0 + k) (x0 + 1) = false ∧ evol x (t0 + k) (x0 + 2) = true := by
    intro k hk1 hk2
    have hz : lyapPot (win5 x (t0 + k) x0) = 0 := by
      have := hpot k hk2; omega
    have ht := (lyapPot_zero_iff (win5 x (t0 + k) x0)).mp hz
    unfold isTarget01 win5 at ht
    rw [lyapPack5_bit4, lyapPack5_bit3] at ht
    cases h1 : evol x (t0 + k) (x0 + 1) <;> cases h2 : evol x (t0 + k) (x0 + 2) <;> simp [h1, h2] at ht
    exact ⟨rfl, rfl⟩
  have hover : evol x (t0 + L + 1) (x0 + 2) = true := by
    have hLlock := hlock L hL (Nat.le_refl L)
    show rule (evol x (t0 + L) (x0 + 2 - 1)) (evol x (t0 + L) (x0 + 2)) (evol x (t0 + L) (x0 + 2 + 1)) = true
    rw [show x0 + 2 - 1 = x0 + 1 by omega, hLlock.1, hLlock.2]
    rfl
  refine ⟨hlock, hover, ?_⟩
  intro k hk
  by_cases hlast : k = L - 8
  · rw [show t0 + 9 + k = t0 + L + 1 by omega]
    exact hover
  · have := hlock (9 + k) (by omega) (by omega)
    rw [show t0 + 9 + k = t0 + (9 + k) by omega]
    exact this.2

private theorem vertical_one_wall_7m_slope_aux (x : Int → Bool)
    (x0 : Int) (t0 L m : Nat) (hm : 1 ≤ m) (hL : 7 * m + 2 ≤ L)
    (hwall : ∀ k, k < L → evol x (t0 + k) x0 = true) :
    (∀ k, k < L - 7 * m → evol x (t0 + 9 * m + k) (x0 + 2 * (m : Int)) = true) ∧
    (∀ k, k < L - 7 * m - 1 → evol x (t0 + 9 * m + k) (x0 + 2 * (m : Int) - 1) = false) := by
  induction m generalizing t0 L x0 with
  | zero => omega
  | succ m' ih =>
    cases m' with
    | zero =>
      have ⟨hlock, _, hrun⟩ := vertical_one_wall_9tick_lock_aux x x0 t0 L (by omega) hwall
      refine ⟨?_, ?_⟩
      · intro k hk
        simpa [show 9 * 1 = 9 by omega, show (2 : Int) * (1 : Nat) = 2 by omega] using hrun k (by omega)
      · intro k hk
        have := hlock (9 + k) (by omega) (by omega)
        rw [show t0 + 9 * 1 + k = t0 + (9 + k) by omega,
            show x0 + 2 * ((1 : Nat) : Int) - 1 = x0 + 1 by omega]
        exact this.1
    | succ m'' =>
      have ⟨_, _, hrun1⟩ := vertical_one_wall_9tick_lock_aux x x0 t0 L (by omega) hwall
      have ⟨hrec1, hrec0⟩ := ih (x0 + 2) (t0 + 9) (L - 7) (by omega) (by omega) hrun1
      refine ⟨?_, ?_⟩
      · intro k hk
        have h1 := hrec1 k (by omega)
        rwa [show t0 + 9 + 9 * (m'' + 1) + k = t0 + 9 * (m'' + 1 + 1) + k by omega,
             show x0 + 2 + 2 * ((m'' + 1 : Nat) : Int) = x0 + 2 * ((m'' + 1 + 1 : Nat) : Int) by omega] at h1
      · intro k hk
        have h0 := hrec0 k (by omega)
        rwa [show t0 + 9 + 9 * (m'' + 1) + k = t0 + 9 * (m'' + 1 + 1) + k by omega,
             show x0 + 2 + 2 * ((m'' + 1 : Nat) : Int) - 1 = x0 + 2 * ((m'' + 1 + 1 : Nat) : Int) - 1 by omega] at h0

/-- The nine-tick lock extends by one more black tick at `x0 + 2`. Iteration
    guarantees `L - 7 * m` black ticks at `x0 + 2 * m` and `L - 7 * m - 1` white ticks
    one site west from `t0 + 9 * m` for `m ≥ 1` and `L ≥ 7 * m + 2`. -/
theorem vertical_black_segment_propagation :
    (∀ (x : Int → Bool) (x0 : Int) (t0 L : Nat), 9 ≤ L →
      (∀ k, k < L → evol x (t0 + k) x0 = true) →
      (∀ k, 9 ≤ k → k ≤ L → evol x (t0 + k) (x0 + 1) = false ∧ evol x (t0 + k) (x0 + 2) = true) ∧
      evol x (t0 + L + 1) (x0 + 2) = true ∧
      (∀ k, k < L - 7 → evol x (t0 + 9 + k) (x0 + 2) = true)) ∧
    (∀ (x : Int → Bool) (x0 : Int) (t0 L m : Nat), 1 ≤ m → 7 * m + 2 ≤ L →
      (∀ k, k < L → evol x (t0 + k) x0 = true) →
      (∀ k, k < L - 7 * m → evol x (t0 + 9 * m + k) (x0 + 2 * (m : Int)) = true) ∧
      (∀ k, k < L - 7 * m - 1 → evol x (t0 + 9 * m + k) (x0 + 2 * (m : Int) - 1) = false)) :=
  ⟨vertical_one_wall_9tick_lock_aux, vertical_one_wall_7m_slope_aux⟩

/-! ### All-`M` (`M ≥ 3`) inductive `const_1` global collapse -/

/-- One step of a finite Rule 30 row ordered left-to-right with fixed left wall `leftWall`
    and eastern drive bit `e`. -/
def r30RowStep (leftWall : Bool) : List Bool → Bool → List Bool
  | [], _ => []
  | [c], e => [rule leftWall c e]
  | c :: r :: rest, e => rule leftWall c r :: r30RowStep c (r :: rest) e

/-- `t`-step evolution of the right-driven box with fixed black left wall (`leftWall = true`). -/
def boxEvol (s : List Bool) (es : Nat → Bool) : Nat → List Bool
  | 0 => s
  | t + 1 => r30RowStep true (boxEvol s es t) (es t)

private theorem r30RowStep_length (lw : Bool) (s : List Bool) (e : Bool) :
    (r30RowStep lw s e).length = s.length := by
  induction s generalizing lw with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons r rest' =>
      simp only [r30RowStep, List.length_cons]
      rw [ih c]; rfl

private theorem boxEvol_length (s : List Bool) (es : Nat → Bool) (t : Nat) :
    (boxEvol s es t).length = s.length := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [boxEvol, r30RowStep_length, ih]

private theorem r30RowStep_01_prefix (tail : List Bool) (e : Bool) :
    r30RowStep true (false :: true :: tail) e = false :: true :: r30RowStep true tail e := by
  cases tail with
  | nil => cases e <;> rfl
  | cons c rest => cases c <;> rfl

/-- Explicit inductive attractor list `A_M` for every width `M ≥ 3`, with `A_{M+2} = (01) ‖ A_M`,
    `|A_3| = 7` (all length-3 rows except `[true, true, false]`), and `|A_4| = 12` (all length-4
    rows except `0011`, `1010`, `1100`, `1101`). -/
def attractorList : Nat → List (List Bool)
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 =>
    [ [false, false, false], [false, false, true], [false, true, false], [false, true, true],
      [true, false, false], [true, false, true], [true, true, true] ]
  | 4 =>
    [ [false, false, false, false], [false, false, false, true], [false, false, true, false],
      [false, true, false, false], [false, true, false, true], [false, true, true, false],
      [false, true, true, true], [true, false, false, false], [true, false, false, true],
      [true, false, true, true], [true, true, true, false], [true, true, true, true] ]
  | m + 2 => (attractorList m).map (fun s => false :: true :: s)

/-- Upper bound on global convergence time into `attractorList M` for `M ≥ 3`. -/
def tConv (M : Nat) : Nat :=
  9 * ((M - 3) / 2) + (if M % 2 == 1 then 1 else 2)

private theorem a3_base_checks :
    (attractorList 3).length = 7 ∧
    (attractorList 3).Nodup ∧
    (∀ s ∈ attractorList 3, s.length = 3) ∧
    (∀ s ∈ attractorList 3, ∀ e : Bool, r30RowStep true s e ∈ attractorList 3) ∧
    (∀ s ∈ attractorList 3, ∃ p ∈ attractorList 3, ∃ e : Bool, r30RowStep true p e = s) ∧
    (∀ s ∈ allLists 3, ∀ e : Bool, r30RowStep true s e ∈ attractorList 3) := by
  decide

private theorem a4_base_checks :
    (attractorList 4).length = 12 ∧
    (attractorList 4).Nodup ∧
    (∀ s ∈ attractorList 4, s.length = 4) ∧
    (∀ s ∈ attractorList 4, ∀ e : Bool, r30RowStep true s e ∈ attractorList 4) ∧
    (∀ s ∈ attractorList 4, ∃ p ∈ attractorList 4, ∃ e : Bool, r30RowStep true p e = s) ∧
    (∀ s ∈ allLists 4, ∀ e1 e2 : Bool, r30RowStep true (r30RowStep true s e1) e2 ∈ attractorList 4) := by
  decide

private def head5 (s : List Bool) : Fin 32 :=
  match s with
  | b1 :: b2 :: b3 :: b4 :: b5 :: _ => lyapPack5 b1 b2 b3 b4 b5
  | _ => ⟨0, by decide⟩

private def sixthBit (s : List Bool) (e : Bool) : Bool :=
  match s with
  | _ :: _ :: _ :: _ :: _ :: b6 :: _ => b6
  | _ => e

private theorem head5_r30RowStep (s : List Bool) (hs : 5 ≤ s.length) (e : Bool) :
    head5 (r30RowStep true s e) = lyapStep (head5 s) (sixthBit s e) := by
  match s with
  | b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    cases rest with
    | nil =>
      simp only [r30RowStep, head5, sixthBit, lyapStep,
        lyapPack5_bit4, lyapPack5_bit3, lyapPack5_bit2, lyapPack5_bit1, lyapPack5_bit0]
    | cons b6 rest' =>
      cases rest' with
      | nil =>
        simp only [r30RowStep, head5, sixthBit, lyapStep,
          lyapPack5_bit4, lyapPack5_bit3, lyapPack5_bit2, lyapPack5_bit1, lyapPack5_bit0]
      | cons b7 rest'' =>
        simp only [r30RowStep, head5, sixthBit, lyapStep,
          lyapPack5_bit4, lyapPack5_bit3, lyapPack5_bit2, lyapPack5_bit1, lyapPack5_bit0]

private theorem boxEvol_9_prefix01 (s : List Bool) (hs : 5 ≤ s.length) (es : Nat → Bool) :
    ∃ tail : List Bool, tail.length = s.length - 2 ∧ boxEvol s es 9 = false :: true :: tail := by
  have hstep : ∀ k, head5 (boxEvol s es (k + 1)) =
      lyapStep (head5 (boxEvol s es k)) (sixthBit (boxEvol s es k) (es k)) := by
    intro k
    exact head5_r30RowStep (boxEvol s es k) (by rw [boxEvol_length]; exact hs) (es k)
  have hpot9 : lyapPot (head5 (boxEvol s es 9)) = 0 := by
    have := lyapPot_iter_le (fun k => head5 (boxEvol s es k))
      (fun k => sixthBit (boxEvol s es k) (es k)) hstep 9
    omega
  have hlen9 : 5 ≤ (boxEvol s es 9).length := by rw [boxEvol_length]; exact hs
  have ht := (lyapPot_zero_iff (head5 (boxEvol s es 9))).mp hpot9
  match h9 : boxEvol s es 9 with
  | b1 :: b2 :: b3 :: b4 :: b5 :: rest =>
    rw [h9] at ht
    unfold isTarget01 head5 at ht
    rw [lyapPack5_bit4, lyapPack5_bit3] at ht
    cases b1 <;> cases b2 <;> simp at ht
    refine ⟨b3 :: b4 :: b5 :: rest, ?_, rfl⟩
    have hlen := boxEvol_length s es 9
    rw [h9] at hlen
    simp only [List.length_cons] at hlen ⊢
    omega
  | [] => rw [h9] at hlen9; simp at hlen9
  | [_] => rw [h9] at hlen9; simp at hlen9
  | [_, _] => rw [h9] at hlen9; simp at hlen9
  | [_, _, _] => rw [h9] at hlen9; simp at hlen9
  | [_, _, _, _] => rw [h9] at hlen9; simp at hlen9

private theorem boxEvol_add (s : List Bool) (es : Nat → Bool) (a b : Nat) :
    boxEvol s es (a + b) = boxEvol (boxEvol s es a) (fun k => es (a + k)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [boxEvol, ih]

private theorem boxEvol_01_prefix (tail : List Bool) (es : Nat → Bool) (t : Nat) :
    boxEvol (false :: true :: tail) es t = false :: true :: boxEvol tail es t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [boxEvol, ih, r30RowStep_01_prefix]

private theorem attractorList_step (M : Nat) (hM : 3 ≤ M) :
    attractorList (M + 2) = (attractorList M).map (fun s => false :: true :: s) := by
  cases M with
  | zero => omega
  | succ m1 =>
    cases m1 with
    | zero => omega
    | succ m2 =>
      cases m2 with
      | zero => omega
      | succ m3 => rfl

private theorem attractorList_length_nodup : ∀ M, 3 ≤ M →
    (attractorList M).length = (if M % 2 = 1 then 7 else 12) ∧ (attractorList M).Nodup := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM
    by_cases h3 : M = 3
    · subst h3; exact ⟨a3_base_checks.1, a3_base_checks.2.1⟩
    · by_cases h4 : M = 4
      · subst h4; exact ⟨a4_base_checks.1, a4_base_checks.2.1⟩
      · obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
        have hk3 : 3 ≤ k := by omega
        have ⟨ihlen, ihnd⟩ := ih k (by omega) hk3
        rw [attractorList_step k hk3, List.length_map, ihlen]
        refine ⟨?_, ?_⟩
        · have hmod : (k + 2) % 2 = k % 2 := by omega
          rw [hmod]
        · exact nodup_map_of_inj (fun s => false :: true :: s) ihnd
            (fun a _ b _ h => by injection h with _ h'; injection h')

private theorem attractorList_inv : ∀ M, 3 ≤ M →
    ∀ s ∈ attractorList M, ∀ e : Bool, r30RowStep true s e ∈ attractorList M := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM s hs e
    by_cases h3 : M = 3
    · subst h3; exact a3_base_checks.2.2.2.1 s hs e
    · by_cases h4 : M = 4
      · subst h4; exact a4_base_checks.2.2.2.1 s hs e
      · obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
        have hk3 : 3 ≤ k := by omega
        rw [attractorList_step k hk3] at hs ⊢
        obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hs
        rw [r30RowStep_01_prefix]
        exact List.mem_map.mpr ⟨r30RowStep true tail e, ih k (by omega) hk3 tail htail e, rfl⟩

private theorem attractorList_surj : ∀ M, 3 ≤ M →
    ∀ s ∈ attractorList M, ∃ p ∈ attractorList M, ∃ e : Bool, r30RowStep true p e = s := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM s hs
    by_cases h3 : M = 3
    · subst h3; exact a3_base_checks.2.2.2.2.1 s hs
    · by_cases h4 : M = 4
      · subst h4; exact a4_base_checks.2.2.2.2.1 s hs
      · obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
        have hk3 : 3 ≤ k := by omega
        rw [attractorList_step k hk3] at hs ⊢
        obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hs
        obtain ⟨pt, hpt, e, he⟩ := ih k (by omega) hk3 tail htail
        exact ⟨false :: true :: pt, List.mem_map.mpr ⟨pt, hpt, rfl⟩, e, by rw [r30RowStep_01_prefix, he]⟩

private theorem attractorList_collapse : ∀ M, 3 ≤ M →
    ∀ s : List Bool, s.length = M → ∀ es : Nat → Bool, ∀ t, tConv M ≤ t →
      boxEvol s es t ∈ attractorList M := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM s hs es t ht
    have hstep_from : ∀ t0, boxEvol s es t0 ∈ attractorList M →
        ∀ d, boxEvol s es (t0 + d) ∈ attractorList M := by
      intro t0 h0 d
      induction d with
      | zero => exact h0
      | succ d ihd =>
        rw [show t0 + (d + 1) = (t0 + d) + 1 by omega]
        exact attractorList_inv M hM _ ihd (es (t0 + d))
    by_cases h3 : M = 3
    · subst h3
      have hmem : s ∈ allLists 3 := by rw [← hs]; exact mem_allLists s
      have h1 : boxEvol s es 1 ∈ attractorList 3 := a3_base_checks.2.2.2.2.2 s hmem (es 0)
      have ht1 : 1 ≤ t := by unfold tConv at ht; simp at ht; omega
      have := hstep_from 1 h1 (t - 1)
      rwa [show 1 + (t - 1) = t by omega] at this
    · by_cases h4 : M = 4
      · subst h4
        have hmem : s ∈ allLists 4 := by rw [← hs]; exact mem_allLists s
        have h2 : boxEvol s es 2 ∈ attractorList 4 := a4_base_checks.2.2.2.2.2 s hmem (es 0) (es 1)
        have ht2 : 2 ≤ t := by unfold tConv at ht; simp at ht; omega
        have := hstep_from 2 h2 (t - 2)
        rwa [show 2 + (t - 2) = t by omega] at this
      · obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
        have hk3 : 3 ≤ k := by omega
        have htc : tConv (k + 2) = 9 + tConv k := by
          unfold tConv
          have hdiv : (k + 2 - 3) / 2 = (k - 3) / 2 + 1 := by omega
          have hmod : (k + 2) % 2 = k % 2 := by omega
          rw [hdiv, hmod]
          omega
        obtain ⟨tail, htail_len, h9⟩ := boxEvol_9_prefix01 s (by omega) es
        have ht9 : 9 ≤ t := by omega
        rw [show t = 9 + (t - 9) by omega, boxEvol_add, h9, boxEvol_01_prefix, attractorList_step k hk3]
        refine List.mem_map.mpr ⟨boxEvol tail (fun j => es (9 + j)) (t - 9), ?_, rfl⟩
        exact ih k (by omega) hk3 tail (by omega) (fun j => es (9 + j)) (t - 9) (by omega)

/-- For every width `M ≥ 3`, `attractorList (M + 2) = (attractorList M).map (fun s => false :: true :: s)`,
    `(attractorList M).length` is `7` for odd `M` and `12` for even `M` with `Nodup`,
    `attractorList M` is closed for either bit, each member has a predecessor for some bit, and every
    length-`M` state collapses into `attractorList M` by time `tConv M` under arbitrary eastern
    drive `es : Nat → Bool`. -/
theorem const1_allM_inductive_global_collapse (M : Nat) (hM : 3 ≤ M) :
    attractorList (M + 2) = (attractorList M).map (fun s => false :: true :: s) ∧
    (attractorList M).length = (if M % 2 = 1 then 7 else 12) ∧
    (attractorList M).Nodup ∧
    (∀ s ∈ attractorList M, ∀ e : Bool, r30RowStep true s e ∈ attractorList M) ∧
    (∀ s ∈ attractorList M, ∃ p ∈ attractorList M, ∃ e : Bool, r30RowStep true p e = s) ∧
    (∀ s : List Bool, s.length = M → ∀ es : Nat → Bool, ∀ t, tConv M ≤ t →
      boxEvol s es t ∈ attractorList M) :=
  ⟨attractorList_step M hM,
   (attractorList_length_nodup M hM).1,
   (attractorList_length_nodup M hM).2,
   attractorList_inv M hM,
   attractorList_surj M hM,
   attractorList_collapse M hM⟩

/-! ### Bi-infinite vertical black-run ceilings and sharp `9 = 9` witness on `(10)^∞` at column `-1` -/

/-- A Boolean sequence `f` has maximum consecutive `b`-run length at most `r`. -/
def HasMaxRun (f : Nat → Bool) (b : Bool) (r : Nat) : Prop :=
  ∀ t0 : Nat, ¬ (∀ k, k < r + 1 → f (t0 + k) = b)

private theorem east_one_run_to_zero_run (x : Int → Bool)
    {c : Int} {t0 L : Nat} (hrun : ∀ k, k < L → evol x (t0 + k) c = true) :
    ∀ k, k < L - 1 → evol x (t0 + k) (c - 1) = false := by
  intro k hk
  have h1 := hrun k (by omega)
  have h2 := hrun (k + 1) (by omega)
  have hstep : evol x (t0 + k + 1) c =
      rule (evol x (t0 + k) (c - 1)) (evol x (t0 + k) c) (evol x (t0 + k) (c + 1)) := rfl
  rw [show t0 + k + 1 = t0 + (k + 1) by omega, h1, h2] at hstep
  revert hstep
  cases evol x (t0 + k) (c - 1) <;> simp [rule]

private theorem east_one_run_step2 (x : Int → Bool)
    {c : Int} {t0 L : Nat} (hrun : ∀ k, k < L → evol x (t0 + k) c = true) :
    ∀ k, k < L - 2 → evol x (t0 + k) (c - 2) = true := by
  intro k hk
  have hz := east_one_run_to_zero_run x hrun
  have hz0 := hz k (by omega)
  have hz1 := hz (k + 1) (by omega)
  have h1 := hrun k (by omega)
  have hstep : evol x (t0 + k + 1) (c - 1) =
      rule (evol x (t0 + k) (c - 1 - 1)) (evol x (t0 + k) (c - 1)) (evol x (t0 + k) (c - 1 + 1)) := rfl
  rw [show t0 + k + 1 = t0 + (k + 1) by omega,
      show c - 1 - 1 = c - 2 by omega,
      show c - 1 + 1 = c by omega, hz0, hz1, h1] at hstep
  revert hstep
  cases evol x (t0 + k) (c - 2) <;> simp [rule]

private theorem east_one_run_iter (x : Int → Bool) (c : Int) (m : Nat) :
    ∀ t0 L : Nat, (∀ k, k < L → evol x (t0 + k) (c + 2 * (m : Int)) = true) →
      ∀ k, k < L - 2 * m → evol x (t0 + k) c = true := by
  induction m with
  | zero =>
    intro t0 L hrun k hk
    simpa using hrun k (by omega)
  | succ m ih =>
    intro t0 L hrun
    have h2 := east_one_run_step2 x hrun
    have h2' : ∀ k, k < L - 2 → evol x (t0 + k) (c + 2 * (m : Int)) = true := by
      intro k hk
      have := h2 k hk
      rwa [show c + 2 * ((m + 1 : Nat) : Int) - 2 = c + 2 * (m : Int) by omega] at this
    intro k hk
    exact ih t0 (L - 2) h2' k (by omega)

private theorem no_len3_at_m2_when_c0_all0 (x : Int → Bool)
    (t0 : Nat) (hc0 : ∀ t, evol x t 0 = false)
    (hwall : ∀ k, k < 3 → evol x (t0 + k) (-2) = true) : False := by
  have hc : ∀ d, evol x (t0 + d) 0 = false := fun d => hc0 (t0 + d)
  have h1 : evol x (t0 + 1) (-1) = rule true (evol x t0 (-1)) false := by
    have hstep : evol x (t0 + 1) (-1) =
        rule (evol x t0 ((-1 : Int) - 1)) (evol x t0 (-1)) (evol x t0 ((-1 : Int) + 1)) := rfl
    have hw0 := hwall 0 (by omega); simp only [Nat.add_zero] at hw0
    have hc0' := hc 0; simp only [Nat.add_zero] at hc0'
    rw [show (-1 : Int) - 1 = -2 by omega, show (-1 : Int) + 1 = 0 by omega, hw0, hc0'] at hstep
    exact hstep
  have h2 : evol x (t0 + 2) (-1) = rule true (evol x (t0 + 1) (-1)) false := by
    have hstep : evol x (t0 + 1 + 1) (-1) =
        rule (evol x (t0 + 1) ((-1 : Int) - 1)) (evol x (t0 + 1) (-1)) (evol x (t0 + 1) ((-1 : Int) + 1)) := rfl
    rw [show (-1 : Int) - 1 = -2 by omega, show (-1 : Int) + 1 = 0 by omega,
        show t0 + 1 + 1 = t0 + 2 by omega, hwall 1 (by omega), hc 1] at hstep
    exact hstep
  have h01 : ∀ d, evol x (t0 + d) (-1) = evol x (t0 + d) 1 := by
    intro d
    have hstep : evol x (t0 + d + 1) 0 =
        rule (evol x (t0 + d) ((0 : Int) - 1)) (evol x (t0 + d) 0) (evol x (t0 + d) ((0 : Int) + 1)) := rfl
    rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega,
        show t0 + d + 1 = t0 + (d + 1) by omega, hc d, hc (d + 1)] at hstep
    revert hstep
    cases evol x (t0 + d) (-1) <;> cases evol x (t0 + d) 1 <;> simp [rule]
  have hmono : ∀ d, evol x (t0 + d) 1 = true → evol x (t0 + (d + 1)) 1 = true := by
    intro d hd
    have hstep : evol x (t0 + d + 1) 1 =
        rule (evol x (t0 + d) ((1 : Int) - 1)) (evol x (t0 + d) 1) (evol x (t0 + d) ((1 : Int) + 1)) := rfl
    rw [show (1 : Int) - 1 = 0 by omega, show t0 + d + 1 = t0 + (d + 1) by omega,
        hc d, hd] at hstep
    simpa [rule] using hstep
  have hm0 := hmono 0
  have hm1 := hmono 1
  rw [← h01 0, ← h01 1] at hm0
  rw [← h01 1, ← h01 2] at hm1
  cases ha : evol x t0 (-1)
  · simp [ha, rule] at h1
    have h2t := hm1 h1
    simp [h1, rule] at h2
    rw [h2] at h2t; cases h2t
  · simp [ha, rule] at h1
    have h1t := hm0 ha
    rw [h1] at h1t; cases h1t

private def sharpRightInit (p : Int) : Bool := decide (p = 1 ∨ p = 4)

private theorem sharp_ycol_run9 :
    ∀ k : Fin 9, ycol sharpRightInit (fun t => decide (t % 2 = 0)) k.val = true := by decide

/-- Bi-infinite vertical black-run ceilings relative to column `0`, and sharpness at column `-1`:
    in every `evol x`, if column `0` has maximum black-run length `r1` and maximum white-run
    length `r0`, then black runs have length at most `2 * m + r1` at `2 * m` and `2 * m + 1 + r0`
    at `2 * m + 1` for every `m`, and at most `7 * m + r1` at `-2 * m` and `7 * m + r0 + 1` at
    `-(2 * m - 1)` for every `m ≥ 1` (including `r1 = 0` and `r0 = 0`). Moreover, there exists an
    initial configuration `x : Int → Bool` with `evol x t 0 = decide (t % 2 = 0)` (`r1 = r0 = 1`)
    and `evol x k (-1) = true` for all `k < 9`, attaining `9 = 7 * 1 + 1 + 1`. -/
theorem biinfinite_east_and_west_vertical_one_run_ceilings :
    (∀ (x : Int → Bool) (r1 r0 m t0 L : Nat),
      (HasMaxRun (fun t => evol x t 0) true r1 →
        (∀ k, k < L → evol x (t0 + k) (2 * (m : Int)) = true) → L ≤ 2 * m + r1) ∧
      (HasMaxRun (fun t => evol x t 0) false r0 →
        (∀ k, k < L → evol x (t0 + k) (2 * (m : Int) + 1) = true) → L ≤ 2 * m + 1 + r0)) ∧
    (∀ (x : Int → Bool) (r1 r0 m t0 L : Nat), 1 ≤ m →
      (HasMaxRun (fun t => evol x t 0) true r1 →
        (∀ k, k < L → evol x (t0 + k) (-(2 * (m : Int))) = true) → L ≤ 7 * m + r1) ∧
      (HasMaxRun (fun t => evol x t 0) false r0 →
        (∀ k, k < L → evol x (t0 + k) (-(2 * (m : Int) - 1)) = true) → L ≤ 7 * m + r0 + 1)) ∧
    (∃ x : Int → Bool,
      (∀ t, evol x t 0 = decide (t % 2 = 0)) ∧
      HasMaxRun (fun t => evol x t 0) true 1 ∧
      HasMaxRun (fun t => evol x t 0) false 1 ∧
      (∀ k, k < 9 → evol x k (-1) = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x r1 r0 m t0 L
    refine ⟨?_, ?_⟩
    · intro hr1 hrun
      by_cases hle : L ≤ 2 * m + r1
      · exact hle
      · exfalso
        have hrun' : ∀ k, k < L → evol x (t0 + k) (0 + 2 * (m : Int)) = true := by
          intro k hk; simpa using hrun k hk
        have hc0 := east_one_run_iter x 0 m t0 L hrun'
        exact hr1 t0 (fun k hk => hc0 k (by omega))
    · intro hr0 hrun
      by_cases hle : L ≤ 2 * m + 1 + r0
      · exact hle
      · exfalso
        have hrun' : ∀ k, k < L → evol x (t0 + k) (1 + 2 * (m : Int)) = true := by
          intro k hk
          rw [show (1 : Int) + 2 * (m : Int) = 2 * (m : Int) + 1 by omega]
          exact hrun k hk
        have hc1 := east_one_run_iter x 1 m t0 L hrun'
        have hc0 := east_one_run_to_zero_run x hc1
        exact hr0 t0 (fun k hk => by
          have := hc0 k (by omega)
          simpa using this)
  · intro x r1 r0 m t0 L hm
    refine ⟨?_, ?_⟩
    · intro hr1 hrun
      by_cases hle : L ≤ 7 * m + r1
      · exact hle
      · exfalso
        by_cases hr1pos : 1 ≤ r1
        · have ⟨hc0, _⟩ := vertical_one_wall_7m_slope_aux x (-(2 * (m : Int))) t0 L m hm (by omega) hrun
          refine hr1 (t0 + 9 * m) (fun k hk => ?_)
          have := hc0 k (by omega)
          rwa [show -(2 * (m : Int)) + 2 * (m : Int) = 0 by omega] at this
        · have hr1z : r1 = 0 := by omega
          subst hr1z
          have hc0_all0 : ∀ t, evol x t 0 = false := by
            intro t
            cases ht : evol x t 0
            · rfl
            · exfalso
              refine hr1 t (fun k hk => ?_)
              have hk0 : k = 0 := by omega
              subst hk0; simpa using ht
          by_cases hm1 : m = 1
          · subst hm1
            exact no_len3_at_m2_when_c0_all0 x t0 hc0_all0 (fun k hk => by
              simpa using hrun k (by omega))
          · have ⟨hm2run, _⟩ := vertical_one_wall_7m_slope_aux x (-(2 * (m : Int))) t0 L (m - 1)
              (by omega) (by omega) hrun
            refine no_len3_at_m2_when_c0_all0 x (t0 + 9 * (m - 1)) hc0_all0 (fun k hk => ?_)
            have := hm2run k (by omega)
            rwa [show -(2 * (m : Int)) + 2 * (((m - 1 : Nat) : Int)) = -2 by omega] at this
    · intro hr0 hrun
      by_cases hle : L ≤ 7 * m + r0 + 1
      · exact hle
      · exfalso
        have ⟨_, hc0⟩ := vertical_one_wall_7m_slope_aux x (-(2 * (m : Int) - 1)) t0 L m hm (by omega) hrun
        refine hr0 (t0 + 9 * m) (fun k hk => ?_)
        have := hc0 k (by omega)
        rwa [show -(2 * (m : Int) - 1) + 2 * (m : Int) - 1 = 0 by omega] at this
  · let x := conf sharpRightInit (fun t => decide (t % 2 = 0))
    have hc0 : ∀ t, evol x t 0 = decide (t % 2 = 0) :=
      (realize sharpRightInit (fun t => decide (t % 2 = 0))).2
    refine ⟨x, hc0, ?_, ?_, ?_⟩
    · intro t0 h
      have h0 := h 0 (by omega); have h1 := h 1 (by omega)
      dsimp only at h0 h1
      rw [hc0] at h0 h1
      simp at h0 h1; omega
    · intro t0 h
      have h0 := h 0 (by omega); have h1 := h 1 (by omega)
      dsimp only at h0 h1
      rw [hc0] at h0 h1
      simp at h0 h1; omega
    · intro k hk
      have hev := evol_conf sharpRightInit (fun t => decide (t % 2 = 0)) k (-1)
      have hnot1 : ¬ (1 : Int) ≤ -1 := by decide
      rw [ite_eq_right hnot1] at hev
      change evol x k (-1) = true
      rw [hev]
      exact sharp_ycol_run9 ⟨k, hk⟩

/-! ### Complete 8-state (`-(2m+1)`) and 16-state (`-2m`) zero-east SCC classification -/

/-- Eventually constant `1^∞`. -/
def EventuallyAllOne (c : Nat → Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → c t = true

/-- Eventually periodic `(0011)^∞` (in some rotation). -/
def EventuallyPeriodic0011 (c : Nat → Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → c t = decide (2 ≤ (t - T) % 4)

/-- Eventually one-parity: all black cells occur at a single parity mod 2. -/
def EventuallyOneParity (c : Nat → Bool) : Prop :=
  ∃ T, ∃ par : Nat, ∀ t, T ≤ t → t % 2 = par % 2 → c t = false

/-- Eventually periodic `(0111)^∞` (in some rotation). -/
def EventuallyPeriodic0111 (c : Nat → Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → c t = decide ((t - T) % 4 ≠ 0)

/-- Eventually Golden-Mean: no two adjacent black cells. -/
def EventuallyGoldenMean (c : Nat → Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → ¬ (c t = true ∧ c (t + 1) = true)

private def pack3 (b2 b1 c0 : Bool) : Fin 8 :=
  ⟨(if b2 then 4 else 0) + (if b1 then 2 else 0) + (if c0 then 1 else 0),
   by cases b2 <;> cases b1 <;> cases c0 <;> decide⟩

private def edge3 (u v : Fin 8) : Bool :=
  let b2 := u.val.testBit 2
  let b1 := u.val.testBit 1
  let c0 := u.val.testBit 0
  let nb2 := rule true b2 b1
  let nb1 := rule b2 b1 c0
  let v2 := v.val.testBit 2
  let v1 := v.val.testBit 1
  let vc := v.val.testBit 0
  (v2 == nb2) && (v1 == nb1) && (if c0 then vc == !b1 else true)

private def rank3 (u : Fin 8) : Nat :=
  match u.val with
  | 0 => 2 | 1 => 2 | 2 => 0 | 3 => 0
  | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 2
  | _ => 0

private theorem rank3_antitone : ∀ u v : Fin 8, edge3 u v = true → rank3 v ≤ rank3 u := by decide

private theorem rank3_const_cases : ∀ u v : Fin 8,
    edge3 u v = true → rank3 v = rank3 u →
    (rank3 u = 0 ∧ ¬ (u.val.testBit 0 = true ∧ v.val.testBit 0 = true)) ∨
    (rank3 u = 2 ∧
      ((u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1) ∨
       (u.val = 1 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 0))) := by decide

private theorem k3_orbit_classification {s : Nat → Fin 8} (hs : ∀ t, edge3 (s t) (s (t + 1)) = true) :
    EventuallyPeriodic0111 (fun t => (s t).val.testBit 0) ∨
    EventuallyGoldenMean (fun t => (s t).val.testBit 0) := by
  obtain ⟨T, hT⟩ := eventually_const_of_antitone (f := fun t => rank3 (s t))
    (fun t => rank3_antitone (s t) (s (t + 1)) (hs t))
  have hcase0 := rank3_const_cases (s T) (s (T + 1)) (hs T) (hT (T + 1) (by omega))
  rcases hcase0 with ⟨hr0, _⟩ | ⟨hr2, _⟩
  · right
    refine ⟨T, fun t ht => ?_⟩
    have hrc := rank3_const_cases (s t) (s (t + 1)) (hs t) (by rw [hT (t + 1) (by omega), hT t ht])
    rcases hrc with ⟨_, hgm⟩ | ⟨hr2', _⟩
    · exact hgm
    · rw [hT t ht] at hr2'; omega
  · left
    have hcyc : ∀ t, T ≤ t →
        ((s t).val = 0 ∧ (s (t + 1)).val = 5) ∨ ((s t).val = 5 ∧ (s (t + 1)).val = 1) ∨
        ((s t).val = 1 ∧ (s (t + 1)).val = 7) ∨ ((s t).val = 7 ∧ (s (t + 1)).val = 0) := by
      intro t ht
      have hrc := rank3_const_cases (s t) (s (t + 1)) (hs t) (by rw [hT (t + 1) (by omega), hT t ht])
      rcases hrc with ⟨hr0', _⟩ | ⟨_, h4⟩
      · rw [hT t ht] at hr0'; omega
      · exact h4
    have hzero : ∃ T', T ≤ T' ∧ (s T').val = 0 := by
      rcases hcyc T (Nat.le_refl T) with ⟨h0, _⟩ | ⟨_, h51⟩ | ⟨_, h17⟩ | ⟨_, h70⟩
      · exact ⟨T, Nat.le_refl T, h0⟩
      · rcases hcyc (T + 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h7⟩ | ⟨h, _⟩
        · omega
        · omega
        · rcases hcyc (T + 1 + 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h0⟩
          · omega
          · omega
          · omega
          · exact ⟨T + 1 + 1 + 1, by omega, h0⟩
        · omega
      · rcases hcyc (T + 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h0⟩
        · omega
        · omega
        · omega
        · exact ⟨T + 1 + 1, by omega, h0⟩
      · exact ⟨T + 1, by omega, h70⟩
    obtain ⟨T', hTT', hT'0⟩ := hzero
    have hmod4 : ∀ k,
        (k % 4 = 0 → (s (T' + k)).val = 0) ∧
        (k % 4 = 1 → (s (T' + k)).val = 5) ∧
        (k % 4 = 2 → (s (T' + k)).val = 1) ∧
        (k % 4 = 3 → (s (T' + k)).val = 7) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => hT'0, fun h => by omega, fun h => by omega, fun h => by omega⟩
      | succ k ih =>
        have hstep := hcyc (T' + k) (by omega)
        rw [show T' + k + 1 = T' + (k + 1) by omega] at hstep
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hk; have h3 := ih.2.2.2 (by omega)
          rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        · intro hk; have h0 := ih.1 (by omega)
          rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · intro hk; have h1 := ih.2.1 (by omega)
          rcases hstep with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · intro hk; have h2 := ih.2.2.1 (by omega)
          rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    refine ⟨T', fun t ht => ?_⟩
    dsimp only
    have hm := hmod4 (t - T')
    rw [show T' + (t - T') = t by omega] at hm
    have hcases : (t - T') % 4 = 0 ∨ (t - T') % 4 = 1 ∨ (t - T') % 4 = 2 ∨ (t - T') % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [hm.1 h, h]; decide
    · rw [hm.2.1 h, h]; decide
    · rw [hm.2.2.1 h, h]; decide
    · rw [hm.2.2.2 h, h]; decide

private def pack4 (b3 b2 b1 c0 : Bool) : Fin 16 :=
  ⟨(if b3 then 8 else 0) + (if b2 then 4 else 0) + (if b1 then 2 else 0) + (if c0 then 1 else 0),
   by cases b3 <;> cases b2 <;> cases b1 <;> cases c0 <;> decide⟩

private def edge4 (u v : Fin 16) : Bool :=
  let b3 := u.val.testBit 3
  let b2 := u.val.testBit 2
  let b1 := u.val.testBit 1
  let c0 := u.val.testBit 0
  let nb3 := rule true b3 b2
  let nb2 := rule b3 b2 b1
  let nb1 := rule b2 b1 c0
  let v3 := v.val.testBit 3
  let v2 := v.val.testBit 2
  let v1 := v.val.testBit 1
  let vc := v.val.testBit 0
  (v3 == nb3) && (v2 == nb2) && (v1 == nb1) && (if c0 then vc == !b1 else true)

private def rank4 (u : Fin 16) : Nat :=
  match u.val with
  | 0  => 3 | 1  => 5 | 2  => 5 | 3  => 6
  | 4  => 1 | 5  => 0 | 6  => 1 | 7  => 1
  | 8  => 2 | 9  => 2 | 10 => 7 | 11 => 5
  | 12 => 7 | 13 => 6 | 14 => 5 | 15 => 4
  | _  => 0

private theorem rank4_antitone : ∀ u v : Fin 16, edge4 u v = true → rank4 v ≤ rank4 u := by decide

private theorem rank4_const_cases : ∀ u v : Fin 16,
    edge4 u v = true → rank4 v = rank4 u →
    (rank4 u = 0 ∧ u.val = 5 ∧ v.val = 5) ∨
    (rank4 u = 1 ∧ ((u.val = 4 ∧ (v.val = 6 ∨ v.val = 7)) ∨ ((u.val = 6 ∨ u.val = 7) ∧ v.val = 4))) ∨
    (rank4 u = 5 ∧
      ((u.val = 2 ∧ v.val = 14) ∨ (u.val = 14 ∧ v.val = 1) ∨
       (u.val = 1 ∧ v.val = 11) ∨ (u.val = 11 ∧ v.val = 2))) := by decide

private theorem k4_orbit_classification {s : Nat → Fin 16} (hs : ∀ t, edge4 (s t) (s (t + 1)) = true) :
    EventuallyAllOne (fun t => (s t).val.testBit 0) ∨
    EventuallyPeriodic0011 (fun t => (s t).val.testBit 0) ∨
    EventuallyOneParity (fun t => (s t).val.testBit 0) := by
  obtain ⟨T, hT⟩ := eventually_const_of_antitone (f := fun t => rank4 (s t))
    (fun t => rank4_antitone (s t) (s (t + 1)) (hs t))
  have hcase0 := rank4_const_cases (s T) (s (T + 1)) (hs T) (hT (T + 1) (by omega))
  rcases hcase0 with ⟨hr0, _, _⟩ | ⟨hr1, h1step⟩ | ⟨hr5, _⟩
  · left
    refine ⟨T, fun t ht => ?_⟩
    dsimp only
    have hrc := rank4_const_cases (s t) (s (t + 1)) (hs t) (by rw [hT (t + 1) (by omega), hT t ht])
    rcases hrc with ⟨_, hu5, _⟩ | ⟨hr1', _⟩ | ⟨hr5', _⟩
    · rw [hu5]; decide
    · rw [hT t ht] at hr1'; omega
    · rw [hT t ht] at hr5'; omega
  · right; right
    have halt : ∀ t, T ≤ t →
        ((s t).val = 4 ∧ ((s (t + 1)).val = 6 ∨ (s (t + 1)).val = 7)) ∨
        (((s t).val = 6 ∨ (s t).val = 7) ∧ (s (t + 1)).val = 4) := by
      intro t ht
      have hrc := rank4_const_cases (s t) (s (t + 1)) (hs t) (by rw [hT (t + 1) (by omega), hT t ht])
      rcases hrc with ⟨hr0', _⟩ | ⟨_, h1⟩ | ⟨hr5', _⟩
      · rw [hT t ht] at hr0'; omega
      · exact h1
      · rw [hT t ht] at hr5'; omega
    have hfour : ∃ T', T ≤ T' ∧ (s T').val = 4 := by
      rcases h1step with ⟨h4, _⟩ | ⟨_, h4⟩
      · exact ⟨T, Nat.le_refl T, h4⟩
      · exact ⟨T + 1, by omega, h4⟩
    obtain ⟨T', hTT', hT'4⟩ := hfour
    have heven : ∀ k, (k % 2 = 0 → (s (T' + k)).val = 4) ∧
        (k % 2 = 1 → (s (T' + k)).val = 6 ∨ (s (T' + k)).val = 7) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => hT'4, fun h => by omega⟩
      | succ k ih =>
        have hst := halt (T' + k) (by omega)
        rw [show T' + k + 1 = T' + (k + 1) by omega] at hst
        refine ⟨?_, ?_⟩
        · intro hk
          have hodd := ih.2 (by omega)
          rcases hst with ⟨h4, _⟩ | ⟨_, h4⟩
          · rcases hodd with h6 | h7 <;> omega
          · exact h4
        · intro hk
          have hev := ih.1 (by omega)
          rcases hst with ⟨_, h67⟩ | ⟨h67, _⟩
          · exact h67
          · rcases h67 with h6 | h7 <;> omega
    refine ⟨T', T', fun t ht hpar => ?_⟩
    dsimp only
    have h4t := (heven (t - T')).1 (by omega)
    rw [show T' + (t - T') = t by omega] at h4t
    rw [h4t]; decide
  · right; left
    have hcyc : ∀ t, T ≤ t →
        ((s t).val = 2 ∧ (s (t + 1)).val = 14) ∨ ((s t).val = 14 ∧ (s (t + 1)).val = 1) ∨
        ((s t).val = 1 ∧ (s (t + 1)).val = 11) ∨ ((s t).val = 11 ∧ (s (t + 1)).val = 2) := by
      intro t ht
      have hrc := rank4_const_cases (s t) (s (t + 1)) (hs t) (by rw [hT (t + 1) (by omega), hT t ht])
      rcases hrc with ⟨hr0', _⟩ | ⟨hr1', _⟩ | ⟨_, h4⟩
      · rw [hT t ht] at hr0'; omega
      · rw [hT t ht] at hr1'; omega
      · exact h4
    have hstart : ∃ T', T ≤ T' ∧ (s T').val = 2 := by
      rcases hcyc T (Nat.le_refl T) with ⟨h2, _⟩ | ⟨_, h1⟩ | ⟨_, h11⟩ | ⟨_, h2⟩
      · exact ⟨T, Nat.le_refl T, h2⟩
      · rcases hcyc (T + 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h11⟩ | ⟨h, _⟩
        · omega
        · omega
        · rcases hcyc (T + 1 + 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2⟩
          · omega
          · omega
          · omega
          · exact ⟨T + 1 + 1 + 1, by omega, h2⟩
        · omega
      · rcases hcyc (T + 1) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h2⟩
        · omega
        · omega
        · omega
        · exact ⟨T + 1 + 1, by omega, h2⟩
      · exact ⟨T + 1, by omega, h2⟩
    obtain ⟨T', hTT', hT'2⟩ := hstart
    have hmod4 : ∀ k,
        (k % 4 = 0 → (s (T' + k)).val = 2) ∧
        (k % 4 = 1 → (s (T' + k)).val = 14) ∧
        (k % 4 = 2 → (s (T' + k)).val = 1) ∧
        (k % 4 = 3 → (s (T' + k)).val = 11) := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => hT'2, fun h => by omega, fun h => by omega, fun h => by omega⟩
      | succ k ih =>
        have hstep := hcyc (T' + k) (by omega)
        rw [show T' + k + 1 = T' + (k + 1) by omega] at hstep
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hk; have h3 := ih.2.2.2 (by omega)
          rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        · intro hk; have h0 := ih.1 (by omega)
          rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · intro hk; have h1 := ih.2.1 (by omega)
          rcases hstep with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · intro hk; have h2 := ih.2.2.1 (by omega)
          rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    refine ⟨T', fun t ht => ?_⟩
    dsimp only
    have hm := hmod4 (t - T')
    rw [show T' + (t - T') = t by omega] at hm
    have hcases : (t - T') % 4 = 0 ∨ (t - T') % 4 = 1 ∨ (t - T') % 4 = 2 ∨ (t - T') % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [hm.1 h, h]; decide
    · rw [hm.2.1 h, h]; decide
    · rw [hm.2.2.1 h, h]; decide
    · rw [hm.2.2.2 h, h]; decide

private theorem pack3_bit0 (b2 b1 c0 : Bool) : (pack3 b2 b1 c0).val.testBit 0 = c0 := by
  cases b2 <;> cases b1 <;> cases c0 <;> rfl

private theorem pack4_bit0 (b3 b2 b1 c0 : Bool) : (pack4 b3 b2 b1 c0).val.testBit 0 = c0 := by
  cases b3 <;> cases b2 <;> cases b1 <;> cases c0 <;> rfl

private theorem edge3_of_r30RowStep (b2 b1 c0 e : Bool) :
    edge3 (pack3 b2 b1 c0) (pack3 (rule true b2 b1) (rule b2 b1 c0) (rule b1 c0 e)) = true := by
  cases b2 <;> cases b1 <;> cases c0 <;> cases e <;> rfl

private theorem edge4_of_r30RowStep (b3 b2 b1 c0 e : Bool) :
    edge4 (pack4 b3 b2 b1 c0)
      (pack4 (rule true b3 b2) (rule b3 b2 b1) (rule b2 b1 c0) (rule b1 c0 e)) = true := by
  cases b3 <;> cases b2 <;> cases b1 <;> cases c0 <;> cases e <;> rfl

/-- Right-boundary output (last element) of a finite box state. -/
def boxOut (s : List Bool) : Bool := s.getLastD false

private theorem boxOut_01_prefix (tail : List Bool) (ht : tail ≠ []) :
    boxOut (false :: true :: tail) = boxOut tail := by
  cases tail with
  | nil => exact absurd rfl ht
  | cons c rest => rfl

private abbrev prepend01 : Nat → List Bool → List Bool :=
  Nat.repeat (fun s => false :: true :: s)

private theorem prepend01_length (k : Nat) (s : List Bool) :
    (prepend01 k s).length = 2 * k + s.length := by
  induction k with
  | zero => simp [prepend01, Nat.repeat]
  | succ k ih => simp [prepend01, Nat.repeat, ih]; omega

private theorem boxEvol_prepend01 (k : Nat) (s : List Bool) (es : Nat → Bool) (t : Nat) :
    boxEvol (prepend01 k s) es t = prepend01 k (boxEvol s es t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prepend01, Nat.repeat]
    rw [boxEvol_01_prefix, ih]

private theorem boxOut_prepend01 (k : Nat) (s : List Bool) (hs : s ≠ []) :
    boxOut (prepend01 k s) = boxOut s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prepend01, Nat.repeat]
    have hne : prepend01 k s ≠ [] := by
      intro h
      have hl := prepend01_length k s
      rw [h] at hl
      cases s with
      | nil => exact hs rfl
      | cons _ _ => simp at hl
    rw [boxOut_01_prefix _ hne, ih]

private theorem boxEvol_odd_classification (m : Nat) (hm : 1 ≤ m)
    (s : List Bool) (hs : s.length = 2 * m + 1) (es : Nat → Bool) :
    EventuallyPeriodic0111 (fun t => boxOut (boxEvol s es t)) ∨
    EventuallyGoldenMean (fun t => boxOut (boxEvol s es t)) := by
  have hcol : boxEvol s es (tConv (2 * m + 1)) ∈ attractorList (2 * m + 1) :=
    attractorList_collapse (2 * m + 1) (by omega) s hs es (tConv (2 * m + 1)) (Nat.le_refl _)
  have hstrip : ∀ k, ∀ u ∈ attractorList (2 * k + 3), ∃ v ∈ attractorList 3, u = prepend01 k v := by
    intro k
    induction k with
    | zero => intro u hu; exact ⟨u, hu, rfl⟩
    | succ k ih =>
      intro u hu
      rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, attractorList_step (2 * k + 3) (by omega)] at hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      obtain ⟨v, hv, rfl⟩ := ih w hw
      exact ⟨v, hv, rfl⟩
  have hcol' : boxEvol s es (tConv (2 * m + 1)) ∈ attractorList (2 * (m - 1) + 3) := by
    rwa [show 2 * (m - 1) + 3 = 2 * m + 1 by omega]
  obtain ⟨v0, hv0, heq0⟩ := hstrip (m - 1) _ hcol'
  have hv0len : v0.length = 3 := a3_base_checks.2.2.1 v0 hv0
  let es' : Nat → Bool := fun t => es (tConv (2 * m + 1) + t)
  let tr : Nat → Fin 8 := fun t =>
    match boxEvol v0 es' t with
    | [b2, b1, c0] => pack3 b2 b1 c0
    | _ => ⟨0, by decide⟩
  have htr_out : ∀ t, (tr t).val.testBit 0 = boxOut (boxEvol s es (tConv (2 * m + 1) + t)) := by
    intro t
    have hlen : (boxEvol v0 es' t).length = 3 := by rw [boxEvol_length, hv0len]
    rw [boxEvol_add, heq0, boxEvol_prepend01]
    have hne : boxEvol v0 es' t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [boxOut_prepend01 _ _ hne]
    dsimp only [tr]
    match hcur : boxEvol v0 es' t with
    | [b2, b1, c0] => rw [pack3_bit0]; rfl
    | [] => rw [hcur] at hlen; simp at hlen
    | [_] => rw [hcur] at hlen; simp at hlen
    | [_, _] => rw [hcur] at hlen; simp at hlen
    | _ :: _ :: _ :: _ :: _ => rw [hcur] at hlen; simp at hlen
  have htr_edge : ∀ t, edge3 (tr t) (tr (t + 1)) = true := by
    intro t
    have hlen : (boxEvol v0 es' t).length = 3 := by rw [boxEvol_length, hv0len]
    dsimp only [tr]
    match hcur : boxEvol v0 es' t with
    | [b2, b1, c0] =>
      have hnxt : boxEvol v0 es' (t + 1) =
          [rule true b2 b1, rule b2 b1 c0, rule b1 c0 (es' t)] := by
        simp only [boxEvol, hcur, r30RowStep]
      rw [hnxt]
      exact edge3_of_r30RowStep b2 b1 c0 (es' t)
    | [] => rw [hcur] at hlen; simp at hlen
    | [_] => rw [hcur] at hlen; simp at hlen
    | [_, _] => rw [hcur] at hlen; simp at hlen
    | _ :: _ :: _ :: _ :: _ => rw [hcur] at hlen; simp at hlen
  rcases k3_orbit_classification htr_edge with ⟨T, hT⟩ | ⟨T, hT⟩
  · left
    refine ⟨tConv (2 * m + 1) + T, fun t ht => ?_⟩
    have := hT (t - tConv (2 * m + 1)) (by omega)
    dsimp only at this ⊢
    rw [htr_out, show tConv (2 * m + 1) + (t - tConv (2 * m + 1)) = t by omega,
        show t - tConv (2 * m + 1) - T = t - (tConv (2 * m + 1) + T) by omega] at this
    exact this
  · right
    refine ⟨tConv (2 * m + 1) + T, fun t ht => ?_⟩
    have := hT (t - tConv (2 * m + 1)) (by omega)
    dsimp only at this ⊢
    rw [htr_out, htr_out,
        show tConv (2 * m + 1) + (t - tConv (2 * m + 1)) = t by omega,
        show tConv (2 * m + 1) + (t - tConv (2 * m + 1) + 1) = t + 1 by omega] at this
    exact this

private theorem boxEvol_even_classification (m : Nat) (hm : 2 ≤ m)
    (s : List Bool) (hs : s.length = 2 * m) (es : Nat → Bool) :
    EventuallyAllOne (fun t => boxOut (boxEvol s es t)) ∨
    EventuallyPeriodic0011 (fun t => boxOut (boxEvol s es t)) ∨
    EventuallyOneParity (fun t => boxOut (boxEvol s es t)) := by
  have hcol : boxEvol s es (tConv (2 * m)) ∈ attractorList (2 * m) :=
    attractorList_collapse (2 * m) (by omega) s hs es (tConv (2 * m)) (Nat.le_refl _)
  have hstrip : ∀ k, ∀ u ∈ attractorList (2 * k + 4), ∃ v ∈ attractorList 4, u = prepend01 k v := by
    intro k
    induction k with
    | zero => intro u hu; exact ⟨u, hu, rfl⟩
    | succ k ih =>
      intro u hu
      rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, attractorList_step (2 * k + 4) (by omega)] at hu
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
      obtain ⟨v, hv, rfl⟩ := ih w hw
      exact ⟨v, hv, rfl⟩
  have hcol' : boxEvol s es (tConv (2 * m)) ∈ attractorList (2 * (m - 2) + 4) := by
    rwa [show 2 * (m - 2) + 4 = 2 * m by omega]
  obtain ⟨v0, hv0, heq0⟩ := hstrip (m - 2) _ hcol'
  have hv0len : v0.length = 4 := a4_base_checks.2.2.1 v0 hv0
  let es' : Nat → Bool := fun t => es (tConv (2 * m) + t)
  let tr : Nat → Fin 16 := fun t =>
    match boxEvol v0 es' t with
    | [b3, b2, b1, c0] => pack4 b3 b2 b1 c0
    | _ => ⟨0, by decide⟩
  have htr_out : ∀ t, (tr t).val.testBit 0 = boxOut (boxEvol s es (tConv (2 * m) + t)) := by
    intro t
    have hlen : (boxEvol v0 es' t).length = 4 := by rw [boxEvol_length, hv0len]
    rw [boxEvol_add, heq0, boxEvol_prepend01]
    have hne : boxEvol v0 es' t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rw [boxOut_prepend01 _ _ hne]
    dsimp only [tr]
    match hcur : boxEvol v0 es' t with
    | [b3, b2, b1, c0] => rw [pack4_bit0]; rfl
    | [] => rw [hcur] at hlen; simp at hlen
    | [_] => rw [hcur] at hlen; simp at hlen
    | [_, _] => rw [hcur] at hlen; simp at hlen
    | [_, _, _] => rw [hcur] at hlen; simp at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => rw [hcur] at hlen; simp at hlen
  have htr_edge : ∀ t, edge4 (tr t) (tr (t + 1)) = true := by
    intro t
    have hlen : (boxEvol v0 es' t).length = 4 := by rw [boxEvol_length, hv0len]
    dsimp only [tr]
    match hcur : boxEvol v0 es' t with
    | [b3, b2, b1, c0] =>
      have hnxt : boxEvol v0 es' (t + 1) =
          [rule true b3 b2, rule b3 b2 b1, rule b2 b1 c0, rule b1 c0 (es' t)] := by
        simp only [boxEvol, hcur, r30RowStep]
      rw [hnxt]
      exact edge4_of_r30RowStep b3 b2 b1 c0 (es' t)
    | [] => rw [hcur] at hlen; simp at hlen
    | [_] => rw [hcur] at hlen; simp at hlen
    | [_, _] => rw [hcur] at hlen; simp at hlen
    | [_, _, _] => rw [hcur] at hlen; simp at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => rw [hcur] at hlen; simp at hlen
  rcases k4_orbit_classification htr_edge with ⟨T, hT⟩ | ⟨T, hT⟩ | ⟨T, par, hT⟩
  · left
    refine ⟨tConv (2 * m) + T, fun t ht => ?_⟩
    have := hT (t - tConv (2 * m)) (by omega)
    dsimp only at this ⊢
    rw [htr_out, show tConv (2 * m) + (t - tConv (2 * m)) = t by omega] at this
    exact this
  · right; left
    refine ⟨tConv (2 * m) + T, fun t ht => ?_⟩
    have := hT (t - tConv (2 * m)) (by omega)
    dsimp only at this ⊢
    rw [htr_out, show tConv (2 * m) + (t - tConv (2 * m)) = t by omega,
        show t - tConv (2 * m) - T = t - (tConv (2 * m) + T) by omega] at this
    exact this
  · right; right
    refine ⟨tConv (2 * m) + T, tConv (2 * m) + par, fun t ht hpar => ?_⟩
    have := hT (t - tConv (2 * m)) (by omega) (by omega)
    dsimp only at this ⊢
    rw [htr_out, show tConv (2 * m) + (t - tConv (2 * m)) = t by omega] at this
    exact this

private def sliceRow (x : Int → Bool) (t M : Nat) : List Bool :=
  (List.range M).map fun (j : Nat) => evol x t (-(M : Int) + 1 + (j : Int))

private theorem sliceRow_step (x : Int → Bool)
    {t M : Nat} (hM : 1 ≤ M) (hwall : evol x t (-(M : Int)) = true) :
    sliceRow x (t + 1) M = r30RowStep true (sliceRow x t M) (evol x t 1) := by
  have hgen : ∀ k : Nat, ∀ x0 : Int, 1 ≤ k →
      ((List.range k).map fun (j : Nat) => evol x (t + 1) (x0 + 1 + (j : Int))) =
      r30RowStep (evol x t x0) ((List.range k).map fun (j : Nat) => evol x t (x0 + 1 + (j : Int)))
        (evol x t (x0 + 1 + (k : Int))) := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ k ih =>
      intro x0 _
      cases k with
      | zero =>
        simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, r30RowStep]
        have hstep : evol x (t + 1) (x0 + 1) =
            rule (evol x t (x0 + 1 - 1)) (evol x t (x0 + 1)) (evol x t (x0 + 1 + 1)) := rfl
        rw [show x0 + 1 - 1 = x0 by omega, show x0 + 1 + 1 = x0 + 1 + ((1 : Nat) : Int) by omega] at hstep
        simpa using hstep
      | succ k' =>
        have hrange : ∀ n, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            calc List.range (n + 2)
                = List.range (n + 1) ++ [n + 1] := List.range_succ
              _ = (0 :: (List.range n).map (· + 1)) ++ [n + 1] := by rw [ihn]
              _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := rfl
              _ = 0 :: (List.range n ++ [n]).map (· + 1) := by simp
              _ = 0 :: (List.range (n + 1)).map (· + 1) := by rw [← List.range_succ]
        rw [hrange (k' + 1), List.map_cons, List.map_cons]
        have hstep1 : evol x (t + 1) (x0 + 1) =
            rule (evol x t (x0 + 1 - 1)) (evol x t (x0 + 1)) (evol x t (x0 + 1 + 1)) := rfl
        rw [show x0 + 1 - 1 = x0 by omega, show x0 + 1 + 1 = x0 + 2 by omega] at hstep1
        have hih := ih (x0 + 1) (by omega)
        have hL : List.map (fun (j : Nat) => evol x (t + 1) (x0 + 1 + (j : Int))) (List.map (· + 1) (List.range (k' + 1))) =
            List.map (fun (j : Nat) => evol x (t + 1) ((x0 + 1) + 1 + (j : Int))) (List.range (k' + 1)) := by
          rw [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          show evol x (t + 1) (x0 + 1 + ((j + 1 : Nat) : Int)) = evol x (t + 1) (x0 + 1 + 1 + (j : Int))
          congr 1; omega
        have hR : List.map (fun (j : Nat) => evol x t (x0 + 1 + (j : Int))) (List.map (· + 1) (List.range (k' + 1))) =
            List.map (fun (j : Nat) => evol x t ((x0 + 1) + 1 + (j : Int))) (List.range (k' + 1)) := by
          rw [List.map_map]
          refine List.map_congr_left fun j _ => ?_
          show evol x t (x0 + 1 + ((j + 1 : Nat) : Int)) = evol x t (x0 + 1 + 1 + (j : Int))
          congr 1; omega
        rw [hL, hR]
        rw [hrange k'] at hih ⊢
        simp only [List.map_cons, r30RowStep] at hih ⊢
        have harg1 : x0 + 1 + ((0 : Nat) : Int) = x0 + 1 := by omega
        have harg2 : x0 + 1 + 1 + ((0 : Nat) : Int) = x0 + 2 := by omega
        have harg3 : x0 + 1 + 1 + ((k' + 1 : Nat) : Int) = x0 + 1 + ((k' + 1 + 1 : Nat) : Int) := by omega
        rw [harg1, harg2, hstep1]
        rw [harg2, harg3] at hih
        exact congrArg (rule (evol x t x0) (evol x t (x0 + 1)) (evol x t (x0 + 2)) :: ·) hih
  have h := hgen M (-(M : Int)) hM
  rw [hwall, show -(M : Int) + 1 + (M : Int) = 1 by omega] at h
  exact h

private theorem sliceRow_boxOut (x : Int → Bool) (t M : Nat) (hM : 1 ≤ M) :
    boxOut (sliceRow x t M) = evol x t 0 := by
  unfold boxOut sliceRow
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLastD_concat]
  congr 1; omega

/-- Complete 8-state zero-east SCC classification for every odd width `2 * m + 1` (`m ≥ 1`):
    every width-`(2 * m + 1)` box orbit (and every `evol x` whose column `-(2 * m + 1)` is
    eventually black) eventually emits `(0111)^∞` or a Golden-Mean sequence (no adjacent `11`),
    and conversely `(0111)^∞` and every Golden-Mean sequence are realized as the exact output
    `boxOut (boxEvol s es t)` of a width-`(2 * m + 1)` box orbit. -/
theorem zero_east_odd_wall_8state_scc_classification (m : Nat) (hm : 1 ≤ m) :
    (∀ s : List Bool, s.length = 2 * m + 1 → ∀ es : Nat → Bool,
      EventuallyPeriodic0111 (fun t => boxOut (boxEvol s es t)) ∨
      EventuallyGoldenMean (fun t => boxOut (boxEvol s es t))) ∧
    (∀ x : Int → Bool, ∀ T0 : Nat,
      (∀ t, T0 ≤ t → evol x t (-(2 * (m : Int) + 1)) = true) →
      EventuallyPeriodic0111 (fun t => evol x t 0) ∨ EventuallyGoldenMean (fun t => evol x t 0)) ∧
    (∃ s : List Bool, s.length = 2 * m + 1 ∧ ∃ es : Nat → Bool,
      ∀ t, boxOut (boxEvol s es t) = decide (t % 4 ≠ 0)) ∧
    (∀ c : Nat → Bool, (∀ t, ¬ (c t = true ∧ c (t + 1) = true)) →
      ∃ s : List Bool, s.length = 2 * m + 1 ∧ ∃ es : Nat → Bool,
        ∀ t, boxOut (boxEvol s es t) = c t) := by
  refine ⟨fun s hs es => boxEvol_odd_classification m hm s hs es, ?_, ?_, ?_⟩
  · intro x T0 hwall
    let s0 := sliceRow x T0 (2 * m + 1)
    let es : Nat → Bool := fun k => evol x (T0 + k) 1
    have hs0len : s0.length = 2 * m + 1 := by simp [s0, sliceRow]
    have hmatch : ∀ k, boxEvol s0 es k = sliceRow x (T0 + k) (2 * m + 1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [boxEvol, ih]
        rw [show T0 + (k + 1) = (T0 + k) + 1 by omega]
        exact (sliceRow_step x (by omega) (by
          have := hwall (T0 + k) (by omega)
          rwa [show -((2 * m + 1 : Nat) : Int) = -(2 * (m : Int) + 1) by omega])).symm
    have hout : ∀ k, boxOut (boxEvol s0 es k) = evol x (T0 + k) 0 := by
      intro k; rw [hmatch k]; exact sliceRow_boxOut x (T0 + k) (2 * m + 1) (by omega)
    rcases boxEvol_odd_classification m hm s0 hs0len es with ⟨T, hT⟩ | ⟨T, hT⟩
    · left
      refine ⟨T0 + T, fun t ht => ?_⟩
      have := hT (t - T0) (by omega)
      dsimp only at this ⊢
      rw [hout, show T0 + (t - T0) = t by omega, show t - T0 - T = t - (T0 + T) by omega] at this
      exact this
    · right
      refine ⟨T0 + T, fun t ht => ?_⟩
      have := hT (t - T0) (by omega)
      dsimp only at this ⊢
      rw [hout, hout, show T0 + (t - T0) = t by omega, show T0 + (t - T0 + 1) = t + 1 by omega] at this
      exact this
  · let v0 : List Bool := [false, false, false]
    let es : Nat → Bool := fun _ => true
    refine ⟨prepend01 (m - 1) v0, by rw [prepend01_length]; simp [v0]; omega, es, ?_⟩
    have h4 : ∀ t,
        (t % 4 = 0 → boxEvol v0 es t = [false, false, false]) ∧
        (t % 4 = 1 → boxEvol v0 es t = [true, false, true]) ∧
        (t % 4 = 2 → boxEvol v0 es t = [false, false, true]) ∧
        (t % 4 = 3 → boxEvol v0 es t = [true, true, true]) := by
      intro t
      induction t with
      | zero => exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
      | succ t ih =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; simp only [boxEvol, ih.2.2.2 (by omega), es, r30RowStep, rule]; rfl
        · intro h; simp only [boxEvol, ih.1 (by omega), es, r30RowStep, rule]; rfl
        · intro h; simp only [boxEvol, ih.2.1 (by omega), es, r30RowStep, rule]; rfl
        · intro h; simp only [boxEvol, ih.2.2.1 (by omega), es, r30RowStep, rule]; rfl
    intro t
    rw [boxEvol_prepend01]
    have hne : boxEvol v0 es t ≠ [] := by
      intro h; have hl := boxEvol_length v0 es t; rw [h] at hl; simp [v0] at hl
    rw [boxOut_prepend01 _ _ hne]
    have hc : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · rw [(h4 t).1 h, h]; rfl
    · rw [(h4 t).2.1 h, h]; rfl
    · rw [(h4 t).2.2.1 h, h]; rfl
    · rw [(h4 t).2.2.2 h, h]; rfl
  · intro c hgm
    let v0 : List Bool := [false, true, c 0]
    let es : Nat → Bool := fun t => !(c (t + 1))
    refine ⟨prepend01 (m - 1) v0, by rw [prepend01_length]; simp [v0]; omega, es, ?_⟩
    have hstate : ∀ t, boxEvol v0 es t = [false, true, c t] := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [boxEvol, ih, r30RowStep, es]
        cases hct : c t
        · cases hct1 : c (t + 1) <;> rfl
        · have hct1 : c (t + 1) = false := by
            cases h1 : c (t + 1)
            · rfl
            · exact absurd ⟨hct, h1⟩ (hgm t)
          rw [hct1]; rfl
    intro t
    rw [boxEvol_prepend01, hstate t]
    rw [boxOut_prepend01 _ _ (by simp)]
    rfl

/-- Complete 16-state zero-east SCC classification for every even width `2 * m` (`m ≥ 2`):
    every width-`(2 * m)` box orbit (and every `evol x` whose column `-2 * m` is eventually black)
    eventually emits `1^∞`, `(0011)^∞`, or a one-parity sequence, and conversely `1^∞`, `(0011)^∞`,
    and every one-parity sequence are realized as the exact output `boxOut (boxEvol s es t)` of a
    width-`(2 * m)` box orbit. -/
theorem zero_east_even_wall_16state_scc_classification (m : Nat) (hm : 2 ≤ m) :
    (∀ s : List Bool, s.length = 2 * m → ∀ es : Nat → Bool,
      EventuallyAllOne (fun t => boxOut (boxEvol s es t)) ∨
      EventuallyPeriodic0011 (fun t => boxOut (boxEvol s es t)) ∨
      EventuallyOneParity (fun t => boxOut (boxEvol s es t))) ∧
    (∀ x : Int → Bool, ∀ T0 : Nat,
      (∀ t, T0 ≤ t → evol x t (-(2 * (m : Int))) = true) →
      EventuallyAllOne (fun t => evol x t 0) ∨
      EventuallyPeriodic0011 (fun t => evol x t 0) ∨
      EventuallyOneParity (fun t => evol x t 0)) ∧
    (∃ s : List Bool, s.length = 2 * m ∧ ∃ es : Nat → Bool,
      ∀ t, boxOut (boxEvol s es t) = true) ∧
    (∃ s : List Bool, s.length = 2 * m ∧ ∃ es : Nat → Bool,
      ∀ t, boxOut (boxEvol s es t) = decide (2 ≤ t % 4)) ∧
    (∀ c : Nat → Bool, ∀ par : Nat, (∀ t, t % 2 = par % 2 → c t = false) →
      ∃ s : List Bool, s.length = 2 * m ∧ ∃ es : Nat → Bool,
        ∀ t, boxOut (boxEvol s es t) = c t) := by
  refine ⟨fun s hs es => boxEvol_even_classification m hm s hs es, ?_, ?_, ?_, ?_⟩
  · intro x T0 hwall
    let s0 := sliceRow x T0 (2 * m)
    let es : Nat → Bool := fun k => evol x (T0 + k) 1
    have hs0len : s0.length = 2 * m := by simp [s0, sliceRow]
    have hmatch : ∀ k, boxEvol s0 es k = sliceRow x (T0 + k) (2 * m) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [boxEvol, ih]
        rw [show T0 + (k + 1) = (T0 + k) + 1 by omega]
        exact (sliceRow_step x (by omega) (by
          have := hwall (T0 + k) (by omega)
          rwa [show -((2 * m : Nat) : Int) = -(2 * (m : Int)) by omega])).symm
    have hout : ∀ k, boxOut (boxEvol s0 es k) = evol x (T0 + k) 0 := by
      intro k; rw [hmatch k]; exact sliceRow_boxOut x (T0 + k) (2 * m) (by omega)
    rcases boxEvol_even_classification m hm s0 hs0len es with ⟨T, hT⟩ | ⟨T, hT⟩ | ⟨T, par, hT⟩
    · left
      refine ⟨T0 + T, fun t ht => ?_⟩
      have := hT (t - T0) (by omega)
      dsimp only at this ⊢
      rw [hout, show T0 + (t - T0) = t by omega] at this
      exact this
    · right; left
      refine ⟨T0 + T, fun t ht => ?_⟩
      have := hT (t - T0) (by omega)
      dsimp only at this ⊢
      rw [hout, show T0 + (t - T0) = t by omega, show t - T0 - T = t - (T0 + T) by omega] at this
      exact this
    · right; right
      refine ⟨T0 + T, T0 + par, fun t ht hpar => ?_⟩
      have := hT (t - T0) (by omega) (by omega)
      dsimp only at this ⊢
      rw [hout, show T0 + (t - T0) = t by omega] at this
      exact this
  · let v0 : List Bool := [false, true, false, true]
    let es : Nat → Bool := fun _ => false
    refine ⟨prepend01 (m - 2) v0, by rw [prepend01_length]; simp [v0]; omega, es, ?_⟩
    have hfix : ∀ t, boxEvol v0 es t = v0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simp only [boxEvol, ih, v0, es, r30RowStep, rule]; rfl
    intro t
    rw [boxEvol_prepend01, hfix t, boxOut_prepend01 _ _ (by simp [v0])]; rfl
  · let v0 : List Bool := [false, false, true, false]
    let es : Nat → Bool := fun t => decide (t % 4 == 0)
    refine ⟨prepend01 (m - 2) v0, by rw [prepend01_length]; simp [v0]; omega, es, ?_⟩
    have h4 : ∀ t,
        (t % 4 = 0 → boxEvol v0 es t = [false, false, true, false]) ∧
        (t % 4 = 1 → boxEvol v0 es t = [true, true, true, false]) ∧
        (t % 4 = 2 → boxEvol v0 es t = [false, false, false, true]) ∧
        (t % 4 = 3 → boxEvol v0 es t = [true, false, true, true]) := by
      intro t
      induction t with
      | zero => exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
      | succ t ih =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; simp only [boxEvol, ih.2.2.2 (by omega), es, r30RowStep, rule]
          have : t % 4 = 3 := by omega
          simp [this]
        · intro h; simp only [boxEvol, ih.1 (by omega), es, r30RowStep, rule]
          have : t % 4 = 0 := by omega
          simp [this]
        · intro h; simp only [boxEvol, ih.2.1 (by omega), es, r30RowStep, rule]
          have : t % 4 = 1 := by omega
          simp [this]
        · intro h; simp only [boxEvol, ih.2.2.1 (by omega), es, r30RowStep, rule]
          have : t % 4 = 2 := by omega
          simp [this]
    intro t
    rw [boxEvol_prepend01]
    have hne : boxEvol v0 es t ≠ [] := by
      intro h; have hl := boxEvol_length v0 es t; rw [h] at hl; simp [v0] at hl
    rw [boxOut_prepend01 _ _ hne]
    have hc : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · rw [(h4 t).1 h, h]; rfl
    · rw [(h4 t).2.1 h, h]; rfl
    · rw [(h4 t).2.2.1 h, h]; rfl
    · rw [(h4 t).2.2.2 h, h]; rfl
  · intro c par hpar
    let v0 : List Bool := if 0 % 2 = par % 2 then [false, true, false, false] else [false, true, true, c 0]
    let es : Nat → Bool := fun t => if t % 2 = par % 2 then c (t + 1) else true
    refine ⟨prepend01 (m - 2) v0, by rw [prepend01_length]; dsimp only [v0]; split <;> simp <;> omega, es, ?_⟩
    have hstate : ∀ t,
        boxEvol v0 es t =
          if t % 2 = par % 2 then [false, true, false, false] else [false, true, true, c t] := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [boxEvol, ih, es]
        by_cases hp : t % 2 = par % 2
        · have hp1 : ¬ ((t + 1) % 2 = par % 2) := by omega
          simp only [hp, ↓reduceIte, hp1, r30RowStep]
          cases c (t + 1) <;> rfl
        · have hp1 : (t + 1) % 2 = par % 2 := by omega
          simp only [hp, ↓reduceIte, hp1, r30RowStep]
          cases c t <;> rfl
    intro t
    rw [boxEvol_prepend01, hstate t]
    by_cases hp : t % 2 = par % 2
    · simp only [hp, ↓reduceIte]
      rw [boxOut_prepend01 _ _ (by simp)]
      exact (hpar t hp).symm
    · simp only [hp, ↓reduceIte]
      rw [boxOut_prepend01 _ _ (by simp)]
      rfl

/-! ### Universal `p ≤ 8` primitive word exclusion (`51 / 71` for all `M ≥ 3`) -/

/-- Whether `w` is a canonical primitive binary necklace (lexicographically minimal among its
    rotations, with strictly smallest period `w.length`). -/
def isPrimitiveNecklace (w : List Bool) : Bool :=
  let p := w.length
  (p > 0) &&
  (List.range p).all (fun k =>
    if k == 0 then true else List.lex w (w.drop (k % p) ++ w.take (k % p)) (fun a b => !a && b))

/-- All canonical primitive binary necklaces of period `p = 1..8` (exact count `71`). -/
def primitiveNecklacesLe8 : List (List Bool) :=
  ((List.range 8).flatMap fun i => allLists (i + 1)).filter isPrimitiveNecklace

/-- Exact admissibility predicate for odd widths `M ≥ 3`: `(0111)^∞` or cyclic Golden-Mean. -/
def admittedOddWall (w : List Bool) : Bool :=
  let p := w.length
  (w == [false, true, true, true]) ||
    ((p > 0) && (List.range p).all (fun i => !(w.getD i false && w.getD ((i + 1) % p) false)))

/-- Exact admissibility predicate for even widths `M ≥ 4`: `1^∞`, `(0011)^∞`, or cyclic one-parity. -/
def admittedEvenWall (w : List Bool) : Bool :=
  let p := w.length
  (w == [true]) || (w == [false, false, true, true]) ||
    ((p > 0) &&
      (w.all (· == false) ||
        ((p % 2 == 0) &&
          ((List.range p).all (fun i => if i % 2 == 0 then !(w.getD i false) else true) ||
           (List.range p).all (fun i => if i % 2 == 1 then !(w.getD i false) else true)))))

/-- A sequence `f : Nat → Bool` eventually emits periodic word `w` in some rotation. -/
def EventuallyEmitsWord (f : Nat → Bool) (w : List Bool) : Prop :=
  0 < w.length ∧ ∃ T, ∀ t, T ≤ t → f t = w.getD ((t - T) % w.length) false

private theorem p1_8_counts :
    primitiveNecklacesLe8.length = 71 ∧
    (primitiveNecklacesLe8.filter (fun w => !admittedOddWall w)).length = 53 ∧
    (primitiveNecklacesLe8.filter (fun w => !admittedEvenWall w)).length = 61 ∧
    (primitiveNecklacesLe8.filter (fun w => !admittedOddWall w && !admittedEvenWall w)).length = 51 ∧
    (primitiveNecklacesLe8.filter (fun w => admittedOddWall w && admittedEvenWall w)) =
      [ [false], [false, true], [false, false, false, true],
        [false, false, false, false, false, true], [false, false, false, true, false, true],
        [false, false, false, false, false, false, false, true],
        [false, false, false, false, false, true, false, true],
        [false, false, false, true, false, true, false, true] ] := by
  decide

private theorem not_admittedOdd_implies_excluded {f : Nat → Bool} {w : List Bool}
    (hw : w ∈ primitiveNecklacesLe8) (hbad : admittedOddWall w = false)
    (hemit : EventuallyEmitsWord f w) :
    ¬ (EventuallyPeriodic0111 f ∨ EventuallyGoldenMean f) := by
  obtain ⟨hwpos, Tw, hTw⟩ := hemit
  have h11 : ∃ i, i < w.length ∧ w.getD i false = true ∧ w.getD ((i + 1) % w.length) false = true := by
    have hcheck : ∀ u ∈ primitiveNecklacesLe8, admittedOddWall u = false →
        ∃ i ∈ List.range u.length, u.getD i false = true ∧ u.getD ((i + 1) % u.length) false = true := by
      decide
    obtain ⟨i, hi, h1, h2⟩ := hcheck w hw hbad
    exact ⟨i, List.mem_range.mp hi, h1, h2⟩
  have hnot0111 : ∀ r : Nat, r < 4 →
      ∃ j, j < 4 * w.length ∧ w.getD (j % w.length) false ≠ decide ((j + r) % 4 ≠ 0) := by
    have hcheck : ∀ u ∈ primitiveNecklacesLe8, admittedOddWall u = false →
        ∀ r ∈ List.range 4,
          ∃ j ∈ List.range (4 * u.length), u.getD (j % u.length) false ≠ decide ((j + r) % 4 ≠ 0) := by
      decide
    intro r hr
    obtain ⟨j, hj, hne⟩ := hcheck w hw hbad r (List.mem_range.mpr hr)
    exact ⟨j, List.mem_range.mp hj, hne⟩
  rintro (⟨T0, hT0⟩ | ⟨T0, hT0⟩)
  · let M0 := ((max Tw T0) / w.length + 1) * w.length
    have hM0 : max Tw T0 ≤ Tw + M0 := by
      have : max Tw T0 < M0 := by
        dsimp only [M0]
        have hdm := Nat.div_add_mod (max Tw T0) w.length
        rw [Nat.mul_comm] at hdm
        have hml := Nat.mod_lt (max Tw T0) hwpos
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    let r := (Tw + M0 - T0) % 4
    obtain ⟨j, _, hj⟩ := hnot0111 r (Nat.mod_lt _ (by omega))
    have ht1 := hTw (Tw + M0 + j) (by omega)
    have ht2 := hT0 (Tw + M0 + j) (by omega)
    have hmod1 : (Tw + M0 + j - Tw) % w.length = j % w.length := by
      rw [show Tw + M0 + j - Tw = M0 + j by omega]
      dsimp only [M0]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have hmod2 : (Tw + M0 + j - T0) % 4 = (j + r) % 4 := by
      have hsub : Tw + M0 + j - T0 = j + (Tw + M0 - T0) := by omega
      rw [hsub, Nat.add_mod, Nat.add_mod j r]
      simp [r]
    rw [hmod1] at ht1; rw [hmod2] at ht2
    exact hj (ht1.symm.trans ht2)
  · obtain ⟨i, _, hi1, hi2⟩ := h11
    let M0 := ((max Tw T0) / w.length + 1) * w.length
    have hM0 : max Tw T0 ≤ Tw + M0 := by
      have : max Tw T0 < M0 := by
        dsimp only [M0]
        have hdm := Nat.div_add_mod (max Tw T0) w.length
        rw [Nat.mul_comm] at hdm
        have hml := Nat.mod_lt (max Tw T0) hwpos
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have ht1 := hTw (Tw + M0 + i) (by omega)
    have ht2 := hTw (Tw + M0 + i + 1) (by omega)
    have hmod1 : (Tw + M0 + i - Tw) % w.length = i := by
      rw [show Tw + M0 + i - Tw = M0 + i by omega]
      dsimp only [M0]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hmod2 : (Tw + M0 + i + 1 - Tw) % w.length = (i + 1) % w.length := by
      rw [show Tw + M0 + i + 1 - Tw = M0 + (i + 1) by omega]
      dsimp only [M0]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hmod1, hi1] at ht1
    rw [hmod2, hi2] at ht2
    exact hT0 (Tw + M0 + i) (by omega) ⟨ht1, ht2⟩

private theorem not_admittedEven_implies_excluded {f : Nat → Bool} {w : List Bool}
    (hw : w ∈ primitiveNecklacesLe8) (hbad : admittedEvenWall w = false)
    (hemit : EventuallyEmitsWord f w) :
    ¬ (EventuallyAllOne f ∨ EventuallyPeriodic0011 f ∨ EventuallyOneParity f) := by
  obtain ⟨hwpos, Tw, hTw⟩ := hemit
  have hnot1 : ∃ i, i < w.length ∧ w.getD i false = false := by
    have hcheck : ∀ u ∈ primitiveNecklacesLe8, admittedEvenWall u = false →
        ∃ i ∈ List.range u.length, u.getD i false = false := by decide
    obtain ⟨i, hi, h0⟩ := hcheck w hw hbad
    exact ⟨i, List.mem_range.mp hi, h0⟩
  have hnot0011 : ∀ r : Nat, r < 4 →
      ∃ j, j < 4 * w.length ∧ w.getD (j % w.length) false ≠ decide (2 ≤ (j + r) % 4) := by
    have hcheck : ∀ u ∈ primitiveNecklacesLe8, admittedEvenWall u = false →
        ∀ r ∈ List.range 4,
          ∃ j ∈ List.range (4 * u.length), u.getD (j % u.length) false ≠ decide (2 ≤ (j + r) % 4) := by
      decide
    intro r hr
    obtain ⟨j, hj, hne⟩ := hcheck w hw hbad r (List.mem_range.mpr hr)
    exact ⟨j, List.mem_range.mp hj, hne⟩
  have hnotpar : ∀ r : Nat, r < 2 →
      ∃ j, j < 2 * w.length ∧ j % 2 = r ∧ w.getD (j % w.length) false = true := by
    have hcheck : ∀ u ∈ primitiveNecklacesLe8, admittedEvenWall u = false →
        ∀ r ∈ List.range 2,
          ∃ j ∈ List.range (2 * u.length), j % 2 = r ∧ u.getD (j % u.length) false = true := by
      decide
    intro r hr
    obtain ⟨j, hj, hp, h1⟩ := hcheck w hw hbad r (List.mem_range.mpr hr)
    exact ⟨j, List.mem_range.mp hj, hp, h1⟩
  rintro (⟨T0, hT0⟩ | ⟨T0, hT0⟩ | ⟨T0, par, hT0⟩)
  · obtain ⟨i, _, hi0⟩ := hnot1
    let M0 := ((max Tw T0) / w.length + 1) * w.length
    have hM0 : max Tw T0 ≤ Tw + M0 := by
      have : max Tw T0 < M0 := by
        dsimp only [M0]
        have hdm := Nat.div_add_mod (max Tw T0) w.length
        rw [Nat.mul_comm] at hdm
        have hml := Nat.mod_lt (max Tw T0) hwpos
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have ht1 := hTw (Tw + M0 + i) (by omega)
    have ht2 := hT0 (Tw + M0 + i) (by omega)
    have hmod1 : (Tw + M0 + i - Tw) % w.length = i := by
      rw [show Tw + M0 + i - Tw = M0 + i by omega]
      dsimp only [M0]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1, hi0] at ht1
    rw [ht1] at ht2; cases ht2
  · let M0 := ((max Tw T0) / w.length + 1) * w.length
    have hM0 : max Tw T0 ≤ Tw + M0 := by
      have : max Tw T0 < M0 := by
        dsimp only [M0]
        have hdm := Nat.div_add_mod (max Tw T0) w.length
        rw [Nat.mul_comm] at hdm
        have hml := Nat.mod_lt (max Tw T0) hwpos
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    let r := (Tw + M0 - T0) % 4
    obtain ⟨j, _, hj⟩ := hnot0011 r (Nat.mod_lt _ (by omega))
    have ht1 := hTw (Tw + M0 + j) (by omega)
    have ht2 := hT0 (Tw + M0 + j) (by omega)
    have hmod1 : (Tw + M0 + j - Tw) % w.length = j % w.length := by
      rw [show Tw + M0 + j - Tw = M0 + j by omega]
      dsimp only [M0]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have hmod2 : (Tw + M0 + j - T0) % 4 = (j + r) % 4 := by
      have hsub : Tw + M0 + j - T0 = j + (Tw + M0 - T0) := by omega
      rw [hsub, Nat.add_mod, Nat.add_mod j r]
      simp [r]
    rw [hmod1] at ht1; rw [hmod2] at ht2
    exact hj (ht1.symm.trans ht2)
  · let M0 := ((max Tw T0) / w.length + 1) * (2 * w.length)
    have hM0 : max Tw T0 ≤ Tw + M0 := by
      have : max Tw T0 < M0 := by
        dsimp only [M0]
        have hdm := Nat.div_add_mod (max Tw T0) w.length
        rw [Nat.mul_comm] at hdm
        have hml := Nat.mod_lt (max Tw T0) hwpos
        have h1 : max Tw T0 < ((max Tw T0) / w.length + 1) * w.length := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : ((max Tw T0) / w.length + 1) * w.length ≤
            ((max Tw T0) / w.length + 1) * (2 * w.length) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      omega
    let r := if Tw % 2 = par % 2 then 0 else 1
    obtain ⟨j, _, hjp, hj1⟩ := hnotpar r (by dsimp only [r]; split <;> omega)
    have ht1 := hTw (Tw + M0 + j) (by omega)
    have ht2 := hT0 (Tw + M0 + j) (by omega) (by
      have hM0even : M0 % 2 = 0 := by
        dsimp only [M0]
        rw [show ((max Tw T0) / w.length + 1) * (2 * w.length) =
          2 * (((max Tw T0) / w.length + 1) * w.length) by rw [Nat.mul_left_comm]]
        exact Nat.mul_mod_right 2 _
      dsimp only [r] at hjp
      split at hjp <;> omega)
    have hmod1 : (Tw + M0 + j - Tw) % w.length = j % w.length := by
      rw [show Tw + M0 + j - Tw = ((max Tw T0) / w.length + 1) * 2 * w.length + j by
        dsimp only [M0]; rw [Nat.mul_assoc]; omega]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [hmod1, hj1] at ht1
    rw [ht1] at ht2; cases ht2

/-- Exact classification of all `71` canonical primitive binary necklaces of period `p = 1..8`:
    `53` fail `admittedOddWall`, `61` fail `admittedEvenWall`, `51` fail both, and `8` pass both.
    None of the `51` universally excluded words can be eventually emitted at the right boundary
    of any `boxEvol` orbit of any width `M ≥ 3`. -/
theorem const1_p1_8_universal_word_exclusion :
    primitiveNecklacesLe8.length = 71 ∧
    (primitiveNecklacesLe8.filter (fun w => !admittedOddWall w)).length = 53 ∧
    (primitiveNecklacesLe8.filter (fun w => !admittedEvenWall w)).length = 61 ∧
    (primitiveNecklacesLe8.filter (fun w => !admittedOddWall w && !admittedEvenWall w)).length = 51 ∧
    (primitiveNecklacesLe8.filter (fun w => admittedOddWall w && admittedEvenWall w)).length = 8 ∧
    (∀ w ∈ primitiveNecklacesLe8,
      admittedOddWall w = false → admittedEvenWall w = false →
      ∀ M, 3 ≤ M → ∀ s : List Bool, s.length = M → ∀ es : Nat → Bool,
        ¬ EventuallyEmitsWord (fun t => boxOut (boxEvol s es t)) w) := by
  refine ⟨p1_8_counts.1, p1_8_counts.2.1, p1_8_counts.2.2.1, p1_8_counts.2.2.2.1, ?_, ?_⟩
  · rw [p1_8_counts.2.2.2.2]; rfl
  · intro w hw hodd heven M hM s hs es hemit
    by_cases hpar : M % 2 = 1
    · have hcls := boxEvol_odd_classification (M / 2) (by omega) s (by omega) es
      exact not_admittedOdd_implies_excluded hw hodd hemit hcls
    · have hcls := boxEvol_even_classification (M / 2) (by omega) s (by omega) es
      exact not_admittedEven_implies_excluded hw heven hemit hcls

end Ruliology.CellularAutomata.Rule30VerticalOneWallCollapse
