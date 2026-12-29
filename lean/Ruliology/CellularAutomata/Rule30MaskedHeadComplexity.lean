module

public import Ruliology.CellularAutomata.Rule30ConstantWallComplexity
public import Ruliology.CellularAutomata.Rule30MaskedPacking
public import Ruliology.CellularAutomata.Rule30BlackPhaseEscape
public import Ruliology.CellularAutomata.Rule30DrivenLeftDepthTwo
public import Ruliology.CellularAutomata.Rule30Certificates.DirectColumnCopies

/-!
# Rule 30: masked-head complexity, head silencing, and boundary control

Take the driven left half `Rule30DrivenLeft.L c s` from a finite nonzero start `s` with leftmost
black cell at `-m` (`m ≥ 1`, white beyond) and head `head c s t = L c s t (-1)`
(`Rule30ConstantWallComplexity.head`). Whereas `Rule30ConstantWallComplexity` obtains factor
complexity for `head c s` under eventually constant drivers, this module studies arbitrary
drivers `c : Nat → Bool` in three parts.

Section 1 (3-letter masked-head stream, repeat bound, packing, and base-3 complexity):
* `maskedHead c s t` records `2` when `head c s t = true`, `1` when `head c s t = false` and
  `c t = true`, and `0` when both are `false` (the one-sided driven-half counterpart of the
  full-line masked observations in `Rule30FiniteMaskedJen.determine`, `Rule30MaskedRepeatLags`,
  `Rule30RepeatRecurrence`, and `Rule30DirectColumn.masked_no_copies`, here for arbitrary drivers
  `c` not assumed realizable on a full line). Agreement of `maskedHead` is equivalent to agreement
  of `head` and `head || c` (`maskedHead_eq_iff`), propagating row agreement leftward across
  `d ≥ 1` for arbitrary pairs `(c₁, s₁)` and `(c₂, s₂)` (`rows_agree_of_maskedHead_eq`, a variant
  of `Rule30ConstantWallComplexity.rows_agree` requiring wall agreement only through `head || c`,
  for columns `d ≥ 1`).
* Combining `rows_agree_of_maskedHead_eq` with `Rule30DrivenLeft.edge` establishes
  `Rule30RepeatRecurrence.Bound (maskedHead c s) (m - 1)` (`maskedHead_bound`), immediately giving
  exclusion of standard episturmian images (`maskedHead_no_standard_image`, via
  `Rule30RepeatRecurrence.no_standard_image`) and—via `Rule30MaskedPacking.packing`—the explicit
  packing bound `Packed (maskedHead c s) n (n + n / 5 - (m - 1)) (2 * n + (m - 1))`
  (`maskedHead_packing`, the 3-letter masked counterpart of `Rule30OrbitWords.driven_pair_gap`,
  tightening the offset from `m` to `m - 1` while hiding `c t` on black head ticks). Converting
  `Packed` witnesses to the base-3 factor count `factorCount3` (`le_factorCount3_of_packed`) gives
  `n + n / 5 - (m - 1) ≤ factorCount3 (maskedHead c s) n` (`maskedHead_factorCount3_ge`),
  unbounded additive excess (`maskedHead_complexity`, `maskedHead_not_bounded_excess`), and
  combining `rows_agree_of_maskedHead_eq` with `Rule30ConstantWallComplexity.D_black_unbounded`
  gives driver-general bounded lag (`maskedHead_bounded_lag`), absence of bounded-deficit copies
  (`maskedHead_not_copies`), and non-periodicity (`maskedHead_not_eventuallyPeriodic`).

Section 2 (product bound and head-silencing feedback drivers):
* The length-`n` blocks of `maskedHead c s` are determined by the pair of length-`n` blocks of
  `head c s` and `c`, giving `factorCount3 (maskedHead c s) n ≤ factorCount (head c s) n *
  factorCount c n` (`maskedHead_factorCount3_le_mul`) and hence `n + n / 5 - (m - 1) ≤
  factorCount (head c s) n * factorCount c n` (`maskedHead_factor_product_ge`).
* For every finite nonzero start `s` with leftmost black cell `-m` and every initial driver `c₀`,
  `head c₀ s` hits `false` by time `firstWhiteBound m = if m % 2 = 1 then m + 1 else m - 1`
  (`exists_head_false_le`), and switching at that time to feedback `c (T₀ + k) = L c s (T₀ + k)
  (-2)` silences the head forever (`exists_quiet_driver`).
* Whenever `head c s` is eventually white from `T₀`, the shifted left half `L c s (T₀ + k) (p - 1)`
  evolves as the zero-boundary left half from `shiftLeft (L c s T₀)` (directly from
  `Rule30DrivenLeftDepthTwo.L_column` at `j = -1`, `a = T₀`) and `c (T₀ + k)` equals its head
  (`driver_eq_zero_wall_head_of_eventually_white`). Hence every head-silencing driver has
  unbounded additive factor-complexity excess (`driver_complexity_of_eventually_white_head`), is
  not Sturmian (`driver_not_sturmian_of_eventually_white_head`), and has no bounded-deficit copies
  (`driver_not_copies_of_eventually_white_head`).
* Whenever `head c s` is eventually periodic from `T₀`, `c` is not eventually periodic
  (`driver_not_eventuallyPeriodic_of_head_eventuallyPeriodic`, contrapositive of
  `Rule30DrivenLeft.col_neg_one_not_periodic`) and same-phase repeats of `c` from `T₀` onward
  (`T₀ ≤ i`) with bounded slack have bounded lag
  (`driver_same_phase_bounded_lag_of_head_eventuallyPeriodic`).

Section 3 (feedback-control characterization and open-conjecture equivalences):
* Alongside the column-`0` admissibility reductions `Rule30DrivenLeft.cell_eq_L_effective`,
  `Rule30BlackPhaseEscape.L_eq_effective_of_admissible`, and
  `Rule30XorBoundaryLeftHalf.driven_eq_srow_of_black_phase` (which rewrites an admissible left half
  directly as the XOR-boundary evolution `srow (fun t => w t && w (t + 1))`), this section works at
  column `-1` under an arbitrary driver `c`: with `effBoundary h t = h t && h (t + 1)`, any driver
  achieving `head c s = h` shifts the left half onto `L (effBoundary h) (shiftLeft s)`
  (`L_shift_eq_L_effBoundary`, derived directly from `Rule30DrivenLeftDepthTwo.L_column` at
  `j = -1`, `a = 0` followed by `Rule30BlackPhaseEscape.L_eq_effective_of_admissible`), and `h` is
  realizable as `head c s` for some driver `c` iff `h 0 = s (-1)` and
  `head (effBoundary h) (shiftLeft s) t = !h (t + 1)` whenever `h t = true`
  (`exists_driver_with_head_iff`).
* While the necessity direction of the equivalences below corresponds to
  `Rule30DrivenLeftDepthTwo.L_column` together with `Rule30BlackPhaseEscape`
  (`L_eq_effective_of_admissible`, `UBEAt_two_iff_Q01`, `UBE_isolated_iff_zeroDriven_periodic`,
  `UBEAt_three_iff_Q001_and_C3w0`) and `Rule30ZeroBoundary.Q01_iff_staged`, the contribution here
  is the converse feedback-driver synthesis (`exists_driver_with_head_iff`), the per-word `001` vs
  `011` split, and the arbitrary-transient free-driver formulation. This yields public two-way
  equivalences (with arbitrary transients `T`) between `Rule30ZeroBoundary.Q01`,
  `Rule30EtherThree.Q001`, and `Rule30EtherThree.C3w Rule30EtherThree.w011` and the impossibility
  of steering `head c s` into an eventually alternating, eventually `001`, or eventually `011`
  tail from any finite nonzero start (`Q01_iff_no_driver_eventually_alternating`,
  `Q001_iff_no_driver_eventually_001`, `C3w_011_iff_no_driver_eventually_011`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30MaskedHeadComplexity

open Rule30Jen (rule EventuallyPeriodic)
open Rule30DrivenLeft (L L_col0 L_succ L_zero L_add edge col_neg_one_not_periodic
  bounded_all_white_or_has_edge)
open Rule30DrivenLeftDepthTwo (L_column L_congr_start L_congr_wall)
open Rule30BlackPhaseEscape (L_eq_effective_of_admissible)
open Rule30ConstantWallComplexity (head D D_black_unbounded sideways head_bounded_lag
  head_complexity factorCount_shift_le)
open Rule30ZeroWallDiagonals (countBelow countBelow_succ_pos countBelow_succ_neg
  countBelow_lt_of blk blk_lt blk_eq_iff Occurs factorCount)
open Rule30RepeatRecurrence (Match Bound Standard no_standard_image)
open Rule30MaskedPacking (Packed packing)
open Rule30LeftUnbounded (pigeonhole)

/-! ### Section 1: 3-letter masked-head stream, repeat bound, packing, and base-3 complexity -/

/-- The 3-letter masked-head observation at time `t`: `2` when `head c s t` is black, `1` when
`head c s t` is white and the driver `c t` is black, and `0` when both are white. -/
def maskedHead (c : Nat → Bool) (s : Int → Bool) (t : Nat) : Nat :=
  if head c s t then 2 else if c t then 1 else 0

/-- Eventual periodicity of a `Nat`-valued sequence. -/
def EventuallyPeriodicNat (f : Nat → Nat) : Prop :=
  ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t

theorem maskedHead_lt_three (c : Nat → Bool) (s : Int → Bool) (t : Nat) :
    maskedHead c s t < 3 := by
  unfold maskedHead
  cases head c s t <;> cases c t <;> decide

/-- Two masked-head observations agree iff both heads agree and the masked right inputs
`head || c` agree. -/
theorem maskedHead_eq_iff (c₁ c₂ : Nat → Bool) (s₁ s₂ : Int → Bool) (t : Nat) :
    maskedHead c₁ s₁ t = maskedHead c₂ s₂ t ↔
      head c₁ s₁ t = head c₂ s₂ t ∧ (head c₁ s₁ t || c₁ t) = (head c₂ s₂ t || c₂ t) := by
  unfold maskedHead
  cases head c₁ s₁ t <;> cases c₁ t <;> cases head c₂ s₂ t <;> cases c₂ t <;> decide

/-- Agreeing masked-head prefixes of length `n` force row agreement throughout the triangle
`1 ≤ d` and `d + r ≤ n`, for arbitrary drivers `c₁, c₂` and starts `s₁, s₂` (driven-half
counterpart of `Rule30FiniteMaskedJen.determine`). -/
theorem rows_agree_of_maskedHead_eq {c₁ c₂ : Nat → Bool} {s₁ s₂ : Int → Bool} {n : Nat}
    (h : ∀ r, r < n → maskedHead c₁ s₁ r = maskedHead c₂ s₂ r) :
    ∀ d r, 1 ≤ d → d + r ≤ n → L c₁ s₁ r (-(d : Int)) = L c₂ s₂ r (-(d : Int)) := by
  have pair : ∀ k,
      (∀ r, k + 1 + r ≤ n →
        L c₁ s₁ r (-((k + 1 : Nat) : Int)) = L c₂ s₂ r (-((k + 1 : Nat) : Int))) ∧
      (∀ r, k + 2 + r ≤ n →
        L c₁ s₁ r (-((k + 2 : Nat) : Int)) = L c₂ s₂ r (-((k + 2 : Nat) : Int))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · exact ((maskedHead_eq_iff c₁ c₂ s₁ s₂ r).1 (h r (by omega))).1
      · have h0 := (maskedHead_eq_iff c₁ c₂ s₁ s₂ r).1 (h r (by omega))
        have h1 := (maskedHead_eq_iff c₁ c₂ s₁ s₂ (r + 1)).1 (h (r + 1) (by omega))
        rw [sideways (c := c₁) (s := s₁) 0 r, sideways (c := c₂) (s := s₂) 0 r,
          show -((0 : Nat) : Int) = 0 by omega, L_col0, L_col0]
        exact congr (congrArg xor h1.1) h0.2
    | succ k ih =>
      refine ⟨ih.2, fun r hr => ?_⟩
      rw [sideways (c := c₁) (s := s₁) (k + 1) r, sideways (c := c₂) (s := s₂) (k + 1) r,
        ih.2 (r + 1) (by omega), ih.2 r (by omega), ih.1 r (by omega)]
  intro d r hd hdr
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  exact (pair k).1 r (by omega)

/-- Repeat-length bound for `maskedHead c s` in the interface of `Rule30RepeatRecurrence`:
every repeat of length `d` between `i < j` satisfies `d ≤ j + (m - 1)`. -/
theorem maskedHead_bound {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    Bound (maskedHead c s) (m - 1) := by
  intro i j d hij h
  apply Nat.le_of_not_gt
  intro hgt
  let c₁ : Nat → Bool := fun r => c (i + r)
  let c₂ : Nat → Bool := fun r => c (j + r)
  have hmh : ∀ r, r < d → maskedHead c₁ (L c s i) r = maskedHead c₂ (L c s j) r := by
    intro r hr
    have hhi : head c₁ (L c s i) r = head c s (i + r) := by
      unfold head
      exact (L_add c s i r (-1) (by omega)).symm
    have hhj : head c₂ (L c s j) r = head c s (j + r) := by
      unfold head
      exact (L_add c s j r (-1) (by omega)).symm
    unfold maskedHead
    rw [hhi, hhj]
    exact h r hr
  have hrow := rows_agree_of_maskedHead_eq hmh (m + j) 0 (by omega) (by omega)
  rw [L_zero (by omega), L_zero (by omega)] at hrow
  have hblack := (edge (c := c) hs0 hs1 hm j).2
  have hwhite := (edge (c := c) hs0 hs1 hm i).1 (-((m + j : Nat) : Int)) (by omega)
  rw [hblack, hwhite] at hrow
  exact Bool.noConfusion hrow

/-- Explicit `Rule30MaskedPacking.Packed` lower bound for the 3-letter stream `maskedHead c s`:
at every length `n`, at least `n + n / 5 - (m - 1)` pairwise distinct length-`n` factors start by
time `2 * n + (m - 1)` (the 3-letter masked counterpart of `Rule30OrbitWords.driven_pair_gap`). -/
theorem maskedHead_packing {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (n : Nat) :
    Packed (maskedHead c s) n (n + n / 5 - (m - 1)) (2 * n + (m - 1)) :=
  packing (maskedHead_bound hs0 hs1 hm) n

/-- `maskedHead c s` never reads, from any offset, the images `(U n).flatMap φ` of a standard
episturmian directive with unbounded image length (via `Rule30RepeatRecurrence.no_standard_image`). -/
theorem maskedHead_no_standard_image {β : Type} {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (offset : Nat) {U : Nat → List β} {letter : Nat → β}
    (hstd : Standard U letter) (φ : β → List Nat)
    (hinf : ∀ L, ∃ n, L < ((U n).flatMap φ).length)
    (hreads : ∀ n i (hi : i < ((U n).flatMap φ).length),
      maskedHead c s (offset + i) = ((U n).flatMap φ)[i]) : False :=
  no_standard_image (maskedHead_bound hs0 hs1 hm) offset hstd φ hinf hreads

/-- Driver-general bounded lag for `maskedHead`: for every driver `c`, every finite nonzero start
`s`, and every slack `K`, agreeing length-`n` blocks of `maskedHead c s` at `i < j ≤ n + K`
have bounded lag `j - i ≤ B`. -/
theorem maskedHead_bounded_lag {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K →
      (∀ r, r < n → maskedHead c s (i + r) = maskedHead c s (j + r)) → j - i ≤ B := by
  intro K
  obtain ⟨a, ha, T, hT⟩ := D_black_unbounded (c := c) hs0 hs1 hm (m + K)
  refine ⟨max a T, fun i j n hij hjn h => Nat.le_of_not_lt fun hlag => ?_⟩
  have h1 := Nat.le_max_left a T
  have h2 := Nat.le_max_right a T
  let c₁ : Nat → Bool := fun r => c (i + r)
  let c₂ : Nat → Bool := fun r => c (j + r)
  have hmh : ∀ r, r < n → maskedHead c₁ (L c s i) r = maskedHead c₂ (L c s j) r := by
    intro r hr
    have hhi : head c₁ (L c s i) r = head c s (i + r) := by
      unfold head
      exact (L_add c s i r (-1) (by omega)).symm
    have hhj : head c₂ (L c s j) r = head c s (j + r) := by
      unfold head
      exact (L_add c s j r (-1) (by omega)).symm
    unfold maskedHead
    rw [hhi, hhj]
    exact h r hr
  obtain ⟨d, hd⟩ : ∃ d, m + j - a = d := ⟨_, rfl⟩
  have hrow := rows_agree_of_maskedHead_eq hmh d 0 (by omega) (by omega)
  rw [L_zero (by omega), L_zero (by omega)] at hrow
  have hblack := hT j (by omega)
  unfold D at hblack
  rw [hd, ← hrow] at hblack
  have hwhite := (edge (c := c) hs0 hs1 hm i).1 (-(d : Int)) (by omega)
  rw [hblack] at hwhite
  exact Bool.noConfusion hwhite

private theorem not_copies_of_bounded_lag {α : Type} {f : Nat → α}
    (hbl : ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K →
      (∀ r, r < n → f (i + r) = f (j + r)) → j - i ≤ B) :
    ¬ Rule30DirectColumn.Copies f := by
  intro hc
  obtain ⟨K, hK⟩ := hc 0
  obtain ⟨B, hB⟩ := hbl K
  obtain ⟨a, b, n, _, hlag, hlen, hsame⟩ := hK (B + 1)
  have hle := hB a b n (by omega) hlen hsame
  omega

private theorem eventuallyPeriodicNat_copies {f : Nat → Nat} (hper : EventuallyPeriodicNat f) :
    Rule30DirectColumn.Copies f := by
  obtain ⟨T, P, hP, hnext⟩ := hper
  have advance : ∀ q t, T ≤ t → f (t + P * q) = f t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih =>
      intro t ht
      rw [Nat.mul_succ, ← Nat.add_assoc, hnext _ (by omega), ih t ht]
  intro H
  refine ⟨0, fun N => ?_⟩
  let a := T + H
  let b := a + P * N
  have hlarge : N ≤ P * N := Nat.le_mul_of_pos_left _ hP
  refine ⟨a, b, b, by omega, by omega, by omega, fun s _ => ?_⟩
  show f (a + s) = f (a + P * N + s)
  rw [show a + P * N + s = (a + s) + P * N by omega, advance N _ (by omega)]

/-- `maskedHead c s` never has bounded-deficit copies, for any driver `c` and finite nonzero
start `s` (driven-half counterpart of `Rule30DirectColumn.masked_no_copies`). -/
theorem maskedHead_not_copies {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) : ¬ Rule30DirectColumn.Copies (maskedHead c s) :=
  not_copies_of_bounded_lag (maskedHead_bounded_lag hs0 hs1 hm)

/-- `maskedHead c s` is never eventually periodic, for any driver `c` and finite nonzero start
`s`. -/
theorem maskedHead_not_eventuallyPeriodic {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) : ¬ EventuallyPeriodicNat (maskedHead c s) :=
  fun hper => maskedHead_not_copies hs0 hs1 hm (eventuallyPeriodicNat_copies hper)

/-! ### Base-3 factor count (`factorCount3`) and packing lower bound -/

/-- Base-3 encoding of the length-`n` prefix of a `Nat`-valued sequence. -/
def code3 (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => code3 g n + g n * 3 ^ n

private theorem code3_lt {g : Nat → Nat} (hg : ∀ r, g r < 3) : ∀ n, code3 g n < 3 ^ n
  | 0 => by simp [code3]
  | n + 1 => by
    have ih := code3_lt hg n
    have hgn : g n ≤ 2 := Nat.le_of_lt_succ (hg n)
    have hmul : g n * 3 ^ n ≤ 2 * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) hgn
    rw [code3, Nat.pow_succ]
    omega

private theorem code3_inj {g₁ g₂ : Nat → Nat} (h1 : ∀ r, g₁ r < 3) (h2 : ∀ r, g₂ r < 3) :
    ∀ n, code3 g₁ n = code3 g₂ n → ∀ r, r < n → g₁ r = g₂ r
  | 0, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | n + 1, heq, r, hr => by
    have hlt1 := code3_lt h1 n
    have hlt2 := code3_lt h2 n
    rw [code3, code3] at heq
    have hgn : g₁ n = g₂ n := by
      rcases Nat.lt_trichotomy (g₁ n) (g₂ n) with hlt | hsame | hlt
      · have hle : (g₁ n + 1) * 3 ^ n ≤ g₂ n * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) hlt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
      · exact hsame
      · have hle : (g₂ n + 1) * 3 ^ n ≤ g₁ n * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) hlt
        rw [Nat.add_mul, Nat.one_mul] at hle
        omega
    by_cases hlast : r = n
    · subst hlast; exact hgn
    · exact code3_inj h1 h2 n (by rw [hgn] at heq; omega) r (by omega)

/-- Base-3 code of the length-`n` block of `f` starting at position `i`. -/
def blk3 (f : Nat → Nat) (i n : Nat) : Nat := code3 (fun r => f (i + r)) n

private theorem blk3_lt {f : Nat → Nat} (hf : ∀ t, f t < 3) (i n : Nat) : blk3 f i n < 3 ^ n :=
  code3_lt (fun r => hf (i + r)) n

private theorem blk3_eq_iff {f : Nat → Nat} (hf : ∀ t, f t < 3) (i j n : Nat) :
    blk3 f i n = blk3 f j n ↔ ∀ r, r < n → f (i + r) = f (j + r) := by
  constructor
  · exact code3_inj (fun r => hf (i + r)) (fun r => hf (j + r)) n
  · intro h
    unfold blk3
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [code3, code3, ih (fun r hr => h r (by omega)), h n (Nat.lt_succ_self n)]

/-- `x` is the base-3 code of a length-`n` factor of `f`. -/
def Occurs3 (f : Nat → Nat) (n x : Nat) : Prop := ∃ i, blk3 f i n = x

/-- The base-3 factor complexity of `f`: number of distinct length-`n` block codes below `3 ^ n`. -/
noncomputable def factorCount3 (f : Nat → Nat) (n : Nat) : Nat :=
  countBelow (Occurs3 f n) (3 ^ n)

private theorem countBelow_inj_on {P : Nat → Prop} {c₁ c₂ : Nat} (h1 : P c₁) (h2 : P c₂)
    (heq : countBelow P c₁ = countBelow P c₂) : c₁ = c₂ := by
  rcases Nat.lt_trichotomy c₁ c₂ with h | h | h
  · exact absurd heq (Nat.ne_of_lt (countBelow_lt_of h h1))
  · exact h
  · exact absurd heq.symm (Nat.ne_of_lt (countBelow_lt_of h h2))

/-- Any `Rule30MaskedPacking.Packed` witness family for a 3-letter word bounds `factorCount3`
from below. -/
theorem le_factorCount3_of_packed {f : Nat → Nat} (hf : ∀ t, f t < 3) {n m B : Nat}
    (hp : Packed f n m B) : m ≤ factorCount3 f n := by
  obtain ⟨g, _, hdist⟩ := hp
  apply pigeonhole (factorCount3 f n) m (fun k => countBelow (Occurs3 f n) (blk3 f (g k) n))
  · intro k _
    exact countBelow_lt_of (blk3_lt hf (g k) n) ⟨g k, rfl⟩
  · intro k₁ k₂ hk₁ hk₂ heq
    have hblk := countBelow_inj_on (P := Occurs3 f n) ⟨g k₁, rfl⟩ ⟨g k₂, rfl⟩ heq
    have hmatch : Match f (g k₁) (g k₂) n := (blk3_eq_iff hf (g k₁) (g k₂) n).1 hblk
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | hsame | hlt
    · exact False.elim (hdist k₁ k₂ hlt hk₂ hmatch)
    · exact hsame
    · exact False.elim (hdist k₂ k₁ hlt hk₁ fun r hr => (hmatch r hr).symm)

/-- Explicit linear base-3 factor-complexity lower bound for `maskedHead c s`: at every length `n`,
`n + n / 5 - (m - 1) ≤ factorCount3 (maskedHead c s) n`. -/
theorem maskedHead_factorCount3_ge {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (n : Nat) :
    n + n / 5 - (m - 1) ≤ factorCount3 (maskedHead c s) n :=
  le_factorCount3_of_packed (maskedHead_lt_three c s) (maskedHead_packing hs0 hs1 hm n)

/-- Base-3 factor complexity of `maskedHead c s`: for every driver `c`, every finite nonzero
start `s`, and every `K`, eventually `n + K < factorCount3 (maskedHead c s) n`. -/
theorem maskedHead_complexity {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount3 (maskedHead c s) n := by
  intro K
  refine ⟨5 * (K + m), fun n hn => ?_⟩
  have hge := maskedHead_factorCount3_ge (c := c) hs0 hs1 hm n
  omega

/-- No bounded additive excess for `maskedHead c s` at infinitely many lengths. -/
theorem maskedHead_not_bounded_excess {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (K : Nat) :
    ¬ ∀ N, ∃ n, N ≤ n ∧ factorCount3 (maskedHead c s) n ≤ n + K := by
  intro h
  obtain ⟨N, hN⟩ := maskedHead_complexity (c := c) hs0 hs1 hm K
  obtain ⟨n, hn, hle⟩ := h N
  have := hN n hn
  omega

/-! ### Section 2: Product bound and head-silencing feedback drivers -/

private theorem rank_exists (P : Nat → Prop) :
    ∀ M k, k < countBelow P M → ∃ c, c < M ∧ P c ∧ countBelow P c = k
  | 0, k, hk => absurd hk (Nat.not_lt_zero _)
  | M + 1, k, hk => by
    by_cases hM : P M
    · have hsucc := countBelow_succ_pos hM
      by_cases hlt : k < countBelow P M
      · obtain ⟨c, hc, hPc, hr⟩ := rank_exists P M k hlt
        exact ⟨c, by omega, hPc, hr⟩
      · exact ⟨M, by omega, hM, by omega⟩
    · have hsucc := countBelow_succ_neg hM
      obtain ⟨c, hc, hPc, hr⟩ := rank_exists P M k (by omega)
      exact ⟨c, by omega, hPc, hr⟩

private theorem pair_rank_lt {a A b B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem pair_rank_inj {a₁ a₂ b₁ b₂ B : Nat} (hb₁ : b₁ < B) (hb₂ : b₂ < B)
    (heq : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    rcases Nat.lt_trichotomy a₁ a₂ with h | h | h
    · have h1 : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B h
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · exact h
    · have h1 : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B h
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst ha
  exact ⟨rfl, by omega⟩

private theorem countBelow_le_mul {P Q R : Nat → Prop} {Mp Mq Mr : Nat} (φ : Nat → Nat × Nat)
    (hφ : ∀ c, c < Mr → R c → (φ c).1 < Mp ∧ P (φ c).1 ∧ (φ c).2 < Mq ∧ Q (φ c).2)
    (hinj : ∀ c₁ c₂, c₁ < Mr → R c₁ → c₂ < Mr → R c₂ → φ c₁ = φ c₂ → c₁ = c₂) :
    countBelow R Mr ≤ countBelow P Mp * countBelow Q Mq := by
  classical
  let A := countBelow P Mp
  let B := countBelow Q Mq
  let K := countBelow R Mr
  let pick : Nat → Nat := fun k =>
    if hk : k < K then Classical.choose (rank_exists R Mr k hk) else 0
  have hpick : ∀ k, k < K → pick k < Mr ∧ R (pick k) ∧ countBelow R (pick k) = k := by
    intro k hk
    simp only [pick, hk, ↓reduceDIte]
    exact Classical.choose_spec (rank_exists R Mr k hk)
  let ψ : Nat → Nat := fun k => countBelow P (φ (pick k)).1 * B + countBelow Q (φ (pick k)).2
  apply pigeonhole (A * B) K ψ
  · intro k hk
    obtain ⟨hlt, hR, _⟩ := hpick k hk
    obtain ⟨h1, hP, h2, hQ⟩ := hφ (pick k) hlt hR
    exact pair_rank_lt (countBelow_lt_of h1 hP) (countBelow_lt_of h2 hQ)
  · intro k₁ k₂ hk₁ hk₂ heq
    obtain ⟨hlt₁, hR₁, hr₁⟩ := hpick k₁ hk₁
    obtain ⟨hlt₂, hR₂, hr₂⟩ := hpick k₂ hk₂
    obtain ⟨h1₁, hP₁, h2₁, hQ₁⟩ := hφ (pick k₁) hlt₁ hR₁
    obtain ⟨h1₂, hP₂, h2₂, hQ₂⟩ := hφ (pick k₂) hlt₂ hR₂
    have hpr := pair_rank_inj (countBelow_lt_of h2₁ hQ₁) (countBelow_lt_of h2₂ hQ₂) heq
    have hf1 := countBelow_inj_on hP₁ hP₂ hpr.1
    have hf2 := countBelow_inj_on hQ₁ hQ₂ hpr.2
    have hφeq : φ (pick k₁) = φ (pick k₂) := Prod.ext hf1 hf2
    have hpeq := hinj (pick k₁) (pick k₂) hlt₁ hR₁ hlt₂ hR₂ hφeq
    rw [← hr₁, ← hr₂, hpeq]

/-- Product bound: the number of length-`n` factors of `maskedHead c s` is at most the product of
the length-`n` factor counts of `head c s` and `c`. -/
theorem maskedHead_factorCount3_le_mul (c : Nat → Bool) (s : Int → Bool) (n : Nat) :
    factorCount3 (maskedHead c s) n ≤ factorCount (head c s) n * factorCount c n := by
  classical
  let φ : Nat → Nat × Nat := fun x =>
    if hx : Occurs3 (maskedHead c s) n x then
      (blk (head c s) (Classical.choose hx) n, blk c (Classical.choose hx) n)
    else (0, 0)
  apply countBelow_le_mul (P := Occurs (head c s) n) (Q := Occurs c n)
    (R := Occurs3 (maskedHead c s) n) (Mp := 2 ^ n) (Mq := 2 ^ n) (Mr := 3 ^ n) φ
  · intro x _ hx
    simp only [φ, hx, ↓reduceDIte]
    exact ⟨blk_lt (head c s) _ n, ⟨Classical.choose hx, rfl⟩,
      blk_lt c _ n, ⟨Classical.choose hx, rfl⟩⟩
  · intro x₁ x₂ _ hx₁ _ hx₂ hφeq
    simp only [φ, hx₁, hx₂, ↓reduceDIte, Prod.mk.injEq] at hφeq
    let i₁ := Classical.choose hx₁
    let i₂ := Classical.choose hx₂
    have hh := (blk_eq_iff (head c s) i₁ i₂ n).1 hφeq.1
    have hc := (blk_eq_iff c i₁ i₂ n).1 hφeq.2
    have hmh : ∀ r, r < n → maskedHead c s (i₁ + r) = maskedHead c s (i₂ + r) := by
      intro r hr
      show (if head c s (i₁ + r) then 2 else if c (i₁ + r) then 1 else 0) =
        if head c s (i₂ + r) then 2 else if c (i₂ + r) then 1 else 0
      rw [hh r hr, hc r hr]
    have hblk := (blk3_eq_iff (maskedHead_lt_three c s) i₁ i₂ n).2 hmh
    rw [← Classical.choose_spec hx₁, ← Classical.choose_spec hx₂, hblk]

/-- Combining `maskedHead_factorCount3_ge` and `maskedHead_factorCount3_le_mul` gives an
explicit linear lower bound on the product `factorCount (head c s) n * factorCount c n`. -/
theorem maskedHead_factor_product_ge {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (n : Nat) :
    n + n / 5 - (m - 1) ≤ factorCount (head c s) n * factorCount c n :=
  Nat.le_trans (maskedHead_factorCount3_ge hs0 hs1 hm n) (maskedHead_factorCount3_le_mul c s n)

/-- Upper bound, by parity of `m`, on the first white cell of `head c s` from a finite nonzero
start with leftmost black cell `-m`. -/
def firstWhiteBound (m : Nat) : Nat := if m % 2 = 1 then m + 1 else m - 1

/-- Every driver and every finite nonzero start with leftmost black cell `-m` produces a white
head cell by time `firstWhiteBound m`. -/
theorem exists_head_false_le {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) : ∃ T₀, T₀ ≤ firstWhiteBound m ∧ head c s T₀ = false := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ t, t ≤ firstWhiteBound m → L c s t (-1) = true := by
    intro t ht
    cases hv : head c s t
    · exact absurd ⟨t, ht, hv⟩ hno
    · exact hv
  have hstripe : ∀ k,
      (∀ t, k + 1 + t ≤ firstWhiteBound m + 1 →
        L c s t (-((k + 1 : Nat) : Int)) = decide ((k + 1) % 2 = 1)) ∧
      (∀ t, k + 2 + t ≤ firstWhiteBound m + 1 →
        L c s t (-((k + 2 : Nat) : Int)) = decide ((k + 2) % 2 = 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t ht => hall t (by omega), fun t ht => ?_⟩
      rw [sideways (c := c) (s := s) 0 t, show -((0 + 1 : Nat) : Int) = -1 by rfl,
        hall (t + 1) (by omega), hall t (by omega)]
      rfl
    | succ k ih =>
      refine ⟨ih.2, fun t ht => ?_⟩
      rw [sideways (c := c) (s := s) (k + 1) t, ih.2 (t + 1) (by omega), ih.2 t (by omega),
        ih.1 t (by omega)]
      have hmod : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have h2 : (k + 2) % 2 = 1 := by omega
        have h3 : (k + 3) % 2 = 0 := by omega
        simp [h0, h2, h3]
      · have h2 : (k + 2) % 2 = 0 := by omega
        have h3 : (k + 3) % 2 = 1 := by omega
        simp [h1, h2, h3]
  by_cases hodd : m % 2 = 1
  · have hfb : firstWhiteBound m = m + 1 := by unfold firstWhiteBound; rw [ite_eq_left hodd]
    have hcell := (hstripe (m + 1)).1 0 (by omega)
    rw [L_zero (by omega), hs0 _ (by omega)] at hcell
    have hmod : (m + 1 + 1) % 2 = 1 := by omega
    rw [hmod] at hcell
    exact Bool.noConfusion hcell
  · have hfb : firstWhiteBound m = m - 1 := by unfold firstWhiteBound; rw [ite_eq_right hodd]
    have hcell := (hstripe (m - 1)).1 0 (by omega)
    rw [show m - 1 + 1 = m by omega, L_zero (by omega), hs1] at hcell
    have hmod : m % 2 = 0 := by omega
    rw [hmod] at hcell
    exact Bool.noConfusion hcell

private def stepRow (w : Bool) (row : Int → Bool) (p : Int) : Bool :=
  if p < 0 then
    rule (row (p - 1)) (row p) (if p + 1 < 0 then row (p + 1) else w)
  else w

private def quietRow (row₀ : Int → Bool) : Nat → Int → Bool
  | 0 => row₀
  | k + 1 => stepRow (quietRow row₀ k (-2)) (quietRow row₀ k)

private theorem L_agree_of_driver_prefix {c₁ c₂ : Nat → Bool} {s : Int → Bool} :
    ∀ t, (∀ k, k < t → c₁ k = c₂ k) → ∀ p : Int, p < 0 → L c₁ s t p = L c₂ s t p
  | 0, _, p, hp => by rw [L_zero hp, L_zero hp]
  | t + 1, hc, p, hp => by
    rw [L_succ hp, L_succ hp,
      L_agree_of_driver_prefix t (fun k hk => hc k (by omega)) (p - 1) (by omega),
      L_agree_of_driver_prefix t (fun k hk => hc k (by omega)) p hp]
    by_cases hp1 : p + 1 < 0
    · rw [L_agree_of_driver_prefix t (fun k hk => hc k (by omega)) (p + 1) hp1]
    · rw [show p + 1 = 0 by omega, L_col0, L_col0, hc t (by omega)]

/-- Head-silencing realizability: from every finite nonzero start `s` with leftmost
black cell `-m` and every initial driver `c₀`, there is a switching time `T₀ ≤ firstWhiteBound m`
and a driver `c` matching `c₀` before `T₀` whose head is white for all `t ≥ T₀`. -/
theorem exists_quiet_driver {s : Int → Bool} {m : Nat} (c₀ : Nat → Bool)
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) :
    ∃ T₀ ≤ firstWhiteBound m, ∃ c : Nat → Bool,
      (∀ t, t < T₀ → c t = c₀ t) ∧ (∀ t, T₀ ≤ t → head c s t = false) := by
  obtain ⟨T₀, hT₀, hwhite⟩ := exists_head_false_le (c := c₀) hs0 hs1 hm
  let row₀ := L c₀ s T₀
  let c : Nat → Bool := fun t => if t < T₀ then c₀ t else quietRow row₀ (t - T₀) (-2)
  have hpre : ∀ t, t < T₀ → c t = c₀ t := fun t ht => by simp only [c, ht, ↓reduceIte]
  have hT₀eq : ∀ p : Int, p < 0 → L c s T₀ p = row₀ p :=
    L_agree_of_driver_prefix T₀ hpre
  have hstep : ∀ k, quietRow row₀ k (-1) = false ∧
      ∀ p : Int, p < 0 → L c s (T₀ + k) p = quietRow row₀ k p := by
    intro k
    induction k with
    | zero =>
      exact ⟨hwhite, fun p hp => by rw [Nat.add_zero]; exact hT₀eq p hp⟩
    | succ k ih =>
      refine ⟨?_, fun p hp => ?_⟩
      · show stepRow (quietRow row₀ k (-2)) (quietRow row₀ k) (-1) = false
        unfold stepRow
        simp only [show (-1 : Int) < 0 by omega, ↓reduceIte,
          show ¬ ((-1 : Int) + 1 < 0) by omega, show (-1 : Int) - 1 = -2 by rfl, ih.1]
        cases quietRow row₀ k (-2) <;> rfl
      · rw [show T₀ + (k + 1) = (T₀ + k) + 1 by omega, L_succ hp,
          ih.2 (p - 1) (by omega), ih.2 p hp]
        show rule (quietRow row₀ k (p - 1)) (quietRow row₀ k p) (L c s (T₀ + k) (p + 1)) =
          stepRow (quietRow row₀ k (-2)) (quietRow row₀ k) p
        unfold stepRow
        simp only [hp, ↓reduceIte]
        by_cases hp1 : p + 1 < 0
        · simp only [hp1, ↓reduceIte, ih.2 (p + 1) hp1]
        · have hp0 : p + 1 = 0 := by omega
          simp only [hp1, ↓reduceIte]
          rw [hp0, L_col0]
          simp only [c, show ¬ (T₀ + k < T₀) by omega, ↓reduceIte, show T₀ + k - T₀ = k by omega]
  refine ⟨T₀, hT₀, c, hpre, fun t ht => ?_⟩
  have hk := hstep (t - T₀)
  unfold head
  rw [show t = T₀ + (t - T₀) by omega, hk.2 (-1) (by omega), hk.1]

/-- Shift a left-half configuration one cell to the right (moving depth `k + 1` to depth `k`). -/
def shiftLeft (s : Int → Bool) (p : Int) : Bool := if p < 0 then s (p - 1) else false

private theorem shiftLeft_edge {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 2 ≤ m) :
    (∀ p : Int, p < -((m - 1 : Nat) : Int) → shiftLeft s p = false) ∧
      shiftLeft s (-((m - 1 : Nat) : Int)) = true := by
  refine ⟨fun p hp => ?_, ?_⟩
  · unfold shiftLeft
    rw [ite_eq_left (by omega)]
    exact hs0 (p - 1) (by omega)
  · unfold shiftLeft
    rw [ite_eq_left (by omega), show -((m - 1 : Nat) : Int) - 1 = -(m : Int) by omega]
    exact hs1

/-- Whenever `head c s` is white for all `t ≥ T₀`, the shifted left half `p ↦ L c s (T₀ + k)
(p - 1)` evolves under the all-white driver from `shiftLeft (L c s T₀)` (directly by
`Rule30DrivenLeftDepthTwo.L_column` at `j = -1`, `a = T₀`), and the shifted driver
`k ↦ c (T₀ + k)` coincides with its head. -/
theorem driver_eq_zero_wall_head_of_eventually_white {c : Nat → Bool} {s : Int → Bool}
    {T₀ : Nat} (hq : ∀ t, T₀ ≤ t → head c s t = false) :
    (∀ k (p : Int), p < 0 →
      L c s (T₀ + k) (p - 1) = L (fun _ => false) (shiftLeft (L c s T₀)) k p) ∧
    (∀ k, c (T₀ + k) = head (fun _ => false) (shiftLeft (L c s T₀)) k) := by
  have hshift : ∀ k (p : Int), p < 0 →
      L c s (T₀ + k) (p - 1) = L (fun _ => false) (shiftLeft (L c s T₀)) k p := by
    intro k p hp
    have hcol := (L_column c s T₀ (j := -1) (by omega) k p (by omega)).symm
    rw [show p + (-1 : Int) = p - 1 by omega] at hcol
    rw [hcol]
    rw [L_congr_wall (c := fun τ => L c s (T₀ + τ) (-1)) (c' := fun _ => false) _ (T := k)
      (fun τ _ => hq (T₀ + τ) (by omega)) k (Nat.le_refl k) p]
    exact L_congr_start _ (fun q hq_lt => by
      unfold shiftLeft
      rw [ite_eq_left hq_lt, show q + (-1 : Int) = q - 1 by omega]) k p
  refine ⟨hshift, fun k => ?_⟩
  have h0 : L c s (T₀ + k) (-1) = false := hq (T₀ + k) (by omega)
  have h1 : L c s ((T₀ + k) + 1) (-1) = false := hq ((T₀ + k) + 1) (by omega)
  rw [L_succ (by omega), show (-1 : Int) - 1 = -2 by rfl, show (-1 : Int) + 1 = 0 by rfl,
    L_col0, h0] at h1
  have hcm : c (T₀ + k) = L c s (T₀ + k) (-2) := by
    revert h1
    cases L c s (T₀ + k) (-2) <;> cases c (T₀ + k) <;> decide
  rw [hcm, show (-2 : Int) = -1 - 1 by rfl, hshift k (-1) (by omega)]
  rfl

private theorem quiet_shift_edge {c : Nat → Bool} {s : Int → Bool} {m T₀ : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hq : ∀ t, T₀ ≤ t → head c s t = false) :
    0 < m + T₀ - 1 ∧
      (∀ p : Int, p < -((m + T₀ - 1 : Nat) : Int) → shiftLeft (L c s T₀) p = false) ∧
      shiftLeft (L c s T₀) (-((m + T₀ - 1 : Nat) : Int)) = true := by
  have hE := edge (c := c) hs0 hs1 hm T₀
  have h2 : 2 ≤ m + T₀ := by
    by_cases hT : T₀ = 0
    · subst hT
      have h0 : L c s 0 (-1) = false := hq 0 (Nat.le_refl 0)
      rw [L_zero (by omega)] at h0
      have hm1 : m ≠ 1 := by
        intro he
        subst he
        rw [show (-1 : Int) = -((1 : Nat) : Int) by rfl, hs1] at h0
        exact Bool.noConfusion h0
      omega
    · omega
  exact ⟨by omega, shiftLeft_edge hE.1 hE.2 h2⟩

/-- Every driver that eventually silences `head c s` from a finite nonzero start has unbounded
additive factor-complexity excess. -/
theorem driver_complexity_of_eventually_white_head {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hq : ∃ T₀, ∀ t, T₀ ≤ t → head c s t = false) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount c n := by
  obtain ⟨T₀, hq⟩ := hq
  obtain ⟨hm', hs0', hs1'⟩ := quiet_shift_edge hs0 hs1 hm hq
  have hdrv : (fun k => c (T₀ + k)) = head (fun _ => false) (shiftLeft (L c s T₀)) :=
    funext (driver_eq_zero_wall_head_of_eventually_white hq).2
  intro K
  obtain ⟨N, hN⟩ := head_complexity (b := false) hs0' hs1' hm' K
  refine ⟨N, fun n hn => ?_⟩
  have hle := factorCount_shift_le c T₀ n
  rw [hdrv] at hle
  exact Nat.lt_of_lt_of_le (hN n hn) hle

/-- No head-silencing driver from a finite nonzero start is Sturmian. -/
theorem driver_not_sturmian_of_eventually_white_head {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hq : ∃ T₀, ∀ t, T₀ ≤ t → head c s t = false) :
    ¬ ∀ n, factorCount c n = n + 1 := by
  intro hst
  obtain ⟨N, hN⟩ := driver_complexity_of_eventually_white_head hs0 hs1 hm hq 1
  have hlt := hN N (Nat.le_refl N)
  have heq := hst N
  omega

/-- No head-silencing driver from a finite nonzero start has bounded-deficit copies. -/
theorem driver_not_copies_of_eventually_white_head {c : Nat → Bool} {s : Int → Bool} {m : Nat}
    (hs0 : ∀ p : Int, p < -(m : Int) → s p = false) (hs1 : s (-(m : Int)) = true)
    (hm : 0 < m) (hq : ∃ T₀, ∀ t, T₀ ≤ t → head c s t = false) :
    ¬ Rule30DirectColumn.Copies c := by
  obtain ⟨T₀, hq⟩ := hq
  obtain ⟨hm', hs0', hs1'⟩ := quiet_shift_edge hs0 hs1 hm hq
  have hdrv := (driver_eq_zero_wall_head_of_eventually_white hq).2
  intro hc
  have hcopies : Rule30DirectColumn.Copies (head (fun _ => false) (shiftLeft (L c s T₀))) :=
    Rule30DirectColumn.copies_tail T₀ 0 (fun t => by rw [Nat.zero_add]; exact (hdrv t).symm) hc
  exact not_copies_of_bounded_lag (head_bounded_lag (b := false) hs0' hs1' hm') hcopies

/-- If `head c s` is eventually periodic from a finite nonzero start, the driver `c` is not
eventually periodic (contrapositive of `Rule30DrivenLeft.col_neg_one_not_periodic`). -/
theorem driver_not_eventuallyPeriodic_of_head_eventuallyPeriodic {c : Nat → Bool}
    {s : Int → Bool} {m : Nat} (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m) (hh : EventuallyPeriodic (head c s)) :
    ¬ EventuallyPeriodic c :=
  fun hc => col_neg_one_not_periodic hs0 hs1 hm hc hh

/-- If `head c s` is `P`-periodic from time `T₀`, then same-phase repeats of the driver `c` from
`T₀` onward (`T₀ ≤ i`) with bounded slack have bounded lag. -/
theorem driver_same_phase_bounded_lag_of_head_eventuallyPeriodic {c : Nat → Bool}
    {s : Int → Bool} {m T₀ P : Nat} (hs0 : ∀ p : Int, p < -(m : Int) → s p = false)
    (hs1 : s (-(m : Int)) = true) (hm : 0 < m)
    (hper : ∀ t, T₀ ≤ t → head c s (t + P) = head c s t) :
    ∀ K, ∃ B, ∀ i j n, T₀ ≤ i → i < j → j ≤ n + K → i % P = j % P →
      (∀ r, r < n → c (i + r) = c (j + r)) → j - i ≤ B := by
  have hmul : ∀ q t, T₀ ≤ t → head c s (t + q * P) = head c s t := by
    intro q
    induction q with
    | zero => intro t _; simp
    | succ q ih =>
      intro t ht
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih t ht]
  intro K
  obtain ⟨B, hB⟩ := maskedHead_bounded_lag (c := c) hs0 hs1 hm K
  refine ⟨B, fun i j n hi hij hjn hmod hc => ?_⟩
  by_cases hP : P = 0
  · subst hP
    simp only [Nat.mod_zero] at hmod
    omega
  · have hdvd : (j - i) % P = 0 := by
      have hi' := Nat.div_add_mod i P
      have hj' := Nat.div_add_mod j P
      have hsub : j - i = P * (j / P - i / P) := by
        rw [Nat.mul_sub]
        have : P * (i / P) ≤ P * (j / P) := by omega
        omega
      rw [hsub, Nat.mul_mod_right]
    have hj_eq : j = i + ((j - i) / P) * P := by
      have hdiv := Nat.div_add_mod (j - i) P
      rw [hdvd, Nat.add_zero, Nat.mul_comm] at hdiv
      omega
    refine hB i j n hij hjn fun r hr => ?_
    unfold maskedHead
    have hhr : head c s (j + r) = head c s (i + r) := by
      rw [hj_eq, show i + (j - i) / P * P + r = (i + r) + (j - i) / P * P by omega]
      exact hmul ((j - i) / P) (i + r) (by omega)
    rw [hhr, hc r hr]

/-! ### Section 3: Feedback-control characterization and open-conjecture equivalences -/

/-- Effective boundary seen by columns `p ≤ -2` when `head c s = h`. -/
def effBoundary (h : Nat → Bool) (t : Nat) : Bool := h t && h (t + 1)

/-- If `head c s = h` at every step, then shifting the left half one cell right produces the left
half driven by `effBoundary h` from `shiftLeft s`. Derived directly from
`Rule30DrivenLeftDepthTwo.L_column` (`j = -1`, `a = 0`) followed by
`Rule30BlackPhaseEscape.L_eq_effective_of_admissible` (`w := h`, alongside
`Rule30DrivenLeft.cell_eq_L_effective` and
`Rule30XorBoundaryLeftHalf.driven_eq_srow_of_black_phase`). -/
theorem L_shift_eq_L_effBoundary {c : Nat → Bool} {s : Int → Bool} {h : Nat → Bool}
    (hh : ∀ t, head c s t = h t) :
    ∀ t (p : Int), p < 0 → L c s t (p - 1) = L (effBoundary h) (shiftLeft s) t p := by
  have hcol_eq : ∀ t (p : Int), p < 0 → L c s t (p - 1) = L h (shiftLeft s) t p := by
    intro t p hp
    have hcol := (L_column c s 0 (j := -1) (by omega) t p (by omega)).symm
    rw [Nat.zero_add, show p + (-1 : Int) = p - 1 by omega] at hcol
    rw [hcol]
    rw [L_congr_wall _ (c' := h) (T := t) (fun τ _ => by rw [Nat.zero_add]; exact hh τ) t
      (Nat.le_refl t) p]
    exact L_congr_start _ (fun q hq_lt => by
      rw [L_zero (by omega)]
      unfold shiftLeft
      rw [ite_eq_left hq_lt, show q + (-1 : Int) = q - 1 by omega]) t p
  have hadm : ∀ k, h k = true → L h (shiftLeft s) k (-1) = !(h (k + 1)) := by
    intro k hk
    rw [← hcol_eq k (-1) (by omega), show (-1 : Int) - 1 = -2 by rfl]
    have ht : L c s k (-1) = true := by rw [← hk]; exact hh k
    have ht1 : L c s (k + 1) (-1) = h (k + 1) := hh (k + 1)
    rw [L_succ (by omega), show (-1 : Int) - 1 = -2 by rfl, show (-1 : Int) + 1 = 0 by rfl,
      L_col0, ht] at ht1
    unfold rule at ht1
    revert ht1
    cases L c s k (-2) <;> cases h (k + 1) <;> cases c k <;> simp
  intro t p hp
  rw [hcol_eq t p hp]
  exact L_eq_effective_of_admissible hadm t p hp

/-- Exact all-time feedback-realization characterization: a target head stream `h` is achievable
from start `s` by some boundary driver `c` iff `h 0 = s (-1)` and `head (effBoundary h)
(shiftLeft s) t = !h (t + 1)` at every black step `h t = true`. The forward implication follows
from `L_shift_eq_L_effBoundary` (`Rule30DrivenLeftDepthTwo.L_column` plus
`Rule30BlackPhaseEscape.L_eq_effective_of_admissible`); the converse constructs the feedback
driver `c t = xor (h (t + 1)) (head (effBoundary h) (shiftLeft s) t)` directly. -/
theorem exists_driver_with_head_iff (s : Int → Bool) (h : Nat → Bool) :
    (∃ c : Nat → Bool, ∀ t, head c s t = h t) ↔
      (h 0 = s (-1) ∧ ∀ t, h t = true → head (effBoundary h) (shiftLeft s) t = !h (t + 1)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨?_, fun t ht => ?_⟩
    · have h0 := hc 0
      unfold head at h0
      rw [L_zero (by omega)] at h0
      exact h0.symm
    · have hsh := L_shift_eq_L_effBoundary hc t (-1) (by omega)
      have ht1 := hc (t + 1)
      have hct : L c s t (-1) = h t := hc t
      unfold head at ht1
      rw [L_succ (by omega), show (-1 : Int) - 1 = -2 by rfl, show (-1 : Int) + 1 = 0 by rfl,
        L_col0, hct, ht] at ht1
      unfold head
      rw [← hsh, show (-1 : Int) - 1 = -2 by rfl]
      revert ht1
      cases L c s t (-2) <;> cases h (t + 1) <;> cases c t <;> decide
  · rintro ⟨h0, hcons⟩
    let c : Nat → Bool := fun t => xor (h (t + 1)) (head (effBoundary h) (shiftLeft s) t)
    have hboth : ∀ t, L c s t (-1) = h t ∧
        ∀ p : Int, p < 0 → L c s t (p - 1) = L (effBoundary h) (shiftLeft s) t p := by
      intro t
      induction t with
      | zero =>
        refine ⟨by rw [L_zero (by omega)]; exact h0.symm, fun p hp => ?_⟩
        rw [L_zero (by omega), L_zero hp]
        unfold shiftLeft
        rw [ite_eq_left hp]
      | succ t ih =>
        refine ⟨?_, fun p hp => ?_⟩
        · rw [L_succ (by omega), show (-1 : Int) - 1 = -2 by rfl, show (-1 : Int) + 1 = 0 by rfl,
            L_col0, ih.1, show (-2 : Int) = -1 - 1 by rfl, ih.2 (-1) (by omega)]
          cases hht : h t
          · show xor (head (effBoundary h) (shiftLeft s) t)
              (false || xor (h (t + 1)) (head (effBoundary h) (shiftLeft s) t)) = h (t + 1)
            cases head (effBoundary h) (shiftLeft s) t <;> cases h (t + 1) <;> rfl
          · have hforced := hcons t hht
            show xor (head (effBoundary h) (shiftLeft s) t) (true || c t) = h (t + 1)
            rw [hforced]
            cases h (t + 1) <;> rfl
        · rw [L_succ (by omega), L_succ hp, show p - 1 - 1 = (p - 1) - 1 by omega,
            ih.2 (p - 1) (by omega), ih.2 p hp, show p - 1 + 1 = p by omega]
          by_cases hp1 : p + 1 < 0
          · have hr := ih.2 (p + 1) hp1
            rw [show p + 1 - 1 = p by omega] at hr
            rw [hr]
          · have hpneg : p = -1 := by omega
            subst hpneg
            rw [show (-1 : Int) + 1 = 0 by rfl, L_col0, ih.1]
            cases hht : h t
            · unfold rule effBoundary; rw [hht]; simp
            · have hforced : L (effBoundary h) (shiftLeft s) t (-1) = !h (t + 1) := hcons t hht
              rw [hforced]
              unfold rule effBoundary
              rw [hht]
              cases h (t + 1) <;> simp
    exact ⟨c, fun t => (hboth t).1⟩

private theorem edge_of_bounded_and_neg_one {s : Int → Bool} {M : Nat}
    (hM : ∀ p : Int, p < -(M : Int) → s p = false) (h1 : s (-1) = true) :
    ∃ m : Nat, 0 < m ∧ (∀ p : Int, p < -(m : Int) → s p = false) ∧ s (-(m : Int)) = true := by
  rcases bounded_all_white_or_has_edge s M hM with hall | ⟨m, hm, _, hs0, hs1⟩
  · have := hall (-1) (by omega)
    rw [h1] at this
    exact Bool.noConfusion this
  · exact ⟨m, hm, hs0, hs1⟩

/-- Exact equivalence between `Rule30ZeroBoundary.Q01` and the impossibility of driving `head c s`
into an eventually alternating stream from any finite nonzero start (with arbitrary transient `T`).
The forward direction corresponds to `Rule30DrivenLeftDepthTwo.L_column` together with
`Rule30BlackPhaseEscape.UBEAt_two_iff_Q01` and `Rule30ZeroBoundary.Q01_iff_staged`; the converse
uses the feedback-driver synthesis in `exists_driver_with_head_iff`. -/
theorem Q01_iff_no_driver_eventually_alternating :
    Rule30ZeroBoundary.Q01 ↔
      ∀ (m : Nat) (s : Int → Bool) (c : Nat → Bool),
        0 < m → (∀ p : Int, p < -(m : Int) → s p = false) → s (-(m : Int)) = true →
        ¬ ∃ T, ∀ t, T ≤ t → head c s (t + 1) = !head c s t := by
  constructor
  · rintro hQ m s c hm hs0 hs1 ⟨T, hT⟩
    let T' : Nat := if head c s T then T else T + 1
    have hT'le : T ≤ T' := by
      dsimp only [T']
      cases head c s T <;> simp
    have hT'true : head c s T' = true := by
      dsimp only [T']
      cases hval : head c s T
      · rw [ite_eq_right (by decide), hT T (Nat.le_refl T), hval]; rfl
      · rw [ite_eq_left rfl]; exact hval
    let c' : Nat → Bool := fun k => c (T' + k)
    let s' : Int → Bool := L c s T'
    let h : Nat → Bool := fun k => decide (k % 2 = 0)
    have hh : ∀ k, head c' s' k = h k := by
      intro k
      induction k with
      | zero =>
        show L c' s' 0 (-1) = true
        rw [L_zero (by omega)]
        exact hT'true
      | succ k ih =>
        have hstep : head c' s' (k + 1) = !head c' s' k := by
          unfold head
          rw [← L_add c s T' (k + 1) (-1) (by omega), ← L_add c s T' k (-1) (by omega),
            show T' + (k + 1) = (T' + k) + 1 by omega]
          exact hT (T' + k) (by omega)
        rw [hstep, ih]
        unfold h
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have : (k + 1) % 2 = 1 := by omega
          simp [h0, this]
        · have : (k + 1) % 2 = 0 := by omega
          simp [h1, this]
    have heff : effBoundary h = fun _ => false := by
      funext k
      unfold effBoundary h
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · have : (k + 1) % 2 = 1 := by omega
        simp [h0, this]
      · simp [h1]
    have hreal := ((exists_driver_with_head_iff s' h).1 ⟨c', hh⟩).2
    rw [heff] at hreal
    have hE := edge (c := c) hs0 hs1 hm T'
    let L0 : Nat → Bool := fun k => shiftLeft s' (-(k : Int))
    refine hQ L0 ⟨m + T', fun k hk => ?_⟩ fun j => ?_
    · unfold L0 shiftLeft
      rw [ite_eq_left (by omega)]
      exact hE.1 _ (by omega)
    · have h2j : h (2 * j) = true := by unfold h; simp
      have h2j1 : h (2 * j + 1) = false := by unfold h; simp
      have hfj := hreal (2 * j) h2j
      rw [h2j1] at hfj
      unfold head at hfj
      rw [show (-1 : Int) = -((1 : Nat) : Int) by rfl,
        Rule30ZeroBoundary.L_eq_zrow (shiftLeft s') (2 * j) 1 (Nat.le_refl 1)] at hfj
      exact hfj
  · intro hno L0 ⟨W, hW⟩ hX
    let h : Nat → Bool := fun t => decide (t % 2 = 0)
    have heff : effBoundary h = fun _ => false := by
      funext t
      unfold effBoundary h
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · have : (t + 1) % 2 = 1 := by omega
        simp [h0, this]
      · simp [h1]
    let s : Int → Bool := fun p =>
      if p = -1 then true else if p < -1 then L0 (-(p + 1)).toNat else false
    have hsh : ∀ k : Nat, 1 ≤ k → shiftLeft s (-(k : Int)) = L0 k := by
      intro k hk
      unfold shiftLeft s
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show (-(-(k : Int) - 1 + 1)).toNat = k by omega]
    have hreal : h 0 = s (-1) ∧
        ∀ t, h t = true → head (effBoundary h) (shiftLeft s) t = !h (t + 1) := by
      refine ⟨by unfold h s; simp, fun t ht => ?_⟩
      have hev : t % 2 = 0 := by unfold h at ht; simpa using ht
      have hodd : h (t + 1) = false := by
        unfold h
        have : (t + 1) % 2 = 1 := by omega
        simp [this]
      rw [heff, hodd]
      unfold head
      rw [show (-1 : Int) = -((1 : Nat) : Int) by rfl,
        Rule30ZeroBoundary.L_eq_zrow (shiftLeft s) t 1 (Nat.le_refl 1),
        Rule30ZeroBoundary.zrow_congr hsh, show t = 2 * (t / 2) by omega]
      exact hX (t / 2)
    obtain ⟨c, hc⟩ := (exists_driver_with_head_iff s h).2 hreal
    have hbound : ∀ p : Int, p < -((W + 1 : Nat) : Int) → s p = false := by
      intro p hp
      unfold s
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hW _ (by omega)
    obtain ⟨m, hm, hs0, hs1⟩ := edge_of_bounded_and_neg_one hbound (by unfold s; simp)
    refine hno m s c hm hs0 hs1 ⟨0, fun t _ => ?_⟩
    rw [hc (t + 1), hc t]
    unfold h
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · have : (t + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (t + 1) % 2 = 0 := by omega
      simp [h1, this]

/-- Exact equivalence between `Rule30EtherThree.Q001` and the impossibility of driving `head c s`
into an eventually `001`-periodic stream from any finite nonzero start (with arbitrary transient
`T`). The forward direction corresponds to `Rule30DrivenLeftDepthTwo.L_column` together with
`Rule30BlackPhaseEscape.UBE_isolated_iff_zeroDriven_periodic` and
`Rule30BlackPhaseEscape.UBEAt_three_iff_Q001_and_C3w0`; the converse separates out `001` via
feedback-driver synthesis in `exists_driver_with_head_iff`. -/
theorem Q001_iff_no_driver_eventually_001 :
    Rule30EtherThree.Q001 ↔
      ∀ (m : Nat) (s : Int → Bool) (c : Nat → Bool),
        0 < m → (∀ p : Int, p < -(m : Int) → s p = false) → s (-(m : Int)) = true →
        ¬ ∃ T, ∀ t, T ≤ t →
          head c s t = Rule30EtherThree.wordAt3 Rule30EtherThree.w001 (t - T) := by
  constructor
  · rintro hQ m s c hm hs0 hs1 ⟨T, hT⟩
    let T' : Nat := T + 2
    let c' : Nat → Bool := fun k => c (T' + k)
    let s' : Int → Bool := L c s T'
    let h : Nat → Bool := fun k => decide (k % 3 = 0)
    have hh : ∀ k, head c' s' k = h k := by
      intro k
      unfold head
      rw [← L_add c s T' k (-1) (by omega)]
      have ht := hT (T' + k) (by omega)
      unfold head at ht
      rw [Rule30EtherThree.wordAt3_001] at ht
      unfold h
      rw [ht]
      have : (T' + k - T) % 3 = 2 ↔ k % 3 = 0 := by omega
      simp [this]
    have heff : effBoundary h = fun _ => false := by
      funext k
      unfold effBoundary h
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have : (k + 1) % 3 = 1 := by omega
        simp [h0, this]
      · simp [h1]
      · simp [h2]
    have hreal := ((exists_driver_with_head_iff s' h).1 ⟨c', hh⟩).2
    rw [heff] at hreal
    have hE := edge (c := c) hs0 hs1 hm T'
    have hshE := shiftLeft_edge hE.1 hE.2 (by omega)
    refine hQ (m + T' - 1) (shiftLeft s') (by omega) hshE.1 hshE.2 fun k => ?_
    have h3k : h (3 * k) = true := by unfold h; simp
    have h3k1 : h (3 * k + 1) = false := by unfold h; simp [show (3 * k + 1) % 3 = 1 by omega]
    have hfk := hreal (3 * k) h3k
    rw [h3k1] at hfk
    exact hfk
  · intro hno m s₀ hm hs0 hs1 hblack
    let h : Nat → Bool := fun t => decide (t % 3 = 0)
    have heff : effBoundary h = fun _ => false := by
      funext t
      unfold effBoundary h
      have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have : (t + 1) % 3 = 1 := by omega
        simp [h0, this]
      · simp [h1]
      · simp [h2]
    let s : Int → Bool := fun p =>
      if p = -1 then true else if p < -1 then s₀ (p + 1) else false
    have hsh : ∀ p : Int, p < 0 → shiftLeft s p = s₀ p := by
      intro p hp
      unfold shiftLeft s
      rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_left (by omega),
        show p - 1 + 1 = p by omega]
    have hLsh : ∀ t (p : Int), p < 0 → L (fun _ => false) (shiftLeft s) t p =
        L (fun _ => false) s₀ t p := by
      intro t
      induction t with
      | zero => intro p hp; rw [L_zero hp, L_zero hp, hsh p hp]
      | succ t ih =>
        intro p hp
        rw [L_succ hp, L_succ hp, ih (p - 1) (by omega), ih p hp]
        by_cases hp1 : p + 1 < 0
        · rw [ih (p + 1) hp1]
        · rw [show p + 1 = 0 by omega, L_col0, L_col0]
    have hreal : h 0 = s (-1) ∧
        ∀ t, h t = true → head (effBoundary h) (shiftLeft s) t = !h (t + 1) := by
      refine ⟨by unfold h s; simp, fun t ht => ?_⟩
      have h0 : t % 3 = 0 := by unfold h at ht; simpa using ht
      have h1 : h (t + 1) = false := by
        unfold h
        have : (t + 1) % 3 = 1 := by omega
        simp [this]
      rw [heff, h1]
      unfold head
      rw [hLsh t (-1) (by omega), show t = 3 * (t / 3) by omega]
      exact hblack (t / 3)
    obtain ⟨c, hc⟩ := (exists_driver_with_head_iff s h).2 hreal
    have hs0' : ∀ p : Int, p < -((m + 1 : Nat) : Int) → s p = false := by
      intro p hp
      unfold s
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hs0 (p + 1) (by omega)
    have hs1' : s (-((m + 1 : Nat) : Int)) = true := by
      unfold s
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show -((m + 1 : Nat) : Int) + 1 = -(m : Int) by omega]
      exact hs1
    refine hno (m + 1) s c (by omega) hs0' hs1' ⟨1, fun t ht => ?_⟩
    rw [hc t, Rule30EtherThree.wordAt3_001]
    unfold h
    have : t % 3 = 0 ↔ (t - 1) % 3 = 2 := by omega
    simp [this]

/-- Exact equivalence between `Rule30EtherThree.C3w Rule30EtherThree.w011` and the impossibility
of driving `head c s` into an eventually `011`-periodic stream from any finite nonzero start (with
arbitrary transient `T`). The forward direction corresponds to `Rule30DrivenLeftDepthTwo.L_column`
together with `Rule30BlackPhaseEscape.UBEAt_three_iff_Q001_and_C3w0`; the converse separates out
`011` via feedback-driver synthesis in `exists_driver_with_head_iff`. -/
theorem C3w_011_iff_no_driver_eventually_011 :
    Rule30EtherThree.C3w Rule30EtherThree.w011 ↔
      ∀ (m : Nat) (s : Int → Bool) (c : Nat → Bool),
        0 < m → (∀ p : Int, p < -(m : Int) → s p = false) → s (-(m : Int)) = true →
        ¬ ∃ T, ∀ t, T ≤ t →
          head c s t = Rule30EtherThree.wordAt3 Rule30EtherThree.w011 (t - T) := by
  constructor
  · rintro hC m s c hm hs0 hs1 ⟨T, hT⟩
    let c' : Nat → Bool := fun k => c (T + k)
    let s' : Int → Bool := L c s T
    let h : Nat → Bool := fun k => Rule30EtherThree.wordAt3 Rule30EtherThree.w011 k
    have hh : ∀ k, head c' s' k = h k := by
      intro k
      unfold head
      rw [← L_add c s T k (-1) (by omega)]
      have ht := hT (T + k) (by omega)
      rwa [show T + k - T = k by omega] at ht
    have heff : effBoundary h = fun k =>
        Rule30EtherThree.wordAt3 (Rule30EtherThree.effWord3 Rule30EtherThree.w011) k := by
      funext k
      exact (Rule30EtherThree.wordAt3_effWord3 Rule30EtherThree.w011 k).symm
    have hreal := ((exists_driver_with_head_iff s' h).1 ⟨c', hh⟩).2
    rw [heff] at hreal
    have hE := edge (c := c) hs0 hs1 hm T
    refine hC (shiftLeft s') ⟨m + T, fun p hp => ?_⟩ ⟨0, fun k _ => ?_⟩
    · unfold shiftLeft
      rw [ite_eq_left (by omega)]
      exact hE.1 (p - 1) (by omega)
    · rw [Rule30EtherThree.fits3_011]
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · simp [h0]
      · have hk1 : h k = true := by
          unfold h; rw [Rule30EtherThree.wordAt3_011]; simp [h1]
        have hk2 : h (k + 1) = true := by
          unfold h; rw [Rule30EtherThree.wordAt3_011]; simp [show (k + 1) % 3 = 2 by omega]
        have hfk := hreal k hk1
        unfold head at hfk
        rw [hk2] at hfk
        simp [h1, hfk]
      · have hk1 : h k = true := by
          unfold h; rw [Rule30EtherThree.wordAt3_011]; simp [h2]
        have hk2 : h (k + 1) = false := by
          unfold h; rw [Rule30EtherThree.wordAt3_011]; simp [show (k + 1) % 3 = 0 by omega]
        have hfk := hreal k hk1
        unfold head at hfk
        rw [hk2] at hfk
        simp [h2, hfk]
  · intro hno
    refine (Rule30EtherThree.C3w_iff_C3w0 Rule30EtherThree.w011).2 fun s₀ ⟨M, hM⟩ hall => ?_
    let eff011 : Nat → Bool := fun k =>
      Rule30EtherThree.wordAt3 (Rule30EtherThree.effWord3 Rule30EtherThree.w011) k
    let h : Nat → Bool := fun t => Rule30EtherThree.wordAt3 Rule30EtherThree.w011 (t + 1)
    have heff : effBoundary h = fun t => eff011 (1 + t) := by
      funext t
      unfold effBoundary h eff011
      rw [Rule30EtherThree.wordAt3_effWord3, show 1 + t = t + 1 by omega]
    let s₁ : Int → Bool := L eff011 s₀ 1
    let s : Int → Bool := fun p =>
      if p = -1 then true else if p < -1 then s₁ (p + 1) else false
    have hsh : ∀ p : Int, p < 0 → shiftLeft s p = s₁ p := by
      intro p hp
      unfold shiftLeft s
      rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_left (by omega),
        show p - 1 + 1 = p by omega]
    have hLsh : ∀ t (p : Int), p < 0 →
        L (effBoundary h) (shiftLeft s) t p = L eff011 s₀ (1 + t) p := by
      intro t
      induction t with
      | zero =>
        intro p hp
        rw [L_zero hp, hsh p hp, Nat.add_zero]
      | succ t ih =>
        intro p hp
        rw [show 1 + (t + 1) = (1 + t) + 1 by omega, L_succ hp, L_succ hp,
          ih (p - 1) (by omega), ih p hp]
        by_cases hp1 : p + 1 < 0
        · rw [ih (p + 1) hp1]
        · rw [show p + 1 = 0 by omega, L_col0, L_col0, heff]
    have hreal : h 0 = s (-1) ∧
        ∀ t, h t = true → head (effBoundary h) (shiftLeft s) t = !h (t + 1) := by
      refine ⟨by unfold h s; rw [Rule30EtherThree.wordAt3_011]; simp, fun t ht => ?_⟩
      unfold head
      rw [hLsh t (-1) (by omega)]
      have hfit := hall (1 + t)
      rw [Rule30EtherThree.fits3_011] at hfit
      unfold h at ht ⊢
      rw [Rule30EtherThree.wordAt3_011] at ht ⊢
      have hmod : (1 + t) % 3 = 1 ∨ (1 + t) % 3 = 2 := by
        have hlt : 1 ≤ (t + 1) % 3 := by simpa using ht
        omega
      rcases hmod with h1 | h2
      · have h2' : (t + 1 + 1) % 3 = 2 := by omega
        simp [h1] at hfit
        simp [h2']
        exact hfit
      · have h0' : (t + 1 + 1) % 3 = 0 := by omega
        simp [h2] at hfit
        simp [h0']
        exact hfit
    obtain ⟨c, hc⟩ := (exists_driver_with_head_iff s h).2 hreal
    have hs₁fin : ∀ p : Int, p < -((M + 1 : Nat) : Int) → s₁ p = false :=
      Rule30EtherThree.L_eq_false_of_lt eff011 s₀ M hM 1
    have hbound : ∀ p : Int, p < -((M + 2 : Nat) : Int) → s p = false := by
      intro p hp
      unfold s
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      exact hs₁fin (p + 1) (by omega)
    obtain ⟨m, hm, hs0, hs1⟩ := edge_of_bounded_and_neg_one hbound (by unfold s; simp)
    refine hno m s c hm hs0 hs1 ⟨2, fun t ht => ?_⟩
    rw [hc t]
    unfold h
    rw [Rule30EtherThree.wordAt3_011, Rule30EtherThree.wordAt3_011]
    have : (t + 1) % 3 = (t - 2) % 3 := by omega
    rw [this]

end Rule30MaskedHeadComplexity
end Ruliology.CellularAutomata
