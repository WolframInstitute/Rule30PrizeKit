module

public import Ruliology.CellularAutomata.Rule30DirectColumn
public import Ruliology.CellularAutomata.Rule30SevenBlackWall
public import Ruliology.CellularAutomata.Rule30WhiteTenWall
public import Ruliology.CellularAutomata.Rule30WhiteEighteenWall
public import Ruliology.CellularAutomata.Rule30StripeWall

/-!
# Rule 30: complexity, aperiodicity, and block-coding exclusions across visible-wall classes

This module extends the direct-column repetition framework of `Rule30DirectColumn` and
`Rule30Certificates.DirectColumnCopies` across all six visible-neighbour wall classes of
`Rule30NineBlackWall`, `Rule30SparsePulseWall`, `Rule30SevenBlackWall`, `Rule30WhiteTenWall`,
`Rule30WhiteEighteenWall`, and `Rule30StripeWall`.

1. Factor complexity and aperiodicity from `¬ Copies`:
   * `factorCount_le_of_eventuallyPeriodic`: any eventually periodic Boolean word with onset `T`
     and period `P > 0` has at most `T + P` distinct factors of every length `n`.
   * `not_eventuallyPeriodic_of_no_copies`: combining `factorCount_le_of_eventuallyPeriodic` with
     `Rule30DirectColumn.complexity_excess` at `K = T + P` yields `¬ Copies c → ¬ EventuallyPeriodic c`.
   * `determined_factor_excess` and `determined_not_eventuallyPeriodic`: for any left-bounded
     configuration `x` (`x lo = true`, `∀ p < lo, x p = false`), column `i`, and onset `start`
     whose masked observation `obs x i` is determined by a fixed `(r + 1)`-cell window of column
     `i`, the tail has unbounded factor excess over `n` and column `i` is not eventually periodic.
   * `sparse_not_eventuallyPeriodic`: immediate aperiodicity for
     `Rule30SparsePulseWall.Sparse`, taking the masked-Jen step noted as untaken in
     `Rule30SparsePulseWall` (`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`
     already excludes eventually periodic members of `Rule30NineBlackWall.Nine`, while
     `Rule30GrammarCategoriesCoupled` bounds periodic center segments in block categories covering
     `(1, ≥ 10), (2, ≥ 8), (4, ≥ 7), (≥ 9, ≥ 9)` and `wide_blocks_bound` for `≥ 18` white on
     left-bounded rows, and `Rule30GrammarRuns` and `Rule30White17Runs` cover the single-seed center; `Rule30DecidedNeighbor.no_period_of_decided` separately excludes eventual periodicity whenever the past since a tick decides the nearest cell at white ticks, whereas this module derives `¬ Copies`, unbounded factor excess, and `Expands` block-coding exclusions via `Rule30DirectColumn`).

2. All remaining visible-wall classes:
   * `Rule30SevenBlackWall.Seven` (lookback `r = 1`): `seven_black_no_copies`,
     `seven_black_factor_excess`, `seven_black_not_eventuallyPeriodic`.
   * `Rule30WhiteTenWall.Ten` (lookback `r = 5` after `exists_after`): `white_ten_no_copies`,
     `white_ten_factor_excess`, `white_ten_not_eventuallyPeriodic`.
   * `Rule30WhiteEighteenWall.Wall W` for every `16 ≤ W`, subsuming `Wall 16` and `Wall 18`
     (lookback `r = 7`): `white_wall_no_copies`, `white_wall_factor_excess`,
     `white_wall_not_eventuallyPeriodic`.
   * `Rule30StripeWall.Stripe k` for every `1 ≤ k` (lookback `r = 11 * k`):
     `stripe_wall_no_copies`, `stripe_wall_factor_excess`,
     `stripe_wall_not_eventuallyPeriodic`.

3. Block-coding exclusions and single-cell seed corollaries:
   * `stripe_from_blocks` (`Stripe k` for `k ≥ 1`: arbitrary variable-length blocks beginning
     with at least `9 * k` black cells followed by at most `2 * k` arbitrary cells) and
     `white_wall_from_blocks` (`Wall W` for `18 ≤ W`: nine initial black cells followed by
     arbitrary variable-length blocks of at least one black cell and at least `W` white cells).
   * `periodic_blocks_copies`, `endpoint_stripe_column`, `free_phase_stripe_column`,
     `periodic_stripe_column`, `endpoint_white_wall_column`, `free_phase_white_wall_column`,
     `periodic_white_wall_column`: irrational-rotation (`endpoint_copies`), Farey free-phase
     (`free_phase_copies`), and eventually periodic block encodings in these grammars cannot
     occur on any column of any left-bounded configuration.
   * `VisibleWall`, `seed_visible_wall_factor_excess`, `seed_visible_wall_not_eventuallyPeriodic`,
     and `center_visible_wall_not_eventuallyPeriodic`: unified consequences for every column of
     the single-cell Rule 30 evolution (`Rule30Jen.cell` / `evol Rule30Realization.seed`) and its
     center column (`Rule30Prize.center`).

Plain Lean 4.35.0 with no Mathlib imports; no new finite certificates are added beyond the
imported visible-wall modules (small arithmetic inequalities use `decide`).
Whether any of the aperiodic classes `Nine`, `Sparse`, `Seven`, `Ten`, `Wall W` (`16 ≤ W`), or
`Stripe k` (`1 ≤ k`; `Stripe 0` is the all-black sequence, already excluded by
`Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs`) is empty on left-bounded starts,
and Rule 30 Prize Problems 1 to 3, remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30VisibleWallConsequences

open Rule30Jen Rule30Realization Rule30Prize Rule30ZeroWallDiagonals
open Rule30RotationBlocks Rule30RotationFreePhase Rule30DirectColumn

/-! ### Section 1: Factor complexity, aperiodicity, and finite-window determination -/

private theorem periodic_mul {α : Type} {f : Nat → α} {T P : Nat}
    (hper : ∀ t, T ≤ t → f (t + P) = f t) (q : Nat) :
    ∀ t, T ≤ t → f (t + P * q) = f t := by
  induction q with
  | zero =>
    intro t _
    simp
  | succ q ih =>
    intro t ht
    rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (by omega), ih t ht]

private theorem eventuallyPeriodic_shift {f : Nat → Bool} (start : Nat)
    (hper : EventuallyPeriodic f) : EventuallyPeriodic (fun t => f (start + t)) := by
  obtain ⟨T, P, hP, hstep⟩ := hper
  refine ⟨T, P, hP, fun t ht => ?_⟩
  dsimp only
  rw [show start + (t + P) = (start + t) + P by omega]
  exact hstep (start + t) (by omega)

/-- Any eventually periodic Boolean sequence with onset `T` and period `P > 0` has at most
`T + P` distinct factors of every length `n`. -/
theorem factorCount_le_of_eventuallyPeriodic {f : Nat → Bool} {T P : Nat}
    (hP : 0 < P) (hper : ∀ t, T ≤ t → f (t + P) = f t) (n : Nat) :
    factorCount f n ≤ T + P := by
  apply factorCount_le f n (T + P) id
  intro i
  by_cases hi : i < T + P
  · exact ⟨i, hi, fun _ _ => rfl⟩
  · let q := (i - T) / P
    let rem := (i - T) % P
    have hrem : rem < P := Nat.mod_lt (i - T) hP
    have hdiv : P * q + rem = i - T := Nat.div_add_mod (i - T) P
    refine ⟨T + rem, by omega, fun r _ => ?_⟩
    have hi_eq : i + r = (T + rem + r) + P * q := by omega
    rw [hi_eq, periodic_mul hper q (T + rem + r) (by omega)]
    rfl

/-- A Boolean sequence without bounded-deficit copies is not eventually periodic. -/
theorem not_eventuallyPeriodic_of_no_copies {c : Nat → Bool} (h : ¬ Copies c) :
    ¬ EventuallyPeriodic c := by
  rintro ⟨T, P, hP, hper⟩
  obtain ⟨N, hN⟩ := complexity_excess c h (T + P)
  have hgt := hN N (Nat.le_refl N)
  have hle := factorCount_le_of_eventuallyPeriodic hP hper N
  omega

/-- If equal `(r + 1)`-cell windows determine the masked observation at the last tick of the
window, the column's temporal factor count eventually exceeds `n + K` for every `K`. -/
theorem determined_factor_excess (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start r : Nat)
    (determines : ∀ a b, (∀ j, j ≤ r → evol x (start + (a + j)) i = evol x (start + (b + j)) i) →
      obs x i (start + (a + r)) = obs x i (start + (b + r))) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (fun t => evol x (start + t) i) n :=
  complexity_excess _ (determined_no_copies x lo i hB hW start r determines)

/-- Under the same finite-window determination hypothesis from any onset `start`, column `i` is
not eventually periodic. -/
theorem determined_not_eventuallyPeriodic (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start r : Nat)
    (determines : ∀ a b, (∀ j, j ≤ r → evol x (start + (a + j)) i = evol x (start + (b + j)) i) →
      obs x i (start + (a + r)) = obs x i (start + (b + r))) :
    ¬ EventuallyPeriodic (fun t => evol x t i) := fun hper =>
  not_eventuallyPeriodic_of_no_copies (determined_no_copies x lo i hB hW start r determines)
    (eventuallyPeriodic_shift start hper)

/-- A column of a left-bounded configuration that is sparse from any onset is not eventually
periodic. -/
theorem sparse_not_eventuallyPeriodic (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30SparsePulseWall.Sparse (fun t => evol x (start + t) i)) :
    ¬ EventuallyPeriodic (fun t => evol x t i) := fun hper =>
  not_eventuallyPeriodic_of_no_copies (sparse_no_copies x lo i hB hW start h)
    (eventuallyPeriodic_shift start hper)

/-! ### Section 2: Remaining visible-wall classes (`Seven`, `Ten`, `Wall W`, `Stripe k`) -/

/-- A seven-black column (`Rule30SevenBlackWall.Seven`) of a left-bounded configuration has no
bounded-deficit copies (lookback `r = 1`). -/
theorem seven_black_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30SevenBlackWall.Seven (fun t => evol x (start + t) i)) :
    ¬ Copies (fun t => evol x (start + t) i) := by
  apply determined_no_copies x lo i hB hW start 1
  intro a b same
  have curr := same 1 (by decide)
  have prev := same 0 (by decide)
  simp only [Nat.add_zero] at prev
  apply Prod.ext curr
  change (_ || _) = (_ || _)
  cases ha : evol x (start + (a + 1)) i with
  | true => simp [curr.symm.trans ha]
  | false =>
    have hb := curr.symm.trans ha
    rw [hb, Rule30SevenBlackWall.right_of_evol x i start h _ ha,
      Rule30SevenBlackWall.right_of_evol x i start h _ hb]
    simpa using congrArg (!·) prev

/-- A seven-black column of a left-bounded configuration has unbounded temporal factor excess. -/
theorem seven_black_factor_excess (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30SevenBlackWall.Seven (fun t => evol x (start + t) i)) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (fun t => evol x (start + t) i) n :=
  complexity_excess _ (seven_black_no_copies x lo i hB hW start h)

/-- A seven-black column of a left-bounded configuration is not eventually periodic. -/
theorem seven_black_not_eventuallyPeriodic (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30SevenBlackWall.Seven (fun t => evol x (start + t) i)) :
    ¬ EventuallyPeriodic (fun t => evol x t i) := fun hper =>
  not_eventuallyPeriodic_of_no_copies (seven_black_no_copies x lo i hB hW start h)
    (eventuallyPeriodic_shift start hper)

private theorem white_ten_back_eq {c : Nat → Bool} {a b j : Nat} (hj : j ≤ 5)
    (same : ∀ m, m ≤ 5 → c (a + m) = c (b + m)) :
    Rule30WhiteTenWall.back c (a + 5) j = Rule30WhiteTenWall.back c (b + 5) j := by
  have ha : j ≤ a + 5 := by omega
  have hb : j ≤ b + 5 := by omega
  simp only [Rule30WhiteTenWall.back, ha, hb, decide_true, Bool.true_and]
  rw [show a + 5 - j = a + (5 - j) by omega, show b + 5 - j = b + (5 - j) by omega]
  exact same (5 - j) (by omega)

/-- A column in `Rule30WhiteTenWall.Ten` of a left-bounded configuration has no bounded-deficit
copies (lookback `r = 5` after `Rule30WhiteTenWall.exists_after`). -/
theorem white_ten_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30WhiteTenWall.Ten (fun t => evol x (start + t) i)) :
    ¬ Copies (fun t => evol x (start + t) i) := by
  intro copies
  obtain ⟨T, hS, hA⟩ := Rule30WhiteTenWall.exists_after x i start h
  let t₀ := start + T
  let c := fun t => evol x (t₀ + t) i
  have hshift : ∀ t, c t = evol x (start + (T + t)) i := fun t => by
    simp [c, t₀, Nat.add_assoc]
  have hten : Rule30WhiteTenWall.Ten c := by
    simpa [c, t₀, Nat.add_assoc] using h.shift hS
  have law (k : Nat) (hk : c k = false) :=
    Rule30WhiteTenWall.right_of_law x i t₀ c hten hA k (fun _ _ => rfl) hk
  apply determined_no_copies x lo i hB hW t₀ 5 _
    (copies_tail T 0 (by simpa using hshift) copies)
  intro a b same
  have curr : c (a + 5) = c (b + 5) := same 5 (by decide)
  apply Prod.ext curr
  change (c (a + 5) || _) = (c (b + 5) || _)
  cases ha : c (a + 5) with
  | true => simp [curr.symm.trans ha]
  | false =>
    have hb := curr.symm.trans ha
    rw [hb, law _ ha, law _ hb]
    have h1 := white_ten_back_eq (c := c) (a := a) (b := b) (j := 1) (by decide) same
    have h2 := white_ten_back_eq (c := c) (a := a) (b := b) (j := 2) (by decide) same
    have h3 := white_ten_back_eq (c := c) (a := a) (b := b) (j := 3) (by decide) same
    have h5 := white_ten_back_eq (c := c) (a := a) (b := b) (j := 5) (by decide) same
    simp [Rule30WhiteTenWall.U, h1, h2, h3, h5]

/-- A column in `Rule30WhiteTenWall.Ten` of a left-bounded configuration has unbounded temporal
factor excess. -/
theorem white_ten_factor_excess (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30WhiteTenWall.Ten (fun t => evol x (start + t) i)) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (fun t => evol x (start + t) i) n :=
  complexity_excess _ (white_ten_no_copies x lo i hB hW start h)

/-- A column in `Rule30WhiteTenWall.Ten` of a left-bounded configuration is not eventually
periodic. -/
theorem white_ten_not_eventuallyPeriodic (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30WhiteTenWall.Ten (fun t => evol x (start + t) i)) :
    ¬ EventuallyPeriodic (fun t => evol x t i) := fun hper =>
  not_eventuallyPeriodic_of_no_copies (white_ten_no_copies x lo i hB hW start h)
    (eventuallyPeriodic_shift start hper)

/-- A column in `Rule30WhiteEighteenWall.Wall W` (`16 ≤ W`, subsuming `Wall 16` and `Wall 18`)
of a left-bounded configuration has no bounded-deficit copies (lookback `r = 7`). -/
theorem white_wall_no_copies {W : Nat} (hW16 : 16 ≤ W) (x : Int → Bool) (lo i : Int)
    (hB : x lo = true) (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30WhiteEighteenWall.Wall W (fun t => evol x (start + t) i)) :
    ¬ Copies (fun t => evol x (start + t) i) := by
  let c := fun t => evol x (start + t) i
  have law (k : Nat) (hk : c k = false) :=
    Rule30WhiteEighteenWall.right_of_law hW16 x i start c h k (fun _ _ => rfl) hk
  apply determined_no_copies x lo i hB hW start 7
  intro a b same
  have curr : c (a + 7) = c (b + 7) := same 7 (by decide)
  apply Prod.ext curr
  change (c (a + 7) || _) = (c (b + 7) || _)
  cases ha : c (a + 7) with
  | true => simp [curr.symm.trans ha]
  | false =>
    have hb := curr.symm.trans ha
    rw [hb, law _ ha, law _ hb]
    have hU : Rule30WhiteEighteenWall.U c (a + 7) = Rule30WhiteEighteenWall.U c (b + 7) := by
      apply Rule30WhiteEighteenWall.lawOf_congr
      intro m hm
      have hma : m ≤ a + 7 := by omega
      have hmb : m ≤ b + 7 := by omega
      simp only [Rule30WhiteEighteenWall.back, hma, hmb, decide_true, Bool.true_and]
      rw [show a + 7 - m = a + (7 - m) by omega, show b + 7 - m = b + (7 - m) by omega]
      exact same (7 - m) (by omega)
    rw [hU]

/-- A column in `Rule30WhiteEighteenWall.Wall W` (`16 ≤ W`) of a left-bounded configuration has
unbounded temporal factor excess. -/
theorem white_wall_factor_excess {W : Nat} (hW16 : 16 ≤ W) (x : Int → Bool) (lo i : Int)
    (hB : x lo = true) (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30WhiteEighteenWall.Wall W (fun t => evol x (start + t) i)) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (fun t => evol x (start + t) i) n :=
  complexity_excess _ (white_wall_no_copies hW16 x lo i hB hW start h)

/-- A column in `Rule30WhiteEighteenWall.Wall W` (`16 ≤ W`) of a left-bounded configuration is not
eventually periodic. -/
theorem white_wall_not_eventuallyPeriodic {W : Nat} (hW16 : 16 ≤ W) (x : Int → Bool) (lo i : Int)
    (hB : x lo = true) (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30WhiteEighteenWall.Wall W (fun t => evol x (start + t) i)) :
    ¬ EventuallyPeriodic (fun t => evol x t i) := fun hper =>
  not_eventuallyPeriodic_of_no_copies (white_wall_no_copies hW16 x lo i hB hW start h)
    (eventuallyPeriodic_shift start hper)

private theorem stripe_blackBefore_eq {k : Nat} {c : Nat → Bool} {a b d : Nat}
    (hd1 : 9 * k ≤ d) (hd2 : d ≤ 11 * k)
    (same : ∀ j, j ≤ 11 * k → c (a + j) = c (b + j)) :
    Rule30StripeWall.blackBefore k c (a + d) = Rule30StripeWall.blackBefore k c (b + d) := by
  have ha : 9 * k ≤ a + d := by omega
  have hb : 9 * k ≤ b + d := by omega
  simp only [Rule30StripeWall.blackBefore, ha, hb, decide_true, Bool.true_and]
  have hall : ∀ (l : List Nat), (∀ j, j ∈ l → j < 9 * k) →
      l.all (fun j => c (a + d - 1 - j)) = l.all (fun j => c (b + d - 1 - j)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x < 9 * k := hl x (by simp)
      have hxs : ∀ j, j ∈ xs → j < 9 * k := fun j hj => hl j (by simp [hj])
      simp only [List.all_cons]
      rw [show a + d - 1 - x = a + (d - 1 - x) by omega,
        show b + d - 1 - x = b + (d - 1 - x) by omega,
        same (d - 1 - x) (by omega), ih hxs]
  exact hall (List.range (9 * k)) (fun j hj => List.mem_range.mp hj)

private theorem stripe_U_eq {k : Nat} {c : Nat → Bool} (h : Rule30StripeWall.Stripe k c)
    {a b : Nat} (ha : c (a + 11 * k) = false) (hb : c (b + 11 * k) = false)
    (same : ∀ j, j ≤ 11 * k → c (a + j) = c (b + j)) :
    Rule30StripeWall.U k c (a + 11 * k) = Rule30StripeWall.U k c (b + 11 * k) := by
  obtain ⟨sa₀, hsa₀_le, hsa₀_lt, hba₀⟩ := h (a + 11 * k) ha
  obtain ⟨hsb₀, hsb₀_le, hsb₀_lt, hbb₀⟩ := h (b + 11 * k) hb
  let sa := Rule30StripeWall.start k c (a + 11 * k)
  let sb := Rule30StripeWall.start k c (b + 11 * k)
  have hsa_le : sa ≤ a + 11 * k := Rule30StripeWall.start_le k c (a + 11 * k)
  have hsb_le : sb ≤ b + 11 * k := Rule30StripeWall.start_le k c (b + 11 * k)
  obtain ⟨hsa₀_s, hba⟩ := Rule30StripeWall.start_max k c (a + 11 * k) sa₀ hsa₀_le hba₀
  obtain ⟨hsb₀_s, hbb⟩ := Rule30StripeWall.start_max k c (b + 11 * k) hsb₀ hsb₀_le hbb₀
  change sa₀ ≤ sa at hsa₀_s
  change Rule30StripeWall.blackBefore k c sa = true at hba
  change hsb₀ ≤ sb at hsb₀_s
  change Rule30StripeWall.blackBefore k c sb = true at hbb
  let da := sa - a
  let db := sb - b
  have hsa_eq : sa = a + da := by omega
  have hsb_eq : sb = b + db := by omega
  have hda_gt : 9 * k < da := by omega
  have hdb_gt : 9 * k < db := by omega
  have hda_le : da ≤ 11 * k := by omega
  have hdb_le : db ≤ 11 * k := by omega
  have hba_at_b : Rule30StripeWall.blackBefore k c (b + da) = true := by
    rw [← stripe_blackBefore_eq (by omega) hda_le same, ← hsa_eq]
    exact hba
  have hbb_at_a : Rule30StripeWall.blackBefore k c (a + db) = true := by
    rw [stripe_blackBefore_eq (by omega) hdb_le same, ← hsb_eq]
    exact hbb
  have hda_le_db : da ≤ db := by
    have := (Rule30StripeWall.start_max k c (b + 11 * k) (b + da) (by omega) hba_at_b).1
    change b + da ≤ sb at this
    omega
  have hdb_le_da : db ≤ da := by
    have := (Rule30StripeWall.start_max k c (a + 11 * k) (a + db) (by omega) hbb_at_a).1
    change a + db ≤ sa at this
    omega
  have hdeq : da = db := Nat.le_antisymm hda_le_db hdb_le_da
  have hlen : a + 11 * k - sa = b + 11 * k - sb := by omega
  unfold Rule30StripeWall.U
  change (Rule30StripeWall.drive ((List.range (a + 11 * k - sa)).map fun j => c (sa + j))
      (Rule30StripeWall.stripes k)).headD false =
    (Rule30StripeWall.drive ((List.range (b + 11 * k - sb)).map fun j => c (sb + j))
      (Rule30StripeWall.stripes k)).headD false
  rw [hlen]
  congr 2
  apply List.map_congr_left
  intro j hj
  have hj' : j < b + 11 * k - sb := List.mem_range.mp hj
  rw [hsa_eq, hsb_eq, hdeq, Nat.add_assoc, Nat.add_assoc]
  exact same (db + j) (by omega)

/-- A column in `Rule30StripeWall.Stripe k` (`1 ≤ k`) of a left-bounded configuration
has no bounded-deficit copies (lookback `r = 11 * k`). -/
theorem stripe_wall_no_copies {k : Nat} (hk : 1 ≤ k) (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30StripeWall.Stripe k (fun t => evol x (start + t) i)) :
    ¬ Copies (fun t => evol x (start + t) i) := by
  have _ := hk
  let c := fun t => evol x (start + t) i
  apply determined_no_copies x lo i hB hW start (11 * k)
  intro a b same
  have curr : c (a + 11 * k) = c (b + 11 * k) := same (11 * k) (Nat.le_refl _)
  apply Prod.ext curr
  change (c (a + 11 * k) || _) = (c (b + 11 * k) || _)
  cases ha : c (a + 11 * k) with
  | true => simp [curr.symm.trans ha]
  | false =>
    have hb := curr.symm.trans ha
    have la := Rule30StripeWall.right_of_law k x i start c h (a + 11 * k) (fun _ _ => rfl) ha
    have lb := Rule30StripeWall.right_of_law k x i start c h (b + 11 * k) (fun _ _ => rfl) hb
    rw [hb, la, lb, stripe_U_eq h ha hb same]

/-- A column in `Rule30StripeWall.Stripe k` (`1 ≤ k`) of a left-bounded configuration
has unbounded temporal factor excess. -/
theorem stripe_wall_factor_excess {k : Nat} (hk : 1 ≤ k) (x : Int → Bool) (lo i : Int)
    (hB : x lo = true) (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30StripeWall.Stripe k (fun t => evol x (start + t) i)) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (fun t => evol x (start + t) i) n :=
  complexity_excess _ (stripe_wall_no_copies hk x lo i hB hW start h)

/-- A column in `Rule30StripeWall.Stripe k` (`1 ≤ k`) of a left-bounded configuration
is not eventually periodic. -/
theorem stripe_wall_not_eventuallyPeriodic {k : Nat} (hk : 1 ≤ k) (x : Int → Bool) (lo i : Int)
    (hB : x lo = true) (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : Rule30StripeWall.Stripe k (fun t => evol x (start + t) i)) :
    ¬ EventuallyPeriodic (fun t => evol x t i) := fun hper =>
  not_eventuallyPeriodic_of_no_copies (stripe_wall_no_copies hk x lo i hB hW start h)
    (eventuallyPeriodic_shift start hper)

/-! ### Section 3: Block-coding exclusions and single-cell seed corollaries -/

/-- Any variable-length block encoding whose blocks each begin with `blackLen v ≥ 9 * k` black
cells followed by at most `2 * k` arbitrary cells lies in `Rule30StripeWall.Stripe k`. -/
theorem stripe_from_blocks {α : Type} {k : Nat} (hk : 1 ≤ k) (letters : Nat → α)
    (len blackLen : α → Nat) (symbol : α → Nat → Bool)
    (hblk : ∀ v, 9 * k ≤ blackLen v) (hle : ∀ v, blackLen v ≤ len v)
    (hcap : ∀ v, len v ≤ blackLen v + 2 * k)
    (hones : ∀ v y, y < blackLen v → symbol v y = true)
    (c : Nat → Bool) (code : Expands letters len symbol c) :
    Rule30StripeWall.Stripe k c := by
  let w := fun t => len (letters t)
  have hpos : ∀ t, 1 ≤ w t := fun t => by
    dsimp only [w]
    have := hblk (letters t)
    have := hle (letters t)
    omega
  have hbound : ∀ t, t ≤ total w t := fun t => by
    simpa [total] using le_total w hpos 0 t
  intro t ht
  have henough : total w 0 + t < total w (0 + (t + 1)) := by
    simp only [show total w 0 = 0 by rfl, Nat.zero_add]
    exact Nat.lt_of_succ_le (hbound (t + 1))
  obtain ⟨e, _, y, hy, heq⟩ := locate w 0 t (t + 1) henough
  simp only [Nat.zero_add, show total w 0 = 0 by rfl] at heq hy
  have hat := code e y hy
  rw [← heq, ht] at hat
  have hge : blackLen (letters e) ≤ y := by
    rcases Nat.lt_or_ge y (blackLen (letters e)) with hlt | hge
    · rw [hones (letters e) y hlt] at hat
      exact absurd hat (by decide)
    · exact hge
  have hb9 := hblk (letters e)
  have hbl := hle (letters e)
  have hbc := hcap (letters e)
  have hyl : y < len (letters e) := hy
  refine ⟨total w e + blackLen (letters e), by omega, by omega, ?_⟩
  unfold Rule30StripeWall.blackBefore
  rw [decide_eq_true (show 9 * k ≤ total w e + blackLen (letters e) by omega), Bool.true_and]
  rw [List.all_eq_true]
  intro j hj
  have hj' : j < 9 * k := List.mem_range.mp hj
  rw [show total w e + blackLen (letters e) - 1 - j =
      total w e + (blackLen (letters e) - 1 - j) by omega,
    code e (blackLen (letters e) - 1 - j) (by omega)]
  exact hones (letters e) (blackLen (letters e) - 1 - j) (by omega)

/-- Any sequence starting with nine black cells followed by arbitrary variable-length blocks of
at least one black cell and at least `W` white cells (`18 ≤ W`) lies in
`Rule30WhiteEighteenWall.Wall W`. -/
theorem white_wall_from_blocks {α : Type} {W : Nat} (hW : 18 ≤ W) (letters : Nat → α)
    (len blackLen : α → Nat) (hpos : ∀ v, 1 ≤ blackLen v)
    (hgap : ∀ v, blackLen v + W ≤ len v) (c : Nat → Bool)
    (hinit : ∀ s, s < 9 → c s = true)
    (code : Expands letters len (fun v y => decide (y < blackLen v)) (fun t => c (9 + t))) :
    Rule30WhiteEighteenWall.Wall W c := by
  let w := fun t => len (letters t)
  have hwpos : ∀ t, 1 ≤ w t := fun t => by
    dsimp only [w]
    have := hpos (letters t)
    have := hgap (letters t)
    omega
  have hbound : ∀ t, t ≤ total w t := fun t => by
    simpa [total] using le_total w hwpos 0 t
  refine ⟨hinit, ?_, fun hlt => by omega, ?_, ?_⟩
  · intro t ht ht1 s hs1 hsW
    have ht9 : 9 ≤ t := by
      rcases Nat.lt_or_ge t 8 with hlt | hge
      · rw [hinit (t + 1) (by omega)] at ht1
        exact absurd ht1 (by decide)
      · rcases Nat.eq_or_lt_of_le hge with rfl | hgt
        · have h0 : c 9 = decide (0 < blackLen (letters 0)) :=
            code 0 0 (by have := hpos (letters 0); have := hgap (letters 0); omega)
          have hb0 := hpos (letters 0)
          rw [show (8 + 1 : Nat) = 9 by omega, h0] at ht1
          have : decide (0 < blackLen (letters 0)) = true := decide_eq_true (by omega)
          rw [this] at ht1
          exact absurd ht1 (by decide)
        · omega
    let u := t - 9
    have henough : total w 0 + u < total w (0 + (u + 1)) := by
      simp only [show total w 0 = 0 by rfl, Nat.zero_add]
      exact Nat.lt_of_succ_le (hbound (u + 1))
    obtain ⟨e, _, y, hy, heq⟩ := locate w 0 u (u + 1) henough
    simp only [Nat.zero_add, show total w 0 = 0 by rfl] at heq hy
    have hpe := hpos (letters e)
    have hge := hgap (letters e)
    have hat : c (9 + (total w e + y)) = decide (y < blackLen (letters e)) := code e y hy
    rw [show 9 + (total w e + y) = t by omega, ht] at hat
    have hy_lt : y < blackLen (letters e) := by
      simpa using hat.symm
    have hat1 : c (9 + (total w e + (y + 1))) = decide (y + 1 < blackLen (letters e)) :=
      code e (y + 1) (by omega)
    rw [show 9 + (total w e + (y + 1)) = t + 1 by omega, ht1] at hat1
    have hy1_ge : blackLen (letters e) ≤ y + 1 := by
      have : ¬ (y + 1 < blackLen (letters e)) := by
        simpa using hat1.symm
      omega
    have hats : c (9 + (total w e + (y + s))) = decide (y + s < blackLen (letters e)) :=
      code e (y + s) (by omega)
    rw [show 9 + (total w e + (y + s)) = t + s by omega] at hats
    rw [hats]
    exact decide_eq_false (by omega)
  · intro t
    refine ⟨9 + total w t, by have := hbound t; omega, ?_⟩
    have h0 : c (9 + (total w t + 0)) = decide (0 < blackLen (letters t)) :=
      code t 0 (by have := hpos (letters t); have := hgap (letters t); omega)
    have hpt := hpos (letters t)
    simp only [Nat.add_zero] at h0
    rw [h0]
    exact decide_eq_true (by omega)
  · intro t
    refine ⟨9 + (total w t + blackLen (letters t)), by have := hbound t; omega, ?_⟩
    have h0 : c (9 + (total w t + blackLen (letters t))) =
        decide (blackLen (letters t) < blackLen (letters t)) :=
      code t (blackLen (letters t)) (by have := hgap (letters t); omega)
    rw [h0]
    exact decide_eq_false (by omega)

/-- Any block expansion of an eventually periodic directive stream has bounded-deficit copies. -/
theorem periodic_blocks_copies {α β : Type} {c : Nat → α} {T P : Nat} (hP : 0 < P)
    (hper : ∀ n, T ≤ n → c (n + P) = c n) (len : α → Nat) (pos : ∀ z, 1 ≤ len z)
    (symbol : α → Nat → β) (out : Nat → β) (code : Expands c len symbol out) :
    Copies out := by
  let w := fun t => len (c t)
  have hwpos : ∀ t, 1 ≤ w t := fun t => pos _
  apply copies_blocks c len pos symbol out code
  intro H
  refine ⟨0, fun N => ?_⟩
  let a := T + H
  let b := a + P * N
  have hPN : N ≤ P * N := Nat.le_mul_of_pos_left N hP
  have hstep := le_total w hwpos a (total w b)
  refine ⟨a, b, total w b, by dsimp [a]; omega, by dsimp [b]; omega, ?_, ?_⟩
  · intro s _
    dsimp [b]
    rw [show a + P * N + s = (a + s) + P * N by omega,
      periodic_mul hper N (a + s) (by dsimp [a]; omega)]
  · change total w b + total w a ≤ total w (a + total w b) + 0
    omega

/-- No column of a left-bounded configuration can follow an endpoint irrational-rotation block
code in `Stripe k` (`k ≥ 1`). -/
theorem endpoint_stripe_column {k : Nat} (hk : 1 ≤ k) {g f : Nat → Int} (hg : IrrationalLine g)
    (hf : PhaseLine g f) (len blackLen : Int → Nat) (symbol : Int → Nat → Bool)
    (hblk : ∀ z, 9 * k ≤ blackLen z) (hle : ∀ z, blackLen z ≤ len z)
    (hcap : ∀ z, len z ≤ blackLen z + 2 * k)
    (hones : ∀ z y, y < blackLen z → symbol z y = true)
    (x : Int → Bool) (lo i : Int) (hB : x lo = true) (hW : ∀ p < lo, x p = false)
    (start : Nat) :
    ¬ Expands (fun t => f t - g t) len symbol (fun t => evol x (start + t) i) := fun code =>
  stripe_wall_no_copies hk x lo i hB hW start
    (stripe_from_blocks hk _ len blackLen symbol hblk hle hcap hones _ code)
    (endpoint_copies hg hf len (fun z => by have := hblk z; have := hle z; omega) symbol _ code)

/-- No column of a left-bounded configuration can follow a free-phase Farey rotation block code
in `Stripe k` (`k ≥ 1`). -/
theorem free_phase_stripe_column {k : Nat} (hk : 1 ≤ k) {g f₁ f₂ : Nat → Int}
    (hg : IrrationalLine g) (h₁ : PhaseLine g f₁) (h₂ : PhaseLine g f₂)
    (between : ∀ t, f₂ t ≤ f₁ t ∧ f₁ t ≤ f₂ t + 1) {gear : Nat} (gearPos : 0 < gear)
    (approx : ∀ N, ∃ (u : Int) (d : Nat) (U : Int) (D : Nat),
      N ≤ d ∧ (6 * gear + 16) * d ≤ gear * D ∧ Farey g u d U D)
    (len blackLen : Bool → Nat) (symbol : Bool → Nat → Bool)
    (hblk : ∀ z, 9 * k ≤ blackLen z) (hle : ∀ z, blackLen z ≤ len z)
    (hcap : ∀ z, len z ≤ blackLen z + 2 * k)
    (hones : ∀ z y, y < blackLen z → symbol z y = true)
    (x : Int → Bool) (lo i : Int) (hB : x lo = true) (hW : ∀ p < lo, x p = false)
    (start : Nat) :
    ¬ Expands (arcWord f₁ f₂) len symbol (fun t => evol x (start + t) i) := fun code =>
  stripe_wall_no_copies hk x lo i hB hW start
    (stripe_from_blocks hk _ len blackLen symbol hblk hle hcap hones _ code)
    (free_phase_copies hg h₁ h₂ between gearPos approx len
      (fun z => by have := hblk z; have := hle z; omega) symbol _ code)

/-- No column of a left-bounded configuration can follow an eventually periodic block code in
`Stripe k` (`k ≥ 1`). -/
theorem periodic_stripe_column {α : Type} {k : Nat} (hk : 1 ≤ k) {letters : Nat → α}
    {T P : Nat} (hP : 0 < P) (hper : ∀ n, T ≤ n → letters (n + P) = letters n)
    (len blackLen : α → Nat) (symbol : α → Nat → Bool)
    (hblk : ∀ z, 9 * k ≤ blackLen z) (hle : ∀ z, blackLen z ≤ len z)
    (hcap : ∀ z, len z ≤ blackLen z + 2 * k)
    (hones : ∀ z y, y < blackLen z → symbol z y = true)
    (x : Int → Bool) (lo i : Int) (hB : x lo = true) (hW : ∀ p < lo, x p = false)
    (start : Nat) :
    ¬ Expands letters len symbol (fun t => evol x (start + t) i) := fun code =>
  stripe_wall_no_copies hk x lo i hB hW start
    (stripe_from_blocks hk letters len blackLen symbol hblk hle hcap hones _ code)
    (periodic_blocks_copies hP hper len
      (fun z => by have := hblk z; have := hle z; omega) symbol _ code)

/-- No column of a left-bounded configuration starting with nine black cells can follow an
endpoint irrational-rotation block code with at least one black cell and at least 18 white
cells per block (`Wall 18`). -/
theorem endpoint_white_wall_column {g f : Nat → Int} (hg : IrrationalLine g)
    (hf : PhaseLine g f) (len blackLen : Int → Nat) (hpos : ∀ z, 1 ≤ blackLen z)
    (hgap : ∀ z, blackLen z + 18 ≤ len z)
    (x : Int → Bool) (lo i : Int) (hB : x lo = true) (hW : ∀ p < lo, x p = false)
    (start : Nat) (hinit : ∀ s, s < 9 → evol x (start + s) i = true) :
    ¬ Expands (fun t => f t - g t) len (fun z y => decide (y < blackLen z))
        (fun t => evol x (start + (9 + t)) i) := fun code =>
  white_wall_no_copies (W := 18) (by decide) x lo i hB hW start
    (white_wall_from_blocks (W := 18) (Nat.le_refl 18) _ len blackLen hpos hgap _ hinit code)
    (copies_tail 0 9 (fun t => by simp)
      (endpoint_copies hg hf len (fun z => by have := hpos z; have := hgap z; omega) _ _ code))

/-- No column of a left-bounded configuration starting with nine black cells can follow a
free-phase Farey rotation block code in `Wall 18`. -/
theorem free_phase_white_wall_column {g f₁ f₂ : Nat → Int} (hg : IrrationalLine g)
    (h₁ : PhaseLine g f₁) (h₂ : PhaseLine g f₂)
    (between : ∀ t, f₂ t ≤ f₁ t ∧ f₁ t ≤ f₂ t + 1) {gear : Nat} (gearPos : 0 < gear)
    (approx : ∀ N, ∃ (u : Int) (d : Nat) (U : Int) (D : Nat),
      N ≤ d ∧ (6 * gear + 16) * d ≤ gear * D ∧ Farey g u d U D)
    (len blackLen : Bool → Nat) (hpos : ∀ z, 1 ≤ blackLen z)
    (hgap : ∀ z, blackLen z + 18 ≤ len z)
    (x : Int → Bool) (lo i : Int) (hB : x lo = true) (hW : ∀ p < lo, x p = false)
    (start : Nat) (hinit : ∀ s, s < 9 → evol x (start + s) i = true) :
    ¬ Expands (arcWord f₁ f₂) len (fun z y => decide (y < blackLen z))
        (fun t => evol x (start + (9 + t)) i) := fun code =>
  white_wall_no_copies (W := 18) (by decide) x lo i hB hW start
    (white_wall_from_blocks (W := 18) (Nat.le_refl 18) _ len blackLen hpos hgap _ hinit code)
    (copies_tail 0 9 (fun t => by simp)
      (free_phase_copies hg h₁ h₂ between gearPos approx len
        (fun z => by have := hpos z; have := hgap z; omega) _ _ code))

/-- No column of a left-bounded configuration starting with nine black cells can follow an
eventually periodic block code in `Wall 18`. -/
theorem periodic_white_wall_column {α : Type} {letters : Nat → α} {T P : Nat} (hP : 0 < P)
    (hper : ∀ n, T ≤ n → letters (n + P) = letters n)
    (len blackLen : α → Nat) (hpos : ∀ z, 1 ≤ blackLen z)
    (hgap : ∀ z, blackLen z + 18 ≤ len z)
    (x : Int → Bool) (lo i : Int) (hB : x lo = true) (hW : ∀ p < lo, x p = false)
    (start : Nat) (hinit : ∀ s, s < 9 → evol x (start + s) i = true) :
    ¬ Expands letters len (fun z y => decide (y < blackLen z))
        (fun t => evol x (start + (9 + t)) i) := fun code =>
  white_wall_no_copies (W := 18) (by decide) x lo i hB hW start
    (white_wall_from_blocks (W := 18) (Nat.le_refl 18) letters len blackLen hpos hgap _ hinit code)
    (copies_tail 0 9 (fun t => by simp)
      (periodic_blocks_copies hP hper len
        (fun z => by have := hpos z; have := hgap z; omega) _ _ code))

/-- The union of the six non-trivial visible-wall classes formalized in the catalog: `Nine`,
`Sparse`, `Seven`, `Ten`, `Wall W` (`16 ≤ W`), and `Stripe k` (`1 ≤ k`). -/
def VisibleWall (c : Nat → Bool) : Prop :=
  Rule30NineBlackWall.Nine c ∨
  Rule30SparsePulseWall.Sparse c ∨
  Rule30SevenBlackWall.Seven c ∨
  Rule30WhiteTenWall.Ten c ∨
  (∃ W, 16 ≤ W ∧ Rule30WhiteEighteenWall.Wall W c) ∨
  (∃ k, 1 ≤ k ∧ Rule30StripeWall.Stripe k c)

private theorem visible_wall_no_copies (x : Int → Bool) (lo i : Int) (hB : x lo = true)
    (hW : ∀ p < lo, x p = false) (start : Nat)
    (h : VisibleWall (fun t => evol x (start + t) i)) :
    ¬ Copies (fun t => evol x (start + t) i) := by
  rcases h with h9 | hSp | h7 | h10 | ⟨W, hW16, hWall⟩ | ⟨k, hk, hSt⟩
  · exact nine_black_no_copies x lo i hB hW start h9
  · exact sparse_no_copies x lo i hB hW start hSp
  · exact seven_black_no_copies x lo i hB hW start h7
  · exact white_ten_no_copies x lo i hB hW start h10
  · exact white_wall_no_copies hW16 x lo i hB hW start hWall
  · exact stripe_wall_no_copies hk x lo i hB hW start hSt

private theorem seed_left_white : ∀ p < (0 : Int), seed p = false := fun p hp => by
  simp only [seed, decide_eq_false_iff_not]
  omega

/-- Single-cell specialization: if any column `i` of the single-cell Rule 30 pattern (`cell · i`,
equivalently `evol seed · i`) enters any of the six visible-wall classes from any onset `start`,
its temporal factor count eventually exceeds `n + K` for every `K`. -/
theorem seed_visible_wall_factor_excess (i : Int) (start : Nat)
    (h : VisibleWall (fun t => cell (start + t) i)) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (fun t => cell (start + t) i) n := by
  have heq : (fun t => evol seed (start + t) i) = (fun t => cell (start + t) i) :=
    funext fun t => evol_seed (start + t) i
  rw [← heq] at h ⊢
  exact complexity_excess _ (visible_wall_no_copies seed 0 i rfl seed_left_white start h)

/-- Single-cell specialization: if any column `i` of the single-cell Rule 30 pattern enters any
of the six visible-wall classes from any onset `start`, that column is not eventually periodic. -/
theorem seed_visible_wall_not_eventuallyPeriodic (i : Int) (start : Nat)
    (h : VisibleWall (fun t => cell (start + t) i)) :
    ¬ EventuallyPeriodic (fun t => cell t i) := by
  have heq : (fun t => evol seed (start + t) i) = (fun t => cell (start + t) i) :=
    funext fun t => evol_seed (start + t) i
  have heq0 : (fun t => evol seed t i) = (fun t => cell t i) :=
    funext fun t => evol_seed t i
  rw [← heq] at h
  rw [← heq0]
  exact fun hper =>
    not_eventuallyPeriodic_of_no_copies
      (visible_wall_no_copies seed 0 i rfl seed_left_white start h)
      (eventuallyPeriodic_shift start hper)

/-- Center-column specialization: if `Rule30Prize.center` enters any of the six visible-wall
classes from any onset `start`, then `Rule30Prize.Problem1` (`¬ EventuallyPeriodic center`)
holds. -/
theorem center_visible_wall_not_eventuallyPeriodic (start : Nat)
    (h : VisibleWall (fun t => center (start + t))) :
    Problem1 :=
  seed_visible_wall_not_eventuallyPeriodic 0 start h

end Rule30VisibleWallConsequences
end Ruliology.CellularAutomata
