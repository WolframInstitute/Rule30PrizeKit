module

public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-!
# Rule 30: a periodic column has only short black runs

Let column `i` of a configuration with a leftmost black cell have period `P` from time `T` on, with at most
`R` color changes per period.

* `black_run_le`: every black run after `T` has at most `17 * 11^R` cells.
* `period_le_of_longest_black`: if a longest run is black, then `10P + 17 ≤ 17 * 11^R`.

Choose a length `θ` and call a run short if it has fewer cells. Let the short runs have `n` cells per period
in all. If `θ ≥ 10n + 18` and some black run is not short, that run makes stripes on its right
(`Rule30FiniteBlackRuns.black_shield`), the long runs keep them, and the short ones cannot destroy them all,
so the right neighbor repeats, against masked Jen. Hence each run length multiplies `10n + 17` by at most 11.
For the period itself without the condition on the longest run see `Rule30ColumnPeriods`.

Contributed by Mateus Felipe da Silveira Vieira with Claude (Anthropic) as Rule 30 Prize submission R30-20261227-f17e26.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30BlackRunLimit

open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-! ### Beside a white run -/

/-- After `9h` black ticks the cell at distance `d ≤ 2h` to the right is black exactly for even
`d` (`black_shield`). -/
theorem stripes {x : Int → Bool} {i : Int} {h t : Nat}
    (hb : ∀ s, s < 9 * h → evol x (t + s) i = true) {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 2 * h) :
    evol x (t + 9 * h) (i + (d : Int)) = decide (d % 2 = 0) := by
  have hst := Rule30FiniteBlackRuns.black_shield x i h t hb
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd
  · have := (hst (d / 2) (by omega) (by omega)).2
    rw [show i + 2 * ((d / 2 : Nat) : Int) = i + (d : Int) by omega] at this
    rw [this, hd]; rfl
  · have := (hst ((d + 1) / 2) (by omega) (by omega)).1
    rw [show i + 2 * (((d + 1) / 2 : Nat) : Int) - 1 = i + (d : Int) by omega] at this
    rw [this, hd]; rfl

/-- Beside a column that is white for `W` ticks, a neighbor that stays white for `W` ticks has `W`
white cells to its right at the start. -/
theorem triangle {x : Int → Bool} {i : Int} {t W : Nat}
    (h0 : ∀ s, s < W → evol x (t + s) i = false)
    (h1 : ∀ s, s < W → evol x (t + s) (i + 1) = false) :
    ∀ p s, p + s < W → evol x (t + s) (i + (p : Int)) = false ∧
      evol x (t + s) (i + ((p + 1 : Nat) : Int)) = false := by
  intro p
  induction p with
  | zero => intro s hs; exact ⟨by simpa using h0 s (by omega), by simpa using h1 s (by omega)⟩
  | succ p ih =>
    intro s hs
    have a1 := ih s (by omega)
    have a2 := ih (s + 1) (by omega)
    refine ⟨a1.2, ?_⟩
    have h : rule (evol x (t + s) (i + ((p + 1 : Nat) : Int) - 1))
        (evol x (t + s) (i + ((p + 1 : Nat) : Int)))
        (evol x (t + s) (i + ((p + 1 : Nat) : Int) + 1)) = false := a2.2
    rw [show i + ((p + 1 : Nat) : Int) - 1 = i + (p : Int) by omega, a1.1, a1.2,
      show i + ((p + 1 : Nat) : Int) + 1 = i + ((p + 1 + 1 : Nat) : Int) by omega] at h
    unfold rule at h
    simpa using h

/-- The cells `1, …, m` right of the column `i` are in stripes, black first. -/
def Stripes (x : Int → Bool) (i : Int) (t m : Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ m → evol x t (i + (d : Int)) = decide (d % 2 = 1)

/-- A black neighbor of a white column stays black. -/
theorem stay {x : Int → Bool} {i : Int} {t : Nat} (h1 : evol x t (i + 1) = true) : ∀ s,
    (∀ r, r < s → evol x (t + r) i = false) → evol x (t + s) (i + 1) = true
  | 0, _ => h1
  | s + 1, h => by
    have ih := stay h1 s fun r hr => h r (by omega)
    show rule (evol x (t + s) (i + 1 - 1)) (evol x (t + s) (i + 1))
      (evol x (t + s) (i + 1 + 1)) = true
    rw [show i + 1 - 1 = i by omega, ih, h s (by omega)]; rfl

/-- **A lock or a triangle.** After a white run of length `q ≥ W + 9h` the cells `1, …, 2h + 1` are
in stripes, or the cells `1, …, W` were white at its start. -/
theorem lock_or_white {x : Int → Bool} {i : Int} {t q W h : Nat} (hq : W + 9 * h ≤ q)
    (h0 : ∀ s, s < q → evol x (t + s) i = false) :
    Stripes x i (t + q) (2 * h + 1) ∨
      ∀ p : Nat, p < W → evol x t (i + ((p + 1 : Nat) : Int)) = false := by
  by_cases hall : ∀ s, s < W → evol x (t + s) (i + 1) = false
  · refine Or.inr fun p hp => ?_
    have := (triangle (fun s hs => h0 s (by omega)) hall p 0 (by omega)).2
    simpa using this
  · refine Or.inl ?_
    obtain ⟨s, hs, hb⟩ : ∃ s, s < W ∧ evol x (t + s) (i + 1) = true := by
      refine Classical.byContradiction fun hne => hall fun s hs => ?_
      cases hb : evol x (t + s) (i + 1)
      · rfl
      · exact absurd ⟨s, hs, hb⟩ hne
    have hblack : ∀ r, s ≤ r → r ≤ q → evol x (t + r) (i + 1) = true := fun r h1 h2 => by
      have := stay hb (r - s) fun r' hr' => by
        rw [show t + s + r' = t + (s + r') by omega]; exact h0 _ (by omega)
      rwa [show t + s + (r - s) = t + r by omega] at this
    intro d h1 h2
    rcases Nat.lt_or_ge 1 d with h3 | h3
    · have := stripes (x := x) (i := i + 1) (h := h) (t := t + (q - 9 * h)) (fun r hr => by
        rw [show t + (q - 9 * h) + r = t + (q - 9 * h + r) by omega]
        exact hblack _ (by omega) (by omega)) (d := d - 1) (by omega) (by omega)
      rw [show t + (q - 9 * h) + 9 * h = t + q by omega,
        show i + 1 + ((d - 1 : Nat) : Int) = i + (d : Int) by omega] at this
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one d with h4 | h4
      · rw [h4, show (d - 1) % 2 = 1 by omega]; rfl
      · rw [h4, show (d - 1) % 2 = 0 by omega]; rfl
    · obtain rfl : d = 1 := by omega
      exact hblack q (by omega) (Nat.le_refl q)

/-! ### Stripes of either parity -/

/-- The cells `1, …, m` right of column `i` are in stripes: the cells `d` with `d % 2 = p` are black. -/
def Str (x : Int → Bool) (i : Int) (t m p : Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ m → evol x t (i + (d : Int)) = decide (d % 2 = p)

theorem Str.keep {x : Int → Bool} {i : Int} {t m p : Nat} (hp : p < 2) (h : Str x i t m p) :
    ∀ s (d : Nat), s < d → d + s ≤ m → evol x (t + s) (i + (d : Int)) = decide (d % 2 = p)
  | 0, d, h1, h2 => h d (by omega) (by omega)
  | s + 1, d, h1, h2 => by
    have a := h.keep hp s (d - 1) (by omega) (by omega)
    have b := h.keep hp s d (by omega) (by omega)
    have c := h.keep hp s (d + 1) (by omega) (by omega)
    show rule (evol x (t + s) (i + (d : Int) - 1)) (evol x (t + s) (i + (d : Int)))
      (evol x (t + s) (i + (d : Int) + 1)) = _
    rw [show i + (d : Int) - 1 = i + ((d - 1 : Nat) : Int) by omega,
      show i + (d : Int) + 1 = i + ((d + 1 : Nat) : Int) by omega, a, b, c]
    unfold rule
    by_cases h4 : d % 2 = p
    · rw [decide_eq_true h4, decide_eq_false (show ¬ (d - 1) % 2 = p by omega)]; rfl
    · rw [decide_eq_false h4, decide_eq_true (show (d - 1) % 2 = p by omega),
        decide_eq_true (show (d + 1) % 2 = p by omega)]; rfl

/-- A distance of the given parity just beyond a block. -/
theorem pick (n : Nat) {p : Nat} (hp : p < 2) : ∃ d, n < d ∧ d ≤ n + 2 ∧ d % 2 = p := by
  by_cases h : (n + 1) % 2 = p
  · exact ⟨n + 1, by omega, by omega, h⟩
  · exact ⟨n + 2, by omega, by omega, by omega⟩

/-- Stripes pass a block and a white run. -/
theorem Str.white {x : Int → Bool} {i : Int} {t n l q p : Nat} (hp : p < 2)
    (h : Str x i t (2 * n + 3) p) (hl : l ≤ n) (hq : 10 * n + 18 ≤ q)
    (h0 : ∀ s, s < q → evol x (t + l + s) i = false) : Str x i (t + l + q) (2 * n + 3) 1 := by
  rcases lock_or_white (W := n + 2) (h := n + 1) (by omega) h0 with h1 | h1
  · rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h1
  · exfalso
    obtain ⟨d, hd1, hd2, hd3⟩ := pick n hp
    have a := h.keep hp l d (by omega) (by omega)
    have b := h1 (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, a, hd3] at b
    simp at b

/-- A black run makes stripes. -/
theorem Str.black {x : Int → Bool} {i : Int} {t n q : Nat} (hq : 10 * n + 18 ≤ q)
    (h0 : ∀ s, s < q → evol x (t + s) i = true) : Str x i (t + q) (2 * n + 3) 0 := by
  intro d h1 h2
  have := stripes (x := x) (i := i) (h := n + 2) (t := t + (q - 9 * (n + 2))) (fun s hs => by
    rw [Nat.add_assoc]; exact h0 _ (by omega)) (d := d) h1 (by omega)
  rwa [show t + (q - 9 * (n + 2)) + 9 * (n + 2) = t + q by omega] at this

/-- **The masked neighbor is a function of the column**, between two times with the same stripes,
over a block and a run of either color. -/
theorem same_or {x : Int → Bool} {i : Int} {t t' n l q p : Nat} {b : Bool} (hp : p < 2)
    (h : Str x i t (2 * n + 3) p) (h' : Str x i t' (2 * n + 3) p) (hl : l ≤ n)
    (hc : ∀ s, s < l + q → evol x (t + s) i = evol x (t' + s) i)
    (h0 : ∀ s, s < q → evol x (t + l + s) i = b) :
    ∀ s, s < l + q → (evol x (t + s) i || evol x (t + s) (i + 1)) =
      (evol x (t' + s) i || evol x (t' + s) (i + 1)) := by
  have cone : ∀ s, s ≤ l + q → ∀ d : Nat, 1 ≤ d → d + s ≤ 2 * n + 3 →
      evol x (t + s) (i + (d : Int)) = evol x (t' + s) (i + (d : Int)) := by
    intro s
    induction s with
    | zero => intro _ d h1 h2; exact (h d h1 (by omega)).trans (h' d h1 (by omega)).symm
    | succ s ih =>
      intro hs d h1 h2
      have a : evol x (t + s) (i + ((d - 1 : Nat) : Int)) =
          evol x (t' + s) (i + ((d - 1 : Nat) : Int)) := by
        rcases Nat.lt_or_ge 1 d with h3 | h3
        · exact ih (by omega) (d - 1) (by omega) (by omega)
        · rw [show d - 1 = 0 by omega]; simpa using hc s (by omega)
      have b := ih (by omega) d h1 (by omega)
      have c := ih (by omega) (d + 1) (by omega) (by omega)
      show rule (evol x (t + s) (i + (d : Int) - 1)) (evol x (t + s) (i + (d : Int)))
          (evol x (t + s) (i + (d : Int) + 1)) =
        rule (evol x (t' + s) (i + (d : Int) - 1)) (evol x (t' + s) (i + (d : Int)))
          (evol x (t' + s) (i + (d : Int) + 1))
      rw [show i + (d : Int) - 1 = i + ((d - 1 : Nat) : Int) by omega,
        show i + (d : Int) + 1 = i + ((d + 1 : Nat) : Int) by omega, a, b, c]
  intro s hs
  by_cases h3 : s ≤ 2 * n + 2
  · have := cone s (by omega) 1 (by omega) (by omega)
    rw [hc s hs, show i + 1 = i + ((1 : Nat) : Int) from rfl, this]
  have hs' : evol x (t + s) i = b := by
    have := h0 (s - l) (by omega)
    rwa [show t + l + (s - l) = t + s by omega] at this
  cases b with
  | true => rw [← hc s hs, hs']; rfl
  | false =>
    have late : ∀ T : Nat, Str x i T (2 * n + 3) p →
        (∀ s, s < q → evol x (T + l + s) i = false) → evol x (T + s) (i + 1) = true := by
      intro T hT hw
      obtain ⟨r, hr, hb⟩ : ∃ r, r ≤ n + 1 ∧ evol x (T + l + r) (i + 1) = true := by
        refine Classical.byContradiction fun hne => ?_
        have hall : ∀ r, r < n + 2 → evol x (T + l + r) (i + 1) = false := fun r hr => by
          cases hb : evol x (T + l + r) (i + 1)
          · rfl
          · exact absurd ⟨r, by omega, hb⟩ hne
        obtain ⟨d, hd1, hd2, hd3⟩ := pick n hp
        have a := hT.keep hp l d (by omega) (by omega)
        have b := (triangle (W := n + 2) (fun r hr => hw r (by omega)) hall (d - 1) 0 (by omega)).2
        rw [show d - 1 + 1 = d by omega, Nat.add_zero, a, hd3] at b
        simp at b
      have := stay hb (s - (l + r)) fun r' hr' => by
        rw [show T + l + r + r' = T + l + (r + r') by omega]; exact hw _ (by omega)
      rwa [show T + l + r + (s - (l + r)) = T + s by omega] at this
    rw [late t h h0, late t' h' fun r hr => by
      have := hc (l + r) (by omega)
      rw [Nat.add_assoc, ← this, ← Nat.add_assoc]; exact h0 r hr]
    simp

/-! ### Long runs of either color -/

/-- `c` is made of blocks. Block `k` begins at time `T k`, has `l k ≤ n` free cells and then a run
of `q k ≥ 10n + 18` cells of one color, black or white. -/
structure Runs (c : Nat → Bool) (n : Nat) (T l q : Nat → Nat) : Prop where
  next : ∀ k, T (k + 1) = T k + l k + q k
  len : ∀ k, l k ≤ n
  gap : ∀ k, 10 * n + 18 ≤ q k
  const : ∀ k s, s < q k → c (T k + l k + s) = c (T k + l k)

/-- The black parity after a run. -/
def par (b : Bool) : Nat := if b then 0 else 1

theorem par_lt (b : Bool) : par b < 2 := by cases b <;> decide

theorem lock_step {c : Nat → Bool} {n : Nat} {T l q : Nat → Nat} (hR : Runs c n T l q)
    {x : Int → Bool} {i : Int} {T0 : Nat} (hc : ∀ s, evol x (T0 + s) i = c s) {k : Nat}
    (h : c (T k + l k) = true ∨ ∃ p, p < 2 ∧ Str x i (T0 + T k) (2 * n + 3) p) :
    Str x i (T0 + T (k + 1)) (2 * n + 3) (par (c (T k + l k))) := by
  have hw : ∀ s, s < q k → evol x (T0 + T k + l k + s) i = c (T k + l k) := fun s hs => by
    rw [show T0 + T k + l k + s = T0 + (T k + l k + s) by omega, hc]; exact hR.const k s hs
  rw [show T0 + T (k + 1) = T0 + T k + l k + q k by have := hR.next k; omega]
  cases hb : c (T k + l k) with
  | true => exact Str.black (hR.gap k) fun s hs => (hw s hs).trans hb
  | false =>
    rcases h with h | ⟨p, hp, h⟩
    · rw [hb] at h; exact absurd h (by decide)
    · exact h.white hp (hR.len k) (hR.gap k) fun s hs => (hw s hs).trans hb

theorem lock_all {c : Nat → Bool} {n : Nat} {T l q : Nat → Nat} (hR : Runs c n T l q)
    {x : Int → Bool} {i : Int} {T0 : Nat} (hc : ∀ s, evol x (T0 + s) i = c s) {k : Nat}
    (h : c (T k + l k) = true ∨ ∃ p, p < 2 ∧ Str x i (T0 + T k) (2 * n + 3) p) :
    ∀ j, Str x i (T0 + T (k + j + 1)) (2 * n + 3) (par (c (T (k + j) + l (k + j)))) := by
  intro j
  induction j with
  | zero => exact lock_step hR hc h
  | succ j ih => exact lock_step hR hc (Or.inr ⟨_, par_lt _, ih⟩)

/-- Every time after `T 0` lies in a block. -/
theorem Runs.find {c : Nat → Bool} {n : Nat} {T l q : Nat → Nat} (hR : Runs c n T l q) (K : Nat) :
    ∀ m, ∃ j s, T K + m = T (K + j) + s ∧ s < l (K + j) + q (K + j) := by
  intro m
  induction m with
  | zero => exact ⟨0, 0, rfl, by have := hR.gap (K + 0); omega⟩
  | succ m ih =>
    obtain ⟨j, s, e, hs⟩ := ih
    by_cases h : s + 1 < l (K + j) + q (K + j)
    · exact ⟨j, s + 1, by omega, h⟩
    · have e2 := hR.next (K + j)
      exact ⟨j + 1, 0, by rw [show K + (j + 1) = K + j + 1 by omega]; omega,
        by have := hR.gap (K + (j + 1)); omega⟩

/-- A periodic column that locks beside every start time is impossible. The blocks need not repeat
with the period. -/
theorem excluded_of_lock {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    {n : Nat} {T l q : Nat → Nat} (hR : Runs c n T l q) {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (start : ∀ T0, (∀ s, evol x (T0 + s) i = c s) → ∃ k, c (T k + l k) = true ∨
      ∃ p, p < 2 ∧ Str x i (T0 + T k) (2 * n + 3) p) (T0 : Nat) :
    ¬ ∀ s, evol x (T0 + s) i = c s := by
  intro hc
  have hc' : ∀ s, evol x (T0 + P + s) i = c s := fun s => by
    rw [show T0 + P + s = T0 + (s + P) by omega, hc, hper]
  obtain ⟨k, hk⟩ := start T0 hc
  obtain ⟨k', hk'⟩ := start (T0 + P) hc'
  have h1 := lock_all hR hc hk
  have h2 := lock_all hR hc' hk'
  have hor : ∀ m, (evol x (T0 + (T (k + k' + 1) + m) + P) i ||
      evol x (T0 + (T (k + k' + 1) + m) + P) (i + 1)) =
      (evol x (T0 + (T (k + k' + 1) + m)) i || evol x (T0 + (T (k + k' + 1) + m)) (i + 1)) := by
    intro m
    obtain ⟨j, s, e, hs⟩ := hR.find (k + k' + 1) m
    have a := h1 (k' + j)
    have b := h2 (k + j)
    rw [show k + (k' + j) = k + k' + j by omega] at a
    rw [show k' + (k + j) = k + k' + j by omega] at b
    rw [show k + k' + 1 + j = k + k' + j + 1 by omega] at e hs
    have := same_or (par_lt _) a b (hR.len (k + k' + j + 1)) (q := q (k + k' + j + 1))
      (b := c (T (k + k' + j + 1) + l (k + k' + j + 1))) (fun s _ => by
        rw [Nat.add_assoc T0, hc, Nat.add_assoc (T0 + P), hc']) (fun s hs => by
        rw [Nat.add_assoc, Nat.add_assoc, hc, ← Nat.add_assoc]; exact hR.const _ s hs) s hs
    rw [e, show T0 + (T (k + k' + j + 1) + s) + P = T0 + P + T (k + k' + j + 1) + s by omega,
      ← this, Nat.add_assoc]
  refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero i
    ⟨T0, P, hP, fun t ht => ?_⟩ ⟨T0 + T (k + k' + 1), P, hP, fun t ht => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, t = T0 + m := ⟨t - T0, by omega⟩
    show evol x (T0 + m + P) i = evol x (T0 + m) i
    rw [Nat.add_assoc, hc, hc, hper]
  · obtain ⟨m, rfl⟩ : ∃ m, t = T0 + (T (k + k' + 1) + m) := ⟨t - T0 - T (k + k' + 1), by omega⟩
    exact hor m

/-- **Long runs of either color, one of them black.** For every `n`: a periodic `c` made of blocks of
at most `n` free cells, each followed by a run of at least `10n + 18` cells of either color, at least
one of them black, is read by no column of a configuration with a leftmost black cell. -/
theorem mixed_runs_excluded {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    {n : Nat} {T l q : Nat → Nat} (hR : Runs c n T l q) (hb : ∃ k, c (T k + l k) = true)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (T0 : Nat) : ¬ ∀ s, evol x (T0 + s) i = c s :=
  excluded_of_lock hP hper hR hlo hzero i (fun _ _ => hb.imp fun _ h => Or.inl h) T0

/-! ### Few color changes -/

/-- `c` changes its color after time `t`. -/
def Chg (c : Nat → Bool) (t : Nat) : Prop := c t ≠ c (t + 1)

/-- The number of color changes in one period, the seam included. -/
def changes (c : Nat → Bool) (P : Nat) : Nat :=
  ((List.range P).filter fun t => c t != c (t + 1)).length

theorem length_ge {L : List Nat} {N : Nat} (f : Nat → Nat) (h : ∀ j, j < N → f j ∈ L)
    (inj : ∀ i j, i < N → j < N → f i = f j → i = j) : N ≤ L.length := by
  refine Rule30LeftUnbounded.pigeonhole L.length N (fun j => L.idxOf (f j))
    (fun j hj => List.idxOf_lt_length_of_mem (h j hj)) fun i j hi hj e => inj i j hi hj ?_
  have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem (h i hi))
  have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem (h j hj))
  have e : L.idxOf (f i) = L.idxOf (f j) := e
  rw [← a, ← b]
  simp only [e]

/-- After every time a column that is not constant changes its color. -/
theorem next_change {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    (h1 : ∃ t, c t = true) (h0 : ∃ t, c t = false) (t : Nat) :
    ∃ e, t ≤ e ∧ Chg c e ∧ ∀ s, t ≤ s → s ≤ e → c s = c t := by
  have far : ∀ b, ∃ u, t ≤ u ∧ c u = b := fun b => by
    obtain ⟨u, hu⟩ : ∃ u, c u = b := by cases b <;> assumption
    refine ⟨u + t * P, by have := Nat.le_mul_of_pos_right t hP; omega, ?_⟩
    have : ∀ k, c (u + k * P) = b := fun k => by
      induction k with
      | zero => simpa using hu
      | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    exact this t
  obtain ⟨u, hu, hcu⟩ := far (!c t)
  refine Classical.byContradiction fun hne => ?_
  have all : ∀ r, ∀ s, t ≤ s → s ≤ t + r → c s = c t := by
    intro r
    induction r with
    | zero => intro s a b; rw [show s = t by omega]
    | succ r ih =>
      intro s a b
      rcases Nat.lt_or_ge s (t + r + 1) with h | h
      · exact ih s a (by omega)
      · obtain rfl : s = t + r + 1 := by omega
        refine Classical.byContradiction fun h' => hne ⟨t + r, by omega, fun e => h' ?_, ih⟩
        rw [← e]; exact ih _ (by omega) (Nat.le_refl _)
  have := all (u - t) u hu (by omega)
  rw [hcu] at this
  revert this; cases c t <;> decide

/-! ### Black runs, one scale at a time -/

/-- Up to whole periods, cell `t` lies in a window of `θ` equal cells. -/
def Long (c : Nat → Bool) (P θ t : Nat) : Prop :=
  ∃ k a, a ≤ t + k * P ∧ t + k * P < a + θ ∧ ∀ s, s < θ → c (a + s) = c a

theorem Long.weaken {c : Nat → Bool} {P θ t : Nat} (h0 : 0 < θ) (h : Long c P (θ + 1) t) :
    Long c P θ t := by
  obtain ⟨k, a, h1, h2, h3⟩ := h
  rcases Nat.lt_or_ge (t + k * P) (a + θ) with h | h
  · exact ⟨k, a, h1, h, fun s hs => h3 s (by omega)⟩
  · refine ⟨k, a + 1, by omega, by omega, fun s hs => ?_⟩
    rw [show a + 1 + s = a + (1 + s) by omega, h3 _ (by omega), h3 1 (by omega)]

theorem Long.move {c : Nat → Bool} {P θ t u z : Nat} (e : u = t + z * P) (h : Long c P θ u) :
    Long c P θ t := by
  obtain ⟨k, a, h1, h2, h3⟩ := h
  exact ⟨z + k, a, by rw [Nat.add_mul]; omega, by rw [Nat.add_mul]; omega, h3⟩

theorem Long.lift {c : Nat → Bool} {P θ t u z : Nat} (hper : ∀ t, c (t + P) = c t)
    (e : u = t + z * P) (h : Long c P θ t) : Long c P θ u := by
  have hmul : ∀ k t, c (t + k * P) = c t := fun k t => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  obtain ⟨k, a, h1, h2, h3⟩ := h
  refine ⟨k, a + z * P, by omega, by omega, fun s hs => ?_⟩
  rw [show a + z * P + s = a + s + z * P by omega, hmul, hmul, h3 s hs]

open Classical in
/-- The number of cells of one period that satisfy `p`. -/
noncomputable def count (P : Nat) (p : Nat → Prop) : Nat :=
  ((List.range P).filter fun t => decide (p t)).length

open Classical in
theorem count_split (P : Nat) (p q : Nat → Prop) :
    count P p = count P (fun t => p t ∧ q t) + count P (fun t => p t ∧ ¬ q t) := by
  unfold count
  induction P with
  | zero => rfl
  | succ P ih =>
    simp only [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h1 : p P <;> by_cases h2 : q P <;> simp [h1, h2] <;> omega

open Classical in
theorem count_congr {P : Nat} {p q : Nat → Prop} (h : ∀ t, p t ↔ q t) : count P p = count P q := by
  rw [show p = q from funext fun t => propext (h t)]

open Classical in
/-- The cells in runs of length exactly `θ` are at most `θ` times the number of these runs. -/
theorem count_step {c : Nat → Bool} {P θ : Nat} (hP : 0 < P) (h0 : 0 < θ)
    (hper : ∀ t, c (t + P) = c t) :
    count P (fun t => ¬ Long c P (θ + 1) t ∧ Long c P θ t) ≤
      θ * count P (fun e => (Chg c e ∧ ¬ Long c P (θ + 1) e) ∧ Long c P θ e) := by
  have hmul : ∀ k t, c (t + k * P) = c t := fun k t => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  unfold count
  dsimp only
  generalize hC : (List.range P).filter (fun t => @decide (¬ Long c P (θ + 1) t ∧ Long c P θ t) (propDecidable _)) = C
  generalize hK : (List.range P).filter
    (fun e => @decide ((Chg c e ∧ ¬ Long c P (θ + 1) e) ∧ Long c P θ e) (propDecidable _)) = K
  have nd : C.Nodup := by rw [← hC]; exact List.Nodup.sublist List.filter_sublist List.nodup_range
  let M := K.flatMap fun e => (List.range θ).map fun o => (e + o * P - o) % P
  have hM : M.length = θ * K.length := by
    show (K.flatMap _).length = _
    clear hK
    induction K with
    | nil => simp
    | cons e K ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
        List.length_range, List.length_cons, ih, Nat.mul_succ]; omega
  rw [← hM]
  have sub : ∀ t, t ∈ C → t ∈ M := by
    intro t ht
    rw [← hC, List.mem_filter, List.mem_range] at ht
    obtain ⟨tP, ht⟩ := ht
    obtain ⟨hn, k, a, h1, h2, h3⟩ := @of_decide_eq_true _ (propDecidable _) ht
    have hch : c (a + θ) ≠ c a := fun e => hn ⟨k, a, h1, by omega, fun s hs => by
      rcases Nat.lt_or_ge s θ with h | h
      · exact h3 s h
      · rw [show s = θ by omega]; exact e⟩
    -- the last cell of the window
    have hd := Nat.mod_add_div (a + θ - 1) P
    rw [Nat.mul_comm] at hd
    have he := Nat.mod_lt (a + θ - 1) hP
    generalize (a + θ - 1) % P = e at hd he
    generalize (a + θ - 1) / P = z at hd
    have che : Chg c e := by
      show c e ≠ c (e + 1)
      rw [← hmul z e, ← hmul z (e + 1), show e + z * P = a + (θ - 1) by omega,
        show e + 1 + z * P = a + θ by omega, h3 _ (by omega)]
      exact fun h => hch h.symm
    obtain ⟨o, ho⟩ : ∃ o, o + (t + k * P) = e + z * P := ⟨e + z * P - (t + k * P), by omega⟩
    have oP : o ≤ o * P := Nat.le_mul_of_pos_right _ hP
    -- cells `e + j * P - o` are copies of `t`
    have copy : ∀ j, o ≤ e + j * P → ∃ y, e + j * P - o = t + y * P := by
      intro j hj
      have r1 : (e + j * P - o + z * P) % P = (t + (k + j) * P) % P := by
        rw [Nat.add_mul, show e + j * P - o + z * P = t + (k * P + j * P) by omega]
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt tP] at r1
      have := Nat.mod_add_div (e + j * P - o) P
      rw [r1, Nat.mul_comm] at this
      exact ⟨_, this.symm⟩
    refine List.mem_flatMap.mpr ⟨e, ?_, List.mem_map.mpr ⟨o, List.mem_range.mpr (by omega), ?_⟩⟩
    · rw [← hK, List.mem_filter, List.mem_range]
      refine ⟨he, @decide_eq_true _ (propDecidable _)
        ⟨⟨che, fun hl => ?_⟩, z, a, by omega, by omega, h3⟩⟩
      obtain ⟨j, b, b1, b2, b3⟩ := hl
      have last : b + θ = e + j * P := by
        refine Classical.byContradiction fun hne => che ?_
        rw [← hmul j e, ← hmul j (e + 1), show e + j * P = b + (e + j * P - b) by omega,
          show e + 1 + j * P = b + (e + j * P - b + 1) by omega, b3 _ (by omega), b3 _ (by omega)]
      obtain ⟨y, hy⟩ := copy j (by omega)
      exact hn ⟨y, b, by omega, by omega, b3⟩
    · obtain ⟨y, hy⟩ := copy o (by omega)
      show (e + o * P - o) % P = t
      rw [hy, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt tP]
  refine length_ge (fun j => C.getD j 0) (fun j hj => ?_) fun i j hi hj h => ?_
  · show C.getD j 0 ∈ M
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact sub _ (List.getElem_mem hj)
  · have h : C.getD i 0 = C.getD j 0 := h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem hi] at h
    exact nd.getElem_inj.mp h

theorem bern (k : Nat) : 1 + 10 * k ≤ 11 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- If no scale up to `q` is clean, the cells in runs shorter than `q` are few. -/
theorem no_clean {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t) {q : Nat}
    (dirty : ∀ θ, 0 < θ → θ ≤ q → θ ≤ 10 * count P (fun t => ¬ Long c P θ t) + 17) :
    ∀ θ, θ ≤ q → 10 * count P (fun t => ¬ Long c P (θ + 1) t) + 17 ≤
      17 * 11 ^ count P (fun e => Chg c e ∧ ¬ Long c P (θ + 1) e) := by
  intro θ
  induction θ with
  | zero =>
    intro _
    have z : count P (fun t => ¬ Long c P (0 + 1) t) = 0 := by
      unfold count
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro t _
      simp only [decide_eq_true_iff, Classical.not_not]
      exact ⟨0, t, by omega, by omega, fun s hs => by rw [show s = 0 by omega]; rfl⟩
    rw [z]
    have := Nat.pow_pos (n := count P (fun e => Chg c e ∧ ¬ Long c P (0 + 1) e)) (show 0 < 11 by decide)
    omega
  | succ θ ih =>
    intro hq
    have ih := ih (by omega)
    have hd := dirty (θ + 1) (by omega) hq
    have st := count_step (c := c) (θ := θ + 1) hP (by omega) hper
    have w : ∀ t, ¬ Long c P (θ + 1) t → ¬ Long c P (θ + 1 + 1) t := fun t h h' =>
      h (h'.weaken (by omega))
    rw [count_split P (fun t => ¬ Long c P (θ + 1 + 1) t) (fun t => Long c P (θ + 1) t),
      count_split P (fun e => Chg c e ∧ ¬ Long c P (θ + 1 + 1) e) (fun t => Long c P (θ + 1) t),
      count_congr (P := P) (p := fun t => ¬ Long c P (θ + 1 + 1) t ∧ ¬ Long c P (θ + 1) t)
        (q := fun t => ¬ Long c P (θ + 1) t) (fun t => ⟨fun h => h.2, fun h => ⟨w t h, h⟩⟩),
      count_congr (P := P)
        (p := fun t => (Chg c t ∧ ¬ Long c P (θ + 1 + 1) t) ∧ ¬ Long c P (θ + 1) t)
        (q := fun t => Chg c t ∧ ¬ Long c P (θ + 1) t)
        (fun t => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, w t h.2⟩, h.2⟩⟩)]
    generalize count P (fun t => ¬ Long c P (θ + 1 + 1) t ∧ Long c P (θ + 1) t) = A at *
    generalize count P (fun e => (Chg c e ∧ ¬ Long c P (θ + 1 + 1) e) ∧ Long c P (θ + 1) e) = k at *
    generalize count P (fun t => ¬ Long c P (θ + 1) t) = B at *
    generalize count P (fun t => Chg c t ∧ ¬ Long c P (θ + 1) t) = m at *
    have h1 : (θ + 1) * k ≤ (17 * 11 ^ m) * k := Nat.mul_le_mul_right k (by omega)
    have h2 : (17 * 11 ^ m) * (1 + 10 * k) ≤ (17 * 11 ^ m) * 11 ^ k := Nat.mul_le_mul_left _ (bern k)
    have h3 : (17 * 11 ^ m) * (1 + 10 * k) = 17 * 11 ^ m + 10 * ((17 * 11 ^ m) * k) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [Nat.pow_add, Nat.mul_comm (11 ^ k), ← Nat.mul_assoc]
    omega

/-- **A clean scale is impossible.** If the runs shorter than `θ` have `n` cells in one period and
`10n + 18 ≤ θ`, no black run has length `θ` or more. -/
theorem clean_excluded {c : Nat → Bool} {P θ : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    (h0 : ∃ t, c t = false) (hθ : 10 * count P (fun t => ¬ Long c P θ t) + 18 ≤ θ)
    {z : Nat} (hz : ∀ s, s < θ → c (z + s) = true) {x : Int → Bool}
    {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (T0 : Nat) :
    ¬ ∀ s, evol x (T0 + s) i = c s := by
  have hmul : ∀ k t, c (t + k * P) = c t := fun k t => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hz0 : c z = true := by simpa using hz 0 (by omega)
  have lz : Long c P θ z := ⟨0, z, by omega, by omega, fun s hs => by rw [hz s hs, hz0]⟩
  let nx : Nat → Nat := fun t => Classical.choose (next_change hP hper ⟨z, hz0⟩ h0 t)
  have hnx : ∀ t, t ≤ nx t ∧ Chg c (nx t) ∧ ∀ s, t ≤ s → s ≤ nx t → c s = c t := fun t =>
    Classical.choose_spec (next_change hP hper ⟨z, hz0⟩ h0 t)
  generalize hn : count P (fun t => ¬ Long c P θ t) = n at hθ
  -- a long cell comes soon
  have soon : ∀ t, ∃ l, l ≤ n ∧ Long c P θ (t + l) := by
    intro t
    refine Classical.byContradiction fun hne => ?_
    have all : ∀ l, l < n + 1 → ¬ Long c P θ (t + l) := fun l hl h => hne ⟨l, by omega, h⟩
    have nP : n < P := by
      refine Nat.lt_of_not_le fun hle => ?_
      -- a copy of `z` among the cells
      have e1 := Nat.mod_add_div (z + t * P - t) P
      have l1 := Nat.mod_lt (z + t * P - t) hP
      have t1 : t ≤ t * P := Nat.le_mul_of_pos_right t hP
      generalize (z + t * P - t) % P = l at e1 l1
      generalize (z + t * P - t) / P = y at e1
      rw [Nat.mul_comm] at e1
      exact all l (by omega) ((lz.lift hper (z := t) rfl).move (z := y) (by omega))
    have := length_ge (L := (List.range P).filter
        (fun t => @decide (¬ Long c P θ t) (Classical.propDecidable _))) (N := n + 1)
      (fun l => (t + l) % P) (fun l hl => ?_) fun a b ha hb h => ?_
    · have h2 : ((List.range P).filter
        (fun t => @decide (¬ Long c P θ t) (Classical.propDecidable _))).length = n := hn
      omega
    · refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hP), ?_⟩
      refine @decide_eq_true _ (Classical.propDecidable _) fun h => all l hl ?_
      exact h.lift hper (z := (t + l) / P) (by
        have := Nat.mod_add_div (t + l) P; rw [Nat.mul_comm] at this; omega)
    · have h : (t + a) % P = (t + b) % P := h
      have ea := Nat.mod_add_div (t + a) P
      have eb := Nat.mod_add_div (t + b) P
      rcases Nat.lt_trichotomy a b with h' | h' | h'
      · have h5 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
        have := Nat.mod_eq_of_lt (show t + b - (t + a) < P by omega)
        omega
      · exact h'
      · have h5 := Nat.sub_mod_eq_zero_of_mod_eq h
        have := Nat.mod_eq_of_lt (show t + a - (t + b) < P by omega)
        omega
  -- the first long cell
  have first : ∀ t, ∃ l, l ≤ n ∧ Long c P θ (t + l) ∧ ∀ r, r < l → ¬ Long c P θ (t + r) := by
    intro t
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨l, hl, hl'⟩ := soon t
    have : ∀ r, r ≤ l → ¬ Long c P θ (t + r) := by
      intro r
      induction r using Nat.strongRecOn with
      | _ r ih => exact fun hr h => hne ⟨r, by omega, h, fun s hs => ih s hs (by omega)⟩
    exact this l (Nat.le_refl _) hl'
  let ln : Nat → Nat := fun t => Classical.choose (first t)
  have hln : ∀ t, ln t ≤ n ∧ Long c P θ (t + ln t) ∧ ∀ r, r < ln t → ¬ Long c P θ (t + r) :=
    fun t => Classical.choose_spec (first t)
  let U : Nat → Nat := fun k => Nat.rec (nx 0) (fun _ e => nx (e + 1 + ln (e + 1))) k
  have hUs : ∀ k, U (k + 1) = nx (U k + 1 + ln (U k + 1)) := fun _ => rfl
  have hU : ∀ k, Chg c (U k) := fun k => by cases k <;> exact (hnx _).2.1
  have hR : Runs c n (fun k => U k + 1) (fun k => ln (U k + 1))
      (fun k => nx (U k + 1 + ln (U k + 1)) + 1 - (U k + 1 + ln (U k + 1))) := by
    refine ⟨fun k => ?_, fun k => (hln _).1, fun k => ?_, fun k s hs => ?_⟩
    · have := (hnx (U k + 1 + ln (U k + 1))).1
      show U (k + 1) + 1 = _
      rw [hUs]; omega
    · show 10 * n + 18 ≤ _
      obtain ⟨_, ⟨j, a, a1, a2, a3⟩, h3⟩ := hln (U k + 1)
      obtain ⟨b1, b2, b3⟩ := hnx (U k + 1 + ln (U k + 1))
      have ch := hU k
      generalize ln (U k + 1) = l at *
      generalize nx (U k + 1 + l) = e at *
      generalize U k = u at *
      -- the window starts at the first long cell
      have st : a = u + 1 + l + j * P := by
        refine Classical.byContradiction fun hne => ?_
        rcases Nat.eq_zero_or_pos l with hl | hl
        · refine ch ?_
          rw [← hmul j u, ← hmul j (u + 1), show u + j * P = a + (u + j * P - a) by omega,
            show u + 1 + j * P = a + (u + j * P - a + 1) by omega, a3 _ (by omega),
            a3 _ (by omega)]
        · exact h3 (l - 1) (by omega) ⟨j, a, by omega, by omega, a3⟩
      have : θ ≤ e + 1 - (u + 1 + l) := by
        refine Nat.le_of_not_lt fun hlt => b2 ?_
        rw [← hmul j e, ← hmul j (e + 1), show e + j * P = a + (e + j * P - a) by omega,
          show e + 1 + j * P = a + (e + j * P - a + 1) by omega, a3 _ (by omega), a3 _ (by omega)]
      omega
    · have := (hnx (U k + 1 + ln (U k + 1)))
      have hs : s < nx (U k + 1 + ln (U k + 1)) + 1 - (U k + 1 + ln (U k + 1)) := hs
      exact this.2.2 _ (by omega) (by omega)
  refine mixed_runs_excluded hP hper hR ?_ hlo hzero i T0
  -- the black run is one of the long runs
  have tP : U 0 + 1 ≤ (U 0 + 1) * P := Nat.le_mul_of_pos_right _ hP
  obtain ⟨j, s, e, hs⟩ := hR.find 0 (z + (U 0 + 1) * P - (U 0 + 1))
  have e : U 0 + 1 + (z + (U 0 + 1) * P - (U 0 + 1)) = U (0 + j) + 1 + s := e
  have hs : s < ln (U (0 + j) + 1) + (nx (U (0 + j) + 1 + ln (U (0 + j) + 1)) + 1 -
    (U (0 + j) + 1 + ln (U (0 + j) + 1))) := hs
  have e2 : U (0 + j) + 1 + s = z + (U 0 + 1) * P := by omega
  have lo' : ln (U (0 + j) + 1) ≤ s := Nat.le_of_not_lt fun h =>
    (hln (U (0 + j) + 1)).2.2 s h (lz.lift hper e2)
  refine ⟨0 + j, ?_⟩
  have := hR.const (0 + j) (s - ln (U (0 + j) + 1)) (by
    show _ < nx (U (0 + j) + 1 + ln (U (0 + j) + 1)) + 1 - (U (0 + j) + 1 + ln (U (0 + j) + 1)); omega)
  rw [← this]
  show c (U (0 + j) + 1 + ln (U (0 + j) + 1) + (s - ln (U (0 + j) + 1))) = true
  rw [show U (0 + j) + 1 + ln (U (0 + j) + 1) + (s - ln (U (0 + j) + 1)) = z + (U 0 + 1) * P by omega,
    hmul, hz0]

/-- **Black runs are bounded by the shorter runs.** In a periodic column, a black run of length `q`
satisfies `q ≤ 17 * 11 ^ s`, where `s` counts the runs shorter than `q` in one period. -/
theorem run_le {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    (h0 : ∃ t, c t = false) {z q : Nat} (hq : 0 < q) (hz : ∀ s, s < q → c (z + s) = true)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (T0 : Nat) (hc : ∀ s, evol x (T0 + s) i = c s) :
    q ≤ 17 * 11 ^ count P (fun e => Chg c e ∧ ¬ Long c P q e) := by
  have dirty : ∀ θ, 0 < θ → θ ≤ q → θ ≤ 10 * count P (fun t => ¬ Long c P θ t) + 17 :=
    fun θ _ h2 => Nat.le_of_not_lt fun h => clean_excluded hP hper h0 (θ := θ) (by omega)
      (fun s hs => hz s (by omega)) hlo hzero i T0 hc
  have a := no_clean hP hper dirty (q - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at a
  exact Nat.le_trans (dirty q hq (Nat.le_refl _)) a

/-- **When the longest run is black.** If no run of `c` is longer than a black run of length `q`, then
`10P + 17 ≤ 17 * 11 ^ R`, where `R` is the number of color changes in one period. -/
theorem black_longest {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    {z q : Nat} (hz : ∀ s, s < q → c (z + s) = true)
    (hmax : ∀ a, ∃ s, s ≤ q ∧ c (a + s) ≠ c a)
    {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int)
    (T0 : Nat) (hc : ∀ s, evol x (T0 + s) i = c s) :
    10 * P + 17 ≤ 17 * 11 ^ changes c P := by
  have h0 : ∃ t, c t = false := by
    obtain ⟨s, _, hs⟩ := hmax 0
    cases h : c 0
    · exact ⟨0, h⟩
    · exact ⟨0 + s, by rw [h] at hs; simpa using hs⟩
  have dirty : ∀ θ, 0 < θ → θ ≤ q → θ ≤ 10 * count P (fun t => ¬ Long c P θ t) + 17 :=
    fun θ _ h2 => Nat.le_of_not_lt fun h => clean_excluded hP hper h0 (θ := θ) (by omega)
      (fun s hs => hz s (by omega)) hlo hzero i T0 hc
  have a := no_clean hP hper dirty q (Nat.le_refl _)
  have none : ∀ t, ¬ Long c P (q + 1) t := fun t ⟨_, a, _, _, h⟩ => by
    obtain ⟨s, h1, h2⟩ := hmax a
    exact h2 (h s (by omega))
  have e1 : count P (fun t => ¬ Long c P (q + 1) t) = P := by
    unfold count
    rw [List.filter_eq_self.mpr fun t _ => by simpa using none t, List.length_range]
  have e2 : count P (fun e => Chg c e ∧ ¬ Long c P (q + 1) e) = changes c P := by
    unfold count changes
    congr 1
    refine List.filter_congr fun t _ => ?_
    simp only [none t, Chg, bne, not_false_eq_true, and_true]
    cases c t <;> cases c (t + 1) <;> rfl
  rw [e1, e2] at a
  exact a

open Classical in
/-- Among the changes, those next to shorter runs are at most all of them. -/
theorem shorter_le (c : Nat → Bool) (P q : Nat) : count P (fun e => Chg c e ∧ ¬ Long c P q e) ≤ changes c P := by
  have e : changes c P = count P (fun e => Chg c e) := by
    unfold count changes
    congr 1
    refine List.filter_congr fun t _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [Chg]
  rw [e]
  unfold count
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  refine List.countP_mono_left fun t _ h => ?_
  simp only [decide_eq_true_eq] at h ⊢
  exact h.1

/-! ### Every column -/

open Rule30Realization (evol)

/-- The number of color changes among the ticks T, …, T + P of a sequence. -/
def changesFrom (f : Nat → Bool) (T P : Nat) : Nat :=
  (List.range P).countP fun s => xor (f (T + s)) (f (T + s + 1))

/-- What the black-run part needs from a column: its tail is periodic, not constant, and has as many changes. -/
private theorem tail {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
    (i : Int) {T P : Nat} (per : ∀ t, T ≤ t → evol x (t + P) i = evol x t i) :
    (∀ t, evol x (T + (t + P)) i = evol x (T + t) i) ∧ (∃ t, evol x (T + t) i = false) ∧
      changes (fun t => evol x (T + t) i) P = changesFrom (fun t => evol x t i) T P := by
  refine ⟨fun t => by rw [← Nat.add_assoc]; exact per _ (by omega), ?_, ?_⟩
  · refine Classical.byContradiction fun no => ?_
    refine Rule30FiniteConfigs.no_column_eventually_constant hlo hzero i ⟨T, true, fun t ht => ?_⟩
    cases h : evol x t i
    · exact absurd ⟨t - T, by rw [show T + (t - T) = t by omega]; exact h⟩ no
    · rfl
  · unfold changes changesFrom
    rw [List.countP_eq_length_filter]
    congr 1

/-- **Black runs are short.** In a column with period P from time T on and at most R color changes per period,
every black run after time T has at most 17 * 11^R cells. -/
theorem black_run_le {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P R : Nat} (hP : 0 < P)
    (per : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (few : changesFrom (fun t => evol x t i) T P ≤ R) {a q : Nat} (ha : T ≤ a)
    (run : ∀ s, s < q → evol x (a + s) i = true) : q ≤ 17 * 11 ^ R := by
  obtain ⟨p1, w, e⟩ := tail hlo hzero i per
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Nat.zero_le _
  have h := run_le (c := fun t => evol x (T + t) i) hP p1 w (z := a - T) hq
    (fun s hs => by show evol x (T + (a - T + s)) i = true; rw [show T + (a - T + s) = a + s by omega]; exact run s hs)
    hlo hzero i T (fun _ => rfl)
  refine Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_trans ?_ few)))
  rw [← e]
  exact shorter_le _ _ _

/-- **When a longest run is black.** If some black run of q cells is not shorter than any other run, then
10P + 17 ≤ 17 * 11^R. -/
theorem period_le_of_longest_black {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) {T P R : Nat} (hP : 0 < P)
    (per : ∀ t, T ≤ t → evol x (t + P) i = evol x t i)
    (few : changesFrom (fun t => evol x t i) T P ≤ R) {a q : Nat} (ha : T ≤ a)
    (run : ∀ s, s < q → evol x (a + s) i = true)
    (longest : ∀ b, T ≤ b → ∃ s, s ≤ q ∧ evol x (b + s) i ≠ evol x b i) :
    10 * P + 17 ≤ 17 * 11 ^ R := by
  obtain ⟨p1, _, e⟩ := tail hlo hzero i per
  have h := black_longest (c := fun t => evol x (T + t) i) hP p1 (z := a - T) (q := q)
    (fun s hs => by show evol x (T + (a - T + s)) i = true; rw [show T + (a - T + s) = a + s by omega]; exact run s hs)
    (fun b => by
      obtain ⟨s, h1, h2⟩ := longest (T + b) (by omega)
      exact ⟨s, h1, by show evol x (T + (b + s)) i ≠ _; rw [← Nat.add_assoc]; exact h2⟩)
    hlo hzero i T (fun _ => rfl)
  rw [e] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) few))

end Rule30BlackRunLimit
end Ruliology.CellularAutomata
