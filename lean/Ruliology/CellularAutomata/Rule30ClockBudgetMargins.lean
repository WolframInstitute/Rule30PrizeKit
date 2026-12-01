module

public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30BlackRunErosion
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30FirstLossBounds
public import Ruliology.CellularAutomata.Rule30FourLeftSides
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# White-run margins for every left-bounded Rule 30 configuration

Contributed by Yevgeniy Antipov and OpenAI Codex.

For a run of length L starting at age a at physical depth m, we prove
5L + 28 floor(log₂ a) ≤ 5m + 282 for m ≥ a ≥ 262144; a separate classified
bound gives L + 35145 ≤ a at the singleton centre from age 1450169 onward.
Count back from the last black date below N to get N+35143 ≤ 2b.

The argument uses the shape forced by a white run and the periods of the
source's own left-moving columns. Jacob Dyer, Claude, Qwen3.6-35B-A3B, and
Inkling-2-Mini proved the underlying general-source white-run shape in
R30-20261126-19e94d; the required lemmas are credited below. The period-16
classification through 87866 is Rule30FourLeftSides (after Rowland).
Rule30FirstLossBounds supplies the paired-gap criterion and earlier bounds.
The width-24 and width-26 kernel checks give the stronger logarithmic margin.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ClockBudgetMargins

section

/-! # Run and count laws in every column of rule 30

Headline `every_column_run_count_laws`. For every configuration `x : Int → Bool` with a leftmost
black cell `lo` and every column `i`, with `d = i - lo`: white runs from time `a ≥ lo - i` have
length `≤ a + d + 2` (sharp); both colours occur in every window `[a, 2a + d + O(1)]`; and both
counts grow at least like `log₂`: `Nat.log2 n ≤ colBlack x i n + Nat.log2 (2|d| + 3) + 1` and
`Nat.log2 n ≤ colWhite x i n + Nat.log2 (2|d| + 2) + 1`. Imports only `Rule30FiniteConfigs` and
`Rule30CenterRuns`. The black-run half is the kit's `Rule30CenterRuns.black_run_le_evol`.

## The white-run bound

For every configuration `x` with a leftmost black cell `lo` and every column `i`, a white run of
column `i` of length `L` starting at time `a` (with `lo - i ≤ a`, i.e. the left edge has reached
the column) satisfies `L ≤ a + (i - lo) + 2` (`white_run_le_evol`). No hypothesis on the right
side is needed (`white_run_le_evol`); with a black cell right of `i` at time `a` the proof is
`white_run_le_evol_of_black`, without one the bound is `L ≤ a + i - lo` (`white_run_le_evol_of_white`).

Route (copy of the seed proof of `Rule30CenterRuns.white_run_le'`, columns shifted by `i`):
* L2 `front_moves_evol`, `black_stays_evol`, `col_one_evol`: ports of `Rule30BlackRuns.front_moves`,
  `Rule30BlackRuns.black_stays` and `Rule30CenterRuns.col_one` (the column-0 versions for any
  evolution also appear upstream in `Rule30FiniteWhiteRuns`, kit PR for R30-20261113-4707a9; not
  imported, re-proved here for column `i`).
* L3 `pre_triangle_evol`: port of `Rule30CenterRuns.pre_triangle` via `Rule30FiniteConfigs.evol_left`.
* L4 `row_at_start_evol`: at time `a` the row left of `i` is `preRow k ℓ`.
* Closing step (new, simpler than the seed's): with `n = a + i - lo`, cell `i - n` is the leftmost
  black cell and cells `i - n - 1`, `i - n - 2` are white. `preRow n ℓ = 1` forces `ℓ < n`, and then
  `preRow (n+1) ℓ = preRow (n+2) ℓ = 0` force both `n + 1` and `n + 2` even. So `L ≤ n + 2`.
  The left-edge diagonals `D1..D4` are not needed. -/

namespace Rule30Submission
open Ruliology.CellularAutomata Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30FiniteConfigs Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30CenterRuns

theorem wr_evol_succ_eq (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := rfl

theorem wr_evol_pos {x : Int → Bool} {t : Nat} {p q : Int} (h : p = q) :
    evol x t p = evol x t q :=
  h ▸ rfl

/-! ### L2: the front right of column `i` -/

/-- During a white run of column `i`, the first black cell right of `i` moves one column left per
step (port of `Rule30BlackRuns.front_moves`). -/
theorem front_moves_evol (x : Int → Bool) (i : Int) (a ℓ n : Nat)
    (hc : ∀ j, j < n → evol x (a + j) i = false)
    (hw : ∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false)
    (hb : evol x a (i + ((ℓ + 1 : Nat) : Int)) = true) :
    ∀ j, j ≤ n → j ≤ ℓ →
      (∀ p : Nat, 1 ≤ p → p ≤ ℓ - j → evol x (a + j) (i + p) = false) ∧
        evol x (a + j) (i + ((ℓ - j + 1 : Nat) : Int)) = true
  | 0, _, _ => ⟨fun p h1 h2 => by simpa using hw p h1 (by omega), by simpa using hb⟩
  | j + 1, hjn, hjl => by
    obtain ⟨ihw, ihb⟩ := front_moves_evol x i a ℓ n hc hw hb j (by omega) (by omega)
    have wh : ∀ q : Int, 0 ≤ q → q ≤ ((ℓ - j : Nat) : Int) → evol x (a + j) (i + q) = false := by
      intro q hq0 hq1
      by_cases hq : q = 0
      · subst hq
        rw [wr_evol_pos (show i + 0 = i by omega)]
        exact hc j (by omega)
      · have := ihw q.toNat (by omega) (by omega)
        rwa [show ((q.toNat : Nat) : Int) = q by omega] at this
    have hs : a + (j + 1) = (a + j) + 1 := rfl
    refine ⟨fun p h1 h2 => ?_, ?_⟩
    · rw [hs, wr_evol_succ_eq,
        wr_evol_pos (show i + (p : Int) - 1 = i + ((p : Int) - 1) by omega),
        wr_evol_pos (show i + (p : Int) + 1 = i + ((p : Int) + 1) by omega),
        wh _ (by omega) (by omega), wh _ (by omega) (by omega), wh _ (by omega) (by omega)]
      rfl
    · rw [hs, wr_evol_succ_eq,
        wr_evol_pos (show i + ((ℓ - (j + 1) + 1 : Nat) : Int) - 1 = i + ((ℓ - (j + 1) : Nat) : Int)
          by omega),
        wr_evol_pos (show i + ((ℓ - (j + 1) + 1 : Nat) : Int) = i + ((ℓ - (j + 1) + 1 : Nat) : Int)
          by omega),
        wr_evol_pos (show i + ((ℓ - (j + 1) + 1 : Nat) : Int) + 1 = i + ((ℓ - j + 1 : Nat) : Int)
          by omega),
        wh _ (by omega) (by omega), wh _ (by omega) (by omega), ihb]
      rfl

/-- Once column `i + 1` is black during a white run of column `i`, it stays black (port of
`Rule30BlackRuns.black_stays`). -/
theorem black_stays_evol (x : Int → Bool) (i : Int) (a n : Nat)
    (hc : ∀ j, j < n → evol x (a + j) i = false) (h1 : evol x a (i + 1) = true) :
    ∀ j, j ≤ n → evol x (a + j) (i + 1) = true
  | 0, _ => by simpa using h1
  | j + 1, hj => by
    have ih := black_stays_evol x i a n hc h1 j (by omega)
    rw [show a + (j + 1) = (a + j) + 1 from rfl, wr_evol_succ_eq,
      wr_evol_pos (show i + 1 - 1 = i by omega), hc j (by omega), ih]
    rfl

/-- Column `i + 1` during a white run of column `i` from time `a`: black exactly from time `a + ℓ`
(port of `Rule30CenterRuns.col_one`). -/
theorem col_one_evol (x : Int → Bool) (i : Int) (a ℓ L : Nat)
    (h0 : ∀ j, j < L → evol x (a + j) i = false)
    (hw : ∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false)
    (hb : evol x a (i + ((ℓ + 1 : Nat) : Int)) = true) :
    ∀ t, a ≤ t → t < a + L → evol x t (i + 1) = decide (a + ℓ ≤ t) := by
  intro t hat htL
  by_cases hlt : t < a + ℓ
  · obtain ⟨hw', _⟩ := front_moves_evol x i a ℓ L h0 hw hb (t - a) (by omega) (by omega)
    have := hw' 1 (Nat.le_refl 1) (by omega)
    rw [show a + (t - a) = t by omega] at this
    rw [decide_eq_false (by omega)]
    exact this
  · obtain ⟨_, hb1⟩ := front_moves_evol x i a ℓ L h0 hw hb ℓ (by omega) (Nat.le_refl ℓ)
    have hb1' : evol x (a + ℓ) (i + 1) = true := by
      rw [wr_evol_pos (show i + 1 = i + ((ℓ - ℓ + 1 : Nat) : Int) by omega)]
      exact hb1
    have h0' : ∀ j, j < L - ℓ → evol x (a + ℓ + j) i = false := fun j hj => by
      have := h0 (ℓ + j) (by omega)
      rwa [show a + (ℓ + j) = a + ℓ + j by omega] at this
    have := black_stays_evol x i (a + ℓ) (L - ℓ) h0' hb1' (t - (a + ℓ)) (by omega)
    rw [show a + ℓ + (t - (a + ℓ)) = t by omega] at this
    rw [decide_eq_true (by omega)]
    exact this

/-- With no black cell right of `i` at time `a`, column `i + 1` stays white during the run:
every cell right of `i` stays white. -/
theorem right_white_evol (x : Int → Bool) (i : Int) (a L : Nat)
    (h0 : ∀ j, j < L → evol x (a + j) i = false)
    (hr : ∀ q, i < q → evol x a q = false) :
    ∀ j, j ≤ L → ∀ q, i < q → evol x (a + j) q = false
  | 0, _, q, hq => by simpa using hr q hq
  | j + 1, hj, q, hq => by
    have ih := right_white_evol x i a L h0 hr j (by omega)
    have hle : ∀ p, i ≤ p → evol x (a + j) p = false := fun p hp => by
      by_cases hpi : p = i
      · subst hpi; exact h0 j (by omega)
      · exact ih p (by omega)
    rw [show a + (j + 1) = (a + j) + 1 from rfl, wr_evol_succ_eq,
      hle _ (by omega), hle _ (by omega), hle _ (by omega)]
    rfl

/-! ### L3: the row left of `i` in closed form -/

/-- Port of `Rule30CenterRuns.pre_triangle` to column `i` of any evolution. -/
theorem pre_triangle_evol (x : Int → Bool) (i : Int) (a ℓ L : Nat)
    (h0 : ∀ j, j < L → evol x (a + j) i = false)
    (h1 : ∀ t, a ≤ t → t < a + L → evol x t (i + 1) = decide (a + ℓ ≤ t)) :
    ∀ k t, a ≤ t → t + k < a + L → evol x t (i - (k : Int)) = preRow k (a + ℓ - t)
  | 0, t, hat, htk => by
    have := h0 (t - a) (by omega)
    rw [show a + (t - a) = t by omega] at this
    have hd : preRow 0 (a + ℓ - t) = false := decide_eq_false (by omega)
    rw [hd, wr_evol_pos (show i - ((0 : Nat) : Int) = i by omega)]
    exact this
  | k + 1, t, hat, htk => by
    have e : evol x t (i - ((k + 1 : Nat) : Int)) =
        xor (evol x (t + 1) (i - k)) (evol x t (i - k) || evol x t (i - k + 1)) := by
      have := evol_left x t (i - k)
      rwa [show i - (k : Int) - 1 = i - ((k + 1 : Nat) : Int) by omega] at this
    rw [e, pre_triangle_evol x i a ℓ L h0 h1 k (t + 1) (by omega) (by omega),
      pre_triangle_evol x i a ℓ L h0 h1 k t hat (by omega),
      show a + ℓ - (t + 1) = a + ℓ - t - 1 by omega]
    cases k with
    | zero =>
      rw [wr_evol_pos (show i - ((0 : Nat) : Int) + 1 = i + 1 by omega), h1 t hat (by omega)]
      have hz : ∀ m, preRow 0 m = false := fun m => decide_eq_false (by omega)
      rw [hz, hz]
      by_cases hc : a + ℓ ≤ t
      · have h1' : preRow (0 + 1) (a + ℓ - t) = true := decide_eq_true (by omega)
        rw [decide_eq_true hc, h1']; rfl
      · have h1' : preRow (0 + 1) (a + ℓ - t) = false := decide_eq_false (by omega)
        rw [decide_eq_false hc, h1']; rfl
    | succ k' =>
      have := pre_triangle_evol x i a ℓ L h0 h1 k' t hat (by omega)
      rw [show i - ((k' + 1 : Nat) : Int) + 1 = i - (k' : Int) by omega, this]
      exact (preRow_step k' (a + ℓ - t)).symm

/-! ### L4: the row at the start of the run -/

/-- The first black cell right of `i` at time `a`, given that one exists. -/
theorem first_black_evol_aux (x : Int → Bool) (i : Int) (a : Nat) : ∀ n : Nat,
    (∀ p : Nat, 1 ≤ p → p ≤ n → evol x a (i + p) = false) ∨
    ∃ ℓ, ℓ < n ∧ (∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false) ∧
      evol x a (i + ((ℓ + 1 : Nat) : Int)) = true
  | 0 => Or.inl (fun p h1 h2 => by omega)
  | n + 1 => by
    rcases first_black_evol_aux x i a n with hw | ⟨ℓ, hℓ, hw, hb⟩
    · by_cases hc : evol x a (i + ((n + 1 : Nat) : Int)) = true
      · exact Or.inr ⟨n, by omega, hw, hc⟩
      · refine Or.inl (fun p h1 h2 => ?_)
        by_cases hp : p ≤ n
        · exact hw p h1 hp
        · have : p = n + 1 := by omega
          subst this
          simpa using hc
    · exact Or.inr ⟨ℓ, by omega, hw, hb⟩

theorem first_black_evol (x : Int → Bool) (i : Int) (a : Nat) (hr : ∃ q, i < q ∧ evol x a q = true) :
    ∃ ℓ, (∀ p : Nat, 1 ≤ p → p ≤ ℓ → evol x a (i + p) = false) ∧
      evol x a (i + ((ℓ + 1 : Nat) : Int)) = true := by
  obtain ⟨q, hq, hqb⟩ := hr
  rcases first_black_evol_aux x i a (q - i).toNat with hw | ⟨ℓ, _, hw, hb⟩
  · have := hw (q - i).toNat (by omega) (Nat.le_refl _)
    rw [wr_evol_pos (show i + (((q - i).toNat : Nat) : Int) = q by omega), hqb] at this
    exact absurd this (by decide)
  · exact ⟨ℓ, hw, hb⟩

/-- **L4.** At the start `a` of a white run of column `i` of length `L`, with a black cell right of
`i` at time `a`, the row left of `i` is `preRow k ℓ`. -/
theorem row_at_start_evol (x : Int → Bool) (i : Int) (a L : Nat)
    (h : ∀ j, j < L → evol x (a + j) i = false) (hr : ∃ q, i < q ∧ evol x a q = true) :
    ∃ ℓ, ∀ k, k < L → evol x a (i - (k : Int)) = preRow k ℓ := by
  obtain ⟨ℓ, hw, hb⟩ := first_black_evol x i a hr
  refine ⟨ℓ, fun k hk => ?_⟩
  have := pre_triangle_evol x i a ℓ L h (col_one_evol x i a ℓ L h hw hb) k a (Nat.le_refl a)
    (by omega)
  rwa [show a + ℓ - a = ℓ by omega] at this

/-- Without a black cell right of `i` at time `a`, the row left of `i` is `preRow k L` (column
`i + 1` is white throughout the run, as if its front were `L` columns away). -/
theorem row_at_start_evol_white (x : Int → Bool) (i : Int) (a L : Nat)
    (h : ∀ j, j < L → evol x (a + j) i = false) (hr : ∀ q, i < q → evol x a q = false) :
    ∀ k, k < L → evol x a (i - (k : Int)) = preRow k L := by
  intro k hk
  have h1 : ∀ t, a ≤ t → t < a + L → evol x t (i + 1) = decide (a + L ≤ t) := by
    intro t hat htL
    have := right_white_evol x i a L h hr (t - a) (by omega) (i + 1) (by omega)
    rw [show a + (t - a) = t by omega] at this
    rw [decide_eq_false (by omega)]
    exact this
  have := pre_triangle_evol x i a L L h h1 k a (Nat.le_refl a) (by omega)
  rwa [show a + L - a = L by omega] at this

/-! ### The every-column white-run bound -/
end Rule30Submission

end

section

/- Nov26 contains the public 26 November every-column theorem. Its local compiler
   adapter narrows the umbrella import to Rule30Prize and preserves the declarations. -/
namespace Rule30Research.TemporalTransfer
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteConfigs
open Rule30CenterRuns Rule30BlackRunErosion Rule30Submission

theorem marked_row (x : Int → Bool) (i : Int) (a L e : Nat)
    (run : ∀ j, j < L → evol x (a+j) i = false)
    (east : ∀ p : Nat, 1 ≤ p → p ≤ e → evol x a (i+p) = false)
    (mark : evol x a (i+((e+1 : Nat):Int)) = true) :
    ∀ k, k < L → evol x a (i-(k:Int)) = preRow k e := by
  intro k hk
  have hp := pre_triangle_evol x i a e L run (col_one_evol x i a e L run east mark)
    k a (Nat.le_refl a) (by omega)
  simpa only [show a+e-a=e by omega] using hp

theorem marked_strip (x : Int → Bool) (i : Int) (a L e : Nat)
    (run : ∀ j, j < L → evol x (a+j) i = false)
    (east : ∀ p : Nat, 1 ≤ p → p ≤ e → evol x a (i+p) = false)
    (mark : evol x a (i+((e+1 : Nat):Int)) = true) :
    ∀ k, k < L → k ≤ e → evol x a (i-(k:Int)) = false := by
  intro k hk ke
  rw [marked_row x i a L e run east mark k hk]
  exact decide_eq_false (by omega)

theorem east_window (x : Int → Bool) (i : Int) (a L : Nat)
    (run : ∀ j, j < L → evol x (a+j) i = false)
    (east : ∀ p : Nat, 1 ≤ p → p < L → evol x a (i+p) = false) :
    ∀ k, k < L → evol x a (i-(k:Int)) = false := by
  by_cases hr : ∃ q, i < q ∧ evol x a q = true
  · obtain ⟨e, he, hb⟩ := first_black_evol x i a hr
    have hle : L ≤ e+1 := by
      refine Classical.byContradiction fun hn => ?_
      have ht := east (e+1) (by omega) (by omega)
      rw [hb] at ht
      contradiction
    intro k hk
    exact marked_strip x i a L e run he hb k hk (by omega)
  · have hwhite : ∀ q, i < q → evol x a q = false := by
      intro q hq
      cases h : evol x a q
      · rfl
      · exact False.elim (hr ⟨q,hq,h⟩)
    intro k hk
    rw [row_at_start_evol_white x i a L run hwhite k hk]
    exact decide_eq_false (by omega)

private theorem four (a b c d e f p : Bool) :
    rule a b c = !p → rule b c d = p → rule c d e = !p → rule d e f = p → a = p := by
  decide +revert

private theorem step (x : Int → Bool) (t : Nat) (p : Int) (v : Bool)
    (h1 : evol x (t+1) (p+1) = !v) (h2 : evol x (t+1) (p+2) = v)
    (h3 : evol x (t+1) (p+3) = !v) (h4 : evol x (t+1) (p+4) = v) :
    evol x t p = v := by
  simp only [wr_evol_succ_eq] at h1 h2 h3 h4
  simp only [show p+1-1=p by omega, show p+1+1=p+2 by omega] at h1
  simp only [show p+2-1=p+1 by omega, show p+2+1=p+3 by omega] at h2
  simp only [show p+3-1=p+2 by omega, show p+3+1=p+4 by omega] at h3
  simp only [show p+4-1=p+3 by omega, show p+4+1=p+5 by omega] at h4
  exact four _ _ _ _ _ _ _ h1 h2 h3 h4

private theorem next (z : Int) : nalt (z+1) = !nalt z := by
  have h := nalt_pred (z+1)
  rw [show z+1-1=z by omega] at h
  rw [h, Bool.not_not]

theorem backwards (x : Int → Bool) (i : Int) (a L e : Nat)
    (row : ∀ k, k < L → evol x a (i-(k:Int)) = preRow k e) :
    ∀ s, s ≤ a → ∀ z : Int, -(L:Int)+1-s ≤ z → z ≤ -(e:Int)-2-4*s →
        evol x (a-s) (i+z) = nalt z := by
  intro s
  induction s with
  | zero =>
    intro _ z zl zr
    have hh := row (-z).toNat (by omega)
    rw [show i+z=i-(((-z).toNat:Nat):Int) by omega, show a-0=a by omega, hh]
    unfold preRow nalt alt
    by_cases hz : z % 2 = 0
    · rw [decide_eq_true hz, decide_eq_false (by omega)]
      rfl
    · rw [decide_eq_false hz, decide_eq_true (by omega)]
      rfl
  | succ s ih =>
    intro hs z zl zr
    have h (n : Int) (hl : 1 ≤ n) (hr : n ≤ 4) :
        evol x (a-(s+1)+1) (i+z+n) = nalt (z+n) := by
      rw [show a-(s+1)+1=a-s by omega, show i+z+n=i+(z+n) by omega]
      exact ih (by omega) _ (by omega) (by omega)
    have p2 : nalt (z+2) = nalt z := by
      rw [show z+2=(z+1)+1 by omega, next, next,Bool.not_not]
    have p3 : nalt (z+3) = !nalt z := by
      rw [show z+3=(z+2)+1 by omega, next,p2]
    have p4 : nalt (z+4) = nalt z := by
      rw [show z+4=(z+3)+1 by omega, next,p3,Bool.not_not]
    exact step x (a-(s+1)) (i+z) (nalt z)
      ((h 1 (by omega) (by omega)).trans (next z))
      ((h 2 (by omega) (by omega)).trans p2)
      ((h 3 (by omega) (by omega)).trans p3)
      ((h 4 (by omega) (by omega)).trans p4)

theorem erosion (x : Int → Bool) (lo i : Int) (a L e s : Nat)
    (edge : x lo = true) (left : ∀ p, p < lo → x p = false)
    (run : ∀ j, j < L → evol x (a+j) i = false)
    (east : ∀ p : Nat, 1 ≤ p → p ≤ e → evol x a (i+p) = false)
    (mark : evol x a (i+((e+1:Nat):Int)) = true)
    (age : s < a) (reach : 5*(s:Int)+e+3 ≤ a+i-lo) :
    (L:Int)+2*s ≤ a+i-lo := by
  refine Classical.byContradiction fun bad => ?_
  let z : Int := lo-((a-s:Nat):Int)-i
  have hb := backwards x i a L e (marked_row x i a L e run east mark) s (by omega)
  have h0 := hb z (by dsimp [z]; omega) (by dsimp [z]; omega)
  have h1 := hb (z+1) (by dsimp [z]; omega) (by dsimp [z]; omega)
  rw [show i+z=lo-((a-s:Nat):Int) by dsimp [z]; omega, evol_left_edge edge left] at h0
  obtain ⟨u,hu⟩ : ∃ u, a-s = u+1 := ⟨a-s-1,by omega⟩
  rw [show i+(z+1)=lo-((a-s:Nat):Int)+1 by dsimp [z]; omega, hu,
      evol_left_edge_succ edge left u, next, ← h0] at h1
  contradiction

end Rule30Research.TemporalTransfer

end

section

namespace Rule30Research.ClockSeparation
open Ruliology.CellularAutomata Rule30AgedLeftDiagonals
/-- Free western drivers. Interior wheels have the usual Rule 30 recurrence,
while the first two may be prescribed arbitrary traces. -/
def Strip (b : Nat → Nat → Bool) : Prop :=
  ∀ i t, b (i+2) (t+1) = xor (b i t) (b (i+1) t || b (i+2) t)

theorem no_black_strip {b : Nat → Nat → Bool} (h : Strip b) {H L A : Nat}
    (hL : 0 < L) (hA : H+(2*L)*L ≤ A)
    (h0 : PeriodFrom (b 0) H L) (h1 : PeriodFrom (b 1) H L) :
    ¬ (∀ i, i ≤ 2*L → b i A = true) := by
  intro hb
  have pairs : ∀ i, i < 2*L → PeriodFrom (b i) (H+i*L) L ∧
      PeriodFrom (b (i+1)) (H+i*L) L := by
    intro i
    induction i with
    | zero => intro _; simpa using And.intro h0 h1
    | succ i ih =>
      intro hi
      obtain ⟨p,q⟩ := ih (by omega)
      have hm := Nat.mul_le_mul_right L (show i ≤ 2*L by omega)
      have hn := reset_first_period (x:=b (i+2)) (l:=b i) (g:=b (i+1))
        (fun t => h i t) p q hL (show H+i*L ≤ A by omega) (hb (i+1) (by omega))
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact ⟨period_mono q (by omega),hn⟩
  have e : ∀ n i, 2*(n+1) ≤ i → i ≤ 2*L → b i (A+(n+1)) = false := by
    intro n
    induction n with
    | zero =>
      intro i hi hiL
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [show A+(0+1)=A+1 by omega,h j A,hb _ (by omega),hb _ (by omega),hb _ hiL]
      rfl
    | succ n ih =>
      intro i hi hiL
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      rw [show A+(n+1+1)=A+(n+1)+1 by omega,h,ih _ (by omega) (by omega),
          ih _ (by omega) (by omega),ih _ (by omega) hiL]
      rfl
  have hp := (pairs (2*L-1) (by omega)).2
  have hm := Nat.mul_le_mul_right L (show 2*L-1 ≤ 2*L by omega)
  have hx := hp A (by omega)
  rw [show 2*L-1+1=2*L by omega,hb _ (by omega)] at hx
  have he := e (L-1) (2*L) (by omega) (by omega)
  rw [show L-1+1=L by omega,hx] at he
  contradiction

theorem three_mul_lt_pow {c : Nat} (h : 4 ≤ c) : 3*c+1 ≤ 2^c := by
  obtain ⟨n,rfl⟩ : ∃ n, c=4+n := ⟨c-4,by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 4+(n+1)=(4+n)+1 by omega,Nat.pow_succ]
    omega


end Rule30Research.ClockSeparation

end

section

namespace Rule30Research.Horizontal

open Ruliology.CellularAutomata Rule30AgedLeftDiagonals

def Row (b : Nat → Nat → Bool) (t lo hi : Nat) (v : Bool) : Prop :=
  ∀ i, lo ≤ i → i ≤ hi → b i t = v

/-- Collapse of a white interval in left-edge coordinates. -/
theorem pred_white {b : Nat → Nat → Bool} (hrec : Recurrence b)
    {a l r : Nat} (hl : l ≤ r) (hw : Row b (a+1) (l+2) (r+2) false) :
    Row b a l r true ∨ Row b a l (r+2) false := by
  have rel (i : Nat) (hi : l ≤ i) (hi' : i ≤ r) :
      b i a = (b (i+1) a || b (i+2) a) := by
    have he := hrec.2.2 i a
    rw [hw (i+2) (by omega) (by omega)] at he
    cases h : b i a <;> cases h' : (b (i+1) a || b (i+2) a) <;>
      rw [h,h'] at he <;> first | rfl | contradiction
  have flat (i : Nat) (hi : l ≤ i) (hir : i < r) : b i a = b (i+1) a := by
    rw [rel i hi (by omega)]
    have hr := rel (i+1) (by omega) (by omega)
    rw [hr]
    cases b (i+2) a <;> cases b (i+3) a <;> rfl
  have eqr (k i : Nat) (hlo : l ≤ i) (hk : i+k=r) : b i a = b r a := by
    induction k generalizing i with
    | zero => simp_all
    | succ k ih => exact (flat i hlo (by omega)).trans (ih (i+1) (by omega) (by omega))
  cases hr : b r a with
  | true => exact Or.inl fun i hi hi' => (eqr (r-i) i hi (by omega)).trans hr
  | false =>
    right
    have hh := rel r hl (by omega)
    have h1 : b (r+1) a = false := by cases h : b (r+1) a <;> simp_all
    have h2 : b (r+2) a = false := by simpa [hr,h1] using hh.symm
    intro i hi hi'
    by_cases hir : i ≤ r
    · exact (eqr (r-i) i hi (by omega)).trans hr
    rcases (show i=r+1 ∨ i=r+2 by omega) with rfl | rfl
    · exact h1
    · exact h2

/-- White enlargements either expose a black predecessor or reach the initial row. -/
theorem descent {b : Nat → Nat → Bool} (recurrence : Recurrence b)
    (origin : b 0 0 = true) (a h n : Nat) (hn : h ≤ n)
    (wh : Row b a h n false) :
    (∃ j, j+1 ≤ a ∧ 2*j+2 ≤ h ∧ Row b (a-j-1) (h-2*j-2) (n-2) true) ∨
    (2*a < h ∧ Row b 0 (h-2*a) n false) := by
  have edge (t : Nat) : b 0 t = true := by
    induction t with
    | zero => exact origin
    | succ t ih => exact (recurrence.1 t).trans ih
  induction a generalizing h n with
  | zero =>
    have hp : 0 < h := by
      apply Nat.lt_of_not_ge
      intro he
      have hh := wh 0 (by omega) (by omega)
      rw [origin] at hh
      contradiction
    exact Or.inr ⟨by omega,by simpa using wh⟩
  | succ a ih =>
    have htwo : 2 ≤ h := by
      apply Nat.le_of_not_gt
      intro hc
      rcases (show h=0 ∨ h=1 by omega) with rfl | rfl
      · have hh := wh 0 (by omega) (by omega)
        rw [edge] at hh
        contradiction
      · have hh := wh 1 (by omega) (by omega)
        rw [recurrence.2.1 a,edge] at hh
        contradiction
    have ww : Row b (a+1) ((h-2)+2) ((n-2)+2) false := by
      simpa only [show h-2+2=h by omega,show n-2+2=n by omega] using wh
    obtain hb | hw := pred_white recurrence (show h-2 ≤ n-2 by omega) ww
    · exact Or.inl ⟨0,by omega,by omega,by simpa using hb⟩
    · have ww' : Row b a (h-2) n false := by
        simpa only [show n-2+2=n by omega] using hw
      obtain ⟨j,h1,h2,hh⟩ | ⟨hc,hr⟩ := ih (h-2) n (by omega) ww'
      · exact Or.inl ⟨j+1,by omega,by omega,by
          simpa only [show a+1-(j+1)-1=a-j-1 by omega,
            show h-2*(j+1)-2=(h-2)-2*j-2 by omega] using hh⟩
      · exact Or.inr ⟨by omega,by
          simpa only [show h-2*(a+1)=h-2-2*a by omega] using hr⟩

/-- Late white strips have a black predecessor without assuming any right-hand edge. -/
theorem black_in_past {b : Nat → Nat → Bool} (recurrence : Recurrence b)
    (origin : b 0 0 = true) (a h n : Nat) (hn : h ≤ n) (ha : h≤2*a)
    (wh : Row b a h n false) :
    ∃ j, j+1 ≤ a ∧ 2*j+2 ≤ h ∧ Row b (a-j-1) (h-2*j-2) (n-2) true := by
  obtain hw | ⟨hc,_⟩ := descent recurrence origin a h n hn wh
  · exact hw
  · omega

/-- A forbidden horizontal black block at all sufficiently old ages
excludes a current white block. The age payment is half the near depth. -/
theorem white_exclusion {b : Nat → Nat → Bool} (recurrence : Recurrence b)
    (origin : b 0 0=true) {a h n z w T : Nat} (hn : h ≤ n)
    (hl : h ≤ z+2) (hr : z+w+2 ≤ n) (ha : T+(h+1)/2 ≤ a)
    (late : ∀ s, T ≤ s → ¬Row b s z (z+w) true) : ¬Row b a h n false := by
  intro hw
  obtain ⟨j,hj,hdepth,hh⟩ := black_in_past recurrence origin a h n hn (by omega) hw
  exact late (a-j-1) (by omega) (fun i hi he => hh i (by omega) (by omega))


end Rule30Research.Horizontal

end

section

namespace Rule30Research.HorizontalBudget

open Ruliology.CellularAutomata Rule30AgedLeftDiagonals Rule30FiniteDiagonals
open Rule30Research.Horizontal Rule30Research.ClockSeparation

theorem driver {x : Int → Bool} {p : Int} (left : ∀ q, q<p → x q=false)
    (i c : Nat) (hi : i ≤ c) : PeriodFrom (Ld x p i) (2^c-1) (2^c) := by
  have pw : 2^c = 2^(c-i)*2^i := by
    rw [←Nat.pow_add,show c-i+i=c by omega]
  have hp : 2^i ≤ 2^c := Nat.pow_le_pow_right (by decide) hi
  have hh : PeriodFrom (Ld x p i) (2^c-1) (2^i) :=
    fun t ht => Ld_uniform_period left i t (by omega)
  have res := period_mul hh (2^(c-i))
  rwa [←pw] at res

/-- A general source with a leftmost black site cannot contain this horizontal
white interval at the indicated age. Its right half is unrestricted. -/
theorem spatial_budget {x : Int → Bool} {p : Int} (left : ∀ q, q<p → x q=false)
    (head : x p=true) (a h n c : Nat) (hc : 1 ≤ c) (hn : h ≤ n)
    (hl : h ≤ c-1+2) (hr : c-1+2*2^c+2 ≤ n)
    (ha : (h+1)/2+(2^c-1)+(2*2^c)*2^c ≤ a) :
    ¬Row (Ld x p) a h n false := by
  have horigin : Ld x p 0 0=true := by simpa [Ld,Rule30Realization.evol] using head
  apply white_exclusion (Ld_recurrence left) horigin hn hl hr
      (T:=(2^c-1)+(2*2^c)*2^c) (by omega)
  intro s hs hb
  let b := fun i => Ld x p (c-1+i)
  have hrec : Strip b := by
    intro i t
    exact (Ld_recurrence left).2.2 (c-1+i) t
  have h0 : PeriodFrom (b 0) (2^c-1) (2^c) := by
    simpa [b] using driver left (c-1) c (by omega)
  have h1 : PeriodFrom (b 1) (2^c-1) (2^c) := by
    exact driver left (c-1+1) c (by omega)
  apply no_black_strip hrec (Nat.two_pow_pos c) hs h0 h1
  intro i hi
  exact hb (c-1+i) (by omega) (by omega)


end Rule30Research.HorizontalBudget

end

section

namespace Rule30Research.TemporalBudget
open Ruliology.CellularAutomata Rule30Realization Rule30FiniteDiagonals Rule30Submission
open Rule30Research.HorizontalBudget Rule30Research.TemporalTransfer Rule30Research.ClockSeparation

theorem linked {x : Int → Bool} {lo i : Int} (left : ∀ p, p<lo → x p=false)
    (head : x lo=true) (a L m h : Nat) (depth : (m:Int)=(a:Int)+i-lo)
    (size : 2≤h) (reached : h≤m) (past : (h-2)/5<a)
    (hbound : ¬Rule30Research.Horizontal.Row (Ld x lo) a h m false)
    (run : ∀ j, j<L → evol x (a+j) i=false) :
    5*L+2*h≤5*m+12 := by
  refine Classical.byContradiction fun bad => ?_
  let n := m-h
  have en : ¬(∀ p : Nat, 1≤p → p≤n → evol x a (i+p)=false) := by
    intro he
    have short : ∀ j, j<n+1 → evol x (a+j) i=false := by
      intro j hj
      apply run
      dsimp [n] at hj
      omega
    have west := east_window x i a (n+1) short (fun p hp hpn => he p hp (by omega))
    apply hbound
    intro k hk hkm
    have hw := west (m-k) (by dsimp [n]; omega)
    change evol x a (lo-(a:Int)+(k:Int)) = false
    rwa [show i-((m-k:Nat):Int)=lo-(a:Int)+(k:Int) by omega] at hw
  have hr : ∃ q, i<q ∧ evol x a q=true := by
    refine Classical.byContradiction fun hn => ?_
    apply en
    intro p hp _
    cases h : evol x a (i+p)
    · rfl
    · exact False.elim (hn ⟨_,by omega,h⟩)
  obtain ⟨e,he,hmark⟩ := first_black_evol x i a hr
  have small : e<n := by
    refine Classical.byContradiction fun h => ?_
    exact en fun p hp hpn => he p hp (by omega)
  let s := (h-2)/5
  have hlim := erosion x lo i a L e s head left run he hmark
    (by dsimp [s]; omega) (by dsimp [n] at small; dsimp [s]; omega)
  dsimp [s] at hlim
  omega

/-- No restriction on the eastern tail or the distance of the column to the
initial right edge. The only spatial assumption is a leftmost black cell. -/
theorem margin {x : Int → Bool} {lo i : Int} (left : ∀ p, p<lo → x p=false)
    (head : x lo=true) (a L m c : Nat) (depth : (m:Int)=(a:Int)+i-lo)
    (hc : 4≤c) (age : 16*(2^c*2^c)≤a) (reach : a≤2*m)
    (run : ∀ j, j<L → evol x (a+j) i=false) :
    5*L+2*c≤5*m+10 := by
  have hq := three_mul_lt_pow hc
  have hprod : 2^c ≤ 2^c*2^c := by
    have h := Nat.mul_le_mul_left (2^c) (Nat.two_pow_pos c)
    simpa using h
  have hbound := spatial_budget left head a (c+1) m c (by omega) (by omega)
    (by omega) (by omega) (by rw [Nat.mul_assoc 2]; omega)
  have hh := linked left head a L m (c+1) depth (by omega) (by omega) (by omega) hbound run
  omega

/-- The logarithmic margin, with the past-light-cone depth m measured in
left-edge coordinates, throughout m ≥ a/2. -/
theorem logarithmic {x : Int → Bool} {lo i : Int} (left : ∀ p, p<lo → x p=false)
    (head : x lo=true) (a L m : Nat) (depth : (m:Int)=(a:Int)+i-lo)
    (age : 4096≤a) (reach : a≤2*m) (run : ∀ j, j<L → evol x (a+j) i=false) :
    5*L+Nat.log2 a≤5*m+16 := by
  let c := (Nat.log2 a-4)/2
  have hlog : 12≤Nat.log2 a := (Nat.le_log2 (by omega)).2 (by simpa using age)
  have hc : 4≤c := by dsimp [c]; omega
  have hp := (Nat.le_log2 (show a ≠ 0 by omega)).1 (show 4+(c+c)≤Nat.log2 a by dsimp [c]; omega)
  rw [Nat.pow_add,Nat.pow_add] at hp
  have h := margin left head a L m c depth hc hp reach run
  dsimp [c] at h
  omega


end Rule30Research.TemporalBudget

end

section

namespace Rule30Research.PhysicalReset
open Ruliology.CellularAutomata Rule30AgedLeftDiagonals

private def Pair (b : Nat → Nat → Bool) (i T p : Nat) :=
  PeriodFrom (b i) T p ∧ PeriodFrom (b (i+1)) T p

private theorem reset_at {x l g : Nat → Bool} {T R p : Nat}
    (step : ∀ t,x (t+1)=xor (l t) (g t || x t)) (hl : PeriodFrom l T p)
    (hg : PeriodFrom g T p) (old : T≤R) (black : g R=true) : PeriodFrom x (R+1) p := by
  have future (s : Nat) : x (R+1+s+p)=x (R+1+s) := by
    induction s with
    | zero => simp only [Nat.add_zero]
              rw [show R+1+p=R+p+1 by omega,step,step,hl _ old,hg _ old,black]
              simp
    | succ s ih => rw [show R+1+(s+1)+p=R+1+s+p+1 by omega,
                        show R+1+(s+1)=R+1+s+1 by omega,step,step,hl _ (by omega),hg _ (by omega),ih]
  intro t ht
  simpa [show R+1+(t-(R+1))=t by omega] using future (t-(R+1))

private theorem single {b i T p A} (law : Recurrence b) (pos : 0<p)
    (base : Pair b i T p) (old : T≤A) (black : b (i+1) A=true) : Pair b (i+1) (T+p) p :=
  ⟨period_mono base.2 (by omega), reset_first_period (law.2.2 i) base.1 base.2 pos old black⟩

private theorem doubleStep {b i T p A} (law : Recurrence b) (pos : 0<p)
    (base : Pair b i T p) (old : T≤A)
    (early : b (i+1) A=true) (late : b (i+2) (A+1)=true) : Pair b (i+2) (T+p+1) p := by
  let r := T+(A-T)%p
  let k := (A-T)/p
  have low : T≤r := by dsimp [r]; omega
  have high : r<T+p := by have := Nat.mod_lt (A-T) pos; dsimp [r]; omega
  have equal : r+k*p=A := by
    have h := Nat.mod_add_div (A-T) p
    rw [Nat.mul_comm p _] at h
    dsimp [r,k]; omega
  have first := period_mul base.2 k r low
  rw [equal,early] at first
  have next := reset_at (law.2.2 i) base.1 base.2 low first.symm
  have second := period_mul next k (r+1) (Nat.le_refl _)
  rw [show r+1+k*p=A+1 by omega,late] at second
  have third := reset_at (law.2.2 (i+1)) (period_mono base.2 (show T≤r+1 by omega)) next
    (Nat.le_refl _) second.symm
  exact ⟨period_mono next (by omega),period_mono third (by omega)⟩

private theorem seed {b i A} (law : Recurrence b) (atEnd : b (i+2) (A+1)=true) :
    ∃ h, h≤2 ∧ b (i+h) A=true := by
  have h := law.2.2 i A
  rw [atEnd] at h
  by_cases one : b i A=true
  · exact ⟨0,by omega,by simpa using one⟩
  by_cases two : b (i+1) A=true
  · exact ⟨1,by omega,two⟩
  refine ⟨2,by omega,?_⟩
  cases c0 : b i A <;> cases c1 : b (i+1) A <;> cases c2 : b (i+2) A <;>
    simp only [c0,c1,c2] at one two h ⊢ <;> trivial

private theorem third_black {b i A} (law : Recurrence b) (start : b i A=true)
    (end2 : b (i+2) (A+1)=true) (end3 : b (i+3) (A+1)=true) : b (i+3) A=true := by
  have h := law.2.2 i A
  have u := law.2.2 (i+1) A
  rw [end2,start] at h
  rw [end3] at u
  cases h1 : b (i+1) A <;> cases h2 : b (i+2) A <;> cases h3 : b (i+3) A <;>
    simp only [h1,h2,h3] at h u ⊢ <;> trivial

private theorem strides {b a T p A} (law : Recurrence b) (pos : 0<p) (base : Pair b a T p) :
    ∀ n, T+n*p≤A → (∀ j,j<n → b (a+j+1) A=true) → Pair b (a+n) (T+n*p) p := by
  intro n
  induction n with
  | zero => simp [base]
  | succ n ih =>
    intro old black
    rw [Nat.succ_mul] at old ⊢
    have prev := ih (by omega) (fun j hj => black j (by omega))
    simpa only [Nat.add_assoc] using single law pos prev (by omega) (black n (by omega))

private theorem triple {b a T p A} (law : Recurrence b) (pos : 0<p) (base : Pair b a T p)
    (point : b (a+1) A=true) : ∀ k, T+k*(2*p+1)≤A →
    (∀ i,a+1≤i → i≤a+3*k+1 → b i (A+1)=true) →
    Pair b (a+3*k) (T+k*(2*p+1)) p ∧ b (a+3*k+1) A=true := by
  intro k
  induction k with
  | zero => simp [base,point]
  | succ k ih =>
    intro old black
    rw [Nat.succ_mul] at old
    have prior := ih (by omega) (fun i lo hi => black i lo (by omega))
    have two := doubleStep law pos prior.1 (by omega) prior.2 (black _ (by omega) (by omega))
    have three := single law pos two (A:=A+1) (by omega) (black _ (by omega) (by omega))
    constructor
    · rw [Nat.succ_mul k (2*p+1)]
      rw [show a+3*(k+1)=(a+3*k+2)+1 by omega,
          show T+(k*(2*p+1)+(2*p+1))=(T+k*(2*p+1)+p+1)+p by omega]
      exact three
    · have third := third_black law prior.2 (black _ (by omega) (by omega)) (black _ (by omega) (by omega))
      rw [show a+3*(k+1)+1=(a+3*k+1)+3 by omega]
      exact third

/-- Uniform cost for a width of 2p clock advances through a simultaneous black interval. -/
def cost (p : Nat) : Nat := (2*p/3)*(2*p+1)+4*p+1

theorem front_white {b a A T p} (law : Recurrence b) (pos : 0<p)
    (left : PeriodFrom (b a) T p) (right : PeriodFrom (b (a+1)) T p)
    (old : T+cost p≤A) : ∃ i,a+1≤i ∧ i≤a+1+2*p ∧ b i A=false := by
  apply Classical.byContradiction
  intro no
  have black (i : Nat) (l : a+1≤i) (r : i≤a+1+2*p) : b i A=true := by
    cases v : b i A with
    | false => exact False.elim (no ⟨i,l,r,v⟩)
    | true => rfl
  let x := A-1
  have now : x+1=A := by dsimp [x,cost] at *; omega
  obtain ⟨h,hh,se⟩ := seed (i:=a+1) (A:=x) law (by rw [now]; exact black _ (by omega) (by omega))
  let m := (2*p-h)/3
  let r := (2*p-h)%3
  have count : h+3*m+r=2*p := by
    have := Nat.mod_add_div (2*p-h) 3
    dsimp [m,r]; omega
  have hm : m≤2*p/3 := by dsimp [m]; omega
  have mr := Nat.mul_le_mul_right (2*p+1) hm
  have hr : r≤2 := by dsimp [r]; omega
  have th := Nat.mul_le_mul_right p hh
  have tr := Nat.mul_le_mul_right p hr
  have fit : T+h*p+m*(2*p+1)+r*p≤x := by dsimp [cost] at old; omega
  have begin := strides law pos (show Pair b a T p from ⟨left,right⟩) h (by omega)
    (fun j hj => black _ (by omega) (by omega))
  have pivot : b (a+h+1) x=true := by rwa [show a+h+1=a+1+h by omega]
  have big := triple law pos begin pivot m (by omega) (fun i l u => by rw [now]; exact black i (by omega) (by omega))
  have tail := strides law pos big.1 r (A:=A) (by omega) (fun j hj => black _ (by omega) (by omega))
  have finish := tail.2 A (by omega)
  let last := a+1+2*p
  have white := black_erodes law black (p-1) last (by dsimp [last]; omega) (by dsimp [last]; omega)
  rw [show p-1+1=p by omega] at white
  have changeSite : a+h+3*m+r+1=last := by dsimp [last]; omega
  rw [changeSite,white,black _ (by dsimp [last]; omega) (by dsimp [last]; omega)] at finish
  contradiction

end Rule30Research.PhysicalReset

end

section

namespace Rule30Research.PhysicalTransfer
open Ruliology.CellularAutomata Rule30AgedLeftDiagonals
private theorem pull_back {f : Nat → Bool} {T p : Nat} (pos : 0<p)
    (two : PeriodFrom f T (2*p)) (eventual : ∃ S, PeriodFrom f S p) : PeriodFrom f T p := by
  obtain ⟨S,h⟩ := eventual
  intro t ht
  let d := (S+1)*(2*p)
  have large : S≤d := by
    have m := Nat.mul_le_mul_left (S+1) (show 1≤2*p by omega)
    dsimp [d]; omega
  have a := period_mul two (S+1) t ht
  have c := period_mul two (S+1) (t+p) (by omega)
  change f (t+d)=f t at a
  change f (t+p+d)=f (t+p) at c
  rw [←c,show t+p+d=(t+d)+p by omega,h _ (by omega),a]

private theorem effective_pair {b} (law : Recurrence b) (L p : Nat) (pos : 0<p)
    (eventual : ∀ j, j≤L+1 → ∃ S, PeriodFrom (b j) S p) (i : Nat) (hi : i≤L) :
    PeriodFrom (b i) ((i+1)*p) p ∧ PeriodFrom (b (i+1)) ((i+1)*p) p := by
  induction i with
  | zero =>
    have zero : PeriodFrom (b 0) 0 1 := fun t _ => law.1 t
    have one : PeriodFrom (b 1) 1 1 := by
      intro t ht
      obtain ⟨k,rfl⟩ : ∃ k,t=k+1 := ⟨t-1,by omega⟩
      rw [law.2.1 (k+1),law.1 k,law.2.1 k]
      cases b 0 k <;> rfl
    constructor
    · intro t ht; simpa using period_mul zero p t (by omega)
    · intro t ht; simpa using period_mul one p t (by omega)
  | succ i ih =>
    obtain ⟨a,c⟩ := ih (by omega)
    have dur : (i+1+1)*p=(i+1)*p+p := Nat.succ_mul _ _
    rw [dur]
    refine ⟨period_mono c (by omega),pull_back pos ?_ (eventual (i+2) (by omega))⟩
    apply Rule30Diagonals.transducer_periodic (F:=fun t x => xor (b i t) (b (i+1) t || x))
    · exact fun t _ => law.2.2 i t
    · intro t ht; funext x; rw [a t ht,c t ht]

/-- The catalogue forward-reset induction only needs two common base clocks;
    the size of their period and their starting date can be supplied separately. -/
private theorem after_pair {b} (law : Recurrence b) {a A T p : Nat} (pos : 0<p)
    (atL : PeriodFrom (b a) T p) (atR : PeriodFrom (b (a+1)) T p)
    (old : T+2*p*p≤A) :
    ∃ i, a+1≤i ∧ i≤a+1+2*p ∧ b i A=false := by
  apply Classical.byContradiction
  intro no
  have black (i : Nat) (lo : a+1≤i) (hi : i≤a+1+2*p) : b i A=true := by
    cases val : b i A with
    | false => exact False.elim (no ⟨i,lo,hi,val⟩)
    | true => rfl
  have pair (j : Nat) (hj : j≤2*p) :
      PeriodFrom (b (a+j)) (T+j*p) p ∧ PeriodFrom (b (a+j+1)) (T+j*p) p := by
    induction j with
    | zero => simpa using And.intro atL atR
    | succ j ih =>
      obtain ⟨l,g⟩ := ih (by omega)
      have mult := Nat.mul_le_mul_right p (show j≤2*p by omega)
      have next := reset_first_period (law.2.2 (a+j)) l g pos
        (show T+j*p≤A by omega) (black (a+j+1) (by omega) (by omega))
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact ⟨period_mono g (by omega),by simpa only [Nat.add_assoc] using next⟩
  let last := a+1+2*p
  have finish := (pair (2*p) (by omega)).2 A old
  have white := black_erodes law black (p-1) last (by dsimp [last]; omega) (by dsimp [last]; omega)
  rw [show p-1+1=p by omega] at white
  change b (a+2*p+1) (A+p)=b (a+2*p+1) A at finish
  rw [show a+2*p+1=last by dsimp [last]; omega,white,black _ (by dsimp [last]; omega) (by dsimp [last]; omega)] at finish
  contradiction


def halves (n : Nat) : Nat := (n+1)/2
def base (n : Nat) : Nat := 18*halves n+2*n-4
def transit (p : Nat) : Nat := min (2*p*p) (PhysicalReset.cost p)
def age (n p : Nat) : Nat := (base n+1)*p+transit p
theorem front_white {b} (law : Recurrence b) (n p A : Nat) (pos : 0<p)
    (period : ∀ i, i≤base n+1 → ∃ S, PeriodFrom (b i) S p) (old : age n p≤A) :
    ∃ i, base n+1≤i ∧ i≤base n+1+2*p ∧ b i A=false := by
  obtain ⟨l,r⟩ := effective_pair law (base n) p pos period (base n) (by omega)
  by_cases small : 2*p*p≤PhysicalReset.cost p
  · exact after_pair law pos l r (by simpa [age,transit,Nat.min_eq_left small] using old)
  · exact PhysicalReset.front_white law pos l r (by simpa [age,transit,Nat.min_eq_right (by omega : PhysicalReset.cost p≤2*p*p)] using old)


end Rule30Research.PhysicalTransfer

end

section

namespace Rule30Research.RootClock
open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals Rule30FourLeftSides

private theorem white_prefix {b} (law : Recurrence b) {k : Nat}
    (init : ∀ i, i < k → b i 0 = false) :
    ∀ t i, i < k → b i t = false := by
  intro t
  induction t with
  | zero => exact init
  | succ t ih =>
    intro i hi
    rcases i with _ | _ | i
    · rw [law.1, ih _ hi]
    · rw [law.2.1, ih 0 (by omega), ih 1 hi]; rfl
    · rw [law.2.2, ih i (by omega), ih (i+1) (by omega), ih (i+2) hi]; rfl

/-- The recurrence starts again exactly at the initial first black coordinate. -/
theorem restart {b} (law : Recurrence b) {k : Nat}
    (init : ∀ i, i < k → b i 0 = false) :
    Recurrence (fun j t => b (k+j) t) := by
  have low := white_prefix law init
  refine ⟨?_, ?_, fun i t => by simpa only [Nat.add_assoc] using law.2.2 (k+i) t⟩
  · intro t; simp only [Nat.add_zero]
    rcases k with _ | _ | k
    · exact law.1 t
    · rw [law.2.1, low t 0 (by omega)]; simp
    · rw [law.2.2, low t k (by omega), low t (k+1) (by omega)]; simp
  · intro t; simp only [Nat.add_zero]
    cases k with
    | zero => exact law.2.1 t
    | succ k => rw [law.2.2, low t k (by omega)]; simp

/-- A black-rooted prefix bound transports to every initial front, with the same onset
if one is available uniformly at every smaller coordinate. -/
theorem transfer {M : Nat} {Q : (Nat → Bool) → Prop}
    (white : Q (fun _ => false))
    (rooted : ∀ a, Recurrence a → a 0 0 = true → ∀ i, i ≤ M → Q (a i))
    {b} (law : Recurrence b) (j : Nat) (hj : j ≤ M) : Q (b j) := by
  classical
  by_cases ex : ∃ k, b k 0 = true
  · have least (w : Nat) : b w 0=true → ∃ k, b k 0=true ∧ ∀ j, j<k → b j 0=false := by
      induction w using Nat.strongRecOn with
      | ind w ih =>
        intro hw
        by_cases earlier : ∃ j, j<w ∧ b j 0=true
        · obtain ⟨j,hj,hb⟩ := earlier
          exact ih j hj hb
        · refine ⟨w,hw,fun j hj => ?_⟩
          cases hb : b j 0 with
          | false => rfl
          | true => exact (earlier ⟨j,hj,hb⟩).elim
    obtain ⟨w,hw⟩ := ex
    obtain ⟨k,first,low⟩ := least w hw
    by_cases near : j < k
    · have eq : b j = fun _ => false := funext (fun t => white_prefix law low t j near)
      rwa [eq]
    · have r := rooted (fun i t => b (k+i) t) (restart law low) (by simpa using first)
          (j-k) (by omega)
      simpa only [show k+(j-k)=j by omega] using r
  · have low (i : Nat) (_ : i < j+1) : b i 0 = false := by
      cases h : b i 0 with
      | false => rfl
      | true => exact False.elim (ex ⟨i,h⟩)
    have eq : b j = fun _ => false := funext (fun t => white_prefix law low t j (by omega))
    rwa [eq]

def Covered (M P : Nat) : Prop :=
  (M ≤ 28 ∧ P = 4) ∨ (M ≤ 399 ∧ P = 8) ∨ (M ≤ 87866 ∧ P = 16)

private theorem four_clock {v M P j}
    (which : v=A0 ∨ v=A1 ∨ v=B0 ∨ v=B1) (cover : Covered M P)
    (hj : j ≤ M) (t : Nat) : Sp v j (t+P) = Sp v j t := by
  have small (hj' : j ≤ 53207) (u : Nat) : Sp v j u = Sp A0 j u := by
    have eqA := low_of_phase A0_return A1_return low_A1 j u (by omega)
    have eqB := low_of_phase A0_return B0_return low_B0 j u (by omega)
    have eqB' := low_of_phase B0_return B1_return low_B1 j u (by omega)
    rcases which with rfl | rfl | rfl | rfl
    · rfl
    · exact eqA
    · exact eqB
    · exact eqB'.trans eqB
  rcases cover with ⟨n,rfl⟩ | ⟨n,rfl⟩ | ⟨_,rfl⟩
  · rw [small (by omega) (t+4), small (by omega) t]
    exact (strip_shift per28 anti28).1 j (by omega) t
  · rw [small (by omega) (t+8), small (by omega) t]
    exact (strip_shift per399 anti399).1 j (by omega) t
  · rcases which with rfl|rfl|rfl|rfl
    · simpa using Sp_add_mul A0_return j t 1
    · simpa using Sp_add_mul A1_return j t 1
    · simpa using Sp_add_mul B0_return j t 1
    · simpa using Sp_add_mul B1_return j t 1

theorem arbitrary_clock {b} (law : Recurrence b) {M P : Nat} (cover : Covered M P)
    (j : Nat) (hj : j ≤ M) : ∃ T, PeriodFrom (b j) T P := by
  apply transfer (Q := fun f => ∃ T, PeriodFrom f T P) (M:=M) ⟨0, fun _ _ => rfl⟩ _ law j hj
  intro d hd h0 i hi
  obtain ⟨s, align⟩ := classification hd h0
  have applyStrip (v : Nat) (which : v=A0 ∨ v=A1 ∨ v=B0 ∨ v=B1)
      (h : Aligned d v s 87866) : ∃ T, PeriodFrom (d i) T P := by
    have cap : M ≤ 87866 := by rcases cover with h|h|h <;> omega
    obtain ⟨T, eq⟩ := h i (by omega)
    refine ⟨T+s,fun t ht => ?_⟩
    obtain ⟨u,hu⟩ : ∃ u, t=u+s := ⟨t-s,by omega⟩
    rw [hu,show u+s+P=(u+P)+s by omega,eq (u+P) (by omega),eq u (by omega)]
    exact four_clock which cover hi u
  rcases align with a|a|a|a
  · exact applyStrip A0 (by simp) a
  · exact applyStrip A1 (by simp) a
  · exact applyStrip B0 (by simp) a
  · exact applyStrip B1 (by simp) a

end Rule30Research.RootClock

end

section

namespace Rule30Research.ClockRun
open Ruliology.CellularAutomata Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30Realization
open Rule30Research Horizontal PhysicalTransfer

/-- A clock for this single front suffices. Each coordinate may have its own
initial settling time. Source age and the remaining physical depth are charged separately. -/
theorem transfer {x : Int → Bool} {lo i : Int} (left : ∀ t, t<lo → x t=false)
    (head : x lo=true) {a L m k p : Nat} (hk : 0<k) (hp : 0<p)
    (depth : (m:Int)=(a:Int)+i-lo)
    (clock : ∀ j, j≤base (2*k)+1 → ∃ S, PeriodFrom (Ld x lo j) S p)
    (age_ok : age (2*k) p+11*k≤a) (reach : 22*k-1+2*p≤m)
    (run : ∀ j, j<L → evol x (a+j) i=false) : 5*L+44*k≤5*m+14 := by
  have base_eq : base (2*k)=22*k-4 := by unfold base halves; omega
  have hsize : 2≤22*k-1 := by omega
  have small : (22*k-1-2)/5<a := by omega
  have gap : ¬Row (Ld x lo) a (22*k-1) m false := by
    apply white_exclusion (Ld_recurrence left) (by simpa [Ld,evol] using head)
      (z:=base (2*k)+1) (w:=2*p) (T:=age (2*k) p) (by omega) (by omega)
      (by omega) (by omega)
    intro s hs black
    obtain ⟨j,hj,hj',w⟩ := front_white (Ld_recurrence left) (2*k) p s hp clock hs
    rw [black _ hj hj'] at w
    contradiction
  have h := TemporalBudget.linked left head a L m (22*k-1) depth hsize (by omega) small gap run
  omega

/-- The four-side classification supplies a positive proportional margin for a
finite band of ages, followed by a fixed credit that persists for all later ages. -/
theorem classified {x : Int → Bool} {lo i : Int} (left : ∀ t, t<lo → x t=false)
    (head : x lo=true) {a L m k : Nat} (hk : 0<k) (cap : k≤3994)
    (depth : (m:Int)=(a:Int)+i-lo) (age_ok : 363*k+347≤a) (reach : 22*k+31≤m)
    (run : ∀ j, j<L → evol x (a+j) i=false) : 5*L+44*k≤5*m+14 := by
  have base_eq : base (2*k)=22*k-4 := by unfold base halves; omega
  apply transfer left head hk (p:=16) (by decide) depth _ _ (by omega) run
  · apply RootClock.arbitrary_clock (Ld_recurrence left)
    exact Or.inr (Or.inr ⟨by omega,rfl⟩)
  · unfold age
    have ht : transit 16 = 395 := by decide
    rw [base_eq,ht]
    omega

theorem singleton_classified {a L : Nat} (age_ok : 1450169≤a)
    (run : ∀ j, j<L → Rule30Jen.cell (a+j) 0=false) : L+35145≤a := by
  have left : ∀ t : Int, t<0 → seed t=false := fun _ h => decide_eq_false (by omega)
  have h := classified (x:=seed) (i:=0) (m:=a) (a:=a) (L:=L) (k:=3994) left (by decide)
    (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun j hj => by rw [evol_seed]; exact run j hj)
  omega

/-- The actual minimal clock, or any eventual common prefix clock, must pay
this lower bound if the singleton has a near-maximal white run. -/
theorem inverse {a L k p : Nat} (hk : 0<k) (hp : 0<p)
    (tight : 5*(a-L)+14<44*k)
    (clock : ∀ j, j≤base (2*k)+1 → ∃ S, PeriodFrom (Ld seed 0 j) S p)
    (run : ∀ j, j<L → Rule30Jen.cell (a+j) 0=false) :
    a<(22*k-3)*p+2*(p*p)+11*k := by
  have z : base (2*k)+1 = 22*k-3 := by unfold base halves; omega
  have head : seed 0=true := by decide
  have left : ∀ t : Int, t<0 → seed t=false := fun _ h => decide_eq_false (by omega)
  have part : 22*k-3≤(22*k-3)*p := by
    have h := Nat.mul_le_mul_left (22*k-3) hp
    simpa using h
  have sq : p≤p*p := by simpa using Nat.mul_le_mul_left p hp
  have tail : transit p≤2*(p*p) := by rw [←Nat.mul_assoc]; exact Nat.min_le_left _ _
  refine Nat.lt_of_not_ge fun bad => ?_
  have h := transfer (a:=a) (L:=L) (m:=a) (i:=0) left head hk hp (by omega) clock
    (by unfold age; rw [z]; omega) (by omega)
    (fun j hj => by rw [evol_seed]; exact run j hj)
  omega

end Rule30Research.ClockRun

end

section

namespace Rule30Research.WhiteSite
open Ruliology.CellularAutomata Rule30AgedLeftDiagonals
theorem recurrent_copy {b} (law : Recurrence b) :
    ∃ d : Nat → Nat → Bool, Recurrence d ∧
      (∀ m i, i≤m → ∀ t, d i t=b i (t+2^m)) ∧
      (∀ m i, i≤m → PeriodFrom (d i) 0 (2^m)) ∧
      (∀ i t, 2^i-1≤t → d i t=b i t) := by
  let d := fun i t => b i (t+2^i)
  have align (m i : Nat) (le : i≤m) (t : Nat) : d i t=b i (t+2^m) := by
    obtain ⟨k,rfl⟩ : ∃ k,m=i+k := ⟨m-i,by omega⟩
    have cmp := Nat.pow_le_pow_right (show 0<2 by omega) (show i≤i+k by omega)
    have positive : 0<(2:Nat)^i := Nat.two_pow_pos _
    have per := uniform_period law i
    have a := period_mul per (2^k) (t+2^i) (by omega)
    have c := per (t+2^(i+k)) (by omega)
    rw [Nat.mul_comm (2^k),←Nat.pow_add] at a
    dsimp [d]
    rw [←a,show t+2^i+2^(i+k)=t+2^(i+k)+2^i by omega,c]
  refine ⟨d,⟨?_,?_,?_⟩,align,?_,fun i t ht => uniform_period law i t ht⟩
  · intro t
    rw [align 0 0 (by omega),align 0 0 (by omega),
      show t+1+2^0=(t+2^0)+1 by omega,law.1]
  · intro t
    rw [align 1 1 (by omega),align 1 0 (by omega),align 1 1 (by omega),
      show t+1+2^1=(t+2^1)+1 by omega,law.2.1]
  · intro i t
    simp only [align (i+2) _ (show i+2≤i+2 by omega),
      align (i+2) _ (show i≤i+2 by omega),align (i+2) _ (show i+1≤i+2 by omega),
      show t+1+2^(i+2)=(t+2^(i+2))+1 by omega,law.2.2]
  · intro m i le t _
    obtain ⟨k,rfl⟩ : ∃ k,m=i+k := ⟨m-i,by omega⟩
    have positive : 0<(2:Nat)^i := Nat.two_pow_pos _
    have a := period_mul (uniform_period law i) (2^k) (t+2^i) (by omega)
    rw [Nat.mul_comm (2^k),←Nat.pow_add] at a
    simpa only [d,show t+2^(i+k)+2^i=t+2^i+2^(i+k) by omega] using a


end Rule30Research.WhiteSite

end

section

namespace Rule30Research.EvenGapKernel
open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals Rule30RelaxedWindows Rule30FirstLossBounds

set_option maxRecDepth 250000
set_option maxHeartbeats 3200000

private theorem certificate24 : pairedGapExclude 24 12 5 0 0 = true := by decide +kernel

theorem exclude24 {d : Nat → Nat → Bool} (law : Recurrence d) (clocks : PrefixClocks d)
    {a e b} (loss : FirstLoss d a e) (next : NextWhite d a b) : b-a ≠ 24 :=
  pairedGapExclude_sound law clocks certificate24 (Nat.zero_le _) loss next

private theorem certificate26 : pairedGapExclude 26 10 2 2 0 = true := by decide +kernel

theorem exclude26 {d : Nat → Nat → Bool} (law : Recurrence d) (clocks : PrefixClocks d)
    {a e b} (loss : FirstLoss d a e) (next : NextWhite d a b) : b-a ≠ 26 :=
  pairedGapExclude_sound law clocks certificate26 (Nat.zero_le _) loss next

theorem gap_ge28 {d : Nat → Nat → Bool} (law : Recurrence d) (clocks : PrefixClocks d)
    {a e b} (he : 12 ≤ e) (loss : FirstLoss d a e) (next : NextWhite d a b) : a+28 ≤ b := by
  have low := firstLoss_gap_ge_23_of_two_le law clocks (show 2 ≤ e by omega) loss next
  have h24 := exclude24 law clocks loss next
  have h26 := exclude26 law clocks loss next
  by_cases odd : (b-a)%2=1
  · have bound := odd_gap_ge_two_mul_add_five law clocks loss next odd
    omega
  · omega

end Rule30Research.EvenGapKernel

end

section

namespace Rule30Research.WhiteSite28
open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals Rule30RelaxedWindows
open _root_.Ruliology.CellularAutomata.Rule30RecurrentStrip (Clock)

private theorem rewind {f : Nat → Bool} {p T q} (pos : 0<q)
    (full : PeriodFrom f 0 q) (eventual : PeriodFrom f T p) : PeriodFrom f 0 p := by
  intro t _
  have big : T≤(T+1)*q := by
    have h := Nat.mul_le_mul_left (T+1) pos
    omega
  have a := period_mul full (T+1) t (by omega)
  have b := period_mul full (T+1) (t+p) (by omega)
  rw [←b,show t+p+(T+1)*q=(t+(T+1)*q)+p by omega,eventual _ (by omega),a]

private theorem divides {d m p q} (hp : 0<p) (cp : Clock d m p)
    (least : ∀ r, 0<r → Clock d m r → p≤r) (cq : Clock d m q) : p∣q := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : q%p=0
  · exact hz
  · have small : Clock d m (q%p) := by
      intro i hi t _
      have eq := period_mul (cp i hi) (q/p) (t+q%p) (by omega)
      have split : q%p+q/p*p=q := by simpa [Nat.mul_comm] using Nat.mod_add_div q p
      rw [Nat.add_assoc,split] at eq
      exact eq.symm.trans (cq i hi t (by omega))
    have low := least _ (by omega) small
    have high := Nat.mod_lt q hp
    omega

private theorem firstBetween {d a m} (lt : a<m) (last : White d m) :
    ∃ b, b≤m ∧ NextWhite d a b := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases other : ∃ i, a<i ∧ i<m ∧ White d i
    · obtain ⟨i,l,r,h⟩ := other
      obtain ⟨b,early,first⟩ := ih i r l h
      exact ⟨b,by omega,first⟩
    · exact ⟨m,by omega,lt,last,fun i l r h => other ⟨i,l,r,h⟩⟩

private theorem lossAt {d m e} (law : Recurrence d) (clocks : PrefixClocks d)
    (hm : 1≤m) (prior : Clock d m (2^e))
    (least : ∀ q,0<q → Clock d m q → 2^e≤q)
    (bad : ¬PeriodFrom (d (m+1)) 0 (2^e)) : FirstLoss d m e := by
  let p : Nat := 2^e
  let x := d (m+1)
  have recStep (t : Nat) : x (t+1)=xor (d (m-1) t) (d m t || x t) := by
    simpa [x,show m-1+1=m by omega,show m-1+2=m+1 by omega] using law.2.2 (m-1) t
  have left (t : Nat) : d (m-1) (t+p)=d (m-1) t := prior _ (by omega) _ (by omega)
  have mid (t : Nat) : d m (t+p)=d m t := prior _ (by omega) _ (by omega)
  have ne (t : Nat) : x (t+p)≠x t := by
    intro eq
    have future (v : Nat) : x (t+v+p)=x (t+v) := by
      induction v with
      | zero => simpa using eq
      | succ v ih =>
        rw [show t+(v+1)+p=(t+v+p)+1 by omega,show t+(v+1)=t+v+1 by omega,
          recStep,recStep,left,mid,ih]
    obtain ⟨q,hq,cp⟩ := clocks (m+1)
    apply bad
    apply rewind hq (cp _ (Nat.le_refl _)) (T:=t)
    intro u hu
    simpa only [show t+(u-t)=u by omega,x] using future (u-t)
  have white (t : Nat) : d m t=false := by
    cases h : d m t with
    | false => rfl
    | true =>
      apply False.elim (ne (t+1) ?_)
      rw [show t+1+p=(t+p)+1 by omega,recStep,recStep,left,mid,h]
      simp
  exact ⟨prior,least,white,fun t => by
    have diff := ne t
    change x (t+p)=!(x t)
    cases hx : x t <;> cases hy : x (t+p) <;> simp [hx,hy] at diff ⊢⟩

private def spent (k : Nat) : Nat :=
  if k=0 then 0 else if k=1 then 5 else if k≤10 then 26+23*(k-2)
  else if k=11 then 235 else 28*k-74

private theorem cost {d a b k} (law : Recurrence d) (clocks : PrefixClocks d)
    (loss : FirstLoss d a k) (next : NextWhite d a b) : spent (k+1) ≤ spent k + (b-a) := by
  obtain ⟨h5,h21,h23⟩ := Rule30FirstLossBounds.firstLoss_gap_bounds law clocks loss next
  have e24 := EvenGapKernel.exclude24 law clocks loss next
  have e26 := EvenGapKernel.exclude26 law clocks loss next
  have odd := Rule30FirstLossBounds.odd_gap_ge_two_mul_add_five law clocks loss next
  have h25 : 10≤k → a+25≤b := by
    intro hk
    have h := h23 (by omega)
    by_cases o : (b-a)%2=1
    · have := odd o; omega
    · omega
  have h27 : 11≤k → a+27≤b := by
    intro hk
    have h := h25 (by omega)
    by_cases o : (b-a)%2=1
    · have := odd o; omega
    · omega
  have h28 := fun (hk : 12≤k) => EvenGapKernel.gap_ge28 law clocks hk loss next
  unfold spent
  rcases (show k=0 ∨ k=1 ∨ (2≤k ∧ k≤9) ∨ k=10 ∨ k=11 ∨ 12≤k by omega) with h|h|⟨h,i⟩|h|h|h <;> simp (disch := omega) only [ite_eq_left,ite_eq_right] <;> omega

private def Trace (d : Nat → Nat → Bool) (m e : Nat) : Prop :=
  Clock d m (2^e) ∧ (∀ q,0<q → Clock d m q → 2^e≤q) ∧
  (e=0 ∨ ∃ a, a<m ∧ spent (e-1)≤a ∧ FirstLoss d a (e-1))

private theorem start {d} (law : Recurrence d) (clocks : PrefixClocks d) : Trace d 1 0 := by
  have h1 : PeriodFrom (d 1) 1 1 := by
    intro t ht
    obtain ⟨k,rfl⟩ : ∃ k, t=k+1 := ⟨t-1,by omega⟩
    rw [law.2.1 (k+1),law.1 k,law.2.1 k]
    cases d 0 k <;> rfl
  obtain ⟨q,hq,cq⟩ := clocks 1
  refine ⟨?_,fun q h _ => h,Or.inl rfl⟩
  intro i hi
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact fun t _ => law.1 t
  · exact rewind hq (cq 1 (by omega)) h1

private theorem extendTrace {d m e} (law : Recurrence d) (clocks : PrefixClocks d)
    (hm : 1≤m) (tr : Trace d m e) : ∃ k, Trace d (m+1) k := by
  obtain ⟨prior,least,record⟩ := tr
  by_cases inherit : PeriodFrom (d (m+1)) 0 (2^e)
  · refine ⟨e,?_,fun q h cq => least q h (fun i hi => cq i (by omega)),?_⟩
    · intro i hi
      by_cases last : i=m+1
      · simpa only [last] using inherit
      · exact prior i (by omega)
    · rcases record with z|⟨a,l,r,loss⟩
      · exact Or.inl z
      · exact Or.inr ⟨a,by omega,r,loss⟩
  · have loss := lossAt law clocks hm prior least inherit
    have gap : spent (e+1-1)≤m := by
      change spent e≤m
      rcases record with zero|⟨a,l,r,previous⟩
      · simp [zero,spent]
      · by_cases ez : e=0
        · simp [ez,spent]
        · obtain ⟨b,within,next⟩ := firstBetween l loss.white
          have h := cost law clocks previous next
          rw [show e-1+1=e by omega] at h
          omega
    refine ⟨e+1,?_,?_,Or.inr ⟨m,by omega,gap,by simpa using loss⟩⟩
    · intro i hi
      rw [Nat.pow_succ, Nat.mul_comm]
      by_cases last : i=m+1
      · subst i; intro t _
        rw [show t+2*2^e=t+2^e+2^e by omega,loss.flip,loss.flip]; simp
      · exact period_double (prior i (by omega))
    · intro q hq cq
      have kept : Clock d m q := fun i hi => cq i (by omega)
      obtain ⟨k,hk⟩ := divides (Nat.two_pow_pos _) prior least kept
      by_cases large : 2≤k
      · have le := Nat.mul_le_mul_left (2^e) large
        simpa only [Nat.pow_succ,←hk] using le
      · have one : k=1 := by
          cases k with
          | zero => simp at hk; omega
          | succ k => omega
        rw [one,Nat.mul_one] at hk
        subst q
        exact False.elim (inherit (cq _ (by omega)))

/-- The prefix clock pays each earlier loss interval using the full set of checked gap costs. -/
theorem public_prefix_clock {d} (law : Recurrence d) (clocks : PrefixClocks d) (L : Nat) :
    Clock d (L+1) (2^(1+(L+74)/28)) := by
  have all (k : Nat) : ∃ e, Trace d (k+1) e := by
    induction k with
    | zero => exact ⟨0,start law clocks⟩
    | succ k ih =>
      obtain ⟨e,tr⟩ := ih
      exact extendTrace law clocks (by omega) tr
  obtain ⟨e,period,_,recStep⟩ := all L
  have le : e≤1+(L+74)/28 := by
    rcases recStep with h|⟨a,lt,sep,_⟩
    · omega
    · unfold spent at sep
      rcases (show e-1=0 ∨ e-1=1 ∨ (2≤e-1 ∧ e-1≤10) ∨ e-1=11 ∨ 12≤e-1 by omega) with h|h|⟨h,i⟩|h|h <;> simp (disch := omega) only [ite_eq_left,ite_eq_right] at sep <;> omega
  intro i hi t ht
  have eq := period_mul (period i hi) (2^(1+(L+74)/28-e)) t ht
  rwa [Nat.mul_comm,←Nat.pow_add,show e+(1+(L+74)/28-e)=1+(L+74)/28 by omega] at eq


end Rule30Research.WhiteSite28

end

section

namespace Rule30Research.ClockRun
open Ruliology.CellularAutomata Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30Realization
open Rule30Research PhysicalTransfer

private theorem enough_clock {b} (law : Recurrence b) (z c : Nat)
    (bound : 1+(z+74)/28≤c) :
    ∀ j, j≤z+1 → ∃ S, PeriodFrom (b j) S (2^c) := by
  obtain ⟨d,lawD,_,prefixes,late⟩ := WhiteSite.recurrent_copy law
  have pat := WhiteSite28.public_prefix_clock lawD
    (fun m => ⟨2^m,Nat.two_pow_pos _,prefixes m⟩) z
  intro j hj
  refine ⟨2^j-1,fun t ht => ?_⟩
  rw [←late j (t+2^c) (Nat.le_trans ht (Nat.le_add_right t _)),←late j t ht]
  have eq := period_mul (pat j hj) (2^(c-(1+(z+74)/28))) t (by omega)
  rwa [←Nat.pow_add,show c-(1+(z+74)/28)+(1+(z+74)/28)=c by omega] at eq

private theorem small_depth {c : Nat} (hc : 8≤c) : 28*c≤2^c := by
  obtain ⟨t,rfl⟩ : ∃ t, c=8+t := ⟨c-8,by omega⟩
  clear hc
  induction t with
  | zero => decide
  | succ t ih => rw [show 8+(t+1)=(8+t)+1 by omega,Nat.pow_succ]; omega

/-- A logarithmic white-run margin at every fixed site, whenever the left
light-cone depth is at least the source age. -/
theorem gap28 {x : Int → Bool} {lo i : Int} (left : ∀ t, t<lo → x t=false)
    (head : x lo=true) {a L m : Nat} (depth : (m:Int)=(a:Int)+i-lo)
    (hmin : 262144≤a) (reached : a≤m)
    (run : ∀ j, j<L → evol x (a+j) i=false) : 5*L+28*a.log2≤5*m+282 := by
  let c := (a.log2-2)/2
  let k := (28*c-71)/22
  let p := 2^c
  have hl : 18≤a.log2 := (Nat.le_log2 (by omega)).2 (by simpa using hmin)
  have hc : 8≤c := by dsimp [c]; omega
  have hk : 0<k := by dsimp [k]; omega
  have bound : 22*k+71≤28*c := by dsimp [k]; omega
  have dec : 56*c≤44*k+184 := by dsimp [k]; omega
  have hp : 0<p := Nat.two_pow_pos _
  have hz : base (2*k)=22*k-4 := by unfold base halves; omega
  have budget : 1+(base (2*k)+74)/28≤c := by omega
  have high := small_depth hc
  change 28*c≤p at high
  have time := (Nat.le_log2 (show a≠0 by omega)).1 (show 2+(c+c)≤a.log2 by dsimp [c]; omega)
  rw [Nat.pow_add,Nat.pow_add] at time
  change 4*(p*p)≤a at time
  have size : base (2*k)+1≤p := by omega
  have part := Nat.mul_le_mul_right p size
  have sq : p≤p*p := by
    have hh := Nat.mul_le_mul_left p hp
    simpa using hh
  have total : age (2*k) p + 11*k ≤ a := by
    have tail : transit p≤2*(p*p) := by
      rw [←Nat.mul_assoc]
      exact Nat.min_le_left _ _
    unfold age
    omega
  have h := transfer left head hk hp depth (enough_clock (Ld_recurrence left) _ c budget) total
    (by omega) run
  dsimp [c] at dec
  omega

end Rule30Research.ClockRun

end

open Rule30AgedLeftDiagonals Rule30FiniteDiagonals Rule30Realization Rule30Research.PhysicalTransfer Rule30Research.Horizontal


open Ruliology.CellularAutomata Rule30Realization Rule30Prize Rule30CenterRuns
open Rule30Research
theorem half_reached_white {x : Int → Bool} {lo i : Int} (left : ∀ p, p<lo → x p=false)
    (head : x lo=true) (a L m : Nat) (depth : (m:Int)=(a:Int)+i-lo)
    (age : 4096≤a) (reach : a≤2*m) (run : ∀ j, j<L → evol x (a+j) i=false) :
    5*L+Nat.log2 a≤5*m+16 := by
  apply TemporalBudget.logarithmic <;> assumption
theorem source_clock_run {x : Int → Bool} {lo i : Int} (left : ∀ t, t<lo → x t=false)
    (head : x lo=true) {a L m k p : Nat} (hk : 0<k) (hp : 0<p)
    (depth : (m:Int)=(a:Int)+i-lo)
    (clock : ∀ j, j≤base (2*k)+1 → ∃ S, PeriodFrom (Ld x lo j) S p)
    (age_ok : age (2*k) p+11*k≤a) (reach : 22*k-1+2*p≤m)
    (run : ∀ j, j<L → evol x (a+j) i=false) : 5*L+44*k≤5*m+14 := by
  apply ClockRun.transfer <;> assumption
theorem classified_run {x : Int → Bool} {lo i : Int} (left : ∀ t, t<lo → x t=false)
    (head : x lo=true) {a L m k : Nat} (hk : 0<k) (cap : k≤3994)
    (depth : (m:Int)=(a:Int)+i-lo) (age_ok : 363*k+347≤a) (reach : 22*k+31≤m)
    (run : ∀ j, j<L → evol x (a+j) i=false) : 5*L+44*k≤5*m+14 := by
  apply ClockRun.classified <;> assumption
theorem permanent_gap {a L : Nat} (age_ok : 1450169≤a)
    (run : ∀ j, j<L → Rule30Jen.cell (a+j) 0=false) : L+35145≤a := by
  apply ClockRun.singleton_classified <;> assumption
theorem inverse_clock {a L k p : Nat} (hk : 0<k) (hp : 0<p)
    (tight : 5*(a-L)+14<44*k)
    (clock : ∀ j, j≤base (2*k)+1 → ∃ S, PeriodFrom (Ld seed 0 j) S p)
    (run : ∀ j, j<L → Rule30Jen.cell (a+j) 0=false) :
    a<(22*k-3)*p+2*(p*p)+11*k := by
  apply ClockRun.inverse <;> assumption

/-- Terminal black dates in the actual singleton centre, including a black final date. -/
theorem last_black_classified {N b : Nat} (hN : 2900340 ≤ N) (hbN : b<N)
    (_hb : center b=true) (tail : ∀ t, b<t → t<N → center t=false) :
    N+35143 ≤ 2*b := by
  by_cases he : b+1=N
  · omega
  · have hr (i : Nat) (hi : i<N-(b+1)) : center (b+1+i)=false :=
      tail _ (by omega) (by omega)
    have coarse := white_run_le' (b+1) (N-(b+1)) (by omega) hr
    have h := ClockRun.singleton_classified (a:=b+1) (L:=N-(b+1)) (by omega) hr
    omega


theorem strong_logarithmic {x : Int → Bool} {lo i : Int} (left : ∀ t, t<lo → x t=false)
    (head : x lo=true) {a L m : Nat} (depth : (m:Int)=(a:Int)+i-lo)
    (hmin : 262144≤a) (reached : a≤m)
    (run : ∀ j, j<L → evol x (a+j) i=false) : 5*L+28*a.log2≤5*m+282 := by
  apply ClockRun.gap28 <;> assumption

end Ruliology.CellularAutomata.Rule30ClockBudgetMargins
