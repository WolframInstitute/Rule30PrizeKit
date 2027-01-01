module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30Rule210Clock
public import Ruliology.CellularAutomata.Rule30CheckerboardNormalForm

/-!
# Rule 30: of the symmetric starts `1`, `101`, `10101`, … at most one repeats in the middle

* `alternating_center`: let the start be `1 0 1 0 … 0 1`, with black cells at `-i, -i + 2, …, i` and white elsewhere. For at
  most one `i ≥ 0` the center column is eventually periodic (any period, any starting time). So at least one of the two starts
  `1` (the single black cell of the Rule 30 Prize) and `101` has a center that never repeats, and all but one
  of the whole family.
* `one_column`: the same for every row `x` with a leftmost black cell whose last black cell has a white left
  neighbor: put `i` stripes `0 1` behind it. The rows with `0, 1, 2, …` stripes all repeat in the same column, if they
  repeat at all, while their middles are different cells. So at most one of them repeats in its own middle.
* `stripes_same`: the reason. At tick `t` the row with stripes and the row without agree at all cells `p < e + t`,
  where `e` is the last black cell of `x`; the left side of `x` may be infinite. The difference runs away to the right.
* `alternating_rule90`: under rule 90 each of these starts has a center that is white from tick 1 on.

**Method.** The row with stripes and the row without have the same checkerboard completion, so
`Rule30CheckerboardNormalForm.fiber_agree_halfline` applies. This uses the OR: a black cell hides its right neighbor. Under
rules 90 and 150 nothing is hidden, and all these starts do repeat in the middle, by symmetry. With equal columns, Jen's
theorem leaves one column for the whole family.

**What this does not show.** It does not say which of the starts is the exception, if there is one; so it decides
nothing about the single black cell. In terms of the single black cell it says that at most one of its columns
`0, 1, 2, …` repeats.

**Related work.** That at most one column is eventually periodic is Jen's theorem (`Rule30FiniteConfigs.periodic_column_unique`).
That stripes at the right end do not change the columns further left is known: `Rule30CheckerboardNormalForm` (bair82; for the
single black cell `fiber_singleton_center_eq`) and `Rule30StripeMeeting` (Troy Lowry). New here is only the
combination of the two.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AlternatingStarts
open Rule30Jen Rule30Realization
open Rule30Rule210Clock (run90)
open Rule30CheckerboardNormalForm (HasRightTip complete phaseAt cb fiber_agree_halfline)

/-- `i` black cells added to the row `x`, at `e + 2, e + 4, …, e + 2 * i`. -/
def stripes (x : Int → Bool) (e : Int) : Nat → Int → Bool
  | 0 => x
  | i + 1 => fun p => stripes x e i p || decide (p = e + 2 * ((i + 1 : Nat) : Int))

/-- **Any number of stripes.** If the last black cell `e` of `x` has a white left neighbor, then `x` with
`i` more stripes has the same cells `p < e + t` at every tick `t`: both rows have the same checkerboard completion. -/
theorem stripes_same {x : Int → Bool} {e : Int} (h0 : x (e - 1) = false) (h1 : x e = true)
    (h2 : ∀ p, e < p → x p = false) (i t : Nat) (p : Int) (hp : p < e + t) :
    evol (stripes x e i) t p = evol x t p := by
  have form : ∀ (i : Nat) (p : Int),
      stripes x e i p = (x p || decide (e < p ∧ p ≤ e + 2 * i ∧ (p - e) % 2 = 0)) := by
    intro i
    induction i with
    | zero => intro p; rw [decide_eq_false (by omega), Bool.or_false]; rfl
    | succ i ih =>
      intro p
      simp only [stripes, ih, Bool.or_assoc]
      rw [← Bool.decide_or]
      exact congrArg _ (decide_eq_decide.2 (by omega))
  have tip : HasRightTip (stripes x e i) (e + 2 * i) := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [form]
      by_cases c : i = 0
      · subst c; rw [show e + 2 * ((0 : Nat) : Int) = e by omega, h1]; rfl
      · rw [decide_eq_true (by omega), Bool.or_true]
    · rw [form, h2 p (by omega), decide_eq_false (by omega)]; rfl
  have before : stripes x e i (e + 2 * i - 1) = false := by
    rw [form, decide_eq_false (by omega), Bool.or_false]
    by_cases c : i = 0
    · subst c; rwa [show e + 2 * ((0 : Nat) : Int) - 1 = e - 1 by omega]
    · exact h2 _ (by omega)
  have ph : phaseAt (stripes x e i) (e + 2 * i) = phaseAt x e := by
    rw [phaseAt, phaseAt, before, h0]
    exact congrArg _ (decide_eq_decide.2 (by omega))
  refine fiber_agree_halfline tip ⟨h1, h2⟩ ?_ t p (by omega)
  funext p
  rw [complete, complete, ph, form]
  have board : ∀ p, cb (phaseAt x e) p = decide ((p - e) % 2 = 0) := by
    intro p
    rw [cb, phaseAt, h0, Bool.false_xor]
    by_cases a : (e - 1) % 2 = 0 <;> by_cases b : p % 2 = 0
    · rw [decide_eq_true a, decide_eq_true b, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_true a, decide_eq_false b, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false a, decide_eq_true b, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false a, decide_eq_false b, decide_eq_false (by omega)]; rfl
  by_cases c1 : p < e
  · rw [ite_eq_left (by omega), ite_eq_left c1, decide_eq_false (by omega), Bool.or_false]
  rw [ite_eq_right c1, board]
  by_cases c2 : p < e + 2 * i
  · rw [ite_eq_left c2]
    by_cases c3 : p = e
    · subst c3; rw [h1]; simp
    · rw [h2 p (by omega), Bool.false_or]; exact decide_eq_decide.2 (by omega)
  · rw [ite_eq_right c2]

/-- Sequences that agree from some time on are both eventually periodic or both not. -/
theorem eventually_iff {f g : Nat → Bool} (T : Nat) (h : ∀ t, T ≤ t → f t = g t) :
    EventuallyPeriodic f ↔ EventuallyPeriodic g := by
  have one : ∀ {f g : Nat → Bool}, (∀ t, T ≤ t → f t = g t) → EventuallyPeriodic f → EventuallyPeriodic g := by
    intro f g h ⟨S, P, hP, hp⟩
    refine ⟨S + T, P, hP, fun t ht => ?_⟩
    rw [← h t (by omega), ← h (t + P) (by omega)]
    exact hp t (by omega)
  exact ⟨one h, one fun t ht => (h t ht).symm⟩

/-- Stripes do not change which column repeats. -/
theorem stripes_repeats {x : Int → Bool} {e : Int} (h0 : x (e - 1) = false) (h1 : x e = true)
    (h2 : ∀ p, e < p → x p = false) (i : Nat) (c : Int) :
    (EventuallyPeriodic fun t => evol (stripes x e i) t c) ↔ EventuallyPeriodic fun t => evol x t c :=
  eventually_iff (c - e + 1).toNat fun t ht => stripes_same h0 h1 h2 i t c (by omega)

/-- **All but at most one.** Let the row `x` have its leftmost black cell at `lo` and its last one at `e`,
with a white left neighbor. If `x` with `i` stripes repeats in column `c` and `x` with `j` stripes in
column `d`, then `c = d`. So of the rows with `0, 1, 2, …` stripes at most one repeats in its own middle,
since each stripe moves the middle by one cell. -/
theorem one_column {x : Int → Bool} {lo e : Int} (hlo : x lo = true) (hw : ∀ p, p < lo → x p = false)
    (h0 : x (e - 1) = false) (h1 : x e = true) (h2 : ∀ p, e < p → x p = false) {i j : Nat} {c d : Int}
    (hc : EventuallyPeriodic fun t => evol (stripes x e i) t c)
    (hd : EventuallyPeriodic fun t => evol (stripes x e j) t d) : c = d :=
  Rule30FiniteConfigs.periodic_column_unique hlo hw c d ((stripes_repeats h0 h1 h2 i c).1 hc)
    ((stripes_repeats h0 h1 h2 j d).1 hd)

/-- The start `1 0 1 0 … 0 1` with black cells at `-i, -i + 2, …, i`. -/
def alternating (i : Nat) (p : Int) : Bool := decide (-(i : Int) ≤ p ∧ p ≤ i ∧ (p + i) % 2 = 0)

/-- It is the single black cell with `i` stripes, moved by `i` cells. -/
theorem alternating_eq (i : Nat) : alternating i = Rule30FiniteConfigs.shiftConfig (stripes seed 0 i) i := by
  have h : ∀ (i : Nat) (p : Int), stripes seed 0 i p = decide (0 ≤ p ∧ p ≤ 2 * i ∧ p % 2 = 0) := by
    intro i
    induction i with
    | zero => intro p; simp only [stripes, seed]; exact decide_eq_decide.2 (by omega)
    | succ i ih =>
      intro p
      simp only [stripes, ih]
      rw [← Bool.decide_or]
      exact decide_eq_decide.2 (by omega)
  funext p
  show _ = stripes seed 0 i (p + i)
  rw [h, alternating]
  exact decide_eq_decide.2 (by omega)

/-- **Of the symmetric starts `1`, `101`, `10101`, … at most one has a center column that repeats.** -/
theorem alternating_center {i j : Nat} (hi : EventuallyPeriodic fun t => evol (alternating i) t 0)
    (hj : EventuallyPeriodic fun t => evol (alternating j) t 0) : i = j := by
  simp only [alternating_eq, Rule30FiniteConfigs.evol_shiftConfig, Int.zero_add] at hi hj
  have := one_column (x := seed) (lo := 0) (e := 0) (by simp [seed]) (fun p hp => by simp [seed]; omega)
    (by simp [seed]) (by simp [seed]) (fun p hp => by simp [seed]; omega) hi hj
  omega

/-- Under rule 90 each of these starts has a center that is white from tick 1 on. -/
theorem alternating_rule90 (i t : Nat) : run90 (alternating i) (t + 1) 0 = false := by
  have sym : ∀ t p, run90 (alternating i) t (-p) = run90 (alternating i) t p := by
    intro t
    induction t with
    | zero => intro p; exact decide_eq_decide.2 (by omega)
    | succ t ih =>
      intro p
      simp only [run90]
      rw [show -p - 1 = -(p + 1) by omega, show -p + 1 = -(p - 1) by omega, ih, ih, Bool.xor_comm]
  simp only [run90]
  rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega, sym t 1, Bool.xor_self]

end Ruliology.CellularAutomata.Rule30AlternatingStarts
