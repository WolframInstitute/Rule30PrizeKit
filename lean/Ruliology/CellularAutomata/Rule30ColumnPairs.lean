module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30SampledPairs

/-!
# No two column pairs have the same eventual history

Take a row with a leftmost black cell. If column `i` from tick `a` on reads the same as column `j` from tick `b` on, and the columns
`i + 1` and `j + 1` agree at the ticks at which these two are white, then `i = j` and `a = b` (`pair_unique`;
`pair_unique_single` for the single black cell). The same holds if the columns `i + 2` and `j + 2` agree at all ticks
(`pair_two_unique`). The case `i = j` of `pair_unique` is masked Jen (`Rule30FiniteMaskedJen.masked_jen`). Here the two pairs may be
different and one may be delayed.

**Proof.** Rule 30 gives each column from the two columns to its right, and reads the second one only where the first is white,
so the agreement passes to all columns further left, with the same `a` and `b` (`west`). The left edge moves one cell per tick,
hence `j - i = a - b` (`shift_eq`). If `a ≠ b`, a delay of `|a - b|` ticks changes no late cell on any left diagonal. But
`Rule30SampledPairs.visible_antiperiod` gives a left diagonal on which it changes every late cell.

For `pair_two_unique`, at a tick at which column `i + 2` is black, the next cell of column `i + 1` depends on column `i` only;
from there on the columns `i + 1` and `j + 1` agree.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ColumnPairs
open Rule30Realization (evol)
open Rule30FiniteConfigs

variable {x : Int → Bool}

/-- The columns `i, i + 1` from tick `a` on read the same as the columns `j, j + 1` from tick `b` on, where the right one is
compared only at the ticks at which the left one is white. -/
def SamePair (x : Int → Bool) (i j : Int) (a b : Nat) : Prop :=
  ∀ t, evol x (t + a) i = evol x (t + b) j ∧
    (evol x (t + a) i = false → evol x (t + a) (i + 1) = evol x (t + b) (j + 1))

theorem SamePair.symm {i j : Int} {a b : Nat} (h : SamePair x i j a b) : SamePair x j i b a :=
  fun t => ⟨(h t).1.symm, fun w => ((h t).2 ((h t).1.trans w)).symm⟩

/-- The agreement passes to all columns further left. -/
theorem SamePair.west {i j : Int} {a b : Nat} (h : SamePair x i j a b) (m : Nat) :
    SamePair x (i - m) (j - m) a b := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro t
    have e := (ih (t + 1)).1
    rw [show t + 1 + a = t + a + 1 by omega, show t + 1 + b = t + b + 1 by omega] at e
    obtain ⟨c, r⟩ := ih t
    refine ⟨?_, fun _ => ?_⟩
    · rw [show i - ((m + 1 : Nat) : Int) = i - m - 1 by omega, show j - ((m + 1 : Nat) : Int) = j - m - 1 by omega,
        evol_left, evol_left x (t + b), e, ← c]
      cases w : evol x (t + a) (i - m)
      · rw [r w]
      · rfl
    · rw [show i - ((m + 1 : Nat) : Int) + 1 = i - m by omega, show j - ((m + 1 : Nat) : Int) + 1 = j - m by omega]
      exact c

section
variable {lo : Int} (black : x lo = true) (white : ∀ p, p < lo → x p = false)
include black white

theorem SamePair.shift_le {i j : Int} {a b : Nat} (h : SamePair x i j a b) : (a : Int) - b ≤ j - i := by
  -- the tick `t + a` at which the left edge is in column `i - m`
  let t := (lo - i).toNat
  let m := (i - lo + t + a).toNat
  have e := (h.west m t).1
  rw [show i - (m : Int) = lo - ((t + a : Nat) : Int) by omega, evol_left_edge black white] at e
  refine Classical.byContradiction fun c => ?_
  rw [evol_eq_false_of_lt white (t + b) _ (by omega)] at e
  exact absurd e (by decide)

theorem SamePair.shift_eq {i j : Int} {a b : Nat} (h : SamePair x i j a b) : (a : Int) - b = j - i := by
  have := h.shift_le black white
  have := h.symm.shift_le black white
  omega

theorem SamePair.not_later {i j : Int} {a b : Nat} (h : SamePair x i j a b) : a ≤ b := by
  refine Classical.byContradiction fun c => ?_
  have s := h.shift_eq black white
  -- a left diagonal on which a delay of `a - b` ticks changes every late cell
  obtain ⟨d, -, T, flip⟩ := Rule30SampledPairs.visible_antiperiod white black (P := fun l _ => l)
    (fun ⟨v, hv⟩ => Bool.noConfusion ((hv false false).trans (hv true false).symm)) (a - b) (by omega)
  let t := T + b + (lo + d - i).toNat
  have e := (h.west (i - (lo - ((t + (a - b) : Nat) : Int) + d)).toNat (t - b)).1
  rw [show t - b + a = t + (a - b) by omega, show t - b + b = t by omega,
    show i - ((i - (lo - ((t + (a - b) : Nat) : Int) + d)).toNat : Int) = lo - ((t + (a - b) : Nat) : Int) + d by omega,
    show j - ((i - (lo - ((t + (a - b) : Nat) : Int) + d)).toNat : Int) = lo - t + d by omega] at e
  have f : evol x (t + (a - b)) (lo - ((t + (a - b) : Nat) : Int) + d) = !evol x t (lo - t + d) := flip t (by omega)
  rw [e] at f
  simp at f

/-- **Two column pairs with the same eventual history are the same pair, with no delay**, in every row with a leftmost black
cell. The right columns are compared only at the ticks at which the left ones are white. -/
theorem pair_unique {i j : Int} {a b : Nat} (h : SamePair x i j a b) : i = j ∧ a = b := by
  have := h.shift_eq black white
  have := h.not_later black white
  have := h.symm.not_later black white
  omega

/-- **The same for two columns at distance two.** Where the outer one is black, the cell between them depends on the inner one only. -/
theorem pair_two_unique {i j : Int} {a b : Nat} (h : ∀ t, evol x (t + a) i = evol x (t + b) j)
    (h2 : ∀ t, evol x (t + a) (i + 2) = evol x (t + b) (j + 2)) : i = j ∧ a = b := by
  have step (t : Nat) (p : Int) : evol x (t + 1) (p + 1) = xor (evol x t p) (evol x t (p + 1) || evol x t (p + 2)) := by
    have e := evol_left x t (p + 1)
    rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega] at e
    rw [e]; simp
  obtain ⟨s, hs⟩ : ∃ s, evol x (s + a) (i + 2) = true := Classical.byContradiction fun c =>
    no_column_eventually_constant black white (i + 2) ⟨a, false, fun t ht => by
      have : evol x (t - a + a) (i + 2) = false := by simpa using fun e => c ⟨t - a, e⟩
      rwa [show t - a + a = t by omega] at this⟩
  have mid : ∀ t, evol x (s + 1 + t + a) (i + 1) = evol x (s + 1 + t + b) (j + 1) := by
    intro t
    induction t with
    | zero =>
      rw [show s + 1 + 0 + a = s + a + 1 by omega, show s + 1 + 0 + b = s + b + 1 by omega, step, step, ← h, ← h2, hs]
      simp
    | succ t ih =>
      rw [show s + 1 + (t + 1) + a = s + 1 + t + a + 1 by omega, show s + 1 + (t + 1) + b = s + 1 + t + b + 1 by omega,
        step, step, ← h, ← h2, ih]
  have := pair_unique black white (i := i) (j := j) (a := s + 1 + a) (b := s + 1 + b) fun t => by
    have e := h (s + 1 + t)
    have m := mid t
    rw [show s + 1 + t + a = t + (s + 1 + a) by omega, show s + 1 + t + b = t + (s + 1 + b) by omega] at e m
    exact ⟨e, fun _ => m⟩
  omega
end

/-- The single black cell. -/
theorem pair_unique_single {i j : Int} {a b : Nat}
    (h : ∀ t, Rule30Jen.cell (t + a) i = Rule30Jen.cell (t + b) j ∧
      (Rule30Jen.cell (t + a) i = false → Rule30Jen.cell (t + a) (i + 1) = Rule30Jen.cell (t + b) (j + 1))) :
    i = j ∧ a = b := by
  refine pair_unique (x := Rule30Realization.seed) (lo := 0) (by decide) (fun p hp => ?_) fun t => ?_
  · simp [Rule30Realization.seed]; omega
  · simpa only [Rule30Realization.evol_seed] using h t

end Ruliology.CellularAutomata.Rule30ColumnPairs
