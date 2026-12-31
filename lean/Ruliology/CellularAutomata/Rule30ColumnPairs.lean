module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30SampledPairs

/-!
# No two column pairs have the same eventual history

Take a row with a leftmost black cell. If the columns `i, i + 1` from tick `a` on read the same as the columns `j, j + 1` from
tick `b` on, then `i = j` and `a = b` (`pair_unique`). The case `i = j` says that two adjacent columns are not both eventually
periodic, as in Jen's theorem. Here the two pairs may be different and one may be delayed.

**Proof.** Rule 30 gives each column from the two columns to its right, so the agreement passes to all columns further left, with the
same `a` and `b` (`west`). The left edge moves one cell per tick, hence `j - i = a - b` (`shift_eq`). If `a ≠ b`, a delay of
`|a - b|` ticks changes no late cell on any left diagonal. But `Rule30SampledPairs.visible_antiperiod` gives a left diagonal on which
it changes every late cell.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ColumnPairs
open Rule30Realization (evol)
open Rule30FiniteConfigs

variable {x : Int → Bool}

/-- The columns `i, i + 1` from tick `a` on read the same as the columns `j, j + 1` from tick `b` on. -/
def SamePair (x : Int → Bool) (i j : Int) (a b : Nat) : Prop :=
  ∀ t, evol x (t + a) i = evol x (t + b) j ∧ evol x (t + a) (i + 1) = evol x (t + b) (j + 1)

theorem SamePair.symm {i j : Int} {a b : Nat} (h : SamePair x i j a b) : SamePair x j i b a :=
  fun t => ⟨(h t).1.symm, (h t).2.symm⟩

/-- The agreement passes to all columns further left. -/
theorem SamePair.west {i j : Int} {a b : Nat} (h : SamePair x i j a b) (m : Nat) :
    SamePair x (i - m) (j - m) a b := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro t
    have e := (ih (t + 1)).1
    rw [show t + 1 + a = t + a + 1 by omega, show t + 1 + b = t + b + 1 by omega] at e
    refine ⟨?_, ?_⟩
    · rw [show i - ((m + 1 : Nat) : Int) = i - m - 1 by omega, show j - ((m + 1 : Nat) : Int) = j - m - 1 by omega,
        evol_left, evol_left x (t + b), e, (ih t).1, (ih t).2]
    · rw [show i - ((m + 1 : Nat) : Int) + 1 = i - m by omega, show j - ((m + 1 : Nat) : Int) + 1 = j - m by omega]
      exact (ih t).1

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
cell. -/
theorem pair_unique {i j : Int} {a b : Nat} (h : SamePair x i j a b) : i = j ∧ a = b := by
  have := h.shift_eq black white
  have := h.not_later black white
  have := h.symm.not_later black white
  omega
end

/-- The single black cell. -/
theorem pair_unique_single {i j : Int} {a b : Nat}
    (h : ∀ t, Rule30Jen.cell (t + a) i = Rule30Jen.cell (t + b) j ∧
      Rule30Jen.cell (t + a) (i + 1) = Rule30Jen.cell (t + b) (j + 1)) : i = j ∧ a = b := by
  refine pair_unique (x := Rule30Realization.seed) (lo := 0) (by decide) (fun p hp => ?_) fun t => ?_
  · simp [Rule30Realization.seed]; omega
  · simpa only [Rule30Realization.evol_seed] using h t

end Ruliology.CellularAutomata.Rule30ColumnPairs
