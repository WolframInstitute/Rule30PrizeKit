module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30GapRepetitions

/-!
# Lag bounds for masked repeats

Compare two windows in one column of a row with a leftmost black cell.
Each window reads the sampled column and the OR of that column and its
right neighbor. The next two cells after the moving left edge give shorter
repeat bounds at specific lags. For the singleton, a prefix with two equal
length-n factors of the three-letter observation has length at least 2n + 1
when n is at least two.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MaskedRepeatLags

open Rule30Realization (evol)
open Rule30FiniteConfigs (evol_eq_false_of_lt evol_left_edge)
open Rule30FiniteMaskedJen (orCol determine)

/-- Agreement on n bits of the sampled column and the first n - 1 OR-mask bits. -/
def MaskedWindowAgree (x : Int → Bool) (i : Int) (t t' n : Nat) : Prop :=
  (∀ s, s < n → evol x (t + s) i = evol x (t' + s) i) ∧
  (∀ s, s + 1 < n → orCol x i (t + s) = orCol x i (t' + s))

/-- A mismatch bounds the match length by its distance from the sampled column. -/
private theorem length_le_of_disagreement {x : Int → Bool} {i p : Int} {t t' n : Nat}
    (hp : p ≤ i) (hne : evol x t p ≠ evol x t' p) (h : MaskedWindowAgree x i t t' n) :
    (n : Int) ≤ i - p := by
  let m := (i - p).toNat
  have hm : (m : Int) = i - p := Int.toNat_of_nonneg (by omega)
  by_cases hle : (n : Int) ≤ i - p
  · exact hle
  · have eq := (determine x (i := i) (t₁ := t) (t₂ := t') m
      (fun s hs => h.1 s (by omega)) (fun s hs => h.2 s (by omega)) m 0 (by omega)).1
    rw [Nat.add_zero, Nat.add_zero, show i - (m : Int) = p by omega] at eq
    exact False.elim (hne eq)

private theorem edge_succ_black {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ j, j < lo → x j = false) {t : Nat} (ht : 0 < t) :
    evol x t (lo - (t : Int) + 1) = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  exact Rule30CenterRuns.evol_left_edge_succ hlo hzero k

private theorem edge_two_white {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ j, j < lo → x j = false) {t : Nat} (ht : 2 ≤ t) :
    evol x t (lo - (t : Int) + 2) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  let p := lo - ((k + 1 : Nat) : Int) + 2
  change Rule30Jen.rule (evol x k (p - 1)) (evol x k p) (evol x k (p + 1)) = false
  rw [show p - 1 = lo - (k : Int) by dsimp [p]; omega,
    show p = lo - (k : Int) + 1 by dsimp [p]; omega,
    evol_left_edge hlo hzero k, edge_succ_black hlo hzero (by omega : 0 < k)]
  rfl

/-- At lag two or more, the second black cell reduces the bound by one
if the sampled column is at or east of that cell. -/
theorem masked_repeat_long_lag {x : Int → Bool} {lo i : Int} {t t' n : Nat}
    (hlo : x lo = true) (hzero : ∀ j, j < lo → x j = false)
    (hlag : t + 2 ≤ t') (hi : lo - (t' : Int) + 1 ≤ i)
    (h : MaskedWindowAgree x i t t' n) : (n : Int) ≤ (t' : Int) + i - lo - 1 := by
  let p := lo - (t' : Int) + 1
  have hwhite : evol x t p = false := evol_eq_false_of_lt hzero t p (by dsimp [p]; omega)
  have hblack : evol x t' p = true := edge_succ_black hlo hzero (by omega)
  have bound := length_le_of_disagreement (p := p) hi (by rw [hwhite, hblack]; decide) h
  dsimp [p] at bound
  omega

/-- At lag two, or lag one after time zero, the third cell reduces the
bound by two if the sampled column is at or east of that cell. -/
theorem masked_repeat_short_lag {x : Int → Bool} {lo i : Int} {t t' n : Nat}
    (hlo : x lo = true) (hzero : ∀ j, j < lo → x j = false)
    (hlag : t' = t + 2 ∨ (t' = t + 1 ∧ 0 < t))
    (hi : lo - (t' : Int) + 2 ≤ i)
    (h : MaskedWindowAgree x i t t' n) : (n : Int) ≤ (t' : Int) + i - lo - 2 := by
  let p := lo - (t' : Int) + 2
  have hblack : evol x t p = true := by
    rcases hlag with htwo | ⟨hone, ht⟩
    · rw [show p = lo - (t : Int) by dsimp [p]; omega]
      exact evol_left_edge hlo hzero t
    · rw [show p = lo - (t : Int) + 1 by dsimp [p]; omega]
      exact edge_succ_black hlo hzero ht
  have hwhite : evol x t' p = false := edge_two_white hlo hzero (by omega)
  have bound := length_le_of_disagreement (p := p) hi (by rw [hblack, hwhite]; decide) h
  dsimp [p] at bound
  omega

/-- A nonempty match reaches the moving-edge bound only at lag one.
If it starts after time zero, its length is one. -/
theorem masked_repeat_eq_requires_lag_one {x : Int → Bool} {lo i : Int} {t t' n : Nat}
    (hlo : x lo = true) (hzero : ∀ j, j < lo → x j = false)
    (ht : t < t') (hn : 0 < n) (h : MaskedWindowAgree x i t t' n)
    (heq : (n : Int) = (t' : Int) + i - lo) : t' = t + 1 ∧ (t = 0 ∨ n = 1) := by
  have hone : t' = t + 1 := by
    by_cases hlag : t' = t + 1
    · exact hlag
    · have bound := masked_repeat_long_lag hlo hzero (by omega) (by omega) h
      omega
  refine ⟨hone, ?_⟩
  by_cases h0 : t = 0
  · exact Or.inl h0
  · right
    by_cases hn' : n = 1
    · exact hn'
    · have bound := masked_repeat_short_lag hlo hzero (Or.inr ⟨hone, by omega⟩) (by omega) h
      omega

/-- A prefix with a repeated length-n factor has length at least
2*n + 1 - (i - lo) if n exceeds 1 + (i - lo). -/
theorem masked_repeat_prefix_lower_bound {x : Int → Bool} {lo i : Int} {t t' n : Nat}
    (hlo : x lo = true) (hzero : ∀ j, j < lo → x j = false)
    (hti : lo ≤ i) (ht : t < t') (hn : i - lo + 1 < (n : Int))
    (h : MaskedWindowAgree x i t t' n) :
    2 * (n : Int) + 1 - (i - lo) ≤ (t' : Int) + n := by
  have hlater := evol_left_edge hlo hzero t'
  have hearlier := evol_eq_false_of_lt hzero t (lo - (t' : Int)) (by omega)
  have bound := length_le_of_disagreement (p := lo - (t' : Int)) (by omega)
    (by rw [hearlier, hlater]; decide) h
  by_cases heq : (n : Int) = (t' : Int) + i - lo
  · obtain ⟨hone, hw⟩ := masked_repeat_eq_requires_lag_one hlo hzero ht (by omega) h heq
    rcases hw with h0 | h1 <;> omega
  · omega

open Rule30GapRepetitions (BlockEq observed freeRight)
open Rule30Jen (cell)
open Rule30Realization (evol_seed seed)

/-- In the three-letter singleton observation, the second occurrence of
a length-n factor starts at time n + 1 or later if n is at least two. -/
theorem singleton_observed_repeat_bound_succ {T a b n : Nat} (hab : a < b) (hn : 2 ≤ n)
    (h : BlockEq (fun s => observed (T + s)) a b n) : n + 1 ≤ T + b := by
  have hc (s : Nat) (hs : s < n) :
      cell (T + a + s) 0 = cell (T + b + s) 0 := by
    simpa only [observed, Rule30Prize.center, Nat.add_assoc] using congrArg Prod.fst (h s hs)
  have agree : MaskedWindowAgree seed 0 (T + a) (T + b) n := by
    refine ⟨fun s hs => by simpa only [evol_seed] using hc s hs, ?_⟩
    intro s hs
    have hmask : freeRight (T + a + s) = freeRight (T + b + s) := by
      simpa only [observed, Nat.add_assoc] using congrArg Prod.snd (h s (by omega))
    cases hv : cell (T + a + s) 0
    · have hother : cell (T + b + s) 0 = false := (hc s (by omega)).symm.trans hv
      simpa [orCol, evol_seed, freeRight, hv, hother] using hmask
    · have hother : cell (T + b + s) 0 = true := (hc s (by omega)).symm.trans hv
      simp [orCol, evol_seed, hv, hother]
  have bound := masked_repeat_prefix_lower_bound (lo := 0)
    (by decide : seed 0 = true)
    (fun j hj => by simp [seed, show j ≠ 0 by omega])
    (by omega : (0 : Int) ≤ 0) (by omega) (by omega) agree
  omega

end Ruliology.CellularAutomata.Rule30MaskedRepeatLags
