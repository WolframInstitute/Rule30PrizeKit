module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-!
# The row on a refined white phase of a periodic center

Assume that the center column is `P`-periodic from an anchor `a`, that every
return `t_k = a + k*P` is a white tick, and that the cell at site `-1` one tick
after each return is the same. This is the hypothesis `Phase a P` of the target
`ExitBound`, which asks that `k ↦ cell (t_k) 1` be eventually periodic.

The module proves three facts about this hypothesis. On every return, the
row on sites `-2, -1, 0, 1` is `(s ⊕ c₁ ⊕ e, s ⊕ c₁, 0, s)` with
`s = cell (t_k) 1`, `c₁ = center (a+1)` and `e = cell (a+1) (-1)`
(`row_on_phase`): one bit per return is free. If `c₁` is white and
`e = center (a+2)`, that bit is white on every return (`exit_white_of_trivial`).
So `ExitBound` reduces to two cases: a black tick after the return, or a white
tick after it with `e ≠ center (a+2)` (`exitBound_iff_core`). In the second case
`cell (t_k) 1 || cell (t_k) 2` is black on every return (`or_black_of_case_two`).
In the first case the next equation only gives `e = !center (a+2)`
(`consistency_of_black_after`).

The method is the local rule at sites `-1`, `0` and `1` across the two ticks
after each return, with the periodicity of the center. The module also records
that the closing signal `J t = !cell t 1 && (center (t+1) || cell t 2)` equals
`cell t 2 && cell (t+1) 2` whenever `center (t+1)` is white, using the
unconditional identity `not_one_and_two`.

The target is linked to Problem 1. An eventually periodic center has such a phase for a
multiple of its period (`phase_of_periodic`), and `ExitBound` is equivalent to Problem 1
(`problem1_iff_exitBound`), through `Rule30WhitePhaseComplexity.reduction` and
`Rule30WhitePhaseComplexity.exit_bound_iff_frozen_east`. Hence Problem 1 is equivalent to the
two nontrivial cases (`problem1_iff_exitBoundCore`).

On the phase constructed by `strip`, the column-one and exit signals have high-complexity difference streams and are not eventually periodic, so proving `ExitBound` requires a contradiction in each nontrivial case, not finding a periodic signal.
None of this proves `ExitBound` or Problem 1: it is a reduction of the target.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ExitPhase
open Rule30Jen Rule30Prize

/-! ### Local equations near the center -/

theorem center_succ (t : Nat) :
    center (t + 1) = rule (cell t (-1)) (center t) (cell t 1) := rfl

theorem cell_succ_neg_one (t : Nat) :
    cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) (center t) := rfl

theorem cell_succ_one (t : Nat) :
    cell (t + 1) 1 = rule (center t) (cell t 1) (cell t 2) := rfl

theorem cell_succ_two (t : Nat) :
    cell (t + 1) 2 = rule (cell t 1) (cell t 2) (cell t 3) := rfl

/-- On a black tick, the cell at site `-1` is the complement of the next center. -/
theorem neg_one_of_black {t : Nat} (h : center t = true) :
    cell t (-1) = !center (t + 1) := by
  rw [center_succ, h]
  cases cell t (-1) <;> cases cell t 1 <;> rfl

/-- On a white tick, the next center is the XOR of the two neighbors. -/
theorem center_succ_of_white {t : Nat} (h : center t = false) :
    center (t + 1) = (cell t (-1) ^^ cell t 1) := by
  rw [center_succ, h]
  cases cell t (-1) <;> cases cell t 1 <;> rfl

/-! ### The closing signal -/

/-- The signal that the initial eastern white gap closes. -/
def J (t : Nat) : Bool := !cell t 1 && (center (t + 1) || cell t 2)

/-- `!cell t 1 && cell t 2` equals `cell t 2 && cell (t+1) 2` at every tick. -/
theorem not_one_and_two (t : Nat) :
    (!cell t 1 && cell t 2) = (cell t 2 && cell (t + 1) 2) := by
  rw [cell_succ_two]
  cases cell t 1 <;> cases cell t 2 <;> cases cell t 3 <;> rfl

/-- When the next center is white, `J t = cell t 2 && cell (t+1) 2`. -/
theorem J_of_next_white {t : Nat} (h : center (t + 1) = false) :
    J t = (cell t 2 && cell (t + 1) 2) := by
  rw [J, h, ← not_one_and_two]
  cases cell t 1 <;> cases cell t 2 <;> rfl

/-! ### The refined white phase -/

/-- The hypotheses of `ExitBound` at anchor `a` with period `P`. -/
structure Phase (a P : Nat) : Prop where
  pos : 0 < P
  periodic : ∀ t, a ≤ t → center (t + P) = center t
  white : ∀ k : Nat, center (a + k * P) = false
  left : ∀ k : Nat, cell (a + k * P + 1) (-1) = cell (a + 1) (-1)

/-- The target `ExitBound`: on the refined phase, the exit signal at site `1` is
eventually periodic. -/
def ExitBound : Prop :=
  ∀ a P : Nat, Phase a P → EventuallyPeriodic fun k => cell (a + k * P) 1

/-- `ExitBound` restricted to the two nontrivial cases. -/
def ExitBoundCore : Prop :=
  ∀ a P : Nat, Phase a P → (center (a + 1) = true ∨ cell (a + 1) (-1) ≠ center (a + 2)) →
    EventuallyPeriodic fun k => cell (a + k * P) 1

/-- The center repeats at every return. -/
theorem center_return {a P : Nat} (h : ∀ t, a ≤ t → center (t + P) = center t) :
    ∀ k j : Nat, center (a + k * P + j) = center (a + j)
  | 0, j => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, j => by
    rw [show a + (k + 1) * P + j = a + k * P + j + P by rw [Nat.succ_mul]; omega,
      h _ (by omega)]
    exact center_return h k j

/-- On every return the row on sites `-2, -1, 0, 1` is
`(s ⊕ c₁ ⊕ e, s ⊕ c₁, 0, s)`. -/
theorem row_on_phase {a P : Nat} (hp : Phase a P) (k : Nat) :
    cell (a + k * P) (-1) = (cell (a + k * P) 1 ^^ center (a + 1)) ∧
    cell (a + k * P) (-2) =
      (cell (a + k * P) 1 ^^ center (a + 1) ^^ cell (a + 1) (-1)) := by
  have hw := hp.white k
  have h1 : center (a + k * P + 1) = center (a + 1) := center_return hp.periodic k 1
  have hl := hp.left k
  rw [center_succ, hw] at h1
  rw [cell_succ_neg_one, hw] at hl
  rw [← h1, ← hl]
  cases cell (a + k * P) (-2) <;> cases cell (a + k * P) (-1) <;>
    cases cell (a + k * P) 1 <;> decide

/-- Trivial case: a white tick after the return and `e = center (a+2)` force a
white exit signal on every return. -/
theorem exit_white_of_trivial {a P : Nat} (hp : Phase a P)
    (h1 : center (a + 1) = false) (he : cell (a + 1) (-1) = center (a + 2)) (k : Nat) :
    cell (a + k * P) 1 = false := by
  have hw := hp.white k
  have hc1 : center (a + k * P + 1) = false := by rw [center_return hp.periodic k 1, h1]
  have hc2 : center (a + k * P + 1 + 1) = center (a + 2) := by
    rw [show a + k * P + 1 + 1 = a + k * P + 2 by omega]; exact center_return hp.periodic k 2
  have hl := hp.left k
  rw [center_succ, hc1, hl, he, cell_succ_one, hw] at hc2
  revert hc2
  cases center (a + 2) <;> cases cell (a + k * P) 1 <;> cases cell (a + k * P) 2 <;> decide

/-- Case two: a white tick after the return and `e ≠ center (a+2)` make
`cell (t_k) 1 || cell (t_k) 2` black on every return. -/
theorem or_black_of_case_two {a P : Nat} (hp : Phase a P)
    (h1 : center (a + 1) = false) (he : cell (a + 1) (-1) ≠ center (a + 2)) (k : Nat) :
    (cell (a + k * P) 1 || cell (a + k * P) 2) = true := by
  have hw := hp.white k
  have hc1 : center (a + k * P + 1) = false := by rw [center_return hp.periodic k 1, h1]
  have hc2 : center (a + k * P + 1 + 1) = center (a + 2) := by
    rw [show a + k * P + 1 + 1 = a + k * P + 2 by omega]; exact center_return hp.periodic k 2
  have hl := hp.left k
  rw [center_succ, hc1, hl, cell_succ_one, hw] at hc2
  revert hc2 he
  cases cell (a + 1) (-1) <;> cases center (a + 2) <;> cases cell (a + k * P) 1 <;>
    cases cell (a + k * P) 2 <;> decide

/-- Case one: a black tick after the return only gives `e = !center (a+2)`. -/
theorem consistency_of_black_after {a : Nat} (h1 : center (a + 1) = true) :
    cell (a + 1) (-1) = !center (a + 2) :=
  neg_one_of_black h1

/-- `ExitBound` is equivalent to its restriction to the two nontrivial cases. -/
theorem exitBound_iff_core : ExitBound ↔ ExitBoundCore := by
  constructor
  · intro h a P hp _
    exact h a P hp
  · intro h a P hp
    by_cases hc : center (a + 1) = true ∨ cell (a + 1) (-1) ≠ center (a + 2)
    · exact h a P hp hc
    · have h1 : center (a + 1) = false := by
        cases hx : center (a + 1)
        · rfl
        · exact absurd (Or.inl hx) hc
      have he : cell (a + 1) (-1) = center (a + 2) :=
        Classical.byContradiction fun hne => hc (Or.inr hne)
      refine ⟨0, 1, Nat.one_pos, fun k _ => ?_⟩
      show cell (a + (k + 1) * P) 1 = cell (a + k * P) 1
      rw [exit_white_of_trivial hp h1 he (k + 1), exit_white_of_trivial hp h1 he k]

/-! ### The link to Problem 1 -/

/-- An eventually periodic center has a refined white phase for a multiple of its period. -/
theorem phase_of_periodic {T p : Nat} (hp : 0 < p)
    (per : ∀ t, T ≤ t → center (t + p) = center t) :
    ∃ a, T ≤ a ∧ ∃ q, 0 < q ∧ Phase a (p * q) := by
  obtain ⟨A, hA, q, hq, fr, -⟩ :=
    Rule30WhitePhaseComplexity.strip (T := T) (p := p) hp (fun t ht => per t ht)
  refine ⟨A, hA, q, hq, Nat.mul_pos hp hq, ?_, ?_, ?_⟩
  · intro t ht
    have h := periodic_mul (f := center) (fun t ht => per t ht) q t (by omega)
    simpa [Nat.mul_comm] using h
  · intro k
    simpa [center, Nat.mul_comm] using fr.1 k
  · intro k
    simpa [Nat.mul_comm] using fr.2 k

/-- `ExitBound` is the frozen-east target of `Rule30WhitePhaseComplexity`. -/
theorem exitBound_iff_frozenEast :
    ExitBound ↔ Rule30WhitePhaseComplexity.FrozenEastTarget := by
  constructor
  · intro h A P pos per fr
    have key := h A P ⟨pos, fun t ht => per t ht,
      fun k => by simpa [Nat.mul_comm, center] using fr.1 k,
      fun k => by simpa [Nat.mul_comm] using fr.2 k⟩
    simpa [Rule30WhitePhaseComplexity.sampleAt, Nat.mul_comm] using key
  · intro h a P hp
    have key := h a P hp.pos (fun t ht => hp.periodic t ht)
      ⟨fun k => by simpa [Nat.mul_comm, center] using hp.white k,
       fun k => by simpa [Nat.mul_comm] using hp.left k⟩
    simpa [Rule30WhitePhaseComplexity.sampleAt, Nat.mul_comm] using key

/-- Problem 1 is equivalent to `ExitBound`. -/
theorem problem1_iff_exitBound : Problem1 ↔ ExitBound :=
  Rule30WhitePhaseComplexity.reduction.trans
    (Rule30WhitePhaseComplexity.exit_bound_iff_frozen_east.trans exitBound_iff_frozenEast.symm)

/-- Problem 1 is equivalent to the two nontrivial cases of the exit target. -/
theorem problem1_iff_exitBoundCore : Problem1 ↔ ExitBoundCore :=
  problem1_iff_exitBound.trans exitBound_iff_core

end Ruliology.CellularAutomata.Rule30ExitPhase
