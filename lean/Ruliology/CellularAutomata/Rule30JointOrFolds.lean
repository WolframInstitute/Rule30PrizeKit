module

public import Ruliology.CellularAutomata.Rule30AutomaticBridge
public import Ruliology.CellularAutomata.Rule30UnbalancedMirror

/-!
# Four OR folds beside a repeating column never repeat together

Let column `i` of a configuration with a leftmost black cell be eventually periodic, with any period. The right side is arbitrary. For
every `b ≥ 2` at least one of the four ORs of a cell at `i - b` or `i - b + 1` with a cell at `i + b` or `i + b - 1` is not eventually
periodic (`four_ors`).

For the XOR of a mirrored pair, `Rule30MirrorPairs.mirror_discrepancy` shows for the single black cell that the distances 1 to 4 do not
repeat together, with no condition on the column. An OR hides the right cell where the left cell is black.

**Proof.** For every clock there are late ticks `u`, `v` of equal phase with equal cells `i - n, …, i + n`, but different cells `i + n`
one tick later (`Rule30UnbalancedMirror.crossing`). Take `n = b - 1` and the common period of the four ORs.
The cells `i + b` differ and the cells `i + b - 1` are white. So the ORs need black cells at
`i - b + 1` and, as the OR of `i - b` and `i + b - 1` shows the cell `i - b`, also at `i - b`. Then the rule makes the cell
`i - b + 1` white at the next tick, and its OR with `i + b - 1` shows the difference.

**Limits.** No repeating column is excluded, and it stays open which of the four does not repeat.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30JointOrFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30UnbalancedMirror
open Rule30AutomaticBridge (eq_of_mod_eq)

/-- Finitely many eventually periodic sequences have a common period. -/
theorem common : ∀ L : List (Nat → Bool), (∀ f ∈ L, EventuallyPeriodic f) →
    ∃ T q, 0 < q ∧ ∀ f ∈ L, ∀ t, T ≤ t → f (t + q) = f t
  | [], _ => ⟨0, 1, by decide, fun _ h => by cases h⟩
  | g :: L, h => by
    obtain ⟨T, p, hp, a⟩ := h g (by simp)
    obtain ⟨S, q, hq, b⟩ := common L fun f m => h f (by simp [m])
    refine ⟨max T S, p * q, Nat.mul_pos hp hq, fun f m t ht => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · rw [Nat.mul_comm]; exact periodic_mul a q t (by omega)
    · exact periodic_mul (b f m) p t (by omega)

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **Four ORs.** Beside an eventually periodic column, for `b ≥ 2`, the ORs of a cell at `i - b` or `i - b + 1` with a cell at
`i + b` or `i + b - 1` are not all eventually periodic. -/
theorem four_ors (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat) (hb : 2 ≤ b) :
    ¬ ((EventuallyPeriodic fun t => evol x t (i - b) || evol x t (i + b)) ∧
      (EventuallyPeriodic fun t => evol x t (i - b + 1) || evol x t (i + b)) ∧
      (EventuallyPeriodic fun t => evol x t (i - b) || evol x t (i + b - 1)) ∧
      EventuallyPeriodic fun t => evol x t (i - b + 1) || evol x t (i + b - 1)) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨T, q, hq, h⟩ := common _ (List.forall_mem_cons.mpr ⟨h1, List.forall_mem_cons.mpr ⟨h2, List.forall_mem_cons.mpr
    ⟨h3, List.forall_mem_cons.mpr ⟨h4, List.forall_mem_nil _⟩⟩⟩⟩)
  simp only [List.forall_mem_cons] at h
  obtain ⟨u, v, hu, hv, m, e, d⟩ := crossing hlo hzero i hc (b - 1) (by omega) T q hq
  have a1 := eq_of_mod_eq (f := fun t => evol x t (i - b) || evol x t (i + b)) h.1 hu hv m
  have a2 := eq_of_mod_eq (f := fun t => evol x t (i - b + 1) || evol x t (i + b)) h.2.1 hu hv m
  have a3 := eq_of_mod_eq (f := fun t => evol x t (i - b) || evol x t (i + b - 1)) h.2.2.1 hu hv m
  have a4 := eq_of_mod_eq (f := fun t => evol x t (i - b + 1) || evol x t (i + b - 1)) h.2.2.2.1 (m := u + 1) (m' := v + 1)
    (by omega) (by omega) (by rw [Nat.add_mod, m, ← Nat.add_mod])
  have step : ∀ t p, evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := fun _ _ => rfl
  rw [show i + ((b - 1 : Nat) : Int) = i + b - 1 by omega] at d e
  rw [step u (i - b + 1), step v (i - b + 1)] at a4
  rw [step u (i + b - 1), step v (i + b - 1)] at a4 d
  rw [show i - (b : Int) + 1 - 1 = i - b by omega, show i + (b : Int) - 1 + 1 = i + b by omega] at a4
  rw [show i + (b : Int) - 1 + 1 = i + b by omega] at d
  rw [e (i - b + 1) (by omega) (by omega)] at a2 a4
  rw [e (i + b - 1) (by omega) (by omega)] at a3 a4 d
  rw [e (i - b + 1 + 1) (by omega) (by omega), e (i + b - 1 - 1) (by omega) (by omega)] at a4
  rw [e (i + b - 1 - 1) (by omega) (by omega)] at d
  revert a1 a2 a3 a4 d
  generalize evol x u (i - b) = z; generalize evol x v (i - b) = z'
  generalize evol x u (i + b) = r; generalize evol x v (i + b) = r'
  generalize evol x v (i - b + 1) = c; generalize evol x v (i - b + 1 + 1) = y
  generalize evol x v (i + b - 1) = s; generalize evol x v (i + b - 1 - 1) = k
  revert z z' r r' c y s k
  decide

end
end Ruliology.CellularAutomata.Rule30JointOrFolds
