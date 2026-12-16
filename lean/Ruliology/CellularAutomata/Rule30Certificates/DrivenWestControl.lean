module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenWest

/-! Positive and negative controls for driven-west transfer. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWest.Control
open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips (History)

theorem freeWest : West Rule30EffectiveCyclicStrips.edge where
  step t i _ := Rule30EffectiveCyclicStrips.genuine_law t i
  dark t i hi := by
    apply Rule30Jen.cell_eq_false_of_lt
    omega
  edge t := by simpa [Rule30EffectiveCyclicStrips.edge] using Rule30Jen.cell_left_edge t

theorem free_count : ∀ j, count Rule30EffectiveCyclicStrips.edge j = Rule30LeftReset.whiteCount j
  | 0 => rfl
  | j+1 => by
    simp only [count, Rule30LeftReset.whiteCount, free_count j]
    rfl

theorem free_wall (n : Nat) : wall freeWest n = Rule30EffectiveCyclicStrips.wall n := by
  have us := Classical.choose_spec (exists_rank freeWest n)
  have kit := Classical.choose_spec (Rule30EffectiveCyclicStrips.exists_rank n)
  change n+1 ≤ count _ (wall freeWest n) ∧ ∀ i < wall freeWest n, ¬ n+1 ≤ count _ i at us
  change n+1 ≤ Rule30LeftReset.whiteCount (Rule30EffectiveCyclicStrips.wall n) ∧
    ∀ i < Rule30EffectiveCyclicStrips.wall n, ¬ n+1 ≤ Rule30LeftReset.whiteCount i at kit
  simp only [free_count] at us
  rcases Nat.lt_trichotomy (wall freeWest n) (Rule30EffectiveCyclicStrips.wall n) with lt | eq | gt
  · exact (kit.2 _ lt us.1).elim
  · exact eq
  · exact (us.2 _ gt kit.1).elim

/-- Rule 30 west and at zero, reflected Rule 30 (Rule 86) east. -/
def mirror : History
  | 0, i => decide (i=0)
  | t+1, i =>
    if i ≤ 0 then rule (mirror t (i-1)) (mirror t i) (mirror t (i+1))
    else rule (mirror t (i+1)) (mirror t i) (mirror t (i-1))

theorem mirror_west (t : Nat) (i : Int) (hi : i ≤ 0) :
    mirror (t+1) i = rule (mirror t (i-1)) (mirror t i) (mirror t (i+1)) := by
  simp [mirror,hi]

theorem mirror_symmetric (t : Nat) : ∀ i : Int, mirror t (-i) = mirror t i := by
  induction t with
  | zero => intro i; simp [mirror]
  | succ t ih =>
    intro i
    by_cases hz : i = 0
    · simp [hz]
    · simp only [mirror]
      rw [show -i-1 = -(i+1) by omega, show -i+1 = -(i-1) by omega,
        ih (i+1), ih (i-1), ih i]
      by_cases h : i ≤ 0
      · simp [h, show ¬ -i ≤ 0 by omega]
      · simp [h, show -i ≤ 0 by omega]

/-- The centre is white at tick 2 and stays white forever. -/
theorem mirror_white_from_two : ∀ n, mirror (2+n) 0 = false
  | 0 => by decide
  | n+1 => by
    have step := mirror_west (2+n) 0 (by decide)
    simp only [Int.zero_sub, Int.zero_add, mirror_white_from_two n, rule,
      Bool.false_or, mirror_symmetric (2+n) 1, Bool.xor_self] at step
    exact step

/-- The white-run margin for the genuine singleton in Rule30SettledBarrier
cannot be transferred to a west with unrestricted eastern dynamics. -/
theorem mirror_defeats_white_margin :
    ¬ ∃ A, ∀ a, A ≤ a → ∀ L,
      (∀ i, i < L → mirror (a+i) 0 = false) → L ≤ a := by
  rintro ⟨A,h⟩
  obtain bad := h (2+A) (by omega) (3+A) (fun i _ => by
    simpa [Nat.add_assoc] using mirror_white_from_two (A+i))
  omega

end Ruliology.CellularAutomata.Rule30DrivenWest.Control
