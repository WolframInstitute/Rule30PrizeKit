module

public import Ruliology.CellularAutomata.Rule30GlobalRecognition.DecisionQuotient
public import Ruliology.CellularAutomata.Rule30GlobalRecognition.GlobalLemmas

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

namespace CenterBridge
open GlobalRecognition

private theorem evolve_eq (r t : Nat) (x : Int) :
    DecisionQuotient.evolve (DecisionQuotient.ruleBit r) DecisionQuotient.singleSeed t x = evolve r t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [DecisionQuotient.evolve, GlobalRecognition.evolve, GlobalRecognition.next, ih]
    rfl

theorem center_eq (r t : Nat) : DecisionQuotient.center r t = evolve r t 0 := evolve_eq r t 0

theorem reflected (r s : Nat)
    (h : ∀ a b c : Bool, ruleBit r a b c = ruleBit s c b a) (t : Nat) (x : Int) :
    evolve r t x = evolve s t (-x) := by
  induction t generalizing x with
  | zero => simp [evolve,seed]
  | succ t ih =>
    simp only [evolve,next,ih]
    rw [h]
    congr 1 <;> congr 1 <;> omega

theorem reflected_center (r s : Nat)
    (h : ∀ a b c : Bool, ruleBit r a b c = ruleBit s c b a) (t : Nat) :
    evolve r t 0 = evolve s t 0 := reflected r s h t 0

end CenterBridge

end Ruliology.CellularAutomata.Rule30GlobalRecognition
