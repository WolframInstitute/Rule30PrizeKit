module

public import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

/-! An infinite E2 gap walk avoiding 5 is constant. Among the seven forbidden pairs, only restoring 42 creates a mixed cycle avoiding 5. A finite seed realizes a first rejection at 23. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Gap42

open Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

abbrev Gap := Fin 6

private theorem forced (a b c : Gap) :
    pairOK 1 a b → pairOK 1 b c → a.val ≠ 5 → b.val ≠ 5 → c.val ≠ 5 →
    (a.val = 2 ∨ a.val = 3) ∧ b = a := by decide +revert

theorem constant_of_avoid_five (g : Nat → Gap)
    (legal : ∀ n, pairOK 1 (g n) (g (n+1)))
    (avoid : ∀ n, (g n).val ≠ 5) :
    ((g 0).val = 2 ∨ (g 0).val = 3) ∧ ∀ n, g n = g 0 := by
  have step (n : Nat) := forced _ _ _ (legal n) (legal (n+1))
    (avoid n) (avoid (n+1)) (avoid (n+2))
  refine ⟨(step 0).1, ?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (step n).2.trans ih

def mixedCycle (p q : Nat) : Bool := Id.run do
  let vertices := [2,3,4]
  let edge := fun a b => pairOK 1 a b || (a == p && b == q)
  return vertices.any fun a => vertices.any fun b =>
    a != b && edge a b && (edge b a || vertices.any fun c =>
      c != a && c != b && edge b c && edge c a)

theorem unique_restoration (p q : Gap) :
    2 ≤ p.val → 2 ≤ q.val → pairOK 1 p q = false →
    mixedCycle p q = (p.val == 4 && q.val == 2) := by decide +revert

theorem witness23 :
    (List.range 12).map (tr 2598) =
      [false,true,true,true,false,true,true,true,true,true,false,true] := by decide

end Ruliology.CellularAutomata.Rule30Gap42
