module

public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30Diagonals

/-!
# Northeast horizontal-`00` parity on a moving characteristic

For an initial left edge at `-w` and age `s ≥ w+1`, the head at `-1` is the XOR of the
white-pair parity along one characteristic and the parity of its length plus one. The traced
readings are at `(s-r,-1-r)`. At the last reading the bit is black on either edge parity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NortheastDoubleWhite
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteConfigs

def ray (x : Int→Bool) (s r : Nat) : Bool := evol x (s-r) (-1-(r:Int))
def doubleWhite (x : Int→Bool) (s r : Nat) : Bool :=
  !evol x (s-r) (-(r:Int)) && !evol x (s-r) (1-(r:Int))

def whiteParity (x : Int→Bool) (s : Nat) : Nat→Bool
  | 0 => false
  | n+1 => xor (whiteParity x s n) (doubleWhite x s (n+1))

theorem step_ray (x : Int→Bool) {s n : Nat} (room : n<s) :
    ray x s n=xor (ray x s (n+1)) (!(doubleWhite x s (n+1))) := by
  unfold ray doubleWhite
  rw [show s-n=(s-(n+1))+1 by omega]
  change rule (evol x (s-(n+1)) (-1-(n:Int)-1))
    (evol x (s-(n+1)) (-1-(n:Int))) (evol x (s-(n+1)) (-1-(n:Int)+1))=_
  rw [show -1-(n:Int)-1= -1-((n+1:Nat):Int) by omega,
    show -1-(n:Int)= -((n+1:Nat):Int) by omega,
    show -((n+1:Nat):Int)+1=1-((n+1:Nat):Int) by omega]
  exact (by decide : ∀ a b c : Bool,rule a b c=xor a (!( !b && !c))) _ _ _

theorem ray_telescope (x : Int→Bool) (s n : Nat) (room : n≤s) :
    ray x s 0=xor (ray x s n) (xor (n%2==1) (whiteParity x s n)) := by
  induction n with
  | zero =>
    change ray x s 0=xor (ray x s 0) false
    cases ray x s 0 <;> rfl
  | succ n ih =>
    rw [ih (by omega),step_ray x (by omega : n<s),whiteParity,Rule30Diagonals.parity_succ]
    exact (by decide : ∀ a b c d : Bool,
      xor (xor a (!d)) (xor b c)=xor a (xor (!b) (xor c d))) _ _ _ _

theorem edge_terminal {x : Int→Bool} {w s : Nat} (edge : (x (-(w:Int))=true ∧ ∀ p : Int,p< -(w:Int) → x p=false))
    (late : w+1≤s) : ray x s ((w+s-1)/2)=true := by
  let R := (w+s-1)/2
  have pos : 1≤s-R := by dsimp [R]; omega
  have terminal : -1-(R:Int)= -(w:Int)-(s-R:Nat) ∨
      -1-(R:Int)= -(w:Int)-(s-R:Nat)+1 := by
    dsimp [R]
    omega
  change evol x (s-R) (-1-(R:Int))=true
  rcases terminal with extreme | inner
  · rw [extreme]
    exact evol_left_edge edge.1 edge.2 (s-R)
  · obtain ⟨k,eq⟩ : ∃ k : Nat,s-R=k+1 := ⟨s-R-1,by omega⟩
    rw [inner,eq]
    exact Rule30CenterRuns.evol_left_edge_succ edge.1 edge.2 k

theorem head_eq_edge_parity {x : Int→Bool} {w s : Nat}
    (edge : (x (-(w:Int))=true ∧ ∀ p : Int,p< -(w:Int) → x p=false)) (late : w+1≤s) :
    evol x s (-1)=xor ((((w+s+1)/2)%2)==1) (whiteParity x s ((w+s-1)/2)) := by
  have show_head := ray_telescope x s ((w+s-1)/2) (by omega)
  rw [edge_terminal edge late] at show_head
  change evol x s (-1)=_ at show_head
  rw [show (w+s+1)/2=(w+s-1)/2+1 by omega,Rule30Diagonals.parity_succ]
  rw [show_head]
  exact (by decide : ∀ a b : Bool,xor true (xor a b)=xor (!a) b) _ _

end Ruliology.CellularAutomata.Rule30NortheastDoubleWhite
