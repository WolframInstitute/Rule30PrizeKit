module

public import Std.Tactic

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30GlobalRecognition

namespace HalflineInvariant

/-- A finite list window on a half-infinite row. -/
def window (u : Nat → A) (x : Nat) : Nat → List A
  | 0 => []
  | n+1 => u x :: window u (x+1) n

def advance (f : A → A → A → A) : List A → List A
  | a::b::c::rest => f a b c :: advance f (b::c::rest)
  | _ => []

def boundary (f : A → A → A → A) (g : A → A → A) : List A → List A
  | a::b::rest => g a b :: advance f (a::b::rest)
  | _ => []

theorem window_append (u : Nat → A) (x L : Nat) :
    window u x (L+1) = window u x L ++ [u (x+L)] := by
  induction L generalizing x with
  | zero => simp [window]
  | succ L ih =>
    change u x :: window u (x+1) (L+1) = (u x :: window u (x+1) L) ++ [u (x+(L+1))]
    rw [ih (x+1),List.cons_append,show x+1+L=x+(L+1) by omega]

theorem window_range_map (u : Nat → A) (x L : Nat) :
    window u x L = (List.range L).map (fun i => u (x+i)) := by
  induction L with
  | zero => rfl
  | succ L ih => rw [window_append, ih, List.range_succ, List.map_append]; rfl

private theorem shift (u : Nat → A) (x L : Nat) (hL : L>0) :
    (window u x L).drop 1 ++ [u (x+L)] = window u (x+1) L := by
  cases L with
  | zero => omega
  | succ L =>
    change window u (x+1) L ++ [u (x+(L+1))] = window u (x+1) (L+1)
    rw [window_append,show x+(L+1)=x+1+L by omega]

private theorem shift2 (u : Nat → A) (x L : Nat) (hL : L>0) :
    (window u x L ++ [u (x+L)]).drop 2 ++ [u (x+L+1)] = window u (x+2) L := by
  rw [← window_append]
  cases L with
  | zero => omega
  | succ L =>
    change window u (x+1+1) L ++ [u (x+(L+1)+1)] = window u (x+2) (L+1)
    rw [window_append,show x+1+1=x+2 by omega,show x+(L+1)+1=x+2+L by omega]

private theorem advance_window (u v : Nat → A) (f : A → A → A → A)
    (step : ∀ x, v (x+1)=f (u x) (u (x+1)) (u (x+2))) (x L : Nat) :
    advance f (window u x (L+2)) = window v (x+1) L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih =>
    change f (u x) (u (x+1)) (u (x+1+1)) :: advance f (window u (x+1) (L+2)) = v (x+1) :: window v (x+1+1) L
    rw [show x+1+1=x+2 by omega,← step x,ih (x+1)]

private theorem boundary_window (u v : Nat → A) (f : A → A → A → A) (g : A → A → A)
    (step : ∀ x, v (x+1)=f (u x) (u (x+1)) (u (x+2)))
    (step0 : v 0=g (u 0) (u 1)) (L : Nat) (hL : L>0) :
    boundary f g (window u 0 (L+1)) = window v 0 L := by
  cases L with
  | zero => omega
  | succ L =>
    simp only [window, boundary, step0, Nat.zero_add]
    congr 1
    have hh := advance_window u v f step 0 L
    simpa only [window, Nat.zero_add] using hh

/-- Local inductiveness under arbitrary time and spatially tagged classes.
This theorem covers the entire infinite half-line with a special left endpoint.
The `valid0` condition expresses the equality of the folded pair at the axis. -/
theorem certified_forever [Inhabited A] (row : Nat → Nat → A) (f : A → A → A → A) (g : A → A → A)
    (L : Nat) (hL : L>0) (valid0 good : A → Prop)
    (allowed : Nat → Nat → List A → Prop)
    (dyn : ∀ t x, row (t+1) (x+1)=f (row t x) (row t (x+1)) (row t (x+2)))
    (dyn0 : ∀ t, row (t+1) 0=g (row t 0) (row t 1))
    (valid : ∀ t, valid0 (row t 0))
    (goodall : ∀ t x, good (row t x))
    (initial : ∀ x, allowed 0 x (window (row 0) x L))
    (interior : ∀ t x w a b, allowed t x w → good a → good b → allowed t (x+1) (w.drop 1 ++ [a]) →
      allowed t (x+2) ((w++[a]).drop 2 ++ [b]) →
      allowed (t+1) (x+1) (advance f (w++[a,b])))
    (at0 : ∀ t w a, allowed t 0 w → valid0 (w.head!) → good a →
      allowed t 1 (w.drop 1 ++ [a]) → allowed (t+1) 0 (boundary f g (w++[a]))) :
    ∀ t x, allowed t x (window (row t) x L) := by
  intro t
  induction t with
  | zero => exact initial
  | succ t ih =>
    intro x
    cases x with
    | zero =>
      let w := window (row t) 0 L
      have hhead : valid0 (w.head!) := by
        dsimp [w]
        cases L with
        | zero => omega
        | succ L => exact valid t
      have hshift : w.drop 1 ++ [row t L] = window (row t) 1 L := by
        simpa only [w,Nat.zero_add] using shift (row t) 0 L hL
      have hwide : w++[row t L] = window (row t) 0 (L+1) := by
        simpa only [w,Nat.zero_add] using (window_append (row t) 0 L).symm
      have H := at0 t w (row t L) (ih 0) hhead (goodall t L) (by rw [hshift]; exact ih 1)
      rw [hwide,boundary_window (row t) (row (t+1)) f g (dyn t) (dyn0 t) L hL] at H
      exact H
    | succ x =>
      let w := window (row t) x L
      have hshift := shift (row t) x L hL
      have hshift2 := shift2 (row t) x L hL
      have hwide : w++[row t (x+L),row t (x+L+1)] = window (row t) x (L+2) := by
        rw [window_append (row t) x (L+1),window_append (row t) x L]
        change w++[row t (x+L),row t (x+L+1)]=w++[row t (x+L)]++[row t (x+(L+1))]
        simp only [List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc]
      have H := interior t x w (row t (x+L)) (row t (x+L+1)) (ih x) (goodall t (x+L)) (goodall t (x+L+1))
        (by rw [show w.drop 1 ++ [row t (x+L)]=_ from hshift]; exact ih (x+1))
        (by rw [show (w++[row t (x+L)]).drop 2++[row t (x+L+1)]=_ from hshift2]; exact ih (x+2))
      rw [hwide,advance_window (row t) (row (t+1)) f (dyn t) x L] at H
      exact H

end HalflineInvariant

end Ruliology.CellularAutomata.Rule30GlobalRecognition
