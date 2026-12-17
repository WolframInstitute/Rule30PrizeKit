module

public import Ruliology.CellularAutomata.Rule30Certificates.HybridTail
public import Ruliology.CellularAutomata.Rule30DrivenWindow
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenWestControl

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HybridNinety.TailControl
open Ruliology.CellularAutomata.Rule30Jen (rule EventuallyPeriodic)
open Ruliology.CellularAutomata.Rule30DrivenWindow (window_margin)
open Ruliology.CellularAutomata.Rule30DrivenWest.Control (mirror mirror_west mirror_white_from_two)

/-- Invert the Rule 90 equation eastward. Prescribing the two interface
traces determines every eastern site at every time, including time zero. -/
def fill (c e : Nat → Bool) : Nat → Nat → Bool
  | 0, t => c t
  | 1, t => e t
  | i+2, t => xor (fill c e i t) (fill c e (i+1) (t+1))

def joined (h : Nat → Int → Bool) (t : Nat) (i : Int) : Bool :=
  if i ≤ 0 then h t i else fill (fun s => h s 0) (fun s => h s 1) i.toNat t

theorem kept {h} {t : Nat} {i : Int} (hi : i ≤ 1) : joined h t i = h t i := by
  by_cases west : i ≤ 0
  · simp [joined,west]
  · have eq : i = 1 := by omega
    subst i; rfl

private theorem filled {h} (t i : Nat) :
    joined h t (i:Int) = fill (fun s => h s 0) (fun s => h s 1) i t := by
  cases i with
  | zero => rfl
  | succ i => simp [joined, show ¬(i:Int)+1 ≤ 0 by omega]

theorem law90 (h : Nat → Int → Bool) :
    TailNinety.EastStep (fun t i => joined h t (i:Int)) := by
  intro t i
  change joined h (t+1) ((i+1:Nat):Int) = xor (joined h t (i:Int)) (joined h t ((i+2:Nat):Int))
  simp only [filled, fill]
  rw [←Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Even for Rule 90 itself, allowing arbitrary eastern initial states
admits a singleton-west hybrid whose centre is white forever from tick 2.
Its eastern initial row cannot be eventually spatially periodic. -/
theorem arbitrary_east_counterexample :
    ∃ h : Nat → Int → Bool,
      Rule30DrivenWindow.Carpet.West h ∧
      (∀ i ≤ (0:Int), h 0 i = decide (i=0)) ∧
      TailNinety.EastStep (fun t i => h t (i:Int)) ∧
      (∀ n, h (2+n) 0 = false) ∧
      ¬ EventuallyPeriodic (fun i : Nat => h 0 (i:Int)) := by
  let h := joined mirror
  have west : Rule30DrivenWindow.Carpet.West h := by
    intro t i hi
    dsimp only [h]
    rw [kept (by omega), kept (show i-1 ≤ 1 by omega), kept (show i ≤ 1 by omega),
      kept (show i+1 ≤ 1 by omega), mirror_west t i hi]
  have seed (i : Int) (hi : i ≤ 0) : h 0 i = decide (i=0) := by
    rw [show h 0 i = mirror 0 i from kept (by omega)]
    rfl
  have white (n : Nat) : h (2+n) 0 = false := mirror_white_from_two n
  refine ⟨h, west, seed, law90 mirror, white, ?_⟩
  intro tail
  have cp : EventuallyPeriodic (fun t => h t 0) := by
    refine ⟨2,1,by decide,?_⟩
    intro t ht
    rw [show t+1=2+(t-1) by omega, show t=2+(t-2) by omega]
    simp only [white]
  obtain ⟨p,M,hp,windows⟩ := TailNinety.periodic_tail_windows (law90 mirror) tail cp
  obtain ⟨N,bound⟩ := window_margin west seed p M hp
  obtain ⟨a,b,ha,fit,centre,east⟩ := windows N
  have := bound a b ha east centre
  omega

end Ruliology.CellularAutomata.Rule30HybridNinety.TailControl
