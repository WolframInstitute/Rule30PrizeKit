module

public import Ruliology.CellularAutomata.Rule30Certificates.HybridTailControl

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30HybridNinety.DenseControl
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30DrivenWindow (masked_window_margin)
open Ruliology.CellularAutomata.Rule30DrivenWindow.Carpet (West)
open Ruliology.CellularAutomata.Rule30HybridNinety.TailControl (joined kept law90)

/-- Evolve the requested prefix by Rule 90 up to K, then choose site 1
to equal site -1. Its value is computed from the preceding western row. -/
private def feedback (x : Nat → Bool) (K : Nat) : Nat → Int → Bool
  | 0, i => if i ≤ 0 then decide (i=0) else x i.toNat
  | t+1, i =>
    if i ≤ 0 then rule (feedback x K t (i-1)) (feedback x K t i) (feedback x K t (i+1))
    else if t < K then xor (feedback x K t (i-1)) (feedback x K t (i+1))
    else rule (feedback x K t (-2)) (feedback x K t (-1)) (feedback x K t 0)

private theorem triangle {w : Nat → Int → Bool} {K : Nat}
    (early : ∀ t, t < K → ∀ i : Nat, w (t+1) ((i+1:Nat):Int) =
      xor (w t (i:Int)) (w t ((i+2:Nat):Int))) :
    ∀ i t : Nat, i+t ≤ K → joined w t (i:Int) = w t (i:Int) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro t ht
    by_cases near : i ≤ 1
    · exact kept (by omega)
    obtain ⟨r,rfl⟩ : ∃ r, i=r+2 := ⟨i-2,by omega⟩
    have old := early t (by omega) r
    have new := law90 w t r
    have lr := ih r (by omega) t (by omega)
    have mid := ih (r+1) (by omega) (t+1) (by omega)
    change joined w (t+1) ((r+1:Nat):Int) = xor (joined w t (r:Int)) (joined w t ((r+2:Nat):Int)) at new
    rw [mid, lr, old] at new
    exact (Bool.xor_right_inj.mp new).symm

/-- Every cylinder of initial eastern rows contains a completion making
the centre permanently white after some finite time, keeping the same
singleton west and both prescribed local laws. -/
theorem eventually_white_completion (x : Nat → Bool) (K : Nat) :
    ∃ h : Nat → Int → Bool, West h ∧
      (∀ i ≤ (0:Int), h 0 i = decide (i=0)) ∧
      TailNinety.EastStep (fun t i => h t (i:Int)) ∧
      (∀ i : Nat, 1 ≤ i → i ≤ K → h 0 (i:Int) = x i) ∧
      ∃ S, ∀ t, S ≤ t → h t 0 = false := by
  let w := feedback x K
  have law : West w := by
    intro t i hi
    simp [w,feedback,hi]
  have initial (i : Int) (hi : i ≤ 0) : w 0 i = decide (i=0) := by simp [w, feedback, hi]
  have eqSide (n : Nat) (hn : K+1 ≤ n) : w n 1 = w n (-1) := by
    obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1, by omega⟩
    simp [w, feedback, show ¬t<K by omega]
  obtain ⟨S,hS,wS⟩ : ∃ S, K+1 ≤ S ∧ w S 0 = false := by
    apply Classical.byContradiction
    intro none
    have dark (t : Nat) (ht : K+1 ≤ t) : w t 0 = true := by
      cases e : w t 0 with
      | true => rfl
      | false => exact (none ⟨t,ht,e⟩).elim
    obtain ⟨N, bound⟩ := masked_window_margin law initial 1 0 (by decide)
    let a := max N (K+1)
    have early : K+1 ≤ a := Nat.le_max_right _ _
    have bad := bound a (2*a) (Nat.le_max_left _ _)
      (fun t lo _ => (dark (t+1) (by omega)).trans (dark t (by omega)).symm)
      (fun t lo _ => by simp [dark (t+1) (by omega),dark t (by omega)])
    omega
  have lock (n : Nat) : w (S+n) 0 = false := by
    induction n with
    | zero => simpa using wS
    | succ n ih =>
      rw [←Nat.add_assoc, law _ 0 (by decide), show (0:Int)-1 = -1 by rfl,
        Int.zero_add,ih,eqSide (S+n) (by omega)]
      simp [rule]
  have newLaw : West (joined w) := by
    intro t i hi
    rw [kept (by omega), kept (show i-1 ≤ 1 by omega), kept (show i ≤ 1 by omega),
      kept (show i+1 ≤ 1 by omega), law t i hi]
  have early (t : Nat) (ht : t < K) (i : Nat) :
      w (t+1) ((i+1:Nat):Int) = xor (w t (i:Int)) (w t ((i+2:Nat):Int)) := by
    simp [w, feedback,show ¬(i:Int)+1 ≤ 0 by omega,ht]
    rw [show (i:Int)+1+1 = (i:Int)+2 by omega]
  refine ⟨joined w,newLaw,fun i hi => (kept (by omega)).trans (initial i hi),law90 w,?_,S,?_⟩
  · intro i hi hiK
    rw [triangle early i 0 (by omega)]
    simp [w, feedback, show i ≠ 0 by omega]
  · intro t ht
    rw [kept (by decide),show t=S+(t-S) by omega,lock]

end Ruliology.CellularAutomata.Rule30HybridNinety.DenseControl
