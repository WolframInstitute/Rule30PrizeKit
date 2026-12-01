module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Black Wall Even Fibers

Relative to the white wall, the black wall flips only the low bit and only on a white input head. Distinct preimages of an even black-wall image are exactly `4m+2, 4m+3`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlackWallEvenFibers
open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm (F testBit_F_zero testBit_F_succ)

/-- One integer Rule 30 step with the right boundary held black.
The wall changes the low bit only when the input head is white. -/
def B (q : Nat) : Nat := F q ^^^ (1 - q % 2)

theorem testBit_B_zero (q : Nat) : (B q).testBit 0 = !q.testBit 1 := by
  rw [B, Nat.testBit_xor, testBit_F_zero]
  have parity : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases parity with h | h <;> simp only [Nat.testBit_zero, h] <;> cases q.testBit 1 <;> rfl

theorem testBit_B_succ (q k : Nat) :
    (B q).testBit (k + 1) = xor (q.testBit (k + 2)) (q.testBit (k + 1) || q.testBit k) := by
  have mask : (1 - q % 2).testBit (k + 1) = false := by
    rw [Nat.testBit_succ, show (1 - q % 2) / 2 = 0 by omega, Nat.zero_testBit]
  rw [B, Nat.testBit_xor, testBit_F_succ, mask, Bool.xor_false]

private theorem cancel_mask (a b d : Bool) (h : ((a ^^ d)=(b ^^ d))) : a=b := by
  cases a <;> cases b <;> cases d <;> simp_all

private theorem true_of_not_false {b : Bool} (h : (!b)=false) : b=true := by
  cases b <;> simp_all

/-- Changing the right boundary from white to black flips only bit zero, and only on a white input head. -/
theorem boundary_flip (q : Nat) : B q = F q ^^^ (1 - q % 2) := rfl

/-- Two preimages of the same even output differ only in the choice of the head bit. -/
theorem even_fiber (p q : Nat) : B p=B q ∧ (B p).testBit 0=false ↔
    p/2=q/2 ∧ p.testBit 1=true := by
  constructor
  · rintro ⟨same,even⟩
    have zeroQ : (B q).testBit 0=false := by rwa [← same]
    have pOne : p.testBit 1=true := by rw [testBit_B_zero] at even; exact true_of_not_false even
    have qOne : q.testBit 1=true := by rw [testBit_B_zero] at zeroQ; exact true_of_not_false zeroQ
    have pair (k : Nat) : p.testBit (k+1)=q.testBit (k+1) ∧ p.testBit (k+2)=q.testBit (k+2) := by
      induction k with
      | zero =>
        have out := congrArg (fun n : Nat => n.testBit 1) same
        change (B p).testBit (0+1)=(B q).testBit (0+1) at out
        rw [testBit_B_succ,testBit_B_succ] at out
        simp only [pOne,qOne,Bool.true_or] at out
        exact ⟨pOne.trans qOne.symm, cancel_mask _ _ _ out⟩
      | succ k ih =>
        have out := congrArg (fun n : Nat => n.testBit (k+2)) same
        change (B p).testBit ((k+1)+1)=(B q).testBit ((k+1)+1) at out
        rw [testBit_B_succ,testBit_B_succ,ih.1,ih.2] at out
        exact ⟨ih.2,cancel_mask _ _ _ out⟩
    refine ⟨Nat.eq_of_testBit_eq (fun k => ?_),pOne⟩
    simpa only [Nat.testBit_succ] using (pair k).1
  · rintro ⟨upper,pOne⟩
    have tail (k : Nat) : p.testBit (k+1)=q.testBit (k+1) := by
      rw [Nat.testBit_succ,Nat.testBit_succ,upper]
    have qOne : q.testBit 1=true := (tail 0).symm.trans pOne
    refine ⟨Nat.eq_of_testBit_eq (fun k => ?_),by rw [testBit_B_zero,pOne]; rfl⟩
    cases k with
    | zero => rw [testBit_B_zero,testBit_B_zero,pOne,qOne]
    | succ k =>
      cases k with
      | zero => simp only [testBit_B_succ,pOne,qOne,Bool.true_or,tail 1]
      | succ k => rw [testBit_B_succ,testBit_B_succ,tail k,tail (k+1),tail (k+2)]

theorem ordered_even_collision {p q : Nat} (strict : p<q) :
    B p=B q ∧ (B p).testBit 0=false ↔ ∃ m, p=4*m+2 ∧ q=4*m+3 := by
  rw [even_fiber]
  constructor
  · rintro ⟨upper,one⟩
    change p.testBit (0+1)=true at one
    rw [Nat.testBit_succ,Nat.testBit_zero] at one
    have parity : (p/2)%2=1 := by simpa using one
    exact ⟨p/4, by omega, by omega⟩
  · rintro ⟨m,rfl,rfl⟩
    refine ⟨by omega,?_⟩
    change (4*m+2).testBit (0+1)=true
    rw [Nat.testBit_succ,Nat.testBit_zero,show ((4*m+2)/2)%2=1 by omega]
    rfl

end Ruliology.CellularAutomata.Rule30BlackWallEvenFibers
