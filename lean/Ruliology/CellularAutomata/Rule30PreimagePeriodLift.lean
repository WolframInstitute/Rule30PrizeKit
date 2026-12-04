module

public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync

/-!
# Preimage Period Lift

A mixed period-`p` westward image tail gives eventual predecessor period `2p`. A block `0 1^n 0 b` resets exactly when `n % 3 = 1`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PreimagePeriodLift
open Rule30AlternatingPreimageSync (carry scan scan_physical west)

abbrev Carry := Bool × Bool

theorem scan_append (image : Nat→Bool) (state : Carry) (n m : Nat) :
    scan image state (n+m)=scan (fun i=>image (n+i)) (scan image state n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change carry (scan image state (n+m)) (image (n+m)) =
      carry (scan (fun i=>image (n+i)) (scan image state n) m) (image (n+m))
    rw [ih]

private theorem after_01 (s : Carry) :
    carry (carry s false) true=(false,true) ∨ carry (carry s false) true=(true,false) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem two_values {α : Type} (f : α→α) (a b x : α)
    (range : ∀ s,f s=a ∨ f s=b) : f (f (f (f x)))=f (f x) := by
  rcases range x with hx|hx <;> rcases range a with ha|ha <;> rcases range b with hb|hb <;>
    simp [hx,ha,hb]

private theorem image_multiples (image : Nat→Bool) (p : Nat)
    (per : ∀ i,image (i+p)=image i) (k j : Nat) : image (p*k+j)=image j := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.zero_add]
  | succ k ih =>
    rw [Nat.mul_succ,show p*k+p+j=(p*k+j)+p by omega,per,ih]

/-- A mixed cyclic image with a `01` anchor needs at most two image periods before the carry is periodic. -/
theorem scan_period_two (image : Nat→Bool) (init : Carry) (p : Nat) (positive : 2≤p)
    (per : ∀ i,image (i+p)=image i) (zero : image 0=false) (one : image 1=true)
    (n : Nat) (late : 2*p≤n) : scan image init (n+2*p)=scan image init n := by
  let F := fun s=>scan image s p
  let a := scan (fun i=>image (2+i)) (false,true) (p-2)
  let b := scan (fun i=>image (2+i)) (true,false) (p-2)
  have range (s : Carry) : F s=a ∨ F s=b := by
    have splitAt : F s=scan (fun i=>image (2+i)) (scan image s 2) (p-2) := by
      conv => lhs; unfold F; rw [show p=2+(p-2) by omega]
      exact scan_append image s 2 (p-2)
    rw [splitAt]
    have firstTwo : scan image s 2=carry (carry s false) true := by
      change carry (carry s (image 0)) (image 1)=_
      rw [zero,one]
    rcases after_01 s with left|right
    · exact Or.inl (by rw [firstTwo,left])
    · exact Or.inr (by rw [firstTwo,right])
  have times (k : Nat) : (fun i=>image (p*k+i))=image := funext (image_multiples image p per k)
  have block (k : Nat) : scan image init (p*(k+1))=F (scan image init (p*k)) := by
    rw [Nat.mul_succ, scan_append, times k]
  have atTwo : scan image init (p*2)=F (F init) := by
    change scan image init (p*(1+1))=F (F init)
    rw [block 1]
    change F (scan image init (p*(0+1)))=F (F init)
    rw [block 0]
    rfl
  have atFour : scan image init (p*4)=F (F (F (F init))) := by
    change scan image init (p*(3+1))=F (F (F (F init)))
    rw [block 3]
    change F (scan image init (p*(2+1)))=F (F (F (F init)))
    rw [block 2,atTwo]
  have cycles : scan image init (p*4)=scan image init (p*2) := by
    rw [atFour,atTwo]
    exact two_values F a b init range
  let k := n-2*p
  rw [show n+2*p=p*4+k by omega, show n=p*2+k by omega, scan_append,scan_append,
    times 4,times 2,cycles]

private theorem has_adjacent_01 (image : Nat→Bool) (p : Nat) (positive : 0<p)
    (per : ∀ i,image (i+p)=image i) (white : ∃ i,image i=false) (black : ∃ i,image i=true) :
    ∃ i,image i=false ∧ image (i+1)=true := by
  by_cases h : ∃ i,image i=false ∧ image (i+1)=true
  · exact h
  obtain ⟨w,white⟩ := white
  obtain ⟨b,black⟩ := black
  have stays (k : Nat) : image (w+k)=false := by
    induction k with
    | zero => exact white
    | succ k ih =>
      cases hb : image (w+(k+1)) with
      | false => rfl
      | true => exact (h ⟨w+k,ih,by simpa only [Nat.add_assoc] using hb⟩).elim
  have late : w≤p*w+b := by
    have := Nat.mul_le_mul_right w (show 1≤p by omega)
    simpa only [Nat.one_mul] using Nat.le_trans this (Nat.le_add_right (p*w) b)
  have dead := stays (p*w+b-w)
  rw [show w+(p*w+b-w)=p*w+b by omega,image_multiples image p per w b,black] at dead
  contradiction

/-- A nonconstant periodic image tail of period `p` lifts to a preimage tail of period `2*p`. -/
theorem mixed_periodic_tail (x : Int→Bool) (t : Nat) (d : Int) (p : Nat) (positive : 2≤p)
    (per : ∀ i : Nat,west x (t+1) (d+(i+p:Nat))=west x (t+1) (d+i))
    (white : ∃ i : Nat,west x (t+1) (d+i)=false) (black : ∃ i : Nat,west x (t+1) (d+i)=true) :
    ∃ start : Nat, ∀ n : Nat, start≤n → west x t (d+(n+2*p:Nat))=west x t (d+n) := by
  let image := fun i : Nat=>west x (t+1) (d+i)
  obtain ⟨a,zero,one⟩ := has_adjacent_01 image p (by omega) per white black
  let D : Int := d+a
  let I := fun i : Nat => west x (t+1) (D+i)
  have reads (i : Nat) : I i=image (a+i) := by
    unfold I image D
    rw [Int.natCast_add, Int.add_assoc]
  have period (j : Nat) : I (j+p)=I j := by
    rw [reads,reads,← Nat.add_assoc]
    exact per (a+j)
  refine ⟨a+2*p,fun n fit => ?_⟩
  let k := n-a
  have h := scan_period_two I (west x t (D-1),west x t D) p positive period
    (by simpa only [reads,Nat.add_zero] using zero) (by simpa only [reads] using one) k (by omega)
  unfold I at h
  rw [scan_physical,scan_physical] at h
  have h' := congrArg Prod.snd h
  change west x t (D+↑(k+2*p))=west x t (D+↑k) at h'
  have left : D+↑(k+2*p)=d+↑(n+2*p) := by unfold D k; omega
  have right : D+↑k=d+↑n := by unfold D k; omega
  rwa [left,right] at h'

def blackRun (s : Carry) : Nat→Carry
  | 0 => s
  | n+1 => carry (blackRun s n) true

def resetRun (n : Nat) (b : Bool) (s : Carry) : Carry :=
  carry (carry (blackRun (carry s false) n) false) b

private theorem black_phase (s : Carry) (n : Nat) : blackRun s (n+4)=blackRun s (n+1) := by
  induction n with
  | zero =>
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  | succ n ih =>
    change carry (blackRun s (n+4)) true=carry (blackRun s (n+1)) true
    rw [ih]

private theorem black_mod_three (s : Carry) (n : Nat) : blackRun s (n+1)=blackRun s (n%3+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n<3
    · rw [Nat.mod_eq_of_lt short]
    rw [show n+1=(n-3)+4 by omega,black_phase,ih (n-3) (by omega),
      show (n-3)%3=n%3 by omega]

private theorem reset_small : ∀ (k : Fin 4) (b a c : Bool),
    (k.val%3=1 → resetRun k.val b (a,c)=(true,!b)) ∧
    (k.val%3≠1 → resetRun k.val b (false,false)≠resetRun k.val b (true,true)) := by decide +kernel

/-- Exactly the length-one-modulo-three black runs synchronize within `0 1^n 0 b`. -/
theorem reset_block (n : Nat) (b : Bool) :
    (∀ a c : Bool, resetRun n b (a,c)=(true,!b)) ↔ n%3=1 := by
  have small : ∃ k : Fin 4, k.val%3=n%3 ∧ ∀ s, resetRun n b s=resetRun k.val b s := by
    cases n with
    | zero => exact ⟨0,rfl,fun _=>rfl⟩
    | succ n =>
      refine ⟨⟨n%3+1,by omega⟩,by change (n%3+1)%3=(n+1)%3; omega,fun s=>?_⟩
      unfold resetRun
      rw [black_mod_three]
  obtain ⟨k,phase,equal⟩ := small
  constructor
  · intro all
    by_cases yes : n%3=1
    · exact yes
    have no := (reset_small k b false false).2 (by omega)
    have collision := (all false false).trans (all true true).symm
    rw [equal,equal] at collision
    exact (no collision).elim
  · intro phaseOne a c
    rw [equal]
    exact (reset_small k b a c).1 (by omega)

end Ruliology.CellularAutomata.Rule30PreimagePeriodLift
