module

public import Ruliology.CellularAutomata.Rule30PreimageResetLanguage
public import Ruliology.CellularAutomata.Rule30BlackWallEvenFibers

/-!
# Nat Preimage Collisions

Either wall and the head bit determine the finite preimage. Distinct white-wall preimages and distinct black-wall preimages of odd outputs require a reset factor in the corresponding padded image.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NatPreimageCollisions
open Rule30BlackWallEvenFibers (B testBit_B_zero testBit_B_succ)
open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm (F testBit_F_zero testBit_F_succ)
open Rule30AlternatingPreimageSync (carry)
open Rule30PreimagePeriodLift (Carry)
open Rule30PreimageResetLanguage (ContainsReset reset_language)

def driven (wall : Bool) (q : Nat) : Nat := if wall then B q else F q

def bits (image start n : Nat) : List Bool := (List.range n).map (fun i=>image.testBit (start+i))

private theorem bits_append (image start n : Nat) :
    bits image start (n+1)=bits image start n++[image.testBit (start+n)] := by
  simp [bits,List.range_succ]

private theorem bits_uncons (image start n : Nat) :
    bits image start (n+1)=image.testBit start :: bits image (start+1) n := by
  unfold bits
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  change image.testBit (start+(i+1))=image.testBit (start+1+i)
  rw [show start+(i+1)=start+1+i by omega]

def pairAt (wall : Bool) (q : Nat) : Nat→Carry
  | 0 => (wall,q.testBit 0)
  | d+1 => (q.testBit d,q.testBit (d+1))

theorem bit_zero (wall : Bool) (q : Nat) :
    (driven wall q).testBit 0=(q.testBit 1 ^^ (q.testBit 0 || wall)) := by
  cases wall
  · exact (testBit_F_zero q).trans (by rw [Bool.or_false])
  · rw [show driven true q=B q by rfl,testBit_B_zero,Bool.or_true]
    cases q.testBit 1 <;> rfl

theorem bit_succ (wall : Bool) (q k : Nat) :
    (driven wall q).testBit (k+1)=(q.testBit (k+2) ^^ (q.testBit (k+1) || q.testBit k)) := by
  cases wall
  · exact testBit_F_succ q k
  · exact testBit_B_succ q k

private theorem xor_twice (a b : Bool) : ((a ^^ b) ^^ b)=a := by cases a <;> cases b <;> rfl

theorem carry_step (wall : Bool) (q d : Nat) :
    carry (pairAt wall q d) ((driven wall q).testBit d)=pairAt wall q (d+1) := by
  cases d with
  | zero =>
    change (q.testBit 0, (driven wall q).testBit 0 ^^ (wall || q.testBit 0)) = (q.testBit 0,q.testBit 1)
    rw [bit_zero,Bool.or_comm wall,xor_twice]
  | succ k =>
    change (q.testBit (k+1), (driven wall q).testBit (k+1) ^^ (q.testBit k || q.testBit (k+1))) =
      (q.testBit (k+1),q.testBit (k+2))
    rw [bit_succ,Bool.or_comm (q.testBit k),xor_twice]

theorem read_bits (wall : Bool) (q start n : Nat) :
    (bits (driven wall q) start n).foldl carry (pairAt wall q start)=pairAt wall q (start+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bits_append,List.foldl_append,ih]
    exact carry_step wall q (start+n)

theorem same_head_injective (wall : Bool) (p q : Nat) (image : driven wall p=driven wall q)
    (head : p.testBit 0=q.testBit 0) : p=q := by
  have init : pairAt wall p 0=pairAt wall q 0 := by simp only [pairAt,head]
  apply Nat.eq_of_testBit_eq
  intro d
  have fromP := read_bits wall p 0 d
  rw [image,init] at fromP
  have same := congrArg Prod.snd (fromP.symm.trans (read_bits wall q 0 d))
  rw [Nat.zero_add] at same
  cases d <;> exact same

private theorem empty_pair (wall : Bool) (q cut : Nat) (large : q.log2+1≤cut) :
    pairAt wall q (cut+1)=(false,false) := by
  have atCut : q.testBit cut=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) large))
  have later : q.testBit (cut+1)=false := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [pairAt,atCut,later]

private theorem chosen_bit (a b c : Bool) (apart : a≠b) : c=a ∨ c=b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem starts_F (s : Carry) (b : Bool) : ∃ h : Bool,
    carry (carry s false) b=carry (false,h) b := by
  rcases s with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> decide

/-- Every distinct white-wall collision exposes a synchronizing factor in a finite image prefix. -/
theorem F_collision_reset (p q : Nat) (image : F p=F q) (apart : p≠q) :
    ∃ n, ContainsReset (false :: bits (F p) 0 n) := by
  let k := max (p.log2+1) (q.log2+1)
  let first := (F p).testBit 0
  let tail := bits (F p) 1 k
  have hp : p.log2+1≤k := by unfold k; omega
  have hq : q.log2+1≤k := by unfold k; omega
  have different : p.testBit 0≠q.testBit 0 := fun h =>
    apart (same_head_injective false p q image h)
  have pRun : tail.foldl carry (carry (false,p.testBit 0) first)=(false,false) := by
    change (bits (driven false p) 1 k).foldl carry
      (carry (pairAt false p 0) ((driven false p).testBit 0))=(false,false)
    rw [carry_step,read_bits,show 1+k=k+1 by omega,empty_pair false p k hp]
  have qRun : tail.foldl carry (carry (false,q.testBit 0) first)=(false,false) := by
    unfold tail first
    rw [image]
    change (bits (driven false q) 1 k).foldl carry
      (carry (pairAt false q 0) ((driven false q).testBit 0))=(false,false)
    rw [carry_step,read_bits,show 1+k=k+1 by omega,empty_pair false q k hq]
  refine ⟨k+1,(reset_language _).1 ?_⟩
  rw [bits_uncons]
  have ms (s : Carry) : (false :: first :: tail).foldl carry s=(false,false) := by
    obtain ⟨h,start⟩ := starts_F s first
    change tail.foldl carry (carry (carry s false) first)=(false,false)
    rw [start]
    rcases chosen_bit _ _ h different with h|h
    · rw [h,pRun]
    · rw [h,qRun]
  exact fun a b => (ms a).trans (ms b).symm

theorem F_injective_without_reset (p q : Nat) (image : F p=F q)
    (noReset : ∀ n, ¬ ContainsReset (false :: bits (F p) 0 n)) : p=q := by
  by_cases same : p=q
  · exact same
  obtain ⟨n,hit⟩ := F_collision_reset p q image same
  exact (noReset n hit).elim

private theorem starts_B (s : Carry) : ∃ h : Bool,
    carry (carry (carry s false) true) true=(h,false) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem height_one (q : Nat) (odd : (B q).testBit 0=true) : q.testBit 1=false := by
  rw [testBit_B_zero] at odd
  cases h : q.testBit 1 <;> simp_all

theorem B_odd_collision_reset (p q : Nat) (image : B p=B q) (apart : p≠q)
    (odd : (B p).testBit 0=true) : ∃ n, ContainsReset ([false,true,true] ++ bits (B p) 1 n) := by
  let k := max (p.log2+1) (q.log2+1)
  have hp : p.log2+1≤k := by unfold k; omega
  have hq : q.log2+1≤k := by unfold k; omega
  have different : p.testBit 0≠q.testBit 0 := fun h =>
    apart (same_head_injective true p q image h)
  have pStart : pairAt true p 1=(p.testBit 0,false) := by simp only [pairAt,height_one p odd]
  have qStart : pairAt true q 1=(q.testBit 0,false) := by
    simp only [pairAt,height_one q (image ▸ odd)]
  have pRun : (bits (B p) 1 k).foldl carry (p.testBit 0,false)=(false,false) := by
    change (bits (driven true p) 1 k).foldl carry (p.testBit 0,false)=(false,false)
    rw [←pStart,read_bits,show 1+k=k+1 by omega,empty_pair true p k hp]
  have qRun : (bits (B p) 1 k).foldl carry (q.testBit 0,false)=(false,false) := by
    rw [image]
    change (bits (driven true q) 1 k).foldl carry (q.testBit 0,false)=(false,false)
    rw [←qStart,read_bits,show 1+k=k+1 by omega,empty_pair true q k hq]
  have ms (s : Carry) : ([false,true,true] ++ bits (B p) 1 k).foldl carry s=(false,false) := by
    obtain ⟨h,start⟩ := starts_B s
    change (bits (B p) 1 k).foldl carry (carry (carry (carry s false) true) true)=(false,false)
    rw [start]
    rcases chosen_bit _ _ h different with h|h
    · rw [h,pRun]
    · rw [h,qRun]
  exact ⟨k,(reset_language _).1 (fun a b => (ms a).trans (ms b).symm)⟩

end Ruliology.CellularAutomata.Rule30NatPreimageCollisions
