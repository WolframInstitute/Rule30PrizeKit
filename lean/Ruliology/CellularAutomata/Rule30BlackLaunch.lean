module

public import Ruliology.CellularAutomata.Rule30EasternRuns

/-! Exact pre-onset rows for the black source of eastern whites. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlackLaunch
open Rule30Jen Rule30CenterRuns Rule30RunReadoutFactors Rule30Realization Rule30EasternRuns

/-- Read from the centre westwards. The free bit b lives at +1. -/
def tip (b : Bool) : Nat → Bool
  | 0 => false
  | 1 => !b
  | 2 => !b
  | 3 => b
  | k+4 => ev (k+4)

private theorem tip_rule (b : Bool) (k : Nat) :
    rule (tip b (k+2)) (tip b (k+1)) (tip b k) = ev (k+1) := by
  cases k with
  | zero => cases b <;> rfl
  | succ k => cases k with
    | zero => cases b <;> rfl
    | succ k => cases k with
      | zero => cases b <;> rfl
      | succ k => cases k with
        | zero => cases b <;> rfl
        | succ k =>
          change rule (ev (k+4+1+1)) (ev (k+4+1)) (ev (k+4)) = ev (k+4+1)
          rw [ev_succ,ev_succ]
          cases ev (k+4) <;> rfl

private theorem left_unique {x y c r : Bool} (h : rule x c r = rule y c r) : x=y := by
  cases x <;> cases y <;> cases c <;> cases r <;> simp_all [rule]

/-- Necessary and sufficient at the row *before* the onset, including the
bit at western depth n. Works even for the short and empty templates. -/
theorem launch_iff (t n : Nat) :
    (cell t 0=false ∧ Run seed (t+1) 0 n true) ↔
      ∀ k, k≤n → west t k=tip (cell t 1) k := by
  rw [seed_run]
  let b := cell t 1
  have first : rule (tip b 1) (tip b 0) b=ev 0 := by cases b <;> rfl
  have next0 : west (t+1) 0 = rule (west t 1) (west t 0) b := rfl
  have next (k : Nat) : west (t+1) (k+1) = rule (west t (k+2)) (west t (k+1)) (west t k) :=
    WestData.west_next cell (fun _ _ => rfl) t k
  constructor
  · rintro ⟨off,on⟩
    have row := (black_iff (t+1) n).mp on
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro bound
      cases k with
      | zero => exact off
      | succ k => cases k with
        | zero =>
          have h := row 0 (by omega)
          rw [next0,ih 0 (by omega) (by omega)] at h
          exact left_unique (h.trans first.symm)
        | succ k =>
          have h := row (k+1) (by omega)
          rw [next k,ih (k+1) (by omega) (by omega),ih k (by omega) (by omega)] at h
          exact left_unique (h.trans (tip_rule b k).symm)
  · intro p
    refine ⟨p 0 (by omega),(black_iff (t+1) n).mpr ?_⟩
    intro k hk
    cases k with
    | zero => rw [next0,p 1 (by omega),p 0 (by omega)]; exact first
    | succ k =>
      rw [next k,p (k+2) (by omega),p (k+1) (by omega),p k (by omega)]
      exact tip_rule b k

theorem launch_gives_eastern_whites (t n : Nat)
    (h : ∀ k, k≤n+8 → west t k=tip (cell t 1) k) :
    Run seed (t+10) 1 n false :=
  east_of_black seed ((launch_iff t (n+8)).mpr h).2

private def carry (b : Bool) : Nat → Int
  | 0 => if b then 8 else 2
  | 1 => if b then 4 else 1
  | 2 => if b then 2 else -1
  | 3 => if b then 1 else -2
  | k+4 => if k%2=0 then -1 else -2

private theorem carry_step (b : Bool) (k : Nat) :
    carry b k = 3*bit (tip b k)+2*carry b (k+1) := by
  cases k with
  | zero => cases b <;> rfl
  | succ k => cases k with
    | zero => cases b <;> rfl
    | succ k => cases k with
      | zero => cases b <;> rfl
      | succ k => cases k with
        | zero => cases b <;> rfl
        | succ k =>
          by_cases e : k%2=0
          · simp [carry,tip,ev,bit,e,show (k+4)%2=0 by omega,show ¬(k+1)%2=0 by omega]
          · simp [carry,tip,ev,bit,e,show ¬(k+4)%2=0 by omega,show (k+1)%2=0 by omega]

private theorem tip_digits (b : Bool) (k n : Nat) :
    3*digits (tip b) k n = carry b k - (2:Int)^n*carry b (k+n) := by
  induction n generalizing k with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,Int.mul_add,show 3*(2*digits (tip b) (k+1) n)=2*(3*digits (tip b) (k+1) n) by omega,
      ih,show k+1+n=k+(n+1) by omega,Int.mul_sub,Int.pow_succ,
      Int.mul_comm ((2:Int)^n) 2,Int.mul_assoc,carry_step b k]
    omega

/-- The launch words are the low digits of two fixed 2-adic rationals,
2/3 when the eastern cell is white and 8/3 when it is black. -/
theorem tip_residue (b : Bool) (n : Nat) :
    (2:Int)^n ∣ 3 * digits (tip b) 0 n - (if b then 8 else 2) := by
  refine ⟨-carry b n,?_⟩
  rw [tip_digits, Nat.zero_add,Int.mul_neg]
  change (if b then 8 else 2) - _ - (if b then 8 else 2) = _
  omega

end Ruliology.CellularAutomata.Rule30BlackLaunch
