module

public import Ruliology.CellularAutomata.Rule30PreimagePeriodLift

/-!
# Preimage Reset Language

A word synchronizes all four carries exactly when it contains `0 1^(3k+1) 0 b`. Gives physical one-step preimage agreement and period preservation beyond a reset.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PreimageResetLanguage
open Rule30AlternatingPreimageSync (carry)
open Rule30PreimagePeriodLift (Carry)

private def encode (s : Carry) : Fin 4 :=
  ⟨2*s.1.toNat+s.2.toNat,by rcases s with ⟨a,b⟩; cases a <;> cases b <;> decide⟩

private def decode (s : Fin 4) : Carry := (s.val.testBit 1,s.val.testBit 0)

private theorem decode_encode (s : Carry) : decode (encode s)=s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem encode_decode : ∀ s : Fin 4, encode (decode s)=s := by decide +kernel

private def input (s : Fin 4) (b : Bool) : Fin 4 := encode (carry (decode s) b)

private def push (m : Fin 16) (b : Bool) : Fin 16 := Fin.ofNat 16
  ((List.finRange 4).foldl (fun a s => if m.val.testBit s.val then a ||| 2^(input s b).val else a) 0)

private theorem push_bits : ∀ (m : Fin 16) (b : Bool) (t : Fin 4),
    (push m b).val.testBit t.val=true ↔ ∃ s : Fin 4, m.val.testBit s.val=true ∧ input s b=t := by
  decide +kernel

private theorem fold_bits (w : List Bool) (m : Fin 16) (t : Fin 4) :
    (w.foldl push m).val.testBit t.val=true ↔
      ∃ s : Fin 4, m.val.testBit s.val=true ∧ w.foldl input s=t := by
  induction w generalizing m with
  | nil =>
    constructor
    · intro h; exact ⟨t,h,rfl⟩
    · rintro ⟨s,hs,eq⟩
      change s=t at eq
      simpa only [eq,List.foldl_nil] using hs
  | cons b bs ih =>
    simp only [List.foldl_cons,ih,push_bits]
    constructor
    · rintro ⟨j,⟨s,hs,eq⟩,found⟩
      exact ⟨s,hs,by simpa only [eq] using found⟩
    · rintro ⟨s,hs,hit⟩
      exact ⟨input s b,⟨s,hs,rfl⟩,hit⟩

private theorem full_mask : ∀ s : Fin 4, (15:Nat).testBit s.val=true := by decide +kernel

private theorem bit_image (w : List Bool) (t : Fin 4) :
    (w.foldl push 15).val.testBit t.val=true ↔ ∃ s : Fin 4, w.foldl input s=t := by
  simp only [fold_bits,show (15 : Fin 16).val=15 by decide,full_mask,true_and]

private theorem physical_fold (w : List Bool) (s : Carry) :
    w.foldl input (encode s)=encode (w.foldl carry s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons,input,decode_encode,ih]

private def single (m : Fin 16) : Bool := m == 1 || m == 2 || m == 4 || m == 8

private theorem single_bits : ∀ m : Fin 16, single m=true ↔
    ∃ t : Fin 4, ∀ s : Fin 4, m.val.testBit s.val=true ↔ s=t := by decide +kernel

def Synchronized (w : List Bool) : Prop := ∀ a b : Carry, w.foldl carry a=w.foldl carry b

private theorem single_iff_sync (w : List Bool) : single (w.foldl push 15)=true ↔ Synchronized w := by
  rw [single_bits]
  constructor
  · rintro ⟨t,known⟩ a b
    have out (s : Carry) : w.foldl input (encode s)=t :=
      (known _).1 ((bit_image w _).2 ⟨encode s,rfl⟩)
    have eq := (out a).trans (out b).symm
    rw [physical_fold,physical_fold] at eq
    have result := congrArg decode eq
    simpa only [decode_encode] using result
  · intro sync
    let e : Carry := (false,false)
    refine ⟨encode (w.foldl carry e),fun s => ?_⟩
    rw [bit_image]
    constructor
    · rintro ⟨t,ht⟩
      have q := sync (decode t) e
      have f := physical_fold w (decode t)
      rw [encode_decode,ht,q] at f
      exact f
    · intro same
      exact ⟨encode e,(physical_fold w e).trans same.symm⟩

private inductive Phase where
  | before | z0 | z1 | z2 | pending | done
  deriving DecidableEq

private def parse : Phase → Bool → Phase
  | .before, true => .before
  | .z0, true => .z1
  | .z1, true => .z2
  | .z2, true => .z0
  | .z1, false => .pending
  | .pending, _ => .done
  | .done, _ => .done
  | _, false => .z0

private def reachable : List (Fin 16 × Phase) := [
  (15,.before),(11,.z0),(7,.before),(9,.z0),(6,.z1),(10,.pending),
  (5,.z2),(8,.done),(4,.done),(3,.z0),(2,.done),(1,.done)]

private def check (q : Fin 16 × Phase) : Bool :=
  decide (single q.1=true ↔ q.2=.done) &&
  decide ((push q.1 false, parse q.2 false) ∈ reachable ∧
          (push q.1 true, parse q.2 true) ∈ reachable)

private theorem checked : reachable.all check=true := by decide +kernel

private theorem reachable_fold (w : List Bool) (m : Fin 16) (q : Phase)
    (start : (m,q)∈reachable) : (w.foldl push m,w.foldl parse q)∈reachable := by
  induction w generalizing m q with
  | nil => exact start
  | cons b bs ih =>
    have evidence := List.all_eq_true.mp checked (m,q) start
    simp only [check,Bool.and_eq_true] at evidence
    have successors := of_decide_eq_true evidence.2
    apply ih
    cases b
    · exact successors.1
    · exact successors.2

private theorem sync_iff_done (w : List Bool) : Synchronized w ↔ w.foldl parse .before=.done := by
  have state := reachable_fold w 15 .before (by decide)
  have evidence := List.all_eq_true.mp checked _ state
  simp only [check,Bool.and_eq_true] at evidence
  exact (single_iff_sync w).symm.trans (of_decide_eq_true evidence.1)

def resetPattern (k : Nat) (b : Bool) : List Bool := [false] ++ List.replicate (3*k+1) true ++ [false,b]

def ContainsReset (w : List Bool) : Prop :=
  ∃ before after k b, w=before ++ resetPattern k b ++ after

private def RunSuffix (w : List Bool) (r : Nat) : Prop :=
  ∃ before n, n%3=r ∧ w=before ++ [false] ++ List.replicate n true

private def ClosedRun (w : List Bool) : Prop :=
  ∃ before k, w=before ++ [false] ++ List.replicate (3*k+1) true ++ [false]

private def Invariant (q : Phase) (w : List Bool) : Prop :=
  match q with
  | .before => True
  | .z0 => RunSuffix w 0
  | .z1 => RunSuffix w 1
  | .z2 => RunSuffix w 2
  | .pending => ClosedRun w
  | .done => ContainsReset w

private theorem start_run (w : List Bool) : RunSuffix (w++[false]) 0 :=
  ⟨w,0,rfl,by simp⟩

private theorem replicate_join (m n : Nat) (b : Bool) :
    List.replicate (m+n) b=List.replicate m b++List.replicate n b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add]
    change b :: List.replicate (m+n) b = b :: (List.replicate m b++List.replicate n b)
    exact congrArg (b :: ·) ih

private theorem grow_run {w : List Bool} {r : Nat} (prior : RunSuffix w r) :
    RunSuffix (w++[true]) ((r+1)%3) := by
  obtain ⟨p,n,phase,eq⟩ := prior
  refine ⟨p,n+1,by omega,?_⟩
  rw [eq,replicate_join]
  simp [List.append_assoc]

private theorem close_run {w : List Bool} (prior : RunSuffix w 1) : ClosedRun (w++[false]) := by
  obtain ⟨p,n,phase,eq⟩ := prior
  exact ⟨p,n/3,by rw [eq,show 3*(n/3)+1=n by omega]⟩

private theorem close_pattern {w : List Bool} (prior : ClosedRun w) (b : Bool) :
    ContainsReset (w++[b]) := by
  obtain ⟨p,k,eq⟩ := prior
  exact ⟨p,[],k,b,by simp [eq,resetPattern,List.append_assoc]⟩

private theorem extend_pattern {w : List Bool} (prior : ContainsReset w) (b : Bool) :
    ContainsReset (w++[b]) := by
  obtain ⟨p,a,k,c,eq⟩ := prior
  exact ⟨p,a++[b],k,c,by simp [eq,List.append_assoc]⟩

private theorem invariant_step (q : Phase) (w : List Bool) (b : Bool) (prior : Invariant q w) :
    Invariant (parse q b) (w++[b]) := by
  cases q <;> cases b
  · exact start_run w
  · trivial
  · exact start_run w
  · exact grow_run prior
  · exact close_run prior
  · exact grow_run prior
  · exact start_run w
  · exact grow_run prior
  · exact close_pattern prior false
  · exact close_pattern prior true
  · exact extend_pattern prior false
  · exact extend_pattern prior true

private theorem invariant_fold (w past : List Bool) (q : Phase) (prior : Invariant q past) :
    Invariant (w.foldl parse q) (past++w) := by
  induction w generalizing past q with
  | nil => simpa using prior
  | cons b bs ih => simpa [List.append_assoc] using ih (past++[b]) (parse q b) (invariant_step q past b prior)

private theorem parse_done (w : List Bool) : w.foldl parse .done=.done := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

private theorem black_triples (k : Nat) : (List.replicate (3*k) true).foldl parse .z0=.z0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,replicate_join,List.foldl_append,ih]; rfl

private theorem parses_pattern (q : Phase) (k : Nat) (b : Bool) :
    (resetPattern k b).foldl parse q=.done := by
  have first : parse q false=.z0 ∨ parse q false=.pending ∨ parse q false=.done := by
    cases q <;> decide
  unfold resetPattern
  simp only [List.singleton_append,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rcases first with first|first|first
  · rw [first,replicate_join,List.foldl_append,black_triples]
    cases b <;> rfl
  · rw [first,List.replicate_succ,List.foldl_cons]
    rw [show parse .pending true=.done by rfl,parse_done]
    cases b <;> rfl
  · rw [first,parse_done]
    cases b <;> rfl

/-- Every synchronizing word contains exactly the stated type of reset factor. -/
theorem reset_language (w : List Bool) : Synchronized w ↔ ContainsReset w := by
  rw [sync_iff_done]
  constructor
  · intro done
    have h := invariant_fold w [] .before trivial
    rw [done] at h
    exact h
  · rintro ⟨a,b,k,c,rfl⟩
    rw [List.foldl_append,List.foldl_append,parses_pattern,parse_done]


open Rule30AlternatingPreimageSync (scan scan_physical west)
open Rule30PreimagePeriodLift (scan_append)

private theorem scan_range (image : Nat → Bool) (state : Carry) (n : Nat) :
    scan image state n = ((List.range n).map image).foldl carry state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, List.range_succ, List.map_append, List.foldl_append, ← ih]
    rfl

/-- A reset factor in a common image prefix removes all dependence on the entering carry. -/
theorem reset_agreement (image : Nat → Bool) (n : Nat)
    (reset : ContainsReset ((List.range n).map image)) (a b : Carry)
    (k : Nat) (late : n ≤ k) : scan image a k = scan image b k := by
  have equal : scan image a n = scan image b n := by
    rw [scan_range, scan_range]
    exact (reset_language _).2 reset a b
  obtain ⟨m, h⟩ := Nat.exists_eq_add_of_le late
  rw [h, scan_append, scan_append, equal]

/-- A spatial period is retained past a reset, with the same aligned periodic phase. -/
theorem period_preserved (image : Nat → Bool) (p n : Nat)
    (period : ∀ i, image (i + p) = image i)
    (reset : ContainsReset ((List.range n).map image)) (state : Carry)
    (k : Nat) (late : n ≤ k) : scan image state (k + p) = scan image state k := by
  have shift : (fun i => image (p + i)) = image := by
    funext i
    rw [Nat.add_comm, period]
  rw [Nat.add_comm k p, scan_append, shift]
  exact reset_agreement image n reset _ _ k late

/-- Two physical preimages sharing an image ray with a reset share the aligned west ray. -/
theorem physical_reset_join (x y : Int → Bool) (t u : Nat) (d : Int) (n : Nat)
    (same : ∀ i : Nat, west x (t + 1) (d + i) = west y (u + 1) (d + i))
    (reset : ContainsReset ((List.range n).map (fun i : Nat => west x (t + 1) (d + i))))
    (k : Nat) (late : n ≤ k) :
    (west x t (d + k - 1), west x t (d + k)) =
      (west y u (d + k - 1), west y u (d + k)) := by
  have imageEq : (fun i : Nat => west y (u + 1) (d + i)) =
      (fun i : Nat => west x (t + 1) (d + i)) := funext (fun i => (same i).symm)
  rw [← scan_physical x t d k, ← scan_physical y u d k, imageEq]
  exact reset_agreement _ n reset _ _ k late

/-- Physical preimages preserve the period of the observed ray after a synchronizing factor. -/
theorem physical_period_preserved (x : Int → Bool) (t : Nat) (d : Int) (p n : Nat)
    (period : ∀ i : Nat, west x (t + 1) (d + (i + p : Nat)) = west x (t + 1) (d + i))
    (reset : ContainsReset ((List.range n).map (fun i : Nat => west x (t + 1) (d + i))))
    (k : Nat) (late : n ≤ k) :
    (west x t (d + (k + p : Nat) - 1), west x t (d + (k + p : Nat))) =
      (west x t (d + k - 1), west x t (d + k)) := by
  rw [← scan_physical x t d (k + p), ← scan_physical x t d k]
  exact period_preserved _ p n period reset _ k late

end Ruliology.CellularAutomata.Rule30PreimageResetLanguage
