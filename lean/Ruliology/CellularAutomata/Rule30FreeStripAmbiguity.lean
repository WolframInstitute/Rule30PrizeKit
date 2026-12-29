module

public import Ruliology.CellularAutomata.Rule30StripCertificates

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Free-boundary strip ambiguity, motivated by PR #856.
This is not a result about the genuine singleton: each free outer
input can be chosen independently, as in the open-strip relaxation. -/
namespace Ruliology.CellularAutomata.Rule30FreeStripAmbiguity
open Rule30StripCertificates

def pairStep (w s:Nat) (u:Bool×Bool):Nat :=
  stripStep w true u.2 (stripStep w false u.1 s)

def run (w:Nat) (s:Nat) : List (Bool×Bool) → Nat
  | []=>s
  | u::us=>run w (pairStep w s u) us

def decode : Nat → Nat → List (Bool×Bool)
  | 0,_=>[]
  | n+1,c=>(c.testBit 0,c.testBit 1)::decode n (c/4)

theorem decode_length (n c:Nat):(decode n c).length=n:=by
  induction n generalizing c with
  | zero=>rfl
  | succ n ih=>simp [decode,ih]

theorem run_bound (w s:Nat) (h:s<2^w) (us:List (Bool×Bool)):
    run w s us<2^w:=by
  induction us generalizing s with
  | nil=>exact h
  | cons u us ih=>exact ih _ (stripStep_lt _ _ _ _)

def codes0:Array Nat:=#[16777215,16777215,16777215,16777215,16777215,16777215,16776959,16776959,16777215,16777215,16777215,16777215,16515071,16777215,16777215,16760831,16776959,16777215,16777215,16777215,16515071,16777215,16777215,16760831,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16760831,16777215,16777215,16777215,16777215,16777215,16776959,16776959,16760831,16777215,16777215,16515071,16776959,16777215,16777215,16777215,16515071,16777215,16777215,16760831,16777215,16777215,16777215,16777215,16777215,16777215,16777215,16777215]
def codes1:Array Nat:=#[16760831,16760639,16777214,16773119,16777183,16776191,16777215,16777215,16774143,16776959,16776175,16777183,16777215,16760639,16773119,16777215,16777215,16776175,16776959,16760831,16777215,16760639,16773119,16777215,16776191,16774143,16777214,16777023,16777214,16776191,16776191,16777183,16777183,16773119,16774143,16760639,16777215,16760831,16776175,16777183,16777151,16760831,16777215,16777215,16777215,16773119,16760639,16777215,16777215,16776175,16776959,16760831,16777215,16760639,16773119,16777215,16776191,16774143,16777209,16777023,16760829,16776191,16776191,16777183]

def code (s:Nat) (b:Bool):Nat:=
  if b then codes1[s]?.getD 0 else codes0[s]?.getD 0

def check (s:Nat):Bool :=
  !(run 6 s (decode 12 (code s false))).testBit 0 &&
    (run 6 s (decode 12 (code s true))).testBit 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certificate : allBelow check 64=true:=by rfl

theorem exact12 (s:Nat) (hs:s<64) (b:Bool):
    ∃us:List (Bool×Bool),us.length=12 ∧ (run 6 s us).testBit 0=b:=by
  have E:=allBelow_spec certificate s hs
  unfold check at E
  simp only [Bool.and_eq_true] at E
  have h:=E
  refine ⟨decode 12 (code s b),decode_length _ _,?_⟩
  cases b with
  | false=>simpa using h.1
  | true=>exact h.2

/-- After any suffix of at least 12 white-black blocks either value
is realizable, even from a completely known incoming state. -/
theorem arbitrary_suffix (n s:Nat) (hs:s<64) (b:Bool):
    ∃us:List (Bool×Bool),us.length=12+n ∧ (run 6 s us).testBit 0=b:=by
  induction n generalizing s with
  | zero=>exact exact12 s hs b
  | succ n ih=>
    have h:pairStep 6 s (false,false)<64:=stripStep_lt _ _ _ _
    obtain ⟨us,L,C⟩:=ih _ h
    exact ⟨(false,false)::us,by simp [L]; omega,C⟩

theorem run_append (w s:Nat) (xs ys:List (Bool×Bool)):
    run w s (xs++ys)=run w (run w s xs) ys:=by
  induction xs generalizing s with
  | nil=>rfl
  | cons u us ih=>exact ih _

/-- The preceding driven history can be arbitrary and even fully specified. -/
theorem arbitrary_preamble (s:Nat) (hs:s<64) (pre:List (Bool×Bool))
    (n:Nat) (b:Bool):
    ∃us:List (Bool×Bool),us.length=12+n ∧
      (run 6 s (pre++us)).testBit 0=b:=by
  obtain ⟨us,L,C⟩:=arbitrary_suffix n (run 6 s pre) (run_bound 6 s hs pre) b
  exact ⟨us,L,by rw [run_append,C]⟩

/-- The open strip observer, with an arbitrary nonempty starting
set permitted (the all-states choice is the observer in PR #856). -/
def Possible (w:Nat) (c:Nat→Bool) (S:Nat→Prop):Nat→Nat→Prop
  | 0,v=>S v
  | t+1,v=>∃u e,Possible w c S t u ∧ v=stripStep w (c t) e u

theorem poss_run (w:Nat) (c:Nat→Bool) (S:Nat→Prop)
    (us:List (Bool×Bool)) (t v:Nat)
    (H:Possible w c S t v)
    (alt:∀j<us.length,c (t+2*j)=false ∧ c (t+2*j+1)=true):
    Possible w c S (t+2*us.length) (run w v us):=by
  induction us generalizing t v with
  | nil=>simpa [run] using H
  | cons u us ih=>
    have h0:=alt 0 (by simp)
    simp only [Nat.mul_zero,Nat.add_zero] at h0
    have H1:Possible w c S (t+1) (stripStep w false u.1 v):=
      ⟨v,u.1,H,by rw [h0.1]⟩
    have H2:Possible w c S (t+2) (pairStep w v u):=by
      change Possible w c S ((t+1)+1) _
      exact ⟨_,u.2,H1,by unfold pairStep;rw [h0.2]⟩
    have A:∀j<us.length,c (t+2+2*j)=false ∧ c (t+2+2*j+1)=true:=by
      intro j hj
      have E:=alt (j+1) (by simp;omega)
      simpa only [show t+2*(j+1)=t+2+2*j by omega] using E
    have E:=ih (t+2) (pairStep w v u) H2 A
    simpa only [run,List.length_cons,show t+2*(us.length+1)=t+2+2*us.length by omega] using E

/-- At the final white tick, no unique color can be decided even
when the observer starts from a single known possible state. -/
theorem not_decided_after_alternating (c:Nat→Bool) (S:Nat→Prop)
    (t v n:Nat) (hv:v<64) (H:Possible 6 c S t v)
    (alt:∀j<12+n,c (t+2*j)=false ∧ c (t+2*j+1)=true):
    ¬∃b:Bool,∀z,Possible 6 c S (t+2*(12+n)) z→z.testBit 0=b:=by
  rintro ⟨b,hb⟩
  obtain ⟨us,L,C⟩:=arbitrary_suffix n v hv (!b)
  have E:=poss_run 6 c S us t v H (by simpa only [L] using alt)
  rw [L] at E
  have B:=hb _ E
  rw [C] at B
  cases b <;> contradiction

end Ruliology.CellularAutomata.Rule30FreeStripAmbiguity
