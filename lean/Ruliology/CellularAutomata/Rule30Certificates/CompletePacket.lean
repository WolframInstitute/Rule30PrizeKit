module

public import Ruliology.CellularAutomata.Rule30RowForest
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Init.Data.BitVec.Bitblast

/-!
# Western strip certificates for the sixteen-root packet

A black-bit strip with an autonomous western update checks the daughter’s birth
row and three moving clearance times. Shorter clocks cover the entire interval
from the first eligible source to the onset of the 1,000-bit clock.
The black-strip method builds on David Condrey and OpenAI Codex, R30-20261206-a648df.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CompletePacket.Clock

open Rule30Jen Rule30Diagonals Rule30RowForest

abbrev Strip := BitVec 1000

def step {w : Nat} (a : BitVec w) : BitVec w := (a <<< 2) ^^^ ((a <<< 1) ||| a)

def run {w : Nat} (a : BitVec w) : Nat → BitVec w
  | 0 => a
  | n+1 => step (run a n)

/-- The packed integer uses depth zero as its least significant bit. The
bit induction is the arbitrary-width extension of the argument in Condrey and
Codex's R30-20261206-a648df, Rule30RootFilter.black_eq, for width 400. -/
theorem strip_cell (w t d : Nat) (inside : d < w) :
    (run (1 : BitVec w) t).getLsbD d = D d t := by
  induction t generalizing d with
  | zero => simp [run,D,cell,BitVec.getLsbD_one]; omega
  | succ t ih =>
    simp only [run,step,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,
      decide_eq_true inside,Bool.true_and]
    cases d with
    | zero =>
      have e := (ih 0 (by omega)).trans (D_zero t)
      simpa [D_zero] using e
    | succ d =>
      cases d with
      | zero =>
        have e := (ih 0 (by omega)).trans (D_zero t)
        simp at e
        simp [D_one,e]
      | succ k =>
        rw [D_step]
        have h₂ : decide (k+2 < 2) = false := decide_eq_false (by omega)
        have h₁ : decide (k+2 < 1) = false := decide_eq_false (by omega)
        simp only [h₂,h₁,Bool.not_false,Bool.true_and,Nat.add_sub_cancel,Nat.reduceSubDiff]
        rw [ih _ (by omega),ih _ (by omega),ih _ inside]

theorem run_add {w : Nat} (a : BitVec w) (n j : Nat) : run a (n+j) = run (run a n) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

def phaseZero : Strip := 0x304f460c22b9024926199afa1211c614eeced2a141b0e7a4d68cd50779989d4b6ebdd90cf5e5db465cad7778e3eb0df9ed347ce63314ad81f1735ea988d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem clock_closed : run 1 2048 = phaseZero ∧ run phaseZero 16 = phaseZero := by
  decide +kernel

private theorem cycles (m : Nat) : run phaseZero (16*m) = phaseZero := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,run_add,ih,clock_closed.2]

def phase (n : Nat) := run phaseZero (n % 16)

/-- Period reduction for every later physical reading at any of these depths. -/
theorem phase_cell {t d : Nat} (late : 2048 ≤ t) (inside : d < 1000) :
    (phase t).getLsbD d = D d t := by
  have age : t=2048+(16*((t-2048)/16)+t%16) := by omega
  rw [← strip_cell 1000 t d inside]
  have eq := congrArg (run (1 : Strip)) age
  rw [run_add,clock_closed.1,run_add,cycles] at eq
  rw [eq]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem earlier_clocks :
    run (1 : BitVec 850) (1088+16) = run (1 : BitVec 850) 1088 ∧
    run (1 : Strip) (1275+16) = run (1 : Strip) 1275 := by
  decide +kernel

private theorem repeat_later {w T : Nat} (period :
    run (1 : BitVec w) (T+16) = run (1 : BitVec w) T) {t : Nat} (late : T ≤ t) :
    run (1 : BitVec w) (t+16) = run (1 : BitVec w) t := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le late
  rw [hn,show T+n+16=T+16+n by omega,run_add _ (T+16),period,← run_add]

private theorem far_eq {w T : Nat} (period :
    run (1 : BitVec w) (T+16) = run (1 : BitVec w) T) {t d : Nat}
    (late : T ≤ t) (inside : d < w) (j : Nat) : D d (t+16*j) = D d t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← strip_cell w _ _ inside,
        repeat_later period (by omega),strip_cell,ih]
    exact inside

private theorem phase_early {t d : Nat}
    (allowed : (1088 ≤ t ∧ d < 850) ∨ (1275 ≤ t ∧ d < 1000)) :
    (phase t).getLsbD d = D d t := by
  have size : d < 1000 := by omega
  have far := phase_cell (t:=t+16*128) (d:=d) (by omega) size
  have phaseEq : phase (t+16*128)=phase t := by
    unfold phase
    rw [show (t+16*128)%16=t%16 by omega]
  rw [phaseEq] at far
  rw [far]
  cases allowed with
  | inl h => exact far_eq earlier_clocks.1 h.1 h.2 128
  | inr h => exact far_eq earlier_clocks.2 h.1 h.2 128

def earliest (r : Nat) : Nat := if r%16=9 then 1033 else 1025

/-- A sweep which leaves the encoded strip returns none. Each successful
answer certifies the range of every query in that sweep as well as its age. -/
def next (r k h : Nat) : Option Nat :=
  if (1088 ≤ earliest r+h ∧ k+h < 850) ∨ (1275 ≤ earliest r+h ∧ k+h < 1000) then some (if (phase (r+h)).getLsbD (k+h) then h else h+1)
  else none

def sweep (r h : Nat) : Nat → Option Nat
  | 0 => some h
  | n+1 => (sweep r h n).bind (next r (196+n))

/-- The three ancestral endpoints, after processing the stated number
of columns beginning with offset 196. -/
def triple (r n a b c : Nat) : Prop :=
  sweep r 73 n = some a ∧ sweep r 77 n = some b ∧ sweep r 83 n = some c

instance (r n a b c : Nat) : Decidable (triple r n a b c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem class_one : triple 1 105 114 124 125 ∧ triple 1 106 114 125 125 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem class_nine :
    triple 9 202 157 158 169 ∧ triple 9 203 158 158 169 ∧
    triple 9 509 290 290 291 ∧ triple 9 510 291 291 291 := by
  decide +kernel

/-- Continue from an actual age and physical site for the given number of columns. -/
def physicalSweep (x : Int) (t : Nat) : Nat → Nat
  | 0 => t
  | n+1 => advance (x+(n:Int)) (physicalSweep x t n)

theorem sweep_physical {s r h n v : Nat} (late : 1025 ≤ s) (residue : s%16=r%16)
    (ok : sweep r h n=some v) :
    physicalSweep (196-(s:Int)) (s+h) n = s+v := by
  induction n generalizing v with
  | zero => simpa [sweep,physicalSweep] using congrArg (Option.map (fun t => s+t)) ok
  | succ n ih =>
    match p : sweep r h n with
    | none => simp [sweep,p] at ok
    | some j =>
      have prev := ih p
      simp only [sweep,p,Option.bind_some] at ok
      unfold next at ok
      split at ok
      next fit =>
        have first : earliest r ≤ s := by unfold earliest; split <;> omega
        have lookup := phase_early (t:=s+j) (d:=196+n+j) (by omega)
        have modEq : (r+j)%16=(s+j)%16 := by omega
        have pEq : phase (r+j)=phase (s+j) := by simp [phase,modEq]
        have site : ((196+n+j:Nat):Int)-(s+j:Nat) = 196-(s:Int)+(n:Int) := by omega
        simp only [Option.some.injEq] at ok
        simp only [physicalSweep,prev,advance]
        unfold D at lookup
        rw [site,← pEq] at lookup
        rw [← lookup]
        split at ok <;> rename_i hc <;> simp_all <;> omega
      next => simp at ok

/-- Three actual endpoint ages relative to the original source age s. -/
def physicalTriple (s n a b c : Nat) : Prop :=
  physicalSweep (196-(s:Int)) (s+73) n = s+a ∧
  physicalSweep (196-(s:Int)) (s+77) n = s+b ∧
  physicalSweep (196-(s:Int)) (s+83) n = s+c

private theorem physical_triple {s r n a b c : Nat} (late : 1025 ≤ s)
    (residue : s%16 = r%16) (certificate : triple r n a b c) :
    physicalTriple s n a b c :=
  ⟨sweep_physical late residue certificate.1, sweep_physical late residue certificate.2.1,
    sweep_physical late residue certificate.2.2⟩

theorem physical_one (s : Nat) (late : 1025 ≤ s) (residue : s%16=1) :
    physicalTriple s 105 114 124 125 ∧ physicalTriple s 106 114 125 125 :=
  ⟨physical_triple late (r:=1) residue class_one.1,
   physical_triple late (r:=1) residue class_one.2⟩

theorem physical_nine (s : Nat) (late : 1025 ≤ s) (residue : s%16=9) :
    physicalTriple s 202 157 158 169 ∧ physicalTriple s 203 158 158 169 ∧
    physicalTriple s 509 290 290 291 ∧ physicalTriple s 510 291 291 291 :=
  ⟨physical_triple late (r:=9) residue class_nine.1,
   physical_triple late (r:=9) residue class_nine.2.1,
   physical_triple late (r:=9) residue class_nine.2.2.1,
   physical_triple late (r:=9) residue class_nine.2.2.2⟩

theorem persist_from (x : Int) {a b n : Nat}
    (met : physicalSweep x a n = physicalSweep x b n) (j : Nat) :
    physicalSweep x a (n+j) = physicalSweep x b (n+j) := by
  induction j with
  | zero => exact met
  | succ j ih => exact congrArg (advance (x+((n+j:Nat):Int))) ih

end Ruliology.CellularAutomata.Rule30CompletePacket.Clock

namespace Ruliology.CellularAutomata.Rule30CompletePacket.Input

open Rule30Jen Rule30Diagonals Rule30RowForest

/- The eight frozen black rows are checked directly against the public
field. Their closed form keeps the finite sweep checks inexpensive. -/
def row (n : Nat) : BitVec 400 :=
  match n % 8 with
  | 0 => 0x7e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
  | 1 => 0x107846df4723cc3a698751fb4d687c0e90779a7a005edf5e59b96b6e18540554155409e2ebe6d6c6d0b16c706606c34737b
  | 2 => 0x7119d482d3e8ec975d92b412ea590c25f121d716018482879d1e524659ac1aac6aac3c6c5074a4d4b3364d317614cad3a13
  | 3 => 0x1375caf8cb85a4fe289fd2c7c579f2cf837e4a366059f8d91cb47bfd79d4c554d554c8d4db12f7eaf3ba7ebb6266ef4b967b
  | 4 => 0x7a28f41af1997e06dbc0bcd0da1c3ce18a07f6a7619c1a9f4f2d100a1caedaaeaaaefaae937c2054391705126f7442f1e713
  | 5 => 0x16da2c5435de061490c30eb2964c8e65b610257265cc55c2e3cb70364f44954555441545fa0ce1ac9f631b7f422dcc34737b
  | 6 => 0x6496cdaca886166ff2cb253de7efa7792670fa3f78eda8cc68f230a7e2dfeadaaadc6ad8162e654fc26b5202cec8ecad3a13
  | _ => 0x7fe4e94f5b9667403cf3fb887041721ff73216821a495aed5a3eb3706c805495548d549866c77ae0cf52be0ce4fa4f4b967b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem row_start : Clock.run (1 : BitVec 400) 1024 = row 0 := by decide +kernel

private theorem row_step : ∀ i : Fin 8, Clock.step (row i) = row (i.val+1) := by decide +kernel

private theorem periodic_row (t : Nat) :
    Clock.run (1 : BitVec 400) (1024+t) = row t := by
  induction t with
  | zero => exact row_start
  | succ t ih =>
    change Clock.step (Clock.run (1 : BitVec 400) (1024+t)) = row (t+1)
    rw [ih]
    have eq := row_step ⟨t%8, by omega⟩
    simpa [row, Nat.add_mod] using eq

theorem phase_cell {t d : Nat} (age : 1024 ≤ t) (inside : d < 400) :
    (row t).getLsbD d = D d t := by
  have eq := periodic_row (t-1024)
  rw [show 1024+(t-1024)=t by omega, show row (t-1024)=row t by
    unfold row; rw [show (t-1024)%8=t%8 by omega]] at eq
  rw [←eq, Clock.strip_cell 400 t d inside]

def next (r k h : Nat) : Option Nat :=
  if k+h < 400 then some (if (row (r+h)).getLsbD (k+h) then h else h+1) else none

def sweep (r start h : Nat) : Nat → Option Nat
  | 0 => some h
  | n+1 => (sweep r start h n).bind (next r (start+n))

theorem sweep_cut {s r start h n v : Nat} (late : 1024 ≤ s) (phase : s%8=r%8)
    (ok : sweep r start h n=some v) :
    cut (s+h) ((start:Int)-s) n = s+v := by
  induction n generalizing v with
  | zero => simpa [sweep,cut] using congrArg (Option.map (fun z => s+z)) ok
  | succ n ih =>
    match p : sweep r start h n with
    | none => simp [sweep,p] at ok
    | some j =>
      have prev := ih p
      simp only [sweep,p,Option.bind_some] at ok
      unfold next at ok
      split at ok
      next fit =>
        have lookup := phase_cell (t:=s+j) (d:=start+n+j) (by omega) fit
        have modEq : (r+j)%8=(s+j)%8 := by omega
        have pEq : row (r+j)=row (s+j) := by unfold row; rw [modEq]
        have site : ((start+n+j:Nat):Int)-(s+j:Nat) = (start:Int)-s+(n:Int) := by omega
        simp only [Option.some.injEq] at ok
        simp only [cut,prev,advance]
        unfold D at lookup
        rw [site,←pEq] at lookup
        rw [←lookup]
        split at ok <;> rename_i hc <;> simp_all <;> omega
      next => simp at ok

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem cohort_table : ∀ i : Fin 9,
    sweep i 0 0 (195+i) = some (if i.val=0 then 74 else 84-i.val) := by decide +kernel

/-- The root preceding s clears at s+73. All next eight end at s+83,
including the seven inactive root slots. The observer is 195-s. -/
theorem cohort_cuts (s q : Nat) (late : 1025 ≤ s) (phase : s%8=1) (hq : q≤8) :
    cut (s-1+q) (-((s-1+q:Nat):Int)) (195+q) = if q=0 then s+73 else s+83 := by
  let i : Fin 9 := ⟨q,by omega⟩
  have cert := cohort_table i
  change sweep q 0 0 (195+q) = some (if q=0 then 74 else 84-q) at cert
  have pass := sweep_cut (s:=s-1+q) (by omega) (by omega) cert
  simp only [Nat.add_zero,Int.natCast_zero,Int.zero_sub] at pass
  rw [pass]
  split <;> omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gap_table :
    sweep 1 173 64 23=some 73 ∧ sweep 1 163 64 33=some 83 ∧
    sweep 1 175 66 21=some 73 ∧ sweep 1 173 66 23=some 77 ∧
    sweep 1 171 69 25=some 77 ∧ sweep 1 170 69 26=some 83 := by decide +kernel

theorem mother_cuts (s : Nat) (late : 1025 ≤ s) (phase : s%8=1) :
    cut (s+64) (173-(s:Int)) 23=s+73 ∧ cut (s+64) (163-(s:Int)) 33=s+83 :=
  ⟨sweep_cut (by omega) phase gap_table.1, sweep_cut (by omega) phase gap_table.2.1⟩

theorem daughter_cuts (s : Nat) (late : 1025 ≤ s) (phase : s%8=1) :
    cut (s+66) (175-(s:Int)) 21=s+73 ∧ cut (s+66) (173-(s:Int)) 23=s+77 ∧
    cut (s+69) (171-(s:Int)) 25=s+77 ∧ cut (s+69) (170-(s:Int)) 26=s+83 := by
  obtain ⟨_,_,a,b,c,d⟩ := gap_table
  exact ⟨sweep_cut (by omega) phase a,sweep_cut (by omega) phase b,
         sweep_cut (by omega) phase c,sweep_cut (by omega) phase d⟩

/-- Word at age s+v, starting at offset k from -s, with the first site
stored in the least significant bit of bits. -/
def physicalWord (s v k n bits : Nat) : Prop :=
  ∀ i : Fin n, cell (s+v) (((k+i.val : Nat):Int)-s) = bits.testBit i

private def packedWord (v k n bits : Nat) : Prop :=
  ∀ i : Fin n, (row (1+v)).getLsbD (k+i.val+v) = bits.testBit i

private instance (v k n bits : Nat) : Decidable (packedWord v k n bits) :=
  inferInstanceAs (Decidable (∀ _i : Fin n, _))

private theorem word_sound {s v k n bits : Nat} (age : 1025 ≤ s) (residue : s%8=1)
    (inside : k+n+v ≤ 400) (ok : packedWord v k n bits) : physicalWord s v k n bits := by
  intro i
  have proof := phase_cell (t:=s+v) (d:=k+i.val+v) (by omega) (by have := i.isLt; omega)
  have pm : (s+v)%8=(1+v)%8 := by omega
  have rows : row (s+v)=row (1+v) := by unfold row; rw [pm]
  have pos : ((k+i.val+v : Nat):Int)-(s+v:Nat)=((k+i.val:Nat):Int)-s := by omega
  unfold D at proof
  rw [rows,pos] at proof
  exact proof.symm.trans (ok i)

/-- Physical rows certifying the mother and ordinary daughters. Read west to east:
at age offsets 63,64,65,66,68,69,74 the words starting at offsets
162,162,163,172,166,169,195 respectively are 1, 100000000001,
100000000110100, 1001, 10011001, 101, and 0. The two old emitting
black runs both have length two. Their eastern extension bits are one and zero. -/
theorem birth_and_emission_rows (s : Nat) (age : 1025 ≤ s) (residue : s%8=1) :
    physicalWord s 63 162 1 1 ∧ physicalWord s 64 162 12 0x801 ∧
    physicalWord s 65 163 15 0x1601 ∧ physicalWord s 66 172 4 0x9 ∧
    physicalWord s 68 166 8 0x99 ∧ physicalWord s 69 169 3 0x5 ∧
    physicalWord s 74 195 1 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> apply word_sound age residue (by decide) <;>
    decide +kernel

end Ruliology.CellularAutomata.Rule30CompletePacket.Input
