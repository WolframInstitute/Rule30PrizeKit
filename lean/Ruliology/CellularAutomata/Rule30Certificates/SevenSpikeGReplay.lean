module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeMassUpper
import all Ruliology.CellularAutomata.Rule30MassCounterexamples

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenSpacedSpike


/-! Kernel replay for the spike placement table. The fixed-width lane
calculation generalizes the shared-checkpoint proof first used for the
excess-23 witness. Galindo's join and the residue lift in SevenSpikeMassUpper
turn an equality at a sampled checkpoint into a physical wall failure. -/
namespace SevenSpikeGReplay
open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass
open SevenSpacedCutoffs SevenSpikeMassUpper

/-- Evaluate the 28-periodic driven strip in the forward direction. Numbering
by the remaining length keeps the proof independent of the observed row. -/
def drive (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, t, x =>
    drive w k (t+1) (advance w t x)

theorem drive_strip (w q t k : Nat) :
    drive w k t (strip q w t) = strip q w (t+k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [drive, ← strip, ih, show t+1+k=t+(k+1) by omega]

theorem drive_shift (w x t k s : Nat) (hs : s%28=0) :
    drive w k (s+t) x = drive w k t x := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    have e : (s+(t+1))%28 = (t+1)%28 := by omega
    simp only [drive, advance, feed, e, Nat.add_assoc, ih]

/-- The independent checkpoints are packed 48 bits apart. All 44-lane
strip segments then advance simultaneously, with two common feed bits. -/
def takeLane (x i : Nat) := (x >>> (48*i)) % 2^46

theorem takeLane_bit (x i j : Nat) (hj : j<46) :
    (takeLane x i).testBit j = x.testBit (48*i+j) := by
  simp only [takeLane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and]

def packedStep (m f x : Nat) :=
  Nat.lor (Nat.land (Nat.xor x (Nat.lor (Nat.shiftLeft x 1) (Nat.shiftLeft x 2))) m) f

theorem packedStep_sound (x i t m f : Nat)
    (hm : takeLane m i = mask 44) (hf : takeLane f i = feed (t+1)) :
    takeLane (packedStep m f x) i = advance 44 t (takeLane x i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<46
  · have mbit := congrArg (fun v : Nat => v.testBit j) hm
    have fbit := congrArg (fun v : Nat => v.testBit j) hf
    try dsimp only at mbit fbit
    rw [takeLane_bit _ _ _ hj] at mbit fbit ⊢
    change (((x ^^^ ((x <<< 1) ||| (x <<< 2))) &&& m) ||| f).testBit (48*i+j) = _
    simp only [advance, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, mbit, fbit]
    by_cases low : j<2
    · have hz : (mask 44).testBit j = false := by
        simp only [mask, Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬2≤j), Bool.false_and]
      simp [hz]
    · simp only [Nat.testBit_shiftLeft, decide_eq_true (by omega : 1≤48*i+j),
        decide_eq_true (by omega : 2≤48*i+j), decide_eq_true (by omega : 1≤j),
        decide_eq_true (by omega : 2≤j), Bool.true_and,
        takeLane_bit _ _ _ hj, takeLane_bit _ _ _ (by omega : j-1<46),
        takeLane_bit _ _ _ (by omega : j-2<46),
        show 48*i+j-1=48*i+(j-1) by omega, show 48*i+j-2=48*i+(j-2) by omega]
  · have small : takeLane (packedStep m f x) i < 2^46 := Nat.mod_lt _ (by decide)
    have left := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 46≤j)))
    have mz : (mask 44).testBit j = false := by
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : mask 44 < 2^46) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 46≤j)))
    have fz : (feed (t+1)).testBit j = false := by
      rw [← hf]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<2^46))
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 46≤j)))
    simp [left,advance,Nat.testBit_or,Nat.testBit_and,mz,fz]

def packedDrive (m unit : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, t, x => packedDrive m unit k (t+1)
      (packedStep m (Nat.mul unit (feed (t+1))) x)

theorem packedDrive_sound (m unit i k t x : Nat)
    (hm : takeLane m i = mask 44)
    (hf : ∀ t, takeLane (unit * feed (t+1)) i = feed (t+1)) :
    takeLane (packedDrive m unit k t x) i = drive 44 k t (takeLane x i) := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    rw [packedDrive, ih, drive]
    exact congrArg (drive 44 k (t+1)) (packedStep_sound x i t _ _ hm (hf t))


/-- All offsets use a common 44-cell strip. Every shorter return is its
own low-bit projection, so one set of checkpoints suffices per offset. -/
structure Tape where
  q : Nat
  stride : Nat
  count : Nat
  data : Nat

def Tape.unit (v : Tape) : Nat := (2^(48*v.count)-1)/(2^48-1)
def Tape.lanes (v : Tape) := v.unit * mask 44
def Tape.starts (v : Tape) := v.data % 2^(48*v.count)
def Tape.atTime (v : Tape) (t : Nat) :=
  drive 44 (t%v.stride) 0 (takeLane v.data (t/v.stride))

structure Valid (v : Tape) : Prop where
  pos : 0 < v.stride
  phase : v.stride%28=0
  initial : takeLane v.data 0 = strip v.q 44 0
  masks : ∀ i : Fin v.count, takeLane v.lanes i.val = mask 44
  feeds : ∀ i : Fin v.count, ∀ f : Fin 4, takeLane (v.unit*f.val) i.val=f.val
  walk : packedDrive v.lanes v.unit v.stride 0 v.starts = v.data >>> 48

private theorem begin_lane (v : Tape) {i : Nat} (hi : i<v.count) :
    takeLane v.starts i = takeLane v.data i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Tape.starts,takeLane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : j<46
  · simp [h,show 48*i+j<48*v.count by omega]
  · simp [h]

private theorem feed4 (t : Nat) : feed t < 4 := by
  have h : ∀ i : Fin 28, feedTable[i.val]! < 4 := by decide +kernel
  exact h ⟨t%28,by omega⟩

theorem checkpoint (v : Tape) (ok : Valid v) (i : Nat) (hi : i≤v.count) :
    strip v.q 44 (i*v.stride) = takeLane v.data i := by
  induction i with
  | zero => simpa using ok.initial.symm
  | succ i ih =>
    have lt : i<v.count := by omega
    have seg := packedDrive_sound v.lanes v.unit i v.stride 0 v.starts
      (ok.masks ⟨i,lt⟩) (fun t => ok.feeds ⟨i,lt⟩ ⟨_,feed4 (t+1)⟩)
    rw [ok.walk,begin_lane v lt,←ih (by omega)] at seg
    have phase : (i*v.stride)%28=0 := by rw [Nat.mul_mod,ok.phase]; simp
    rw [←drive_shift _ _ _ _ (i*v.stride) phase,Nat.add_zero,drive_strip] at seg
    rw [Nat.succ_mul,←seg]
    simp only [takeLane,←Nat.shiftRight_add,show 48+48*i=48*(i+1) by omega]

theorem atTime_sound (v : Tape) (ok : Valid v) (t : Nat) (ht : t/v.stride≤v.count) :
    v.atTime t=strip v.q 44 t := by
  let a := t/v.stride*v.stride
  have phase : a%28=0 := by dsimp [a]; rw [Nat.mul_mod,ok.phase]; simp
  unfold Tape.atTime
  rw [←checkpoint v ok _ ht,←drive_shift _ _ _ _ a phase,Nat.add_zero,drive_strip]
  congr 1
  exact Nat.div_add_mod' _ _

private theorem strip_bound (q w t : Nat) : strip q w t < 2^(w+2) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  have hm : (mask w).testBit j=false := by
    simp only [mask,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    simp [show 2≤j by omega,show ¬j-2<w by omega]
  have hf (a : Nat) : (feed a).testBit j=false := by
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (feed4 a)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤j)))
  cases t <;> simp [strip,advance,Nat.testBit_or,Nat.testBit_and,hm,hf]

theorem project (q w t : Nat) (hw : w≤44) :
    strip q w t = strip q 44 t % 2^(w+2) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases h : j<w+2
  · simp only [decide_eq_true h,Bool.true_and,strip_bit _ _ _ _ h,
      strip_bit _ _ _ _ (by omega : j<44+2)]
  · have bound := Nat.lt_of_lt_of_le (strip_bound q w t)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+2≤j))
    simp [h,Nat.testBit_lt_two_pow bound]

def checkLeaf (v : Tape) (a p d : Nat) : Prop :=
  let w := d+1
  let n := 3+a
  d<44 ∧ (7*p)%28=0 ∧ (7*p)%8=0 ∧
  7*p/v.stride≤v.count ∧ join n/v.stride≤v.count ∧
  v.atTime (7*p)%2^(w+2)=strip v.q w 0 ∧
  localG n (enc (ether (join n)) 16 |||
    (((v.atTime (join n) % (2^(w+2))) >>> 2) <<< 16)) d=false

instance (v : Tape) (a p d : Nat) : Decidable (checkLeaf v a p d) := by
  unfold checkLeaf; infer_instance

def Progression (q a p : Nat) : Prop := ∀ j, ∃ d, d<44 ∧
  gstep (tr (Suffix.row (3+a+j*p) q)) (cut (3+a+j*p)+d)=false

theorem leaf (v : Tape) (ok : Valid v) (a p d : Nat) (h : checkLeaf v a p d) :
    Progression v.q a p := by
  obtain ⟨lag,ht,hr,tlim,nlim,ret,bad⟩ := h
  have hw : d+1≤44 := by omega
  rw [atTime_sound v ok _ tlim, ←project _ _ _ hw] at ret
  rw [atTime_sound v ok _ nlim, ←project _ _ _ hw] at bad
  exact fun j => ⟨d,lag,residue_G (3+a) v.q (d+1) p d (by omega) (by omega) ht hr ret bad j⟩

theorem branch {q a p : Nat} (left : Progression q a (2*p))
    (right : Progression q (a+p) (2*p)) : Progression q a p := by
  intro j
  have id := Nat.div_add_mod j 2
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have eq : 3+a+j*p=3+a+(j/2)*(2*p) := by
      rw [←Nat.mul_assoc, Nat.mul_comm (j/2) 2]; congr 1
      exact congrArg (·*p) (by omega)
    rw [eq]; exact left _
  · have eq : j=1+(2*(j/2)) := by omega
    have z : j*p=p+(j/2)*(2*p) := by
      conv => lhs; rw [eq,Nat.add_mul,Nat.one_mul,Nat.mul_comm 2 (j/2),Nat.mul_assoc]
    simpa only [z,Nat.add_assoc] using right (j/2)

theorem finish {q : Nat} (all : Progression q 0 1)
    (small : ∀ b : Fin 2, SevenSpikeWindows.physical false (Suffix.row (b.val+1) q) (cut (b.val+1))=false)
    (n : Nat) (hn : 0<n) :
    ∃ d, d<44 ∧ gstep (tr (Suffix.row n q)) (cut n+d)=false := by
  by_cases big : 3≤n
  · simpa only [Nat.add_zero,Nat.mul_one,show 3+(n-3)=n by omega] using all (n-3)
  · refine ⟨0,by decide,?_⟩
    have h := small ⟨n-1,by omega⟩
    simpa only [SevenSpikeWindows.physical, Bool.false_eq_true, ↓reduceIte,
      show n-1+1=n by omega,Nat.add_zero] using h

end SevenSpikeGReplay

end Ruliology.CellularAutomata.Rule30SevenSpacedSpike
