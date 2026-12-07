module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30TerminalHearing
public import Ruliology.CellularAutomata.Rule30Certificates.SevenCellHearing

/-!
# Seven-cell strip certificate: `PairDensity 3 22 → Problem1` and `61/27` two-column entropy

Formalizes a `6125`-state 7-cell right-strip subset-cover automaton (`cells 1..7`, free eastern input
at `cell 8`) with both:
1. **12-step worst-case OR-word super-norm (`19/2`)**: `strip7_or_word_count` bounds
   `161 * 2 ^ m * (dfaWords7 0 c).length ≤ 1437 * 19 ^ m` for every center word `c` of
   length `12 * m`, yielding `problem1_of_seven_cell_pairs` (`19 ^ b < 2 ^ (24 * a + b) → PairDensity a b → Problem1`)
   and **`three_in_twenty_two : PairDensity 3 22 → Problem1`**.
2. **1-step two-column super-eigenvector (`61/27`, packed data in `Rule30Certificates.SevenCellHearing`)**: `twoColCount_mul_le` bounds
   `27 ^ n * twoColCount a n ≤ 35 * 61 ^ n` (`log₂(61/27) ≈ 1.175850 < 1.176` bits/step),
   strictly sharpening the 6-cell `148/65` rate (`rate_lt_148_65`) and Hedlund's `4 * 3 ^ m` (`twoColCount_lt_hedlund`).
-/

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 131072

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenCellHearing

open Rule30Jen Rule30Realization Rule30HorizontalDiversity Rule30TerminalCensus Rule30TerminalHearing
open Ruliology.CellularAutomata.Rule30SevenCellHearing.Data

def n0 : Nat := 0
def kP : Nat := 19
def kQ : Nat := 2
def kwMin : Nat := 161
def kw0 : Nat := 1437
def kM : Nat := 6125
def kBsuf : Nat := 10
def kBtot : Nat := 12
def kLanes : Nat := 1024
def all128 : Nat := nat_lit 0xffffffffffffffffffffffffffffffff
def b0 : Nat := 0
def b1 : Nat := 1
def b2 : Nat := 2
def b3 : Nat := 3
def b4 : Nat := 4

def repN : Nat -> Nat
  | 0 => 0
  | n + 1 => 1 + 65536 * repN n

noncomputable def zT : T61 := T61.mk z8 z8 z9 z10 z12
noncomputable def g1 (t : S1) (i : Nat) : Nat := Bool.rec t.b t.a (Nat.beq (Nat.land i (nat_lit 1)) (nat_lit 0))
noncomputable def g2 (t : S2) (i : Nat) : Nat := Bool.rec (g1 t.b i) (g1 t.a i) (Nat.beq (Nat.land i (nat_lit 2)) (nat_lit 0))
noncomputable def g3 (t : S3) (i : Nat) : Nat := Bool.rec (g2 t.b i) (g2 t.a i) (Nat.beq (Nat.land i (nat_lit 4)) (nat_lit 0))
noncomputable def g4 (t : S4) (i : Nat) : Nat := Bool.rec (g3 t.b i) (g3 t.a i) (Nat.beq (Nat.land i (nat_lit 8)) (nat_lit 0))
noncomputable def g5 (t : S5) (i : Nat) : Nat := Bool.rec (g4 t.b i) (g4 t.a i) (Nat.beq (Nat.land i (nat_lit 16)) (nat_lit 0))
noncomputable def g6 (t : S6) (i : Nat) : Nat := Bool.rec (g5 t.b i) (g5 t.a i) (Nat.beq (Nat.land i (nat_lit 32)) (nat_lit 0))
noncomputable def g7 (t : S7) (i : Nat) : Nat := Bool.rec (g6 t.b i) (g6 t.a i) (Nat.beq (Nat.land i (nat_lit 64)) (nat_lit 0))
noncomputable def g8 (t : S8) (i : Nat) : Nat := Bool.rec (g7 t.b i) (g7 t.a i) (Nat.beq (Nat.land i (nat_lit 128)) (nat_lit 0))
noncomputable def g9 (t : S9) (i : Nat) : Nat := Bool.rec (g8 t.b i) (g8 t.a i) (Nat.beq (Nat.land i (nat_lit 256)) (nat_lit 0))
noncomputable def g10 (t : S10) (i : Nat) : Nat := Bool.rec (g9 t.b i) (g9 t.a i) (Nat.beq (Nat.land i (nat_lit 512)) (nat_lit 0))
noncomputable def g11 (t : S11) (i : Nat) : Nat := Bool.rec (g10 t.b i) (g10 t.a i) (Nat.beq (Nat.land i (nat_lit 1024)) (nat_lit 0))
noncomputable def g12 (t : S12) (i : Nat) : Nat := Bool.rec (g11 t.b i) (g11 t.a i) (Nat.beq (Nat.land i (nat_lit 2048)) (nat_lit 0))
noncomputable def gT (t : T61) (i : Nat) : Nat := Bool.rec (Bool.rec (g12 t.e (Nat.sub i (nat_lit 2048))) (g10 t.d (Nat.sub i (nat_lit 1024))) (Nat.ble i (nat_lit 2047))) (Bool.rec (Bool.rec (g9 t.c (Nat.sub i (nat_lit 512))) (g8 t.b (Nat.sub i (nat_lit 256))) (Nat.ble i (nat_lit 511))) (g8 t.a i) (Nat.ble i (nat_lit 255))) (Nat.ble i (nat_lit 1023))
noncomputable def mp0 (f : Nat -> Nat) (r : Nat) : Nat := Bool.rec (f r) (nat_lit 0) (Nat.beq r (nat_lit 0))
noncomputable def mp1 (f : Nat -> Nat) (r : S1) : S1 := S1.mk (mp0 f r.a) (mp0 f r.b)
noncomputable def mp2 (f : Nat -> Nat) (r : S2) : S2 := S2.mk (mp1 f r.a) (mp1 f r.b)
noncomputable def mp3 (f : Nat -> Nat) (r : S3) : S3 := S3.mk (mp2 f r.a) (mp2 f r.b)
noncomputable def mp4 (f : Nat -> Nat) (r : S4) : S4 := S4.mk (mp3 f r.a) (mp3 f r.b)
noncomputable def mp5 (f : Nat -> Nat) (r : S5) : S5 := S5.mk (mp4 f r.a) (mp4 f r.b)
noncomputable def mp6 (f : Nat -> Nat) (r : S6) : S6 := S6.mk (mp5 f r.a) (mp5 f r.b)
noncomputable def mp7 (f : Nat -> Nat) (r : S7) : S7 := S7.mk (mp6 f r.a) (mp6 f r.b)
noncomputable def mp8 (f : Nat -> Nat) (r : S8) : S8 := S8.mk (mp7 f r.a) (mp7 f r.b)
noncomputable def mp9 (f : Nat -> Nat) (r : S9) : S9 := S9.mk (mp8 f r.a) (mp8 f r.b)
noncomputable def mp10 (f : Nat -> Nat) (r : S10) : S10 := S10.mk (mp9 f r.a) (mp9 f r.b)
noncomputable def mp11 (f : Nat -> Nat) (r : S11) : S11 := S11.mk (mp10 f r.a) (mp10 f r.b)
noncomputable def mp12 (f : Nat -> Nat) (r : S12) : S12 := S12.mk (mp11 f r.a) (mp11 f r.b)
noncomputable def mpT (f : Nat -> Nat) (r : T61) : T61 := T61.mk (mp8 f r.a) (mp8 f r.b) (mp9 f r.c) (mp10 f r.d) (mp12 f r.e)
noncomputable def al0 (f : Nat -> Nat -> Bool) (r v : Nat) : Bool := Bool.rec (f r v) true (Nat.beq r (nat_lit 0))
noncomputable def al1 (f : Nat -> Nat -> Bool) (r v : S1) : Bool := Bool.rec false (al0 f r.b v.b) (al0 f r.a v.a)
noncomputable def al2 (f : Nat -> Nat -> Bool) (r v : S2) : Bool := Bool.rec false (al1 f r.b v.b) (al1 f r.a v.a)
noncomputable def al3 (f : Nat -> Nat -> Bool) (r v : S3) : Bool := Bool.rec false (al2 f r.b v.b) (al2 f r.a v.a)
noncomputable def al4 (f : Nat -> Nat -> Bool) (r v : S4) : Bool := Bool.rec false (al3 f r.b v.b) (al3 f r.a v.a)
noncomputable def al5 (f : Nat -> Nat -> Bool) (r v : S5) : Bool := Bool.rec false (al4 f r.b v.b) (al4 f r.a v.a)
noncomputable def al6 (f : Nat -> Nat -> Bool) (r v : S6) : Bool := Bool.rec false (al5 f r.b v.b) (al5 f r.a v.a)
noncomputable def al7 (f : Nat -> Nat -> Bool) (r v : S7) : Bool := Bool.rec false (al6 f r.b v.b) (al6 f r.a v.a)
noncomputable def al8 (f : Nat -> Nat -> Bool) (r v : S8) : Bool := Bool.rec false (al7 f r.b v.b) (al7 f r.a v.a)
noncomputable def al9 (f : Nat -> Nat -> Bool) (r v : S9) : Bool := Bool.rec false (al8 f r.b v.b) (al8 f r.a v.a)
noncomputable def al10 (f : Nat -> Nat -> Bool) (r v : S10) : Bool := Bool.rec false (al9 f r.b v.b) (al9 f r.a v.a)
noncomputable def al11 (f : Nat -> Nat -> Bool) (r v : S11) : Bool := Bool.rec false (al10 f r.b v.b) (al10 f r.a v.a)
noncomputable def al12 (f : Nat -> Nat -> Bool) (r v : S12) : Bool := Bool.rec false (al11 f r.b v.b) (al11 f r.a v.a)
noncomputable def alT (f : Nat -> Nat -> Bool) (r v : T61) : Bool := Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (al12 f r.e v.e) (al10 f r.d v.d)) (al9 f r.c v.c)) (al8 f r.b v.b)) (al8 f r.a v.a)

noncomputable def gz (tr : T61) (u : Nat) : Nat :=
  Bool.rec (gT tr u) (nat_lit 0) (Nat.beq u (nat_lit 6125))

noncomputable def band (a b : Bool) : Bool := Bool.rec false b a

noncomputable def ok14 (rs v : T61) : Bool :=
  alT (fun _ vi => Nat.beq (Nat.land vi hi2L) (nat_lit 0)) rs v

noncomputable def stepStr (rs tr : T61) (sh : Nat) : T61 :=
  mpT (fun r =>
    Nat.lor
      (Nat.add (gz tr (Nat.land r (nat_lit 32767))) (gz tr (Nat.land (Nat.shiftRight r (nat_lit 15)) (nat_lit 32767))))
      (Nat.shiftLeft (gT tr (Nat.land (Nat.shiftRight r (nat_lit 30)) (nat_lit 32767))) sh)) rs

noncomputable def step0 (rs tr : T61) : T61 :=
  mpT (fun r => Nat.add (gz tr (Nat.land r (nat_lit 32767))) (gz tr (Nat.land (Nat.shiftRight r (nat_lit 15)) (nat_lit 32767)))) rs

noncomputable def step1 (rs tr : T61) : T61 :=
  mpT (fun r => gT tr (Nat.land (Nat.shiftRight r (nat_lit 30)) (nat_lit 32767))) rs

noncomputable def chkV4Node (tr0 tr1 : T61) (r _ : Nat) : Bool :=
  let w := Nat.land (Nat.shiftRight r (nat_lit 45)) (nat_lit 32767)
  let e0 := Nat.land r (nat_lit 32767)
  let e1 := Nat.land (Nat.shiftRight r (nat_lit 15)) (nat_lit 32767)
  let e2 := Nat.land (Nat.shiftRight r (nat_lit 30)) (nat_lit 32767)
  let v00 := Nat.add (gz tr0 e0) (gz tr0 e1)
  let v01 := Nat.add (gz tr1 e0) (gz tr1 e1)
  let v10 := gT tr0 e2
  let v11 := gT tr1 e2
  let base := Nat.mul (Nat.sub (nat_lit 32767) (Nat.mul (nat_lit 19) w)) repL
  band (Nat.beq (Nat.land v00 hi2L) (nat_lit 0))
    (band (Nat.beq (Nat.land v01 hi2L) (nat_lit 0))
      (band (Nat.beq (Nat.land (Nat.add base (Nat.shiftLeft v00 (nat_lit 1))) msbL) (nat_lit 0))
        (band (Nat.beq (Nat.land (Nat.add base (Nat.shiftLeft v01 (nat_lit 1))) msbL) (nat_lit 0))
          (band (Nat.beq (Nat.land (Nat.add base (Nat.shiftLeft v10 (nat_lit 1))) msbL) (nat_lit 0))
            (Nat.beq (Nat.land (Nat.add base (Nat.shiftLeft v11 (nat_lit 1))) msbL) (nat_lit 0))))))

noncomputable def runFast (rs : T61) : List Nat -> T61 -> T61 :=
  List.rec (fun tr => tr) (fun sh _ ih tr => ih (stepStr rs tr sh))

noncomputable def runSuf (rs : T61) : List Nat -> T61 -> Bool × T61 :=
  List.rec (fun tr => (ok14 rs tr, tr))
    (fun sh _ ih tr => Bool.rec (false, zT) (ih (stepStr rs tr sh)) (ok14 rs tr))

@[irreducible] def shFast : List Nat := [(nat_lit 16), (nat_lit 32), (nat_lit 64), (nat_lit 128), (nat_lit 256)]
@[irreducible] def shRem : List Nat := [(nat_lit 512), (nat_lit 1024), (nat_lit 2048), (nat_lit 4096), (nat_lit 8192)]

noncomputable def trInit : T61 :=
  mpT (fun r => Nat.land (Nat.shiftRight r (nat_lit 45)) (nat_lit 32767)) rsTree

noncomputable def checkAll : Bool :=
  let p := runSuf rsTree shRem (runFast rsTree shFast trInit)
  let tr0 := step0 rsTree p.2
  let tr1 := step1 rsTree p.2
  band p.1 (band (ok14 rsTree tr0) (alT (chkV4Node tr0 tr1) rsTree rsTree))

theorem strip_cert_ok : checkAll = true := by decide +kernel

noncomputable def nibLookup (tb v : Nat) : Nat :=
  Nat.land (Nat.shiftRight tb (Nat.shiftLeft v (nat_lit 7))) (nat_lit 0xffffffffffffffffffffffffffffffff)

noncomputable def ev0 (tb m : Nat) : Nat :=
  let v := Nat.land m (nat_lit 15)
  Bool.rec (nibLookup tb v) (nat_lit 0) (Nat.beq v (nat_lit 0))
noncomputable def ev1 (t : S1) (m : Nat) : Nat :=
  Bool.rec (Nat.lor (ev0 t.a m) (ev0 t.b (Nat.shiftRight m (nat_lit 4)))) (nat_lit 0) (Nat.beq m (nat_lit 0))
noncomputable def ev2 (t : S2) (m : Nat) : Nat :=
  Bool.rec (Nat.lor (ev1 t.a (Nat.land m (nat_lit 0xff))) (ev1 t.b (Nat.shiftRight m (nat_lit 8)))) (nat_lit 0) (Nat.beq m (nat_lit 0))
noncomputable def ev3 (t : S3) (m : Nat) : Nat :=
  Bool.rec (Nat.lor (ev2 t.a (Nat.land m (nat_lit 0xffff))) (ev2 t.b (Nat.shiftRight m (nat_lit 16)))) (nat_lit 0) (Nat.beq m (nat_lit 0))
noncomputable def ev4 (t : S4) (m : Nat) : Nat :=
  Bool.rec (Nat.lor (ev3 t.a (Nat.land m (nat_lit 0xffffffff))) (ev3 t.b (Nat.shiftRight m (nat_lit 32)))) (nat_lit 0) (Nat.beq m (nat_lit 0))
noncomputable def ev5 (t : S5) (m : Nat) : Nat :=
  let lo := Nat.land m (nat_lit 0xffffffffffffffff)
  let hi := Nat.shiftRight m (nat_lit 64)
  Nat.lor (ev4 t.a lo) (ev4 t.b hi)

noncomputable def maskOf (q : Nat) : Nat := gT msTree q

noncomputable def chkEdge00 (ms : T61) (m q' : Nat) : Bool :=
  let me := Nat.land m (nat_lit 0x55555555555555555555555555555555)
  Bool.rec (Nat.beq me (nat_lit 0))
    (Nat.beq (Nat.land (ev5 nib00 me) (Nat.xor (nat_lit 0xffffffffffffffffffffffffffffffff) (gT ms q'))) (nat_lit 0))
    (Nat.ble (Nat.add q' (nat_lit 1)) (nat_lit 6125))

noncomputable def chkEdge01 (ms : T61) (m q' : Nat) : Bool :=
  let mo := Nat.land m (nat_lit 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
  Bool.rec (Nat.beq mo (nat_lit 0))
    (Nat.beq (Nat.land (ev5 nib01 mo) (Nat.xor (nat_lit 0xffffffffffffffffffffffffffffffff) (gT ms q'))) (nat_lit 0))
    (Nat.ble (Nat.add q' (nat_lit 1)) (nat_lit 6125))

noncomputable def chkEdge11 (ms : T61) (m q' : Nat) : Bool :=
  Bool.rec (Nat.beq m (nat_lit 0))
    (Nat.beq (Nat.land (ev5 nib11 m) (Nat.xor (nat_lit 0xffffffffffffffffffffffffffffffff) (gT ms q'))) (nat_lit 0))
    (Nat.ble (Nat.add q' (nat_lit 1)) (nat_lit 6125))

noncomputable def allActive (rs : T61) : Nat -> Bool :=
  Nat.rec true (fun q ih => Bool.rec false (Bool.rec true false (Nat.beq (gT rs q) (nat_lit 0))) ih)

noncomputable def coverNode7 (r m : Nat) : Bool :=
  let w := Nat.land (Nat.shiftRight r (nat_lit 45)) (nat_lit 32767)
  let e0 := Nat.land r (nat_lit 32767)
  let e1 := Nat.land (Nat.shiftRight r (nat_lit 15)) (nat_lit 32767)
  let e2 := Nat.land (Nat.shiftRight r (nat_lit 30)) (nat_lit 32767)
  band
    (band (Nat.ble (nat_lit 161) w)
      (band (Nat.ble e0 (nat_lit 6125))
        (band (Nat.ble e1 (nat_lit 6125))
          (band (Nat.ble e2 (nat_lit 6125)) (Nat.ble w (nat_lit 1437))))))
    (band (chkEdge00 msTree m e0)
      (band (chkEdge01 msTree m e1)
        (chkEdge11 msTree m e2)))

noncomputable def checkCover7 : Bool :=
  band
    (band (Nat.beq (gT msTree (nat_lit 0)) (nat_lit 0xffffffffffffffffffffffffffffffff))
      (band (Nat.beq (Nat.land (Nat.shiftRight (gT rsTree (nat_lit 0)) (nat_lit 45)) (nat_lit 32767)) (nat_lit 1437))
        (Nat.beq (gT rsTree (nat_lit 6125)) (nat_lit 0))))
    (band (allActive rsTree (nat_lit 6125)) (alT coverNode7 rsTree msTree))

theorem cover_ok : checkCover7 = true := by decide +kernel

noncomputable def sub4 (t : S5) (j : Nat) : S4 := Bool.rec t.a t.b (Nat.testBit j b4)
noncomputable def sub3 (t : S4) (j : Nat) : S3 := Bool.rec t.a t.b (Nat.testBit j b3)
noncomputable def sub2 (t : S3) (j : Nat) : S2 := Bool.rec t.a t.b (Nat.testBit j b2)
noncomputable def sub1 (t : S2) (j : Nat) : S1 := Bool.rec t.a t.b (Nat.testBit j b1)
noncomputable def getNib7 (t : S5) (j : Nat) : Nat :=
  let s1 := sub1 (sub2 (sub3 (sub4 t j) j) j) j
  Bool.rec s1.a s1.b (Nat.testBit j b0)

def code7 (f : Nat -> Bool) : Nat :=
  (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) + 2 * ((if f 2 then 1 else 0) +
  2 * ((if f 3 then 1 else 0) + 2 * ((if f 4 then 1 else 0) + 2 * ((if f 5 then 1 else 0) +
  2 * (if f 6 then 1 else 0))))))

def nextCode7 (c0 : Bool) (s : Nat) (ext : Bool) : Nat :=
  code7 (fun j =>
    let l := if j = 0 then c0 else s.testBit (j - 1)
    let m := s.testBit j
    let r := if j = 6 then ext else s.testBit (j + 1)
    rule l m r)

noncomputable def innerNib7 (tb r n0c n1c : Nat) : Nat -> Bool :=
  Nat.rec true (fun v ihv =>
    Bool.rec ihv
      (Bool.rec false (Bool.rec false ihv (Nat.testBit (nibLookup tb v) n1c)) (Nat.testBit (nibLookup tb v) n0c))
      (Nat.testBit v r))

noncomputable def chkNibFast7 (nt : S5) (c0 obs : Bool) : Nat -> Bool :=
  Nat.rec true (fun s ih =>
    Bool.rec false
      (Bool.rec true
        (innerNib7 (getNib7 nt (Nat.div s (nat_lit 4))) (Nat.mod s (nat_lit 4)) (nextCode7 c0 s false) (nextCode7 c0 s true) (nat_lit 16))
        (Bool.beq (Bool.or c0 (Nat.testBit s (nat_lit 0))) obs)) ih)

theorem nib_fast_ok :
    band (chkNibFast7 nib00 false false (nat_lit 128))
      (band (chkNibFast7 nib01 false true (nat_lit 128)) (chkNibFast7 nib11 true true (nat_lit 128))) = true := by
  decide +kernel

theorem bool_rec_false_eq {b c : Bool} (h : Bool.rec false b c = true) : c = true ∧ b = true := by
  cases c <;> cases b <;> simp at h ⊢

theorem band_eq_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true :=
  bool_rec_false_eq h

theorem beq_n0_false_of_ne {x : Nat} (h : x ≠ 0) : Nat.beq x (nat_lit 0) = false := by
  cases hb : Nat.beq x (nat_lit 0)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem al0_true_of_ne (f : Nat -> Nat -> Bool) (r v : Nat) (hnz : r ≠ 0) (h : al0 f r v = true) : f r v = true := by
  unfold al0 at h; rw [beq_n0_false_of_ne hnz] at h; exact h

theorem testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = xor (a.testBit i) (b.testBit i) := Nat.testBit_xor a b i
theorem testBit_shr' (a b i : Nat) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) := Nat.testBit_shiftRight a
theorem testBit_shl' (a b i : Nat) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) := Nat.testBit_shiftLeft a

theorem g1_mp1 (f : Nat -> Nat) (r : S1) (i : Nat) : g1 (mp1 f r) i = mp0 f (g1 r i) := by unfold g1 mp1; cases Nat.beq (Nat.land i (nat_lit 1)) (nat_lit 0) <;> rfl
theorem g2_mp2 (f : Nat -> Nat) (r : S2) (i : Nat) : g2 (mp2 f r) i = mp0 f (g2 r i) := by unfold g2 mp2; cases Nat.beq (Nat.land i (nat_lit 2)) (nat_lit 0) <;> simp [g1_mp1]
theorem g3_mp3 (f : Nat -> Nat) (r : S3) (i : Nat) : g3 (mp3 f r) i = mp0 f (g3 r i) := by unfold g3 mp3; cases Nat.beq (Nat.land i (nat_lit 4)) (nat_lit 0) <;> simp [g2_mp2]
theorem g4_mp4 (f : Nat -> Nat) (r : S4) (i : Nat) : g4 (mp4 f r) i = mp0 f (g4 r i) := by unfold g4 mp4; cases Nat.beq (Nat.land i (nat_lit 8)) (nat_lit 0) <;> simp [g3_mp3]
theorem g5_mp5 (f : Nat -> Nat) (r : S5) (i : Nat) : g5 (mp5 f r) i = mp0 f (g5 r i) := by unfold g5 mp5; cases Nat.beq (Nat.land i (nat_lit 16)) (nat_lit 0) <;> simp [g4_mp4]
theorem g6_mp6 (f : Nat -> Nat) (r : S6) (i : Nat) : g6 (mp6 f r) i = mp0 f (g6 r i) := by unfold g6 mp6; cases Nat.beq (Nat.land i (nat_lit 32)) (nat_lit 0) <;> simp [g5_mp5]
theorem g7_mp7 (f : Nat -> Nat) (r : S7) (i : Nat) : g7 (mp7 f r) i = mp0 f (g7 r i) := by unfold g7 mp7; cases Nat.beq (Nat.land i (nat_lit 64)) (nat_lit 0) <;> simp [g6_mp6]
theorem g8_mp8 (f : Nat -> Nat) (r : S8) (i : Nat) : g8 (mp8 f r) i = mp0 f (g8 r i) := by unfold g8 mp8; cases Nat.beq (Nat.land i (nat_lit 128)) (nat_lit 0) <;> simp [g7_mp7]
theorem g9_mp9 (f : Nat -> Nat) (r : S9) (i : Nat) : g9 (mp9 f r) i = mp0 f (g9 r i) := by unfold g9 mp9; cases Nat.beq (Nat.land i (nat_lit 256)) (nat_lit 0) <;> simp [g8_mp8]
theorem g10_mp10 (f : Nat -> Nat) (r : S10) (i : Nat) : g10 (mp10 f r) i = mp0 f (g10 r i) := by unfold g10 mp10; cases Nat.beq (Nat.land i (nat_lit 512)) (nat_lit 0) <;> simp [g9_mp9]
theorem g11_mp11 (f : Nat -> Nat) (r : S11) (i : Nat) : g11 (mp11 f r) i = mp0 f (g11 r i) := by unfold g11 mp11; cases Nat.beq (Nat.land i (nat_lit 1024)) (nat_lit 0) <;> simp [g10_mp10]
theorem g12_mp12 (f : Nat -> Nat) (r : S12) (i : Nat) : g12 (mp12 f r) i = mp0 f (g12 r i) := by unfold g12 mp12; cases Nat.beq (Nat.land i (nat_lit 2048)) (nat_lit 0) <;> simp [g11_mp11]
theorem gT_mpT (f : Nat -> Nat) (r : T61) (i : Nat) : gT (mpT f r) i = mp0 f (gT r i) := by
  unfold gT mpT; cases Nat.ble i (nat_lit 1023)
  · cases Nat.ble i (nat_lit 2047) <;> simp [g10_mp10, g12_mp12]
  · cases Nat.ble i (nat_lit 255)
    · cases Nat.ble i (nat_lit 511) <;> simp [g8_mp8, g9_mp9]
    · simp [g8_mp8]
theorem al1_spec (f : Nat -> Nat -> Bool) (r v : S1) (h : al1 f r v = true) (i : Nat) : al0 f (g1 r i) (g1 v i) = true := by obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g1; cases Nat.beq (Nat.land i (nat_lit 1)) (nat_lit 0); exact hb; exact ha
theorem al2_spec (f : Nat -> Nat -> Bool) (r v : S2) (h : al2 f r v = true) (i : Nat) : al0 f (g2 r i) (g2 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g2; cases Nat.beq (Nat.land i (nat_lit 2)) (nat_lit 0)
  · exact al1_spec f r.b v.b hb i
  · exact al1_spec f r.a v.a ha i
theorem al3_spec (f : Nat -> Nat -> Bool) (r v : S3) (h : al3 f r v = true) (i : Nat) : al0 f (g3 r i) (g3 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g3; cases Nat.beq (Nat.land i (nat_lit 4)) (nat_lit 0)
  · exact al2_spec f r.b v.b hb i
  · exact al2_spec f r.a v.a ha i
theorem al4_spec (f : Nat -> Nat -> Bool) (r v : S4) (h : al4 f r v = true) (i : Nat) : al0 f (g4 r i) (g4 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g4; cases Nat.beq (Nat.land i (nat_lit 8)) (nat_lit 0)
  · exact al3_spec f r.b v.b hb i
  · exact al3_spec f r.a v.a ha i
theorem al5_spec (f : Nat -> Nat -> Bool) (r v : S5) (h : al5 f r v = true) (i : Nat) : al0 f (g5 r i) (g5 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g5; cases Nat.beq (Nat.land i (nat_lit 16)) (nat_lit 0)
  · exact al4_spec f r.b v.b hb i
  · exact al4_spec f r.a v.a ha i
theorem al6_spec (f : Nat -> Nat -> Bool) (r v : S6) (h : al6 f r v = true) (i : Nat) : al0 f (g6 r i) (g6 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g6; cases Nat.beq (Nat.land i (nat_lit 32)) (nat_lit 0)
  · exact al5_spec f r.b v.b hb i
  · exact al5_spec f r.a v.a ha i
theorem al7_spec (f : Nat -> Nat -> Bool) (r v : S7) (h : al7 f r v = true) (i : Nat) : al0 f (g7 r i) (g7 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g7; cases Nat.beq (Nat.land i (nat_lit 64)) (nat_lit 0)
  · exact al6_spec f r.b v.b hb i
  · exact al6_spec f r.a v.a ha i
theorem al8_spec (f : Nat -> Nat -> Bool) (r v : S8) (h : al8 f r v = true) (i : Nat) : al0 f (g8 r i) (g8 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g8; cases Nat.beq (Nat.land i (nat_lit 128)) (nat_lit 0)
  · exact al7_spec f r.b v.b hb i
  · exact al7_spec f r.a v.a ha i
theorem al9_spec (f : Nat -> Nat -> Bool) (r v : S9) (h : al9 f r v = true) (i : Nat) : al0 f (g9 r i) (g9 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g9; cases Nat.beq (Nat.land i (nat_lit 256)) (nat_lit 0)
  · exact al8_spec f r.b v.b hb i
  · exact al8_spec f r.a v.a ha i
theorem al10_spec (f : Nat -> Nat -> Bool) (r v : S10) (h : al10 f r v = true) (i : Nat) : al0 f (g10 r i) (g10 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g10; cases Nat.beq (Nat.land i (nat_lit 512)) (nat_lit 0)
  · exact al9_spec f r.b v.b hb i
  · exact al9_spec f r.a v.a ha i
theorem al11_spec (f : Nat -> Nat -> Bool) (r v : S11) (h : al11 f r v = true) (i : Nat) : al0 f (g11 r i) (g11 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g11; cases Nat.beq (Nat.land i (nat_lit 1024)) (nat_lit 0)
  · exact al10_spec f r.b v.b hb i
  · exact al10_spec f r.a v.a ha i
theorem al12_spec (f : Nat -> Nat -> Bool) (r v : S12) (h : al12 f r v = true) (i : Nat) : al0 f (g12 r i) (g12 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold g12; cases Nat.beq (Nat.land i (nat_lit 2048)) (nat_lit 0)
  · exact al11_spec f r.b v.b hb i
  · exact al11_spec f r.a v.a ha i
theorem alT_spec (f : Nat -> Nat -> Bool) (r v : T61) (h : alT f r v = true) (i : Nat) : al0 f (gT r i) (gT v i) = true := by
  obtain ⟨ha, r1⟩ := bool_rec_false_eq h; obtain ⟨hb, r2⟩ := bool_rec_false_eq r1
  obtain ⟨hc, r3⟩ := bool_rec_false_eq r2; obtain ⟨hd, he⟩ := bool_rec_false_eq r3
  unfold gT; cases Nat.ble i (nat_lit 1023)
  · cases Nat.ble i (nat_lit 2047)
    · exact al12_spec f r.e v.e he (Nat.sub i (nat_lit 2048))
    · exact al10_spec f r.d v.d hd (Nat.sub i (nat_lit 1024))
  · cases Nat.ble i (nat_lit 255)
    · cases Nat.ble i (nat_lit 511)
      · exact al9_spec f r.c v.c hc (Nat.sub i (nat_lit 512))
      · exact al8_spec f r.b v.b hb (Nat.sub i (nat_lit 256))
    · exact al8_spec f r.a v.a ha i

theorem gz_eq_gT {tr : T61} (hM : gT tr kM = 0) (u : Nat) : gz tr u = gT tr u := by
  unfold gz
  cases hb : Nat.beq u (nat_lit 6125)
  · rfl
  · have hu : u = kM := Nat.eq_of_beq_eq_true hb
    rw [hu, hM]

attribute [irreducible] gT mpT alT zT gz

def BitBounded (B x : Nat) : Prop := ∀ j, B ≤ j → x.testBit j = false

theorem repL_eq : repL = repN kLanes := by decide +kernel
theorem hi2L_eq : hi2L = 49152 * repN kLanes := by decide +kernel
theorem msbL_eq : msbL = 32768 * repN kLanes := by decide +kernel

theorem lor_shift_bounded {B a b : Nat} (ha : BitBounded B a) (hb : BitBounded B b) : BitBounded (2 * B) (Nat.lor a (Nat.shiftLeft b B)) := by
  intro j hj; rw [testBit_lor', testBit_shl', ha j (by omega), hb (j - B) (by omega)]; simp

def rStrip7 (x : Int -> Bool) (t : Nat) : Nat := code7 (fun j => evol x t ((j : Int) + 1))

def code7B (b0 b1 b2 b3 b4 b5 b6 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * ((if b1 then 1 else 0) + 2 * ((if b2 then 1 else 0) +
  2 * ((if b3 then 1 else 0) + 2 * ((if b4 then 1 else 0) + 2 * ((if b5 then 1 else 0) +
  2 * (if b6 then 1 else 0))))))

theorem code7B_lt : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, code7B b0 b1 b2 b3 b4 b5 b6 < 128 := by decide +kernel

theorem code7_lt (f : Nat -> Bool) : code7 f < 128 := code7B_lt (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)

def sel7 (b0 b1 b2 b3 b4 b5 b6 : Bool) (j : Nat) : Bool :=
  match j with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6

theorem code7B_testBit : ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (j : Fin 7),
    (code7B b0 b1 b2 b3 b4 b5 b6).testBit j.val = sel7 b0 b1 b2 b3 b4 b5 b6 j.val := by decide +kernel

theorem code7_testBit (f : Nat -> Bool) (j : Nat) (hj : j < 7) : (code7 f).testBit j = f j := by
  have h := code7B_testBit (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) ⟨j, hj⟩
  change (code7 f).testBit j = sel7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) j at h
  rw [h]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem code7_congr {f g : Nat -> Bool} (h : ∀ j, j < 7 → f j = g j) : code7 f = code7 g := by
  unfold code7
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)]

theorem rStrip7_succ (x : Int -> Bool) (t : Nat) :
    rStrip7 x (t + 1) = nextCode7 (evol x t 0) (rStrip7 x t) (evol x t 8) := by
  unfold rStrip7 nextCode7; apply code7_congr; intro j hj; show rule _ _ _ = _
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 0 (by decide), code7_testBit _ 1 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 0 (by decide), code7_testBit _ 1 (by decide), code7_testBit _ 2 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 1 (by decide), code7_testBit _ 2 (by decide), code7_testBit _ 3 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 2 (by decide), code7_testBit _ 3 (by decide), code7_testBit _ 4 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 3 (by decide), code7_testBit _ 4 (by decide), code7_testBit _ 5 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 4 (by decide), code7_testBit _ 5 (by decide), code7_testBit _ 6 (by decide)]; congr 1
  · dsimp only [↓reduceIte]; rw [code7_testBit _ 5 (by decide), code7_testBit _ 6 (by decide)]; congr 1

theorem ne_zero_of_testBit {x r : Nat} (h : x.testBit r = true) : x ≠ 0 := by
  intro hz; subst hz; simp at h

theorem shr_shr_eq (m a b : Nat) : Nat.shiftRight (Nat.shiftRight m a) b = Nat.shiftRight m (a + b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_shr', testBit_shr', testBit_shr', Nat.add_assoc]

theorem ev0_mem (tb m r b : Nat) (hvr : (Nat.land m (nat_lit 15)).testBit r = true)
    (hb : (nibLookup tb (Nat.land m (nat_lit 15))).testBit b = true) : (ev0 tb m).testBit b = true := by
  unfold ev0; dsimp only
  rw [beq_n0_false_of_ne (ne_zero_of_testBit hvr)]; exact hb

theorem ev1_mem (t : S1) (m j r b : Nat) (hj : j < 2)
    (hvr : (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15)).testBit r = true)
    (hb : (nibLookup (Bool.rec t.a t.b (j.testBit 0)) (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15))).testBit b = true) :
    (ev1 t m).testBit b = true := by
  have hmnz : m ≠ 0 := by
    intro hz; subst hz
    have : Nat.land (Nat.shiftRight 0 (4 * j)) (nat_lit 15) = 0 := by simp
    rw [this] at hvr; simp at hvr
  unfold ev1; rw [beq_n0_false_of_ne hmnz]; dsimp only; rw [testBit_lor']
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · have hj0 : (0 : Nat).testBit 0 = false := by decide
    rw [hj0] at hb
    have hvr' : (Nat.land m (nat_lit 15)).testBit r = true := by simpa using hvr
    have hb' : (nibLookup t.a (Nat.land m (nat_lit 15))).testBit b = true := by simpa using hb
    rw [ev0_mem t.a m r b hvr' hb', Bool.true_or]
  · have hj1 : (1 : Nat).testBit 0 = true := by decide
    rw [hj1] at hb; dsimp only at hb
    simp only [Nat.mul_one] at hvr hb
    rw [ev0_mem t.b (Nat.shiftRight m (nat_lit 4)) r b hvr hb, Bool.or_true]

theorem land_mask_shr_land {w mask m j : Nat} (hmask : mask = 2 ^ w - 1) (hw : 4 * (j + 1) ≤ w) :
    Nat.land (Nat.shiftRight (Nat.land m mask) (4 * j)) (nat_lit 15) =
    Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15) := by
  subst hmask
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land', testBit_shr', testBit_shr', testBit_land']
  by_cases hi : i < 4
  · rw [Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), Bool.and_true]
  · have hk : (nat_lit 15).testBit i = false := by
      rw [show (nat_lit 15) = 2 ^ 4 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hi
    rw [hk, Bool.and_false, Bool.and_false]

theorem ev2_mem (t : S2) (m j r b : Nat) (hj : j < 4)
    (hvr : (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15)).testBit r = true)
    (hb : (nibLookup (let s1 : S1 := Bool.rec t.a t.b (j.testBit 1); Bool.rec s1.a s1.b (j.testBit 0)) (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15))).testBit b = true) :
    (ev2 t m).testBit b = true := by
  have hmnz : m ≠ 0 := by
    intro hz; subst hz
    have : Nat.land (Nat.shiftRight 0 (4 * j)) (nat_lit 15) = 0 := by simp
    rw [this] at hvr; simp at hvr
  unfold ev2; rw [beq_n0_false_of_ne hmnz]; dsimp only; rw [testBit_lor']
  by_cases hj2 : j < 2
  · have hbit : j.testBit 1 = false := by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
    rw [hbit] at hb; dsimp only at hb
    have hml := land_mask_shr_land (w := 8) (mask := nat_lit 0xff) (m := m) (j := j) (by decide) (by omega)
    rw [← hml] at hvr hb
    rw [ev1_mem t.a (Nat.land m (nat_lit 0xff)) j r b hj2 hvr hb, Bool.true_or]
  · have hbit : j.testBit 1 = true := by rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> decide
    have hb0 : (j - 2).testBit 0 = j.testBit 0 := by rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> decide
    rw [hbit, ← hb0] at hb; dsimp only at hb
    have hsh : Nat.shiftRight (Nat.shiftRight m (nat_lit 8)) (4 * (j - 2)) = Nat.shiftRight m (4 * j) := by
      rw [shr_shr_eq]; change Nat.shiftRight m (8 + 4 * (j - 2)) = _; congr 1; omega
    rw [← hsh] at hvr hb
    rw [ev1_mem t.b (Nat.shiftRight m (nat_lit 8)) (j - 2) r b (by omega) hvr hb, Bool.or_true]

theorem ev3_mem (t : S3) (m j r b : Nat) (hj : j < 8)
    (hvr : (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15)).testBit r = true)
    (hb : (nibLookup (let s1 := sub1 (Bool.rec t.a t.b (j.testBit 2)) j; Bool.rec s1.a s1.b (j.testBit 0)) (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15))).testBit b = true) :
    (ev3 t m).testBit b = true := by
  have hmnz : m ≠ 0 := by
    intro hz; subst hz
    have : Nat.land (Nat.shiftRight 0 (4 * j)) (nat_lit 15) = 0 := by simp
    rw [this] at hvr; simp at hvr
  unfold ev3; rw [beq_n0_false_of_ne hmnz]; dsimp only; rw [testBit_lor']
  by_cases hj4 : j < 4
  · have hbit : j.testBit 2 = false := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
    rw [hbit] at hb; dsimp only [sub1, b1] at hb
    have hml := land_mask_shr_land (w := 16) (mask := nat_lit 0xffff) (m := m) (j := j) (by decide) (by omega)
    rw [← hml] at hvr hb
    rw [ev2_mem t.a (Nat.land m (nat_lit 0xffff)) j r b hj4 hvr hb, Bool.true_or]
  · have hbit : j.testBit 2 = true := by
      rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;> decide
    have hb1 : (j - 4).testBit 1 = j.testBit 1 := by
      rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;> decide
    have hb0 : (j - 4).testBit 0 = j.testBit 0 := by
      rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl <;> decide
    dsimp only [sub1, b1] at hb; rw [hbit, ← hb1, ← hb0] at hb; dsimp only at hb
    have hsh : Nat.shiftRight (Nat.shiftRight m (nat_lit 16)) (4 * (j - 4)) = Nat.shiftRight m (4 * j) := by
      rw [shr_shr_eq]; change Nat.shiftRight m (16 + 4 * (j - 4)) = _; congr 1; omega
    rw [← hsh] at hvr hb
    rw [ev2_mem t.b (Nat.shiftRight m (nat_lit 16)) (j - 4) r b (by omega) hvr hb, Bool.or_true]

theorem low3_false : ∀ j : Fin 8, j.val.testBit 3 = false := by decide +kernel
theorem low4_false : ∀ j : Fin 16, j.val.testBit 4 = false := by decide +kernel

theorem sub8_bits : ∀ j : Fin 16, 8 ≤ j.val →
    j.val.testBit 3 = true ∧
    (j.val - 8).testBit 2 = j.val.testBit 2 ∧
    (j.val - 8).testBit 1 = j.val.testBit 1 ∧
    (j.val - 8).testBit 0 = j.val.testBit 0 := by decide +kernel

theorem sub16_bits : ∀ j : Fin 32, 16 ≤ j.val →
    j.val.testBit 4 = true ∧
    (j.val - 16).testBit 3 = j.val.testBit 3 ∧
    (j.val - 16).testBit 2 = j.val.testBit 2 ∧
    (j.val - 16).testBit 1 = j.val.testBit 1 ∧
    (j.val - 16).testBit 0 = j.val.testBit 0 := by decide +kernel

theorem ev4_mem (t : S4) (m j r b : Nat) (hj : j < 16)
    (hvr : (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15)).testBit r = true)
    (hb : (nibLookup (let s1 := sub1 (sub2 (Bool.rec t.a t.b (j.testBit 3)) j) j; Bool.rec s1.a s1.b (j.testBit 0)) (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15))).testBit b = true) :
    (ev4 t m).testBit b = true := by
  have hmnz : m ≠ 0 := by
    intro hz; subst hz
    have : Nat.land (Nat.shiftRight 0 (4 * j)) (nat_lit 15) = 0 := by simp
    rw [this] at hvr; simp at hvr
  unfold ev4; rw [beq_n0_false_of_ne hmnz]; dsimp only; rw [testBit_lor']
  by_cases hj8 : j < 8
  · have hbit : j.testBit 3 = false := low3_false ⟨j, hj8⟩
    dsimp only [sub1, sub2, b2, b1] at hb; rw [hbit] at hb; dsimp only at hb
    have hml := land_mask_shr_land (w := 32) (mask := nat_lit 0xffffffff) (m := m) (j := j) (by decide) (by omega)
    rw [← hml] at hvr hb
    rw [ev3_mem t.a (Nat.land m (nat_lit 0xffffffff)) j r b hj8 hvr hb, Bool.true_or]
  · obtain ⟨hbit, hb2, hb1, hb0⟩ := sub8_bits ⟨j, hj⟩ (by dsimp only; omega)
    dsimp only [sub1, sub2, b2, b1] at hb; rw [hbit, ← hb2, ← hb1, ← hb0] at hb; dsimp only at hb
    have hsh : Nat.shiftRight (Nat.shiftRight m (nat_lit 32)) (4 * (j - 8)) = Nat.shiftRight m (4 * j) := by
      rw [shr_shr_eq]; change Nat.shiftRight m (32 + 4 * (j - 8)) = _; congr 1; omega
    rw [← hsh] at hvr hb
    rw [ev3_mem t.b (Nat.shiftRight m (nat_lit 32)) (j - 8) r b (by omega) hvr hb, Bool.or_true]

theorem ev5_mem (nt : S5) (m j r b : Nat) (hj : j < 32)
    (hvr : (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15)).testBit r = true)
    (hb : (nibLookup (getNib7 nt j) (Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15))).testBit b = true) :
    (ev5 nt m).testBit b = true := by
  unfold ev5; dsimp only; rw [testBit_lor']
  unfold getNib7 sub4 at hb; dsimp only [b4, b0] at hb
  by_cases hj16 : j < 16
  · have hbit : j.testBit 4 = false := low4_false ⟨j, hj16⟩
    dsimp only [sub1, sub2, sub3, b3, b2, b1] at hb; rw [hbit] at hb; dsimp only at hb
    have hml := land_mask_shr_land (w := 64) (mask := nat_lit 0xffffffffffffffff) (m := m) (j := j) (by decide) (by omega)
    rw [← hml] at hvr hb
    rw [ev4_mem nt.a (Nat.land m (nat_lit 0xffffffffffffffff)) j r b hj16 hvr hb, Bool.true_or]
  · obtain ⟨hbit, hb3, hb2, hb1, hb0⟩ := sub16_bits ⟨j, hj⟩ (by dsimp only; omega)
    dsimp only [sub1, sub2, sub3, b3, b2, b1] at hb; rw [hbit, ← hb3, ← hb2, ← hb1, ← hb0] at hb; dsimp only at hb
    have hsh : Nat.shiftRight (Nat.shiftRight m (nat_lit 64)) (4 * (j - 16)) = Nat.shiftRight m (4 * j) := by
      rw [shr_shr_eq]; change Nat.shiftRight m (64 + 4 * (j - 16)) = _; congr 1; omega
    rw [← hsh] at hvr hb
    rw [ev4_mem nt.b (Nat.shiftRight m (nat_lit 64)) (j - 16) r b (by omega) hvr hb, Bool.or_true]

theorem innerNib7_spec (tb r n0c n1c : Nat) : ∀ V v, v < V → innerNib7 tb r n0c n1c V = true →
    v.testBit r = true → (nibLookup tb v).testBit n0c = true ∧ (nibLookup tb v).testBit n1c = true
  | 0, _, hv, _, _ => absurd hv (Nat.not_lt_zero _)
  | V + 1, v, hv, h, hvr => by
    change Bool.rec (innerNib7 tb r n0c n1c V) (Bool.rec false (Bool.rec false (innerNib7 tb r n0c n1c V) ((nibLookup tb V).testBit n1c)) ((nibLookup tb V).testBit n0c)) (V.testBit r) = true at h
    by_cases hveq : v = V
    · subst hveq; rw [hvr] at h; dsimp only at h
      obtain ⟨hc0, h'⟩ := bool_rec_false_eq h; obtain ⟨hc1, _⟩ := bool_rec_false_eq h'; exact ⟨hc0, hc1⟩
    · cases hVr : V.testBit r <;> rw [hVr] at h <;> dsimp only at h
      · exact innerNib7_spec tb r n0c n1c V v (by omega) h hvr
      · obtain ⟨_, h'⟩ := bool_rec_false_eq h; obtain ⟨_, h''⟩ := bool_rec_false_eq h'
        exact innerNib7_spec tb r n0c n1c V v (by omega) h'' hvr

theorem chkNibFast7_spec (nt : S5) (c0 obs : Bool) : ∀ S s, s < S → chkNibFast7 nt c0 obs S = true →
    (c0 || s.testBit 0) = obs → ∀ v, v < 16 → v.testBit (s % 4) = true → ∀ ext,
    (nibLookup (getNib7 nt (s / 4)) v).testBit (nextCode7 c0 s ext) = true
  | 0, _, hs, _, _, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | S + 1, s, hs, h, hobs, v, hv, hvr, ext => by
    change Bool.rec false (Bool.rec true (innerNib7 (getNib7 nt (S / 4)) (S % 4) (nextCode7 c0 S false) (nextCode7 c0 S true) 16) (Bool.beq (c0 || S.testBit 0) obs)) (chkNibFast7 nt c0 obs S) = true at h
    obtain ⟨hprev, hcur⟩ := bool_rec_false_eq h
    by_cases hseq : s = S
    · subst hseq; have hbb : Bool.beq obs obs = true := by cases obs <;> rfl
      rw [hobs, hbb] at hcur; dsimp only at hcur
      obtain ⟨e0, e1⟩ := innerNib7_spec _ _ _ _ 16 v hv hcur hvr
      cases ext
      · exact e0
      · exact e1
    · exact chkNibFast7_spec nt c0 obs S s (by omega) hprev hobs v hv hvr ext

theorem ev5_step_sound {nt : S5} {c0 obs : Bool} (hnib : chkNibFast7 nt c0 obs (nat_lit 128) = true)
    {m s : Nat} (hs : s < 128) (hms : m.testBit s = true) (hobs : (c0 || s.testBit 0) = obs) (ext : Bool) :
    (ev5 nt m).testBit (nextCode7 c0 s ext) = true := by
  let j := s / 4
  let v := Nat.land (Nat.shiftRight m (4 * j)) (nat_lit 15)
  have hj : j < 32 := by omega
  have hv_lt : v < 16 := by
    change ((m >>> (4 * j)) &&& (2 ^ 4 - 1)) < 16
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hvr : v.testBit (s % 4) = true := by
    change (Nat.land (Nat.shiftRight m (4 * j)) (2 ^ 4 - 1)).testBit (s % 4) = true
    rw [testBit_land', Nat.testBit_two_pow_sub_one, testBit_shr']
    have hmod : s % 4 < 4 := by omega
    rw [decide_eq_true hmod, Bool.and_true, show 4 * j + s % 4 = s by omega, hms]
  have hstep := chkNibFast7_spec nt c0 obs 128 s hs hnib hobs v hv_lt hvr ext
  exact ev5_mem nt m j (s % 4) _ hj hvr hstep

noncomputable def recOf (q : Nat) : Nat := gT rsTree q
noncomputable def e00 (q : Nat) : Nat := Nat.land (recOf q) (nat_lit 32767)
noncomputable def e01 (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf q) (nat_lit 15)) (nat_lit 32767)
noncomputable def e11 (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf q) (nat_lit 30)) (nat_lit 32767)
noncomputable def wRaw (q : Nat) : Nat := Nat.land (Nat.shiftRight (recOf q) (nat_lit 45)) (nat_lit 32767)
noncomputable def wOf (q : Nat) : Nat := if q < kM then wRaw q else 0

theorem wOf_lt {q : Nat} (h : q < kM) : wOf q = wRaw q := by unfold wOf; simp only [h, ↓reduceIte]
theorem wOf_ge {q : Nat} (h : ¬ q < kM) : wOf q = 0 := by unfold wOf; simp only [h, ↓reduceIte]

theorem allActive_spec : ∀ Q q, q < Q → allActive rsTree Q = true → recOf q ≠ 0
  | 0, _, hq, _ => absurd hq (Nat.not_lt_zero _)
  | Q + 1, q, hq, h => by
    change Bool.rec false (Bool.rec true false (Nat.beq (gT rsTree Q) (nat_lit 0))) (allActive rsTree Q) = true at h
    obtain ⟨hprev, hcur⟩ := bool_rec_false_eq h
    by_cases hqe : q = Q
    · subst hqe; intro hz; change gT rsTree q = 0 at hz; rw [hz] at hcur; simp at hcur
    · exact allActive_spec Q q (by omega) hprev

theorem chkEdge_core {nt : S5} {pm q' s s' : Nat} {c0 obs : Bool}
    (hnib : chkNibFast7 nt c0 obs (nat_lit 128) = true)
    (h : Bool.rec (Nat.beq pm (nat_lit 0))
      (Nat.beq (Nat.land (ev5 nt pm) (Nat.xor (nat_lit 0xffffffffffffffffffffffffffffffff) (maskOf q'))) (nat_lit 0))
      (Nat.ble (Nat.add q' (nat_lit 1)) (nat_lit 6125)) = true)
    (hs : s < 128) (hs' : s' < 128) (hpm : pm.testBit s = true) (hobs : (c0 || s.testBit 0) = obs)
    (ext : Bool) (hnxt : nextCode7 c0 s ext = s') :
    q' < kM ∧ (maskOf q').testBit s' = true := by
  cases hble : Nat.ble (Nat.add q' (nat_lit 1)) (nat_lit 6125) <;> rw [hble] at h <;> dsimp only at h
  · have hzero : pm = 0 := Nat.eq_of_beq_eq_true h; subst hzero; simp at hpm
  · have hlt : q' < kM := by
      have hle' : Nat.add q' (nat_lit 1) ≤ (nat_lit 6125) := Nat.le_of_ble_eq_true hble
      change q' + 1 ≤ 6125 at hle'; unfold kM; omega
    have hbit : (ev5 nt pm).testBit s' = true := by rw [← hnxt]; exact ev5_step_sound hnib hs hpm hobs ext
    have hland : Nat.land (ev5 nt pm) (Nat.xor (nat_lit 0xffffffffffffffffffffffffffffffff) (maskOf q')) = 0 := Nat.eq_of_beq_eq_true h
    have hb := congrArg (fun z => z.testBit s') hland
    simp only [testBit_land', Nat.zero_testBit, testBit_xor'] at hb
    have hall : (nat_lit 0xffffffffffffffffffffffffffffffff).testBit s' = true := by
      rw [show (nat_lit 0xffffffffffffffffffffffffffffffff) = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hs'
    rw [hbit, hall] at hb
    refine ⟨hlt, ?_⟩
    cases hm_bit : (maskOf q').testBit s' <;> rw [hm_bit] at hb <;> revert hb <;> decide

theorem even128_bit : ∀ s : Fin 128, s.val.testBit 0 = false → (nat_lit 0x55555555555555555555555555555555).testBit s.val = true := by decide +kernel
theorem odd128_bit : ∀ s : Fin 128, s.val.testBit 0 = true → (nat_lit 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa).testBit s.val = true := by decide +kernel

theorem cover_facts :
    maskOf 0 = all128 ∧ wRaw 0 = kw0 ∧ recOf kM = 0 ∧
    ∀ q, q < kM → recOf q ≠ 0 ∧ kwMin ≤ wRaw q ∧ wRaw q ≤ kw0 ∧ e00 q ≤ kM ∧ e01 q ≤ kM ∧ e11 q ≤ kM ∧
      chkEdge00 msTree (maskOf q) (e00 q) = true ∧
      chkEdge01 msTree (maskOf q) (e01 q) = true ∧
      chkEdge11 msTree (maskOf q) (e11 q) = true := by
  obtain ⟨hleft, hright⟩ := band_eq_true cover_ok
  obtain ⟨hm0, hmid⟩ := band_eq_true hleft
  obtain ⟨hw0, hrM⟩ := band_eq_true hmid
  obtain ⟨hact, hal⟩ := band_eq_true hright
  refine ⟨Nat.eq_of_beq_eq_true hm0, Nat.eq_of_beq_eq_true hw0, Nat.eq_of_beq_eq_true hrM, fun q hq => ?_⟩
  have hnz := allActive_spec kM q hq hact
  have hq_al := al0_true_of_ne coverNode7 (recOf q) (maskOf q) hnz (alT_spec coverNode7 rsTree msTree hal q)
  obtain ⟨hbnd, hedg⟩ := band_eq_true hq_al
  obtain ⟨hwmin, hb1⟩ := band_eq_true hbnd
  obtain ⟨he0, hb2⟩ := band_eq_true hb1
  obtain ⟨he1, hb3⟩ := band_eq_true hb2
  obtain ⟨he2, hwmax⟩ := band_eq_true hb3
  obtain ⟨hc0, hb4⟩ := band_eq_true hedg
  obtain ⟨hc1, hc2⟩ := band_eq_true hb4
  exact ⟨hnz, Nat.le_of_ble_eq_true hwmin, Nat.le_of_ble_eq_true hwmax,
    Nat.le_of_ble_eq_true he0, Nat.le_of_ble_eq_true he1, Nat.le_of_ble_eq_true he2, hc0, hc1, hc2⟩

noncomputable def dfaWords7 : Nat -> List Bool -> List (List Bool)
  | q, [] => if q < kM then [[]] else []
  | q, false :: cs => if q < kM then (dfaWords7 (e00 q) cs).map (false :: ·) ++ (dfaWords7 (e01 q) cs).map (true :: ·) else []
  | true_q, true :: cs => if true_q < kM then (dfaWords7 (e11 true_q) cs).map (true :: ·) else []

def segment (f : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | t, n + 1 => f t :: segment f (t + 1) n

theorem segment_length (f : Nat -> Bool) (t n : Nat) : (segment f t n).length = n := by
  induction n generalizing t with | zero => rfl | succ n ih => simp [segment, ih]

theorem strip7_or_words_mem_aux (x : Int -> Bool) : ∀ n t q, q < kM → (maskOf q).testBit (rStrip7 x t) = true →
    segment (fun i => evol x i 0 || evol x i 1) t n ∈ dfaWords7 q (segment (fun i => evol x i 0) t n)
  | 0, _, q, hq, _ => by simp [segment, dfaWords7, hq]
  | n + 1, t, q, hq, hm => by
    obtain ⟨_, _, _, hcov⟩ := cover_facts
    obtain ⟨_, _, _, _, _, _, hc0, hc1, hc2⟩ := hcov q hq
    obtain ⟨hn00, hrest⟩ := band_eq_true nib_fast_ok
    obtain ⟨hn01, hn11⟩ := band_eq_true hrest
    have hs_lt : rStrip7 x t < 128 := code7_lt _
    have hs0 : (rStrip7 x t).testBit 0 = evol x t 1 := code7_testBit _ 0 (by decide)
    have hs'_lt : rStrip7 x (t + 1) < 128 := code7_lt _
    simp only [segment]
    cases hc_val : evol x t 0
    · simp only [dfaWords7, hq, ↓reduceIte, Bool.false_or]
      cases h1_val : evol x t 1
      · have hm_ev : (Nat.land (maskOf q) (nat_lit 0x55555555555555555555555555555555)).testBit (rStrip7 x t) = true := by
          rw [testBit_land', hm, even128_bit ⟨_, hs_lt⟩ (by simpa [hs0] using h1_val)]; rfl
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc
        obtain ⟨hq', hm'⟩ := chkEdge_core hn00 hc0 hs_lt hs'_lt hm_ev (by rw [hs0, h1_val]; rfl) (evol x t 8) hsucc.symm
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e00 q) hq' hm', rfl⟩)
      · have hm_od : (Nat.land (maskOf q) (nat_lit 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)).testBit (rStrip7 x t) = true := by
          rw [testBit_land', hm, odd128_bit ⟨_, hs_lt⟩ (by simpa [hs0] using h1_val)]; rfl
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc
        obtain ⟨hq', hm'⟩ := chkEdge_core hn01 hc1 hs_lt hs'_lt hm_od (by rw [hs0, h1_val]; rfl) (evol x t 8) hsucc.symm
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e01 q) hq' hm', rfl⟩)
    · simp only [dfaWords7, hq, ↓reduceIte, Bool.true_or]
      have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc
      obtain ⟨hq', hm'⟩ := chkEdge_core hn11 hc2 hs_lt hs'_lt hm (by simp) (evol x t 8) hsucc.symm
      exact List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e11 q) hq' hm', rfl⟩

attribute [irreducible] coverNode7 chkEdge00 chkEdge01 chkEdge11 allActive

/-- **Seven-cell OR-word cover.** Every genuine Rule 30 evolution's `(c_0, c_0 || c_1)` trace belongs to `dfaWords7 0`. -/
theorem strip7_or_words_mem (x : Int -> Bool) (t n : Nat) :
    segment (fun i => evol x i 0 || evol x i 1) t n ∈ dfaWords7 0 (segment (fun i => evol x i 0) t n) := by
  obtain ⟨hm0, _, _, _⟩ := cover_facts
  apply strip7_or_words_mem_aux x n t 0 (by decide)
  rw [hm0, show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code7_lt _)

def digit (v k : Nat) : Nat := (v / 65536 ^ k) % 65536
theorem digit_zero (v : Nat) : digit v 0 = v % 65536 := by simp [digit]
theorem digit_succ (v k : Nat) : digit v (k + 1) = digit (v / 65536) k := by
  simp only [digit, Nat.pow_succ', Nat.div_div_eq_div_mul]
theorem digit_lt (v k : Nat) : digit v k < 65536 := Nat.mod_lt _ (by decide)

theorem digit_add : ∀ k a b, (∀ j, j ≤ k → digit a j + digit b j < 65536) →
    digit (a + b) k = digit a k + digit b k ∧ (a + b) / 65536 ^ (k + 1) = a / 65536 ^ (k + 1) + b / 65536 ^ (k + 1)
  | 0, a, b, h => by have h0 := h 0 (Nat.le_refl 0); simp only [digit, Nat.pow_zero, Nat.div_one] at h0 ⊢; omega
  | k + 1, a, b, h => by
    have h0 := h 0 (Nat.zero_le _); simp only [digit_zero] at h0
    have hdiv : (a + b) / 65536 = a / 65536 + b / 65536 := by omega
    have ih := digit_add k (a / 65536) (b / 65536) (fun j hj => by simpa [digit_succ] using h (j + 1) (by omega))
    rw [digit_succ, digit_succ, digit_succ, hdiv]
    refine ⟨ih.1, ?_⟩
    have hp : 65536 ^ (k + 1 + 1) = 65536 * 65536 ^ (k + 1) := Nat.pow_succ'
    rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv, ih.2]

theorem testBit_digit (v k r : Nat) (hr : r < 16) : (digit v k).testBit r = v.testBit (16 * k + r) := by
  unfold digit; rw [show 65536 = 2 ^ 16 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

theorem digit_mul_repN : ∀ n c k, c < 65536 → k < n → digit (c * repN n) k = c
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, c, 0, hc, _ => by
    unfold repN; rw [digit_zero, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm c 65536, Nat.mul_assoc]; omega
  | n + 1, c, k + 1, hc, hk => by
    unfold repN; rw [digit_succ, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm c 65536, Nat.mul_assoc]
    have hdiv : (c + 65536 * (c * repN n)) / 65536 = c * repN n := by omega
    rw [hdiv]; exact digit_mul_repN n c k hc (by omega)

theorem bitBounded_iff_div_zero (L x : Nat) : BitBounded (16 * L) x ↔ x / 65536 ^ L = 0 := by
  rw [show 65536 = 2 ^ 16 from rfl, ← Nat.pow_mul]
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_div_two_pow, Nat.zero_testBit]; exact h _ (by omega)
  · intro h j hj; have hb := congrArg (fun z => z.testBit (j - 16 * L)) h
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit, show j - 16 * L + 16 * L = j by omega] at hb; exact hb

theorem digit_lor_shift {L a b : Nat} (ha : BitBounded (16 * L) a) (k : Nat) :
    digit (Nat.lor a (Nat.shiftLeft b (16 * L))) k = if k < L then digit a k else digit b (k - L) := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 16
  · rw [testBit_digit _ _ _ hr, testBit_lor', testBit_shl']
    by_cases hk : k < L
    · have hlt : ¬ (16 * L ≤ 16 * k + r) := by omega
      simp [hk, testBit_digit _ _ _ hr, hlt]
    · have hge : 16 * L ≤ 16 * k + r := by omega
      rw [ha (16 * k + r) hge, Bool.false_or]
      simp [hk, testBit_digit _ _ _ hr, hge]; congr 1; omega
  · have hd16 : ∀ x, digit x k < 2 ^ 16 := fun x => digit_lt x k
    have hd16' : ∀ x, digit x (k - L) < 2 ^ 16 := fun x => digit_lt x (k - L)
    have h1 : digit (Nat.lor a (Nat.shiftLeft b (16 * L))) k < 2 ^ r :=
      Nat.lt_of_lt_of_le (hd16 _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ r))
    have h2 : (if k < L then digit a k else digit b (k - L)) < 2 ^ r := by
      split
      · exact Nat.lt_of_lt_of_le (hd16 _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ r))
      · exact Nat.lt_of_lt_of_le (hd16' _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ r))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem lt_16384_of_bits {u : Nat} (hu : u < 65536) (h14 : u.testBit 14 = false) (h15 : u.testBit 15 = false) : u < 16384 := by
  have d14 : (u / 2 ^ 14).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h14
  have d15 : (u / 2 ^ 15).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h15
  rw [Nat.testBit_zero] at d14 d15; simp at d14 d15; omega

theorem lt_32768_of_bit15 {u : Nat} (hu : u < 65536) (h15 : u.testBit 15 = false) : u < 32768 := by
  have d15 : (u / 2 ^ 15).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h15
  rw [Nat.testBit_zero] at d15; simp at d15; omega

theorem hi2L_digit_lt {x k : Nat} (hk : k < kLanes) (h : Nat.beq (Nat.land x hi2L) (nat_lit 0) = true) : digit x k < 16384 := by
  have hland : Nat.land x hi2L = 0 := Nat.eq_of_beq_eq_true h
  have hd_hi : digit hi2L k = 49152 := by rw [hi2L_eq]; exact digit_mul_repN kLanes 49152 k (by decide) hk
  apply lt_16384_of_bits (digit_lt _ _)
  · have hb := congrArg (fun z => z.testBit (16 * k + 14)) hland
    rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 14 (by decide), ← testBit_digit _ _ 14 (by decide), hd_hi] at hb
    have ht : (49152 : Nat).testBit 14 = true := by decide
    rw [ht, Bool.and_true] at hb; exact hb
  · have hb := congrArg (fun z => z.testBit (16 * k + 15)) hland
    rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 15 (by decide), ← testBit_digit _ _ 15 (by decide), hd_hi] at hb
    have ht : (49152 : Nat).testBit 15 = true := by decide
    rw [ht, Bool.and_true] at hb; exact hb

theorem ok14_digit_lt {tr : T61} (hok : ok14 rsTree tr = true) (hM : gT tr kM = 0) {q k : Nat} (hq : q ≤ kM) (hk : k < kLanes) :
    digit (gT tr q) k < 16384 := by
  by_cases hqe : q = kM
  · rw [hqe, hM]; simp [digit]
  · obtain ⟨_, _, _, hcov⟩ := cover_facts
    have hnz := (hcov q (by omega)).1
    have hal := alT_spec (fun _ vi => Nat.beq (Nat.land vi hi2L) (nat_lit 0)) rsTree tr hok q
    exact hi2L_digit_lt hk (al0_true_of_ne (fun _ vi => Nat.beq (Nat.land vi hi2L) (nat_lit 0)) (recOf q) (gT tr q) hnz hal)

noncomputable def dfaWeight : List Bool -> Nat -> Nat
  | [], q => wOf q
  | false :: cs, q => if q < kM then dfaWeight cs (e00 q) + dfaWeight cs (e01 q) else 0
  | true :: cs, q => if q < kM then dfaWeight cs (e11 q) else 0

theorem dfaWeight_ge {q : Nat} (hq : ¬ q < kM) : ∀ w, dfaWeight w q = 0
  | [] => by unfold dfaWeight; exact wOf_ge hq
  | false :: _ => by unfold dfaWeight; simp only [hq, ↓reduceIte]
  | true :: _ => by unfold dfaWeight; simp only [hq, ↓reduceIte]

theorem dfaWeight_le_pow : ∀ (c : List Bool) (q : Nat), dfaWeight c q ≤ kw0 * 2 ^ c.length
  | [], q => by
    by_cases hq : q < kM
    · simp only [dfaWeight, wOf_lt hq, List.length_nil, Nat.pow_zero, Nat.mul_one]
      exact (cover_facts.2.2.2 q hq).2.2.1
    · simp [dfaWeight, wOf_ge hq]
  | false :: cs, q => by
    by_cases hq : q < kM
    · have h0 := dfaWeight_le_pow cs (e00 q)
      have h1 := dfaWeight_le_pow cs (e01 q)
      simp only [dfaWeight, hq, ↓reduceIte, List.length_cons, Nat.pow_succ]
      unfold kw0 at h0 h1 ⊢; omega
    · simp [dfaWeight, hq]
  | true :: cs, q => by
    by_cases hq : q < kM
    · have h2 := dfaWeight_le_pow cs (e11 q)
      simp only [dfaWeight, hq, ↓reduceIte, List.length_cons, Nat.pow_succ]
      unfold kw0 at h2 ⊢; omega
    · simp [dfaWeight, hq]

def wordOf : Nat -> Nat -> List Bool
  | 0, _ => []
  | d + 1, k => (if k < 2 ^ d then false else true) :: wordOf d (if k < 2 ^ d then k else k - 2 ^ d)

theorem wordOf_length : ∀ d k, (wordOf d k).length = d
  | 0, _ => rfl
  | d + 1, k => by simp [wordOf, wordOf_length d]

def codeList : List Bool -> Nat
  | [] => 0
  | false :: xs => codeList xs
  | true :: xs => 2 ^ xs.length + codeList xs

theorem codeList_lt : ∀ xs : List Bool, codeList xs < 2 ^ xs.length
  | [] => by decide
  | false :: xs => by have := codeList_lt xs; unfold codeList; rw [List.length_cons, Nat.pow_succ]; omega
  | true :: xs => by have := codeList_lt xs; unfold codeList; rw [List.length_cons, Nat.pow_succ]; omega

theorem wordOf_codeList : ∀ xs : List Bool, wordOf xs.length (codeList xs) = xs
  | [] => rfl
  | false :: xs => by
    have hlt := codeList_lt xs; simp only [List.length_cons, codeList, wordOf, hlt, ↓reduceIte, wordOf_codeList xs]
  | true :: xs => by
    have hlt := codeList_lt xs; have hge : ¬ (2 ^ xs.length + codeList xs < 2 ^ xs.length) := by omega
    simp only [List.length_cons, codeList, wordOf, hge, ↓reduceIte, show 2 ^ xs.length + codeList xs - 2 ^ xs.length = codeList xs by omega, wordOf_codeList xs]

def VecInv (L : Nat) (f : Nat -> Nat -> Nat) (tr : T61) : Prop :=
  gT tr kM = 0 ∧
  (∀ q, q ≤ kM → BitBounded (16 * L) (gT tr q)) ∧
  (∀ q, q ≤ kM → ∀ k, k < L → digit (gT tr q) k = f k q)

theorem v0_inv : VecInv 1 (fun k q => dfaWeight (wordOf 0 k) q) trInit := by
  obtain ⟨_, _, hrM, hcov⟩ := cover_facts
  unfold trInit
  refine ⟨?_, ?_, ?_⟩
  · rw [gT_mpT]; change mp0 _ (recOf kM) = 0; rw [hrM]; rfl
  · intro q hq; rw [gT_mpT]
    by_cases hqe : q = kM
    · subst hqe; change BitBounded (16 * 1) (mp0 _ (recOf kM)); rw [hrM]; intro j _; exact Nat.zero_testBit j
    · have ⟨hnz, _, hwmax, _⟩ := hcov q (by omega)
      have hbeq : Nat.beq (recOf q) (nat_lit 0) = false := beq_n0_false_of_ne hnz
      change BitBounded (16 * 1) (Bool.rec (wRaw q) (nat_lit 0) (Nat.beq (recOf q) (nat_lit 0)))
      rw [hbeq]; dsimp only
      have hw_lt : wRaw q < 2 ^ 16 := Nat.lt_of_le_of_lt hwmax (by decide)
      exact fun j hj => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  · intro q hq k hk
    have hk0 : k = 0 := by omega
    subst hk0
    dsimp [wordOf, dfaWeight]; rw [gT_mpT]
    by_cases hqe : q = kM
    · subst hqe; change digit (mp0 _ (recOf kM)) 0 = wOf kM; rw [hrM, wOf_ge (Nat.lt_irrefl kM)]; simp [mp0, digit]
    · have hlt : q < kM := by omega
      have ⟨hnz, _, hwmax, _⟩ := hcov q hlt
      have hbeq : Nat.beq (recOf q) (nat_lit 0) = false := beq_n0_false_of_ne hnz
      change digit (Bool.rec (wRaw q) (nat_lit 0) (Nat.beq (recOf q) (nat_lit 0))) 0 = wOf q
      rw [hbeq]; dsimp only
      have hw_lt : wRaw q < 65536 := Nat.lt_of_le_of_lt hwmax (by decide)
      rw [digit_zero, Nat.mod_eq_of_lt hw_lt, wOf_lt hlt]

attribute [irreducible] trInit

theorem stepCore_inv {d : Nat} {tr : T61} (hinv : VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr)
    (hbound : ∀ u, u ≤ kM → ∀ j, j < 2 ^ d → digit (gT tr u) j < 32768) :
    VecInv (2 ^ (d + 1)) (fun k q => dfaWeight (wordOf (d + 1) k) q) (stepStr rsTree tr (16 * 2 ^ d)) := by
  obtain ⟨_, _, hrM, hcov⟩ := cover_facts
  obtain ⟨htrM, hbdd, hdig⟩ := hinv
  unfold stepStr
  refine ⟨?_, ?_, ?_⟩
  · rw [gT_mpT]; change mp0 _ (recOf kM) = 0; rw [hrM]; rfl
  · intro q hq; rw [gT_mpT]
    by_cases hqe : q = kM
    · subst hqe; change BitBounded _ (mp0 _ (recOf kM)); rw [hrM]; intro j _; exact Nat.zero_testBit j
    · have ⟨hnz, _, _, he0, he1, he2, _⟩ := hcov q (by omega)
      have hbeq : Nat.beq (recOf q) (nat_lit 0) = false := beq_n0_false_of_ne hnz
      let v00 := gT tr (e00 q); let v01 := gT tr (e01 q); let v11 := gT tr (e11 q)
      change BitBounded _ (Bool.rec (Nat.lor (Nat.add (gz tr (e00 q)) (gz tr (e01 q))) (Nat.shiftLeft v11 (16 * 2 ^ d))) (nat_lit 0) (Nat.beq (recOf q) (nat_lit 0)))
      rw [hbeq, gz_eq_gT htrM, gz_eq_gT htrM]; dsimp only
      have hsum_no : ∀ j, j ≤ 2 ^ d - 1 → digit v00 j + digit v01 j < 65536 := by
        intro j hj
        have hj' : j < 2 ^ d := by have := Nat.two_pow_pos d; omega
        have l0 := hbound (e00 q) he0 j hj'
        have l1 := hbound (e01 q) he1 j hj'
        dsimp only [v00, v01]; omega
      have hdiv0 : (v00 + v01) / 65536 ^ (2 ^ d) = 0 := by
        have hp := Nat.two_pow_pos d
        have hda := (digit_add (2 ^ d - 1) v00 v01 hsum_no).2
        rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hda
        rw [hda, (bitBounded_iff_div_zero _ _).mp (hbdd _ he0), (bitBounded_iff_div_zero _ _).mp (hbdd _ he1)]
      have hb_sum : BitBounded (16 * 2 ^ d) (Nat.add v00 v01) := (bitBounded_iff_div_zero _ _).mpr hdiv0
      rw [Nat.pow_succ, show 16 * (2 ^ d * 2) = 2 * (16 * 2 ^ d) by omega]
      exact lor_shift_bounded hb_sum (hbdd _ he2)
  · intro q hq k hk; rw [gT_mpT]
    by_cases hqe : q = kM
    · subst hqe; dsimp only; change digit (mp0 _ (recOf kM)) k = _; rw [hrM, dfaWeight_ge (Nat.lt_irrefl kM)]; simp [mp0, digit]
    · have hlt : q < kM := by omega
      have ⟨hnz, _, _, he0, he1, he2, _⟩ := hcov q hlt
      have hbeq : Nat.beq (recOf q) (nat_lit 0) = false := beq_n0_false_of_ne hnz
      let v00 := gT tr (e00 q); let v01 := gT tr (e01 q); let v11 := gT tr (e11 q)
      change digit (Bool.rec (Nat.lor (Nat.add (gz tr (e00 q)) (gz tr (e01 q))) (Nat.shiftLeft v11 (16 * 2 ^ d))) (nat_lit 0) (Nat.beq (recOf q) (nat_lit 0))) k = _
      rw [hbeq, gz_eq_gT htrM, gz_eq_gT htrM]; dsimp only
      have hsum_no : ∀ j, j < 2 ^ d → digit v00 j + digit v01 j < 65536 := by
        intro j hj
        have l0 := hbound (e00 q) he0 j hj
        have l1 := hbound (e01 q) he1 j hj
        dsimp only [v00, v01]; omega
      have hdiv0 : (v00 + v01) / 65536 ^ (2 ^ d) = 0 := by
        have hp := Nat.two_pow_pos d
        have hda := (digit_add (2 ^ d - 1) v00 v01 (fun j hj => hsum_no j (by omega))).2
        rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hda
        rw [hda, (bitBounded_iff_div_zero _ _).mp (hbdd _ he0), (bitBounded_iff_div_zero _ _).mp (hbdd _ he1)]
      have hb_sum : BitBounded (16 * 2 ^ d) (Nat.add v00 v01) := (bitBounded_iff_div_zero _ _).mpr hdiv0
      rw [digit_lor_shift hb_sum k]
      by_cases hkd : k < 2 ^ d
      · simp only [hkd, ↓reduceIte, wordOf, dfaWeight, hlt]
        rw [Nat.add_eq, (digit_add k v00 v01 (fun j hj => hsum_no j (by omega))).1, hdig _ he0 k hkd, hdig _ he1 k hkd]
      · have hk2 : k - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
        simp only [hkd, ↓reduceIte, wordOf, dfaWeight, hlt]; exact hdig _ he2 (k - 2 ^ d) hk2

theorem stepFast_inv {d : Nat} {tr : T61} (hd : d < 5) (hinv : VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr) :
    VecInv (2 ^ (d + 1)) (fun k q => dfaWeight (wordOf (d + 1) k) q) (stepStr rsTree tr (16 * 2 ^ d)) := by
  apply stepCore_inv hinv
  intro u hu j hj
  rw [hinv.2.2 u hu j hj]; dsimp only
  have hw := dfaWeight_le_pow (wordOf d j) u
  rw [wordOf_length] at hw
  have hpow : 2 ^ d ≤ 16 := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 4)) (by decide)
  have hmul : kw0 * 2 ^ d ≤ kw0 * 16 := Nat.mul_le_mul_left kw0 hpow
  unfold kw0 at hw hmul
  omega

theorem stepS_inv {d : Nat} {tr : T61} (hd : d < kBsuf) (hinv : VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr)
    (hok : ok14 rsTree tr = true) :
    VecInv (2 ^ (d + 1)) (fun k q => dfaWeight (wordOf (d + 1) k) q) (stepStr rsTree tr (16 * 2 ^ d)) := by
  apply stepCore_inv hinv
  intro u hu j hj
  have hdl : 2 ^ d ≤ kLanes :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) (by decide : 2 ^ kBsuf ≤ kLanes)
  have l0 := ok14_digit_lt (k := j) hok hinv.1 hu (Nat.lt_of_lt_of_le hj hdl)
  omega

theorem step0_spec {tr : T61} (hok : ok14 rsTree tr = true)
    (hinv : VecInv kLanes (fun k q => dfaWeight (wordOf kBsuf k) q) tr) :
    gT (step0 rsTree tr) kM = 0 ∧
    ∀ u, u ≤ kM → ∀ j, j < kLanes →
      digit (gT (step0 rsTree tr) u) j = dfaWeight (false :: wordOf kBsuf j) u ∧
      digit (gT (step0 rsTree tr) u) j < 32768 := by
  obtain ⟨_, _, hrM, hcov⟩ := cover_facts
  obtain ⟨htrM, _, hdig⟩ := hinv
  unfold step0
  refine ⟨?_, fun u hu j hj => ?_⟩
  · rw [gT_mpT]; change mp0 _ (recOf kM) = 0; rw [hrM]; rfl
  · rw [gT_mpT]
    by_cases hlt : u < kM
    · have ⟨hnz, _, _, he0, he1, _, _⟩ := hcov u hlt
      have hbeq : Nat.beq (recOf u) (nat_lit 0) = false := beq_n0_false_of_ne hnz
      change digit (Bool.rec (Nat.add (gz tr (e00 u)) (gz tr (e01 u))) (nat_lit 0) (Nat.beq (recOf u) (nat_lit 0))) j = _ ∧
             digit (Bool.rec (Nat.add (gz tr (e00 u)) (gz tr (e01 u))) (nat_lit 0) (Nat.beq (recOf u) (nat_lit 0))) j < 32768
      rw [hbeq, gz_eq_gT htrM, gz_eq_gT htrM]; dsimp only
      have hsum : ∀ i, i ≤ j → digit (gT tr (e00 u)) i + digit (gT tr (e01 u)) i < 65536 := by
        intro i hi
        have l0 := ok14_digit_lt (k := i) hok htrM he0 (by omega)
        have l1 := ok14_digit_lt (k := i) hok htrM he1 (by omega)
        omega
      have hd_eq : digit (Nat.add (gT tr (e00 u)) (gT tr (e01 u))) j = digit (gT tr (e00 u)) j + digit (gT tr (e01 u)) j := by
        rw [Nat.add_eq]; exact (digit_add j _ _ hsum).1
      have l0 := ok14_digit_lt (k := j) hok htrM he0 hj
      have l1 := ok14_digit_lt (k := j) hok htrM he1 hj
      have hsum_lt : digit (gT tr (e00 u)) j + digit (gT tr (e01 u)) j < 32768 := by omega
      rw [hd_eq]; simp only [dfaWeight, hlt, ↓reduceIte]
      refine ⟨?_, hsum_lt⟩
      rw [hdig _ he0 j hj, hdig _ he1 j hj]
    · have hue : u = kM := by omega
      subst hue
      change digit (mp0 _ (recOf kM)) j = _ ∧ digit (mp0 _ (recOf kM)) j < 32768
      rw [hrM, dfaWeight_ge (Nat.lt_irrefl kM)]; simp [mp0, digit]

theorem step1_spec {tr : T61} (hok : ok14 rsTree tr = true)
    (hinv : VecInv kLanes (fun k q => dfaWeight (wordOf kBsuf k) q) tr) :
    gT (step1 rsTree tr) kM = 0 ∧
    ∀ u, u ≤ kM → ∀ j, j < kLanes →
      digit (gT (step1 rsTree tr) u) j = dfaWeight (true :: wordOf kBsuf j) u ∧
      digit (gT (step1 rsTree tr) u) j < 16384 := by
  obtain ⟨_, _, hrM, hcov⟩ := cover_facts
  obtain ⟨htrM, _, hdig⟩ := hinv
  unfold step1
  refine ⟨?_, fun u hu j hj => ?_⟩
  · rw [gT_mpT]; change mp0 _ (recOf kM) = 0; rw [hrM]; rfl
  · rw [gT_mpT]
    by_cases hlt : u < kM
    · have ⟨hnz, _, _, _, _, he2, _⟩ := hcov u hlt
      have hbeq : Nat.beq (recOf u) (nat_lit 0) = false := beq_n0_false_of_ne hnz
      change digit (Bool.rec (gT tr (e11 u)) (nat_lit 0) (Nat.beq (recOf u) (nat_lit 0))) j = _ ∧
             digit (Bool.rec (gT tr (e11 u)) (nat_lit 0) (Nat.beq (recOf u) (nat_lit 0))) j < 16384
      rw [hbeq]; dsimp only
      have l2 := ok14_digit_lt (k := j) hok htrM he2 hj
      simp only [dfaWeight, hlt, ↓reduceIte]
      exact ⟨hdig _ he2 j hj, l2⟩
    · have hue : u = kM := by omega
      subst hue
      change digit (mp0 _ (recOf kM)) j = _ ∧ digit (mp0 _ (recOf kM)) j < 16384
      rw [hrM, dfaWeight_ge (Nat.lt_irrefl kM)]; simp [mp0, digit]

attribute [irreducible] ok14 stepStr step0 step1

def shFrom : Nat -> Nat -> List Nat
  | _, 0 => []
  | d, m + 1 => (16 * 2 ^ d) :: shFrom (d + 1) m

theorem shFast_eq : shFast = shFrom 0 5 := by decide +kernel
theorem shRem_eq : shRem = shFrom 5 5 := by decide +kernel

theorem runFast_inv : ∀ m d tr, d + m ≤ 5 → VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr →
    VecInv (2 ^ (d + m)) (fun k q => dfaWeight (wordOf (d + m) k) q) (runFast rsTree (shFrom d m) tr)
  | 0, _, tr, _, hinv => by simpa [shFrom, runFast] using hinv
  | m + 1, d, tr, hdm, hinv => by
    change VecInv _ _ (runFast rsTree (shFrom (d + 1) m) (stepStr rsTree tr (16 * 2 ^ d)))
    have hrec := runFast_inv m (d + 1) _ (by omega) (stepFast_inv (by omega) hinv)
    simpa [show d + 1 + m = d + (m + 1) by omega] using hrec

attribute [irreducible] runFast

theorem runSuf_inv : ∀ m d tr, d + m ≤ kBsuf → VecInv (2 ^ d) (fun k q => dfaWeight (wordOf d k) q) tr →
    (runSuf rsTree (shFrom d m) tr).1 = true →
    ok14 rsTree (runSuf rsTree (shFrom d m) tr).2 = true ∧
    VecInv (2 ^ (d + m)) (fun k q => dfaWeight (wordOf (d + m) k) q) (runSuf rsTree (shFrom d m) tr).2 := by
  intro m; induction m with
  | zero => intro d tr _ hinv hrun; exact ⟨by simpa [shFrom, runSuf] using hrun, by simpa [shFrom, runSuf] using hinv⟩
  | succ m ih =>
    intro d tr hdm hinv hrun
    change ((Bool.rec (false, zT) (runSuf rsTree (shFrom (d + 1) m) (stepStr rsTree tr (16 * 2 ^ d))) (ok14 rsTree tr)) : Bool × T61).1 = true at hrun
    cases hok : ok14 rsTree tr <;> rw [hok] at hrun <;> dsimp only at hrun
    · contradiction
    · have hinv' := stepS_inv (by omega) hinv hok
      obtain ⟨hok_f, hrec⟩ := ih (d + 1) _ (by omega) hinv' hrun
      refine ⟨?_, ?_⟩
      · change ok14 rsTree ((Bool.rec (false, zT) (runSuf rsTree (shFrom (d + 1) m) (stepStr rsTree tr (16 * 2 ^ d))) (ok14 rsTree tr)) : Bool × T61).2 = true
        rw [hok]; exact hok_f
      · change VecInv _ _ ((Bool.rec (false, zT) (runSuf rsTree (shFrom (d + 1) m) (stepStr rsTree tr (16 * 2 ^ d))) (ok14 rsTree tr)) : Bool × T61).2
        rw [hok]; dsimp only; simpa [show d + 1 + m = d + (m + 1) by omega] using hrec

attribute [irreducible] runSuf

theorem runSuf_shList (hrun : (runSuf rsTree shRem (runFast rsTree shFast trInit)).1 = true) :
    ok14 rsTree (runSuf rsTree shRem (runFast rsTree shFast trInit)).2 = true ∧
    VecInv kLanes (fun k q => dfaWeight (wordOf kBsuf k) q) (runSuf rsTree shRem (runFast rsTree shFast trInit)).2 := by
  rw [shFast_eq, shRem_eq] at hrun ⊢
  have hfast := runFast_inv 5 0 trInit (by decide) v0_inv
  rw [Nat.zero_add] at hfast
  obtain ⟨hok, hinv⟩ := runSuf_inv 5 5 (runFast rsTree (shFrom 0 5) trInit) (by decide) hfast hrun
  have h55 : 5 + 5 = kBsuf := by decide
  rw [h55, show 2 ^ kBsuf = kLanes by decide] at hinv
  exact ⟨hok, hinv⟩

theorem msb_check_bound {base x k pad : Nat} (hk : k < kLanes)
    (hbase : ∀ j, j ≤ k → digit base j = pad) (hpad : pad ≤ 32767)
    (hx : ∀ j, j ≤ k → digit x j < 16384)
    (hbe : Nat.beq (Nat.land (Nat.add base (Nat.shiftLeft x (nat_lit 1))) msbL) (nat_lit 0) = true) :
    pad + 2 * digit x k < 32768 := by
  have hsh2 : Nat.shiftLeft x (nat_lit 1) = Nat.add x x := by
    change x <<< 1 = x + x; rw [Nat.shiftLeft_eq]; omega
  rw [hsh2] at hbe
  have hland : Nat.land (Nat.add base (Nat.add x x)) msbL = 0 := Nat.eq_of_beq_eq_true hbe
  have hxx : ∀ j, j ≤ k → digit (Nat.add x x) j = 2 * digit x j := by
    intro j hj
    rw [Nat.add_eq, (digit_add j x x (fun i hi => by have := hx i (by omega); omega)).1, Nat.two_mul]
  have hsum : ∀ j, j ≤ k → digit base j + digit (Nat.add x x) j < 65536 := by
    intro j hj; rw [hbase j hj, hxx j hj]; have := hx j hj; omega
  have htot : digit (Nat.add base (Nat.add x x)) k = pad + 2 * digit x k := by
    rw [Nat.add_eq, (digit_add k _ _ hsum).1, hbase k (Nat.le_refl k), hxx k (Nat.le_refl k)]
  have hd_msb : digit msbL k = 32768 := by rw [msbL_eq]; exact digit_mul_repN kLanes 32768 k (by decide) hk
  have hb15 := congrArg (fun z => z.testBit (16 * k + 15)) hland
  rw [testBit_land', Nat.zero_testBit, ← testBit_digit _ _ 15 (by decide), ← testBit_digit _ _ 15 (by decide), hd_msb] at hb15
  have ht : (32768 : Nat).testBit 15 = true := by decide
  rw [ht, Bool.and_true] at hb15
  have hlt := lt_32768_of_bit15 (digit_lt _ _) hb15
  rwa [htot] at hlt

theorem chkV4_spec {tr : T61}
    (hok : ok14 rsTree tr = true)
    (hok0 : ok14 rsTree (step0 rsTree tr) = true)
    (hinv : VecInv kLanes (fun k q => dfaWeight (wordOf kBsuf k) q) tr)
    (hal : alT (chkV4Node (step0 rsTree tr) (step1 rsTree tr)) rsTree rsTree = true) :
    ∀ q, q < kM → ∀ k, k < kLanes → ∀ b0 b1 : Bool,
      kQ * dfaWeight (b0 :: b1 :: wordOf kBsuf k) q ≤ kP * wOf q := by
  obtain ⟨_, _, _, hcov⟩ := cover_facts
  obtain ⟨h0M, hs0⟩ := step0_spec hok hinv
  obtain ⟨h1M, hs1⟩ := step1_spec hok hinv
  let tr0 := step0 rsTree tr
  let tr1 := step1 rsTree tr
  intro q hlt k hk b0 b1
  have ⟨hnz, _, hwmax, he0, he1, he2, _⟩ := hcov q hlt
  have hnode := al0_true_of_ne (chkV4Node tr0 tr1) (recOf q) (recOf q) hnz (alT_spec (chkV4Node tr0 tr1) rsTree rsTree hal q)
  obtain ⟨hv00_hi, hr1⟩ := band_eq_true hnode
  obtain ⟨hv01_hi, hr3⟩ := band_eq_true hr1
  obtain ⟨hb00, hr4⟩ := band_eq_true hr3
  obtain ⟨hb01, hr5⟩ := band_eq_true hr4
  obtain ⟨hb10, hb11⟩ := band_eq_true hr5
  let v00 := Nat.add (gz tr0 (e00 q)) (gz tr0 (e01 q))
  let v01 := Nat.add (gz tr1 (e00 q)) (gz tr1 (e01 q))
  let v10 := gT tr0 (e11 q)
  let v11 := gT tr1 (e11 q)
  let pad := 32767 - 19 * wRaw q
  let base := Nat.mul (Nat.sub (nat_lit 32767) (Nat.mul (nat_lit 19) (wRaw q))) repL
  have hpad_le : 19 * wRaw q ≤ 32767 := Nat.le_trans (Nat.mul_le_mul_left 19 hwmax) (by decide)
  have hbase_d : ∀ j, j ≤ k → digit base j = pad := by
    intro j hj; dsimp only [base, pad]
    rw [Nat.mul_eq, Nat.sub_eq, Nat.mul_eq, repL_eq]
    exact digit_mul_repN kLanes (32767 - 19 * wRaw q) j (by omega) (by omega)
  rw [wOf_lt hlt]
  cases b0 <;> cases b1
  · have hv00_eq : v00 = gT tr0 (e00 q) + gT tr0 (e01 q) := by
      dsimp only [v00]; rw [gz_eq_gT h0M, gz_eq_gT h0M, Nat.add_eq]
    have hsum : ∀ j, j ≤ k → digit (gT tr0 (e00 q)) j + digit (gT tr0 (e01 q)) j < 65536 := by
      intro j hj; have la := (hs0 _ he0 j (by omega)).2; have lb := (hs0 _ he1 j (by omega)).2; dsimp only [tr0]; omega
    have heq : digit v00 k = dfaWeight (false :: false :: wordOf kBsuf k) q := by
      rw [hv00_eq, (digit_add k _ _ hsum).1, (hs0 _ he0 k hk).1, (hs0 _ he1 k hk).1]
      simp only [dfaWeight, hlt, ↓reduceIte]
    have hlt14 : ∀ j, j ≤ k → digit v00 j < 16384 := fun j hj => hi2L_digit_lt (by omega) hv00_hi
    have hmb := msb_check_bound hk hbase_d (by omega) hlt14 hb00
    rw [heq] at hmb; dsimp only [pad, kP, kQ] at hpad_le hmb ⊢; omega
  · have hv01_eq : v01 = gT tr1 (e00 q) + gT tr1 (e01 q) := by
      dsimp only [v01]; rw [gz_eq_gT h1M, gz_eq_gT h1M, Nat.add_eq]
    have hsum : ∀ j, j ≤ k → digit (gT tr1 (e00 q)) j + digit (gT tr1 (e01 q)) j < 65536 := by
      intro j hj; have la := (hs1 _ he0 j (by omega)).2; have lb := (hs1 _ he1 j (by omega)).2; dsimp only [tr1]; omega
    have heq : digit v01 k = dfaWeight (false :: true :: wordOf kBsuf k) q := by
      rw [hv01_eq, (digit_add k _ _ hsum).1, (hs1 _ he0 k hk).1, (hs1 _ he1 k hk).1]
      simp only [dfaWeight, hlt, ↓reduceIte]
    have hlt14 : ∀ j, j ≤ k → digit v01 j < 16384 := fun j hj => hi2L_digit_lt (by omega) hv01_hi
    have hmb := msb_check_bound hk hbase_d (by omega) hlt14 hb01
    rw [heq] at hmb; dsimp only [pad, kP, kQ] at hpad_le hmb ⊢; omega
  · have heq : digit v10 k = dfaWeight (true :: false :: wordOf kBsuf k) q := by
      simp only [dfaWeight, hlt, ↓reduceIte]; exact (hs0 _ he2 k hk).1
    have hlt14 : ∀ j, j ≤ k → digit v10 j < 16384 := fun j hj => ok14_digit_lt (k := j) hok0 h0M he2 (by omega)
    have hmb := msb_check_bound hk hbase_d (by omega) hlt14 hb10
    rw [heq] at hmb; dsimp only [pad, kP, kQ] at hpad_le hmb ⊢; omega
  · have heq : digit v11 k = dfaWeight (true :: true :: wordOf kBsuf k) q := by
      simp only [dfaWeight, hlt, ↓reduceIte]; exact (hs1 _ he2 k hk).1
    have hlt14 : ∀ j, j ≤ k → digit v11 j < 16384 := fun j hj => (hs1 _ he2 j (by omega)).2
    have hmb := msb_check_bound hk hbase_d (by omega) hlt14 hb11
    rw [heq] at hmb; dsimp only [pad, kP, kQ] at hpad_le hmb ⊢; omega

attribute [irreducible] chkV4Node

theorem block_bound_one (c : List Bool) (hc : c.length = kBtot) (q : Nat) : kQ * dfaWeight c q ≤ kP * wOf q := by
  by_cases hlt : q < kM
  · rcases c with _ | ⟨b0, _ | ⟨b1, cs⟩⟩
    · cases hc
    · simp [kBtot] at hc
    · have hcs : cs.length = kBsuf := by simp only [List.length_cons] at hc; unfold kBtot at hc; unfold kBsuf; omega
      have hk : codeList cs < kLanes := by
        have := codeList_lt cs
        rw [hcs, show 2 ^ kBsuf = kLanes by decide] at this; exact this
      have hword : wordOf kBsuf (codeList cs) = cs := by rw [← hcs]; exact wordOf_codeList cs
      obtain ⟨hp1, hrest⟩ := band_eq_true strip_cert_ok
      obtain ⟨hok0, hal⟩ := band_eq_true hrest
      obtain ⟨hok, hinv⟩ := runSuf_shList hp1
      have hspec := chkV4_spec hok hok0 hinv hal q hlt (codeList cs) hk b0 b1
      rwa [hword] at hspec
  · rw [dfaWeight_ge hlt, wOf_ge hlt]; omega

theorem dfaWeight_append_le : ∀ (u v : List Bool) {a b : Nat}, (∀ q, a * dfaWeight v q ≤ b * wOf q) →
    ∀ q, a * dfaWeight (u ++ v) q ≤ b * dfaWeight u q
  | [], v, _, _, hv, q => hv q
  | false :: us, v, a, b, hv, q => by
    by_cases hq : q < kM
    · simp only [List.cons_append, dfaWeight, hq, ↓reduceIte, Nat.mul_add]
      exact Nat.add_le_add (dfaWeight_append_le us v hv (e00 q)) (dfaWeight_append_le us v hv (e01 q))
    · simp [dfaWeight, hq]
  | true :: us, v, a, b, hv, q => by
    by_cases hq : q < kM
    · simp only [List.cons_append, dfaWeight, hq, ↓reduceIte]; exact dfaWeight_append_le us v hv (e11 q)
    · simp [dfaWeight, hq]

theorem dfaWeight_blocks : ∀ m (c : List Bool), c.length = kBtot * m → ∀ q, kQ ^ m * dfaWeight c q ≤ kP ^ m * wOf q
  | 0, c, hc, q => by have : c = [] := List.eq_nil_of_length_eq_zero (by simpa using hc); subst this; simp [dfaWeight]
  | m + 1, c, hc, q => by
    let pre := c.take (kBtot * m); let last := c.drop (kBtot * m)
    have hpre : pre.length = kBtot * m := by simp only [pre, List.length_take, hc, Nat.mul_succ]; omega
    have hlast : last.length = kBtot := by simp only [last, List.length_drop, hc, Nat.mul_succ]; omega
    have hcat : c = pre ++ last := (List.take_append_drop _ _).symm
    rw [hcat, Nat.pow_succ, Nat.pow_succ]
    calc (kQ ^ m * kQ) * dfaWeight (pre ++ last) q
      _ = kQ ^ m * (kQ * dfaWeight (pre ++ last) q) := by rw [Nat.mul_assoc]
      _ ≤ kQ ^ m * (kP * dfaWeight pre q) := Nat.mul_le_mul_left _ (dfaWeight_append_le pre last (block_bound_one last hlast) q)
      _ = kP * (kQ ^ m * dfaWeight pre q) := by rw [← Nat.mul_assoc, Nat.mul_comm (kQ ^ m) kP, Nat.mul_assoc]
      _ ≤ kP * (kP ^ m * wOf q) := Nat.mul_le_mul_left _ (dfaWeight_blocks m pre hpre q)
      _ = (kP ^ m * kP) * wOf q := by rw [← Nat.mul_assoc, Nat.mul_comm kP (kP ^ m)]

theorem dfaWords7_length_le_weight : ∀ (c : List Bool) (q : Nat), kwMin * (dfaWords7 q c).length ≤ dfaWeight c q
  | [], q => by
    by_cases hq : q < kM
    · obtain ⟨_, _, _, hcov⟩ := cover_facts
      have hw := (hcov q hq).2.1
      unfold dfaWords7 dfaWeight; simp only [hq, ↓reduceIte, List.length_singleton, Nat.mul_one, wOf_lt hq]
      exact hw
    · unfold dfaWords7 dfaWeight; simp only [hq, ↓reduceIte, List.length_nil, Nat.mul_zero, wOf_ge hq, Nat.le_refl]
  | false :: cs, q => by
    by_cases hq : q < kM
    · simp only [dfaWords7, dfaWeight, hq, ↓reduceIte, List.length_append, List.length_map, Nat.mul_add]
      exact Nat.add_le_add (dfaWords7_length_le_weight cs (e00 q)) (dfaWords7_length_le_weight cs (e01 q))
    · simp [dfaWords7, dfaWeight, hq]
  | true :: cs, q => by
    by_cases hq : q < kM
    · simp only [dfaWords7, dfaWeight, hq, ↓reduceIte, List.length_map]; exact dfaWords7_length_le_weight cs (e11 q)
    · simp [dfaWords7, dfaWeight, hq]

/-- **Seven-cell 12-step worst-case OR-word growth bound.** -/
theorem strip7_or_word_count (m : Nat) (c : List Bool) (hc : c.length = 12 * m) :
    161 * 2 ^ m * (dfaWords7 0 c).length ≤ 1437 * 19 ^ m := by
  obtain ⟨_, hw0, _, _⟩ := cover_facts
  have h1 := dfaWords7_length_le_weight c 0
  have h2 := dfaWeight_blocks m c hc 0
  have h3 := Nat.mul_le_mul_left (kQ ^ m) h1
  have hw0' : wOf 0 = kw0 := by rw [wOf_lt (by decide : 0 < kM)]; exact hw0
  rw [hw0'] at h2
  have h4 : (kwMin * kQ ^ m) * (dfaWords7 0 c).length ≤ kP ^ m * kw0 := calc
    (kwMin * kQ ^ m) * (dfaWords7 0 c).length
      = kQ ^ m * (kwMin * (dfaWords7 0 c).length) := by rw [Nat.mul_comm kwMin, Nat.mul_assoc]
    _ ≤ kQ ^ m * dfaWeight c 0 := h3
    _ ≤ kP ^ m * kw0 := h2
  dsimp only [kwMin, kw0, kQ, kP] at h4
  calc 161 * 2 ^ m * (dfaWords7 0 c).length
      ≤ 19 ^ m * 1437 := h4
    _ = 1437 * 19 ^ m := Nat.mul_comm _ _

theorem seg_eq (f : Nat → Bool) : ∀ t n,
    Rule30Certificates.HorizontalDiversity.segment f t n = segment f t n
  | _, 0 => rfl
  | t, n + 1 => by simp only [Rule30Certificates.HorizontalDiversity.segment, segment, seg_eq f (t + 1) n]

theorem seven_covers : Rule30HorizontalDiversity.Covers (dfaWords7 0) := by
  intro x t n; rw [seg_eq, seg_eq]; exact strip7_or_words_mem x t n

theorem dfaWords7_len_pow : ∀ (c : List Bool) (q : Nat), (dfaWords7 q c).length ≤ 2 ^ c.length
  | [], q => by by_cases hq : q < kM <;> simp [dfaWords7, hq]
  | false :: cs, q => by
    have h1 := dfaWords7_len_pow cs (e00 q); have h2 := dfaWords7_len_pow cs (e01 q)
    by_cases hq : q < kM
    · simp only [dfaWords7, hq, ↓reduceIte, List.length_append, List.length_map, List.length_cons, Nat.pow_succ]; omega
    · simp [dfaWords7, hq]
  | true :: cs, q => by
    have h1 := dfaWords7_len_pow cs (e11 q)
    by_cases hq : q < kM
    · simp only [dfaWords7, hq, ↓reduceIte, List.length_map, List.length_cons, Nat.pow_succ]; omega
    · simp [dfaWords7, hq]

def sevenBudget (n : Nat) : Nat :=
  if n % 12 = 0 then 1437 * 19 ^ (n / 12) / (161 * 2 ^ (n / 12)) else 2 ^ n

theorem seven_bound (c : List Bool) : (dfaWords7 0 c).length ≤ sevenBudget c.length := by
  by_cases h : c.length % 12 = 0
  · simp only [sevenBudget, h, ↓reduceIte]
    have hc : c.length = 12 * (c.length / 12) := by omega
    have h' := strip7_or_word_count (c.length / 12) c hc
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mpr
    rwa [Nat.mul_comm]
  · simp only [sevenBudget, h, ↓reduceIte]; exact dfaWords7_len_pow c 0

/-- **Seven-cell horizontal vocabulary bound under eventual center periodicity.** -/
theorem seven_cell_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (m : Nat) :
    161 * 2 ^ m * H (12 * m) ≤ 161 * 2 ^ m * T + P * (1437 * 19 ^ m) := by
  have h := horizontal_count_of_channel (dfaWords7 0) (budget := sevenBudget) seven_bound seven_covers hp per (12 * m)
  have hb : sevenBudget (12 * m) = 1437 * 19 ^ m / (161 * 2 ^ m) := by
    simp [sevenBudget, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by decide : 0 < 12)]
  rw [hb] at h
  calc 161 * 2 ^ m * H (12 * m)
      ≤ 161 * 2 ^ m * (T + P * (1437 * 19 ^ m / (161 * 2 ^ m))) := Nat.mul_le_mul_left _ h
    _ = 161 * 2 ^ m * T + P * ((1437 * 19 ^ m / (161 * 2 ^ m)) * (161 * 2 ^ m)) := by
        rw [Nat.mul_add]; ac_rfl
    _ ≤ 161 * 2 ^ m * T + P * (1437 * 19 ^ m) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _

private theorem row_take {w w' : Nat} (h : w ≤ w') (t : Nat) : (row w' t).take (w + 1) = row w t := by
  unfold row; rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]

private theorem H_mono {w w' : Nat} (h : w ≤ w') : H w ≤ H w' := by
  have hc : ∀ t, row w t ∈ (language w').map (List.take (w + 1)) := fun t =>
    List.mem_map.mpr ⟨row w' t, mem_language.mpr ⟨t, rfl⟩, row_take h t⟩
  simpa [H] using count_le_cover hc

private theorem pow_le_of_pow_le {x y N : Nat} (hN : 0 < N) (h : x ^ N ≤ y ^ N) : x ≤ y :=
  Nat.le_of_not_lt fun hlt => Nat.not_lt_of_ge h (Nat.pow_lt_pow_left hlt (by omega))

private theorem vocab_at_density {s N a b : Nat} (c : Census s N) (hN : 0 < N)
    (hm : a * (s * N) ≤ b * pairSum c.pairs s) : (4 ^ a) ^ s ≤ (H s) ^ b := by
  apply pow_le_of_pow_le hN
  calc ((4 ^ a) ^ s) ^ N = 4 ^ (a * (s * N)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 4 ^ (b * pairSum c.pairs s) := Nat.pow_le_pow_right (by decide) hm
    _ = (4 ^ pairSum c.pairs s) ^ b := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ ((H s) ^ N) ^ b := Nat.pow_le_pow_left (vocabulary_budget c) b
    _ = ((H s) ^ b) ^ N := Nat.pow_right_comm _ N b

private theorem growth_gap (u v A : Nat) (hu : 0 < u) (hv : u < v) :
    ∃ L : Nat, ∀ s ≥ L, A * u ^ s < v ^ s := by
  have linear (s : Nat) : (s + u) * u ^ s ≤ u * v ^ s := by
    induction s with
    | zero => simp
    | succ k ih =>
      have step : (k + 1 + u) * u ≤ (u + 1) * (k + u) := calc
        _ = (k + u) * u + u := by rw [show k + 1 + u = (k + u) + 1 by omega, Nat.add_mul, Nat.one_mul]
        _ ≤ (k + u) * u + (k + u) := Nat.add_le_add_left (by omega) _
        _ = _ := by rw [Nat.add_mul u 1 (k + u), Nat.one_mul, Nat.mul_comm u (k + u)]
      calc (k + 1 + u) * u ^ (k + 1)
          = ((k + 1 + u) * u) * u ^ k := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ ((u + 1) * (k + u)) * u ^ k := Nat.mul_le_mul_right _ step
        _ = (u + 1) * ((k + u) * u ^ k) := Nat.mul_assoc ..
        _ ≤ v * (u * v ^ k) := Nat.mul_le_mul (by omega) ih
        _ = u * v ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨u * A + 1, fun s hs => Nat.lt_of_not_ge fun low => ?_⟩
  have h := Nat.le_trans (linear s) (Nat.mul_le_mul_left u low)
  rw [← Nat.mul_assoc] at h
  exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hu))

private theorem four_pow_twelve (a : Nat) : (4 ^ a) ^ 12 = 2 ^ (24 * a) := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul]; congr 1; omega

/-- **Seven-cell terminal hearing theorem.** Any `PairDensity a b` satisfying `19 ^ b < 2 ^ (24 * a + b)` implies `Problem1`. -/
theorem problem1_of_seven_cell_pairs {a b : Nat} (gap : 19 ^ b < 2 ^ (24 * a + b))
    (ab : PairDensity a b) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, per⟩
  obtain ⟨L, hL⟩ := growth_gap (19 ^ b) (2 ^ (24 * a + b)) (2 ^ (24 * a) * (161 * T + 1437 * P) ^ b)
    (Nat.pow_pos (by decide)) gap
  obtain ⟨s, hs, N, hN, c, hm⟩ := ab (12 * L)
  have hv := vocab_at_density c hN hm
  have hcap := seven_cell_count hP per (s / 12 + 1)
  generalize hk : s / 12 = k at hcap
  have hks : 12 * k ≤ s := by omega
  have hkL : L ≤ k + 1 := by omega
  have hsm : s ≤ 12 * (k + 1) := by omega
  have hpow : 2 ^ (k + 1) ≤ 19 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
  have h1 : H (12 * (k + 1)) * 2 ^ (k + 1) ≤ (161 * T + 1437 * P) * 19 ^ (k + 1) := calc
    _ = 2 ^ (k + 1) * H (12 * (k + 1)) := Nat.mul_comm _ _
    _ ≤ 161 * (2 ^ (k + 1) * H (12 * (k + 1))) := Nat.le_mul_of_pos_left _ (by decide)
    _ = 161 * 2 ^ (k + 1) * H (12 * (k + 1)) := (Nat.mul_assoc ..).symm
    _ ≤ 161 * 2 ^ (k + 1) * T + P * (1437 * 19 ^ (k + 1)) := hcap
    _ ≤ 161 * 19 ^ (k + 1) * T + P * (1437 * 19 ^ (k + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) _
    _ = (161 * T + 1437 * P) * 19 ^ (k + 1) := by rw [Nat.add_mul]; ac_rfl
  have h2 : (H (12 * (k + 1))) ^ b * (2 ^ b) ^ (k + 1) ≤ (161 * T + 1437 * P) ^ b * (19 ^ b) ^ (k + 1) := by
    have := Nat.pow_le_pow_left h1 b
    rwa [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm 2, Nat.pow_right_comm 19] at this
  have h3 : (4 ^ a) ^ (12 * k) ≤ (H (12 * (k + 1))) ^ b :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hks)
      (Nat.le_trans hv (Nat.pow_le_pow_left (H_mono hsm) b))
  have e : (2 ^ (24 * a + b)) ^ (k + 1) = 2 ^ (24 * a) * ((4 ^ a) ^ (12 * k) * (2 ^ b) ^ (k + 1)) := by
    rw [Nat.pow_mul (4 ^ a) 12 k, four_pow_twelve, Nat.pow_add 2 (24 * a) b,
      Nat.mul_pow (2 ^ (24 * a)) (2 ^ b) (k + 1), Nat.pow_succ (2 ^ (24 * a)) k]
    ac_rfl
  have h4 : (2 ^ (24 * a + b)) ^ (k + 1) ≤ 2 ^ (24 * a) * (161 * T + 1437 * P) ^ b * (19 ^ b) ^ (k + 1) := by
    rw [e, Nat.mul_assoc (2 ^ (24 * a))]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ h3) h2)
  exact Nat.not_lt_of_ge h4 (hL (k + 1) hkL)

/-- **`PairDensity 3 22` implies `Problem1` (`3/22 ≈ 0.13636 < 14/99 ≈ 0.14141`).** -/
theorem three_in_twenty_two (h : PairDensity 3 22) : Rule30Prize.Problem1 :=
  problem1_of_seven_cell_pairs (by decide +kernel) h

def wMin2 : Nat := 32752
def w0_2 : Nat := 647387
def eigP : Nat := 61
def eigQ : Nat := 27

noncomputable def eigRaw (q : Nat) : Nat := Nat.shiftRight (gz rsTree q) (nat_lit 60)

noncomputable def eigWf (q : Nat) : Nat := if q < kM then eigRaw q else 0

noncomputable def chkEigNode (r _ : Nat) : Bool :=
  let wq := Nat.shiftRight r (nat_lit 60)
  let s := Nat.add (Nat.add (eigRaw (Nat.land r (nat_lit 32767))) (eigRaw (Nat.land (Nat.shiftRight r (nat_lit 15)) (nat_lit 32767))))
    (eigRaw (Nat.land (Nat.shiftRight r (nat_lit 30)) (nat_lit 32767)))
  band (Nat.ble (nat_lit 32752) wq) (Nat.ble (Nat.mul (nat_lit 27) s) (Nat.mul (nat_lit 61) wq))

theorem eig_cert_ok :
    band (Nat.beq (eigRaw (nat_lit 0)) (nat_lit 647387))
      (alT chkEigNode rsTree rsTree) = true := by
  decide +kernel

theorem eig_facts :
    eigWf 0 = w0_2 ∧
    ∀ q, q < kM → wMin2 ≤ eigWf q ∧
      eigQ * (eigWf (e00 q) + eigWf (e01 q) + eigWf (e11 q)) ≤ eigP * eigWf q := by
  obtain ⟨_, _, hrM, hcov⟩ := cover_facts
  obtain ⟨h0, hall⟩ := band_eq_true eig_cert_ok
  have hM_eq : eigRaw kM = 0 := by
    unfold eigRaw; rw [gz_eq_gT hrM]; change Nat.shiftRight (recOf kM) 60 = 0; rw [hrM]; rfl
  have heig_le : ∀ u, u ≤ kM → eigWf u = eigRaw u := by
    intro u hu
    unfold eigWf
    by_cases hlt : u < kM
    · simp only [hlt, ↓reduceIte]
    · have hue : u = kM := by omega
      subst hue; simp only [Nat.lt_irrefl, ↓reduceIte, hM_eq]
  refine ⟨?_, fun q hq => ?_⟩
  · unfold eigWf; simp only [(by decide : 0 < kM), ↓reduceIte]; exact Nat.eq_of_beq_eq_true h0
  · have ⟨hnz, _, _, he0, he1, he2, _⟩ := hcov q hq
    have hc := al0_true_of_ne chkEigNode (recOf q) (recOf q) hnz (alT_spec chkEigNode rsTree rsTree hall q)
    obtain ⟨hmin, hstep⟩ := band_eq_true hc
    have hraw_q : Nat.shiftRight (recOf q) (nat_lit 60) = eigRaw q := by
      unfold eigRaw recOf; rw [gz_eq_gT hrM]
    change Nat.ble wMin2 (Nat.shiftRight (recOf q) (nat_lit 60)) = true at hmin
    change Nat.ble (eigQ * (eigRaw (e00 q) + eigRaw (e01 q) + eigRaw (e11 q))) (eigP * Nat.shiftRight (recOf q) (nat_lit 60)) = true at hstep
    rw [hraw_q] at hmin hstep
    rw [heig_le q (by omega), heig_le (e00 q) he0, heig_le (e01 q) he1, heig_le (e11 q) he2]
    exact ⟨Nat.le_of_ble_eq_true hmin, Nat.le_of_ble_eq_true hstep⟩

attribute [irreducible] eigRaw chkEigNode

noncomputable def dfaPairList7 : Nat → Nat → List (List Bool × List Bool)
  | q, 0 => if q < kM then [([], [])] else []
  | q, m + 1 =>
    if q < kM then
      ((dfaPairList7 (e00 q) m).map (fun p => (false :: p.1, false :: p.2)) ++
       (dfaPairList7 (e01 q) m).map (fun p => (false :: p.1, true :: p.2))) ++
      (dfaPairList7 (e11 q) m).map (fun p => (true :: p.1, true :: p.2))
    else []

theorem mem_dfaPairList7 : ∀ (b : List Bool) (q : Nat) (o : List Bool),
    o ∈ dfaWords7 q b → (b, o) ∈ dfaPairList7 q b.length
  | [], q, o, ho => by
    by_cases hq : q < kM
    · simp only [dfaWords7, hq, ↓reduceIte, List.mem_singleton] at ho; subst ho; simp [dfaPairList7, hq]
    · simp [dfaWords7, hq] at ho
  | false :: cs, q, o, ho => by
    by_cases hq : q < kM
    · simp only [dfaWords7, hq, ↓reduceIte, List.mem_append, List.mem_map] at ho
      simp only [List.length_cons, dfaPairList7, hq, ↓reduceIte]
      rcases ho with ⟨os, hos, rfl⟩ | ⟨os, hos, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList7 cs (e00 q) os hos, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList7 cs (e01 q) os hos, rfl⟩))
    · simp [dfaWords7, hq] at ho
  | true :: cs, q, o, ho => by
    by_cases hq : q < kM
    · simp only [dfaWords7, hq, ↓reduceIte, List.mem_map] at ho
      obtain ⟨os, hos, rfl⟩ := ho
      simp only [List.length_cons, dfaPairList7, hq, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList7 cs (e11 q) os hos, rfl⟩)
    · simp [dfaWords7, hq] at ho

theorem dfaPairList7_weight_bound : ∀ (m q : Nat),
    eigQ ^ m * wMin2 * (dfaPairList7 q m).length ≤ eigP ^ m * eigWf q
  | 0, q => by
    obtain ⟨_, hfacts⟩ := eig_facts
    by_cases hq : q < kM
    · have hmin := (hfacts q hq).1
      simp only [dfaPairList7, hq, ↓reduceIte, List.length_singleton, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact hmin
    · simp [dfaPairList7, hq]
  | m + 1, q => by
    obtain ⟨_, hfacts⟩ := eig_facts
    by_cases hq : q < kM
    · obtain ⟨_, hstep⟩ := hfacts q hq
      have ih0 := dfaPairList7_weight_bound m (e00 q)
      have ih1 := dfaPairList7_weight_bound m (e01 q)
      have ih2 := dfaPairList7_weight_bound m (e11 q)
      simp only [dfaPairList7, hq, ↓reduceIte, List.length_append, List.length_map]
      let L0 := (dfaPairList7 (e00 q) m).length
      let L1 := (dfaPairList7 (e01 q) m).length
      let L2 := (dfaPairList7 (e11 q) m).length
      change eigQ ^ (m + 1) * wMin2 * (L0 + L1 + L2) ≤ eigP ^ (m + 1) * eigWf q
      calc eigQ ^ (m + 1) * wMin2 * (L0 + L1 + L2)
          = eigQ * (eigQ ^ m * wMin2 * L0 + eigQ ^ m * wMin2 * L1 + eigQ ^ m * wMin2 * L2) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigQ * (eigP ^ m * eigWf (e00 q) + eigP ^ m * eigWf (e01 q) + eigP ^ m * eigWf (e11 q)) :=
              Nat.mul_le_mul_left eigQ (Nat.add_le_add (Nat.add_le_add ih0 ih1) ih2)
        _ = eigP ^ m * (eigQ * (eigWf (e00 q) + eigWf (e01 q) + eigWf (e11 q))) := by
              simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigP ^ m * (eigP * eigWf q) := Nat.mul_le_mul_left _ hstep
        _ = eigP ^ (m + 1) * eigWf q := by rw [Nat.pow_succ]; ac_rfl
    · simp [dfaPairList7, hq]

def twoColWord (a : Int) (n : Nat) (x : Int → Bool) : List (Bool × Bool) :=
  (List.range n).map fun t => (evol x t a, evol x t (a + 1))

noncomputable def allTwoColWords : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | n + 1 =>
    ((allTwoColWords n).map ((false, false) :: ·) ++
     (allTwoColWords n).map ((false, true) :: ·)) ++
    ((allTwoColWords n).map ((true, false) :: ·) ++
     (allTwoColWords n).map ((true, true) :: ·))

private theorem mem_allTwoColWords : ∀ ws : List (Bool × Bool), ws ∈ allTwoColWords ws.length
  | [] => by simp [allTwoColWords]
  | (b0, b1) :: ws => by have ih := mem_allTwoColWords ws; cases b0 <;> cases b1 <;> simp [allTwoColWords, ih]

private theorem allTwoColWords_nodup : ∀ n : Nat, (allTwoColWords n).Nodup
  | 0 => by simp [allTwoColWords]
  | n + 1 => by
    have ih := allTwoColWords_nodup n
    have nm (p : Bool × Bool) : ((allTwoColWords n).map (p :: ·)).Nodup :=
      List.pairwise_map.mpr (ih.imp fun h eq => h (List.cons.inj eq).2)
    have disj (p q : Bool × Bool) (hne : p ≠ q) :
        ∀ u ∈ (allTwoColWords n).map (p :: ·), ∀ v ∈ (allTwoColWords n).map (q :: ·), u ≠ v := by
      intro u hu v hv eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
      exact hne (List.cons.inj eq).1
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nm _, nm _, disj _ _ (by decide)⟩,
      List.nodup_append.mpr ⟨nm _, nm _, disj _ _ (by decide)⟩, ?_⟩
    intro u hu v hv eq
    rcases List.mem_append.mp hu with hu0 | hu1 <;> rcases List.mem_append.mp hv with hv0 | hv1
    · exact disj _ _ (by decide) u hu0 v hv0 eq
    · exact disj _ _ (by decide) u hu0 v hv1 eq
    · exact disj _ _ (by decide) u hu1 v hv0 eq
    · exact disj _ _ (by decide) u hu1 v hv1 eq

noncomputable def twoColLanguage (a : Int) (n : Nat) : List (List (Bool × Bool)) := by
  classical exact (allTwoColWords n).filter fun w => decide (∃ x : Int → Bool, twoColWord a n x = w)

noncomputable def twoColCount (a : Int) (n : Nat) : Nat := (twoColLanguage a n).length

theorem mem_twoColLanguage {w : List (Bool × Bool)} {a : Int} {n : Nat} :
    w ∈ twoColLanguage a n ↔ ∃ x : Int → Bool, twoColWord a n x = w := by
  classical
  simp only [twoColLanguage, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨x, rfl⟩; simpa [twoColWord] using mem_allTwoColWords (twoColWord a n x)

theorem twoColLanguage_nodup (a : Int) (n : Nat) : (twoColLanguage a n).Nodup := by
  classical exact List.Pairwise.filter _ (allTwoColWords_nodup n)

theorem twoColCount_le_cover {a : Int} {n : Nat} {L : List (List (Bool × Bool))}
    (hcov : ∀ x : Int → Bool, twoColWord a n x ∈ L) : twoColCount a n ≤ L.length := by
  apply (twoColLanguage_nodup a n).length_le_of_subset
  intro w hw; obtain ⟨x, rfl⟩ := mem_twoColLanguage.mp hw; exact hcov x

theorem evol_shift (x : Int → Bool) (d : Int) : ∀ (t : Nat) (p : Int),
    evol (fun q => x (q + d)) t p = evol x t (p + d)
  | 0, _ => rfl
  | t + 1, p => by
    show rule (evol (fun q => x (q + d)) t (p - 1)) (evol (fun q => x (q + d)) t p) (evol (fun q => x (q + d)) t (p + 1)) =
         rule (evol x t (p + d - 1)) (evol x t (p + d)) (evol x t (p + d + 1))
    rw [evol_shift x d t (p - 1), evol_shift x d t p, evol_shift x d t (p + 1),
        show p - 1 + d = p + d - 1 by omega, show p + 1 + d = p + d + 1 by omega]

def twoColSegNeg1 (y : Int → Bool) : Nat → Nat → List (Bool × Bool)
  | _, 0 => []
  | t, k + 1 => (evol y t (-1), evol y t 0) :: twoColSegNeg1 y (t + 1) k

private theorem map_range_add {α : Type} (f : Nat → α) : ∀ (n t : Nat),
    (List.range n).map (fun k => f (t + k)) =
      match n with | 0 => [] | k + 1 => f t :: (List.range k).map (fun j => f (t + 1 + j))
  | 0, _ => rfl
  | k + 1, t => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]; congr 1
    apply List.map_congr_left; intro j _; show f (t + (j + 1)) = f (t + 1 + j); congr 1; omega

theorem twoColWord_eq_segNeg1 (a : Int) (n : Nat) (x : Int → Bool) :
    twoColWord a n x = twoColSegNeg1 (fun q => x (q + (a + 1))) 0 n := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  have step : ∀ (k t : Nat),
      (List.range k).map (fun j => (evol x (t + j) a, evol x (t + j) (a + 1))) = twoColSegNeg1 y t k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro t; rw [map_range_add (fun s => (evol x s a, evol x s (a + 1))) (k + 1) t]
      dsimp only [twoColSegNeg1]; rw [← ih (t + 1)]; congr 1
      have h1 := evol_shift x (a + 1) t (-1); have h2 := evol_shift x (a + 1) t 0
      rw [show (-1 : Int) + (a + 1) = a by omega] at h1
      rw [show (0 : Int) + (a + 1) = a + 1 by omega] at h2
      exact Prod.ext h1.symm h2.symm
  simpa [twoColWord] using step n 0

def nextBit (u1 : Bool) : List Bool → Bool | [] => u1 | b1 :: _ => b1

def decodeTwoCol (u0 u1 : Bool) : List Bool → List Bool → List (Bool × Bool)
  | b0 :: bs, o0 :: os => (xor (nextBit u1 bs) o0, b0) :: decodeTwoCol u0 u1 bs os
  | _, _ => [(u0, u1)]

theorem decodeTwoCol_evol (y : Int → Bool) : ∀ (m t : Nat),
    decodeTwoCol (evol y (t + m) (-1)) (evol y (t + m) 0)
      (segment (fun i => evol y i 0) t m) (segment (fun i => evol y i 0 || evol y i 1) t m) =
    twoColSegNeg1 y t (m + 1)
  | 0, t => by simp [segment, decodeTwoCol, twoColSegNeg1]
  | k + 1, t => by
    have hnb : nextBit (evol y (t + (k + 1)) 0) (segment (fun i => evol y i 0) (t + 1) k) = evol y (t + 1) 0 := by
      cases k <;> simp [segment, nextBit]
    have hleft : xor (evol y (t + 1) 0) (evol y t 0 || evol y t 1) = evol y t (-1) := by
      have rl := rule_left (evol y t (-1)) (evol y t 0) (evol y t 1)
      show xor (rule (evol y t (0 - 1)) (evol y t 0) (evol y t (0 + 1))) (evol y t 0 || evol y t 1) = evol y t (-1)
      simpa using rl.symm
    have ih := decodeTwoCol_evol y k (t + 1)
    rw [show t + 1 + k = t + (k + 1) by omega] at ih
    simp only [segment, decodeTwoCol, hnb, hleft, ih, twoColSegNeg1]

noncomputable def twoColCover7 (m : Nat) : List (List (Bool × Bool)) :=
  let ps := dfaPairList7 0 m
  ((ps.map fun p => decodeTwoCol false false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol false true p.1 p.2)) ++
  ((ps.map fun p => decodeTwoCol true false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol true true p.1 p.2))

theorem twoColWord_mem_cover7 (a : Int) (m : Nat) (x : Int → Bool) :
    twoColWord a (m + 1) x ∈ twoColCover7 m := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  let b := segment (fun i => evol y i 0) 0 m
  let o := segment (fun i => evol y i 0 || evol y i 1) 0 m
  have hmem : o ∈ dfaWords7 0 b := strip7_or_words_mem y 0 m
  have hblen : b.length = m := segment_length _ 0 m
  have hp : (b, o) ∈ dfaPairList7 0 m := by rw [← hblen]; exact mem_dfaPairList7 b 0 o hmem
  have hrec : twoColWord a (m + 1) x = decodeTwoCol (evol y m (-1)) (evol y m 0) b o := by
    rw [twoColWord_eq_segNeg1]; simpa [y, b, o] using (decodeTwoCol_evol y m 0).symm
  rw [hrec]; unfold twoColCover7
  cases evol y m (-1) <;> cases evol y m 0
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))

theorem twoColCover7_length (m : Nat) : (twoColCover7 m).length = 4 * (dfaPairList7 0 m).length := by
  unfold twoColCover7; simp only [List.length_append, List.length_map]; omega

theorem twoColCount_scaled_succ (a : Int) (m : Nat) :
    32752 * 27 ^ m * twoColCount a (m + 1) ≤ 4 * 647387 * 61 ^ m := by
  have hcov : twoColCount a (m + 1) ≤ 4 * (dfaPairList7 0 m).length := by
    rw [← twoColCover7_length m]; exact twoColCount_le_cover (twoColWord_mem_cover7 a m)
  have hw := dfaPairList7_weight_bound m 0
  rw [eig_facts.1] at hw; dsimp only [eigQ, eigP, wMin2, w0_2] at hw
  calc 32752 * 27 ^ m * twoColCount a (m + 1)
      ≤ 32752 * 27 ^ m * (4 * (dfaPairList7 0 m).length) := Nat.mul_le_mul_left _ hcov
    _ = 4 * (27 ^ m * 32752 * (dfaPairList7 0 m).length) := by ac_rfl
    _ ≤ 4 * (61 ^ m * 647387) := Nat.mul_le_mul_left 4 hw
    _ = 4 * 647387 * 61 ^ m := by ac_rfl

/-- **Seven-cell two-column successor bound.** -/
theorem twoColCount_succ_le (a : Int) (m : Nat) :
    27 ^ m * twoColCount a (m + 1) ≤ 80 * 61 ^ m := by
  have h := twoColCount_scaled_succ a m
  have hc : 4 * 647387 * 61 ^ m ≤ 32752 * (80 * 61 ^ m) := by
    rw [← Nat.mul_assoc 32752 80]
    exact Nat.mul_le_mul_right (61 ^ m) (by decide +kernel : 4 * 647387 ≤ 32752 * 80)
  have h' : 32752 * (27 ^ m * twoColCount a (m + 1)) ≤ 32752 * (80 * 61 ^ m) := by
    rw [← Nat.mul_assoc]; exact Nat.le_trans h hc
  exact Nat.le_of_mul_le_mul_left h' (by decide +kernel : 0 < 32752)

theorem twoColCount_zero (a : Int) : twoColCount a 0 = 1 := by
  have hle : twoColCount a 0 ≤ 1 := by
    unfold twoColCount twoColLanguage; exact Nat.le_trans (List.length_filter_le _ _) (by decide)
  have hmem : ([] : List (Bool × Bool)) ∈ twoColLanguage a 0 := mem_twoColLanguage.mpr ⟨fun _ => false, rfl⟩
  have hpos : 0 < twoColCount a 0 := List.length_pos_of_mem hmem
  omega

/-- **Seven-cell uniform two-column exponential bound.** -/
theorem twoColCount_mul_le (a : Int) : ∀ n : Nat,
    27 ^ n * twoColCount a n ≤ 35 * 61 ^ n
  | 0 => by rw [twoColCount_zero]; decide +kernel
  | m + 1 => by
    have h := twoColCount_scaled_succ a m
    have hc : 27 * (4 * 647387 * 61 ^ m) ≤ 32752 * (35 * 61 ^ (m + 1)) := by
      rw [Nat.pow_succ]
      calc 27 * (4 * 647387 * 61 ^ m)
          = (27 * 4 * 647387) * 61 ^ m := by ac_rfl
        _ ≤ (32752 * 35 * 61) * 61 ^ m :=
            Nat.mul_le_mul_right (61 ^ m) (by decide +kernel : 27 * 4 * 647387 ≤ 32752 * 35 * 61)
        _ = 32752 * (35 * (61 ^ m * 61)) := by ac_rfl
    have h' : 32752 * (27 ^ (m + 1) * twoColCount a (m + 1)) ≤ 32752 * (35 * 61 ^ (m + 1)) := calc
      32752 * (27 ^ (m + 1) * twoColCount a (m + 1))
          = 27 * (32752 * 27 ^ m * twoColCount a (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 27 * (4 * 647387 * 61 ^ m) := Nat.mul_le_mul_left 27 h
        _ ≤ 32752 * (35 * 61 ^ (m + 1)) := hc
    exact Nat.le_of_mul_le_mul_left h' (by decide +kernel : 0 < 32752)

/-- **Seven-cell division-form two-column bound.** -/
theorem twoColCount_le (a : Int) (n : Nat) :
    twoColCount a n ≤ 35 * 61 ^ n / 27 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide +kernel : 0 < 27))).mpr
  rw [Nat.mul_comm]; exact twoColCount_mul_le a n

/-- **Strict improvement over the 6-cell `148/65` rate (`61 * 65 < 148 * 27`).** -/
theorem rate_lt_148_65 : 61 * 65 < 148 * 27 := by decide +kernel

private theorem pow_lt_hedlund : ∀ m : Nat, 11 ≤ m →
    80 * 61 ^ m < 4 * 81 ^ m
  | 0, hm => absurd hm (by decide)
  | m + 1, hm => by
    by_cases heq : m + 1 = 11
    · rw [heq]; decide +kernel
    · have ih := pow_lt_hedlund m (by omega)
      calc 80 * 61 ^ (m + 1)
          = 61 * (80 * 61 ^ m) := by rw [Nat.pow_succ]; ac_rfl
        _ < 61 * (4 * 81 ^ m) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 81 * (4 * 81 ^ m) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * 81 ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- **Strict improvement over Hedlund's `4 * 3 ^ m` bound for all `11 ≤ m`.** -/
theorem twoColCount_lt_hedlund (a : Int) {m : Nat} (hm : 11 ≤ m) :
    twoColCount a (m + 1) < 4 * 3 ^ m := by
  have h1 := twoColCount_succ_le a m
  have h2 := pow_lt_hedlund m hm
  have h3 : 4 * 81 ^ m = 27 ^ m * (4 * 3 ^ m) := by
    rw [show (81 : Nat) = 27 * 3 by decide, Nat.mul_pow]; ac_rfl
  rw [h3] at h2
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)

end Ruliology.CellularAutomata.Rule30SevenCellHearing
