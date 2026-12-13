module

public import Ruliology.CellularAutomata.Rule30Certificates.OrbitOuterData
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — MirrorRanks

Check a decreasing rank on pairs of nine-cell windows observing the
center and the XORs at distances three and four. Deduce a finite
discrepancy deadline and a conditional mirror obstruction.
-/

@[expose] public section

/-!
The paired-window enumeration follows the design of Dusty Galindo's
Rule30MirrorPairs, open Rule30PrizeKit PR 652 at 1e1218ab08.
Here only the center and the two outer XORs are observed. There are
twice as many paired states. A different rank gives a finite decoder.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.Outer
open Rule30Jen
structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool
  deriving DecidableEq

def pack (x : Row) : Nat :=
  x.a.toNat + 2*x.b.toNat + 4*x.c.toNat + 8*x.d.toNat + 16*x.e.toNat +
  32*x.f.toNat + 64*x.g.toNat + 128*x.h.toNat + 256*x.i.toNat

def read (n : Nat) : Row :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5,
    n.testBit 6, n.testBit 7, n.testBit 8⟩

def tick (x : Row) (l r : Bool) : Row :=
  ⟨rule l x.a x.b, rule x.a x.b x.c, rule x.b x.c x.d, rule x.c x.d x.e,
   rule x.d x.e x.f, rule x.e x.f x.g, rule x.f x.g x.h, rule x.g x.h x.i, rule x.h x.i r⟩

def middle (x : Row) := (x.e, xor x.b x.h)
def outer (x : Row) := xor x.a x.i
def same (x y : Row) : Prop := middle x = middle y ∧ outer x = outer y

def partner (x : Row) (m : Nat) : Row :=
  let a := m.testBit 0
  let b := m.testBit 1
  ⟨xor x.a a, xor x.b b, xor x.c (m.testBit 2), xor x.d (m.testBit 3), x.e,
   xor x.f (m.testBit 4), xor x.g (m.testBit 5), xor x.h b, xor x.i a⟩

def rank (x y : Row) : Nat :=
  let u := pack x
  let v := u ^^^ pack y
  (table >>> (5 * (u + 512 * (v % 16 + 16 * ((v >>> 5) % 4))))) % 32

def special (x y : Row) : Bool :=
  (pack x == 0 && pack y == 170) || (pack x == 170 && pack y == 0)

def test (x y : Row) : Bool :=
  decide (rank x y ≤ 17) && (rank x y != 12 || pack x == pack y || special x y)

def legal (x y u v : Row) : Bool :=
  decide (rank u v < rank x y) || (rank x y == 12 && rank u v == 12 &&
    (pack x == pack y || (pack u == pack x && pack v == pack y)))

def both (p : Bool → Bool) : Bool := p false && p true

def check (i m : Nat) : Bool :=
  let x := read i
  let y := partner x m
  test x y &&
  (if middle (tick x false false) == middle (tick y false false) then
    both fun a => both fun b => both fun c => both fun d =>
      let u := tick x a b
      let v := tick y c d
      outer u != outer v || legal x y u v
   else true)

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allN p n
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
private theorem allN_get {p : Nat → Bool} {n : Nat} (h : allN p n = true) (i : Nat)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)

-- Split the check to bound kernel memory independently of the number of rows.
private def chunk (j : Nat) := allN (fun i => allN (check (j*32+i)) 64) 32

private theorem chunk0 : chunk 0 = true := by decide +kernel
private theorem chunk1 : chunk 1 = true := by decide +kernel
private theorem chunk2 : chunk 2 = true := by decide +kernel
private theorem chunk3 : chunk 3 = true := by decide +kernel
private theorem chunk4 : chunk 4 = true := by decide +kernel
private theorem chunk5 : chunk 5 = true := by decide +kernel
private theorem chunk6 : chunk 6 = true := by decide +kernel
private theorem chunk7 : chunk 7 = true := by decide +kernel
private theorem chunk8 : chunk 8 = true := by decide +kernel
private theorem chunk9 : chunk 9 = true := by decide +kernel
private theorem chunk10 : chunk 10 = true := by decide +kernel
private theorem chunk11 : chunk 11 = true := by decide +kernel
private theorem chunk12 : chunk 12 = true := by decide +kernel
private theorem chunk13 : chunk 13 = true := by decide +kernel
private theorem chunk14 : chunk 14 = true := by decide +kernel
private theorem chunk15 : chunk 15 = true := by decide +kernel

private theorem chunks (j : Nat) (hj : j<16) : chunk j = true := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15

theorem verified (i : Nat) (hi : i<512) : allN (check i) 64 = true := by
  have e := allN_get (p:=fun k => allN (check (i/32*32+k)) 64) (n:=32)
    (chunks (i/32) (by omega)) (i%32) (by omega)
  simpa only [show i/32*32+i%32=i by omega] using e

end Ruliology.CellularAutomata.Rule30Orbit.Outer

namespace Ruliology.CellularAutomata.Rule30Orbit.Outer
open Rule30Jen Rule30Prize

private theorem both_get {p : Bool → Bool} (h : both p = true) (x : Bool) : p x = true := by
  rw [both, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

private theorem encoding (x : Row) : pack x < 512 ∧ read (pack x) = x := by
  have tab : ∀ a b c d e f g h i, let u : Row := ⟨a,b,c,d,e,f,g,h,i⟩
    pack u < 512 ∧ read (pack u) = u := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _

private theorem unpack {x y : Row} (h : pack x = pack y) : x=y := by
  rw [← (encoding x).2, ← (encoding y).2, h]

private theorem represent (x y : Row) (h : same x y) : ∃ m, m < 64 ∧ partner x m = y := by
  let q : Row := ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d, xor x.f y.f,
    xor x.g y.g, false, false, false⟩
  refine ⟨pack q, ?_, ?_⟩
  · exact (by decide : ∀ a b c d e f, pack ⟨a,b,c,d,e,f,false,false,false⟩ < 64) _ _ _ _ _ _
  have recover : ∀ a b c d : Bool, xor a b = xor c d → xor b (xor a c) = d := by decide
  have cancel : ∀ a b : Bool, xor a (xor a b) = b := by decide
  have r := (encoding q).2
  simp only [read, q, Row.mk.injEq] at r
  simp only [same, middle, outer, Prod.mk.injEq] at h
  obtain ⟨ra,rb,rc,rd,re,rf,_⟩ := r
  obtain ⟨⟨he,hb⟩,ha⟩ := h
  simp only [partner, q, ra, rb, rc, rd, re, rf, cancel, recover _ _ _ _ ha, recover _ _ _ _ hb, he]

def Edge (x y : Row) := ∃ a b, y = tick x a b

theorem vertex {x y : Row} (h : same x y) :
    rank x y ≤ 17 ∧ (rank x y = 12 → x=y ∨ (x=read 0 ∧ y=read 170) ∨
      (x=read 170 ∧ y=read 0)) := by
  have t : test x y = true := by
    obtain ⟨m,hm,rfl⟩ := represent x y h
    have e := encoding x
    have g := allN_get (verified (pack x) e.1) m hm
    simp only [check, e.2, Bool.and_eq_true] at g
    exact g.1
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at t
  refine ⟨t.1,fun b => ?_⟩
  have z := t.2
  simp only [b,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,special,Bool.and_eq_true,
    beq_iff_eq] at z
  have q (u : Row) (n : Nat) (v : pack u=n) : u=read n := by rw [←v,(encoding u).2]
  rcases z with r|⟨v,w⟩|⟨v,w⟩
  · exact .inl (unpack r)
  · exact .inr (.inl ⟨q _ _ v,q _ _ w⟩)
  · exact .inr (.inr ⟨q _ _ v,q _ _ w⟩)

theorem step {x y u v : Row} (a : Edge x u) (b : Edge y v) (h : same x y) (j : same u v) :
    rank u v < rank x y ∨ (rank x y = 12 ∧ rank u v = 12 ∧ (x=y ∨ (u=x ∧ v=y))) := by
  have ok : legal x y u v = true := by
    obtain ⟨l,r,rfl⟩ := a
    obtain ⟨s,t,rfl⟩ := b
    obtain ⟨m,hm,rfl⟩ := represent x y h
    have e := encoding x
    have g := allN_get (verified (pack x) e.1) m hm
    have mid : middle (tick x false false) = middle (tick (partner x m) false false) := j.1
    simp only [check, e.2, mid, BEq.rfl, ite_true, Bool.and_eq_true] at g
    have w := both_get (both_get (both_get (both_get g.2 l) r) s) t
    simpa only [j.2, bne_self_eq_false, Bool.false_or] using w
  simp only [legal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at ok
  rcases ok with lt|⟨h,k,a⟩
  · exact .inl lt
  exact .inr ⟨h,k,a.imp unpack (fun z => ⟨unpack z.1,unpack z.2⟩)⟩

private theorem balance (f : Nat → Nat) (start : f 0 ≤ 17)
    (desc : ∀ i, i<17 → f (i+1) < f i ∨ (f i = 12 ∧ f (i+1) = 12)) : f 5 = 12 := by
  have up (i : Nat) (le : i ≤ 5) : f i + i ≤ 17 := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have := desc i (by omega)
      specialize ih (by omega)
      omega
  have lo (i : Nat) (le : i ≤ 12) : i ≤ f (17-i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      specialize ih (by omega)
      have q := desc (17-(i+1)) (by omega)
      rw [show 17-(i+1)+1=17-i by omega] at q
      omega
  have u := up 5 (by decide)
  have w : 12 ≤ f 5 := lo 12 (by decide)
  omega

/-- Equal center, third XOR and fourth XOR in an 18-tick window determine the row
five ticks in, except for one pair of static words. Exterior inputs are free. -/
theorem window {x y : Nat → Row} (a : ∀ t, t<17 → Edge (x t) (x (t+1)))
    (b : ∀ t, t<17 → Edge (y t) (y (t+1))) (h : ∀ t, t≤17 → same (x t) (y t)) :
    rank (x 5) (y 5) = 12 ∧ (x 5=y 5 ∨ (x 5=read 0 ∧ y 5=read 170) ∨
      (x 5=read 170 ∧ y 5=read 0)) := by
  have r := balance (fun t => rank (x t) (y t)) (vertex (h 0 (by decide))).1 (by
    intro t ht
    exact (step (a t ht) (b t ht) (h t (by omega)) (h (t+1) (by omega))).imp_right
      (fun z => ⟨z.1,z.2.1⟩))
  exact ⟨r,(vertex (h 5 (by decide))).2 r⟩

def inside (x : Row) := (xor x.d x.f,xor x.c x.g)

theorem recover_inner {x y : Nat → Row} (a : ∀ t, t<17 → Edge (x t) (x (t+1)))
    (b : ∀ t, t<17 → Edge (y t) (y (t+1))) (h : ∀ t, t≤17 → same (x t) (y t)) :
    inside (x 5) = inside (y 5) := by
  rcases (window a b h).2 with z|⟨z,w⟩|⟨z,w⟩
  · exact congrArg inside z
  · rw [z,w]; decide
  · rw [z,w]; decide

/-- A lagged match gives full synchronization after five ticks. -/
theorem transfer {x : Nat → Row} (a : ∀ t, Edge (x t) (x (t+1))) {T p : Nat}
    (h : ∀ t, T ≤ t → same (x t) (x (t+p))) : ∀ t, T+5 ≤ t → x t=x (t+p) := by
  have r (t : Nat) (b : T+5≤t) : rank (x t) (x (t+p)) = 12 := by
    have z := window (x:=fun i => x (t-5+i)) (y:=fun i => x (t-5+i+p))
      (fun i _ => a _) (fun i _ => by
        rw [show t-5+(i+1)+p=t-5+i+p+1 by omega];exact a _)
      (fun i _ => h _ (by omega))
    simpa only [show t-5+5=t by omega] using z.1
  intro t b
  apply Classical.byContradiction
  intro ne
  have stay (k : Nat) : x (t+k)=x t ∧ x (t+k+p)=x (t+p) := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      have z := step (a (t+k)) (a (t+k+p)) (h _ (by omega)) (by
        rw [show t+k+p+1=t+k+1+p by omega];exact h _ (by omega))
      rw [show t+k+p+1=t+k+1+p by omega,r _ (by omega),r _ (by omega)] at z
      rcases z with lt|⟨_,_,g|⟨g,l⟩⟩
      · omega
      · exact False.elim (ne (ih.1.symm.trans (g.trans ih.2)))
      exact ⟨g.trans ih.1,l.trans ih.2⟩
  exact ne (stay p).1.symm

def row (t : Nat) : Row :=
  ⟨cell t (-4), cell t (-3), cell t (-2), cell t (-1), center t,
   cell t 1, cell t 2, cell t 3, cell t 4⟩

def mirror (j t : Nat) := xor (cell t (-(j : Int))) (cell t j)

theorem discrepancy (T p : Nat) (hp : 0<p) :
    ∃ t, T≤t ∧ ¬ same (row t) (row (t+p)) := by
  apply Classical.byContradiction
  intro n
  have z := transfer (x:=row) (p:=p) (T:=T)
    (fun t => ⟨cell t (-5),cell t 5,rfl⟩)
    (fun t b => Classical.byContradiction (fun j => n ⟨t,b,j⟩))
  exact not_adjacent (-1) ⟨T+5,p,hp,fun t b => congrArg Row.d (z t b).symm⟩
    ⟨T+5,p,hp,fun t b => congrArg Row.e (z t b).symm⟩

/-- Under hypothetical center periodicity one of just two fixed mirror XORs
is aperiodic. The three periods need not be specified or agree. -/
theorem outer_pair (c : EventuallyPeriodic center) :
    ¬ EventuallyPeriodic (mirror 3) ∨ ¬ EventuallyPeriodic (mirror 4) := by
  by_cases g : EventuallyPeriodic (mirror 3)
  · refine .inr (fun e => ?_)
    obtain ⟨T,p,hp,u,v⟩ := common_period g e
    obtain ⟨A,k,hk,w⟩ := c
    obtain ⟨t,l,q⟩ := discrepancy (T+A) (k*p) (Nat.mul_pos hk hp)
    apply q
    exact ⟨Prod.ext (by
      change center t = center (t+k*p)
      rw [Nat.mul_comm]
      exact (periodic_mul w p t (by omega)).symm)
      (periodic_mul u k t (by omega)).symm,(periodic_mul v k t (by omega)).symm⟩
  exact .inl g

end Ruliology.CellularAutomata.Rule30Orbit.Outer

namespace Ruliology.CellularAutomata.Rule30Orbit.Outer
open Rule30Jen Rule30Prize

/-- On a single path the two exceptional spellings cannot mix with a
diagonal pair once the window hypothesis holds at both endpoints. -/
private theorem no_entry {x y u v : Row} (a : Edge x u) (b : Edge y v)
    (d : x=y) (k : u=v ∨ (u=read 0 ∧ v=read 170) ∨ (u=read 170 ∧ v=read 0)) : u=v := by
  subst y
  have e : u.d = v.d := by
    obtain ⟨l,r,rfl⟩ := a
    obtain ⟨l',r',rfl⟩ := b
    rfl
  rcases k with s|⟨s,t⟩|⟨s,t⟩
  · exact s
  · rw [s,t] at e
    exact False.elim ((by decide : (read 0).d ≠ (read 170).d) e)
  · rw [s,t] at e
    exact False.elim ((by decide : (read 170).d ≠ (read 0).d) e)

/-- A finite run of lag-p matches of the three readings synchronizes
the whole strip, after trimming five ticks at the start and twelve at
the end. The two windows must overlap or touch after this trimming. -/
theorem overlap {x : Nat → Row} (a : ∀ t, Edge (x t) (x (t+1))) {T p D : Nat}
    (l : p≤D) (h : ∀ i, i≤D+17 → same (x (T+i)) (x (T+i+p))) :
    ∀ t, t≤D → x (T+5+t)=x (T+5+t+p) := by
  let g (i : Nat) := x (T+5+i)
  let k (i : Nat) := x (T+5+i+p)
  have w (i : Nat) (b : i≤D) : rank (g i) (k i) = 12 ∧
      (g i=k i ∨ (g i=read 0 ∧ k i=read 170) ∨ (g i=read 170 ∧ k i=read 0)) := by
    have z := window (x:=fun j => x (T+(i+j))) (y:=fun j => x (T+(i+j)+p))
      (fun j _ => a _) (fun j _ => by
        rw [show T+(i+(j+1))+p=T+(i+j)+p+1 by omega];exact a _)
      (fun j b' => h _ (by omega))
    simpa only [g,k,show T+(i+5)=T+5+i by omega] using z
  have e (i : Nat) : Edge (g i) (g (i+1)) := a _
  have f (i : Nat) : Edge (k i) (k (i+1)) := by
    unfold k;rw [show T+5+(i+1)+p=T+5+i+p+1 by omega];exact a _
  have q (i : Nat) (b : i≤D) : same (g i) (k i) := by
    unfold g k;rw [Nat.add_assoc T 5 i];exact h _ (by omega)
  have zero : g 0=k 0 := by
    apply Classical.byContradiction
    intro ne
    have stay (j : Nat) (b : j≤D) : g j=g 0 ∧ k j=k 0 := by
      induction j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j ih =>
        specialize ih (by omega)
        have z := step (e j) (f j) (q j (by omega)) (q (j+1) b)
        rw [(w j (by omega)).1,(w (j+1) b).1] at z
        rcases z with lt|⟨_,_,s|⟨s,t⟩⟩
        · omega
        · exact False.elim (ne (ih.1.symm.trans (s.trans ih.2)))
        exact ⟨s.trans ih.1,t.trans ih.2⟩
    exact ne (stay p l).1.symm
  intro t b
  change g t=k t
  induction t with
  | zero => exact zero
  | succ t ih => exact no_entry (e t) (f t) (ih (by omega)) (w (t+1) b).2

/-- Triangular reconstruction from the western two sites. -/
private theorem far {x y : Nat} (d : Nat)
    (h : ∀ i, i≤d → row (x+i)=row (y+i)) :
    cell x (-4-(d:Int))=cell y (-4-(d:Int)) ∧
    cell x (-4-(d:Int)+1)=cell y (-4-(d:Int)+1) := by
  induction d generalizing x y with
  | zero => exact ⟨congrArg Row.a (h 0 (by decide)),congrArg Row.b (h 0 (by decide))⟩
  | succ d ih =>
    have a := ih (x:=x) (y:=y) (fun i b => h i (by omega))
    have b := ih (x:=x+1) (y:=y+1) (fun i c => by
      rw [Nat.add_assoc,Nat.add_assoc]; exact h _ (by omega))
    rw [show -4-((d+1:Nat):Int) = -4-(d:Int)-1 by omega,Int.sub_add_cancel]
    exact ⟨by rw [cell_left,cell_left y,b.1,a.1,a.2],a.1⟩

/-- For every pair of distinct ages, the observed words separate within
the later age plus 18 ticks. No onset or asymptotic premise. -/
theorem finite_discrepancy {x y : Nat} (l : x<y) :
    ∃ i, i≤y+18 ∧ ¬same (row (x+i)) (row (y+i)) := by
  apply Classical.byContradiction
  intro no
  have h (i : Nat) (u : i≤y+18) : same (row (x+i)) (row (y+i)) :=
    Classical.byContradiction (fun z => no ⟨i,u,z⟩)
  have m := overlap (x:=row) (T:=x) (p:=y-x) (D:=y+1)
    (fun t => ⟨cell t (-5),cell t 5,rfl⟩) (by omega) (fun i u => by
      rw [show x+i+(y-x)=y+i by omega];exact h _ (by omega))
  have z := (far (x:=x+5) (y:=y+5) (y+1) (fun i b => by
    rw [show y+5+i=x+5+i+(y-x) by omega];exact m _ b)).1
  rw [show -4-((y+1:Nat):Int)= -((y+5:Nat):Int) by omega,
    cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at z
  contradiction

/-- At every hypothetical center-period multiple, at least one of two
outer mirrors must change before the explicit deadline. -/
theorem forced_mirror {x y : Nat} (l : x<y)
    (c : ∀ i, i≤y+18 → center (x+i)=center (y+i)) :
    ∃ i, i≤y+18 ∧ (mirror 3 (x+i)≠mirror 3 (y+i) ∨ mirror 4 (x+i)≠mirror 4 (y+i)) := by
  obtain ⟨i,u,b⟩ := finite_discrepancy l
  refine ⟨i,u,?_⟩
  by_cases q : mirror 3 (x+i)=mirror 3 (y+i)
  · exact .inr fun w => b ⟨Prod.ext (c _ u) q,w⟩
  exact .inl q

end Ruliology.CellularAutomata.Rule30Orbit.Outer

namespace Ruliology.CellularAutomata.Rule30Orbit.Outer
open Rule30Jen Rule30Prize
set_option maxHeartbeats 2400000

/-- 0 omits the center, 1 omits the third mirror, 2 omits the fourth mirror. -/
def retained (m : Fin 3) (x : Row) :=
   (if m=0 then false else x.e, if m=1 then false else xor x.b x.h,
     if m=2 then false else xor x.a x.i)

def length (m : Fin 3) : Nat := if m=2 then 6 else 10

def tape (m : Fin 3) : List (Nat × Nat) :=
  if m=0 then [(24,24),(301,44),(485,102),(61,442),(325,138),(365,475),
    (293,72),(508,508),(6,6),(11,11)]
  else if m=1 then [(36,36),(127,382),(129,258),(450,390),(102,202),
    (187,123),(136,136),(221,221),(69,69),(237,237)]
  else [(2,2),(7,262),(8,394),(29,219),(292,73),(510,510)]

def letter (m : Fin 3) (i : Nat) (b : Bool) :=
  let q := (tape m).getD i (0,0)
  read (if b then q.2 else q.1)

def weave (m : Fin 3) (f : Nat → Bool) (t : Nat) :=
  letter m (t % length m) (f (t / length m))

local instance edgeDec (x y : Row) : Decidable (Edge x y) := by unfold Edge;infer_instance

private theorem loops (m : Fin 3) :
    4 < length m ∧ (∀ b, (letter m 4 b).d=b) ∧
    (∀ i : Fin (length m), ∀ b c : Bool,
      retained m (letter m i b) = retained m (letter m i c) ∧
      Edge (letter m i b) (letter m ((i.val+1)%length m) (if i.val+1<length m then b else c))) := by
  revert m
  decide +kernel

/-- The sequence of bits on the west neighbor at offset 4 in each cycle
can be prescribed arbitrarily. All retained outputs have period 6 or 10. -/
theorem free_loops (m : Fin 3) (f : Nat → Bool) :
    (∀ t, Edge (weave m f t) (weave m f (t+1))) ∧
    (∀ t, retained m (weave m f (t+length m))=retained m (weave m f t)) ∧
    (∀ j, (weave m f (4+j*length m)).d=f j) := by
  obtain ⟨l,a,b⟩ := loops m
  have p : 0<length m := by omega
  refine ⟨fun t => ?_,fun t => ?_,fun j => ?_⟩
  · let i : Fin (length m) := ⟨t%length m,Nat.mod_lt _ p⟩
    have s := (b i (f (t/length m)) (f ((t+1)/length m))).2
    change Edge (letter m (t%length m) _) (letter m ((t%length m+1)%length m)
      (if t%length m+1 < length m then f (t/length m) else f ((t+1)/length m))) at s
    rw [Nat.mod_add_mod] at s
    split at s
    · rename_i h
      have e : (t+1)/length m=t/length m := by
        have r := Nat.mod_add_div t (length m)
        have q : t+1=t%length m+1+(length m)*(t/length m) := by omega
        rw [q,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt h,Nat.zero_add]
      unfold weave;rw [e];exact s
    exact s
  · unfold weave
    rw [Nat.add_mod_right]
    exact (b ⟨_,Nat.mod_lt _ p⟩ _ _).1
  · unfold weave
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt l,Nat.add_mul_div_right _ _ p,
      Nat.div_eq_of_lt l,Nat.zero_add,a]

/-- No two of these readings force a periodic west neighbor on unrestricted
nine-cell strip paths. The exterior bits need not extend to a global orbit. -/
theorem sharp_strip (m : Fin 3) : ∃ x : Nat → Row, (∀ t, Edge (x t) (x (t+1))) ∧
    (∀ t, retained m (x (t+length m))=retained m (x t)) ∧ ¬ EventuallyPeriodic (fun t => (x t).d) := by
  have some : ∃ f : Nat → Bool, ¬ EventuallyPeriodic f := by
    by_cases c : EventuallyPeriodic center
    · exact ⟨fun t => cell t (-1),fun z => not_adjacent (-1) z c⟩
    exact ⟨center,c⟩
  obtain ⟨f,n⟩ := some
  obtain ⟨a,b,d⟩ := free_loops m f
  refine ⟨weave m f,a,b,?_⟩
  rintro ⟨T,p,hp,g⟩
  apply n
  refine ⟨T,p,hp,fun t l => ?_⟩
  have v := Nat.mul_le_mul_left t (show 1 ≤ length m from Nat.le_trans (by decide) (loops m).1)
  rw [Nat.mul_one] at v
  rw [← d,← d t,Nat.add_mul,← Nat.add_assoc,Nat.mul_comm p]
  exact periodic_mul (f:=fun i => (weave m f i).d) (T:=T) (P:=p) g (length m) (4+t*length m) (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Outer

namespace Ruliology.CellularAutomata.Rule30Orbit.Outer
open Rule30Jen Rule30Prize

def toggle (x : Row) : Row := ⟨!x.a,x.b,x.c,x.d,x.e,x.f,x.g,x.h,!x.i⟩

theorem rim (x : Row) : rank x (toggle x) ≤ 6 := by
  have r : ∀ a b c d e f g h i : Bool, let x : Row := ⟨a,b,c,d,e,f,g,h,i⟩
    rank x (toggle x) ≤ 6 := by decide +kernel
  cases x
  apply r

private theorem departure {x y z : Row} (a : Edge x y) (b : Edge x z)
    (h : same y z) (q : y≠z) : rank y z ≤ 6 := by
  obtain ⟨l,r,rfl⟩ := a
  obtain ⟨s,t,rfl⟩ := b
  have e : tick x s t = toggle (tick x l r) := by
    have u : ∀ a b c d : Bool, xor a b=xor c d → ¬(a=c ∧ b=d) → c=(!a) ∧ d=(!b) := by decide
    have m := u (tick x l r).a (tick x l r).i (tick x s t).a (tick x s t).i h.2
      (fun v => q (by simp only [tick,Row.mk.injEq] at *; exact ⟨v.1,trivial,trivial,trivial,trivial,trivial,trivial,trivial,v.2⟩))
    simp only [toggle,tick,Row.mk.injEq] at m ⊢
    exact ⟨m.1,trivial,trivial,trivial,trivial,trivial,trivial,trivial,m.2⟩
  rw [e]
  exact rim _

/-- From a common initial row, a first difference cannot survive
seven further updates with all three readings unchanged. -/
theorem stay {x y : Nat → Row} (a : ∀ t, Edge (x t) (x (t+1)))
    (b : ∀ t, Edge (y t) (y (t+1))) (h : ∀ t, t≤8 → same (x t) (y t))
    (z : x 0=y 0) : x 1=y 1 := by
  apply Classical.byContradiction
  intro ne
  have m := departure (a 0) (z.symm ▸ b 0 : Edge (x 0) (y 1)) (h 1 (by decide)) ne
  have f (i : Nat) (l : i≤7) : rank (x (1+i)) (y (1+i))+i ≤ 6 := by
    induction i with
    | zero => exact m
    | succ i ih =>
      specialize ih (by omega)
      have r := step (a (1+i)) (b (1+i)) (h _ (by omega)) (h _ (by omega))
      rw [← Nat.add_assoc 1 i 1]
      omega
  have := f 7 (by decide)
  omega

private theorem predecessor {x y : Nat} {j : Int}
    (a : cell x j=cell y j) (b : cell x (j+1)=cell y (j+1))
    (c : cell (x+1) j=cell (y+1) j) : cell x (j-1)=cell y (j-1) := by
  rw [cell_left, cell_left y,a,b,c]

private theorem fifth {x y : Nat} (h : ∀ t, t≤4 → same (row (x+t)) (row (y+t)))
    (l : ∀ t, t≤4 → cell (x+t) (-1)=cell (y+t) (-1)) : row (x+1)=row (y+1) := by
  have c (t : Nat) (v : t≤4) : cell (x+t) 0=cell (y+t) 0 := congrArg Prod.fst (h t v).1
  have l2 (t : Nat) (v : t≤3) : cell (x+t) (-2)=cell (y+t) (-2) :=
    predecessor (l t (by omega)) (c t (by omega)) (l (t+1) (by omega))
  have l3 (t : Nat) (v : t≤2) : cell (x+t) (-3)=cell (y+t) (-3) :=
    predecessor (l2 t (by omega)) (l t (by omega)) (l2 (t+1) (by omega))
  have l4 (t : Nat) (v : t≤1) : cell (x+t) (-4)=cell (y+t) (-4) :=
    predecessor (l3 t (by omega)) (l2 t (by omega)) (l3 (t+1) (by omega))
  have recov : ∀ a b c d : Bool, a=c → xor a b=xor c d → b=d := by decide
  have r3 (t : Nat) (v : t≤2) : cell (x+t) 3=cell (y+t) 3 :=
    recov _ _ _ _ (l3 _ v) (congrArg Prod.snd (h t (by omega)).1)
  have r4 (t : Nat) (v : t≤1) : cell (x+t) 4=cell (y+t) 4 :=
    recov _ _ _ _ (l4 _ v) (h t (by omega)).2
  have r2 (t : Nat) (v : t≤1) : cell (x+t) 2=cell (y+t) 2 :=
    predecessor (r3 t (by omega)) (r4 _ v) (r3 (t+1) (by omega))
  have r : cell x 1=cell y 1 := predecessor (r2 0 (by decide)) (r3 0 (by decide)) (r2 1 (by decide))
  have r1 : cell (x+1) 1=cell (y+1) 1 := by
    change rule (cell (x+0) 0) (cell x 1) (cell (x+0) 2) =
      rule (cell (y+0) 0) (cell y 1) (cell (y+0) 2)
    rw [c 0 (by decide),r,r2 0 (by decide)]
  unfold row
  rw [Row.mk.injEq]
  exact ⟨l4 _ (by decide),l3 _ (by decide),l2 _ (by decide),l _ (by decide),
    c _ (by decide),r1,r2 _ (by decide),r3 _ (by decide),r4 _ (by decide)⟩

/-- If the west neighbor first splits after five agreements and the
center keeps matching, an outer mirror splits within five ticks before
or four ticks after. No growth or bound on either age is needed. -/
theorem trigger {x y : Nat} (l : ∀ t, t≤4 → cell (x+t) (-1)=cell (y+t) (-1))
    (split : cell (x+5) (-1)≠cell (y+5) (-1))
    (c : ∀ t, t≤9 → center (x+t)=center (y+t)) :
    ∃ i, i≤9 ∧ (mirror 3 (x+i)≠mirror 3 (y+i) ∨ mirror 4 (x+i)≠mirror 4 (y+i)) := by
  apply Classical.byContradiction
  intro no
  have h (i : Nat) (q : i≤9) : same (row (x+i)) (row (y+i)) :=
    ⟨Prod.ext (c _ q) (Classical.byContradiction (fun f => no ⟨i,q,.inl f⟩)),
      Classical.byContradiction (fun f => no ⟨i,q,.inr f⟩)⟩
  have z := fifth (fun i q => h i (by omega)) l
  have t := stay (x:=fun i => row (x+1+i)) (y:=fun i => row (y+1+i))
    (fun i => ⟨cell (x+1+i) (-5),cell (x+1+i) 5,rfl⟩)
    (fun i => ⟨cell (y+1+i) (-5),cell (y+1+i) 5,rfl⟩)
    (fun i q => by rw [Nat.add_assoc,Nat.add_assoc];exact h _ (by omega)) z
  have left2 (i : Nat) (v : i≤3) : cell (x+i) (-2)=cell (y+i) (-2) :=
    predecessor (l i (by omega)) (c i (by omega)) (l (i+1) (by omega))
  have left3 : cell (x+3) (-3)=cell (y+3) (-3) := by
    change rule (row (x+2)).a (row (x+2)).b (row (x+2)).c =
      rule (row (y+2)).a (row (y+2)).b (row (y+2)).c
    change row (x+2)=row (y+2) at t
    rw [t]
  have west2 : cell (x+4) (-2)=cell (y+4) (-2) := by
    change rule (cell (x+3) (-3)) (cell (x+3) (-2)) (cell (x+3) (-1)) =
      rule (cell (y+3) (-3)) (cell (y+3) (-2)) (cell (y+3) (-1))
    rw [left3,left2 3 (by decide),l 3 (by decide)]
  apply split
  change rule (cell (x+4) (-2)) (cell (x+4) (-1)) (center (x+4)) =
    rule (cell (y+4) (-2)) (cell (y+4) (-1)) (center (y+4))
  rw [west2,l 4 (by decide),c 4 (by decide)]
end Ruliology.CellularAutomata.Rule30Orbit.Outer
