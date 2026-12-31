module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Certificates.MirrorPairs

/-!
# A rank on pairs of nine-cell rows with equal mirror comparisons

A mirror comparison is the XOR of the two cells at the same distance on
both sides of the middle cell. Compare two nine-cell rows with equal
comparisons at the distances 1, 2, 3 and 4. A checked rank on these
16,384 pairs cannot increase along a step of Rule 30 that keeps the
comparisons equal, for any cells outside the rows (`step`). If the rank
stays the same, the middle cell and its left neighbor either agree in
both rows or the first row follows the map `follow`.

`Rule30MirrorRecovery` and `Rule30MirrorSums` build on these rows. That
the four comparisons of one column do not all become periodic is a case
of `Rule30FoldPairs.triple`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MirrorPairs

open Ruliology.CellularAutomata Rule30Jen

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

def middle (x : Row) := (xor x.d x.f, xor x.c x.g, xor x.b x.h)

def outer (x : Row) := xor x.a x.i

def same (x y : Row) : Prop := middle x = middle y ∧ outer x = outer y

/-- For a pair with identical readings, the XOR word is a palindrome.
Its first five bits determine its last four. -/
def partner (x : Row) (m : Nat) : Row :=
  let a := m.testBit 0
  let b := m.testBit 1
  let c := m.testBit 2
  let d := m.testBit 3
  let e := m.testBit 4
  ⟨xor x.a a, xor x.b b, xor x.c c, xor x.d d, xor x.e e, xor x.f d,
    xor x.g c, xor x.h b, xor x.i a⟩

open Ruliology.CellularAutomata.Rule30Certificates.MirrorPairs

/-- Rank of a pair with equal observations. The first word uses the low
nine address bits. The low five bits of the XOR supply the rest. -/
def rank (x y : Row) : Nat :=
  let u := pack x
  (table >>> (5 * (u + 512 * ((u ^^^ pack y) % 32)))) % 32

def follow (n : Nat) : Nat :=
  match n with
  | 170 => 170 | 341 => 341
  | 34 => 375 | 375 => 273 | 273 => 443 | 443 => 136
  | 136 => 477 | 477 => 68 | 68 => 238 | 238 => 34
  | _ => 0

/-- Every retained edge either descends or has a constrained update. -/
def legal (x y u v : Row) : Bool :=
  let r := rank x y
  let s := rank u v
  decide (s < r) || ((s == r) &&
    (if r == 11 then x.d == y.d && x.e == y.e else pack u == follow (pack x)))

def both (p : Bool → Bool) : Bool := p false && p true

def check (i m : Nat) : Bool :=
  let x := read i
  let y := partner x m
  if middle (tick x false false) == middle (tick y false false) then
    both fun a => both fun b => both fun c => both fun d =>
      let u := tick x a b
      let v := tick y c d
      outer u != outer v || legal x y u v
  else true

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allN p n

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem verified : allN (fun i => allN (check i) 32) 512 = true := by decide +kernel

theorem allN_get {p : Nat → Bool} {n : Nat} (h : allN p n = true) (i : Nat)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)

theorem both_get {p : Bool → Bool} (h : both p = true) (x : Bool) : p x = true := by
  rw [both, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

theorem encoding (x : Row) : pack x < 512 ∧ read (pack x) = x := by
  have tab : ∀ a b c d e f g h i, let u : Row := ⟨a,b,c,d,e,f,g,h,i⟩
    pack u < 512 ∧ read (pack u) = u := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _

theorem represent (x y : Row) (h : same x y) : ∃ m, m < 32 ∧ partner x m = y := by
  let q : Row := ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d, xor x.e y.e,
    false, false, false, false⟩
  refine ⟨pack q, ?_, ?_⟩
  · exact (by decide : ∀ a b c d e, pack ⟨a,b,c,d,e,false,false,false,false⟩ < 32) _ _ _ _ _
  have recover : ∀ a b c d : Bool, xor a b = xor c d → xor b (xor a c) = d := by decide
  have cancel : ∀ a b : Bool, xor a (xor a b) = b := by decide
  have r := (encoding q).2
  simp only [read, q, Row.mk.injEq] at r
  simp only [same, middle, outer, Prod.mk.injEq] at h
  obtain ⟨ra,rb,rc,rd,re,_⟩ := r
  obtain ⟨⟨hd,hc,hb⟩,ha⟩ := h
  simp only [partner, q, ra, rb, rc, rd, re, cancel, recover _ _ _ _ ha,
    recover _ _ _ _ hb, recover _ _ _ _ hc, recover _ _ _ _ hd]

theorem step (x y : Row) (a b c d : Bool) (h : same x y)
    (h' : same (tick x a b) (tick y c d)) : legal x y (tick x a b) (tick y c d) = true := by
  obtain ⟨m,hm,rfl⟩ := represent x y h
  have e := encoding x
  have g := allN_get (allN_get verified (pack x) e.1) m hm
  have mid : middle (tick x false false) = middle (tick (partner x m) false false) := h'.1
  simp only [check, e.2, mid, BEq.rfl, ite_true] at g
  have ok := both_get (both_get (both_get (both_get g a) b) c) d
  simpa only [h'.2, bne_self_eq_false, Bool.false_or] using ok

end Ruliology.CellularAutomata.Rule30MirrorPairs
