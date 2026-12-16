module

public import Ruliology.CellularAutomata.Rule30Orbit.WestTree

/-!
# Rule 30 orbit comparisons — Relay

Transport local differences to temporal readings via the Rule 30 XOR.
Use these readings to count distinct phase classes and derive sufficient
conditions in terms of weighted trees and black runs.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Desert
open Rule30Jen Coupled

def tile (x : Nat) (p : Int) := x.testBit ((-p-1)%6).toNat

def Goes (x y : Nat) : Prop := ∀ p,
  rule (tile x (p-1)) (tile x p) (tile x (p+1)) = tile y p

private theorem period_reduce (x : Nat) (p a : Int) : tile x (p+a)=tile x (p%6+a) := by
  unfold tile
  rw [show (-(p+a)-1)%6=(-(p%6+a)-1)%6 by omega]

def Test (x y : Nat) := ∀ k : Fin 6,
    rule (tile x ((k.val:Int)-1)) (tile x (k.val:Int)) (tile x ((k.val:Int)+1)) = tile y k.val

theorem reduce (x y : Nat) (h : Test x y) : Goes x y := by
  intro p
  have e := h ⟨(p%6).toNat,by omega⟩
  dsimp only at e
  rw [show ((p%6).toNat:Int)=p%6 by omega] at e
  have center (v) : tile v p=tile v (p%6) := by simpa using period_reduce v p 0
  rw [show p-1=p+(-1) by omega,period_reduce x p (-1),center x,period_reduce x p 1,center y]
  exact e

def pattern : Nat → Nat
  | 0 => 50
  | 1 => 46
  | 2 => 40
  | 3 => 45
  | 4 => 9
  | 5 => 63
  | _ => 0

theorem step (t : Nat) : Goes (pattern t) (pattern (t+1)) := by
  apply reduce
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ 6≤t by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals first | (unfold Test; decide +kernel) | skip
  have e : ∀ s, 6≤s → pattern s=0 := by
    intro s hs
    rw [show s=s-6+6 by omega]; rfl
  rw [e _ h,e _ (by omega)]
  unfold Test; decide +kernel

def cut (n : Nat) (p : Int) :=
  if -(n:Int)-3≤p ∧ p≤(n:Int)+3 then tile 50 p else false

theorem finite (n : Nat) (p : Int) (h : p< -(n:Int)-3 ∨ (n:Int)+3<p) : cut n p=false := by
  unfold cut; split <;> first | rfl | omega

theorem window (n t : Nat) (p : Int) (lo : -(n:Int)-3+t≤p)
    (hi : p≤(n:Int)+3-t) : evolve (cut n) t p = tile (pattern t) p := by
  induction t generalizing p with
  | zero => simp [evolve,cut,pattern,show -(n:Int)-3≤p ∧ p≤(n:Int)+3 by omega]
  | succ t ih =>
    simp only [evolve]
    rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
    exact step t p

def digits (f : Int → Bool) :=
  (f (-1)).toNat + 2*(f (-2)).toNat + 4*(f (-3)).toNat

def west3 (n t : Nat) := digits (evolve (cut n) t)

def seen : Nat → Nat
  | 0 => 2
  | 1 => 6
  | 2 => 0
  | 3 => 5
  | 4 => 1
  | 5 => 7
  | _ => 0

theorem readings {n t : Nat} (h : t≤n) : west3 n t = seen t := by
  unfold west3 digits
  rw [window _ _ _ (by omega) (by omega),window _ _ _ (by omega) (by omega),
    window _ _ _ (by omega) (by omega)]
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ 6≤t by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|h'
  all_goals first | rfl | skip
  rw [show t=t-6+6 by omega,show pattern (t-6+6)=0 from rfl,show seen (t-6+6)=0 from rfl]; decide

theorem desert (n : Nat) (large : 6≤n) :
    (∀ b<4, ∃ t≤5, west3 n t %4=b) ∧
    (∀ i j, i≤n → j≤n → (west3 n i=2 ∧ west3 n j=6 ↔ i=0 ∧ j=1)) ∧
    (∀ t, 6≤t → t≤n → west3 n t=0) := by
  refine ⟨?_,?_,?_⟩
  · intro b hb
    rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨2,by decide,by rw [readings (by omega)]; rfl⟩
    · exact ⟨3,by decide,by rw [readings (by omega)]; rfl⟩
    · exact ⟨0,by decide,by rw [readings (by omega)]; rfl⟩
    · exact ⟨5,by decide,by rw [readings (by omega)]; rfl⟩
  · intro i j hi hj
    rw [readings hi,readings hj]
    have aux (k : Nat) : (seen k=2 ↔ k=0) ∧ (seen k=6 ↔ k=1) := by
      rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ 6≤k by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl|h
      all_goals first | decide | skip
      rw [show k=k-6+6 by omega, show seen (k-6+6)=0 from rfl]
      omega
    rw [(aux i).1,(aux j).2]
  · intro t lo hi
    rw [readings hi,show t=t-6+6 by omega]; rfl

end Ruliology.CellularAutomata.Rule30Orbit.Desert

/-!
Three western cells and the western neighbor one tick later give a
test for the next four center readings, beginning at the current tick.
No eastern cell is used by the test.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.Local
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity WestTree

abbrev Clock := Bool × Bool × Bool × Bool
def val (c : Clock) : Nat := c.1.toNat + 2*c.2.1.toNat + 4*c.2.2.1.toNat + 8*c.2.2.2.toNat
def clk (t : Nat) : Clock := (center t,center (t+1),center (t+2),center (t+3))
def west (t : Nat) : Clock := (cell t (-1),cell t (-2),cell t (-3),cell (t+1) (-1))
def drive (a : Clock) := xor (xor a.1 a.2.1) a.2.2.2
def bin (a : Clock) := a.1.toNat + 2*a.2.1.toNat + 4*a.2.2.1.toNat
def trit (a : Clock) : Nat := if a.1 then 1+a.2.1.toNat else 0

/-- Bit j records whether the center can spell j, least significant bit first. -/
def codes : Nat → Nat
  | 0 => 0x1949
  | 1 => 0x2704
  | 2 => 0x9104
  | 3 => 0x4232
  | 4 => 0x4919
  | 5 => 0x0427
  | 6 => 0x0491
  | _ => 0x3242

def hit (x c : Clock) : Bool :=
  (codes (bin x)).testBit (val c) && (drive x == (c.1 && c.2.1))

def cone (z y x c a b d : Bool) : Clock :=
  let l := rule y x c
  let r := rule c a b
  let m := rule x c a
  (c,m,rule l m r,rule (rule (rule z y x) l m) (rule l m r) (rule m r (rule a b d)))

private theorem check : ∀ z y x c a b d : Bool,
    hit (x,y,z,rule y x c) (cone z y x c a b d)=true := by decide +kernel

theorem sound (t : Nat) : hit (west t) (clk t) = true :=
  check (cell t (-3)) (cell t (-2)) (cell t (-1)) (cell t 0) (cell t 1) (cell t 2) (cell t 3)

theorem center_drive (t : Nat) : drive (west t) = (center t && center (t+1)) :=
  by have h := sound t; simp only [hit,Bool.and_eq_true,beq_iff_eq] at h; exact h.2

theorem tag_omit (c : Clock) : ∃ x, x≤2 ∧ ∀ a, hit a c = true → trit a ≠ x := by
  let x : Nat := if c.1 then (if c.2.1 then 1 else 0) else
    if c.2.2.1 then 1 else 2
  have all : ∀ b d e f i j k m : Bool,
      hit (i,j,k,m) (b,d,e,f)=true →
      trit (i,j,k,m) ≠ (if b then (if d then 1 else 0) else if e then 1 else 2) := by
    decide +kernel
  refine ⟨x,?_,fun a => all c.1 c.2.1 c.2.2.1 c.2.2.2 a.1 a.2.1 a.2.2.1 a.2.2.2⟩
  dsimp [x]; split <;> split <;> decide

def clash (a b : Clock) : Bool :=
  (drive a != drive b) || ((codes (bin a) &&& codes (bin b)) == 0)

theorem no_clash {a b c : Clock} (ha : hit a c = true) (hb : hit b c = true) :
    clash a b = false := by
  simp only [hit,Bool.and_eq_true,beq_iff_eq] at ha hb
  have diff : codes (bin a) &&& codes (bin b) ≠ 0 := by
    intro e
    have u := congrArg (fun n : Nat => n.testBit (val c)) e
    simp [Nat.testBit_and,ha.1,hb.1] at u
  simp [clash,ha.2,hb.2,diff]

def Conflict (i j : Nat) : Prop :=
  ∃ k, clash (west (i+k)) (west (j+k)) = true

theorem separates {i j : Nat} (h : Conflict i j) : ¬ Same i j := by
  rintro e
  obtain ⟨k,eq⟩ := h
  have a : clk (i+k) = clk (j+k) := by
    unfold Same at e
    simp only [clk,Nat.add_assoc,e]
  have b := sound (i+k)
  rw [a] at b
  rw [no_clash b (sound _)] at eq
  contradiction

/-- Each pair may have its own later detection time. -/
theorem pull {i j n : Nat} (h : Conflict (i+n) (j+n)) : Conflict i j := by
  obtain ⟨k,c⟩ := h
  exact ⟨n+k,by simpa only [Nat.add_assoc] using c⟩

end Ruliology.CellularAutomata.Rule30Orbit.Local

namespace Ruliology.CellularAutomata.Rule30Orbit.Merge
open Rule30Jen Coupled Local
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The western part has length seven. The eastern part includes the
center and is 42-periodic from position 12. -/
def row (x r : Nat) (p : Int) : Bool :=
  if p < -7 then false else if p < 0 then x.testBit (-p-1).toNat
  else if p < 12 then r.testBit p.toNat else r.testBit (12+(p.toNat-12)%42)

theorem vac (x r n : Nat) (p : Int) (h : p < -7-(n:Int)) :
    evolve (row x r) n p = false := by
  induction n generalizing p with
  | zero => simp [evolve,row,show p < -7 by omega]
  | succ n ih =>
    simp only [evolve]
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem east (x r n : Nat) (p : Int) (h : 12+(n:Int)≤p) :
    evolve (row x r) n (p+42) = evolve (row x r) n p := by
  induction n generalizing p with
  | zero =>
    have e : ((p+42).toNat-12)%42=(p.toNat-12)%42 := by omega
    simp [evolve,row,e,show ¬p+42< -7 by omega,show ¬p< -7 by omega,
      show ¬p+42<0 by omega,show ¬p<0 by omega,show ¬p+42<12 by omega,show ¬p<12 by omega]
  | succ n ih =>
    simp only [evolve]
    rw [show p+42-1=p-1+42 by omega,show p+42+1=p+1+42 by omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def Check (x r y s : Nat) :=
  (∀ p : Fin 67, evolve (row x r) 3 ((p.val:Int)-10) = evolve (row y s) 3 ((p.val:Int)-10)) ∧
  (∀ i : Fin 3, evolve (row x r) i.val 0 = evolve (row y s) i.val 0)

theorem merge3 {x r y s : Nat} (ok : Check x r y s) :
    evolve (row x r) 3 = evolve (row y s) 3 := by
  funext p
  have all : ∀ m : Nat, ∀ q : Int, q≤m → evolve (row x r) 3 q = evolve (row y s) 3 q := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro q hq
      by_cases low : q < -10
      · rw [vac _ _ _ _ (by omega), vac _ _ _ _ (by omega)]
      by_cases high : 57≤q
      · have e1 := east x r 3 (q-42) (by omega)
        have e2 := east y s 3 (q-42) (by omega)
        rw [show q-42+42=q by omega] at e1 e2
        exact e1.trans ((ih (m-42) (by omega) (q-42) (by omega)).trans e2.symm)
      · have e := ok.1 ⟨(q+10).toNat,by omega⟩
        simpa only [show ((q+10).toNat:Int)-10=q by omega] using e
  exact all p.toNat p (by omega)

def Agrees (f g : Int → Bool) := ∀ n, evolve f n 0 = evolve g n 0
def Extends (f : Int → Bool) (x : Nat) :=
  ∀ p, p<0 → f p = if p < -7 then false else x.testBit (-p-1).toNat
def Join (x y : Nat) := ∃ f g, Extends f x ∧ Extends g y ∧ Agrees f g ∧ evolve f 3=evolve g 3

theorem realize {x r y s : Nat} (ok : Check x r y s) : Join x y := by
  have late : ∀ t, evolve (row x r) (3+t) = evolve (row y s) (3+t) := by
    intro t
    induction t with
    | zero => exact merge3 ok
    | succ t ih =>
      funext p
      rw [←Nat.add_assoc,evolve,evolve,ih]
  refine ⟨row x r,row y s,?_,?_,?_,merge3 ok⟩
  · intro p hp; simp [row,hp]
  · intro p hp; simp [row,hp]
  · intro n
    by_cases early : n<3
    · exact ok.2 ⟨n,early⟩
    · simpa only [show 3+(n-3)=n by omega] using congrFun (late (n-3)) 0

theorem pairs : Join 84 65 ∧ Join 84 86 ∧ Join 84 99 ∧
    Join 65 86 ∧ Join 65 99 ∧ Join 86 99 := by
  refine ⟨realize (r:=0x3ff0ffc3ff0ff0) (s:=0x387fe1ff87fe12) ?_,
    realize (r:=0xffc3ff0ffc248) (s:=0x3e1ff87fe1fe1c) ?_,
    realize (r:=0x3ffffffffffffc) (s:=0x2) ?_,
    realize (r:=0x3ff0ffc3ff000) (s:=0x3f87fe1ff87f0e) ?_,
    realize (r:=0x30ffc3ff0ffc49) (s:=0x3fe1ff87fe1f87) ?_,
    realize (r:=0x9249249249248) (s:=0x3ffffffffffffe) ?_⟩ <;>
    unfold Check <;> decide +kernel

def mark (f : Int → Bool) : Clock := (f (-1),f (-2),f (-3),evolve f 1 (-1))

theorem absent (f g : Int → Bool) (e : Agrees f g) :
    hit (mark f) (evolve g 0 0,evolve g 1 0,evolve g 2 0,evolve g 3 0) = true := by
  rw [←e,←e,←e,←e]
  have ok : ∀ z y x c a b d : Bool,
      hit (x,y,z,rule y x c) (cone z y x c a b d)=true := by decide +kernel
  exact ok (f (-3)) (f (-2)) (f (-1)) (f 0) (f 1) (f 2) (f 3)

theorem no_triple {f g h : Int → Bool} (hf : Extends f 84) (hg : Extends g 65)
    (hh : Extends h 99) (e : Agrees f g) (d : Agrees h g) : False := by
  let c : Clock := (g 0,evolve g 1 0,evolve g 2 0,evolve g 3 0)
  have tf : trit (mark f)=0 := by
    unfold trit mark
    rw [hf (-1) (by decide)]
    rfl
  have tg : trit (mark g)=1 := by
    unfold trit mark
    rw [hg (-1) (by decide),hg (-2) (by decide)]
    rfl
  have th : trit (mark h)=2 := by
    unfold trit mark
    rw [hh (-1) (by decide),hh (-2) (by decide)]
    rfl
  obtain ⟨x,hx,omit'⟩ := tag_omit c
  have a := omit' _ (absent f g e)
  have b := omit' _ (absent g g (fun _ => rfl))
  have l := omit' _ (absent h g d)
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Merge

namespace Ruliology.CellularAutomata.Rule30Orbit.Parity
open Rule30Jen Rule30Prize Local

def F (s : Nat → Bool) (t : Nat) := xor (xor (s t) (s (t+1))) (s (t+3))
def Delta (s : Nat → Bool) (k t : Nat) := xor (s t) (s (t+k))

def Forced (A : Nat) (s : Nat → Bool) :=
  ∀ i, A≤i → (bin (west i)=2 → F s i=true) ∧ (bin (west i)=6 → F s i=false)

theorem marker (A : Nat) : Forced A center := by
  have ok : ∀ a b c d x y z q : Bool,
      hit (x,y,z,q) (a,b,c,d)=true →
      (bin (x,y,z,q)=2 → xor (xor a b) d=true) ∧
      (bin (x,y,z,q)=6 → xor (xor a b) d=false) := by decide +kernel
  intro i _
  exact ok _ _ _ _ _ _ _ _ (sound i)

theorem seven (s : Nat → Bool) (i : Nat) :
    Delta s 7 i = xor (xor (F s i) (F s (i+1))) (xor (F s (i+2)) (F s (i+4))) := by
  have id : ∀ a b c d e f g : Bool,
      xor a g = xor (xor (xor (xor a b) d) (xor (xor b c) e))
        (xor (xor (xor c d) f) (xor (xor e f) g)) := by decide
  exact id (s i) (s (i+1)) (s (i+2)) (s (i+3)) (s (i+4)) (s (i+5)) (s (i+7))

def Period (s : Nat → Bool) (a p : Nat) := ∀ t, a≤t → s (t+p) = s t
private theorem swap {f : Nat → Bool} {a p q : Nat}
    (h : Period (Delta f p) a q) : Period (Delta f q) a p := by
  intro i hi
  have k := h i hi
  unfold Delta at *
  rw [show i+p+q=i+q+p by omega]
  have id : ∀ x y z w : Bool, xor z w=xor x y → xor y w=xor x z := by decide
  exact id _ _ _ _ k

theorem from_filter {s : Nat → Bool} {a p : Nat} (h : Period (F s) a p) :
    Period s a (14*p) := by
  have g : Period (Delta s 7) a p := by
    intro i hi
    rw [seven,seven,show i+p+1=i+1+p by omega,show i+p+2=i+2+p by omega,
      show i+p+4=i+4+p by omega,h i hi,h (i+1) (by omega),h (i+2) (by omega),h (i+4) (by omega)]
  have k : Period (Delta s p) a (7*p) := by
    intro i hi
    rw [Nat.mul_comm 7]
    exact periodic_mul (swap g) p i hi
  intro i hi
  have e := periodic_mul (swap k) 7 i hi
  unfold Delta at e
  rw [show i+7*p+7*p=i+14*p by omega] at e
  exact (show ∀ x y z : Bool, xor y z=xor x y → z=x by decide) _ _ _ e

theorem filter_iff (s : Nat → Bool) :
    EventuallyPeriodic (F s) ↔ EventuallyPeriodic s := by
  constructor
  · rintro ⟨a,p,hp,h⟩
    exact ⟨a,14*p,by omega,from_filter h⟩
  · rintro ⟨a,p,hp,h⟩
    refine ⟨a,p,hp,fun i hi => ?_⟩
    unfold F
    rw [show i+p+1=i+1+p by omega,show i+p+3=i+3+p by omega,
      h i hi,h (i+1) (by omega),h (i+3) (by omega)]

def solve (v : Nat → Bool) : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => false
  | n+3 => xor (xor (solve v n) (solve v (n+1))) (v n)

theorem right_inverse (v : Nat → Bool) (i : Nat) : F (solve v) i = v i := by
  unfold F
  rw [solve]
  exact (show ∀ a b : Bool, xor a (xor a b)=b by decide) _ _

def Separated (A p : Nat) := ∀ i j, A≤i → A≤j → i%p=j%p →
    bin (west i)=2 → bin (west j)≠6

/-- Exact expressive limit of these partial linear equations. A periodic
completion is only a binary word. No spacetime extension is asserted. -/
theorem completion {A p : Nat} (h : Separated A p) :
    ∃ s, Period s 0 (14*p) ∧ Forced A s := by
  classical
  let v := fun k => decide (∃ i, A≤i ∧ i%p=k%p ∧ bin (west i)=2)
  have hv : Period v 0 p := by
    intro k _
    simp [v,Nat.add_mod_right]
  refine ⟨solve v,from_filter ?_,?_⟩
  · intro k _
    rw [right_inverse,right_inverse,hv k (by omega)]
  · intro j hj
    rw [right_inverse]
    constructor
    · intro e
      exact decide_eq_true ⟨j,hj,rfl,e⟩
    · intro e
      apply decide_eq_false
      rintro ⟨i,hi,same,a⟩
      exact h i j hi hj same a e

theorem necessary {A p : Nat} {s : Nat → Bool}
    (per : Period s A p) (f : Forced A s) : Separated A p := by
  have g : Period (F s) A p := by
    intro i hi
    unfold F
    rw [show i+p+1=i+1+p by omega,show i+p+3=i+3+p by omega,
      per i hi,per (i+1) (by omega),per (i+3) (by omega)]
  intro i j hi hj same a b
  have e1 := Nat.mod_add_div i p
  have e2 := Nat.mod_add_div j p
  rw [Nat.mul_comm p] at e1 e2
  have e : i+j/p*p=j+i/p*p := by omega
  have eq := periodic_mul g (j/p) i hi
  rw [e,periodic_mul g _ _ hj,(f i hi).1 a,(f j hj).2 b] at eq
  contradiction

theorem problem1_of_contacts
    (test : ∀ A p, 0<p → ¬Separated A p) : Rule30Prize.Problem1 := by
  rintro ⟨A,p,hp,per⟩
  exact test A p hp (necessary per (marker A))

end Ruliology.CellularAutomata.Rule30Orbit.Parity

namespace Ruliology.CellularAutomata.Rule30Orbit.Relay
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity WestTree Local
set_option maxHeartbeats 1800000

abbrev Group := Nat → Prop

/-- A group survives all local tests. The missing trit may change at each delay. -/
structure Clean (S : Group) : Prop where
  pairs : ∀ i, S i → ∀ j, S j → ¬ Conflict i j
  triples : ∀ k, ∃ x, x≤2 ∧ ∀ i, S i → trit (west (i+k)) ≠ x

theorem one_clock {S : Group} {r : Nat} (h : ∀ i, S i → Same i r) : Clean S := by
  constructor
  · intro i hi j hj e
    exact separates e (fun k => (h i hi k).trans (h j hj k).symm)
  · intro k
    obtain ⟨x,hx,ok⟩ := tag_omit (clk (r+k))
    refine ⟨x,hx,fun i hi => ok _ ?_⟩
    have eq := h i hi
    unfold Same at eq
    have e : clk (i+k)=clk (r+k) := by simp only [clk,Nat.add_assoc,eq]
    rw [←e]; exact sound _

def Common (i j d : Nat) := ∀ u<d, drive (west (i+u))=drive (west (j+u))

theorem before {i j : Nat} (ok : ¬ Conflict i j) (d : Nat) : Common i j d := by
  intro k _
  by_cases h : drive (west (i+k)) = drive (west (j+k))
  · exact h
  · exact False.elim (ok ⟨k,by simp [clash,h]⟩)

/-- If the injections match for w-1 ticks, horizontal words are
equivalent to the corresponding western head factors. -/
theorem view {i j w : Nat} (a : Common i j (w-1)) :
    low i w = low j w ↔ ∀ k<w, cell (i+k) (-1)=cell (j+k) (-1) := by
  let b := fun u => center u && center (u+1)
  have st (t : Nat) : leftInt t = drivenL (leftInt 0) b t := by
    simpa [b] using singleton_leftInt_eq_drivenL 0 t
  have e (k : Nat) (h : k+1<w) : b (i+k)=b (j+k) := by
    simpa only [b,center_drive] using a k (by omega)
  have f (t : Nat) : drivenParity (leftInt 0) b t = cell t (-1) := by
    rw [drivenParity,←st,testBit_leftInt]
    rfl
  unfold low
  rw [st i,st j,drivenL_mod_iff_parity_seg _ _ _ _ _ e,seg_eq_iff]
  simp only [f]

def pair (t : Nat) := (cell t (-1),cell t (-2))

/-- Exact transport. Equality of the two additional bits is preserved
and reflected at the western head after w ticks. -/
theorem transport {i j w : Nat} (a : Common i j (w+1)) (base : low i w = low j w) :
    low i (w+2) = low j (w+2) ↔ pair (i+w)=pair (j+w) := by
  have step (t : Nat) :
      cell (t+1) (-1)=xor (xor (cell t (-2)) (cell t (-1))) (drive (west t)) := by
    unfold drive west
    change _=xor (xor _ _) (xor (xor (cell t (-1)) (cell t (-2))) (cell (t+1) (-1)))
    cases cell t (-1) <;> cases cell t (-2) <;> cases cell (t+1) (-1) <;> rfl
  have old := (view (w:=w) (i:=i) (j:=j) (fun k _ => a k (by omega))).mp base
  rw [view (w:=w+2) (i:=i) (j:=j) (fun k _ => a k (by omega))]
  have e := a w (by omega)
  constructor
  · intro eq
    have f := eq w (by omega)
    have g := eq (w+1) (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc j,step,step,e,f] at g
    apply Prod.ext f
    change cell (i+w) (-2)=cell (j+w) (-2)
    have can : ∀ x y z q : Bool, xor (xor x z) q=xor (xor y z) q → x=y := by decide
    exact can _ _ _ _ g
  · intro eq k hk
    have f : cell (i+w) (-1)=cell (j+w) (-1) := congrArg Prod.fst eq
    have g : cell (i+w) (-2)=cell (j+w) (-2) := congrArg Prod.snd eq
    rcases (show k<w ∨ k=w ∨ k=w+1 by omega) with lt|rfl|rfl
    · exact old _ lt
    · exact f
    · rw [←Nat.add_assoc,←Nat.add_assoc j,step,step,e,f,g]

private theorem all_four (f : Four → Four) (inj : ∀ b c, f b=f c → b=c) (p : Four) :
    ∃ b, f b=p := by
  apply Classical.byContradiction
  intro hn
  have miss (b : Four) : f b ≠ p := fun eq => hn ⟨b,eq⟩
  let l : List Four := [(false,false),(false,true),(true,false),(true,true)]
  have nodup : (p :: l.map f).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro he
      obtain ⟨b,_,e⟩ := List.mem_map.mp he
      exact miss b e
    · apply List.pairwise_map.mpr
      exact (show l.Nodup by decide).imp (fun e q => e (inj _ _ q))
  have h := nodup.length_le_of_subset (l₂:=l) (by
    intro b _; rcases b with ⟨x,y⟩; cases x <;> cases y <;> decide)
  simp [l] at h

theorem relay {w x : Nat} {u : Four → Nat}
    (base : ∀ b, low (u b) w=x)
    (inj : ∀ b c, low (u b) (w+2)=low (u c) (w+2) → b=c) :
    (∃ b c k, k≤w ∧ drive (west (u b+k))≠drive (west (u c+k))) ∨
    (∀ z, z≤2 → ∃ b, trit (west (u b+w))=z) := by
  by_cases bad : ∃ b c k, k≤w ∧ drive (west (u b+k))≠drive (west (u c+k))
  · exact Or.inl bad
  right
  let f := fun b => pair (u b+w)
  have uniq (b c) (eq : f b=f c) : b=c := by
    have a : Common (u b) (u c) (w+1) := by
      intro k hk
      exact Classical.byContradiction (fun ne => bad ⟨b,c,k,by omega,ne⟩)
    exact inj b c ((transport a ((base b).trans (base c).symm)).mpr eq)
  intro z hz
  let p := (decide (0<z),decide (z=2))
  obtain ⟨b,hb⟩ := all_four f uniq p
  have first : cell (u b+w) (-1)=decide (0<z) := congrArg Prod.fst hb
  have second : cell (u b+w) (-2)=decide (z=2) := congrArg Prod.snd hb
  refine ⟨b,?_⟩
  simp only [trit,west,first,second]
  rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;> decide

theorem cannot_cover {S : Group} (ok : Clean S) {w x : Nat} {u : Four → Nat}
    (mem : ∀ b, S (u b)) (base : ∀ b, low (u b) w=x)
    (inj : ∀ b c, low (u b) (w+2)=low (u c) (w+2) → b=c) : False := by
  rcases relay base inj with ⟨b,c,k,hk,ne⟩|covers
  · exact ne (before (ok.pairs _ (mem b) _ (mem c)) (w+1) k (by omega))
  · obtain ⟨z,hz,miss⟩ := ok.triples w
    obtain ⟨b,e⟩ := covers z hz
    exact miss _ (mem b) e

end Ruliology.CellularAutomata.Rule30Orbit.Relay

namespace Ruliology.CellularAutomata.Rule30Orbit.Weights
open Rule30Jen Rule30Prize WestTree Local Relay
set_option maxHeartbeats 2500000
/- Weights are multiplicities. -/
open Classical in
noncomputable def mass (S : Group) (L : List Nat) :=
  (L.filter fun t => decide (S t)).length

def Cap (L : List Nat) (n : Nat) := ∀ S, Clean S → mass S L ≤ n

theorem zero_iff (S : Group) (L : List Nat) :
    mass S L=0 ↔ ¬∃ i∈L, S i := by
  classical
  simp [mass,List.eq_nil_iff_forall_not_mem]

theorem plus (S : Group) (L R : List Nat) :
    mass S (L++R) = mass S L + mass S R := by simp [mass]

theorem binary {L R : List Nat} {n m : Nat} (a : Cap L n) (b : Cap R m)
    (disjoint : ∀ i∈L, ∀ j∈R, Conflict i j) :
    Cap (L++R) (max n m) := by
  intro S ok
  rw [plus]
  have al := a S ok
  have br := b S ok
  by_cases z : mass S L=0
  · omega
  by_cases q : mass S R=0
  · omega
  rw [zero_iff,Classical.not_not] at z q
  obtain ⟨i,hi,ui⟩ := z
  obtain ⟨j,hj,uj⟩ := q
  exact False.elim (ok.pairs i ui j uj (disjoint i hi j hj))

/-- The delay need not be fixed at the node. It may depend on the
three particular leaves chosen for comparison. -/
def Triple (i j k : Nat) := ∃ d, ∀ z, z≤2 →
  trit (west (i+d))=z ∨ trit (west (j+d))=z ∨ trit (west (k+d))=z

theorem ternary {L R U : List Nat} {n m p : Nat} (a : Cap L n) (b : Cap R m)
    (c : Cap U p) (ban : ∀ i∈L, ∀ j∈R, ∀ k∈U, Triple i j k) :
    Cap (L++R++U) (max (n+m) (max (n+p) (m+p))) := by
  intro S ok
  rw [plus,plus]
  have al := a S ok
  have br := b S ok
  have cu := c S ok
  by_cases l : mass S L=0
  · omega
  by_cases r : mass S R=0
  · omega
  by_cases u : mass S U=0
  · omega
  rw [zero_iff,Classical.not_not] at l r u
  obtain ⟨i,hi,ui⟩ := l
  obtain ⟨j,hj,uj⟩ := r
  obtain ⟨k,hk,uk⟩ := u
  obtain ⟨d,all⟩ := ban i hi j hj k hk
  obtain ⟨z,hz,miss⟩ := ok.triples d
  rcases all z hz with x|x|x
  · exact False.elim (miss i ui x)
  · exact False.elim (miss j uj x)
  · exact False.elim (miss k uk x)

/-- Unbounded four-way height implies unbounded weighted separation. -/
theorem convert {S : Group} {h : Nat} (tree : Tree S h) :
    ∃ L : List Nat, (∀ i∈L, S i) ∧ L.length=4^h ∧ Cap L (3^h) := by
  classical
  induction h generalizing S with
  | zero =>
    obtain ⟨i,hi⟩ := tree
    refine ⟨[i],by simp [hi], rfl,fun Q _ => ?_⟩
    simp only [mass,List.filter_cons]
    split <;> simp
  | succ h ih =>
    obtain ⟨w,x,y,inj,sub⟩ := tree
    let L := fun b => Classical.choose (ih (sub b))
    have desc (b : Four) : (∀ i∈L b, Child S w x (y b) i) ∧
        (L b).length=4^h ∧ Cap (L b) (3^h) := Classical.choose_spec (ih (sub b))
    let a : Four := (false,false)
    let b : Four := (false,true)
    let c : Four := (true,false)
    let d : Four := (true,true)
    refine ⟨L a ++ L b ++ L c ++ L d,?_,?_,?_⟩
    · intro i hi
      simp only [List.mem_append] at hi
      rcases hi with ((s|s)|s)|s
      · exact ((desc a).1 _ s).1
      · exact ((desc b).1 _ s).1
      · exact ((desc c).1 _ s).1
      · exact ((desc d).1 _ s).1
    · simp only [List.length_append,(desc a).2.1,(desc b).2.1,(desc c).2.1,(desc d).2.1]
      rw [Nat.pow_succ]; omega
    · intro Q ok
      have miss : ∃ j, mass Q (L j)=0 := by
        apply Classical.byContradiction
        intro neg
        have hit' (j : Four) : ∃ t∈L j, Q t :=
          Classical.byContradiction (fun hn => neg ⟨j,(zero_iff Q _).mpr hn⟩)
        let u := fun j => Classical.choose (hit' j)
        have pick (j : Four) : u j ∈ L j ∧ Q (u j) := Classical.choose_spec (hit' j)
        have props (j : Four) := (desc j).1 _ (pick j).1
        apply cannot_cover (u:=u) (w:=w) (x:=x) ok (fun j => (pick j).2)
          (fun j => (props j).2.1)
        intro i j e
        exact inj i j ((props i).2.2.symm.trans (e.trans (props j).2.2))
      rw [plus,plus,plus,Nat.pow_succ]
      have ma := (desc a).2.2 Q ok
      have mb := (desc b).2.2 Q ok
      have mc := (desc c).2.2 Q ok
      have md := (desc d).2.2 Q ok
      obtain ⟨⟨p,q⟩,zero⟩ := miss
      have zz : mass Q (L a)=0 ∨ mass Q (L b)=0 ∨ mass Q (L c)=0 ∨ mass Q (L d)=0 := by
        cases p <;> cases q
        · exact Or.inl zero
        · exact Or.inr (Or.inl zero)
        · exact Or.inr (Or.inr (Or.inl zero))
        · exact Or.inr (Or.inr (Or.inr zero))
      omega

def Palette (N : Nat) := ∃ f : Nat → Nat, (∀ i, f i<N) ∧
  ∀ r, Clean (fun i => f i=r)

theorem weighted_bound {N n : Nat} {L : List Nat} (color : Palette N)
    (cap : Cap L n) : L.length≤N*n := by
  classical
  obtain ⟨f,small,ok⟩ := color
  have bound (m : Nat) : mass (fun i => f i<m) L ≤ m*n := by
    induction m with
    | zero => simp [mass]
    | succ m ih =>
      have split (Z : List Nat) :
          mass (fun i => f i<m+1) Z = mass (fun i => f i<m) Z +
          mass (fun i => f i=m) Z := by
        induction Z with
        | nil => simp [mass]
        | cons i Z step =>
          unfold mass at *
          dsimp only at step
          simp only [List.filter_cons,decide_eq_true_eq]
          split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
      rw [split,Nat.succ_mul]
      exact Nat.add_le_add ih (cap _ (ok m))
  have h := bound N
  simp [mass,small] at h
  have e : L.filter (fun _ => true) = L := List.filter_eq_self.mpr fun i _ => rfl
  rw [e] at h
  exact h

theorem clock_palette {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t) :
    Palette (T+P) := by
  let f := fun t => if t<T then t else T+(t-T)%P
  refine ⟨f,fun i => ?_,fun r => one_clock (r:=r) ?_⟩
  · have lt := Nat.mod_lt (i-T) hp
    dsimp [f];split <;> omega
  · intro i hi
    change f i=r at hi
    subst r
    dsimp [f]; split
    · exact fun _ => rfl
    · rename_i h
      intro k
      have hi := Nat.mod_add_div (i-T) P
      rw [Nat.mul_comm P] at hi
      rw [show i+k=T+(i-T)%P+k+(i-T)/P*P by omega]
      exact periodic_mul per _ _ (by omega)

def Growth := ∀ N, ∃ L n, Cap L n ∧ N*n<L.length

theorem problem1_of_growth (g : Growth) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨L,n,c,e⟩ := g (T+P)
  exact Nat.not_lt_of_ge (weighted_bound (clock_palette hp per) c) e

end Ruliology.CellularAutomata.Rule30Orbit.Weights

namespace Ruliology.CellularAutomata.Rule30Orbit.Arithmetic
open Rule30Jen Rule30Prize WestTree Local Relay Weights

def Late (T P r t : Nat) := T ≤ t ∧ t%P=r

/-- Two or three actual ages. Measurements take place at those ages,
with no delay variable and no requirement to agree on a long prefix. -/
def Bad (T P : Nat) :=
  ∃ r, (∃ i j, Late T P r i ∧ Late T P r j ∧ clash (west i) (west j) = true) ∨
    (∀ z, z≤2 → ∃ i, Late T P r i ∧ trit (west i)=z)

def Reach := ∀ T P, 0<P → Bad T P

theorem same_mod {T P i j : Nat} (per : ∀ t, T≤t → center (t+P)=center t)
    (hi : T≤i) (hj : T≤j) (eq : i%P=j%P) : Same i j := by
  intro k
  have e1 := Nat.mod_add_div i P
  have e2 := Nat.mod_add_div j P
  rw [Nat.mul_comm P] at e1 e2
  have e : i+k+j/P*P=j+k+i/P*P := by omega
  rw [←periodic_mul per (j/P) (i+k) (by omega),e,periodic_mul per _ _ (by omega)]

theorem problem1_of_reach (test : Reach) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨r,fail⟩ := test T P hp
  have eq : ∀ i, Late T P r i → ∀ j, Late T P r j → Same i j :=
    fun _ a _ b => same_mod per a.1 b.1 (a.2.trans b.2.symm)
  rcases fail with ⟨i,j,hi,hj,b⟩ | tags
  · exact separates ⟨0,b⟩ (eq i hi j hj)
  · obtain ⟨u,hu,_⟩ := tags 0 (by decide)
    have g := one_clock (S:=Late T P r) (r:=u) (fun i hi => eq i hi u hu)
    obtain ⟨z,small,miss⟩ := g.triples 0
    obtain ⟨i,hi,e⟩ := tags z small
    exact miss i hi e

theorem palette_of_no_bad {T P : Nat} (hp : 0<P) (h : ¬Bad T P) : Palette (T+P) := by
  let f := fun i => if i<T then i else T+i%P
  refine ⟨f,fun i => ?_,fun r => ?_⟩
  · have := Nat.mod_lt i hp
    dsimp [f];split <;> omega
  by_cases early : r<T
  · apply one_clock (r:=r)
    intro i hi
    change f i=r at hi
    dsimp [f] at hi
    have e : i=r := by split at hi <;> omega
    subst i;exact fun _ => rfl
  have shift (i : Nat) (hi : f i=r) (k : Nat) : Late T P ((r-T+k)%P) (i+k) := by
    dsimp [f] at hi
    have lt : i≥T ∧ i%P=r-T := by split at hi <;> omega
    refine ⟨by omega,?_⟩
    rw [←lt.2,Nat.mod_add_mod]
  constructor
  · rintro i hi j hj ⟨k,conf⟩
    exact h ⟨_,Or.inl ⟨_,_,shift i hi k,shift j hj k,conf⟩⟩
  · intro k
    apply Classical.byContradiction
    intro none
    apply h
    refine ⟨(r-T+k)%P,Or.inr ?_⟩
    intro z hz
    apply Classical.byContradiction
    intro miss
    exact none ⟨z,hz,fun i hi e => miss ⟨_,shift i hi k,e⟩⟩

theorem growth_implies_reach (g : Growth) : Reach := by
  intro T P hp
  apply Classical.byContradiction
  intro h
  obtain ⟨L,n,b,large⟩ := g (T+P)
  exact Nat.not_lt_of_ge (weighted_bound (palette_of_no_bad hp h) b) large

theorem trees_imply_growth (tr : ∀ h, Tree (fun _ => True) h) : Growth := by
  have gain (h : Nat) : (h+3)*3^h ≤ 3*4^h := by
    induction h with
    | zero => decide
    | succ h ih =>
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc 3,Nat.mul_comm (3^h),←Nat.mul_assoc]
      have b := Nat.mul_le_mul_right (3^h) (show (h+1+3)*3≤4*(h+3) by omega)
      rw [Nat.mul_assoc 4] at b
      omega
  intro n
  obtain ⟨L,_,a,b⟩ := Weights.convert (tr (3*n))
  refine ⟨L,_,b,?_⟩
  rw [a]
  have e := gain (3*n)
  rw [Nat.add_mul,Nat.mul_assoc] at e
  have pos := Nat.pow_pos (n:=3*n) (by decide : 0<3)
  omega

/-- A phase of any proposed period can be tested using only a pair
or a triple of western observations, if the old tree criterion holds. -/
theorem trees_imply_reach (tr : ∀ h, Tree (fun _ => True) h) : Reach :=
  growth_implies_reach (trees_imply_growth tr)

end Ruliology.CellularAutomata.Rule30Orbit.Arithmetic

namespace Ruliology.CellularAutomata.Rule30Orbit.Depth
open Rule30Jen Rule30Prize WestTree Local Relay Arithmetic Rule30DrivenLeftComplexity
set_option maxHeartbeats 2000000

def Fork (i j w : Nat) := low i w = low j w ∧ low i (w+1) ≠ low j (w+1)
def Has (T P z w : Nat) := ∃ i j, T≤i ∧ T≤j ∧ (i+w)%P=z ∧ (j+w)%P=z ∧ Fork i j w

theorem truncate {i j w m : Nat} (le : w≤m) (eq : low i m=low j m) :
    low i w=low j w := by
  have d := Nat.pow_dvd_pow 2 le
  unfold low at *
  rw [←Nat.mod_mod_of_dvd (leftInt i) d,eq,Nat.mod_mod_of_dvd _ d]

theorem different {i j : Nat} (lt : i<j) : low i j ≠ low j j := by
  have hi : leftInt i < 2^j := Nat.lt_of_lt_of_le (sumBits_lt _ i)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hj : leftInt j < 2^j := sumBits_lt _ _
  unfold low
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
  intro e
  have h := congrArg (fun n : Nat => n.testBit (j-1)) e
  simp only [testBit_leftInt,show -((j-1+1 : Nat):Int) = -(j:Int) by omega,
    cell_left_edge,cell_eq_false_of_lt i (-(j:Int)) (by omega)] at h
  contradiction

theorem first {i j w : Nat} (lt : i<j) (base : low i w=low j w) :
    ∃ d, w≤d ∧ d<j ∧ Fork i j d := by
  have ne := different lt
  have small : w<j := by
    apply Classical.byContradiction
    intro h
    exact ne (truncate (by omega) base)
  apply Classical.byContradiction
  intro none
  have eq (n : Nat) (h : w≤n) (b : n≤j) : low i n=low j n := by
    induction n with
    | zero => exact truncate (by omega) base
    | succ n ih =>
      by_cases u : n<w
      · exact truncate (by omega) base
      · exact Classical.byContradiction (fun e => none ⟨n,by omega,by omega,ih (by omega) (by omega),e⟩)
  exact ne (eq j (by omega) (by omega))

private theorem mapped {l : List Nat} {f : Nat → Nat}
    (inj : ∀ x∈l, ∀ y∈l, f x=f y → x=y) (ok : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp ok
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact u ((inj x (by simp [hx]) a (by simp) e) ▸ hx)
    · exact ih (fun x hx y hy => inj _ (by simp [hx]) _ (by simp [hy])) v

theorem deep (T P w : Nat) (hp : 0<P) :
    ∃ i j d, T≤i ∧ i<j ∧ j≤T+2^w*P ∧ i%P=T%P ∧ j%P=T%P ∧ w≤d ∧ d<j ∧ Fork i j d := by
  let f := fun k => low (T+k*P) w
  let l := List.range (2^w+1)
  have dupe : ∃ a∈l, ∃ b∈l, a<b ∧ f a=f b := by
    apply Classical.byContradiction
    intro h
    have nd : (l.map f).Nodup := by
      apply mapped
      · intro a ha b hb eq
        rcases Nat.lt_trichotomy a b with u|u|u
        · exact False.elim (h ⟨a,ha,b,hb,u,eq⟩)
        · exact u
        · exact False.elim (h ⟨b,hb,a,ha,u,eq.symm⟩)
      · exact List.nodup_range
    have len := nodup_length_le_cover (cov:=List.range (2^w)) nd (by
      intro x hx
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide : 0<2))))
    simp [l] at len; omega
  obtain ⟨a,_,b,hb,lt,e⟩ := dupe
  have small : b≤2^w := Nat.le_of_lt_succ (List.mem_range.mp hb)
  have h : T+a*P<T+b*P := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hp) _
  obtain ⟨d,x,y,z⟩ := first h e
  exact ⟨_,_,d,by omega,h,Nat.add_le_add_left (Nat.mul_le_mul_right P small) _,
    Nat.add_mul_mod_self_right _ _ _,Nat.add_mul_mod_self_right _ _ _,x,y,z⟩



def Lost (T P z w : Nat) := Has T P z w ∧ ¬Has (T+1) P z w

private theorem alone {T P z w : Nat} (h : Lost T P z w) :
    z=(T+w)%P ∧ ∃ j, T<j ∧ (j+w)%P=z ∧ Fork T j w := by
  obtain ⟨⟨i,j,hi,hj,ei,ej,f⟩,no⟩ := h
  have diff : i≠j := by rintro rfl;exact f.2 rfl
  by_cases a : i=T
  · subst i
    exact ⟨ei.symm,j,by omega,ej,f⟩
  by_cases b : j=T
  · subst j
    exact ⟨ej.symm,i,by omega,ei,f.1.symm,Ne.symm f.2⟩
  exact False.elim (no ⟨i,j,by omega,by omega,ei,ej,f⟩)

private theorem earlier {T P z w y d : Nat} (h : Lost T P z w) (g : Lost T P y d) : d≤w := by
  apply Classical.byContradiction
  intro lt
  obtain ⟨a,i,hi,ei,f⟩ := alone h
  obtain ⟨b,j,hj,ej,u⟩ := alone g
  have ej' : (j+w)%P=z := by
    have e := congrArg (fun x => (x+(P-(d-w)%P))%P) (ej.trans b)
    by_cases hp : P=0
    · simp [hp] at *
      omega
    have aux (x : Nat) : ((x+d)%P+(P-(d-w)%P))%P = (x+w)%P := by
      have sm := Nat.mod_lt (d-w) (by omega : 0<P)
      rw [show x+d=x+w+(d-w) by omega,←Nat.add_mod_mod (x+w) (d-w) P,Nat.mod_add_mod,
        Nat.add_assoc (x+w),Nat.add_sub_of_le (Nat.le_of_lt sm),Nat.add_mod_right]
    exact (aux _).symm.trans (e.trans ((aux _).trans a.symm))
  apply h.2
  refine ⟨j,i,hj,hi,ej',ei,?_⟩
  unfold Fork
  rw [←truncate (show w≤d by omega) u.1,←truncate (show w+1≤d by omega) u.1]
  exact f

theorem cost_one {T P z w y d : Nat} (h : Lost T P z w) (g : Lost T P y d) :
    (z,w)=(y,d) := by
  have e := Nat.le_antisymm (earlier g h) (earlier h g)
  subst d
  rw [(alone h).1,(alone g).1]

theorem budget (T P : Nat) : ∃ L : List (Nat × Nat), L.length≤T ∧
    ∀ z w, Has 0 P z w → ¬ Has T P z w → (z,w)∈L := by
  induction T with
  | zero => exact ⟨[],by decide,fun _ _ h n => False.elim (n h)⟩
  | succ t ih =>
    obtain ⟨L,le,cov⟩ := ih
    by_cases e : ∃ y d, Lost t P y d
    · obtain ⟨y,d,x⟩ := e
      refine ⟨(y,d)::L,by simp;omega,fun z w a b => ?_⟩
      by_cases h : Has t P z w
      · exact List.mem_cons.mpr (.inl (cost_one ⟨h,b⟩ x))
      · exact List.mem_cons.mpr (.inr (cov _ _ a h))
    · refine ⟨L,by omega,fun z w a b => cov _ _ a ?_⟩
      exact fun h => e ⟨z,w,h,b⟩

theorem remove_prefix (T P : Nat) : ∃ m, ∀ z w, m≤w → Has 0 P z w → Has T P z w := by
  obtain ⟨L,_,e⟩ := budget T P
  have top (l : List (Nat × Nat)) : ∃ m, ∀ z w, (z,w)∈l → w<m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨m,b⟩ := ih
      refine ⟨max m (a.2+1),fun z w h => ?_⟩
      rcases List.mem_cons.mp h with eq|mem
      · subst a; simp; omega
      · have := b z w mem;omega
  obtain ⟨m,b⟩ := top L
  exact ⟨m,fun z w le a => Classical.byContradiction (fun no => Nat.not_lt_of_ge le (b _ _ (e z w a no)))⟩

theorem signal {i j w : Nat} (s : Same i j) :
    Fork i j w ↔ (∀ k<w, orCol (i+k)=orCol (j+k)) ∧ orCol (i+w)≠orCol (j+w) := by
  rw [Fork,read s,Ne,read s]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun eq => h (fun k hk => ?_)⟩
    by_cases p : k=w
    · exact p.symm ▸ eq
    · exact e _ (by omega)
  · rintro ⟨e,h⟩
    exact ⟨e,fun a => h (a _ (by omega))⟩

theorem descend {T P z w d : Nat} (hp : 0<P)
    (per : ∀ t, T≤t → center (t+P)=center t)
    (le : w≤d) (a : Has T P z d) : Has T P z w := by
  obtain ⟨i,j,hi,hj,ei,ej,f⟩ := a
  have eq : i%P=j%P := by
    have b := congrArg (fun x => (x+(P-d%P))%P) (ei.trans ej.symm)
    have aux (x : Nat) : ((x+d)%P+(P-d%P))%P = x%P := by
      have lt := Nat.mod_lt d hp
      rw [←Nat.add_mod_mod x d P,Nat.mod_add_mod,Nat.add_assoc,
        Nat.add_sub_of_le (Nat.le_of_lt lt),Nat.add_mod_right]
    exact (aux _).symm.trans (b.trans (aux _))
  have s := same_mod per hi hj eq
  obtain ⟨e,h⟩ := (signal s).mp f
  have g : Same (i+(d-w)) (j+(d-w)) := by
    intro k
    rw [Nat.add_assoc,Nat.add_assoc j,s]
  have u (x : Nat) : x+(d-w)+w=x+d := by omega
  refine ⟨i+(d-w),j+(d-w),by omega,by omega,by rw [u,ei],by rw [u,ej],(signal g).mpr ?_⟩
  rw [u,u]
  refine ⟨fun k hk => ?_,h⟩
  rw [Nat.add_assoc,Nat.add_assoc j]
  exact e _ (by omega)

theorem white {T P z : Nat} (per : ∀ t, T≤t → center (t+P)=center t)
    (a : Has T P z 0) (t : Nat) (ht : T≤t) (hz : t%P=z) : center t=false := by
  obtain ⟨i,j,hi,hj,ei,ej,f⟩ := a
  have u := same_mod per hi ht (ei.trans hz.symm)
  have v := same_mod per hj ht (ej.trans hz.symm)
  have neq := ((signal (same_mod per hi hj (ei.trans ej.symm))).mp f).2
  cases e : center t with
  | false => rfl
  | true =>
    have a : cell i 0=true := (u 0).trans e
    have b : cell j 0=true := (v 0).trans e
    simp [orCol,a,b] at neq

def Live (T P z : Nat) := ∀ w, Has T P z w

theorem stable {T P : Nat} (hp : 0<P)
    (per : ∀ t, T≤t → center (t+P)=center t) :
    ∃ M, ∀ z<P, ∀ w, M≤w → (Has 0 P z w ↔ Live T P z) := by
  obtain ⟨m,cut⟩ := remove_prefix T P
  have bound (k : Nat) : ∃ n, ∀ z<k, ∀ w, n≤w → Has T P z w → Live T P z := by
    induction k with
    | zero => exact ⟨0,fun _ e => False.elim (by omega)⟩
    | succ k ih =>
      obtain ⟨n,ih⟩ := ih
      by_cases h : Live T P k
      · refine ⟨n,fun z lt w le a => ?_⟩
        by_cases e : z=k
        · exact e.symm ▸ h
        · exact ih z (by omega) w le a
      · obtain ⟨d,hd⟩ := Classical.not_forall.mp h
        refine ⟨max n d,fun z lt w le a => ?_⟩
        by_cases e : z=k
        · subst z; exact False.elim (hd (descend hp per (by omega) a))
        · exact ih z (by omega) w (by omega) a
  obtain ⟨n,b⟩ := bound P
  refine ⟨max n m,fun z lt w le => ⟨fun h => b z lt w (by omega) (cut z w (by omega) h),?_⟩⟩
  intro a
  obtain ⟨i,j,_,_,x,y,f⟩ := a w
  exact ⟨i,j,by omega,by omega,x,y,f⟩

theorem profile {T P : Nat} (hp : 0<P)
    (per : ∀ t, T≤t → center (t+P)=center t) :
    (∃ z<P, Live T P z) ∧ (∃ z<P, ¬Live T P z) ∧
    (∃ M, ∀ z<P, ∀ w, M≤w → (Has 0 P z w ↔ Live T P z)) := by
  obtain ⟨m,b⟩ := stable hp per
  refine ⟨?_,?_,m,b⟩
  · obtain ⟨i,j,d,_,_,_,ei,ej,le,_,f⟩ := deep 0 P m hp
    refine ⟨(i+d)%P,Nat.mod_lt _ hp,(b _ (Nat.mod_lt _ hp) d le).mp ?_⟩
    refine ⟨i,j,by omega,by omega,rfl,?_,f⟩
    rw [←Nat.mod_add_mod,ej,←ei,Nat.mod_add_mod]
  · apply Classical.byContradiction
    intro h
    apply center_not_eventually_constant
    refine ⟨T,false,fun t ht => ?_⟩
    have live : Live T P (t%P) := Classical.byContradiction
      (fun bad => h ⟨_,Nat.mod_lt _ hp,bad⟩)
    exact white per (live 0) t ht rfl

theorem problem1_of_forks
    (test : ∀ P, 0<P → ∀ z<P, ∀ m, ∃ w, m≤w ∧ Has 0 P z w) :
    Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨_,⟨z,lt,absent⟩,m,b⟩ := profile hp per
  obtain ⟨w,le,h⟩ := test P hp z lt m
  exact absent ((b z lt w le).mp h)

/-- Each occupied phase-depth pair hitting a black phase costs one
different early age, even if the forks have no prescribed base prefix. -/
theorem black_cost {T P : Nat} (hp : 0<P)
    (per : ∀ t, T≤t → center (t+P)=center t) :
    ∃ B : List (Nat × Nat), B.length≤T ∧ ∀ z w, Has 0 P z w →
    ∀ t, T≤t → t%P=z → center t=true → (z,w)∈B := by
  obtain ⟨B,b,cov⟩ := budget T P
  refine ⟨B,b,fun z w a t ht r black => cov _ _ a (fun f => ?_)⟩
  have := white per (descend hp per (Nat.zero_le _) f) t ht r
  rw [black] at this
  contradiction

/-- Intervals of occupied endpoint residues with arbitrary depths.
Only a single fork per residue is required. -/
def Runs := ∀ P, 0<P → ∀ n, ∃ Q s, P ∣ Q ∧ s+n<Q ∧
    ∀ r, s≤r → r≤s+n → ∃ w, Has 0 Q r w

theorem problem1_of_runs (test : Runs) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨Q,s,dvd,room,existsW⟩ := test P hp ((T+1)*P)
  have pos : 0<Q := by omega
  have perQ : ∀ t, T≤t → center (t+Q)=center t := by
    obtain ⟨k,hk⟩ := dvd
    rw [hk,Nat.mul_comm]
    exact periodic_mul per k
  obtain ⟨B,b,cover⟩ := black_cost pos perQ
  have any : ∃ t, T≤t ∧ center t=true := by
    apply Classical.byContradiction
    intro h
    apply center_not_eventually_constant
    refine ⟨T,false,fun t ht => ?_⟩
    cases e : center t with
    | false => rfl
    | true => exact False.elim (h ⟨_,ht,e⟩)
  obtain ⟨t,ht,black⟩ := any
  let d := (P-s%P+t)%P
  have small : d<P := Nat.mod_lt _ hp
  have align : (s+d)%P=t%P := by
    have u := Nat.mod_lt s hp
    unfold d
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,←Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt u),Nat.add_mod_left]
  let f := fun i => s+d+i*P
  have all (i : Nat) (hi : i≤T) : f i∈B.map Prod.fst := by
    have m := Nat.mul_le_mul_right P hi
    have top : f i≤s+(T+1)*P := by dsimp [f];rw [Nat.add_mul,Nat.one_mul]; omega
    have lt : f i<Q := by omega
    obtain ⟨w,occ⟩ := existsW (f i) (by dsimp [f]; omega) top
    let u := f i + T*Q
    have large : T≤u := by
      have e := Nat.mul_le_mul_left T pos
      rw [Nat.mul_one] at e
      dsimp [u];omega
    have r : u%Q=f i := by rw [show u=f i+T*Q by rfl,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
    have same : u%P=t%P := by
      rw [←Nat.mod_mod_of_dvd u dvd,r]
      dsimp [f]
      rw [Nat.add_mul_mod_self_right,align]
    have e : center u=true := (same_mod per large ht same 0).trans black
    exact List.mem_map.mpr ⟨(f i,w),cover _ _ occ u large r e,rfl⟩
  have nd : ((List.range (T+1)).map f).Nodup := by
    apply mapped _ List.nodup_range
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel e)
  have h := nodup_length_le_cover (cov:=B.map Prod.fst) nd (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact all i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  simp only [List.length_map,List.length_range] at h
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Depth
