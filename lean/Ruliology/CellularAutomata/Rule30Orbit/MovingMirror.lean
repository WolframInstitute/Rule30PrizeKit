module

public import Ruliology.CellularAutomata.Rule30Orbit.Mirrors

/-!
# Rule 30 orbit comparisons — MovingMirror

Recover earlier mirror observations by widening the observed band.
Rule out joint prediction on successive distances, including nonlinear
predictors of a mirror bit from its predecessors.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.MovingMirror
open Rule30Jen Rule30Prize Synchronous
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Fan where
  w0 : Bool
  w1 : Bool
  w2 : Bool
  w3 : Bool
  w4 : Bool
  e0 : Bool
  e1 : Bool
  e2 : Bool
  e3 : Bool
  e4 : Bool

structure Input where
  w1 : Bool
  w2 : Bool
  e2 : Bool

def step (f : Fan) (i : Input) : Fan :=
  ⟨rule f.w0 i.w1 i.w2, rule f.w1 f.w0 i.w1, rule f.w2 f.w1 f.w0,
   rule f.w3 f.w2 f.w1, rule f.w4 f.w3 f.w2,
   rule i.e2 false f.e0, rule false f.e0 f.e1, rule f.e0 f.e1 f.e2,
   rule f.e1 f.e2 f.e3, rule f.e2 f.e3 f.e4⟩

def matchTwo (a b : Fan) : Prop :=
  a.w0 ≠ b.w0 ∧ a.e0 ≠ b.e0 ∧
  xor a.w1 a.e1 = xor b.w1 b.e1 ∧
  xor a.w2 a.e2 = xor b.w2 b.e2

def matchThree (a b : Fan) : Prop :=
  matchTwo a b ∧ xor a.w3 a.e3 = xor b.w3 b.e3

def matchFan (a b : Fan) : Prop :=
  matchThree a b ∧ xor a.w4 a.e4 = xor b.w4 b.e4

set_option exponentiation.threshold 100000
/- A truth table has one bit for each assignment to the initial 17 sites. -/
def col : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,j =>
    let m := 2^n
    if j=n then (2^m-1) <<< m
    else col n j % 2^m ||| (col n j <<< m)

theorem index (b : Nat → Bool) (n : Nat) :
    ∃ i, i<2^n ∧ ∀ j, j<n → (col n j).testBit i=b j := by
  induction n with
  | zero => exact ⟨0,by decide,by intros;omega⟩
  | succ n ih =>
    obtain ⟨i,l,f⟩ := ih
    cases e : b n with
    | false =>
      refine ⟨i,by rw [Nat.pow_succ];omega,fun j a => ?_⟩
      rw [col]
      split
      · subst j;rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),e]; rfl
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega),
        Nat.testBit_mod_two_pow,decide_eq_true l,f _ (by omega)]
      simp
    | true =>
      refine ⟨i+2^n,by rw [Nat.pow_succ];omega,fun j a => ?_⟩
      rw [col]
      split
      · subst j;rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Nat.add_sub_cancel,
          Nat.testBit_two_pow_sub_one,decide_eq_true l,e];rfl
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
        Nat.add_sub_cancel,Nat.testBit_mod_two_pow,decide_eq_false (by omega),f _ (by omega)]
      simp

structure Table where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat

def row (a : Table) (r : Nat) : Fan :=
  ⟨a.w0.testBit r,a.w1.testBit r,a.w2.testBit r,a.w3.testBit r,a.w4.testBit r,
   a.e0.testBit r,a.e1.testBit r,a.e2.testBit r,a.e3.testBit r,a.e4.testBit r⟩

def ones := 2^(2^16)-1
def flag (x : Bool) := if x then ones else 0
def next (a : Table) (i : Input) : Table :=
  ⟨a.w0 ^^^ (flag i.w1 ||| flag i.w2), a.w1 ^^^ (a.w0 ||| flag i.w1),
   a.w2 ^^^ (a.w1 ||| a.w0), a.w3 ^^^ (a.w2 ||| a.w1), a.w4 ^^^ (a.w3 ||| a.w2),
   flag i.e2 ^^^ a.e0, a.e0 ||| a.e1, a.e0 ^^^ (a.e1 ||| a.e2),
   a.e1 ^^^ (a.e2 ||| a.e3), a.e2 ^^^ (a.e3 ||| a.e4)⟩

def wrong (a b : Table) (k : Nat) : Nat :=
  (a.w1 ^^^ a.e1 ^^^ b.w1 ^^^ b.e1) ||| (a.w2 ^^^ a.e2 ^^^ b.w2 ^^^ b.e2) |||
    (a.w3 ^^^ a.e3 ^^^ b.w3 ^^^ b.e3) |||
    (if k=4 then 0 else a.w4 ^^^ a.e4 ^^^ b.w4 ^^^ b.e4)

def both (p : Bool → Bool) := p false && p true
def check : Nat → Nat → Table → Table → Bool
  | 0,m,_,_ => m==0
  | k+1,m,a,b =>
    if m=0 then true else
    both (fun x => both (fun y => both (fun z =>
      let u := next a ⟨x,y,z⟩
      let v := next b ⟨x,y,z⟩
      check k (m ^^^ (m &&& wrong u v k)) u v)))

def left : Table :=
  ⟨col 16 0,col 16 1,col 16 2,col 16 3,col 16 4,col 16 5,col 16 6,col 16 7,col 16 8,col 16 9⟩

def right : Table :=
  ⟨ones ^^^ left.w0,col 16 10,col 16 11,col 16 12,col 16 13,ones ^^^ left.e0,
    left.e1 ^^^ left.w1 ^^^ col 16 10,left.e2 ^^^ left.w2 ^^^ col 16 11,col 16 14,col 16 15⟩

theorem table : check 5 ones left right = true := by decide +kernel

def fits (k : Nat) (a b : Fan) := if k=4 then matchThree a b else matchFan a b
def viable : Nat → Fan → Fan → Prop
  | 0,_,_ => True
  | k+1,a,b => ∃ i, fits k (step a i) (step b i) ∧ viable k (step a i) (step b i)

private theorem flag_bit {r : Nat} (l : r < 2^16) (x : Bool) : (flag x).testBit r=x := by
  cases x
  · exact Nat.zero_testBit _
  · change ones.testBit r=true
    rw [ones,Nat.testBit_two_pow_sub_one,decide_eq_true l]

private theorem bit_next (a : Table) (i : Input) {r : Nat} (l : r<2^16) :
    row (next a i) r=step (row a r) i := by
  simp only [row,next,step,Nat.testBit_xor,Nat.testBit_or,flag_bit l,rule]
  simp

private theorem bit_wrong (a b : Table) (k r : Nat) (h : fits k (row a r) (row b r)) :
    (wrong a b k).testBit r=false := by
  have aux : ∀ a b c d : Bool, xor a b=xor c d → xor (xor (xor a b) c) d=false := by decide
  unfold fits at h
  unfold wrong
  split at h
  · rename_i e
    obtain ⟨⟨_,_,p,q⟩,s⟩ := h
    simp only [row] at p q s
    simp only [e, ite_true, Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit]
    rw [aux _ _ _ _ p,aux _ _ _ _ q,aux _ _ _ _ s];rfl
  · rename_i e
    obtain ⟨⟨⟨_,_,p,q⟩,s⟩,t⟩ := h
    simp only [row] at p q s t
    simp only [e,ite_false,Nat.testBit_or,Nat.testBit_xor]
    rw [aux _ _ _ _ p,aux _ _ _ _ q,aux _ _ _ _ s,aux _ _ _ _ t];rfl

private theorem pick {p : Bool → Bool} (v : both p=true) (x : Bool) : p x=true := by
  rw [both,Bool.and_eq_true] at v
  cases x
  · exact v.1
  · exact v.2

private theorem sound {k m : Nat} {a b : Table} (h : check k m a b=true)
    {r : Nat} (l : r<2^16) (u : m.testBit r=true) : ¬ viable k (row a r) (row b r) := by
  induction k generalizing m a b with
  | zero =>
    rw [check,beq_iff_eq] at h
    simp [h] at u
  | succ k ih =>
    intro v
    rw [viable] at v
    obtain ⟨⟨x,y,z⟩,g,f⟩ := v
    rw [check,ite_eq_right (show m≠0 by intro e;simp [e] at u)] at h
    have v := pick (pick (pick h x) y) z
    rw [← bit_next _ _ l,← bit_next _ _ l] at g f
    exact ih v (by rw [Nat.testBit_xor,Nat.testBit_and,u,bit_wrong _ _ _ _ g];rfl) f

private theorem rep (a b : Fan) (h : matchTwo a b) :
    ∃ r, r<2^16 ∧ row left r=a ∧ row right r=b := by
  let data := [a.w0,a.w1,a.w2,a.w3,a.w4,a.e0,a.e1,a.e2,a.e3,a.e4,b.w1,b.w2,b.w3,b.w4,b.e3,b.e4]
  obtain ⟨r,l,f⟩ := index (fun j => data.getD j false) 16
  have g : ones.testBit r=true := flag_bit l true
  have aux : ∀ x y : Bool, x≠y → xor true x=y := by decide
  have recov : ∀ x y z w : Bool, xor x y=xor z w → xor (xor y x) z=w := by decide
  obtain ⟨w,e,p,q⟩ := h
  refine ⟨r,l,?_⟩
  simp only [row,left,right,Nat.testBit_xor,g,
    f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide),
    f 4 (by decide),f 5 (by decide),f 6 (by decide),f 7 (by decide),
    f 8 (by decide),f 9 (by decide),f 10 (by decide),f 11 (by decide),
    f 12 (by decide),f 13 (by decide),f 14 (by decide),f 15 (by decide)]
  change a=a ∧ Fan.mk (xor true a.w0) b.w1 b.w2 b.w3 b.w4 (xor true a.e0)
    (xor (xor a.e1 a.w1) b.w1) (xor (xor a.e2 a.w2) b.w2) b.e3 b.e4=b
  rw [aux _ _ w,aux _ _ e,recov _ _ _ _ p,recov _ _ _ _ q]
  exact ⟨rfl,rfl⟩

/-- A matched split in a moving frame cannot survive five more ticks. -/
theorem blocked (a b : Fan) (i j k l m : Input)
    (h₀ : matchTwo a b)
    (h₁ : matchThree (step a i) (step b i))
    (h₂ : matchFan (step (step a i) j) (step (step b i) j))
    (h₃ : matchFan (step (step (step a i) j) k) (step (step (step b i) j) k))
    (h₄ : matchFan (step (step (step (step a i) j) k) l) (step (step (step (step b i) j) k) l))
    (h₅ : matchFan (step (step (step (step (step a i) j) k) l) m)
      (step (step (step (step (step b i) j) k) l) m)) : False := by
  obtain ⟨r,lt,u,v⟩ := rep a b h₀
  have no := sound table lt (flag_bit lt true)
  rw [u,v] at no
  exact no ⟨i,h₁,j,h₂,k,h₃,l,h₄,m,h₅,True.intro⟩

def frame (t : Nat) (r : Int) : Fan :=
  ⟨cell t (-r), cell t (-r-1), cell t (-r-2), cell t (-r-3), cell t (-r-4),
   cell t r, cell t (r+1), cell t (r+2), cell t (r+3), cell t (r+4)⟩

def drive (t : Nat) (r : Int) : Input :=
  ⟨cell t (-r+1), cell t (-r+2), cell t (r-2)⟩

theorem advance (t : Nat) (r : Int) (h : cell t (r-1) = false) :
    step (frame t r) (drive t r) = frame (t+1) (r-1) := by
  simp only [step,frame,drive,cell, Fan.mk.injEq]
  repeat' apply And.intro
  all_goals congr 1
  all_goals try rw [← h]
  all_goals congr 1 <;> omega

def M (d t : Nat) := xor (cell t (-(d : Int))) (cell t d)

/-- A single binary observable that determines M_d together with smaller mirrors. -/
def Reads (d : Nat) (f : Nat → Bool) : Prop :=
  ∀ x y, f x=f y → (∀ i, i<d → M i x=M i y) → M d x=M d y

def Redundant (d : Nat) := ∃ f, EventuallyPeriodic f ∧ Reads d f

theorem reveals {n : Nat} {f : Nat → Bool} (h : Reads (n+1) f) : Reveals n f := by
  intro x y z a
  have b := h x y z (by
    intro i l
    unfold M
    rw [a _ (by omega) (by omega),a (i:Int) (by omega) (by omega)])
  unfold M at b
  rw [a _ (by omega) (by omega)] at b
  simpa using (by decide : ∀ u v w : Bool, xor u v=xor u w → v=w) _ _ _ b

def Timed (T p : Nat) (f : Nat → Bool) := ∀ t, T≤t → f (t+p)=f t

theorem joint {a : Nat} (b : Nat) (c : EventuallyPeriodic center)
    (v : ∀ d, a≤d → d≤b → Redundant d) :
    ∃ T p, 0<p ∧ Timed T p center ∧
      ∀ d, a≤d → d≤b → ∃ f, Timed T p f ∧ Reads d f := by
  induction b with
  | zero =>
    obtain ⟨T,p,u,w⟩ := c
    refine ⟨T,p,u,w,fun d _ l => ⟨fun _ => false,fun _ _ => rfl,?_⟩⟩
    rw [show d=0 by omega]
    intro x y _ _
    simp [M]
  | succ b ih =>
    obtain ⟨T,p,u,w,z⟩ := ih (fun d l g => v d l (by omega))
    by_cases lb : a≤b+1
    · obtain ⟨f,⟨U,q,s,t⟩,r⟩ := v _ lb (by omega)
      refine ⟨T+U,q*p,Nat.mul_pos s u,fun k l => periodic_mul w q k (by omega),?_⟩
      intro d l h
      by_cases e : d=b+1
      · subst d
        exact ⟨f,fun k g => by rw [Nat.mul_comm];exact periodic_mul t p k (by omega),r⟩
      obtain ⟨g,per,rd⟩ := z d l (by omega)
      exact ⟨g,fun k z => periodic_mul per q k (by omega),rd⟩
    exact ⟨T,p,u,w,fun d _ _ => by omega⟩

theorem moving {x y n : Nat} (a : Inner n x y)
    (w : cell x (-(n:Int)-1) ≠ cell y (-(n:Int)-1)) (k : Nat) (l : k ≤ n) :
    Inner (n-k) (x+k) (y+k) ∧
      cell (x+k) (-(↑(n-k:Nat):Int)-1) ≠ cell (y+k) (-(↑(n-k:Nat):Int)-1) := by
  induction k with
  | zero => exact ⟨a,w⟩
  | succ k ih =>
    obtain ⟨eq,ne⟩ := ih (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc]
    refine ⟨fun i l u => ?_,?_⟩
    · rw [cell,cell,eq _ (by omega) (by omega),eq _ (by omega) (by omega),
        eq _ (by omega) (by omega)]
    intro e
    apply ne
    rw [show -(↑(n-k:Nat):Int)-1= -(↑(n-(k+1):Nat):Int)-1-1 by omega,cell_left,cell_left (y+k),
      e,eq _ (by omega) (by omega),eq _ (by omega) (by omega)]

/-- A common sequence of inputs exposes a failed mirror match. -/
private theorem chain (a b : Nat → Fan) (i : Nat → Input)
    (p : ∀ k, k<5 → a (k+1)=step (a k) (i k))
    (q : ∀ k, k<5 → b (k+1)=step (b k) (i k))
    (z : matchTwo (a 0) (b 0)) (o : matchThree (a 1) (b 1))
    (v : ∀ k, 2≤k → k≤5 → matchFan (a k) (b k)) : False := by
  have a1 := p 0 (by decide)
  have a2 := p 1 (by decide)
  have a3 := p 2 (by decide)
  have a4 := p 3 (by decide)
  have a5 := p 4 (by decide)
  have b1 := q 0 (by decide)
  have b2 := q 1 (by decide)
  have b3 := q 2 (by decide)
  have b4 := q 3 (by decide)
  have b5 := q 4 (by decide)
  have v2 := v 2 (by decide) (by decide)
  have v3 := v 3 (by decide) (by decide)
  have v4 := v 4 (by decide) (by decide)
  have v5 := v 5 (by decide) (by decide)
  simp only [Nat.reduceAdd] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  simp only [a5,a4,a3,a2,a1,b5,b4,b3,b2,b1] at o v2 v3 v4 v5
  exact blocked _ _ _ _ _ _ _ z o v2 v3 v4 v5

theorem collision {x y n : Nat} (big : 5≤n) (a : Inner n x y)
    (w : cell x (-(n:Int)-1) ≠ cell y (-(n:Int)-1)) (g : Gates n x y)
    (close : ∀ k, k≤5 → ∀ d, n-3≤d → d≤n+3 →
        (∀ i, i<d → M i (x+k)=M i (y+k)) → M d (x+k)=M d (y+k)) :
    False := by
  let r (k : Nat) : Int := ↑(n-k:Nat)+1
  let u (k : Nat) := frame (x+k) (r k)
  let v (k : Nat) := frame (y+k) (r k)
  let z (k : Nat) := drive (x+k) (r k)
  have e (k : Nat) (l : k≤5) :
      cell (x+k) (r k-1)=false ∧ cell (y+k) (r k-1)=false ∧
      cell (x+k) (r k) ≠ cell (y+k) (r k) := by
    simpa [r] using g (n-k) k (by omega)
  have go (k : Nat) (l : k<5) : u (k+1)=step (u k) (z k) ∧ v (k+1)=step (v k) (z k) := by
    have j := (moving a w k (by omega)).1
    have d : drive (x+k) (r k)=drive (y+k) (r k) := by
      unfold drive r
      rw [j _ (by omega) (by omega),j _ (by omega) (by omega),j _ (by omega) (by omega)]
    unfold u v z
    rw [show r (k+1)=r k-1 by unfold r; omega,←Nat.add_assoc,←Nat.add_assoc,
        advance _ _ (e k (by omega)).1,d,advance _ _ (e k (by omega)).2.1]
    exact ⟨rfl,rfl⟩
  have diff (k : Nat) (l : k≤5) : (u k).w0 ≠ (v k).w0 ∧ (u k).e0 ≠ (v k).e0 := by
    refine ⟨?_,(e k l).2.2⟩
    unfold u v frame r
    simp only [show -(↑(n-k:Nat)+1:Int)= -(↑(n-k:Nat):Int)-1 by omega]
    exact (moving a w k (by omega)).2
  have same (k : Nat) (l : k≤5) (d : Nat) (b : d≤n+3) :
      M d (x+k) = M d (y+k) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases s : d≤n-k
      · have f := (moving a w k (by omega)).1
        unfold M
        rw [f _ (by omega) (by omega), f _ (by omega) (by omega)]
      by_cases c : d=n-k+1
      · obtain ⟨left,right⟩ := diff k l
        unfold u v frame r at left right
        subst d
        simp only [M,Int.natCast_add,Int.natCast_one]
        exact (by decide : ∀ a b c d : Bool, a≠b → c≠d → xor a c=xor b d) _ _ _ _ left right
      exact close k l d (by omega) b (fun i f => ih i f (by omega))
  have outer (k j : Nat) (l : k≤5) (b : j≤k+2) :
      xor (cell (x+k) (-(r k)-j)) (cell (x+k) (r k+j)) =
      xor (cell (y+k) (-(r k)-j)) (cell (y+k) (r k+j)) := by
    have t := same k l (n-k+1+j) (by omega)
    rw [M,M,show (↑(n-k+1+j:Nat):Int)=r k+j by unfold r;omega,
      show -(r k+j)= -(r k)-j by omega] at t
    exact t
  have two (k : Nat) (l : k≤5) : matchTwo (u k) (v k) :=
    ⟨(diff k l).1,(diff k l).2,outer k 1 l (by omega),outer k 2 l (by omega)⟩
  have three (k : Nat) (a : 1≤k) (l : k≤5) : matchThree (u k) (v k) :=
    ⟨two k l,outer k 3 l (by omega)⟩
  exact chain u v z (fun k h => (go k h).1) (fun k h => (go k h).2)
    (two 0 (by decide)) (three 1 (by decide) (by decide))
    (fun k h l => ⟨three k (by omega) l,outer k 4 l (by omega)⟩)

/-- Every block of seven positive radii, starting at least at two,
contains one mirror which cannot be read from a periodic bit and smaller mirrors. -/
theorem every_seven (c : EventuallyPeriodic center) (a : Nat) (l : 2≤a) :
    ∃ d, a≤d ∧ d≤a+6 ∧ ¬ Redundant d := by
  apply Classical.byContradiction
  intro h
  obtain ⟨T,p,pos,w,z⟩ := joint (a:=a) (a+6) c (fun d u v =>
     Classical.byContradiction (fun b => h ⟨d,u,v,b⟩))
  obtain ⟨f,per,r⟩ := z (a+3+1) (by omega) (by omega)
  obtain ⟨x,y,old,lt,_,_,div,inner,west,g⟩ := deadline (A:=T) (reveals r) pos
    (fun t u _ => w t u) (fun t u _ => per t u)
  apply collision (by omega) inner west g
  intro k _ d lo hi
  obtain ⟨f,per,r⟩ := z d (by omega) (by omega)
  apply r
  obtain ⟨m,eq⟩ := div
  rw [show y+k=x+k+m*p by rw [Nat.mul_comm m]; omega]
  exact (periodic_mul per m _ (by omega)).symm

/-- The periodic bit may be the XOR of M_d and any Boolean function
of smaller mirrors. The function need not be linear. -/
theorem nonlinear (c : EventuallyPeriodic center) (a : Nat) (l : 2≤a) :
    ∃ d, a≤d ∧ d≤a+6 ∧ ∀ F : (Fin d → Bool) → Bool,
      ¬ EventuallyPeriodic (fun t => xor (M d t) (F (fun i => M i t))) := by
  obtain ⟨d,m,n,h⟩ := every_seven c a l
  refine ⟨d,m,n,fun F e => h ⟨_,e,?_⟩⟩
  intro x y q t
  have same : (fun i : Fin d => M i x)=(fun i : Fin d => M i y) := funext (fun i => t _ i.isLt)
  dsimp only at q
  rw [same] at q
  exact (by decide : ∀ x y z : Bool, xor x z=xor y z → x=y) _ _ _ q

end Ruliology.CellularAutomata.Rule30Orbit.MovingMirror

namespace Ruliology.CellularAutomata.Rule30Orbit.MirrorMemory
open Rule30Jen Rule30Prize Synchronous MovingMirror
set_option maxHeartbeats 3000000

/-- Observations through a window ending at x or y. Includes raw cells
nearer the center, and every past mirror through the outer bound. -/
def History (n K x y : Nat) : Prop :=
    ∀ j, j≤K → Inner (min n (n-5+j)) (x-j) (y-j) ∧
      (0<j → ∀ i, i≤n+3 → M i (x-j)=M i (y-j))

def Forced (n d T P K : Nat) : Prop :=
    ∀ x y, T≤x → x<y → P ∣ y-x → History n K x y →
      (∀ i, i<d → M i x=M i y) → M d x=M d y

theorem advance {x y n k : Nat} (i : Inner n x y) (l : k≤n) :
    Inner (n-k) (x+k) (y+k) := by
  induction k with
  | zero => exact i
  | succ k ih =>
    specialize ih (by omega)
    intro j a b
    rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

/-- The finite western front forces the eastern discrepancy to arrive
at full speed when the two centers continue to match. -/
theorem gates {x y n : Nat} (i : Inner n x y)
    (w : cell x (-(n:Int)-1) ≠ cell y (-(n:Int)-1))
    (z : ∀ k, cell (x+k) 0 = cell (y+k) 0) : Gates n x y := by
  intro j
  induction j with
  | zero =>
    intro k l
    have a := (moving i w k (by omega)).2
    rw [show n-k=0 by omega] at a
    have b := z (k+1)
    rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell] at b
    exact (by decide : ∀ x y z u v w : Bool, x≠u → y=v → rule x y z=rule u v w →
        y=false ∧ v=false ∧ z≠w) _ _ _ _ _ _ a (z k) b
  | succ j ih =>
    intro k l
    have h := (ih (k+1) (by omega)).2.2
    have t := advance (k:=k) i (by omega)
    rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell] at h
    rw [show (↑(j+1:Nat):Int)=↑j+1 by omega]
    exact (by decide : ∀ x y z u v w : Bool, x=u → y=v → rule x y z≠rule u v w →
      y=false ∧ v=false ∧ z≠w) _ _ _ _ _ _ (t _ (by omega) (by omega))
        (t _ (by omega) (by omega)) h

def Aligned (n K x y : Nat) : Prop :=
    ∀ j, j≤K → Inner n (x-j) (y-j) ∧
      (0<j → ∀ i, i≤n+3 → M i (x-j)=M i (y-j))

private theorem lookback {n x y K s : Nat} (big : 5≤n) (i : Inner n x y)
    (h : Aligned n K x y) (b : s≤5)
    (prior : ∀ r, r<s → ∀ d, d≤n+3 → M d (x+r)=M d (y+r)) :
    History n K (x+s) (y+s) := by
  intro j l
  by_cases a : s < j
  · rw [show x+s-j=x-(j-s) by omega,show y+s-j=y-(j-s) by omega]
    have z := h (j-s) (by omega)
    exact ⟨fun q u v => z.1 q (by omega) (by omega), fun _ => z.2 (by omega)⟩
  rw [show x+s-j=x+(s-j) by omega,show y+s-j=y+(s-j) by omega]
  exact ⟨fun q u v => advance (k:=s-j) i (by omega) _ (by omega) (by omega),
    fun l => prior (s-j) (by omega)⟩

private theorem all {n x y K T P : Nat} (big : 5≤n)
    (f : ∀ d, n-3≤d → d≤n+3 → Forced n d T P K)
    (old : T≤x) (lt : x<y) (p : P ∣ y-x) (h : Aligned n K x y)
    (small : ∀ s, s≤5 → ∀ i, i<n-3 → M i (x+s)=M i (y+s)) :
    ∀ s, s≤5 → ∀ i, i≤n+3 → M i (x+s)=M i (y+s) := by
  have a : Inner n x y := (h 0 (by omega)).1
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro b
    have hh := lookback big a h b (fun r e => ih r e (by omega))
    intro i u
    induction i using Nat.strongRecOn with
    | ind i ii =>
      by_cases z : i<n-3
      · exact small s b i z
      exact f i (by omega) u _ _ (by omega) (by omega) (by rwa [Nat.add_sub_add_right]) hh
        (fun j k => ii j k (by omega))

private theorem once {n x y K T P : Nat} (big : 5≤n)
    (f : ∀ d, n-3≤d → d≤n+3 → Forced n d T P K)
    (old : T≤x) (lt : x<y) (p : P ∣ y-x) (h : Aligned n K x y)
    (z : ∀ k, cell (x+k) 0 = cell (y+k) 0) : Aligned n K (x+1) (y+1) := by
  have a : Inner n x y := (h 0 (by omega)).1
  have hh := lookback big a h (s:=0) (by decide) (by intros;omega)
  have at0 (i : Nat) (u : i≤n+3) : M i x=M i y := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases b : i≤n
      · unfold M
        rw [a _ (by omega) (by omega),a (i:Int) (by omega) (by omega)]
      exact f i (by omega) u x y old lt p hh (fun j l => ih j l (by omega))
  have w : cell x (-(n:Int)-1) = cell y (-(n:Int)-1) := by
    apply Classical.byContradiction
    intro ne
    have g := gates a ne z
    apply MovingMirror.collision big a ne g
    have small (s : Nat) (b : s≤5) (i : Nat) (u : i<n-3) : M i (x+s)=M i (y+s) := by
      obtain ⟨j,r⟩ := moving a ne s (by omega)
      by_cases l : i≤n-s
      · unfold M
        rw [j _ (by omega) (by omega),j _ (by omega) (by omega)]
      have q := (g (n-s) s (by omega)).2.2
      unfold M
      rw [show (i:Int)=↑(n-s:Nat)+1 by omega,show -(↑(n-s:Nat)+1:Int)= -(↑(n-s:Nat):Int)-1 by omega]
      exact (by decide : ∀ a b c d : Bool, a≠b → c≠d → xor a c=xor b d) _ _ _ _ r q
    exact fun k b i _ u _ => all big f old lt p h small k b i u
  have e := at0 (n+1) (by omega)
  unfold M at e
  rw [show -(↑(n+1:Nat):Int)= -(n:Int)-1 by omega,w] at e
  have r := (by decide : ∀ a b c : Bool, xor a b=xor a c → b=c) _ _ _ e
  have more : Inner (n+1) x y := by
    intro i lo hi
    by_cases l : i< -(n:Int)
    · rwa [show i= -(n:Int)-1 by omega]
    by_cases u : (n:Int)<i
    · rwa [show i=↑(n+1:Nat) by omega]
    exact a _ (by omega) (by omega)
  intro j b
  cases j with
  | zero =>
    have v := advance (k:=1) more (by omega)
    exact ⟨v,by intros;omega⟩
  | succ j =>
    rw [Nat.add_sub_add_right,Nat.add_sub_add_right]
    refine ⟨(h j (by omega)).1,fun _ => ?_⟩
    by_cases q : j=0
    · subst j
      exact at0
    exact (h j (by omega)).2 (by omega)

/-- Agreement on an initial enlarged interval lasts for K
ticks of preparation, and give the required history. -/
theorem prepare {n K x y : Nat} (i : Inner (n+3+K) x y) :
    Aligned n K (x+K) (y+K) := by
  intro j l
  rw [show x+K-j=x+(K-j) by omega,show y+K-j=y+(K-j) by omega]
  have t := advance (k:=K-j) i (by omega)
  refine ⟨fun d a b => t d (by omega) (by omega),?_⟩
  intro _ d t'
  unfold M
  rw [t _ (by omega) (by omega),t (d:Int) (by omega) (by omega)]

private theorem start (A P m : Nat) (pos : 0<P) :
    ∃ x y, A≤x ∧ x<y ∧ P ∣ y-x ∧ Inner m x y := by
  obtain ⟨a,b,lt,_,same⟩ :=
    pigeonhole (2*m+1) (fun k => strip (-(m:Int)-1) ((m:Int)+1) (A+k*P))
      (fun k => by simp [strip];omega)
  have u := Nat.mul_lt_mul_of_pos_right lt pos
  refine ⟨A+a*P,A+b*P,by omega,by omega,⟨b-a,by rw [Nat.mul_comm P,Nat.sub_mul];omega⟩,?_⟩
  intro i s t
  have h := congrArg (fun l => l.getD (i+m).toNat false) same
  simp only [strip,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range
      (show (i+m).toNat < ((m:Int)+1-(-(m:Int)-1)-1).toNat by omega),Option.map_some,
      Option.getD_some] at h
  rw [show -(m:Int)-1+1+↑(i+m).toNat=i by omega] at h
  exact h

theorem escape {n K T P : Nat} (big : 5≤n) (pos : 0<P) (c : EventuallyPeriodic center)
    (f : ∀ d, n-3≤d → d≤n+3 → Forced n d T P K) : False := by
  obtain ⟨B,q,g,per⟩ := c
  obtain ⟨x,y,l,lt,⟨m,e⟩,h⟩ := start (T+B) (P*q) (n+3+K) (Nat.mul_pos pos g)
  have div : P ∣ y-x := ⟨q*m,by rw [←Nat.mul_assoc,e]⟩
  have wall (j : Nat) : cell (x+K+j) 0=cell (y+K+j) 0 := by
    have eq : y-x=P*m*q := by rw [e,Nat.mul_assoc,Nat.mul_comm q,Nat.mul_assoc]
    rw [show y+K+j=x+K+j+P*m*q by omega]
    exact (periodic_mul per (P*m) _ (by omega)).symm
  have same (k : Nat) : Aligned n K (x+K+k) (y+K+k) := by
    induction k with
    | zero => exact prepare h
    | succ k ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc]
      exact once big f (by omega) (by omega)
        (by rwa [Nat.add_sub_add_right,Nat.add_sub_add_right]) ih (fun j => by
          simpa only [Nat.add_assoc] using wall (k+j))
  apply not_adjacent 0 ⟨B,q,g,per⟩
  refine ⟨x+K,y-x,by omega,fun t old => ?_⟩
  have ans := (same (t-(x+K)) 0 (by omega)).1 1 (by omega) (by omega)
  rw [show t=x+K+(t-(x+K)) by omega,show x+K+(t-(x+K))+(y-x)=y+K+(t-(x+K)) by omega]
  exact ans.symm

private theorem mono {n d T P K T' P' K' : Nat} (h : Forced n d T P K)
    (l : T≤T') (p : P ∣ P') (b : K≤K') : Forced n d T' P' K' := by
  intro x y t v u a
  exact h x y (by omega) v (Nat.dvd_trans p u) (fun j m => a j (by omega))

private theorem combined {n : Nat} (b : Nat)
    (h : ∀ d, n-3≤d → d≤b → ∃ T P K, 0<P ∧ Forced n d T P K) :
    ∃ T P K, 0<P ∧ ∀ d, n-3≤d → d≤b → Forced n d T P K := by
  induction b with
  | zero =>
    refine ⟨0,1,0,by decide,fun d _ l => ?_⟩
    rw [show d=0 by omega]
    intro x y _ _ _ _ _
    simp [M]
  | succ b ih =>
    obtain ⟨T,P,K,pos,f⟩ := ih (fun d l u => h d l (by omega))
    by_cases z : n-3≤b+1
    · obtain ⟨A,Q,L,q,g⟩ := h _ z (by omega)
      refine ⟨T+A,P*Q,K+L,Nat.mul_pos pos q,fun d l u => ?_⟩
      by_cases j : d=b+1
      · subst d
        exact mono g (by omega) ⟨P,Nat.mul_comm ..⟩ (by omega)
      exact mono (f d l (by omega)) (by omega) ⟨Q,rfl⟩ (by omega)
    exact ⟨T,P,K,pos,fun d _ _ => by omega⟩

/-- A single d works simultaneously for all cutoffs, moduli and finite
history lengths. Both ages are on the actual singleton orbit. -/
theorem witnesses (c : EventuallyPeriodic center) (a : Nat) (l : 2≤a) :
    ∃ d, a≤d ∧ d≤a+6 ∧ ∀ T P K, 0<P →
      ∃ x y, T+K≤x ∧ x<y ∧ P ∣ y-x ∧ History (a+3) K x y ∧
        (∀ i, i<d → M i x=M i y) ∧ M d x≠M d y := by
  have q : ∃ d, a≤d ∧ d≤a+6 ∧ ∀ T P K, 0<P → ¬Forced (a+3) d T P K := by
    apply Classical.byContradiction
    intro no
    have all (d : Nat) (u : a+3-3≤d) (v : d≤a+3+3) :
        ∃ T P K, 0<P ∧ Forced (a+3) d T P K :=
      Classical.byContradiction (fun h => no ⟨d,by omega,by omega,fun T P K b z => h ⟨T,P,K,b,z⟩⟩)
    obtain ⟨_,_,_,pos,f⟩ := combined _ all
    exact escape (by omega) pos c f
  obtain ⟨d,u,v,h⟩ := q
  refine ⟨d,u,v,fun T P K pos => ?_⟩
  apply Classical.byContradiction
  intro no
  exact h (T+K) P K pos (fun x y b lt p j m =>
    Classical.byContradiction (fun z => no ⟨x,y,b,lt,p,j,m,z⟩))


/-- A left-permutive peeling argument recovers the entire widening
western side. The observed mirrors supply the eastern side up to the band. -/
theorem widen {n K x y : Nat} (big : 5≤n) (old : K≤x) (old' : K≤y)
    (h : History n K x y) (j : Nat) (l : j≤K) :
    ∀ i : Int, -(↑(n-5+j:Nat):Int)≤i → i≤(↑(min (n+3) (n-5+j)):Int) →
      cell (x-j) i = cell (y-j) i := by
  have west (r : Nat) :
      ∀ j, j≤K → r≤n-5+j → cell (x-j) (-(r:Int))=cell (y-j) (-(r:Int)) := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro t v b
      by_cases m : r≤n
      · exact (h t v).1 _ (by omega) (by omega)
      have L := ih (r-1) (by omega) (t-1) (by omega) (by omega)
      rw [show x-(t-1)=x-t+1 by omega,show y-(t-1)=y-t+1 by omega] at L
      rw [show -(r:Int)= -(↑(r-1:Nat):Int)-1 by omega,cell_left,cell_left (y-t),
        L, ih (r-1) (by omega) t v (by omega),
        show -(↑(r-1:Nat):Int)+1= -(↑(r-2:Nat):Int) by omega,
        ih (r-2) (by omega) t v (by omega)]
  intro i lo hi
  by_cases m : i≤0
  · rw [show i= -(↑(-i).toNat:Int) by omega]
    exact west _ _ l (by omega)
  by_cases q : j=0
  · exact (h j l).1 _ (by omega) (by omega)
  have e := (h j l).2 (by omega) i.toNat (by omega)
  unfold M at e
  rw [west _ _ l (by omega),show (↑i.toNat:Int)=i by omega] at e
  exact (by decide : ∀ a b c : Bool, xor a b=xor a c → b=c) _ _ _ e

theorem full_history (c : EventuallyPeriodic center) (a : Nat) (l : 2≤a) :
    ∃ d, a≤d ∧ d≤a+6 ∧ ∀ T P K, 0<P →
      ∃ x y, T+K≤x ∧ x<y ∧ P ∣ y-x ∧ History (a+3) K x y ∧
        (∀ j, j≤K → ∀ i : Int, -(↑(a-2+j:Nat):Int)≤i → i≤(↑(min (a+6) (a-2+j)):Int) →
          cell (x-j) i = cell (y-j) i) ∧
        (∀ i, i<d → M i x=M i y) ∧ M d x≠M d y := by
  obtain ⟨d,u,v,h⟩ := witnesses c a l
  refine ⟨d,u,v,fun T P K p => ?_⟩
  obtain ⟨x,y,b,z,q,j,f⟩ := h T P K p
  exact ⟨x,y,b,z,q,j,fun r t i m n =>
    widen (by omega) (by omega) (by omega) j r t i (by omega) (by omega),f⟩

end Ruliology.CellularAutomata.Rule30Orbit.MirrorMemory

namespace Ruliology.CellularAutomata.Rule30Orbit.MirrorEight
open Rule30Jen Rule30Prize Synchronous MovingMirror MirrorMemory
set_option maxHeartbeats 3000000

/-- A common sequence of inputs exposes a failed mirror match. -/
private theorem chain (a b : Nat → Fan) (i : Nat → Input)
    (p : ∀ k, k<5 → a (k+1)=step (a k) (i k))
    (q : ∀ k, k<5 → b (k+1)=step (b k) (i k))
    (z : matchTwo (a 0) (b 0)) (o : matchThree (a 1) (b 1))
    (v : ∀ k, 2≤k → k≤5 → matchFan (a k) (b k)) : False := by
  have a1 := p 0 (by decide)
  have a2 := p 1 (by decide)
  have a3 := p 2 (by decide)
  have a4 := p 3 (by decide)
  have a5 := p 4 (by decide)
  have b1 := q 0 (by decide)
  have b2 := q 1 (by decide)
  have b3 := q 2 (by decide)
  have b4 := q 3 (by decide)
  have b5 := q 4 (by decide)
  have v2 := v 2 (by decide) (by decide)
  have v3 := v 3 (by decide) (by decide)
  have v4 := v 4 (by decide) (by decide)
  have v5 := v 5 (by decide) (by decide)
  simp only [Nat.reduceAdd] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  simp only [a5,a4,a3,a2,a1,b5,b4,b3,b2,b1] at o v2 v3 v4 v5
  exact blocked _ _ _ _ _ _ _ z o v2 v3 v4 v5

/-- Without any center assumption, matched mirrors on an eight-distance
band prevent a common inner interval from losing a bit at its next update. -/
theorem no_entry {x y n : Nat} (big : 5≤n) (a : Inner n x y)
    (w : cell x (-(n:Int)-1) ≠ cell y (-(n:Int)-1))
    (same : ∀ k, k≤5 → ∀ d, d≤n+3 → M d (x+k)=M d (y+k)) : False := by
  let r (k : Nat) : Int := ↑(n-k:Nat)+1
  let u (k : Nat) := frame (x+k) (r k)
  let v (k : Nat) := frame (y+k) (r k)
  let z (k : Nat) := drive (x+k) (r k)
  have east (k : Nat) (l : k≤5) :
      cell (x+k) (r k) ≠ cell (y+k) (r k) := by
    have left := (moving a w k (by omega)).2
    have m := same k l (n-k+1) (by omega)
    rw [M,M,show (↑(n-k+1:Nat):Int)=r k by unfold r;omega,
       show -(r k)= -(↑(n-k:Nat):Int)-1 by unfold r;omega] at m
    exact (by decide : ∀ a b c d : Bool, a≠b → xor a c=xor b d → c≠d) _ _ _ _ left m
  have white (k : Nat) (l : k<5) :
      cell (x+k) (r k-1)=false ∧ cell (y+k) (r k-1)=false := by
    have t := (moving a w k (by omega)).1
    have q := east (k+1) (by omega)
    rw [show r (k+1)=r k-1 by unfold r;omega,←Nat.add_assoc,←Nat.add_assoc,cell,cell] at q
    unfold r at *
    exact (by decide : ∀ x y z u v w : Bool, x=u → y=v → rule x y z≠rule u v w →
      y=false ∧ v=false) _ _ _ _ _ _ (t _ (by omega) (by omega))
        (t _ (by omega) (by omega)) q
  have go (k : Nat) (l : k<5) : u (k+1)=step (u k) (z k) ∧ v (k+1)=step (v k) (z k) := by
    have j := (moving a w k (by omega)).1
    have d : drive (x+k) (r k)=drive (y+k) (r k) := by
      unfold drive r
      rw [j _ (by omega) (by omega),j _ (by omega) (by omega),j _ (by omega) (by omega)]
    unfold u v z
    rw [show r (k+1)=r k-1 by unfold r; omega,←Nat.add_assoc,←Nat.add_assoc,
        MovingMirror.advance _ _ (white k l).1,d,MovingMirror.advance _ _ (white k l).2]
    exact ⟨rfl,rfl⟩
  have diff (k : Nat) (l : k≤5) : (u k).w0 ≠ (v k).w0 ∧ (u k).e0 ≠ (v k).e0 := by
    refine ⟨?_,east k l⟩
    unfold u v frame r
    simp only [show -(↑(n-k:Nat)+1:Int)= -(↑(n-k:Nat):Int)-1 by omega]
    exact (moving a w k (by omega)).2
  have outer (k j : Nat) (l : k≤5) (b : j≤k+2) :
      xor (cell (x+k) (-(r k)-j)) (cell (x+k) (r k+j)) =
      xor (cell (y+k) (-(r k)-j)) (cell (y+k) (r k+j)) := by
    have t := same k l (n-k+1+j) (by omega)
    rw [M,M,show (↑(n-k+1+j:Nat):Int)=r k+j by unfold r;omega,
      show -(r k+j)= -(r k)-j by omega] at t
    exact t
  have two (k : Nat) (l : k≤5) : matchTwo (u k) (v k) :=
    ⟨(diff k l).1,(diff k l).2,outer k 1 l (by omega),outer k 2 l (by omega)⟩
  have three (k : Nat) (a : 1≤k) (l : k≤5) : matchThree (u k) (v k) :=
    ⟨two k l,outer k 3 l (by omega)⟩
  exact chain u v z (fun k h => (go k h).1) (fun k h => (go k h).2)
    (two 0 (by decide)) (three 1 (by decide) (by decide))
    (fun k h l => ⟨three k (by omega) l,outer k 4 l (by omega)⟩)

private theorem lookback {n x y K s : Nat} (big : 5≤n) (i : Inner n x y)
    (h : Aligned n K x y) (b : s≤5)
    (prior : ∀ r, r<s → ∀ d, d≤n+3 → M d (x+r)=M d (y+r)) :
    History n K (x+s) (y+s) := by
  intro j l
  by_cases a : s < j
  · rw [show x+s-j=x-(j-s) by omega,show y+s-j=y-(j-s) by omega]
    have z := h (j-s) (by omega)
    exact ⟨fun q u v => z.1 q (by omega) (by omega), fun _ => z.2 (by omega)⟩
  rw [show x+s-j=x+(s-j) by omega,show y+s-j=y+(s-j) by omega]
  exact ⟨fun q u v => MirrorMemory.advance (k:=s-j) i (by omega) _ (by omega) (by omega),
    fun l => prior (s-j) (by omega)⟩

private theorem all {n x y K T P : Nat} (big : 5≤n)
    (f : ∀ d, n-4≤d → d≤n+3 → Forced n d T P K)
    (old : T≤x) (lt : x<y) (p : P ∣ y-x) (h : Aligned n K x y)
    (small : ∀ s, s≤5 → ∀ i, i<n-4 → M i (x+s)=M i (y+s)) :
    ∀ s, s≤5 → ∀ i, i≤n+3 → M i (x+s)=M i (y+s) := by
  have a : Inner n x y := (h 0 (by omega)).1
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro b
    have hh := lookback big a h b (fun r e => ih r e (by omega))
    intro i u
    induction i using Nat.strongRecOn with
    | ind i ii =>
      by_cases z : i<n-4
      · exact small s b i z
      exact f i (by omega) u _ _ (by omega) (by omega) (by rwa [Nat.add_sub_add_right]) hh
        (fun j k => ii j k (by omega))

private theorem once {n x y K T P : Nat} (big : 5≤n)
    (f : ∀ d, n-4≤d → d≤n+3 → Forced n d T P K)
    (old : T≤x) (lt : x<y) (p : P ∣ y-x) (h : Aligned n K x y) : Aligned n K (x+1) (y+1) := by
  have a : Inner n x y := (h 0 (by omega)).1
  have same := all big f old lt p h (by
    intro s b d l
    have t := MirrorMemory.advance (k:=s) a (by omega)
    unfold M
    rw [t _ (by omega) (by omega),t _ (by omega) (by omega)])
  have at0 : ∀ i, i≤n+3 → M i x=M i y := same 0 (by decide)
  have w : cell x (-(n:Int)-1) = cell y (-(n:Int)-1) :=
    Classical.byContradiction (fun ne => no_entry big a ne same)
  have e := at0 (n+1) (by omega)
  unfold M at e
  rw [show -(↑(n+1:Nat):Int)= -(n:Int)-1 by omega,w] at e
  have r := (by decide : ∀ a b c : Bool, xor a b=xor a c → b=c) _ _ _ e
  have more : Inner (n+1) x y := by
    intro i lo hi
    by_cases l : i< -(n:Int)
    · rwa [show i= -(n:Int)-1 by omega]
    by_cases u : (n:Int)<i
    · rwa [show i=↑(n+1:Nat) by omega]
    exact a _ (by omega) (by omega)
  intro j b
  cases j with
  | zero =>
    have v := MirrorMemory.advance (k:=1) more (by omega)
    exact ⟨v,by intros;omega⟩
  | succ j =>
    rw [Nat.add_sub_add_right,Nat.add_sub_add_right]
    refine ⟨(h j (by omega)).1,fun _ => ?_⟩
    by_cases q : j=0
    · subst j
      exact at0
    exact (h j (by omega)).2 (by omega)

private theorem start (A P m : Nat) (pos : 0<P) :
    ∃ x y, A≤x ∧ x<y ∧ P ∣ y-x ∧ Inner m x y := by
  obtain ⟨a,b,lt,_,same⟩ :=
    pigeonhole (2*m+1) (fun k => strip (-(m:Int)-1) ((m:Int)+1) (A+k*P))
      (fun k => by simp [strip];omega)
  have u := Nat.mul_lt_mul_of_pos_right lt pos
  refine ⟨A+a*P,A+b*P,by omega,by omega,⟨b-a,by rw [Nat.mul_comm P,Nat.sub_mul];omega⟩,?_⟩
  intro i s t
  have h := congrArg (fun l => l.getD (i+m).toNat false) same
  simp only [strip,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range
      (show (i+m).toNat < ((m:Int)+1-(-(m:Int)-1)-1).toNat by omega),Option.map_some,
      Option.getD_some] at h
  rw [show -(m:Int)-1+1+↑(i+m).toNat=i by omega] at h
  exact h

theorem escape {n K T P : Nat} (big : 5≤n) (pos : 0<P)
    (f : ∀ d, n-4≤d → d≤n+3 → Forced n d T P K) : False := by
  obtain ⟨x,y,l,lt,div,h⟩ := start T P (n+3+K) pos
  have same (k : Nat) : Aligned n K (x+K+k) (y+K+k) := by
    induction k with
    | zero => exact prepare h
    | succ k ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc]
      exact once big f (by omega) (by omega) (by rwa [Nat.add_sub_add_right,Nat.add_sub_add_right]) ih
  have periodic (i : Int) (lo : 0≤i) (hi : i≤1) : EventuallyPeriodic (fun t => cell t i) := by
    refine ⟨x+K,y-x,by omega,fun t old => ?_⟩
    have ans := (same (t-(x+K)) 0 (by omega)).1 i (by omega) (by omega)
    rw [show t=x+K+(t-(x+K)) by omega,show x+K+(t-(x+K))+(y-x)=y+K+(t-(x+K)) by omega]
    exact ans.symm
  exact not_adjacent 0 (periodic _ (by omega) (by omega)) (periodic _ (by omega) (by omega))

private theorem mono {n d T P K T' P' K' : Nat} (h : Forced n d T P K)
    (l : T≤T') (p : P ∣ P') (b : K≤K') : Forced n d T' P' K' := by
  intro x y t v u a
  exact h x y (by omega) v (Nat.dvd_trans p u) (fun j m => a j (by omega))

private theorem combined {n : Nat} (b : Nat)
    (h : ∀ d, n-4≤d → d≤b → ∃ T P K, 0<P ∧ Forced n d T P K) :
    ∃ T P K, 0<P ∧ ∀ d, n-4≤d → d≤b → Forced n d T P K := by
  induction b with
  | zero =>
    refine ⟨0,1,0,by decide,fun d _ l => ?_⟩
    rw [show d=0 by omega]
    intro x y _ _ _ _ _
    simp [M]
  | succ b ih =>
    obtain ⟨T,P,K,pos,f⟩ := ih (fun d l u => h d l (by omega))
    by_cases z : n-4≤b+1
    · obtain ⟨A,Q,L,q,g⟩ := h _ z (by omega)
      refine ⟨T+A,P*Q,K+L,Nat.mul_pos pos q,fun d l u => ?_⟩
      by_cases j : d=b+1
      · subst d
        exact mono g (by omega) ⟨P,Nat.mul_comm ..⟩ (by omega)
      exact mono (f d l (by omega)) (by omega) ⟨Q,rfl⟩ (by omega)
    exact ⟨T,P,K,pos,fun d _ _ => by omega⟩

/-- A single d works simultaneously for all cutoffs, moduli and finite
history lengths. Both ages are on the actual singleton orbit. -/
theorem witnesses (a : Nat) (l : 1≤a) :
    ∃ d, a≤d ∧ d≤a+7 ∧ ∀ T P K, 0<P →
      ∃ x y, T+K≤x ∧ x<y ∧ P ∣ y-x ∧ History (a+4) K x y ∧
        (∀ i, i<d → M i x=M i y) ∧ M d x≠M d y := by
  have q : ∃ d, a≤d ∧ d≤a+7 ∧ ∀ T P K, 0<P → ¬Forced (a+4) d T P K := by
    apply Classical.byContradiction
    intro no
    have all (d : Nat) (u : a+4-4≤d) (v : d≤a+4+3) :
        ∃ T P K, 0<P ∧ Forced (a+4) d T P K :=
      Classical.byContradiction (fun h => no ⟨d,by omega,by omega,fun T P K b z => h ⟨T,P,K,b,z⟩⟩)
    obtain ⟨_,_,_,pos,f⟩ := combined _ all
    exact escape (by omega) pos f
  obtain ⟨d,u,v,h⟩ := q
  refine ⟨d,u,v,fun T P K pos => ?_⟩
  apply Classical.byContradiction
  intro no
  exact h (T+K) P K pos (fun x y b lt p j m =>
    Classical.byContradiction (fun z => no ⟨x,y,b,lt,p,j,m,z⟩))


theorem full_history (a : Nat) (l : 1≤a) :
    ∃ d, a≤d ∧ d≤a+7 ∧ ∀ T P K, 0<P →
      ∃ x y, T+K≤x ∧ x<y ∧ P ∣ y-x ∧ History (a+4) K x y ∧
        (∀ j, j≤K → ∀ i : Int, -(↑(a-1+j:Nat):Int)≤i → i≤(↑(min (a+7) (a-1+j)):Int) →
          cell (x-j) i = cell (y-j) i) ∧
        (∀ i, i<d → M i x=M i y) ∧ M d x≠M d y := by
  obtain ⟨d,u,v,h⟩ := witnesses a l
  refine ⟨d,u,v,fun T P K p => ?_⟩
  obtain ⟨x,y,b,z,q,j,f⟩ := h T P K p
  exact ⟨x,y,b,z,q,j,fun r t i m n =>
    widen (by omega) (by omega) (by omega) j r t i (by omega) (by omega),f⟩

/-- Unconditional nonlinear independence at a positive lower density of radii. -/
theorem nonlinear (a : Nat) (l : 1≤a) :
    ∃ d, a≤d ∧ d≤a+7 ∧ ∀ F : (Fin d → Bool) → Bool,
      ¬ EventuallyPeriodic (fun t => xor (M d t) (F (fun i => M i t))) := by
  obtain ⟨d,m,n,h⟩ := witnesses a l
  refine ⟨d,m,n,fun F e => ?_⟩
  obtain ⟨T,P,pos,per⟩ := e
  obtain ⟨x,y,old,lt,⟨k,p⟩,_,u,v⟩ := h T P 0 pos
  have same : (fun i : Fin d => M i x)=(fun i : Fin d => M i y) := funext (fun i => u _ i.isLt)
  have eq := periodic_mul (f:=fun t => xor (M d t) (F (fun i => M i t))) (T:=T) (P:=P) per k x (by omega)
  rw [show x+k*P=y by rw [Nat.mul_comm k];omega] at eq
  rw [same] at eq
  exact v ((by decide : ∀ x y z : Bool, xor x z=xor y z → y=x) _ _ _ eq)

end Ruliology.CellularAutomata.Rule30Orbit.MirrorEight
