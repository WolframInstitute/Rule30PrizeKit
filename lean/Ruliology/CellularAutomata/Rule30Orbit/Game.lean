module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Orbit.Cones

/-!
# Rule 30 orbit comparisons — Game

Express repeated choices of preceding pairs as a finite game. Bound
plays by counting visits at their actual ages under periodicity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.DualLadder
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 3000000

/-- Maintain two candidate terminal times t and t+d. A present marker
extends the first ladder and sends the next base age back one tick.
If none is available, the edge lemma extends the second ladder and
decreases d. The letter count a+b drops on both branches. -/
theorem two_clocks {M : Nat} (law : Fallback M) (i : Nat)
    {a b d x R s : Nat} (steps : a+b=i) (space : i*(2*(d+a)+15)≤R+b*b) (cap : R+s+a≤M)
    (sep : 7+b≤d) (o : Occ x R s) :
    Often (fun t => Outer t x R s ∧ (Ladder t R a ∨ Ladder (t+d) R b)) := by
  induction i generalizing a b d x R s with
  | zero =>
    rw [show a=0 by omega]
    intro A
    obtain ⟨y,l,v⟩ := o A
    exact ⟨y,l,v,.inl trivial⟩
  | succ i ih =>
    cases a with
    | zero =>
      intro A
      obtain ⟨y,l,v⟩ := o A
      exact ⟨y,l,v,.inl trivial⟩
    | succ a =>
      cases b with
      | zero =>
        intro A
        obtain ⟨y,l,v⟩ := o A
        exact ⟨y,l,v,.inr trivial⟩
      | succ b =>
        rw [Nat.succ_mul] at space
        let W := 2*(d+(a+1))+14
        have win : 2*d+16≤W := by unfold W; omega
        have rem : (b+1)*(b+1)≤i*(2*(d+(a+1))+15) := Nat.mul_le_mul (by omega) (by omega)
        have cost : i*(W+1)+(W+1) ≤ R+(b+1)*(b+1) := space
        let n := R-(W+1)
        have size : R=n+1+W := by unfold n W;omega
        rw [size] at o ⊢
        by_cases ready : Can x (n+1) W s
        · obtain ⟨y,ry,ex,k,m,c,u,e⟩ := ready
          have early : Often (fun t => Outer (t+1) y (n+1) (W+s)) := by
            intro A
            obtain ⟨v,l,q⟩ := ry (A+1)
            refine ⟨v-1,by omega,?_⟩
            dsimp only
            rw [Nat.sub_add_cancel (by omega : 1≤v)]
            exact fun j p r => (q j (by omega)).symm
          obtain ⟨z,prior,zrec⟩ := refine_box early (n+(W+s+2))
          have oz : Occ z n (W+s+2) := by
            intro A
            obtain ⟨v,l,_,r,_⟩ := zrec A
            exact ⟨v,l,fun j _ h => (r j h).symm⟩
          have pay : i*(2*(d+1+a)+15) ≤ n+(b+1)*(b+1) := by
            rw [show 2*(d+1+a)+15=W+1 by unfold W;omega]
            omega
          intro A
          obtain ⟨v,l,g,h⟩ := ih (a:=a) (b:=b+1) (d:=d+1) (by omega)
            pay (by omega) (by omega) oz A
          have f : Outer (v+1) y (n+1) (W+s) :=
            fun j p r => (suffix (n:=n) (s:=W+s) (h:=1) g j p r).trans (prior j p r)
          refine ⟨v+1,by omega,fun j p r => (f j (by omega) (by omega)).trans (ex j p r),?_⟩
          rcases h with left | right
          · exact .inl ⟨by omega,k,m,u,carry f c (by omega) e,wider left (by omega)⟩
          rw [show v+1+d=v+(d+1) by omega]
          exact .inr (wider right (by omega))
        obtain ⟨y,ry,ex,k,m,c,u,e⟩ :=
          law x (n+1) W s d (by omega) o (by omega) (by omega) ready
        have oy : Occ y n (W+s+1) := leftOcc ry (by omega)
        have pay : i*(2*(d-1+(a+1))+15) ≤ n+b*b := by
          rw [show W+1=2*(d-1+(a+1))+15+1+1 by unfold W;omega,
            Nat.mul_succ, Nat.mul_succ, Nat.succ_mul b, Nat.mul_succ b] at cost
          unfold W at size
          omega
        intro A
        obtain ⟨v,l,g,h⟩ := ih (a:=a+1) (b:=b) (d:=d-1) (by omega)
          pay (by omega) (by omega) oy A
        refine ⟨v,l,fun j p r => (g j (by omega) (by omega)).trans (ex j p r),?_⟩
        rcases h with left | right
        · exact .inl (wider left (by omega))
        have f := suffix (x:=v) (y:=y) (h:=d) (n:=n) (s:=W+1-2*d)
          (fun j p r => g j p (by omega))
        rw [show v+(d-1)=v+d-1 by omega] at right
        exact .inr ⟨by omega,k,m,by omega,carry f (by omega) (by omega) e,wider right (by omega)⟩


def span (H : Nat) := 7*(H*H)+58*H

def bound (h : Nat) := 2*(span (h+2)+(h+2))

/-- At H rungs on each ladder, the spread starts at H+7.
The quadratic budget discounts the forced shrinkage of d on
late placements. One of the two ladders is completed. -/
theorem recurrent_at {H : Nat} (a : Island.FreePair (2*(span H + H))) :
    Often (fun t => Ladder t (span H) H) := by
  have space : (H+H)*(2*(H+7+H)+15) ≤ span H + H*H := by
    unfold span
    rw [show 2*(H+7+H)+15=4*H+29 by omega, Nat.add_mul, Nat.mul_add,
      Nat.mul_left_comm H 4, Nat.mul_comm H 29]
    omega
  have o : Occ 0 (span H) 0 := fun A => ⟨A,by omega,fun j p q => by omega⟩
  intro A
  obtain ⟨v,l,_,left | right⟩ := two_clocks (PairFreedom.enough a) (H+H) (a:=H)
    (b:=H) (d:=H+7) rfl space (by omega) (by omega) o A
  · exact ⟨v,l,left⟩
  exact ⟨v+(H+7),by omega,right⟩

private theorem aligned_past {T h x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h≤x) (r : T+h≤y) (a : Word (x-h) (y-h) h) : Same x y := by
  intro t
  have eq (z : Nat) (u : T+h≤z) : center (z+t)=center (z-h+t%h) := by
    rw [←show z-h+h=z by omega]
    have hh : z-h+h-h=z-h := by omega
    rw [hh, Nat.add_right_comm _ h t, q _ (by omega)]
    exact aligned q (x:=z-h+t) (y:=z-h+t%h) (by omega) (by omega)
      (Nat.add_mod_mod (z-h) t h).symm rfl 0
  exact (eq x l).trans ((a _ (Nat.mod_lt t p)).trans (eq y r).symm)

/-- Only a quadratic length is needed for the recurring pair
obstruction. The threshold is independent of the onset T. -/
theorem fixed_pair {T h N : Nat} (p : 0<h) (q : Regular h T) (b : bound h≤N) :
    ∃ x A, Occ x 2 N ∧ ∀ y z, A≤y → A≤z → Outer y x 2 N → Outer z x 2 N → Read y z 2 := by
  apply Classical.byContradiction
  intro no
  have f : Island.FreePair N := by
    apply PairFreedom.shorter
    intro x o A
    apply Classical.byContradiction
    intro z
    exact no ⟨x,A,o,fun y u l r a c => Classical.byContradiction (fun m => z ⟨y,u,l,r,a,c,m⟩)⟩
  unfold bound at b
  have o := recurrent_at (H:=h+2) (Island.restrict f b)
  obtain ⟨x,y,l,r,m,e,d⟩ := conflict (T+h+2) o (fun i => f i _ (by omega))
  obtain ⟨_,_,u,v⟩ := Annulus.retreat p m e
  have z : Same (x-2) (y-2) := by
    apply aligned_past p q (by omega) (by omega)
    rw [show x-2-h=x-(h+2) by omega,show y-2-h=y-(h+2) by omega]
    exact u
  have len := Tight.minimum m
  exact d (fun i l => v (fun j _ => z j) i (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.DualLadder

namespace Ruliology.CellularAutomata.Rule30Orbit.Play
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 3000000

/-- Each move is made at actual ages at least A. The two visits need only
agree at sites 3,...,N+2. Both continuations start one tick later. -/
def Live (N A : Nat) : Nat → Nat → Prop
  | 0, t => A≤t
  | k+1, t => A≤t ∧ Live N A k (t+1) ∧
       ∃ y, A≤y ∧ Outer y t 2 N ∧ ¬Read t y 2 ∧ Live N A k (y+1)

variable {N A C : Nat}

theorem step {r t : Nat} (a : Live N A (r+1) t) : Live N A r (t+1) := a.2.1

theorem later {r d t : Nat} (a : Live N A (r+d) t) : Live N A r (t+d) := by
  induction d generalizing t with
  | zero => exact a
  | succ d ih =>
    rw [show t+(d+1)=t+1+d by omega]
    exact ih (step a)

def At (N A C x q : Nat) := ∃ u, x=u+q ∧ Live N A (C+q) u

theorem lower {x p q : Nat} (o : At N A C x q) (a : p≤q) : At N A C x p := by
  obtain ⟨u,rfl,l⟩ := o
  refine ⟨u+(q-p),by omega,later ?_⟩
  rwa [show C+p+(q-p)=C+q by omega]

/-- A disagreement shifts to the right at full speed. -/
theorem different {t y p : Nat} (a : Outer y t 2 N) (d : ¬Read t y 2) (s : 2*p≤N) :
    actual (y+p) (p+1) ≠ actual (t+p) (p+1) ∨ actual (y+p) (p+2) ≠ actual (t+p) (p+2) := by
  by_cases z : actual y 2 = actual t 2
  · apply Or.inl
    rw [show p+1=0+p+1 by omega]
    apply Three.rightmost (j:=0) (x:=y) (y:=t) _ p
    · intro i l h
      by_cases b : i=1
      · subst i;exact z
      exact a i (by omega) (by omega)
    intro h
    apply d
    intro i l
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact h.symm
    exact z.symm
  right
  rw [show p+2=1+p+1 by omega]
  exact Three.rightmost (j:=1) z p (fun i l u => a i l (by omega))

/-- Edit one pair while keeping everything to its right. Consuming one
tick leaves all smaller displacements available at the new age. -/
theorem pick {x p R q : Nat} (a : 2*R≤N) (o : At N A C x p)
    (b : p+2≤R) (l : q<p) (u v : Bool) :
    ∃ y, At N A C y q ∧ (∀ i, p+2<i → i≤R → actual y i=actual x i) ∧
      (actual y (p+1)≠u ∨ actual y (p+2)≠v) := by
  by_cases f : actual x (p+1)≠u ∨ actual x (p+2)≠v
  · exact ⟨x,lower o (by omega),fun _ _ _ => rfl,f⟩
  obtain ⟨t,rfl,w⟩ := o
  rw [show C+p=C+(p-1)+1 by omega, Live] at w
  obtain ⟨y,_,e,d,h⟩ := w.2.2
  have z : At N A C (y+p) (p-1) := ⟨y+1,by omega,h⟩
  refine ⟨y+p,lower z (by omega),?_,?_⟩
  · intro i j g
    have m := suffix (x:=y) (y:=t) (n:=2) (s:=R-(p+2)) (h:=p)
      (fun k j u => e k j (by omega)) (i-1) (by omega) (by omega)
    rwa [show i-1+1=i by omega] at m
  have eq₁ : actual (t+p) (p+1)=u := Classical.byContradiction (fun h => f (.inl h))
  have eq₂ : actual (t+p) (p+2)=v := Classical.byContradiction (fun h => f (.inr h))
  rw [←eq₁,←eq₂]
  exact different e d (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Play

namespace Ruliology.CellularAutomata.Rule30Orbit.Play
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
open Rule30TwoSidedInverse Rule30AgeEightInverse
open Rule30Realization (evol)
set_option maxHeartbeats 3000000
variable {N A C : Nat}

def Now (N A C x n w s : Nat) := ∃ y, At N A C y n ∧ Outer y x (n+w) s ∧
    ∃ k m, n≤k ∧ k+3*m+3≤n+w ∧ Mark y k m

private theorem entrance {x n w s : Nat} (a : 2*(n+w+s)≤N)
    (o : At N A C x (n+w)) (c : 7≤w) :
    ∃ y b r, At N A C y (r-3) ∧ Outer y x (n+w) s ∧ n+w≤b+2 ∧ b≤n+w ∧
      n+3≤r ∧ r<b ∧ ∀ i, r≤i → i≤b → actual y i=decide (i=b) := by
  let p := n+w-4
  have p4 : p+4=n+w := by unfold p;omega
  obtain ⟨y,r,e,z⟩ := pick (p:=p+2) (q:=p) a (lower o (by omega)) (by omega) (by omega) false false
  obtain ⟨t,u,g,f⟩ := pick (q:=p-1) a r (by omega) (by omega) true true
  have outer : Outer t x (n+w) s := fun i l h =>
    (g (i+1) (by omega) (by omega)).trans (e (i+1) (by omega) (by omega))
  have right : actual t (p+3)≠false ∨ actual t (p+4)≠false := by
    rw [g _ (by omega) (by omega),g _ (by omega) (by omega)]
    exact z
  by_cases b : actual t (p+2)=true
  · have j := Bool.eq_false_iff.mpr (f.resolve_right (fun q => q b))
    refine ⟨t,p+2,p+1,lower u (by omega),outer,by omega,by omega,by omega,by omega,?_⟩
    intro i l h
    rcases (show i=p+1 ∨ i=p+2 by omega) with rfl|rfl
    · rw [j,decide_eq_false (by omega)]
    rw [b,decide_eq_true rfl]
  have j := Bool.eq_false_iff.mpr b
  by_cases d : actual t (p+3)=true
  · refine ⟨t,p+3,p+2,lower u (by omega),outer,by omega,by omega,by omega,by omega,?_⟩
    intro i l h
    rcases (show i=p+2 ∨ i=p+3 by omega) with rfl|rfl
    · rw [j,decide_eq_false (by omega)]
    rw [d,decide_eq_true rfl]
  have m := Bool.eq_false_iff.mpr d
  have black := (by decide : ∀ b : Bool, b≠false → b=true) _ (right.resolve_left (fun q => q m))
  refine ⟨t,p+4,p+2,lower u (by omega),outer,by omega,by omega,by omega,by omega,?_⟩
  intro i l h
  rcases (show i=p+2 ∨ i=p+3 ∨ i=p+4 by omega) with rfl|rfl|rfl
  · rw [j,decide_eq_false (by omega)]
  · rw [m,decide_eq_false (by omega)]
  rw [black,decide_eq_true rfl]

private theorem prolong {x n w s b : Nat} (a : 2*(n+w+s)≤N) (f : ¬Now N A C x n w s)
    (hb : b≤n+w) (r : Nat) (u : n+3≤r) (l : r<b)
    (y : Nat) (v : At N A C y (r-3)) (e : Outer y x (n+w) s)
    (z : ∀ i, r≤i → i≤b → actual y i=decide (i=b)) :
    ∃ t, At N A C t n ∧ Outer t x (n+w) s ∧
      ∀ i, n+3≤i → i≤b → actual t i=decide (i=b) := by
  induction r using Nat.strongRecOn generalizing y with
  | ind r ih =>
    by_cases m : r=n+3
    · exact ⟨y,lower v (by omega),e,by rwa [←m]⟩
    obtain ⟨t,c,d,h⟩ := pick (q:=r-1-3) a v (by omega) (by omega) true true
    have right : Outer t x (n+w) s :=
      fun i j k => (d (i+1) (by omega) (by omega)).trans (e i j k)
    rw [show r-3+1=r-2 by omega, show r-3+2=r-1 by omega] at h
    have prev : actual t (r-1)=false := by
      apply Bool.eq_false_iff.mpr
      intro black
      have white := Bool.eq_false_iff.mpr (h.resolve_right (fun q => q black))
      have last : actual t r=false := by
        rw [d r (by omega) (by omega),z _ (by omega) (by omega),decide_eq_false (by omega)]
      apply f
      refine ⟨t,lower c (by omega),right,r-3,0,by omega,by omega,?_,?_,?_⟩
      · rwa [show r-3+1=r-2 by omega]
      · intro j hj
        rwa [show r-3+2+j=r-1 by omega]
      rwa [show r-3+3*0+3=r by omega]
    refine ih (r-1) (by omega) (by omega) (by omega) t c right (fun i j k => ?_)
    by_cases eq : i=r-1
    · rw [eq,prev,decide_eq_false (by omega)]
    exact (d i (by omega) (by omega)).trans (z i (by omega) k)

private theorem edge {y n b r : Nat} (age : 8≤r) (space : n+2+2*r≤b)
    (z : ∀ i, n+2≤i → i≤b → actual y i=decide (i=b)) :
    ∃ k m, b-r≤k ∧ k+3*m+3+r≤b+7 ∧ Mark (y+r) k m := by
  let x := fun i : Int => if i<(b:Int) then false else cell y i
  have black : x b=true := by
    simp only [x,Int.lt_irrefl,ite_false]
    exact (z b (by omega) (by omega)).trans (decide_eq_true rfl)
  have white : ∀ i : Int, i<b → x i=false := fun i l => ite_eq_left l
  have cone (t : Nat) : ∀ p : Int, n+2+(t:Int)≤p → evol x t p=cell (y+t) p := by
    induction t with
    | zero =>
      intro p l
      change x p=cell y p
      unfold x
      split
      next h =>
        have e := z p.toNat (by omega) (by omega)
        rw [decide_eq_false (by omega)] at e
        unfold actual at e
        rw [show (p.toNat:Int)=p by omega] at e; exact e.symm
      rfl
    | succ t ih =>
      intro p l
      rw [evol,←Nat.add_assoc y t,cell,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  let v := band (evol x r) ((b:Int)-r) 8
  have good : EdgeGood8 v=true := good8_of_age black white r age
  have bits (j : Nat) (l : j≤7) :
      actual (y+r) (b-r+j)=v.testBit (7-j) := by
    unfold v actual
    rw [testBit_band_lt _ _ _ _ (by omega),cone _ _ (by omega)]
    congr 1
    omega
  simp only [EdgeGood8,Bool.or_eq_true,beq_iff_eq] at good
  rcases good with h|h
  · refine ⟨b-r+2,0,by omega,by omega,?_,?_,?_⟩
    · rw [show b-r+2+1=b-r+3 by omega,bits 3 (by decide),h];decide
    · intro j l
      rw [show b-r+2+2+j=b-r+4 by omega,bits 4 (by decide),h];decide
    rw [show b-r+2+3*0+3=b-r+5 by omega,bits 5 (by decide),h];decide
  · refine ⟨b-r+1,1,by omega,by omega,?_,?_,?_⟩
    · rw [show b-r+1+1=b-r+2 by omega,bits 2 (by decide),h];decide
    · intro j l
      rw [show b-r+1+2+j=b-r+(3+j) by omega,bits _ (by omega)]
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with e|e|e|e <;> rw [e,h] <;> decide
    rw [show b-r+1+3*1+3=b-r+7 by omega,bits 7 (by decide),h];decide


/-- The same live scan places a marker at either of two requested
times. All the cells already chosen farther east are preserved. -/
theorem delay {x n w s r : Nat} (a : 2*(n+w+s)≤N) (o : At N A C x (n+w))
    (b : 8≤r) (c : 2*r+16≤w) (no : ¬Now N A C x n w s) :
    ∃ y, At N A C y n ∧ Outer y x (n+w) s ∧
      ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m := by
  have pass (y : Nat) (e : Outer y x (n+(w-7)) (7+s)) : Outer y x (n+w) s :=
    fun i l u => e i (by omega) (by omega)
  have f : ¬Now N A C x n (w-7) (7+s) := by
    rintro ⟨y,v,e,k,m,t,u,d⟩
    exact no ⟨y,v,pass y e,k,m,t,by omega,d⟩
  have l : 2*(n+(w-7)+(7+s))≤N := by omega
  obtain ⟨y,j,i,v,e,d,h,h₁,h₂,t⟩ := entrance (n:=n) (w:=w-7) (s:=7+s) l
    (lower o (by omega)) (by omega)
  obtain ⟨z,g,ex,field⟩ := prolong l f h i h₁ h₂ y v e t
  obtain ⟨k,m,u,p,mk⟩ := edge b (by omega : n+1+2+2*r≤j) field
  exact ⟨z,g,pass z ex,k,m,by omega,by omega,mk⟩

end Ruliology.CellularAutomata.Rule30Orbit.Play

namespace Ruliology.CellularAutomata.Rule30Orbit.Play
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
open DualLadder (span bound)
set_option maxHeartbeats 3000000
variable {N A C : Nat}

theorem trim {t k m : Nat} (z : Live N A k t) (l : m≤k) : Live N A m t := by
  induction m generalizing t k with
  | zero => cases k with
    | zero => exact z
    | succ k => exact z.1
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨q,r,u,v,w,g,k'⟩ := z
      exact ⟨q,ih r (by omega),u,v,w,g,ih k' (by omega)⟩

theorem scan (i : Nat) {a b d x R s : Nat}
    (steps : a+b=i) (space : i*(2*(d+a)+15)≤R+b*b) (cap : 2*(R+s+a)≤N)
    (sep : 7+b≤d) (budget : d+a<C) (o : At N A C x R) :
    ∃ t, Live N A (C-a) t ∧ Outer t x R s ∧ (Ladder t R a ∨ Ladder (t+d) R b) := by
  induction i generalizing a b d x R s with
  | zero =>
    rw [show a=0 by omega]
    obtain ⟨v,rfl,h⟩ := o
    exact ⟨_,later h,fun _ _ _ => rfl,.inl trivial⟩
  | succ i ih =>
    cases a with
    | zero =>
      obtain ⟨v,rfl,h⟩ := o
      exact ⟨_,later h,fun _ _ _ => rfl,.inl trivial⟩
    | succ a =>
      cases b with
      | zero =>
        obtain ⟨v,rfl,h⟩ := o
        have h' := later h
        exact ⟨_,trim h' (by omega),fun _ _ _ => rfl,.inr trivial⟩
      | succ b =>
        rw [Nat.succ_mul] at space
        let W := 2*(d+(a+1))+14
        have win : 2*d+16≤W := by unfold W; omega
        have rem : (b+1)*(b+1)≤i*(2*(d+(a+1))+15) := Nat.mul_le_mul (by omega) (by omega)
        have cost : i*(W+1)+(W+1) ≤ R+(b+1)*(b+1) := space
        let n := R-(W+1)
        have size : R=n+1+W := by unfold n W;omega
        rw [size] at o ⊢
        by_cases ready : Now N A C x (n+1) W s
        · obtain ⟨y,ry,ex,k,m,c,u,e⟩ := ready
          obtain ⟨z,rfl,l⟩ := ry
          have oz : At N A C (z+n) n := ⟨z,rfl,trim l (by omega)⟩
          have pay : i*(2*(d+1+a)+15) ≤ n+(b+1)*(b+1) := by
            rw [show 2*(d+1+a)+15=W+1 by unfold W;omega]
            omega
          obtain ⟨v,q,g,h⟩ := ih (a:=a) (b:=b+1) (d:=d+1) (s:=W+s+2) (by omega)
            pay (by omega) (by omega) (by omega) oz
          have f : Outer (v+1) (z+(n+1)) (n+1) (W+s) := by
            rw [←Nat.add_assoc z n 1]
            exact suffix (n:=n) (s:=W+s) (h:=1) g
          rw [show C-a=C-(a+1)+1 by omega] at q
          refine ⟨v+1,step q,fun j p r => (f j (by omega) (by omega)).trans (ex j p r),?_⟩
          rcases h with left | right
          · exact .inl ⟨by omega,k,m,u,carry f c (by omega) e,wider left (by omega)⟩
          rw [show v+1+d=v+(d+1) by omega]
          exact .inr (wider right (by omega))
        obtain ⟨y,ry,ex,k,m,c,u,e⟩ :=
          delay (r:=d) (by omega) o (by omega) win ready
        have pay : i*(2*(d-1+(a+1))+15) ≤ n+b*b := by
          rw [show W+1=2*(d-1+(a+1))+15+1+1 by unfold W;omega,
            Nat.mul_succ, Nat.mul_succ, Nat.succ_mul b, Nat.mul_succ b] at cost
          unfold W at size
          omega
        obtain ⟨v,q,g,h⟩ := ih (a:=a+1) (b:=b) (d:=d-1) (s:=W+s+1) (by omega)
          pay (by omega) (by omega) (by omega) (lower ry (by omega))
        refine ⟨v,q,fun j p r => (g j (by omega) (by omega)).trans (ex j p r),?_⟩
        rcases h with left | right
        · exact .inl (wider left (by omega))
        have f := suffix (x:=v) (y:=y) (h:=d) (n:=n) (s:=W+1-2*d)
          (fun j p r => g j p (by omega))
        rw [show v+(d-1)=v+d-1 by omega] at right
        exact .inr ⟨by omega,k,m,by omega,carry f (by omega) (by omega) e,wider right (by omega)⟩

private theorem aligned_past {T h x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h≤x) (r : T+h≤y) (a : Word (x-h) (y-h) h) : Same x y := by
  intro t
  have eq (z : Nat) (u : T+h≤z) : center (z+t)=center (z-h+t%h) := by
    rw [←show z-h+h=z by omega]
    have hh : z-h+h-h=z-h := by omega
    rw [hh, Nat.add_right_comm _ h t, q _ (by omega)]
    exact aligned q (x:=z-h+t) (y:=z-h+t%h) (by omega) (by omega)
      (Nat.add_mod_mod (z-h) t h).symm rfl 0
  exact (eq x l).trans ((a _ (Nat.mod_lt t p)).trans (eq y r).symm)

def depth (H : Nat) := 2*H+8+span H

/-- A single finite tree, without recurrence assumptions. -/
theorem finish {H u : Nat} (b : 2*(span H+H)≤N) (g : Live N A (depth H) u) :
    ∃ x y, A≤x ∧ A≤y ∧ Ladder x (span H) H ∧ Annulus.Rim x y 2 (span H) ∧ ¬Read x y 2 := by
  have space : (H+H)*(2*(H+7+H)+15) ≤ span H + H*H := by
    unfold span
    rw [show 2*(H+7+H)+15=4*H+29 by omega, Nat.add_mul, Nat.mul_add,
      Nat.mul_left_comm H 4, Nat.mul_comm H 29]
    omega
  have atRoot : At N A (2*H+8) (u+span H) (span H) := ⟨u,rfl,g⟩
  obtain ⟨v,l,_,a⟩ := scan (H+H) (a:=H) (b:=H) (d:=H+7) (s:=0)
    rfl space (by omega) (by omega) (by omega) atRoot
  have done : ∃ x, Live N A 1 x ∧ Ladder x (span H) H := by
    rcases a with left|right
    · exact ⟨v,trim l (by omega),left⟩
    exact ⟨v+(H+7),later (trim l (by omega)),right⟩
  obtain ⟨x,⟨u,_,y,v,o,d,_⟩,z⟩ := done
  refine ⟨x,y,u,v,z,?_,d⟩
  intro i j k
  have e := o (i-1) (by omega) (by omega)
  rwa [show i-1+1=i by omega,eq_comm] at e

theorem no_play {h T t : Nat} (p : 0<h) (q : Regular h T) (b : bound h≤N) (l : T+h+2≤A) :
    ¬Live N A (depth (h+2)) t := by
  intro g
  obtain ⟨x,y,u,v,m,e,d⟩ := finish b g
  obtain ⟨_,_,a,w⟩ := Annulus.retreat p m e
  have z : Same (x-2) (y-2) := by
    apply aligned_past p q (by omega) (by omega)
    rw [show x-2-h=x-(h+2) by omega,show y-2-h=y-(h+2) by omega]
    exact a
  have len := Tight.minimum m
  exact d (fun i l => w (fun j _ => z j) i (by omega))

/-- All ages can start at zero. A hypothetical onset is paid for by
height in the annulus argument, without asking for late visits. -/
theorem problem1_of_trees (f : ∀ n, 0<n → ∃ N t, bound n≤N ∧ Live N 0 (depth (n+2)) t) :
    Problem1 := by
  apply Annulus.problem1_of_rims
  intro n p
  obtain ⟨N,t,b,g⟩ := f n p
  obtain ⟨x,y,_,_,r,e,d⟩ := finish b g
  exact ⟨x,y,2,_,r,e,d⟩

end Ruliology.CellularAutomata.Rule30Orbit.Play

namespace Ruliology.CellularAutomata.Rule30Orbit.LiveGrowth
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing Play
set_option maxHeartbeats 3000000

variable {N A C R x t k d : Nat}

/-- At a single terminal age, branch at every second displacement.
The 2^d resulting words at sites +3 through +(2d+2) differ, while
all bits to their right through R are unchanged. -/
theorem expand (u : 2*R≤N) (b : 2*d+2≤R) (a : At N A C x (2*d)) :
    ∃ f : Nat → Nat,
      (∀ i, i<2^d → Live N A C (f i) ∧
        ∀ j, 2*d+2<j → j≤R → actual (f i) j = actual x j) ∧
      ∀ i j, i<2^d → j<2^d → Outer (f i) (f j) 2 (2*d) → i=j := by
  induction d generalizing x with
  | zero =>
    obtain ⟨y,rfl,l⟩ := a
    exact ⟨fun _ => x,fun i _ => ⟨l,fun _ _ _ => rfl⟩,fun i j m n _ => by simp at m n;omega⟩
  | succ d ih =>
    let p := 2*(d+1)
    obtain ⟨y,l,e,h⟩ := pick (p:=p) (q:=2*d) u a b (by unfold p;omega)
       (actual x (p+1)) (actual x (p+2))
    obtain ⟨f,cf,df⟩ := ih (by omega) (lower a (by omega))
    obtain ⟨g,cg,dg⟩ := ih (by omega) l
    have diff (i j : Nat) (m : i<2^d) (n : j<2^d) (v : Outer (g j) (f i) 2 p) : False := by
      have eq (r : Nat) (lo : p<r) (hi : r≤p+2) : actual y r = actual x r := by
        have z := v (r-1) (by unfold p at *;omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1≤r)] at z
        exact ((cg j n).2 r (by unfold p at *;omega) (by unfold p at *;omega)).symm.trans
          (z.trans ((cf i m).2 r (by unfold p at *;omega) (by unfold p at *;omega)))
      exact h.elim (fun l => l (eq _ (by omega) (by omega))) (fun l => l (eq _ (by omega) (by omega)))
    rw [Nat.pow_succ]
    refine ⟨fun i => if i<2^d then f i else g (i-2^d),?_,?_⟩
    · intro i m
      dsimp only
      split
      · rename_i h
        exact ⟨(cf i h).1,fun j a b => (cf i h).2 j (by omega) b⟩
      have q := cg (i-2^d) (by omega)
      exact ⟨q.1,fun j a b => (q.2 j (by omega) b).trans (e j a b)⟩
    intro i j m n v
    dsimp only at v
    split at v <;> split at v
    · exact df i j (by omega) (by omega) (fun r l h => v r l (by omega))
    · exact (diff i (j-2^d) (by omega) (by omega) (fun r l h => (v r l h).symm)).elim
    · exact (diff j (i-2^d) (by omega) (by omega) v).elim
    have := dg (i-2^d) (j-2^d) (by omega) (by omega) (fun r l h => v r l (by omega))
    omega

/-- Every finite eastern prefix eventually seen is recurrent, with
one common (non-effective) cutoff for its length. -/
private theorem regulars (r : Nat) : ∃ A, ∀ t, A≤t → Rec t r := by
  apply Classical.byContradiction
  intro no
  have bad : Often (fun t => ¬Rec t r) := by
    intro A
    apply Classical.byContradiction
    intro g
    exact no ⟨A,fun t l => Classical.byContradiction (fun z => g ⟨t,l,z⟩)⟩
  obtain ⟨t,neg,o⟩ := refine_box bad r
  apply neg
  intro B
  obtain ⟨v,b,_,e,_⟩ := o B
  exact ⟨v,b,e⟩

/-- Deep games after every cutoff require exponential recurrent vocabulary
on the actual orbit, even if the roots, widths and depths vary with A. -/
theorem recurrent (h : ∀ A, ∃ N k t, 2*(2*d+2)≤N ∧ 2*d≤k ∧ Live N A k t) :
    ∃ f : Nat → Nat, (∀ i, i<2^d → Occ (f i) 2 (2*d)) ∧
      ∀ i j, i<2^d → j<2^d → Outer (f i) (f j) 2 (2*d) → i=j := by
  obtain ⟨A,ok⟩ := regulars (2*d+2)
  obtain ⟨N,k,t,u,m,z⟩ := h A
  have a : At N A (k-2*d) (t+2*d) (2*d) := ⟨t,rfl,by rwa [Nat.sub_add_cancel m]⟩
  obtain ⟨f,r,s⟩ := expand u (Nat.le_refl _) a
  refine ⟨f,fun i v => ?_,s⟩
  have l : A≤f i := by
    have w := (r i v).1
    cases e : k-2*d with
    | zero => rw [e] at w;exact w
    | succ n => rw [e] at w;exact w.1
  exact leftOcc (ok _ l) (by omega)

/-- A far black cell at the terminal time is preserved under every
branch change. Every visited age must therefore be old enough. -/
theorem late {j : Nat} (a : Live N 0 k t) (lo : A+k+2<j) (hi : j+k≤N+2)
    (dark : actual (t+k) j ≠ false) : Live N A k t := by
  induction k generalizing t with
  | zero =>
    change A≤t
    apply Classical.byContradiction
    intro h
    exact dark (Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega))
  | succ k ih =>
    obtain ⟨_,l,y,_,o,d,r⟩ := a
    have z := suffix (x:=y) (y:=t) (n:=2) (s:=N-2*(k+1)) (h:=k+1)
      (fun i b c => o i b (by omega)) (j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤j)] at z
    have h : actual (y+(k+1)) j ≠ false := fun e => dark (z.symm.trans e)
    have ox : A≤t := by
      apply Classical.byContradiction
      intro q
      exact dark (Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega))
    have oy : A≤y := by
      apply Classical.byContradiction
      intro q
      exact h (Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega))
    rw [show t+(k+1)=t+1+k by omega] at dark
    rw [show y+(k+1)=y+1+k by omega] at h
    exact ⟨ox,ih l (by omega) (by omega) dark,y,oy,o,d,ih r (by omega) (by omega) h⟩

/-- Trading linear extra depth and width for any specified age floor.
The root can change. No recurrence or periodicity is assumed. -/
theorem shift {m : Nat} (size : 2*(A+k+5)≤N) (deep : A+k+3≤m)
    (z : Live N 0 m t) : ∃ u, Live N A k u := by
  let p := A+k+3
  have a : At N 0 0 (t+p) p := ⟨t,rfl,trim z (by unfold p;omega)⟩
  obtain ⟨x,⟨u,rfl,r⟩,_,e⟩ := pick (R:=A+k+5) (q:=k) size a (by unfold p;omega)
      (by unfold p;omega) false false
  rw [Nat.zero_add] at r
  refine ⟨u,?_⟩
  rcases e with h|h <;> exact late r (by unfold p;omega) (by unfold p;omega) h

/-- Even games starting at age zero, with cofinally large widths
and depths jointly, force exponential recurrent vocabulary. -/
theorem cofinal (h : ∀ m, ∃ N k t, m≤N ∧ m≤k ∧ Live N 0 k t) (d : Nat) :
    ∃ f : Nat → Nat, (∀ i, i<2^d → Occ (f i) 2 (2*d)) ∧
      ∀ i j, i<2^d → j<2^d → Outer (f i) (f j) 2 (2*d) → i=j := by
  apply recurrent
  intro A
  obtain ⟨N,k,t,r,s,z⟩ := h (2*(A+2*d+5))
  obtain ⟨u,w⟩ := shift (A:=A) (k:=2*d) r (by omega) z
  exact ⟨N,2*d,u,by omega,by omega,w⟩

end Ruliology.CellularAutomata.Rule30Orbit.LiveGrowth

namespace Ruliology.CellularAutomata.Rule30Orbit.Play
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 3000000

/-- At this cutoff the given word at +3,...,+N+2 has just one preceding pair. -/
def Fixed (N A y : Nat) := ∀ t, A≤t → Outer t y 2 N → Read y t 2

/-- A failed tree always ends in a genuine forced pair. Every substitution
preserves the far observation, including when the alternate age is smaller. -/
theorem descend {N A x D s t k : Nat} (low : A≤t)
    (lo : k+2≤D) (hi : D+s+k≤N+2) (obs : Outer (t+k) x D s)
    (stop : ¬Live N A k t) :
    ∃ y d, A≤y ∧ 0<d ∧ d≤k ∧ Fixed N A y ∧
      ∀ z, Outer z y 2 N → Outer (z+d) x D s := by
  induction k generalizing t with
  | zero => exact False.elim (stop low)
  | succ k ih =>
    have pass (u : Nat) (e : Outer u t 2 N) : Outer (u+(k+1)) x D s := by
      have m := suffix (n:=2) (s:=N-2*(k+1)) (h:=k+1) (x:=u) (y:=t)
        (fun i j l => e i j (by omega))
      exact fun i j l => (m i (by omega) (by omega)).trans (obs i j l)
    by_cases f : Fixed N A t
    · exact ⟨t,k+1,low,by omega,by omega,f,pass⟩
    have child : ∃ u, A≤u ∧ Outer u t 2 N ∧ ¬ Live N A k (u+1) := by
      by_cases b : Live N A k (t+1)
      · apply Classical.byContradiction
        intro no
        apply f
        intro u a o
        apply Classical.byContradiction
        intro d
        exact stop ⟨low,b,u,a,o,d,Classical.byContradiction (fun r => no ⟨u,a,o,r⟩)⟩
      exact ⟨t,low,fun _ _ _ => rfl,b⟩
    obtain ⟨u,a,o,r⟩ := child
    have v := pass u o
    rw [show u+(k+1)=u+1+k by omega] at v
    obtain ⟨y,d,l,p,b,g,h⟩ := ih (by omega) (by omega) (t:=u+1) (by omega) v r
    exact ⟨y,d,l,p,by omega,g,h⟩

/-- No recurrence assumption. At every late visit to any outer word there
exists an autonomous antecedent, fixed on the entire specified tail. -/
theorem at_visit {T h D s N x A : Nat} (p : 0<h) (q : Regular h T)
    (lo : depth (h+2)+2≤D) (hi : D+s+depth (h+2)≤N+2)
    (cut : T+h+2≤A) (age : A+depth (h+2)≤x) :
    ∃ y d, A≤y ∧ 0<d ∧ d≤depth (h+2) ∧ Fixed N A y ∧
      ∀ z, Outer z y 2 N → Outer (z+d) x D s := by
  have b : DualLadder.bound h≤N := by
    unfold DualLadder.bound
    unfold depth at lo hi
    omega
  apply descend (t:=x-depth (h+2)) (by omega) lo hi _ (no_play p q b cut)
  rw [Nat.sub_add_cancel (by omega : depth (h+2)≤x)]
  exact fun _ _ _ => rfl

/-- The recurrent version allows an individual age threshold for all
visits to the resulting word. -/
theorem cover {T h D s N x : Nat} (p : 0<h) (q : Regular h T)
    (lo : depth (h+2)+2≤D) (hi : D+s+depth (h+2)≤N+2) (o : Occ x D s) :
    ∃ y d, 0<d ∧ d≤depth (h+2) ∧ Occ y 2 N ∧ ¬PairFreedom.Divide y N ∧
      ∀ z, Outer z y 2 N → Outer (z+d) x D s := by
  have many : Often (fun y => ∃ d A, 0<d ∧ d≤depth (h+2) ∧ Fixed N A y ∧
      ∀ z, Outer z y 2 N → Outer (z+d) x D s) := by
    intro L
    let A := T+h+2+L
    obtain ⟨t,l,r⟩ := o (A+depth (h+2))
    obtain ⟨y,d,g,u,b,f,j⟩ := at_visit (s:=s) p q lo hi (by unfold A;omega : T+h+2≤A) l
    exact ⟨y,by unfold A at g;omega,d,A,u,b,f,fun z e i m n => (j z e i m n).trans (r i m n)⟩
  obtain ⟨y,⟨d,A,u,b,f,j⟩,r⟩ := refine_box many (2+N)
  refine ⟨y,d,u,b,?_,?_,j⟩
  · intro B
    obtain ⟨t,l,_,e,_⟩ := r B
    exact ⟨t,l,fun i _ k => (e i k).symm⟩
  intro w
  obtain ⟨t,v,l,g,e,c,z⟩ := w A
  exact z (fun i h => (f t l e i h).symm.trans (f v g c i h))

end Ruliology.CellularAutomata.Rule30Orbit.Play

namespace Ruliology.CellularAutomata.Rule30Orbit.VisitCount
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing Play
set_option maxHeartbeats 2500000
open scoped Classical

/-- Number of visits in [a,a+L). -/
noncomputable def num (a : Nat) (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | L+1 => num a P L + if P (a+L) then 1 else 0

variable {P Q U : Nat → Prop} {L N a A k q m : Nat}

theorem mono (f : ∀ t, a≤t → P t → Q t) : num a P L ≤ num a Q L := by
  induction L with
  | zero => simp [num]
  | succ L ih =>
    rw [num,num]
    by_cases e : P (a+L)
    · rw [ite_eq_left e,ite_eq_left (f _ (by omega) e)];omega
    rw [ite_eq_right e];omega

theorem add (f : ∀ t, a≤t → P t → Q t ∨ U t) : num a P L ≤ num a Q L + num a U L := by
  induction L with
  | zero => simp [num]
  | succ L ih =>
    rw [num,num,num]
    by_cases e : P (a+L)
    · rw [ite_eq_left e]
      rcases f _ (by omega) e with h|h <;> rw [ite_eq_left h] <;> omega
    rw [ite_eq_right e];omega

theorem partition (P Q : Nat → Prop) :
    num a (fun t => P t ∧ Q t) L + num a (fun t => P t ∧ ¬ Q t) L = num a P L := by
  induction L with
  | zero => simp [num]
  | succ L ih =>
    rw [num,num,num]
    by_cases u : P (a+L) <;> by_cases v : Q (a+L) <;> simp [u,v] <;> omega

theorem all (o : ∀ t, a≤t → P t) : num a P L=L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [num,ih,ite_eq_left (o _ (by omega))]

theorem none (o : ∀ t, a≤t → ¬P t) : num a P L=0 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [num,ih,ite_eq_right (o _ (by omega))]

theorem shift (a L : Nat) (P : Nat → Prop) :
    num a (fun t => P (t+1)) L ≤ num a P L + 1 := by
  have z : num a (fun t => P (t+1)) L + (if P a then 1 else 0) = num a P (L+1) := by
    induction L with
    | zero => simp [num]
    | succ L ih =>
      rw [num, Nat.add_right_comm, ih]
      rw [Nat.add_assoc a];rfl
  rw [num] at z
  by_cases h : P (a+L) <;> simp only [h,ite_true,ite_false] at z <;> omega

/-- A single exceptional-pair test for the given interval.
On every suffix, the number of hits with any one pair is at most
q times the number of other hits plus a slack m. -/
def Balanced (a L N q m : Nat) := ∀ y,
    num a (fun t => Outer t y 2 N ∧ Read y t 2) L ≤
      q * num a (fun t => Outer t y 2 N ∧ ¬ Read y t 2) L + m

/-- Partition by the N observed bits. In every fiber, P can occur
with at most one pair, all other hits lie in Q. -/
theorem charge (bal : Balanced a L N q m)
    (dis : ∀ t, P t → ¬Q t)
    (law : ∀ u, P u → ∀ v, a≤v → Outer v u 2 N → ¬Read u v 2 → Q v) :
    num a P L ≤ q*num a Q L + 2^N*m := by
  have aux (i j : Nat) (w : Nat → Bool) (eq : j+i=N) :
      let Z := fun t => ∀ n : Nat, n<j → actual t (n+3)=w n
      num a (fun t => P t ∧ Z t) L ≤ q*num a (fun t => Q t ∧ Z t) L + 2^i*m := by
    induction i generalizing j w with
    | zero =>
      subst N
      simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at *
      let Z := fun t => ∀ n : Nat, n<j → actual t (n+3)=w n
      by_cases e : ∃ u, P u ∧ Z u
      · obtain ⟨u,pu,zu⟩ := e
        have eqv (v : Nat) : Z v ↔ Outer v u 2 j := by
          constructor
          · intro r n l h
            have b := (r (n-2) (by omega)).trans (zu _ (by omega)).symm
            rwa [show n-2+3=n+1 by omega] at b
          intro r n l
          exact (r (n+2) (by omega) (by omega)).trans (zu n l)
        have l : num a (fun t => P t ∧ Z t) L ≤ num a (fun t => Outer t u 2 j ∧ Read u t 2) L := by
          apply mono
          intro v age h
          have b := (eqv v).mp h.2
          refine ⟨b,?_⟩
          exact Classical.byContradiction (fun d => dis v h.1 (law u pu v age b d))
        have r : num a (fun t => Outer t u 2 j ∧ ¬Read u t 2) L ≤ num a (fun t => Q t ∧ Z t) L := by
          apply mono
          intro v age h
          exact ⟨law u pu v (by omega) h.1 h.2,(eqv v).mpr h.1⟩
        exact Nat.le_trans (Nat.le_trans l (bal u))
          (Nat.add_le_add_right (Nat.mul_le_mul_left q r) _)
      rw [none (fun t _ g => e ⟨t,g⟩)]
      omega
    | succ i ih =>
      let Z := fun t => ∀ n : Nat, n<j → actual t (n+3)=w n
      let bit := fun t => actual t (j+3)=true
      have sub (b : Bool) :
          num a (fun t => (P t ∧ Z t) ∧ actual t (j+3)=b) L ≤
          q*num a (fun t => (Q t ∧ Z t) ∧ actual t (j+3)=b) L + 2^i*m := by
        let w' := fun n => if n=j then b else w n
        have v := ih (j+1) w' (by omega)
        have e (t : Nat) : (∀ n : Nat, n<j+1 → actual t (n+3)=w' n) ↔ Z t ∧ actual t (j+3)=b := by
          constructor
          · intro h
            refine ⟨fun n l => ?_,?_⟩
            · simpa only [w',ite_eq_right (by omega : n≠j)] using h n (by omega)
            simpa [w'] using h j (by omega)
          rintro ⟨g,h⟩ n l
          unfold w';split
          · subst n;exact h
          exact g n (by omega)
        dsimp only at v
        simpa only [e, and_assoc] using v
      have u := sub true
      have v := sub false
      have f := partition (a:=a) (L:=L) (fun t => P t ∧ Z t) bit
      have g := partition (a:=a) (L:=L) (fun t => Q t ∧ Z t) bit
      simp only [bit,Bool.not_eq_true] at f g
      change num a (fun t => P t ∧ Z t) L ≤ q*num a (fun t => Q t ∧ Z t) L + 2^(i+1)*m
      rw [←f,←g,Nat.mul_add,Nat.pow_succ,Nat.mul_comm (2^i) 2, Nat.mul_assoc 2]
      omega
  have f := aux N 0 (fun _ => false) (by omega)
  simpa using f

end Ruliology.CellularAutomata.Rule30Orbit.VisitCount

namespace Ruliology.CellularAutomata.Rule30Orbit.GameAges
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing Play
open DualLadder (bound)
set_option maxHeartbeats 1500000

/-- The precise premise of Play.problem1_of_trees. -/
def Trees := ∀ n, 0<n → ∃ N t, bound n≤N ∧ Live N 0 (depth (n+2)) t

theorem restrict {N M A k t : Nat} (h : Live N A k t) (m : M≤N) : Live M A k t := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    obtain ⟨a,b,y,c,o,d,e⟩ := h
    exact ⟨a,ih b,y,c,(fun i l u => o i l (by omega)),d,ih e⟩

theorem jointly (h : Trees) (m : Nat) : ∃ N k t, m≤N ∧ m≤k ∧ Live N 0 k t := by
  obtain ⟨N,t,b,o⟩ := h (m+1) (by omega)
  refine ⟨N,depth (m+1+2),t,?_,?_,o⟩
  · unfold DualLadder.bound at b;omega
  unfold depth;omega

/-- The polynomial schedules with all cutoffs zero are equivalent
to separate universal quantification over width, cutoff and depth. -/
theorem exact_ages : Trees ↔ ∀ N A k, ∃ t, Live N A k t := by
  constructor
  · intro f N A k
    obtain ⟨M,r,t,b,l,g⟩ := jointly f (N+2*(A+k+5))
    obtain ⟨u,z⟩ := LiveGrowth.shift (A:=A) (k:=k) (by omega) (by omega) g
    exact ⟨u,restrict z (by omega)⟩
  intro f n _
  obtain ⟨t,h⟩ := f (bound n) 0 (depth (n+2))
  exact ⟨bound n,t,Nat.le_refl _,h⟩

/-- An unconditional implication from the exact tree criterion to
exponential growth of the recurrent language at sites +3 onward. -/
theorem cost (h : Trees) (d : Nat) :
    ∃ f : Nat → Nat, (∀ i, i<2^d → Occ (f i) 2 (2*d)) ∧
      ∀ i j, i<2^d → j<2^d → Outer (f i) (f j) 2 (2*d) → i=j :=
  LiveGrowth.cofinal (jointly h) d
end Ruliology.CellularAutomata.Rule30Orbit.GameAges

namespace Ruliology.CellularAutomata.Rule30Orbit.VisitCount
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing Play
set_option maxHeartbeats 3000000
open scoped Classical

/-- The boundary loses at most one age per step. The charge for m
exceptional hits is per word, not per hit in an earlier layer. -/
def loss (N q m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (q+1)*(loss N q m k+1)+2^N*m

theorem count {N a L q m : Nat} (bal : Balanced a L N q m) (k : Nat) :
    num a (fun t => ¬Live N a k t) L ≤ loss N q m k := by
  induction k with
  | zero =>
    rw [none (fun _ l f => f l)]
    exact Nat.zero_le _
  | succ k ih =>
    let bad := fun t => ¬Live N a k (t+1)
    let fresh := fun t => a≤t ∧ ¬Live N a (k+1) t ∧ Live N a k (t+1)
    have r : num a bad L ≤ loss N q m k+1 :=
      Nat.le_trans (shift a L (fun t => ¬Live N a k t)) (by omega)
    have z : num a fresh L ≤ q*num a bad L + 2^N*m := by
      apply charge bal
      · exact fun t h f => f h.2.2
      intro u g v l e n b
      exact g.2.1 ⟨g.1,g.2.2,v,l,e,n,b⟩
    have d : num a (fun t => ¬Live N a (k+1) t) L ≤ num a fresh L + num a bad L := by
      apply add
      intro t l f
      by_cases h : Live N a k (t+1)
      · exact .inl ⟨l,f,h⟩
      exact .inr h
    rw [loss, Nat.succ_mul]
    have := Nat.mul_le_mul_left q r
    omega

/-- A finite, quantitative obstruction. For every interval after
T+h+2 longer than the stated loss there is a word and pair whose hits
outnumber q times the other pairs' hits by more than m. -/
theorem heavy {T h N a L : Nat} (p : 0<h) (ep : Regular h T) (b : DualLadder.bound h≤N)
    (l : T+h+2≤a) (q m : Nat) (size : loss N q m (depth (h+2))<L) :
    ∃ y, q * num a (fun t => Outer t y 2 N ∧ ¬Read y t 2) L + m <
          num a (fun t => Outer t y 2 N ∧ Read y t 2) L := by
  apply Classical.byContradiction
  intro n
  have bal : Balanced a L N q m := fun y =>
    Nat.le_of_not_gt (fun f => n ⟨y,f⟩)
  have v := count bal (depth (h+2))
  rw [all (fun t _ => no_play p ep b l)] at v
  omega

/-- No late cutoff in this sufficient test. A sufficiently large
putative period parameter also pays for any finite onset. -/
theorem problem1_of_balance (f : ∀ n, 0<n → ∃ a N L q m,
    DualLadder.bound n≤N ∧ loss N q m (depth (n+2))<L ∧ Balanced a L N q m) :
    Problem1 := by
  apply problem1_of_trees
  intro n p
  obtain ⟨a,N,L,q,m,b,l,bal⟩ := f n p
  have c := count bal (depth (n+2))
  have yes : ∃ t, Live N a (depth (n+2)) t := by
    apply Classical.byContradiction
    intro no
    rw [all (fun t _ h => no ⟨t,h⟩)] at c
    omega
  obtain ⟨t,r⟩ := yes
  have relax (j u : Nat) (z : Live N a j u) : Live N 0 j u := by
    induction j generalizing u with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      obtain ⟨_,o,y,_,e,d,w⟩ := z
      exact ⟨by omega,ih _ o,y,by omega,e,d,ih _ w⟩
  exact ⟨N,t,b,relax _ _ r⟩

end Ruliology.CellularAutomata.Rule30Orbit.VisitCount
