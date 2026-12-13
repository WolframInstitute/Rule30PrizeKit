module

public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Orbit.Cones
public import Ruliology.CellularAutomata.Rule30Orbit.Game

/-!
# Rule 30 orbit comparisons — FarSide

Count coverage of far eastern cones. Relate the resulting density and
cost estimates to the lengths of plays needed to contradict periodicity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.FarCone
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
open Rule30TwoSidedInverse Rule30AgeEightInverse
open Rule30Realization (evol)
set_option maxHeartbeats 3000000

/-- A far eastern word at sites D+1,...,D+s of age x.
E is the allowed delay. The full cone stays to the right of +2. -/
structure Target where
  x : Nat
  D : Nat
  s : Nat
  E : Nat
  safe : E+2≤D

def widthAt (g : Target) (d : Nat) := g.D+g.s+d
def hits (g : Target) (y d : Nat) := Outer (y+d) g.x g.D g.s
def room (g : Target) := ∀ y d, d≤g.E → hits g y d →
    Rec y (widthAt g g.E) → PairFreedom.Divide y (widthAt g g.E-2)

private theorem pass {g : Target} {x y n d : Nat} (u : n+d≤g.D)
    (a : Outer y x n (widthAt g d-n)) (f : hits g x d) : hits g y d := by
  have b : Outer y x (g.D-d) (g.s+2*d) :=
    fun i l r => a i (by omega) (by unfold widthAt;omega)
  have e := suffix b
  rw [Nat.sub_add_cancel (by omega : d≤g.D)] at e
  exact fun i l r => (e i l r).trans (f i l r)

/-- A local choice hypothesis only for completions of a specified exterior. -/
def Supply (x n s : Nat) := ∀ y, Rec y (n+s) → Outer y x n s →
    ∀ p, p+2≤n → ∀ u v : Bool,
    ∃ z, Rec z (n+s) ∧ (∀ i, p+2<i → i≤n+s → actual z i=actual y i) ∧
      (actual z (p+1)≠u ∨ actual z (p+2)≠v)

private theorem vary {x y p : Nat} (e : Outer x y 2 (2*p))
    (a : actual (x+p) (p+1)=actual (y+p) (p+1))
    (b : actual (x+p) (p+2)=actual (y+p) (p+2)) : Read x y 2 := by
  induction p with
  | zero =>
    intro i h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact a
    exact b
  | succ p ih =>
    have f := suffix (h:=p) (s:=2) (n:=2) (x:=x) (y:=y)
      (fun i l r => e i l (by omega))
    rw [←Nat.add_assoc x,←Nat.add_assoc y,actual_law,actual_law] at a b
    have g : actual (x+p) (p+3)=actual (y+p) (p+3) := f (p+2) (by omega) (by omega)
    have j : actual (x+p) (p+4)=actual (y+p) (p+4) := f (p+3) (by omega) (by omega)
    have inv : ∀ a b c d, rule a b c=rule d b c → a=d := by decide
    rw [g,j] at b
    have v := inv _ _ _ _ b
    rw [v,g] at a
    exact ih (fun i l r => e i l (by omega)) (inv _ _ _ _ a) v

private theorem offer {g : Target} (f : room g) {d n s x : Nat}
    (eq : n+s=widthAt g d) (cap : n+d≤g.E+2) (tar : hits g x d) :
    Supply x n s := by
  intro y recY yx p pp u v
  have safe := g.safe
  have w : hits g y d := pass (n:=n) (by omega)
    (by rw [←eq, Nat.add_sub_cancel_left]; exact yx) tar
  have r : Often (fun t => Outer (t+p) y (p+2) (n+s-(p+2))) := by
    intro A
    obtain ⟨z,l,b⟩ := recY (A+p)
    refine ⟨z-p,by omega,?_⟩
    dsimp only; rw [Nat.sub_add_cancel (by omega : p≤z)]
    exact fun i l h => (b _ (by omega)).symm
  let L := widthAt g g.E
  obtain ⟨c,e,o⟩ := refine_box r L
  have old : Rec c L := by
    intro A
    obtain ⟨t,l,_,b,_⟩ := o A
    exact ⟨t,l,b⟩
  have wc : hits g c (p+d) := by
    rw [hits,←Nat.add_assoc]
    apply pass (x:=y) (n:=p+2) (by omega) _ w
    rwa [←eq]
  have L2 : 2≤L := by unfold L widthAt;omega
  have occ : Occ c 2 (L-2) := leftOcc old (by omega)
  obtain ⟨a,b,q⟩ := PairFreedom.two_at occ (f c (p+d) (by omega) wc old)
  have uL : n+s+p≤L := by unfold L; unfold widthAt at *;omega
  have ae (i : Nat) (l : i<2) : Outer (a i) c 2 (L-2) := (b i l).2
  have choose : ∃ i, i<2 ∧ (actual (a i+p) (p+1)≠u ∨ actual (a i+p) (p+2)≠v) := by
    apply Classical.byContradiction
    intro no
    have e1 (i : Nat) (h : i<2) : actual (a i+p) (p+1)=u :=
      Classical.byContradiction (fun z => no ⟨i,h,Or.inl z⟩)
    have e2 (i : Nat) (h : i<2) : actual (a i+p) (p+2)=v :=
      Classical.byContradiction (fun z => no ⟨i,h,Or.inr z⟩)
    have ne : Read (a 0) (a 1) 2 := vary (p:=p)
      (fun j l h => (ae _ (by decide) j l (by omega)).trans (ae _ (by decide) j l (by omega)).symm)
      ((e1 _ (by decide)).trans (e1 _ (by decide)).symm)
      ((e2 _ (by decide)).trans (e2 _ (by decide)).symm)
    have := q 0 1 (by decide) (by decide) ne
    omega
  obtain ⟨i,l,ne⟩ := choose
  have F : Often (fun t => Outer (t+p) y (p+2) (n+s-(p+2)) ∧
      actual (t+p) (p+1)=actual (a i+p) (p+1) ∧
      actual (t+p) (p+2)=actual (a i+p) (p+2)) := by
    intro A
    obtain ⟨t,m,h⟩ := (b i l).1 A
    have o1 := suffix (s:=n+s-(p+2)) (h:=p) (n:=2) (x:=t) (y:=c)
      (fun j w v => (h j (by omega)).symm.trans (ae _ l j w (by omega)))
    have o2 := suffix (s:=2) (h:=p) (n:=0) (x:=t) (y:=a i)
      (fun j _ v => (h j (by omega)).symm)
    refine ⟨t,m,fun j w v => (o1 j (by omega) (by omega)).trans (e j w v),
      o2 p (by omega) (by omega), o2 (p+1) (by omega) (by omega)⟩
  have gf : Often (fun t => Outer t y (p+2) (n+s-(p+2)) ∧
      (actual t (p+1)≠u ∨ actual t (p+2)≠v)) := by
    intro A
    obtain ⟨t,m,yy,eq1,eq2⟩ := F A
    exact ⟨t+p,by omega,yy,by rw [eq1,eq2];exact ne⟩
  obtain ⟨z,⟨w,avoid⟩,o⟩ := refine_box gf (n+s)
  refine ⟨z,?_,?_,avoid⟩
  · intro A
    obtain ⟨t,l,_,e,_⟩ := o A
    exact ⟨t,l,e⟩
  intro j l h
  have := w (j-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤j)] at this


/- Local versions of the inherited Island and Packing arguments.
   All changes to a pair preserve the chosen far exterior.
   The edge argument is the existing private Island.edge verbatim. -/
private theorem sub {x y n s u v : Nat} (a : Supply x n s)
    (e : Outer y x n s) (l : u≤n) (m : u+v=n+s) : Supply y u v := by
  intro z r f p ip b c
  rw [m] at r ⊢
  exact a z r (fun i j k => (f i (by omega) (by omega)).trans (e i j k))
    p (by omega) b c

private theorem entrance {x n w s : Nat} (a : Supply x (n+w) s)
    (o : Often (fun t => Outer t x (n+w) s)) (c : 4≤w) :
    ∃ y b, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧ n+w≤b+2 ∧ b≤n+w ∧
      actual y (b-1)=false ∧ actual y b=true := by
  let p := n+w-4
  have p4 : p+4=n+w := by unfold p;omega
  rw [←p4] at o a ⊢
  obtain ⟨y₀,e₀,o₀⟩ := refine_box o (p+4+s)
  have r₀ : Rec y₀ (p+4+s) := by
    intro A
    obtain ⟨t,l,_,e,_⟩ := o₀ A
    exact ⟨t,l,e⟩
  obtain ⟨y,r,w,z⟩ := a y₀ r₀ e₀ (p+2) (by omega) false false
  have e : Outer y x (p+4) s :=
    fun i l m => (w (i+1) (by omega) (by omega)).trans (e₀ i l m)
  obtain ⟨t,u,g,f⟩ := a y r e p (by omega) true true
  have outer : Outer t x (p+4) s := fun i l h => (g (i+1) (by omega) (by omega)).trans (e i l h)
  have right : actual t (p+3)≠false ∨ actual t (p+4)≠false := by
    rw [g _ (by omega) (by omega),g _ (by omega) (by omega)]
    exact z
  by_cases b : actual t (p+2)=true
  · exact ⟨t,p+2,u,outer,by omega,by omega,Bool.eq_false_iff.mpr (f.resolve_right (fun q => q b)),b⟩
  by_cases d : actual t (p+3)=true
  · exact ⟨t,p+3,u,outer,by omega,by omega,Bool.eq_false_iff.mpr b,d⟩
  have m := Bool.eq_false_iff.mpr d
  exact ⟨t,p+4,u,outer,by omega,by omega,m,
    by cases e : actual t (p+4) <;> simp_all⟩

private theorem prolong {x n w s b : Nat} (a : Supply x (n+w) s) (f : ¬Can x n w s)
    (hb : b≤n+w) (r : Nat) (u : n+2≤r) (l : r<b)
    (y : Nat) (v : Rec y (n+w+s)) (e : Outer y x (n+w) s)
    (z : ∀ i, r≤i → i≤b → actual y i=decide (i=b)) :
    ∃ t, Rec t (n+w+s) ∧ Outer t x (n+w) s ∧
      ∀ i, n+2≤i → i≤b → actual t i=decide (i=b) := by
  induction r using Nat.strongRecOn generalizing y with
  | ind r ih =>
    by_cases m : r=n+2
    · exact ⟨y,v,e,by rwa [←m]⟩
    obtain ⟨t,c,d,h⟩ := a y v e (r-3) (by omega) true true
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
      refine ⟨t,c,right,r-3,0,by omega,by omega,?_,?_,?_⟩
      · rwa [show r-3+1=r-2 by omega]
      · intro j hj
        rwa [show r-3+2+j=r-1 by omega]
      rwa [show r-3+3*0+3=r by omega]
    refine ih (r-1) (by omega) (by omega) (by omega) t c right (fun i j k => ?_)
    by_cases eq : i=r-1
    · rw [eq,prev,decide_eq_false (by omega)]
    exact (d i (by omega) (by omega)).trans (z i (by omega) k)

/-- In a patch without a possible reset, any requested eastern suffix
can instead be realized after a long white run ending on black. -/
private theorem corridor {x n w s : Nat} (a : Supply x (n+w) s)
    (o : Often (fun t => Outer t x (n+w) s)) (c : 5≤w) (f : ¬Can x n w s) :
    ∃ y b, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧ n+w≤b+2 ∧ b≤n+w ∧
      ∀ i, n+2≤i → i≤b → actual y i=decide (i=b) := by
  obtain ⟨y,b,v,e,h,i,z,u⟩ := entrance a o (by omega)
  obtain ⟨t,m,d,r⟩ := prolong a f i (b-1) (by omega) (by omega) y v e (by
    intro j g k
    by_cases j' : j=b
    · rw [j',u,decide_eq_true rfl]
    rw [show j=b-1 by omega,z,decide_eq_false (by omega)])
  exact ⟨t,b,m,d,h,i,r⟩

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


/-- If one layer admits no reset anywhere in the available area, then
each layer at delay at least eight admits one inside its shrinking cone. -/
private theorem island {x n w s r : Nat} (a : Supply x (n+w) s)
    (o : Often (fun t => Outer t x (n+w) s)) (b : 8≤r) (c : 2*r+16≤w)
    (f : ¬Can x n w s) :
    ∃ y, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧
      ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m := by
  obtain ⟨z,h,g⟩ := refine_box o (n+w+s)
  have o' : Often (fun t => Outer t z (n+(w-7)) (7+s)) := by
    intro A
    obtain ⟨t,p,_,e,_⟩ := g A
    exact ⟨t,p,fun i l u => (e i (by omega)).symm⟩
  have pass (y : Nat) (e : Outer y z (n+(w-7)) (7+s)) : Outer y x (n+w) s :=
    fun i l u => (e i (by omega) (by omega)).trans (h i l u)
  have f' : ¬Can z n (w-7) (7+s) := by
    rintro ⟨y,v,e,k,m,t,u,d⟩
    rw [show n+(w-7)+(7+s)=n+w+s by omega] at v
    exact f ⟨y,v,pass y e,k,m,t,by omega,d⟩
  obtain ⟨y,j,v,e,d,l,t⟩ := corridor (sub a h (by omega) (by omega)) o' (by omega) f'
  rw [show n+(w-7)+(7+s)=n+w+s by omega] at v
  obtain ⟨k,m,l',u,d'⟩ := edge b (by omega : n+2+2*r≤j) t
  exact ⟨y,v,pass y e,k,m,by omega,by omega,d'⟩

/-- From the outermost subinterval towards the inside, appoint the
target layers in decreasing order. The delays leave a full light cone
inside each subinterval. -/
private theorem occupy {x n h w s : Nat} (law : Supply x (n+h*w) s) (size : 2*(8+h)+16≤w)
    (o : Occ x (n+h*w) s) (f : ¬Can x n (h*w) s) : Often (fun t => Outer t x (n+h*w) s ∧ Ladder (t+7+h) (n+h*w) h) := by
  let R := n+h*w
  let B := fun i => n+i*w
  have go (i : Nat) (l : i≤h) (v : Nat)
      (p : Occ v (B i) (R+s-B i))
      (z : Outer v x R s) :
      Often (fun t => Outer t v (B i) (R+s-B i) ∧ Ladder (t+7+i) (B i) i) := by
    induction i generalizing v with
    | zero => intro A;obtain ⟨t,b,r⟩ := p A;exact ⟨t,b,r,trivial⟩
    | succ i ih =>
      have hi : B (i+1)≤R := Nat.add_le_add_left (Nat.mul_le_mul_right w l) n
      have eq : B (i+1)=B i+w := by unfold B;rw [Nat.succ_mul];omega
      let b := R+s-B (i+1)
      have bl : B i+w+b=R+s := by unfold b;omega
      have sub : ¬Can v (B i) w b := by
        rintro ⟨y,r,e,k,m,m1,m2,m3⟩
        rw [bl] at r
        exact f ⟨y,r,fun j a c => (e j (by omega) (by omega)).trans (z j a c),
          k,m,by unfold B at *;omega,by omega,m3⟩
      have ov : Occ v (B i+w) b := by rw [←eq]; exact p
      obtain ⟨y,ry,u,k,m,d,j,e⟩ := island (r:=8+i) (FarCone.sub law z (by omega) (by omega)) ov (by omega) (by omega) sub
      rw [bl] at ry
      have zy : Outer y x R s := fun j a c =>
        (u j (by omega) (by omega)).trans (z j a c)
      intro A
      obtain ⟨t,a,g,r⟩ := ih (by omega) y (leftOcc ry (by omega)) zy A
      have q := suffix (x:=t) (y:=y) (h:=8+i) (n:=B i) (s:=w-2*(8+i))
        (fun j p c => g j p (by omega))
      have mark := carry q d (by omega) e
      rw [show t+(8+i)=t+7+(i+1) by omega] at mark
      refine ⟨t,a,fun j l h => (g j (by omega) (by omega)).trans
        (u j (by omega) (by omega)), by omega,k,m,by omega,mark,?_⟩
      rw [show t+7+(i+1)-1=t+7+i by omega]
      exact wider r (by omega)
  have po : Occ x (B h) (R+s-B h) := by
    rw [show R+s-B h=s by unfold R B;omega];exact o
  intro A
  obtain ⟨t,l,e,r⟩ := go h (by omega) x po (fun _ _ _ => rfl) A
  rw [show R+s-B h=s by unfold R B;omega] at e
  exact ⟨t,l,e,r⟩


/-- The delay ceiling depends only on the requested ladder height. -/
def horizon (H : Nat) := H*(H*(2*(8+H)+16)+1)+7+H

/- Local variant of Packing.assemble. The exterior target at delay d is
still known in the recursive call, now at delay d+1. -/
private theorem build {W H : Nat} {g : Target}
    (all : ∀ x n s d, n+W+s=widthAt g d → n+W+d≤g.E → 7+H≤d →
      hits g x d → Occ x (n+W) s → Can x n W s) (h : Nat) :
    ∃ R, R=h*(W+1) ∧ ∀ x s d, R+s=widthAt g d → R+d≤g.E → 7+H≤d →
      hits g x d → Occ x R s → Often (fun t => Outer t x R s ∧ Ladder t R h) := by
  induction h with
  | zero =>
    refine ⟨0,by simp,fun x s d _ _ _ _ a A => ?_⟩
    obtain ⟨t,l,z⟩ := a A
    exact ⟨t,l,z,trivial⟩
  | succ h ih =>
    obtain ⟨R,eq,supply⟩ := ih
    refine ⟨R+1+W,by rw [Nat.succ_mul];omega,fun x s d ext cap lt hit a => ?_⟩
    obtain ⟨y,recY,e,k,m,b,r,mark⟩ := all _ _ _ _ ext cap lt hit a
    have z : Often (fun t => Outer (t+1) y (R+1) (W+s)) := by
      intro A
      obtain ⟨t,l,o⟩ := recY (A+1)
      refine ⟨t-1,by omega,?_⟩
      dsimp only;rw [Nat.sub_add_cancel (by omega : 1≤t)]
      exact fun i j k => (o i (by omega)).symm
    obtain ⟨v,p,o⟩ := refine_box z (R+(W+s+2))
    have t : Occ v R (W+s+2) := by
      intro A
      obtain ⟨u,l,_,g,_⟩ := o A
      exact ⟨u,l,fun i j k => (g i k).symm⟩
    have hit' : hits g v (d+1) := by
      rw [hits, show v+(d+1)=v+1+d by omega]
      have t : Outer (v+1) x (R+1+W) s :=
        fun i j k => (p i (by omega) (by omega)).trans (e i j k)
      exact pass (n:=R+1+W) (by have := g.safe;omega) (by rw [←ext,Nat.add_sub_cancel_left];exact t) hit
    intro A
    obtain ⟨u,l,g,d⟩ := supply _ _ (d+1) (by unfold widthAt at *;omega) (by omega) (by omega) hit' t A
    have f : Outer (u+1) y (R+1) (W+s) :=
      fun i j k => (suffix (n:=R) (s:=W+s) (h:=1) g i j k).trans (p i j k)
    exact ⟨u+1,by omega,fun i j k => (f i (by omega) (by omega)).trans (e i j k),
      by omega,k,m,r,carry f b (by omega) mark,wider d (by omega)⟩

/-- If every recurrent predecessor of the target admits pair variation,
a recurrent ladder appears inside its backward cone. -/
theorem within {H : Nat} {g : Target} (enough : horizon H≤g.E)
    (recX : Occ g.x g.D g.s) (free : room g) :
    ∃ d, d≤g.E ∧ Often (fun t => hits g t d ∧ Ladder t (widthAt g g.E) H) := by
  apply Classical.byContradiction
  intro no
  let W := H*(2*(8+H)+16)
  have safe := g.safe
  have all (x n s d : Nat) (ext : n+W+s=widthAt g d) (cap : n+W+d≤g.E)
      (lt : 7+H≤d) (hit : hits g x d) (o : Occ x (n+W) s) : Can x n W s := by
    apply Classical.byContradiction
    intro bad
    have r := occupy (offer free ext (by omega) hit) (Nat.le_refl _) o bad
    refine no ⟨d-(7+H),by omega,fun A => ?_⟩
    obtain ⟨t,l,e,z⟩ := r A
    have hd : hits g t d := pass (n:=n+W) (by omega)
      (by rw [←ext,Nat.add_sub_cancel_left];exact e) hit
    refine ⟨t+7+H,by omega,?_,wider z (by unfold widthAt;omega)⟩
    rwa [hits,show t+7+H+(d-(7+H))=t+d by omega]
  obtain ⟨R,eq,f⟩ := build all H
  let d := 7+H
  have cap : R+d≤g.E := by
    unfold horizon at enough
    unfold d; rw [eq]; unfold W; omega
  let s := widthAt g d-R
  have ext : R+s=widthAt g d := by unfold s widthAt;omega
  have o : Often (fun t => hits g t d) := by
    intro A
    obtain ⟨u,l,e⟩ := recX (A+d)
    refine ⟨u-d,by omega,?_⟩
    dsimp only; rw [hits,Nat.sub_add_cancel (by omega : d≤u)];exact e
  obtain ⟨y,hy,a⟩ := refine_box o (widthAt g d)
  have oy : Occ y R s := by
    intro A
    obtain ⟨t,l,_,e,_⟩ := a A
    exact ⟨t,l,fun i j k => (e i (by omega)).symm⟩
  refine no ⟨d,by omega,fun A => ?_⟩
  obtain ⟨t,l,e,z⟩ := f _ _ _ ext cap (Nat.le_refl _) hy oy A
  exact ⟨t,l,pass (n:=R) (by omega) (by unfold s at e;exact e) hy,
    wider z (by unfold widthAt;omega)⟩

/- The aligned-past argument is inherited from PairFreedom. -/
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


/-- An eventual center period obstructs even the localized pair hypothesis. -/
theorem blocked {T h : Nat} (p : 0<h) (q : Regular h T) {g : Target}
    (enough : horizon (h+2)≤g.E) (recX : Occ g.x g.D g.s) : ¬room g := by
  intro f
  obtain ⟨d,dp,o⟩ := within enough recX f
  let L := widthAt g g.E
  have late : Often (fun t => T+h+2≤t ∧ hits g t d ∧ Ladder t L (h+2)) := by
    intro A
    obtain ⟨t,l,u⟩ := o (A+T+h+2)
    exact ⟨t,by omega,by omega,u⟩
  obtain ⟨x,⟨old,hit,lad⟩,v⟩ := refine_box late L
  have rx : Rec x L := by
    intro A
    obtain ⟨t,l,_,e,_⟩ := v A
    exact ⟨t,l,e⟩
  obtain ⟨y,z,ly,lz,ey,ez,diff⟩ := f x d dp hit rx (T+h+2)
  have agree (t : Nat) (l : T+h+2≤t) (e : Outer t x 2 (L-2)) : Read x t 2 := by
    have a : Annulus.Rim x t 2 L := by
      intro i j k
      have u := e (i-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1≤i)] at u
      exact u.symm
    obtain ⟨_,_,u,v⟩ := Annulus.retreat p lad a
    have s : Same (x-2) (t-2) := by
      apply aligned_past p q (by omega) (by omega)
      rw [show x-2-h=x-(h+2) by omega,show t-2-h=t-(h+2) by omega]
      exact u
    have len := Tight.minimum lad
    exact fun i l => v (fun j _ => s j) i (by omega)
  exact diff (fun i j => (agree y ly ey i j).symm.trans (agree z lz ez i j))

/-- Each recurrent word at D+1,...,D+s has an autonomous preimage,
reading only +3 through +D+s+E. The preimage forces +1,+2 at every
sufficiently late occurrence. E depends on h alone. -/
theorem cover {T h D s x E : Nat} (p : 0<h) (q : Regular h T)
    (enough : horizon (h+2)≤E) (safe : E+2≤D) (o : Occ x D s) :
    ∃ y d A, d≤E ∧ Occ y 2 (D+s+E-2) ∧
      (∀ t, Outer t y 2 (D+s+E-2) → Outer (t+d) x D s) ∧
      (∀ t u, A≤t → A≤u → Outer t y 2 (D+s+E-2) → Outer u y 2 (D+s+E-2) →
        Read t u 2) := by
  let g : Target := ⟨x,D,s,E,safe⟩
  apply Classical.byContradiction
  intro no
  apply blocked p q (g:=g) enough o
  intro y d dp hit recY A
  change d≤E at dp
  change Rec y (D+s+E) at recY
  apply Classical.byContradiction
  intro fixed
  refine no ⟨y,d,A,dp,leftOcc recY (by omega),?_,?_⟩
  · intro t z
    exact pass (g:=g) (n:=2) (by change 2+d≤D;omega)
      (fun i j k => z i j (by unfold widthAt g at k;dsimp only at k;omega)) hit
  intro t u l r a b
  exact Classical.byContradiction (fun n => fixed ⟨t,u,l,r,a,b,n⟩)

/-- It suffices to find one recurrent far word at each tested scale for
which all recurrent autonomous ancestors split. Other words are unrestricted. -/
theorem problem1_of_cones (a : ∀ h, 0<h → ∃ g : Target,
    horizon (h+2)≤g.E ∧ Occ g.x g.D g.s ∧ room g) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨g,u,v,w⟩ := a h p
  exact blocked p q u v w

end Ruliology.CellularAutomata.Rule30Orbit.FarCone

namespace Ruliology.CellularAutomata.Rule30Orbit.FarDensity
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing FarCone
set_option maxHeartbeats 3000000

/-- A sample of R distinct recurrent N-bit words at +3,...,+N+2. -/
def Sample (N R : Nat) := ∃ x : Nat → Nat, (∀ i, i<R → Occ (x i) 2 N) ∧
    ∀ i j, i<R → j<R → Outer (x i) (x j) 2 N → i=j

/-- A list covering all recurrent words where two preceding pairs
do not recur. The listed ages may include redundant entries. -/
def Catalog (N K : Nat) := ∃ w : Nat → Nat, ∀ y,
    Occ y 2 N → ¬ PairFreedom.Divide y N → ∃ j, j<K ∧ Outer (w j) y 2 N

private def digits (x n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2 * digits x n k + (actual x (n+k+1)).toNat

private theorem small (x n k : Nat) : digits x n k < 2^k := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,Nat.pow_succ]
    cases actual x (n+k+1) <;> simp [Bool.toNat] <;> omega

private theorem read {x y n k : Nat} (e : digits x n k=digits y n k) :
    Outer x y n k := by
  induction k with
  | zero => exact fun i l h => by omega
  | succ k ih =>
    rw [digits,digits] at e
    have a : digits x n k=digits y n k ∧ actual x (n+k+1)=actual y (n+k+1) := by
      cases h : actual x (n+k+1) <;> cases h' : actual y (n+k+1) <;> simp [h,h',Bool.toNat] at e ⊢ <;> omega
    intro i l h
    by_cases b : i=n+k
    · subst i;exact a.2
    exact ih a.1 i l (by omega)

private theorem pair_lt {a b A B : Nat} (h : a<A) (l : b<B) : A*b+a<A*B := by
  have := Nat.mul_le_mul_left A l
  rw [Nat.mul_succ] at this
  omega

private theorem pair_eq {a b x y A : Nat} (p : a<A) (q : b<A)
    (e : A*x+a=A*y+b) : a=b ∧ x=y := by
  have t : x=y := by
    rcases Nat.lt_trichotomy x y with u|u|u
    · have := pair_lt p u;omega
    · exact u
    have := pair_lt q u;omega
  subst y;omega

def cost (E : Nat) := 2^E * (2^E * (E+1))

/-- Under a center period, the number of recurrent words is at most
(E+1)·4^E times the number of pinned words of the very same length.
The cost depends only on h by taking E = horizon (h+2). -/
theorem compare {T h E N R K : Nat} (p : 0<h) (q : Regular h T)
    (b : horizon (h+2)≤E) (l : 2*E≤N) (f : Sample N R) (c : Catalog N K) :
    R ≤ cost E * K := by
  obtain ⟨x,r,s⟩ := f
  obtain ⟨w,u⟩ := c
  let D := E+2
  let L := N-2*E
  have eq : D+L+E-2=N := by unfold D L;omega
  have assign (i : Nat) : ∃ z : Nat × Nat, i<R →
      z.1<K ∧ z.2≤E ∧ Outer (w z.1+z.2) (x i) D L := by
    by_cases a : i<R
    case neg => exact ⟨(0,0),fun v => (a v).elim⟩
    have o : Occ (x i) D L := by
      intro A
      obtain ⟨t,m,e⟩ := r i a A
      exact ⟨t,m,fun j v b => e j (by unfold D at v;omega) (by unfold D L at b;omega)⟩
    obtain ⟨y,d,A,h,oy,hit,fixed⟩ := cover p q b (Nat.le_refl _) o
    rw [eq] at oy hit fixed
    have z : ¬PairFreedom.Divide y N := by
      intro split
      obtain ⟨t,v,lt,lv,et,ev,m⟩ := split A
      exact m (fixed t v lt lv et ev)
    obtain ⟨j,m,e⟩ := u y oy z
    exact ⟨(j,d),fun _ => ⟨m,h,hit (w j) e⟩⟩
  let z := fun i => Classical.choose (assign i)
  have ok (i : Nat) (l : i<R) : (z i).1<K ∧ (z i).2≤E ∧ Outer (w (z i).1+(z i).2) (x i) D L :=
    Classical.choose_spec (assign i) l
  let name := fun i => 2^E * (2^E * ((E+1)*(z i).1 + (z i).2) + digits (x i) (D+L) E)
      + digits (x i) 2 E
  have shape : cost E * K = 2^E * (2^E * ((E+1)*K)) := by
    simp only [cost,Nat.mul_assoc]
  apply Rule30LeftUnbounded.pigeonhole _ _ name
  · intro i m
    rw [shape]
    exact pair_lt (small _ _ _) (pair_lt (small _ _ _)
      (pair_lt (Nat.lt_succ_of_le (ok i m).2.1) (ok i m).1))
  intro i j m n e
  unfold name at e
  obtain ⟨a,e⟩ := pair_eq (small _ _ _) (small _ _ _) e
  obtain ⟨b,e⟩ := pair_eq (small _ _ _) (small _ _ _) e
  obtain ⟨time,idx⟩ := pair_eq (Nat.lt_succ_of_le (ok i m).2.1)
    (Nat.lt_succ_of_le (ok j n).2.1) e
  have u := (ok i m).2.2
  rw [time,idx] at u
  apply s i j m n
  intro k lo hi
  by_cases first : k<D
  · exact read a k lo (by unfold D at first;omega)
  by_cases last : D+L≤k
  · exact read b k last (by unfold D L;omega)
  exact (u k (by omega) (by omega)).symm.trans ((ok j n).2.2 k (by omega) (by omega))

/-- An arbitrarily small proportion of eventually pinned recurrent
words along cofinally large lengths suffices, even with no bound on
the absolute number of exceptions. -/
theorem problem1_of_fraction
    (a : ∀ C M, ∃ N R K, M≤N ∧ Sample N R ∧ Catalog N K ∧ C*K<R) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  let E := horizon (h+2)
  obtain ⟨N,R,K,b,f,c,w⟩ := a (cost E) (2*E)
  exact Nat.not_lt_of_ge (compare p q (Nat.le_refl _) b f c) w

end Ruliology.CellularAutomata.Rule30Orbit.FarDensity

namespace Ruliology.CellularAutomata.Rule30Orbit.FarRight
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing FarCone FarDensity
set_option maxHeartbeats 3000000

private theorem late (k : Nat) : ∃ A, ∀ t, A≤t → Rec t k := by
  apply Classical.byContradiction
  intro bad
  have a : Often (fun t => ¬Rec t k) := by
    intro A
    apply Classical.byContradiction
    intro no
    exact bad ⟨A,fun t l => Classical.byContradiction (fun z => no ⟨t,l,z⟩)⟩
  obtain ⟨t,n,r⟩ := refine_box a k
  apply n
  intro A
  obtain ⟨u,l,_,e,_⟩ := r A
  exact ⟨u,l,e⟩

/-- At any fixed strictly positive offset and any length there is a
recurrent spatial word with both right extensions recurrent, conditional
on a center period. This says nothing about the left pair of that word. -/
theorem branch {T h : Nat} (p : 0<h) (q : Regular h T) (D s : Nat) :
    ∃ x y, Occ x D (s+1) ∧ Occ y D (s+1) ∧ Outer x y D s ∧
      actual x (D+s+1) ≠ actual y (D+s+1) := by
  obtain ⟨A,la⟩ := late (D+(s+1))
  have o : Often (fun t => A+T≤t ∧ t%h=0) := by
    intro B
    have l := Nat.le_mul_of_pos_right (A+T+B) p
    exact ⟨(A+T+B)*h,by omega,by omega,by simp⟩
  obtain ⟨x,⟨lx,px⟩,r⟩ := refine_box o (D+s)
  obtain ⟨y,xy,⟨ly,py⟩,e,_⟩ := r (x+1)
  have clock : Same x y := aligned q (by omega) (by omega) (px.trans py.symm) rfl
  apply Classical.byContradiction
  intro no
  have extend (t : Nat) (u : East (x+t) (y+t) (D+s)) : East (x+t) (y+t) (D+s+1) := by
    intro i l
    by_cases b : i<D+s
    · exact u i b
    rw [show i=D+s by omega]
    apply Classical.byContradiction
    intro n
    exact no ⟨x+t,y+t,leftOcc (la _ (by omega)) (by omega),leftOcc (la _ (by omega)) (by omega),
      (fun j _ w => u j w),n⟩
  have walk (t : Nat) : East (x+t) (y+t) (D+s+1) := by
    induction t with
    | zero => exact extend 0 e
    | succ t ih =>
      apply extend
      intro i l
      have eq (j : Nat) (m : j≤D+s+1) : actual (x+t) j=actual (y+t) j := by
        cases j with
        | zero => exact clock t
        | succ j => exact ih j (by omega)
      change actual (x+(t+1)) (i+1)=actual (y+(t+1)) (i+1)
      rw [←Nat.add_assoc x,←Nat.add_assoc y,actual_law,actual_law,
        eq i (by omega),eq (i+1) (by omega),eq (i+2) (by omega)]
  apply not_adjacent 0 ⟨T,h,p,q⟩
  refine ⟨x,y-x,by omega,?_⟩
  intro t l
  have z : cell (x+(t-x)) 1=cell (y+(t-x)) 1 := walk (t-x) 0 (by omega)
  rw [show x+(t-x)=t by omega,show y+(t-x)=t+(y-x) by omega] at z
  exact z.symm

/-- A spatial Morse-Hedlund bound for recurrent words in arbitrarily
displaced strips. Only the center clock repeats by hypothesis. -/
theorem vocabulary {T h : Nat} (p : 0<h) (q : Regular h T) (D s : Nat) :
    ∃ x : Nat → Nat, (∀ i, i<s+1 → Occ (x i) D s) ∧
      ∀ i j, i<s+1 → j<s+1 → Outer (x i) (x j) D s → i=j := by
  induction s with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ A => ⟨A,by omega,fun i l u => by omega⟩,fun i j l u _ => by omega⟩
  | succ s ih =>
    obtain ⟨x,r,u⟩ := ih
    obtain ⟨A,la⟩ := late (D+(s+1))
    have more (i : Nat) : ∃ y, i<s+1 → Occ y D (s+1) ∧ Outer y (x i) D s := by
      by_cases v : i<s+1
      case neg => exact ⟨0,fun a => (v a).elim⟩
      obtain ⟨y,l,e⟩ := r i v A
      exact ⟨y,fun _ => ⟨leftOcc (la _ l) (Nat.le_refl _),e⟩⟩
    let y := fun i => Classical.choose (more i)
    have good (i : Nat) (l : i<s+1) : Occ (y i) D (s+1) ∧ Outer (y i) (x i) D s :=
      Classical.choose_spec (more i) l
    have inject (i j : Nat) (l : i<s+1) (m : j<s+1) (a : Outer (y i) (y j) D s) : i=j :=
      u i j l m (fun k b c => ((good i l).2 k b c).symm.trans
        ((a k b c).trans ((good j m).2 k b c)))
    obtain ⟨a,b,oa,ob,same,ne⟩ := branch p q D s
    have extra : ∃ z, Occ z D (s+1) ∧ ∀ i, i<s+1 → ¬Outer (y i) z D (s+1) := by
      by_cases seen : ∃ i, i<s+1 ∧ Outer (y i) a D (s+1)
      case neg => exact ⟨a,oa,fun i l e => seen ⟨i,l,e⟩⟩
      obtain ⟨i,l,e⟩ := seen
      refine ⟨b,ob,?_⟩
      intro j m f
      have h := inject i j l m (fun k v w => (e k v (by omega)).trans
        ((same k v w).trans (f k v (by omega)).symm))
      subst j
      exact ne ((e (D+s) (by omega) (by omega)).symm.trans (f (D+s) (by omega) (by omega)))
    obtain ⟨z,oz,fresh⟩ := extra
    refine ⟨fun i => if i<s+1 then y i else z,?_,?_⟩
    · intro i _
      dsimp only; split
      next l => exact (good i l).1
      exact oz
    intro i j l m e
    dsimp only at e
    split at e <;> split at e
    · exact inject i j (by omega) (by omega) (fun k l m => e k l (by omega))
    · exact False.elim (fresh i (by omega) e)
    · exact False.elim (fresh j (by omega) (fun k a b => (e k a b).symm))
    omega

/-- A cover reaching every recurrent strip word from a pinned word
in at most E steps. No delay or width formula is built into this condition. -/
def Projects (N D s E : Nat) :=
  ∀ x, Occ x D s → ∃ y d, d≤E ∧ Occ y 2 N ∧ ¬PairFreedom.Divide y N ∧
    ∀ t, Outer t y 2 N → Outer (t+d) x D s

/-- Projected exterior words outnumber the width. Distinct targets
require different pin/delay pairs. -/
theorem linear {T h N D s E K : Nat} (p : 0<h) (q : Regular h T)
    (project : Projects N D s E) (cat : Catalog N K) : s+1≤(E+1)*K := by
  obtain ⟨x,r,u⟩ := vocabulary p q D s
  obtain ⟨w,c⟩ := cat
  have assign (i : Nat) : ∃ z : Nat × Nat, i<s+1 →
      z.1<K ∧ z.2≤E ∧ Outer (w z.1+z.2) (x i) D s := by
    by_cases a : i<s+1
    case neg => exact ⟨(0,0),fun v => (a v).elim⟩
    obtain ⟨y,d,h,oy,f,hit⟩ := project _ (r i a)
    obtain ⟨j,m,e⟩ := c y oy f
    exact ⟨(j,d),fun _ => ⟨m,h,hit (w j) e⟩⟩
  let z := fun i => Classical.choose (assign i)
  have ok (i : Nat) (l : i<s+1) : (z i).1<K ∧ (z i).2≤E ∧ Outer (w (z i).1+(z i).2) (x i) D s :=
    Classical.choose_spec (assign i) l
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => (E+1)*(z i).1+(z i).2)
  · intro i m
    have a := Nat.mul_le_mul_left (E+1) (ok i m).1
    rw [Nat.mul_succ] at a
    have := (ok i m).2.1
    omega
  intro i j m n e
  have a := (ok i m).2.1
  have b := (ok j n).2.1
  have idx : (z i).1=(z j).1 := by
    rcases Nat.lt_trichotomy (z i).1 (z j).1 with l|l|l
    · have := Nat.mul_le_mul_left (E+1) l
      rw [Nat.mul_succ] at this
      omega
    · exact l
    have := Nat.mul_le_mul_left (E+1) l
    rw [Nat.mul_succ] at this
    omega
  rw [idx] at e
  have time : (z i).2=(z j).2 := by omega
  have v := (ok i m).2.2
  rw [time,idx] at v
  exact u i j m n (fun k a b => (v k a b).symm.trans ((ok j n).2.2 k a b))

/-- Number K of distinct recurring N-site words with unique recurrent
preceding pair is at least (N−2E+1)/(E+1) at every N≥2E. -/
theorem linear_period {T h N E K : Nat} (p : 0<h) (q : Regular h T)
    (b : horizon (h+2)≤E) (l : 2*E≤N) (cat : Catalog N K) : N-2*E+1≤(E+1)*K := by
  apply linear (D:=E+2) p q _ cat
  intro x o
  obtain ⟨y,d,A,h,oy,hit,fixed⟩ := cover p q b (Nat.le_refl _) o
  rw [show E+2+(N-2*E)+E-2=N by omega] at oy hit fixed
  refine ⟨y,d,h,oy,?_,hit⟩
  intro div
  obtain ⟨t,u,lt,lu,et,eu,n⟩ := div A
  exact n (fixed t u lt lu et eu)

/-- Even a sublinear number of exceptions along a cofinal family of
widths would suffice. No count of the other recurrent words is required. -/
theorem problem1_of_sublinear
    (a : ∀ C M, ∃ N K, M≤N ∧ Catalog N K ∧ C*K<N) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  let E := horizon (h+2)
  obtain ⟨N,K,m,c,l⟩ := a (2*(E+1)) (4*E)
  have := linear_period p q (Nat.le_refl E) (by omega) c
  rw [Nat.mul_assoc] at l
  omega

end Ruliology.CellularAutomata.Rule30Orbit.FarRight

namespace Ruliology.CellularAutomata.Rule30Orbit.Play
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing FarDensity
set_option maxHeartbeats 3000000

/-- Quadratic projection radius. Here the actual delay is in [1,E]. -/
theorem many {T h N E K : Nat} (p : 0<h) (q : Regular h T)
    (b : depth (h+2)≤E) (l : 2*E≤N) (cat : Catalog N K) : N-2*E+1≤(E+1)*K := by
  apply FarRight.linear (D:=E+2) p q _ cat
  intro x o
  obtain ⟨y,d,_,h,oy,f,hit⟩ := cover (N:=N) p q (by omega) (by omega) o
  exact ⟨y,d,by omega,oy,f,hit⟩

end Ruliology.CellularAutomata.Rule30Orbit.Play

namespace Ruliology.CellularAutomata.Rule30Orbit.CoreCost
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
open FarDensity Play GameAges
set_option maxHeartbeats 3000000

private theorem late (k : Nat) : ∃ A, ∀ t, A≤t → Rec t k := by
  apply Classical.byContradiction
  intro bad
  have a : Often (fun t => ¬Rec t k) := by
    intro A
    apply Classical.byContradiction
    intro no
    exact bad ⟨A,fun t l => Classical.byContradiction (fun z => no ⟨t,l,z⟩)⟩
  obtain ⟨t,n,r⟩ := refine_box a k
  apply n
  intro A
  obtain ⟨u,l,_,e,_⟩ := r A
  exact ⟨u,l,e⟩

/-- Some recurrent interior has two distinct recurrent completions
to the two ends, without any assumption on the center. -/
theorem both_ends (D s : Nat) :
    ∃ x y, Occ x D (s+2) ∧ Occ y D (s+2) ∧ Outer x y (D+1) s ∧ ¬Outer x y D (s+2) := by
  obtain ⟨A,la⟩ := late (D+(s+2))
  have o : Often (fun t => A≤t) := fun B => ⟨A+B,by omega,by omega⟩
  obtain ⟨x,l,r⟩ := refine_box o (D+(s+2))
  obtain ⟨y,xy,v,e,_⟩ := r (x+1)
  apply Classical.byContradiction
  intro no
  have walk (t : Nat) : Outer (x+t) (y+t) D (s+2) := by
    induction t with
    | zero => exact fun i _ h => e i h
    | succ t ih =>
      apply Classical.byContradiction
      intro bad
      refine no ⟨_,_,leftOcc (la (x+(t+1)) (by omega)) (by omega),
        leftOcc (la (y+(t+1)) (by omega)) (by omega),?_,bad⟩
      rw [←Nat.add_assoc x,←Nat.add_assoc y]
      exact suffix (h:=1) ih
  have per (i : Nat) (a : D≤i) (b : i<D+(s+2)) : EventuallyPeriodic (fun t => cell t (↑(i+1:Nat))) := by
    refine ⟨x,y-x,by omega,?_⟩
    intro u g
    have z := walk (u-x) i a b
    rw [show x+(u-x)=u by omega,show y+(u-x)=u+(y-x) by omega] at z
    exact z.symm
  apply not_adjacent (↑(D+1:Nat)) (per D (by omega) (by omega))
  rw [←Int.natCast_succ]
  exact per (D+1) (by omega) (by omega)

theorem unconditional (D s : Nat) :
    ∃ x : Nat → Nat, (∀ i, i<s+1 → Occ (x i) D (2*s)) ∧
      ∀ i j, i<s+1 → j<s+1 → Outer (x i) (x j) D (2*s) → i=j := by
  induction s generalizing D with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ A => ⟨A,by omega,fun i l u => by omega⟩,fun i j l u _ => by omega⟩
  | succ s ih =>
    rw [Nat.mul_succ]
    obtain ⟨x,r,u⟩ := ih (D+1)
    obtain ⟨A,la⟩ := late (D+(2*s+2))
    have more (i : Nat) : ∃ y, i<s+1 → Occ y D (2*s+2) ∧ Outer y (x i) (D+1) (2*s) := by
      by_cases v : i<s+1
      case neg => exact ⟨0,fun a => (v a).elim⟩
      obtain ⟨y,l,e⟩ := r i v A
      exact ⟨y,fun _ => ⟨leftOcc (la _ l) (Nat.le_refl _),e⟩⟩
    let y := fun i => Classical.choose (more i)
    have good (i : Nat) (l : i<s+1) : Occ (y i) D (2*s+2) ∧ Outer (y i) (x i) (D+1) (2*s) :=
      Classical.choose_spec (more i) l
    have inject (i j : Nat) (l : i<s+1) (m : j<s+1) (a : Outer (y i) (y j) (D+1) (2*s)) : i=j :=
      u i j l m (fun k b c => ((good i l).2 k b c).symm.trans
        ((a k b c).trans ((good j m).2 k b c)))
    obtain ⟨a,b,oa,ob,same,ne⟩ := both_ends D (2*s)
    have extra : ∃ z, Occ z D (2*s+2) ∧ ∀ i, i<s+1 → ¬Outer (y i) z D (2*s+2) := by
      by_cases seen : ∃ i, i<s+1 ∧ Outer (y i) a D (2*s+2)
      case neg => exact ⟨a,oa,fun i l e => seen ⟨i,l,e⟩⟩
      obtain ⟨i,l,e⟩ := seen
      refine ⟨b,ob,?_⟩
      intro j m f
      have h := inject i j l m (fun k v w => (e k (by omega) (by omega)).trans
        ((same k v w).trans (f k (by omega) (by omega)).symm))
      subst j
      exact ne (fun k v w => (e k v w).symm.trans (f k v w))
    obtain ⟨z,oz,fresh⟩ := extra
    refine ⟨fun i => if i<s+1 then y i else z,?_,?_⟩
    · intro i _
      dsimp only; split
      next l => exact (good i l).1
      exact oz
    intro i j l m e
    dsimp only at e
    split at e <;> split at e
    · exact inject i j (by omega) (by omega) (fun k l m => e k (by omega) (by omega))
    · exact False.elim (fresh i (by omega) e)
    · exact False.elim (fresh j (by omega) (fun k a b => (e k a b).symm))
    omega


private theorem project {D s N k : Nat} (stop : ∀ A t, ¬ Live N A k t)
    (lo : k+2≤D) (hi : D+s+k≤N+2) : FarRight.Projects N D s k := by
  intro x o
  have many : Often (fun y => ∃ d A, 0<d ∧ d≤k ∧ Fixed N A y ∧
      ∀ z, Outer z y 2 N → Outer (z+d) x D s) := by
    intro L
    let A := L
    obtain ⟨t,l,r⟩ := o (A+k)
    obtain ⟨y,d,g,u,b,f,j⟩ := descend (t:=t-k) (A:=A) (x:=t) (by omega) lo hi
      (by rw [Nat.sub_add_cancel (by omega : k≤t)]; exact fun _ _ _ => rfl) (stop A _)
    exact ⟨y,g,d,A,u,b,f,fun z e i m n => (j z e i m n).trans (r i m n)⟩
  obtain ⟨y,⟨d,A,u,b,f,j⟩,r⟩ := refine_box many (2+N)
  refine ⟨y,d,b,?_,?_,j⟩
  · intro B
    obtain ⟨t,l,_,e,_⟩ := r B
    exact ⟨t,l,fun i _ k => (e i k).symm⟩
  intro w
  obtain ⟨t,v,l,g,e,c,z⟩ := w A
  exact z (fun i h => (f t l e i h).symm.trans (f v g c i h))


theorem pay {D s N E K : Nat} (project : FarRight.Projects N D (2*s) E)
    (cat : Catalog N K) : s+1≤(E+1)*K := by
  obtain ⟨x,r,u⟩ := unconditional D s
  obtain ⟨w,c⟩ := cat
  have assign (i : Nat) : ∃ z : Nat × Nat, i<s+1 →
      z.1<K ∧ z.2≤E ∧ Outer (w z.1+z.2) (x i) D (2*s) := by
    by_cases a : i<s+1
    case neg => exact ⟨(0,0),fun v => (a v).elim⟩
    obtain ⟨y,d,h,oy,f,hit⟩ := project _ (r i a)
    obtain ⟨j,m,e⟩ := c y oy f
    exact ⟨(j,d),fun _ => ⟨m,h,hit (w j) e⟩⟩
  let z := fun i => Classical.choose (assign i)
  have ok (i : Nat) (l : i<s+1) : (z i).1<K ∧ (z i).2≤E ∧ Outer (w (z i).1+(z i).2) (x i) D (2*s) :=
    Classical.choose_spec (assign i) l
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => (E+1)*(z i).1+(z i).2)
  · intro i m
    have a := Nat.mul_le_mul_left (E+1) (ok i m).1
    rw [Nat.mul_succ] at a
    have := (ok i m).2.1
    omega
  intro i j m n e
  have a := (ok i m).2.1
  have b := (ok j n).2.1
  have idx : (z i).1=(z j).1 := by
    rcases Nat.lt_trichotomy (z i).1 (z j).1 with l|l|l
    · have := Nat.mul_le_mul_left (E+1) l
      rw [Nat.mul_succ] at this
      omega
    · exact l
    have := Nat.mul_le_mul_left (E+1) l
    rw [Nat.mul_succ] at this
    omega
  rw [idx] at e
  have time : (z i).2=(z j).2 := by omega
  have v := (ok i m).2.2
  rw [time,idx] at v
  exact u i j m n (fun k a b => (v k a b).symm.trans ((ok j n).2.2 k a b))


theorem relax {N k A t : Nat} (g : Live N A k t) : Live N 0 k t := by
  induction k generalizing t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨_,o,y,_,e,d,w⟩ := g
    exact ⟨by omega,ih o,y,by omega,e,d,ih w⟩

/-- Even without a center period, sublinear counts of pinned words along
a subsequence require the entire finite-tree criterion. -/
theorem sublinear (f : ∀ C M, ∃ N K, M≤N ∧ Catalog N K ∧ C*K<N) : Trees := by
  intro n p
  let k := depth (n+2)
  obtain ⟨N,K,m,c,u⟩ := f (4*(k+1)) (4*k+DualLadder.bound n)
  apply Classical.byContradiction
  intro z
  have stop (A t : Nat) : ¬ Live N A k t := fun l => z ⟨N,t,by omega,relax l⟩
  have w := pay (project (D:=k+2) (s:=2*((N-2*k)/2)) stop (by omega) (by omega)) c
  rw [Nat.mul_assoc] at u
  omega

theorem price (f : ∀ C M, ∃ N K, M≤N ∧ Catalog N K ∧ C*K<N) (d : Nat) :
    Sample (2*d) (2^d) := GameAges.cost (sublinear f) d

end Ruliology.CellularAutomata.Rule30Orbit.CoreCost
