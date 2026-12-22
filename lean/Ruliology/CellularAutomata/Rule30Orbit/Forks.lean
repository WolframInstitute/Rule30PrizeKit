module

public import Ruliology.CellularAutomata.Rule30Orbit.Leading

/-!
# Rule 30 orbit comparisons — Forks

Bound how soon both sides of a western split can split again. A black
eastern neighbor needs time to reset. Use the missing time slot to bound
quick forks and prove the cost of a translated repetition.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.ForkGap
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Leading UpperLanding WestTree Coupling Grow
set_option maxHeartbeats 3000000

/-- d counts matching west bits. Its first difference is at site −(d+1). -/
def Fork (k x y d : Nat) := Box x y k ∧ FirstWest x y (d+1)

/-- A fork's predicted arrival at the west neighbor. This definition
reads only the two starting rows, with no observation at time t. -/
def Covered (k t : Nat) := ∃ x y d, Fork k x y d ∧ t=x+d

/-- Both children of one western split split again. -/
structure Branch (k x y z u d r s : Nat) : Prop where
  main : Fork k x y d
  left : Fork k x z r
  right : Fork k y u s
  later : d<r ∧ d<s

theorem same {T h k x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h<k+3) (b : Box x y k) : Same x y := by
  apply Classical.byContradiction
  intro ne
  let f := fun i : Nat => if i=0 then x else y
  have c : Common f 2 (k+1) := by
    intro i _ j l
    simp only [f,ite_true]
    split
    · rfl
    exact (cone b j l).symm
  have g : Distinct f 2 := by
    intro i j l r e
    rw [show i=0 by omega,show j=1 by omega] at e
    exact ne e
  have := Grow.bound p q (by decide : 2≤2) c g
  omega

theorem white {T h k t : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h<k+3) (c : Covered k t) : center t=false := by
  obtain ⟨x,y,d,⟨b,v⟩,rfl⟩ := c
  exact (forced (same p q l b) v).1

private theorem persists {x r : Nat} (a : cell x 1=true)
    (c : ∀ i, i<r → center (x+i)=false) : cell (x+r) 1=true := by
  induction r with
  | zero => exact a
  | succ r ih =>
    have g := ih fun i e => c _ (by omega)
    have u : cell (x+r) 0=false := c _ (by omega)
    rw [←Nat.add_assoc,cell,show (1:Int)-1=0 by decide,u,g]
    rfl

/-- A black eastern bit at this split persists through a white run.
Since the next fork shares that bit, a black center is necessary
strictly between the two splits. -/
theorem blocked {x z d r : Nat} (sx : Same x z)
    (b : FirstWest x z (r+1)) (l : d<r) (w : center (x+d)=false)
    (e : cell (x+d) 1=true) : ∃ i, d<i ∧ i<r ∧ center (x+i)=true := by
  have f : Depth.Fork x z r := (Black.fork_iff _ _ _).mpr
    ⟨fun i h => b.1 _ (by omega),b.2⟩
  have m := ((Depth.signal sx).mp f).1 d l
  have wz : center (z+d)=false := (sx d).symm.trans w
  change cell (x+d) 0=false at w
  change cell (z+d) 0=false at wz
  have ez : cell (z+d) 1=true := by
    simp [orCol,w,wz,e] at m
    exact m
  apply Classical.byContradiction
  intro no
  have wh (i : Nat) (h : i<r-d) : center (x+d+i)=false := by
    rw [Nat.add_assoc]
    by_cases zero : i=0
    · subst i; exact w
    exact Bool.eq_false_iff.mpr (fun t => no ⟨d+i,by omega,by omega,t⟩)
  have a := persists e wh
  have c := persists (r:=r-d) ez (fun i l => by
    rw [Nat.add_assoc,←sx (d+i),←Nat.add_assoc];exact wh i l)
  rw [Nat.add_assoc,Nat.add_sub_cancel' (by omega : d≤r)] at a c
  exact (forced sx b).2.2 (a.trans c.symm)

theorem escape {x y z u d r s k : Nat} (v : Branch k x y z u d r s)
    (a : Same x y) (b : Same x z) (c : Same y u) :
    ∃ i, d<i ∧ i<max r s ∧ center (x+i)=true ∧ center (y+i)=true := by
  obtain ⟨w,t,e⟩ := forced a v.main.2
  change cell (x+d) 1 ≠ cell (y+d) 1 at e
  cases ex : cell (x+d) 1 with
  | true =>
    obtain ⟨i,l,h,g⟩ := blocked b v.left.2 v.later.1 w ex
    exact ⟨i,l,by omega,g,(a i).symm.trans g⟩
  | false =>
    have ey : cell (y+d) 1=true := by cases hy : cell (y+d) 1 <;> simp_all
    obtain ⟨i,l,h,g⟩ := blocked c v.right.2 v.later.2 t ey
    exact ⟨i,l,by omega,(a i).trans g,g⟩

/-- One internal offset is missing simultaneously on both rows,
even allowing every other origin and every lag as a witness. -/
theorem gap {T h k x y z u d r s : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h<k+3) (v : Branch k x y z u d r s) :
    ∃ i, d<i ∧ i<max r s ∧
      ∀ a, Box x a k → center (a+i)=true ∧ ¬Covered k (a+i) := by
  obtain ⟨i,f,g,b,_⟩ := escape v (same p q l v.main.1)
    (same p q l v.left.1) (same p q l v.right.1)
  refine ⟨i,f,g,fun a z => ?_⟩
  have m := ((same p q l z) i).symm.trans b
  exact ⟨m,fun c => by have := white p q l c; simp_all⟩

def Filled (k : Nat) :=
  ∃ x y z u d r s, Branch k x y z u d r s ∧
    ∀ i, d<i → i<max r s → ∃ a, Box x a k ∧ Covered k (a+i)

theorem bound {T h k : Nat} (p : 0<h) (q : Regular h T) (v : Filled k) :
    k+3≤T+h := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨x,y,z,u,d,r,s,b,o⟩ := v
  obtain ⟨i,f,g,w⟩ := gap p q l b
  obtain ⟨a,l,c⟩ := o i f g
  exact (w a l).2 c

theorem solution (b : ∀ k, Filled k) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  have := bound p q (b (T+h));omega

/-- In particular a split with child offsets 1 and 2 suffices.
Four-way branching at consecutive bits is not required. -/
theorem skew {k x y z u d : Nat} (v : Branch k x y z u d (d+1) (d+2)) : Filled k := by
  refine ⟨x,y,z,u,d,_,_,v,fun i l h => ⟨x,fun _ _ _ => rfl,x,z,d+1,v.left,?_⟩⟩
  omega
end Ruliology.CellularAutomata.Rule30Orbit.ForkGap

namespace Ruliology.CellularAutomata.Rule30Orbit.ForkSupply
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Leading UpperLanding WestTree Coupling
open DigitPack ForkGap
set_option maxHeartbeats 4000000

private theorem truncate {x y k l : Nat} (z : Box x y l) (a : k≤l) :
    Box x y k := fun i lo hi => z i (by omega) (by omega)

private def key (L x : Nat) := binary (2*L+1) (fun i => cell x (i-(L:Int)))

private theorem matching {L x z : Nat} (q : key L x=key L z) : Box x z L := by
  intro i a b
  unfold key at q
  have e := bits q (i+L).toNat (by omega)
  rwa [show ((i+L).toNat:Int)-(L:Int)=i by omega] at e

/-- Fix the lag first. Compare two occurrences of the whole pair of
central windows, including the second window at lag p. -/
theorem duplicate {S : Nat → Prop} (freq : ∀ A, ∃ x, A≤x ∧ S x) (A p L : Nat) :
    ∃ x z, A≤x ∧ x<z ∧ S x ∧ S z ∧ Box x z L ∧ Box (x+p) (z+p) L := by
  let t (n : Nat) := Classical.choose (freq n)
  have spec (n : Nat) : n≤t n ∧ S (t n) := Classical.choose_spec (freq n)
  let f := Nat.rec (motive:=fun _ => Nat) (t A) (fun _ a => t (a+1))
  have good (i : Nat) : A≤f i ∧ S (f i) := by
    induction i with
    | zero => exact spec A
    | succ i ih =>
      change A≤t (f i+1) ∧ S (t (f i+1))
      exact ⟨by have := (spec (f i+1)).1;omega,(spec _).2⟩
  have order (i j : Nat) (l : i<j) : f i<f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have a : f j+1≤f (j+1) := (spec (f j+1)).1
      by_cases u : i=j
      · subst i;exact a
      have := ih (by omega);omega
  let M := 2^(2*L+1)
  let lab (i : Nat) := M*key L (f i)+key L (f i+p)
  have bd (i : Nat) : key L i<M := fits _ _
  apply Classical.byContradiction;intro no
  apply Nat.not_succ_le_self (M*M)
  apply Rule30LeftUnbounded.pigeonhole (M*M) (M*M+1) lab
    (fun _ _ => mul_lt (bd _) (bd _))
  have one (i j : Nat) (l : i<j) (e : lab i=lab j) : False := by
    unfold lab at e
    obtain ⟨a,b⟩ := separate (bd _) (bd _) e
    exact no ⟨_,_,(good i).1,order i j l,(good i).2,(good j).2,matching a,matching b⟩
  intro i j _ _ e
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (one i j a e)
  · exact a
  exact False.elim (one j i a e.symm)

private theorem project {x y d n k : Nat} (u : Flux.TwoSided x y 0 n d)
    (l : k≤n) : Fork k x y d := by
  have t := u.2.1
  obtain ⟨_,v,g,_,c⟩ := LocalEvent.two_iff.mp u
  have a : FirstWest x y (d+1) := by
    refine ⟨?_,v.2⟩
    intro i h
    cases i with
    | zero => exact c 0 (by omega)
    | succ i => exact v.1 i (by omega)
  refine ⟨?_,a⟩
  intro i b e
  by_cases neg : i≤0
  · rw [show i= -↑((-i).toNat) by omega]
    exact a.1 _ (by omega)
  have u := g (i.toNat-1) (by omega)
  unfold Flux.E at u
  rwa [show (↑(i.toNat-1+1 : Nat):Int)=i by omega] at u

private theorem clock {x z r s p : Nat} (u : Same x z)
    (f : FirstWest x z (r+1)) (g : FirstWest (x+p) (z+p) (s+1))
    (l : p≤r) : r=s+p := by
  have a : Depth.Fork x z r := (Black.fork_iff _ _ _).mpr
    ⟨fun i h => f.1 _ (by omega),f.2⟩
  have b : Depth.Fork (x+p) (z+p) s := (Black.fork_iff _ _ _).mpr
    ⟨fun i h => g.1 _ (by omega),g.2⟩
  have v : Same (x+p) (z+p) := by intro i; rw [Nat.add_assoc,Nat.add_assoc z,u (p+i)]
  obtain ⟨ar,ad⟩ := (Depth.signal u).mp a
  obtain ⟨br,bd⟩ := (Depth.signal v).mp b
  by_cases c : r<s+p
  · have e := br (r-p) (by omega)
    rw [show x+p+(r-p)=x+r by omega,show z+p+(r-p)=z+r by omega] at e
    exact False.elim (ad e)
  by_cases h : s+p<r
  · rw [Nat.add_assoc,Nat.add_assoc z] at bd
    exact False.elim (bd (ar _ (by omega)))
  omega

/-- The two deeper splits can occur arbitrarily far beyond the first.
Their depths are locked together by exactly the fixed time lag p.
The four visits are actual ages x,x+p,z,z+p, in the same central box. -/
theorem supply {T h : Nat} (hp : 0<h) (q : Regular h T) (k : Nat) :
    ∃ p d, 0<p ∧ h ∣ p ∧ p≤2^k*h ∧ k≤d ∧ d≤2^k*h ∧
      ∀ A B, ∃ x z s, A≤x ∧ x<z ∧ B≤s ∧
        Branch k x (x+p) z (z+p) d (s+p) s ∧ Fork k z (z+p) d := by
  obtain ⟨p,n,d,pos,m,b,l,hnd,hb,f⟩ := Cluster.recurring hp q k
  have freq : ∀ A, ∃ x, A≤x ∧ Flux.TwoSided x (x+p) 0 n d := by
    intro A
    obtain ⟨x,_,o,_,g⟩ := f A 0
    exact ⟨x,o,g⟩
  refine ⟨p,d,pos,m,b,by omega,hb,fun A B => ?_⟩
  let L := B+d+p+T+h+1
  obtain ⟨x,z,lo,lt,a,b,e,v⟩ := duplicate freq A p L
  obtain ⟨r,lr,_,fr⟩ := exists_distance lt e
  obtain ⟨s,ls,_,fs⟩ := exists_distance (Nat.add_lt_add_right lt p) v
  unfold L at lr ls
  cases r with
  | zero => omega
  | succ r =>
    cases s with
    | zero => omega
    | succ s =>
      have lock := clock (same hp q (by unfold L;omega) e) fr fs (by omega)
      subst r
      exact ⟨x,z,s,lo,lt,by omega,⟨project a l,⟨truncate e (by unfold L;omega),fr⟩,
        ⟨truncate v (by unfold L;omega),fs⟩,by omega⟩,project b l⟩
end Ruliology.CellularAutomata.Rule30Orbit.ForkSupply

namespace Ruliology.CellularAutomata.Rule30Orbit.ForkWindow
open Rule30Jen Rule30Prize Leading UpperLanding WestTree Coupling ForkGap
set_option maxHeartbeats 3000000

private theorem latch {x z d r : Nat} (m : Same x z) (s : FirstWest x z (r+1))
    (l : d<r) (w : center (x+d)=false) (e : cell (x+d) 1=true) :
    ∃ i, d<i ∧ i+1<r ∧ center (x+i)=true := by
  have v : Depth.Fork x z r := (Black.fork_iff _ _ _).mpr
    ⟨fun i h => s.1 _ (by omega),s.2⟩
  have t := ((Depth.signal m).mp v).1 d l
  have wz : center (z+d)=false := (m d).symm.trans w
  change cell (x+d) 0=false at w
  change cell (z+d) 0=false at wz
  have ez : cell (z+d) 1=true := by
    simp [Rule30DrivenLeftComplexity.orCol,w,wz,e] at t
    exact t
  apply Classical.byContradiction;intro no
  have both (i : Nat) (a : d≤i) (b : i<r) :
      cell (x+i) 1=true ∧ cell (z+i) 1=true := by
    induction i with
    | zero => rw [show 0=d by omega];exact ⟨e,ez⟩
    | succ i ih =>
      by_cases same : i+1=d
      · rw [same];exact ⟨e,ez⟩
      obtain ⟨g,h⟩ := ih (by omega) (by omega)
      have j : cell (x+i) 0=false := by
        by_cases eq : i=d
        · rwa [eq]
        exact Bool.eq_false_iff.mpr (fun s => no ⟨i,by omega,b,s⟩)
      have k : cell (z+i) 0=false := (m i).symm.trans j
      rw [←Nat.add_assoc,←Nat.add_assoc z,cell,cell,show (1:Int)-1=0 by decide,j,k,g,h]
      exact ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := both (r-1) (by omega) (by omega)
  have u := (forced m s).2.2
  change cell (x+r) 1 ≠ cell (z+r) 1 at u
  apply u
  have q : cell (x+(r-1)) 0 = cell (z+(r-1)) 0 := m _
  rw [show x+r=x+(r-1)+1 by omega,show z+r=z+(r-1)+1 by omega,cell,cell,
      show (1:Int)-1=0 by decide,q,a,b]
  rfl

/-- A reset cannot occur at the other child's split, nor can it occur
one tick before the delayed split. This is a shared hole across the class. -/
theorem hole {T h k x y z u d r s : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h<k+3) (v : Branch k x y z u d r s) :
    ∃ i, d<i ∧ i+1<max r s ∧ i≠min r s ∧
      ∀ a, Box x a k → center (a+i)=true ∧ ¬Covered k (a+i) := by
  have a := same p q l v.main.1
  have b := same p q l v.left.1
  have c := same p q l v.right.1
  obtain ⟨w,t,e⟩ := forced a v.main.2
  change cell (x+d) 1 ≠ cell (y+d) 1 at e
  have r0 : center (x+r)=false := (forced b v.left.2).1
  have s0 : center (x+s)=false := (a s).trans (forced c v.right.2).1
  have f : ∃ i, d<i ∧ i+1<max r s ∧ center (x+i)=true := by
    cases ex : cell (x+d) 1 with
    | true =>
      obtain ⟨i,m,n,g⟩ := latch b v.left.2 v.later.1 w ex
      exact ⟨i,m,by omega,g⟩
    | false =>
      have ey : cell (y+d) 1=true := by cases hy : cell (y+d) 1 <;> simp_all
      obtain ⟨i,m,n,g⟩ := latch c v.right.2 v.later.2 t ey
      exact ⟨i,m,by omega,(a i).trans g⟩
  obtain ⟨i,m,n,g⟩ := f
  have nr : i≠r := fun h => by rw [h,r0] at g;contradiction
  have ns : i≠s := fun h => by rw [h,s0] at g;contradiction
  refine ⟨i,m,n,by omega,fun a z => ?_⟩
  have f := ((same p q l z) i).symm.trans g
  exact ⟨f,fun c => by rw [white p q l c] at f;contradiction⟩

/-- A four-visit test with no common lag, no recurrence, and no observation
beyond the four initial rows. Both child depths may skip the next bit. -/
theorem quick {T h k x y z u d r s : Nat} (p : 0<h) (q : Regular h T)
    (v : Branch k x y z u d r s) (short : r+s≤2*d+4) : k+3≤T+h := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨i,m,n,g,_⟩ := hole p q l v
  have := v.later
  omega

theorem solution (a : ∀ k, ∃ x y z u d r s, Branch k x y z u d r s ∧ r+s≤2*d+4) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,_,_,_,_,v,w⟩ := a (T+h)
  have := quick p q v w
  omega
end Ruliology.CellularAutomata.Rule30Orbit.ForkWindow

namespace Ruliology.CellularAutomata.Rule30Orbit.ShiftLock
open Rule30Jen Leading UpperLanding ForkGap
set_option maxHeartbeats 2300000

theorem retreat {x y p d : Nat} (l : p≤d)
    (v : FirstWest x y (d+1)) (b : Box x y p) :
    FirstWest (x+p) (y+p) (d-p+1) := by
  induction p generalizing x y d with
  | zero => exact v
  | succ p ih =>
    have c : Box (x+1) (y+1) p := by
      intro i a f
      rw [cell,cell,b _ (by omega) (by omega),b _ (by omega) (by omega),
        b _ (by omega) (by omega)]
    cases d with
    | zero => omega
    | succ d =>
      have w := (transport (j:=d+1) (x:=x) (y:=y) (b 0 (by omega) (by omega))
        (fun i h => b ↑(i+1) (by omega) (by omega))).mpr v
      rw [show x+(p+1)=x+1+p by omega,show y+(p+1)=y+1+p by omega,
        show d+1-(p+1)=d-p by omega]
      exact ih (by omega) w c

/-- A synchronously translated second pair cannot give a quick split
at a long common lag if the cross-match already sees that far. -/
theorem locked {k x z p d r s : Nat} (v : Branch k x (x+p) z (z+p) d r s)
    (b : Box x z p) : r=s+p ∧ 2*d+p+2≤r+s := by
  have a := depth b v.left.2
  have w := retreat (by omega : p≤r) v.left.2 b
  have eq : r-p=s := by
    rcases Nat.lt_trichotomy (r-p) s with h|h|h
    · exact False.elim (w.2 (v.right.2.1 _ (by omega)))
    · exact h
    exact False.elim (v.right.2.2 (w.1 _ (by omega)))
  have := v.later
  omega
end Ruliology.CellularAutomata.Rule30Orbit.ShiftLock
