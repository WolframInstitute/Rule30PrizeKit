module

public import Ruliology.CellularAutomata.Rule30Orbit.Rewind
public import Ruliology.CellularAutomata.Rule30Window

/-!
# Rule 30 orbit comparisons — Leading

Follow the first discrepancy along a leading diagonal. Express a
terminal disagreement by a spatial match, allowing an independent delay.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Leading
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open RungScan Rewind Spatial
set_option maxHeartbeats 3600000

def FirstWest (x y j : Nat) :=
  (∀ i, i<j → cell x (-(i:Int))=cell y (-(i:Int))) ∧
  cell x (-(j:Int)) ≠ cell y (-(j:Int))

/-- Two actual rows agree at −j+1,…,j and differ at the single site −j. -/
def Hit (x y j : Nat) := FirstWest x y j ∧ Read x y j

private theorem pass {x y a : Nat}
    (e : Read x y 1)
    (u : ∀ i, i≤a → cell x (-(i:Int))=cell y (-(i:Int))) :
    cell (x+1) (-(a:Int))=cell (y+1) (-(a:Int)) ↔
    cell x (-(↑(a+1:Nat):Int))=cell y (-(↑(a+1:Nat):Int)) := by
  have right : cell x (-(a:Int)+1)=cell y (-(a:Int)+1) := by
    cases a with
    | zero => exact e 0 (by decide)
    | succ a =>
      rw [show -(↑(a+1:Nat):Int)+1= -(a:Int) by omega]
      exact u a (by omega)
  rw [cell,cell,show -(a:Int)-1= -(↑(a+1:Nat):Int) by omega,
      right,u a (Nat.le_refl a)]
  exact (by decide : ∀ a b c d : Bool, rule a c d=rule b c d ↔ a=b) _ _ _ _

/-- A discrepancy advances by exactly one until it reaches the center. -/
theorem transport {x y j : Nat} (c : center x=center y) (e : Read x y 1) :
    FirstWest (x+1) (y+1) j ↔ FirstWest x y (j+1) := by
  constructor
  · intro f
    have h (i : Nat) (l : i≤j) : cell x (-(i:Int))=cell y (-(i:Int)) := by
      induction i using Nat.strongRecOn with
      | ind i ih =>
        cases i with
        | zero => exact c
        | succ i => exact (pass e (fun m b => ih m (by omega) (by omega))).mp
                        (f.1 i (by omega))
    exact ⟨fun i b => h _ (by omega),fun a => f.2 ((pass e h).mpr a)⟩
  intro f
  exact ⟨fun i b => (pass e (fun m z => f.1 m (by omega))).mpr (f.1 _ (by omega)),
    fun a => f.2 ((pass e (fun m z => f.1 m (by omega))).mp a)⟩

theorem advance {x y j : Nat} (u : Hit x y (j+1)) : Hit (x+1) (y+1) j := by
  have c : center x=center y := u.1.1 0 (by omega)
  have all (i : Nat) (l : i≤j+1) : actual x i=actual y i := by
    cases i with
    | zero => exact c
    | succ i => exact u.2 i l
  refine ⟨(transport c (fun i l => u.2 i (by omega))).mpr u.1,?_⟩
  intro i l
  rw [actual_law,actual_law,all i (by omega),all (i+1) (by omega),all (i+2) (by omega)]

theorem output {x y j : Nat} (u : Hit x y j) :
    Word x y j ∧ center (x+j)≠center (y+j) := by
  induction j generalizing x y with
  | zero => exact ⟨fun _ l => False.elim (by omega),u.1.2⟩
  | succ j ih =>
    obtain ⟨v,d⟩ := ih (advance u)
    rw [show x+1+j=x+(j+1) by omega,show y+1+j=y+(j+1) by omega] at d
    refine ⟨?_,d⟩
    intro i l
    cases i with
    | zero => exact u.1.1 0 (by omega)
    | succ i =>
      rw [show x+(i+1)=x+1+i by omega,show y+(i+1)=y+1+i by omega]
      exact v i (by omega)

private theorem period {T h x y j : Nat} (p : 0<h) (q : Regular h T)
    (w : Word x y j) (z : center (x+j)≠center (y+j)) : j+2≤T+h := by
  let f := fun i : Nat => if i=0 then x else y
  have c : Common f 2 j := by
    intro i _ k l
    simp only [f,ite_true]
    split
    · rfl
    exact (w k l).symm
  rw [Nat.add_comm j 2]
  apply Grow.bound p q (by decide : 2≤2) c
  intro i k a b e
  rw [show i=0 by omega,show k=1 by omega] at e
  exact z (e j)

theorem bounded {T h x y j : Nat} (p : 0<h) (q : Regular h T) (u : Hit x y j) :
    j+2≤T+h := period p q (output u).1 (output u).2

theorem solution (a : ∀ k : Nat, ∃ x y j, k≤j ∧ Hit x y j) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,u,v⟩ := a (T+h)
  have := bounded p q v
  omega

/-- A common east prefix supplies d readings before the observation.
A west difference at j supplies j more after it and forces divergence. -/
theorem score {T h x y j w d : Nat} (p : 0<h) (q : Regular h T)
    (l : j≤w) (u : Ladder x w d) (r : Read x y w) (f : FirstWest x y j) :
    d+j+2≤T+h := by
  have v := (read_scan r).2
  have a := exact_depth.mp u
  have b := Ceiling.age w y
  obtain ⟨g,s⟩ := Stock.history (by omega) u r
  obtain ⟨m,z⟩ := output (x:=x) (y:=y) (j:=j) ⟨f,fun i t => r i (by omega)⟩
  apply period (x:=x-d) (y:=y-d) p q
  · intro i e
    by_cases e' : i<d
    · exact s _ e'
    rw [show x-d+i=x+(i-d) by omega,show y-d+i=y+(i-d) by omega]
    exact m _ (by omega)
  rwa [show x-d+(d+j)=x+j by omega,show y-d+(d+j)=y+j by omega]

/-- Unwind exactly n levels, provided at least one remains.
No restriction of the current width by the west discrepancy is needed. -/
theorem unwind {x y j w d n : Nat} (pos : 0<d)
    (u : Ladder x w (d+n)) (r : Read x y w) (f : FirstWest x y j) :
    n≤x ∧ n≤y ∧ FirstWest (x-n) (y-n) (j+n) ∧ Read (x-n) (y-n) (4*d-1) := by
  induction n generalizing x y j w with
  | zero =>
    have := Tight.minimum u
    exact ⟨by omega,by omega,f,fun i h => r i (by omega)⟩
  | succ n ih =>
    change Ladder x w (d+n+1) at u
    have a := exact_depth.mp u
    have b := (read_scan r).2
    have c := Ceiling.age w y
    obtain ⟨g,k,m,l,z,v⟩ := u
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        rw [Nat.add_sub_cancel] at v
        have t := Tight.minimum v
        have eq := (Stock.back z l r).2
        have z' := (transport (x:=x) (y:=y) (j:=j) (eq 0 (by omega))
          (fun i h => eq (i+1) (by omega))).mp f
        obtain ⟨a',b',f',r'⟩ := ih v (fun i h => eq _ h) z'
        rw [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega,
          show j+(n+1)=j+1+n by omega]
        exact ⟨by omega,by omega,f',r'⟩

/-- Any tall pair gives an entire interval of west conflicts with
the original time lag, irrespective of marker timing and width. -/
theorem lower {k r x y j : Nat} (p : 0<k) (s : Crossing.Pair k r x y)
    (t : 5*j<4*k) : j+1≤x ∧ j+1≤y ∧ Hit (x-(j+1)) (y-(j+1)) j := by
  have u : Ladder x r (k+1) := exact_depth.mpr s.1.1
  have g := (Crossing.shared p s.1 s.2.1).1
  have b := Ceiling.age r y
  obtain ⟨a,i,m,l,z,v⟩ := u
  cases x with
  | zero => omega
  | succ x =>
    cases y with
    | zero => omega
    | succ y =>
      rw [Nat.add_sub_cancel] at v
      have i' := Tight.minimum v
      have e : Read x y i := Annulus.zero.mp (Annulus.back (j:=0) (by omega) z l s.2.1)
      have f : FirstWest x y 0 := by
        refine ⟨fun _ a => False.elim (by omega),?_⟩
        intro q
        apply s.2.2
        rw [show 1=0+1 by decide,actual_law,actual_law]
        have eq : actual x 0=actual y 0 := q
        rw [eq,e 0 (by omega),e 1 (by omega)]
      obtain ⟨l₁,l₂,g₁,g₂⟩ := unwind (d:=k-j) (n:=j) (by omega)
        (by rwa [Nat.sub_add_cancel (show j≤k by omega)]) e f
      rw [Nat.zero_add] at g₁
      rw [show x+1-(j+1)=x-j by omega,show y+1-(j+1)=y-j by omega]
      exact ⟨by omega,by omega,g₁,fun i b => g₂ i (by omega)⟩

theorem fromPair {k r x y : Nat} (p : 0<k) (s : Crossing.Pair k r x y) :
    ∃ j, j≤k ∧ j+1≤x ∧ j+1≤y ∧ 4*k≤5*j+5 ∧ Hit (x-(j+1)) (y-(j+1)) j := by
  let j := (4*k-1)/5
  obtain ⟨a,b,f⟩ := lower (j:=j) p s (by unfold j;omega)
  exact ⟨j,by unfold j;omega,a,b,by unfold j;omega,f⟩

end Ruliology.CellularAutomata.Rule30Orbit.Leading

namespace Ruliology.CellularAutomata.Rule30Orbit.LeadingStep
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus Leading
set_option maxHeartbeats 3600000

def pair (x j : Nat) := (actual x j,actual x (j+1))

private theorem read_left {x y j : Nat} (r : Read (x+1) (y+1) j)
    (e : pair x j=pair y j) : ∀ i, i≤j+1 → actual x i=actual y i := by
  have u : actual x j=actual y j := congrArg Prod.fst e
  have v : actual x (j+1)=actual y (j+1) := congrArg Prod.snd e
  have aux (n : Nat) : ∀ i, i+n=j+1 → actual x i=actual y i := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i l
      by_cases a : i=j+1
      · rwa [a]
      by_cases b : i=j
      · rwa [b]
      have f := r i (by omega)
      rw [actual_law,actual_law,ih (n-1) (by omega) (i+1) (by omega),
        ih (n-2) (by omega) (i+2) (by omega)] at f
      exact (by decide : ∀ a b c d : Bool, rule a c d=rule b c d → a=b) _ _ _ _ f
  exact fun i h => aux (j+1-i) i (by omega)

/-- The two predecessor cells at the boundary are the exact cost of one more level. -/
theorem extend {x y j : Nat} :
    Hit x y (j+1) ↔ Hit (x+1) (y+1) j ∧ pair x j=pair y j := by
  constructor
  · intro h
    have eq (i : Nat) (l : i≤j+1) : actual x i=actual y i := by
      cases i with
      | zero => exact h.1.1 0 (by omega)
      | succ i => exact h.2 i l
    exact ⟨advance h,Prod.ext (eq _ (by omega)) (eq _ (by omega))⟩
  rintro ⟨h,p⟩
  have a := read_left h.2 p
  exact ⟨(transport (a 0 (by omega)) (fun i b => a (i+1) (by omega))).mp h.1,
    fun i l => a _ l⟩

/-- At index i (zero based), read sites i,i+1 at age t−i−1. -/
def digit (t i : Nat) := pair (t-(i+1)) i

def Equal (t s n : Nat) := ∀ i, i<n → digit t i = digit s i

theorem diagonal {t s j : Nat} (l : j≤t) (r : j≤s) :
    Hit (t-j) (s-j) j ↔ center t≠center s ∧ Equal t s j := by
  induction j with
  | zero =>
    constructor
    · intro h
      exact ⟨h.1.2,fun _ a => False.elim (by omega)⟩
    rintro ⟨d,_⟩
    exact ⟨⟨fun _ a => False.elim (by omega),d⟩,fun _ a => False.elim (by omega)⟩
  | succ j ih =>
    rw [extend,show t-(j+1)+1=t-j by omega,show s-(j+1)+1=s-j by omega,
      ih (by omega) (by omega)]
    constructor
    · rintro ⟨⟨d,e⟩,p⟩
      refine ⟨d,?_⟩
      intro i b
      by_cases a : i=j
      · subst i;exact p
      exact e i (by omega)
    rintro ⟨d,e⟩
    exact ⟨⟨d,fun i b => e i (by omega)⟩,e j (by omega)⟩

def Predict (n : Nat) :=
    ∀ t s, n≤t → n≤s → Equal t s n → center t=center s

theorem antitone {n m : Nat} (p : Predict n) (l : n≤m) : Predict m :=
  fun t s a b e => p _ _ (by omega) (by omega) (fun i h => e _ (by omega))

theorem exact_test (n : Nat) : ¬Predict n ↔ ∃ x y, Hit x y n := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    apply no
    intro t s l r e
    exact Classical.byContradiction (fun d =>
      bad ⟨_,_,(diagonal l r).mpr ⟨d,e⟩⟩)
  rintro ⟨x,y,h⟩ p
  rw [←Nat.add_sub_cancel x n,←Nat.add_sub_cancel y n] at h
  obtain ⟨d,e⟩ := (diagonal (t:=x+n) (s:=y+n) (j:=n) (by omega) (by omega)).mp h
  exact d (p _ _ (by omega) (by omega) e)

theorem prediction {T h : Nat} (p : 0<h) (q : Regular h T) :
    Predict (T+h-1) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,u⟩ := (exact_test _).mp bad
  have := bounded p q u
  omega

theorem solution (u : ∀ n, ¬Predict n) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  exact u _ (prediction p q)

end Ruliology.CellularAutomata.Rule30Orbit.LeadingStep

namespace Ruliology.CellularAutomata.Rule30Orbit.UpperLanding
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Leading Stock WestTree Coupling Grow
set_option maxHeartbeats 2500000

def Box (x y k : Nat) := ∀ i : Int, -(k:Int)≤i → i≤(k:Int) → cell x i=cell y i

def Escape (x y d : Nat) :=
  center (x+(d-1))=true ∨ center (y+(d-1))=true ∨ cell (x+(d-1)) 1=cell (y+(d-1)) 1

def Win (x y k d : Nat) := Box x y k ∧ FirstWest x y d ∧ Escape x y d

/-- A central match of radius k fixes k+1 center readings. -/
theorem cone {x y k : Nat} (u : Box x y k) : Word x y (k+1) := by
  have e (t : Nat) (lt : t≤k) : Box (x+t) (y+t) (k-t) := by
    induction t with
    | zero => exact u
    | succ t ih =>
      have v := ih (by omega)
      intro i l r
      rw [←Nat.add_assoc,←Nat.add_assoc y,cell,cell,
        v _ (by omega) (by omega),v _ (by omega) (by omega),v _ (by omega) (by omega)]
  exact fun i l => e i (by omega) 0 (by omega) (by omega)

theorem depth {x y k d : Nat} (u : Box x y k) (v : FirstWest x y d) : k<d :=
  Nat.lt_of_not_ge fun h => v.2 (u _ (by omega) (by omega))

/-- Nonidentical ages always give a finite landing index. -/
theorem exists_distance {x y k : Nat} (s : x<y) (u : Box x y k) :
    ∃ d, k<d ∧ d≤y ∧ FirstWest x y d := by
  obtain ⟨d,l,b,f⟩ := Depth.first (w:=0) s (by simp [low,Nat.mod_one])
  have z := (Black.fork_iff _ _ _).mp f
  have g : FirstWest x y (d+1) := by
    refine ⟨?_,z.2⟩
    intro i h
    cases i with
    | zero => exact u 0 (by omega) (by omega)
    | succ i => exact z.1 i (by omega)
  exact ⟨_,depth u g,by omega,g⟩

/-- Equal center futures force a cancellation at the one selected delay. -/
theorem forced {x y d : Nat} (s : Same x y) (v : FirstWest x y d) :
    center (x+(d-1))=false ∧ center (y+(d-1))=false ∧
    cell (x+(d-1)) 1 ≠ cell (y+(d-1)) 1 := by
  cases d with
  | zero => exact False.elim (v.2 (s 0))
  | succ d =>
    have f : Depth.Fork x y d := (Black.fork_iff _ _ _).mpr
      ⟨fun i l => v.1 _ (by omega),v.2⟩
    have a := ((Depth.signal s).mp f).2
    have b := s d
    change cell (x+d) 0=cell (y+d) 0 at b
    unfold orCol at a
    exact (by decide : ∀ c e f g : Bool, c=f → (c || e)≠(f || g) →
      c=false ∧ f=false ∧ e≠g) _ _ _ _ b a

theorem escape_diff {x y d : Nat} (v : FirstWest x y d) (e : Escape x y d) :
    ¬Same x y := by
  intro s
  obtain ⟨a,b,c⟩ := forced s v
  rcases e with h|h|h
  · simp [a] at h
  · simp [b] at h
  · exact c h

theorem bounded {T h x y k d : Nat} (p : 0<h) (q : Regular h T) (u : Win x y k d) :
    k+3≤T+h := by
  let f := fun i : Nat => if i=0 then x else y
  have c : Common f 2 (k+1) := by
    intro i _ z l
    simp only [f,ite_true]
    split
    · rfl
    exact (cone u.1 z l).symm
  have g : Distinct f 2 := by
    intro i j l r e
    rw [show i=0 by omega,show j=1 by omega] at e
    exact escape_diff u.2.1 u.2.2 e
  have := Grow.bound p q (by decide : 2≤2) c g
  omega

private theorem terminal {x y j : Nat} (u : Hit x y (j+1)) :
    cell (x+j) 1=cell (y+j) 1 := by
  induction j generalizing x y with
  | zero => exact u.2 0 (by decide)
  | succ j ih =>
    rw [show x+(j+1)=x+1+j by omega,show y+(j+1)=y+1+j by omega]
    exact ih (advance u)

theorem of_hit {x y k d : Nat} (l : k<d) (u : Hit x y d) : Win x y k d := by
  refine ⟨?_,u.1,Or.inr (Or.inr ?_)⟩
  · intro i a b
    by_cases m : i≤0
    · rw [show i= -↑((-i).toNat) by omega]
      exact u.1.1 _ (by omega)
    have g := u.2 (i.toNat-1) (by omega)
    unfold EastCode.actual at g
    rwa [show (↑(i.toNat-1+1 : Nat):Int)=i by omega] at g
  · cases d with
    | zero => omega
    | succ d => exact terminal u

theorem solution (a : ∀ k, ∃ x y d, Win x y k d) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,w⟩ := a (T+h)
  have := bounded p q w
  omega

end Ruliology.CellularAutomata.Rule30Orbit.UpperLanding

namespace Ruliology.CellularAutomata.Rule30Orbit.LeadingColors
open Rule30Jen Rule30Prize Stock EastCode Leading LeadingStep Rule30Window
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 65536

private def stamp : Bool → Bool → Bool → Nat
  | false,false,false => 14
  | false,false,true => 63
  | false,true,false => 22
  | false,true,true => 3
  | true,false,false => 25
  | true,false,true => 15
  | true,true,false => 47
  | true,true,true => 8

/-- At one fixed shared cylinder (+0,+1) = 10, all four predecessor
states occur with each western label on the actual singleton. -/
theorem palette (b : Bool) (p : Bool × Bool) : ∃ x : Nat, x≤63 ∧
    pair x 1=p ∧ cell (x+1) (-1)=b ∧ cell (x+1) 0=true ∧ cell (x+1) 1=false := by
  have f : ∀ b i j : Bool, let t := stamp b i j
      t≤63 ∧ (row 64 t).testBit 65=i ∧ (row 64 t).testBit 66=j ∧
      (row 64 (t+1)).testBit 63=b ∧ (row 64 (t+1)).testBit 64=true ∧
      (row 64 (t+1)).testBit 65=false := by decide +kernel
  obtain ⟨i,j⟩ := p
  let x := stamp b i j
  obtain ⟨l,i',j',a,u,v⟩ := f b i j
  have q : x≤63 := l
  rw [row_testBit 64 x (by omega)] at i' j'
  rw [row_testBit 64 (x+1) (by omega)] at a u v
  exact ⟨x,q,Prod.ext i' j',a,u,v⟩

theorem realize (p q : Bool × Bool) : ∃ x y : Nat, x≤63 ∧ y≤63 ∧ pair x 1=p ∧
    pair y 1=q ∧ Hit (x+1) (y+1) 1 ∧ (Hit x y 2 ↔ p=q) := by
  obtain ⟨x,l,g,a,b,c⟩ := palette false p
  obtain ⟨y,r,f,d,e,w⟩ := palette true q
  have h : Hit (x+1) (y+1) 1 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i u
      rw [show i=0 by omega]
      exact b.trans e.symm
    · change cell (x+1) (-1) ≠ cell (y+1) (-1)
      rw [a,d]; decide
    intro i u
    rw [show i=0 by omega]
    exact c.trans w.symm
  refine ⟨x,y,l,r,g,f,h,?_⟩
  rw [show 2=1+1 by decide,extend,g,f]
  exact and_iff_right h

/-- No coarsening of the four states is a sound equality test for
synchronous extension, even restricted to these small ages. -/
theorem necessary {α : Type} (code : Bool × Bool → α)
    (sound : ∀ x y, x≤63 → y≤63 → Hit (x+1) (y+1) 1 →
      code (pair x 1)=code (pair y 1) → Hit x y 2) :
    ∀ p q, code p=code q → p=q := by
  intro p q u
  obtain ⟨x,y,l,r,g,f,h,a⟩ := realize p q
  exact a.mp (sound x y l r h (by rwa [g,f]))

end Ruliology.CellularAutomata.Rule30Orbit.LeadingColors

namespace Ruliology.CellularAutomata.Rule30Orbit.DelayLift
open Rule30Jen Rule30Prize Leading LeadingStep UpperLanding Stock EastCode
set_option maxHeartbeats 3000000

/-- The exact predecessor information is the same pair as for an exact Hit,
even if the western split is far beyond the central matching interval. -/
theorem extend {x y k d : Nat} :
    Win x y (k+1) (d+1) ↔ Win (x+1) (y+1) k d ∧ pair x k=pair y k := by
  have time (z : 0<d) : Escape x y (d+1) ↔ Escape (x+1) (y+1) d := by
    unfold Escape
    rw [show x+1+(d-1)=x+(d+1-1) by omega,show y+1+(d-1)=y+(d+1-1) by omega]
  constructor
  · intro h
    have m := depth h.1 h.2.1
    have b := h.1
    exact ⟨⟨(fun i a u => by rw [cell,cell,b _ (by omega) (by omega),
      b _ (by omega) (by omega),b _ (by omega) (by omega)]),
      (transport (b 0 (by omega) (by omega)) (fun i l => b ↑(i+1) (by omega) (by omega))).mpr h.2.1,
      (time (by omega)).mp h.2.2⟩,Prod.ext (b _ (by omega) (by omega)) (b _ (by omega) (by omega))⟩
  rintro ⟨⟨b,f,e⟩,p⟩
  have m := depth b f
  have u : actual x k=actual y k := congrArg Prod.fst p
  have v : actual x (k+1)=actual y (k+1) := congrArg Prod.snd p
  have aux (n : Nat) : ∀ i, i+n=k+1 → actual x i=actual y i := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i l
      by_cases a : i=k+1
      · rwa [a]
      by_cases a : i=k
      · rwa [a]
      have g : actual (x+1) (i+1)=actual (y+1) (i+1) := b _ (by omega) (by omega)
      rw [actual_law,actual_law,ih (n-1) (by omega) (i+1) (by omega),
          ih (n-2) (by omega) (i+2) (by omega)] at g
      exact (by decide : ∀ a b c d : Bool, rule a c d=rule b c d → a=b) _ _ _ _ g
  have past : FirstWest x y (d+1) :=
    (transport (aux (k+1) 0 (by omega)) (fun i l => aux (k-i) (i+1) (by omega))).mp f
  refine ⟨?_,past,(time (by omega)).mpr e⟩
  intro i l r
  by_cases c : i≤0
  · rw [show i= -↑((-i).toNat) by omega]
    exact past.1 _ (by omega)
  rw [show i= ↑i.toNat by omega]
  exact aux (k+1-i.toNat) _ (by omega)

/-- Landing delay is an independent parameter of a terminal test at radius zero. -/
theorem diagonal {t s k d : Nat} (l : k≤t) (r : k≤s) :
    Win (t-k) (s-k) k (d+k) ↔ Win t s 0 d ∧ Equal t s k := by
  induction k with
  | zero =>
    simp only [Nat.sub_zero,Nat.add_zero]
    exact ⟨fun g => ⟨g,fun i h => False.elim (by omega)⟩,And.left⟩
  | succ k ih =>
    rw [←Nat.add_assoc,extend,show t-(k+1)+1=t-k by omega,show s-(k+1)+1=s-k by omega,ih (by omega) (by omega)]
    constructor
    · rintro ⟨⟨v,w⟩,z⟩
      refine ⟨v,?_⟩
      intro i a
      by_cases p : i=k
      · subst i;exact z
      exact w i (by omega)
    rintro ⟨v,w⟩
    exact ⟨⟨v,fun i a => w i (by omega)⟩,w k (by omega)⟩

/-- One can start from any unlocked terminal pair and append
matching earlier pairs. Terminal clocks need not disagree. -/
theorem solution (a : ∀ k, ∃ t s d, k≤t ∧ k≤s ∧ Win t s 0 d ∧ Equal t s k) :
    Problem1 := by
  apply UpperLanding.solution
  intro k
  obtain ⟨t,s,d,l,r,v⟩ := a k
  exact ⟨_,_,_,(diagonal l r).mpr v⟩

end Ruliology.CellularAutomata.Rule30Orbit.DelayLift
