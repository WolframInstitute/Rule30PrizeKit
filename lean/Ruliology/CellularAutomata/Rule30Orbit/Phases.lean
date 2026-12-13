module

public import Ruliology.CellularAutomata.Rule30Orbit.Rungs

/-!
# Rule 30 orbit comparisons — Phases

Pool phase classes and scan eastern codes. A collision in the coding
forces a split, giving conditional upper bounds on vocabulary growth.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.EastRate
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open DigitPack RungBound Annulus
set_option maxHeartbeats 2500000

/-- Bound on the vocabulary among all ages. The first H ages cannot
carry a ladder of height H, leaving only T transient ages to pay. -/
theorem early (T w H : Nat) :
    Book (fun t => t<T+H ∧ Ladder t w H) w T := by
  have age (t r k : Nat) (l : Ladder t r k) : k≤t := by
    induction k generalizing t r with
    | zero => omega
    | succ k ih =>
      obtain ⟨a,_,_,_,_,b⟩ := l
      have := ih _ _ b
      omega
  refine ⟨fun t => t-H,fun t g => ?_,fun x y p q e => ?_⟩
  · have := age _ _ _ g.2
    dsimp only;have := g.1
    omega
  have := age _ _ _ p.2
  have := age _ _ _ q.2
  dsimp only at e
  rw [show x=y by omega];exact fun _ _ => rfl

theorem all_ages {T h : Nat} (p : 0<h) (q : Regular h T) (n : Nat) :
    Book (fun _ => True) (660*n) (T+(h+1)*2^(645*n)) := by
  have a := join (early T (660*n) (15*n)) (PhaseRead.sharp (w:=660*n) (H:=15*n) p q)
  apply RungBound.lift (join a (cap n))
  · intro t _
    by_cases f : Ladder t (660*n) (15*n)
    · by_cases e : t<T+15*n
      · exact .inl (.inl ⟨e,f⟩)
      exact .inl (.inr ⟨by omega,f⟩)
    exact .inr f
  rw [show 660*n-15*n=645*n by omega, Nat.succ_mul h];omega

/-- L strict-east words of width r at actual ages, with no repetition. -/
def Sample (r L : Nat) := ∃ f : Nat → Nat, ∀ i j, i<L → j<L → Read (f i) (f j) r → i=j

theorem limit {T h n L : Nat} (p : 0<h) (q : Regular h T)
    (s : Sample (660*n) L) : L≤T+(h+1)*2^(645*n) := by
  obtain ⟨f,d⟩ := s
  exact RungBound.count (all_ages p q n) f (fun _ _ => trivial) d

theorem problem1_of_rate
    (a : ∀ C, ∃ n L, C*2^(645*n)<L ∧ Sample (660*n) L) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨n,L,b,s⟩ := a (T+(h+1))
  have := limit p q s
  have := Nat.le_mul_of_pos_right T (Nat.two_pow_pos (645*n))
  rw [Nat.add_mul] at b
  omega

end Ruliology.CellularAutomata.Rule30Orbit.EastRate

namespace Ruliology.CellularAutomata.Rule30Orbit.PhaseMass
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow Annulus
open RungBound DigitPack RungCodec
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

/-- When the raw final block contains a marker, it determines enough
predecessor bits to avoid both tag bits in a fixed center phase. -/
theorem bridge {x y r w : Nat} (z : ¬Free w (RungBound.tail (x+1) r))
    (f : Read x y r) (c : center x=center y)
    (e : ∀ i, i<w → RungBound.tail (x+1) r i=RungBound.tail (y+1) r i) :
    Read (x+1) (y+1) (r+w) := by
  have rim : Rim (x+1) (y+1) r (r+w) := by
    intro j lo hi
    have a := e (j-r-1) (by omega)
    unfold RungBound.tail at a
    rwa [show r+(j-r-1)+1=j by omega] at a
  have inner (i : Nat) (l : i≤r) : actual x i=actual y i := by
    cases i with
    | zero => exact c
    | succ i => exact f i l
  intro j l
  by_cases h : r≤j
  · exact rim _ (by omega) (by omega)
  rw [actual_law,actual_law,inner _ (by omega),inner _ (by omega)]
  by_cases cut : j+2≤r
  · rw [inner _ cut]
  apply Classical.byContradiction
  intro no
  apply z
  intro i m b a
  have hit : Mark (x+1) (r+i) m := by
    refine ⟨a.1,fun k s => ?_,?_⟩
    · have g := a.2.1 k s
      unfold RungBound.tail at g
      rwa [show r+(i+1+k)+1=r+i+2+k by omega] at g
    have g := a.2.2
    unfold RungBound.tail at g
    rwa [show r+(i+3*m+2)+1=r+i+3*m+3 by omega] at g
  apply no
  by_cases zero : i=0
  · rw [←inner (j+1) (by omega),show j+1=r+i by omega,Stock.black hit]
    rfl
  have back := Annulus.back (j:=r-1) (show r-1+1≤r+i by omega) hit
    (show r+i+3*m+3≤r+w by omega) (y:=y)
    (by rw [show r-1+1=r by omega];exact rim)
  rw [back _ (by omega) (by omega)]

def Group (h T a H r t : Nat) :=
  T+H≤t ∧ (t-H)%h=a ∧ Miss H r t

private theorem previous {h T a H x r w : Nat} (b : Group h T a (H+1) (r+w) x)
    (z : ¬Free w (RungBound.tail x r)) : Group h T a H r (x-1) := by
  obtain ⟨p,q,t⟩ := b
  refine ⟨by omega,by rwa [show x-1-H=x-(H+1) by omega],fun l => ?_⟩
  apply z
  intro i m s g
  apply t
  refine ⟨by omega,r+i,m,by omega,⟨g.1,?_,?_⟩,wider l (by omega)⟩
  · intro j b
    have u := g.2.1 j b
    unfold RungBound.tail at u
    rwa [show r+(i+1+j)+1=r+i+2+j by omega] at u
  have u := g.2.2
  unfold RungBound.tail at u
  rwa [show r+(i+3*m+2)+1=r+i+3*m+3 by omega] at u

private theorem mark {h T a H r B : Nat} (q : Regular h T) (w : Nat)
    (b : Book (Group h T a H r) r B) :
    Book (fun t => Group h T a (H+1) (r+w) t ∧ ¬Free w (RungBound.tail t r))
      (r+w) (2^w*B) := by
  obtain ⟨g,l,e⟩ := b
  refine ⟨fun t => 2^w*g (t-1)+binary w (RungBound.tail t r),
    fun t s => mul_lt (fits _ _) (l _ (previous s.1 s.2)),?_⟩
  intro x y u v neq
  obtain ⟨eq,raw⟩ := separate (fits _ _) (fits _ _) neq
  have sx := previous u.1 u.2
  have sy := previous v.1 v.2
  have f := e _ _ sx sy eq
  have c := aligned q (show T≤x-1-H by have := sx.1;omega)
    (show T≤y-1-H by have := sy.1;omega) sx.2.1 sy.2.1 H
  rw [Nat.sub_add_cancel (by have := sx.1;omega : H≤x-1),
    Nat.sub_add_cancel (by have := sy.1;omega : H≤y-1)] at c
  cases x with
  | zero => have := u.1.1;omega
  | succ x =>
    cases y with
    | zero => have := v.1.1;omega
    | succ y => exact bridge u.2 f c (bits raw)

private theorem unmark {h T a H r B : Nat} (w : Nat)
    (b : Book (Group h T a H r) r B) :
    Book (fun t => Group h T a H (r+w) t ∧ Free w (RungBound.tail t r))
      (r+w) (cost w*B) := by
  obtain ⟨g,l,e⟩ := b
  have rest (t : Nat) (s : Group h T a H (r+w) t) : Group h T a H r t :=
    ⟨s.1,s.2.1,fun u => s.2.2 (wider u (by omega))⟩
  refine ⟨fun t => cost w*g t+code w (RungBound.tail t r),
    fun t p => mul_lt (small p.2) (l _ (rest _ p.1)),?_⟩
  intro x y p q s i u
  obtain ⟨v,z⟩ := separate (small p.2) (small q.2) s
  by_cases cut : i<r
  · exact e _ _ (rest _ p.1) (rest _ q.1) v i cut
  have f := inj p.2 q.2 z (i-r) (by omega)
  unfold RungBound.tail at f
  rwa [show r+(i-r)=i by omega] at f

theorem missing {h T w B e : Nat} (q : Regular h T) (budget : 2^w≤B*e) (a n H : Nat) :
    Book (Group h T a H (n*w)) (n*w) (B^H*(cost w+e)^n) := by
  have pb : 0<B := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) budget)
  induction n generalizing H with
  | zero =>
    rw [Nat.zero_mul,Nat.pow_zero,Nat.mul_one]
    exact ⟨fun _ => 0,fun _ _ => Nat.pow_pos pb, fun _ _ _ _ _ i l => by omega⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    cases H with
    | zero =>
      exact ⟨fun _ => 0,fun _ v => False.elim (v.2.2 trivial),fun _ _ v => False.elim (v.2.2 trivial)⟩
    | succ H =>
      apply RungBound.lift (join (unmark w (ih (H+1))) (mark q w (ih H)))
      · intro t u
        by_cases z : Free w (RungBound.tail t (n*w))
        · exact Or.inl ⟨u,z⟩
        exact Or.inr ⟨u,z⟩
      rw [Nat.pow_succ (cost w+e),←Nat.mul_assoc (B^(H+1)),Nat.mul_add]
      apply Nat.add_le_add
      · exact Nat.le_of_eq (Nat.mul_comm _ _)
      apply Nat.le_trans (Nat.mul_le_mul_right _ budget)
      rw [Nat.pow_succ B]
      exact Nat.le_of_eq (by ac_rfl)

theorem pooled {h T w B e : Nat} (p : 0<h) (q : Regular h T) (budget : 2^w≤B*e) (n H : Nat) :
    Book (fun t => T+H≤t ∧ Miss H (n*w) t) (n*w) (h*(B^H*(cost w+e)^n)) := by
  let g := fun a => Classical.choose (missing q budget a n H)
  have t := fun a => Classical.choose_spec (missing q budget a n H)
  refine ⟨fun x => h*g ((x-H)%h) x+(x-H)%h, ?_, ?_⟩
  · intro x u
    exact mul_lt (Nat.mod_lt _ p) ((t _).1 x ⟨u.1,rfl,u.2⟩)
  intro x y u v z
  obtain ⟨s,a⟩ := separate (Nat.mod_lt _ p) (Nat.mod_lt _ p) z
  rw [a] at s
  exact (t _).2 _ _ ⟨u.1,a,u.2⟩ ⟨v.1,rfl,v.2⟩ s

end Ruliology.CellularAutomata.Rule30Orbit.PhaseMass

namespace Ruliology.CellularAutomata.Rule30Orbit.RungSplit
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open Annulus DigitPack RungBound
set_option maxHeartbeats 3000000

/-- A single pair of recurrent prefix types. The requested height is a
lower bound. No common residue, common visit, or assumed center color. -/
def Target (k : Nat) := ∃ x y r d, k≤d ∧ Ladder x r d ∧
  Rec x r ∧ Rec y r ∧ Rim x y 2 r ∧ ¬Read x y 2

/-- Walking back one rung reduces the rightmost site of disagreement by
one. If no disagreement reaches that site we can simply shorten j. -/
theorem extract {A R k : Nat} (old : ∀ t, A≤t → Rec t R)
    {j x y r d : Nat} (lo : k+j≤d) (u : r≤R) (b : A+d≤x) (c : A+d≤y)
    (z : Ladder x r d) (e : Rim x y j r) (bad : ¬Read x y r) : Target k := by
  induction j generalizing x y r d with
  | zero => exact False.elim (bad (Annulus.zero.mp e))
  | succ j ih =>
    by_cases small : j+1≤2
    · refine ⟨x,y,r,d,by omega,z,?_,?_,fun i l m => e i (by omega) m,?_⟩
      · intro S
        obtain ⟨t,l,w⟩ := old x (by omega) S
        exact ⟨t,l,fun i v => w i (by omega)⟩
      · intro S
        obtain ⟨t,l,w⟩ := old y (by omega) S
        exact ⟨t,l,fun i v => w i (by omega)⟩
      intro he
      apply bad
      intro i l
      by_cases g : i<2
      · exact he i g
      exact e _ (by omega) (by omega)
    by_cases m : actual x (j+1)=actual y (j+1)
    · apply ih (by omega) u b c z _ bad
      intro i l v
      by_cases g : i=j+1
      · rwa [g]
      exact e i (by omega) v
    cases d with
    | zero => omega
    | succ d =>
      cases x with
      | zero => omega
      | succ x =>
        cases y with
        | zero => omega
        | succ y =>
          obtain ⟨_,p,l,rp,a,z'⟩ := z
          rw [Nat.add_sub_cancel] at z'
          have hp := Tight.minimum z'
          have ee := back (by omega) a rp e
          apply ih (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega) z' ee
          intro h
          apply m
          rw [actual_law,actual_law]
          have q := h (j-1) (by omega)
          rw [show j-1+1=j by omega] at q
          rw [q,h j (by omega),h (j+1) (by omega)]

private theorem stable (r : Nat) : ∃ A, ∀ t, A≤t → Rec t r := by
  apply Classical.byContradiction
  intro no
  have bad : Often (fun t => ¬ Rec t r) := by
    intro A
    apply Classical.byContradiction
    intro z
    exact no ⟨A, fun t l => Classical.byContradiction (fun n => z ⟨t,l,n⟩)⟩
  obtain ⟨x,o,e⟩ := refine_box bad r
  apply o
  intro B
  obtain ⟨t,l,_,w,_⟩ := e B
  exact ⟨t,l,w⟩

/-- Recurrent prefix types only. There is no period premise. -/
theorem from_words {k n L : Nat} (s : ∃ f : Nat → Nat, (∀ i, i<L → Rec (f i) (660*n)) ∧
    ∀ i j, i<L → j<L → Read (f i) (f j) (660*n) → i=j)
    (size : 2^(645*n)+2^(645*n+k)<L) : Target k := by
  obtain ⟨A,old⟩ := stable (660*n)
  apply Classical.byContradiction
  intro no
  have book : Book (fun t => A+15*n≤t ∧ Ladder t (660*n) (15*n)) (660*n) (2^(645*n+k)) := by
    let j := 15*n-k
    have ub : 660*n-j≤645*n+k := by unfold j;omega
    refine ⟨fun t => binary (660*n-j) (tail t j),
      fun t _ => Nat.lt_of_lt_of_le (fits _ _) (Nat.pow_le_pow_right (by decide) ub),?_⟩
    intro x y l m e
    by_cases small : 15*n<k
    · have eq : j=0 := by unfold j;omega
      rw [eq] at e
      intro i h
      simpa only [tail,Nat.zero_add] using bits e i (by omega)
    apply Classical.byContradiction
    intro d
    apply no
    apply extract (j:=j) old (by unfold j;omega) (Nat.le_refl _) l.1 m.1 l.2 _ d
    intro i a b
    have v := bits e (i-j-1) (by omega)
    unfold tail at v
    rwa [show j+(i-j-1)+1=i by omega] at v
  have all : Book (fun t => A+15*n≤t) (660*n) (2^(645*n)+2^(645*n+k)) := by
    apply RungBound.lift (join (cap n) book) _ (Nat.le_refl _)
    intro t l
    by_cases f : Ladder t (660*n) (15*n)
    · exact Or.inr ⟨l,f⟩
    exact Or.inl f
  obtain ⟨f,r,u⟩ := s
  have vis (i : Nat) : ∃ y, i<L → A+15*n≤y ∧ Read (f i) y (660*n) := by
    by_cases p : i<L
    · obtain ⟨y,b,e⟩ := r i p (A+15*n)
      exact ⟨y,fun _ => ⟨b,e⟩⟩
    exact ⟨0,fun z => False.elim (p z)⟩
  let g := fun i => Classical.choose (vis i)
  have vv (i : Nat) (l : i<L) : A+15*n≤g i ∧ Read (f i) (g i) (660*n) :=
    Classical.choose_spec (vis i) l
  apply Nat.not_lt_of_ge (RungBound.count all g (fun i l => (vv i l).1) _) size
  intro i j l b e
  exact u i j l b (fun a t => ((vv i l).2 a t).trans ((e a t).trans ((vv j b).2 a t).symm))

theorem solution_if (s : ∀ k, Target k) : Problem1 := by
  apply Annulus.problem1_of_rims
  intro n p
  obtain ⟨x,y,r,d,b,l,_,_,e,z⟩ := s (n+2)
  have sub {t a H : Nat} (u : Ladder t a H) (k : Nat) (v : k≤H) : Ladder t a k := by
    induction k generalizing t a H with
    | zero => trivial
    | succ k ih =>
      cases H with
      | zero => omega
      | succ H =>
        obtain ⟨o,i,m,q,f,w⟩ := u
        exact ⟨o,i,m,q,f,ih w (by omega)⟩
  exact ⟨x,y,2,r,sub l _ b,e,z⟩
end Ruliology.CellularAutomata.Rule30Orbit.RungSplit

namespace Ruliology.CellularAutomata.Rule30Orbit.PhaseRate
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow Annulus
open RungBound DigitPack RungCodec
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 512

private theorem base : cost 13 = 1465 := by
  have a : cost 0=1 := by decide
  have b : cost 1=2 := by decide
  have c : cost 2=4 := by decide
  have t3 : cost 3=cost 2+2*cost 0+1 := recurrence 0
  have t4 : cost 4=cost 3+2*cost 1+1 := recurrence 1
  have t5 : cost 5=cost 4+2*cost 2+1 := recurrence 2
  have t6 : cost 6=cost 5+2*cost 3+1 := recurrence 3
  have t7 : cost 7=cost 6+2*cost 4+1 := recurrence 4
  have t8 : cost 8=cost 7+2*cost 5+1 := recurrence 5
  have t9 : cost 9=cost 8+2*cost 6+1 := recurrence 6
  have t10 : cost 10=cost 9+2*cost 7+1 := recurrence 7
  have t11 : cost 11=cost 10+2*cost 8+1 := recurrence 8
  have t12 : cost 12=cost 11+2*cost 9+1 := recurrence 9
  have t13 : cost 13=cost 12+2*cost 10+1 := recurrence 10
  omega

theorem cap {h T : Nat} (p : 0<h) (q : Regular h T) (n : Nat) :
    Book (fun t => T+3*n≤t ∧ Miss (3*n) (91*n) t) (91*n) (h*2^(88*n)) := by
  have a := PhaseMass.pooled (w:=13) (B:=8) (e:=1024) p q (by decide) (7*n) (3*n)
  rw [base, show (7*n)*13=91*n by omega,
    Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow] at a
  rw [Nat.pow_mul]
  exact RungBound.lift a (fun _ t => t) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem all_ages {T h : Nat} (p : 0<h) (q : Regular h T) (n : Nat) :
    Book (fun _ => True) (91*n) (T+3*n+2*h*2^(88*n)) := by
  have first : Book (fun t => t<T+3*n) (91*n) (T+3*n) := by
    exact ⟨fun t => t,fun _ z => z,fun x y _ _ e i _ => by rw [show x=y from e]⟩
  have a := join (PhaseRead.sharp (w:=91*n) (H:=3*n) p q) (cap p q n)
  apply RungBound.lift (join first a)
  · intro t _
    by_cases s : t<T+3*n
    · exact .inl s
    by_cases f : Ladder t (91*n) (3*n)
    · exact .inr (.inl ⟨by omega,f⟩)
    exact .inr (.inr ⟨by omega,f⟩)
  rw [show 91*n-3*n=88*n by omega, Nat.mul_assoc];omega

theorem limit {T h n L : Nat} (p : 0<h) (q : Regular h T)
    (s : EastRate.Sample (91*n) L) : L≤T+3*n+2*h*2^(88*n) := by
  obtain ⟨f,d⟩ := s
  exact RungBound.count (all_ages p q n) f (fun _ _ => trivial) d

theorem problem1_of_rate (a : ∀ C, ∃ n L, C*2^(88*n)<L ∧ EastRate.Sample (91*n) L) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨n,L,b,s⟩ := a (T+1+2*h)
  have := limit p q s
  have := Nat.le_mul_of_pos_right T (Nat.two_pow_pos (88*n))
  have big : 88*n<2^(88*n) := Nat.lt_two_pow_self
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at b
  omega

end Ruliology.CellularAutomata.Rule30Orbit.PhaseRate

namespace Ruliology.CellularAutomata.Rule30Orbit.RungScan
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open DigitPack RungBound
set_option maxHeartbeats 4000000
set_option maxRecDepth 3500

inductive State where
  | start | z | a | b | forced
deriving DecidableEq

open State

def nextOne : State → State
  | start => start
  | z => a
  | a => b
  | b => z
  | forced => start

def nextZero (s : State) := if s=a then forced else z

def run (t r W l : Nat) := r+l+1≤W ∧
  (∀ i, i<l → actual t (r+1+i)=true) ∧ actual t (r+l+1)=false

def seen (t r W : Nat) : State → Prop
  | start => True
  | z => ∃ m, run t r W (3*m)
  | a => ∃ m, run t r W (3*m+1)
  | b => ∃ m, run t r W (3*m+2)
  | forced => actual t r=true

private theorem one {t r W : Nat} {s : State}
    (v : seen t (r+1) W s) (g : actual t (r+1)=true) : seen t r W (nextOne s) := by
  have add (l : Nat) (u : run t (r+1) W l) : run t r W (l+1) := by
    obtain ⟨h,c,d⟩ := u
    refine ⟨by omega,?_,by rwa [show r+(l+1)=r+1+l by omega]⟩
    intro i hi
    cases i with
    | zero => exact g
    | succ i =>
      rw [show r+1+(i+1)=r+1+1+i by omega]
      exact c i (by omega)
  cases s with
  | start | forced => trivial
  | z | a => obtain ⟨m,h⟩ := v;exact ⟨m,add _ h⟩
  | b =>
    obtain ⟨m,h⟩ := v
    exact ⟨m+1,by rw [show 3*(m+1)=3*m+2+1 by omega];exact add _ h⟩

private theorem hit {t r W : Nat} (v : seen t (r+1) W a)
    (g : actual t (r+1)=false) : ∃ m, r+3*m+3≤W ∧ Mark t r m := by
  obtain ⟨m,h,c,d⟩ := v
  exact ⟨m,by omega,g,c,by rwa [show r+3*m+3=r+1+(3*m+1)+1 by omega]⟩

private theorem stop {t r W : Nat} (v : seen t (r+1) W a)
    (g : actual t (r+1)=false) : 0<t ∧ seen (t-1) r r forced := by
  obtain ⟨_,_,h⟩ := hit v g
  cases t with
  | zero => have e := h.2.1 0 (by omega);simp [actual,cell] at e;omega
  | succ t => exact ⟨by omega,Stock.black h⟩

def size : Nat → State → Nat
  | 0, _ => 1
  | n+1, s => size n (nextOne s) + if s=forced then 0 else size n (nextZero s)

/-- The second component stores the number of forced returns and is NOT
charged separately. The first component determines the second on legal scans. -/
def scan : Nat → State → Nat → Nat × Nat
  | 0, _, _ => (0,0)
  | n+1, s, x =>
    if actual x (n+1) then scan n (nextOne s) x else
    let p := scan n (nextZero s) (if s=a then x-1 else x)
    (size n (nextOne s)+p.1, if s=a then p.2+1 else p.2)

private theorem zeroStep {t r W : Nat} {s : State}
    (u : r+1≤W) (v : seen t (r+1) W s) (g : actual t (r+1)=false) :
    s≠forced ∧ seen (if s=a then t-1 else t) r (if s=a then r else W) (nextZero s) := by
  constructor
  · intro f;subst s;change actual t (r+1)=true at v;rw [g] at v;contradiction
  by_cases h : s=a
  · subst s;exact (stop v g).2
  simp only [nextZero,ite_eq_right h]
  exact ⟨0,by simpa [run] using And.intro u g⟩

theorem fit {n W t : Nat} {s : State} (u : n≤W) (v : seen t n W s) :
    (scan n s t).1 < size n s := by
  induction n generalizing W t s with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [scan,size]
    cases g : actual t (n+1) with
    | true =>
      simp only [ite_true]
      exact Nat.lt_of_lt_of_le (ih (by omega : n≤W) (one v g)) (Nat.le_add_right _ _)
    | false =>
      obtain ⟨ne,f⟩ := zeroStep u v g
      simp only [Bool.false_eq_true,ite_false,ite_eq_right ne]
      exact Nat.add_lt_add_left (ih (by split <;> omega) f) _

def wt : State → Nat
  | start => 1000
  | z => 884
  | a => 781
  | b => 939
  | forced => 531

theorem weight_bound (n : Nat) (s : State) : size n s * 250^n * 531 ≤ wt s * 471^n := by
  induction n generalizing s with
  | zero => cases s <;> decide
  | succ n ih =>
    have l := ih (nextOne s)
    have r := ih (nextZero s)
    rw [size,Nat.pow_succ,Nat.pow_succ,
      show ∀ a b c : Nat, (a+b)*(c*250)*531=(a*c*531+b*c*531)*250 by
        intro a b c;rw [Nat.add_mul,Nat.add_mul,Nat.add_mul];ac_rfl]
    rw [←Nat.mul_assoc (wt s)]
    cases s <;> simp only [nextOne,nextZero,wt,ite_true,ite_false,reduceCtorEq,
      Nat.zero_mul,Nat.add_zero] at * <;> omega

private theorem backstep {x y r W d : Nat}
    (bx : seen (x+1) (r+1) W a) (byy : seen (y+1) (r+1) W a)
    (l : actual (x+1) (r+1)=false) (m : actual (y+1) (r+1)=false)
    (v : Ladder x r d) (e : Rim x y d r) :
    Ladder (x+1) W (d+1) ∧ Rim (x+1) (y+1) (d+1) (r+1) := by
  obtain ⟨j,u,f⟩ := hit bx l
  obtain ⟨_,_,g⟩ := hit byy m
  refine ⟨⟨by omega,r,j,u,f,v⟩,?_⟩
  intro i p q
  by_cases last : i=r+1
  · subst i;exact l.trans m.symm
  obtain ⟨i,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  rw [actual_law,actual_law,e i (by omega) (by omega),e (i+1) (by omega) (by omega)]
  by_cases top : i+1=r
  · rw [top,Stock.black g];rfl
  rw [e (i+2) (by omega) (by omega)]

theorem agree {n W x y : Nat} {s : State}
    (u : n≤W) (v : seen x n W s) (z' : seen y n W s)
    (e : (scan n s x).1=(scan n s y).1) :
    (scan n s x).2=(scan n s y).2 ∧
    Ladder x W (scan n s x).2 ∧ Rim x y (scan n s x).2 n := by
  induction n generalizing W x y s with
  | zero => exact ⟨rfl,trivial,fun i l h => by omega⟩
  | succ n ih =>
    have extend {d : Nat} (r : Rim x y d n) (l : actual x (n+1)=actual y (n+1)) :
        Rim x y d (n+1) := by
      intro i p q
      by_cases f : i=n+1
      · rwa [f]
      exact r _ p (by omega)
    rw [scan,scan] at e ⊢
    cases b₁ : actual x (n+1) <;> cases b₂ : actual y (n+1) <;>
      simp only [b₁,b₂,Bool.false_eq_true,ite_false,ite_true] at e ⊢
    · obtain ⟨_,xv⟩ := zeroStep u v b₁
      obtain ⟨_,yv⟩ := zeroStep u z' b₂
      obtain ⟨f,g,l⟩ := ih (by split <;> omega) xv yv (Nat.add_left_cancel e)
      by_cases h : s=a
      · subst s
        have px := (stop v b₁).1
        have py := (stop z' b₂).1
        obtain ⟨x,rfl⟩ : ∃ i, x=i+1 := ⟨x-1,by omega⟩
        obtain ⟨y,rfl⟩ : ∃ i, y=i+1 := ⟨y-1,by omega⟩
        exact ⟨congrArg Nat.succ f,backstep v z' b₁ b₂ g l⟩
      simp only [ite_eq_right h] at f g l ⊢
      exact ⟨f,g,extend l (b₁.trans b₂.symm)⟩
    · have := fit (by omega : n≤W) (one z' b₂);omega
    · have := fit (by omega : n≤W) (one v b₁);omega
    obtain ⟨f,g,l⟩ := ih (by omega : n≤W) (one v b₁) (one z' b₂) e
    exact ⟨f,g,extend l (b₁.trans b₂.symm)⟩

def rank (w x : Nat) := (scan w start x).1
def depth (w x : Nat) := (scan w start x).2
def slots (w : Nat) := size w start

theorem rank_lt (w x : Nat) : rank w x<slots w := fit (Nat.le_refl _) (s:=start) trivial

theorem collision {w x y : Nat} (e : rank w x=rank w y) :
    depth w x=depth w y ∧ Ladder x w (depth w x) ∧ Rim x y (depth w x) w :=
  agree (Nat.le_refl _) (s:=start) trivial trivial e

theorem growth (w : Nat) : slots w * 250^w * 531 ≤ 1000 * 471^w :=
  weight_bound w start
end Ruliology.CellularAutomata.Rule30Orbit.RungScan

namespace Ruliology.CellularAutomata.Rule30Orbit.Ceiling
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open Annulus DigitPack RungBound RungScan RungSplit
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem age (w x : Nat) : depth w x≤x := by
  have aux {x r d : Nat} (g : Ladder x r d) : d≤x := by
    induction d generalizing x r with
    | zero => omega
    | succ d ih =>
      obtain ⟨_,_,_,_,_,s⟩ := g
      have := ih s;omega
  exact aux (collision (w:=w) (x:=x) rfl).2.1

/-- One code class has exactly the distinctions made by a center word,
read from its own anchor, ending just before each observation. -/
theorem fibres {w x y : Nat} (b : rank w x=rank w y) :
    Read x y w ↔ Word (x-depth w x) (y-depth w y) (depth w x) := by
  obtain ⟨f,g,e⟩ := collision b
  rw [←f,←Annulus.zero]
  have p := PhaseSuffix.address (show depth w x≤y by rw [f];exact age _ _) g e 0 (by omega)
  exact p

def startAge (w x : Nat) := x-depth w x
def tag (T h z : Nat) : Nat := if z<T then z else T+z%h

private theorem fitsTag {h : Nat} (p : 0<h) (T z : Nat) : tag T h z<T+h := by
  unfold tag;have := Nat.mod_lt z p;split <;> omega

private theorem sameTag {T h x y : Nat} (q : Regular h T) (z : tag T h x=tag T h y) :
    Same x y := by
  unfold tag at z
  split at z <;> split at z
  · subst y;exact fun _ => rfl
  · omega
  · omega
  exact aligned q (by omega) (by omega) (Nat.add_left_cancel z) rfl

/-- A class can contain at most T+h distinct prefixes, even counting
transient ages, without any lower bound on the observed depth. -/
theorem fibre_bound {T h w L : Nat} {f : Nat → Nat} (p : 0<h) (q : Regular h T)
    (u : ∀ i j, i<L → j<L → rank w (f i)=rank w (f j))
    (d : ∀ i j, i<L → j<L → Read (f i) (f j) w → i=j) : L≤T+h := by
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => tag T h (startAge w (f i)))
    (fun _ _ => fitsTag p _ _)
  intro i j a b e
  exact d _ _ a b ((fibres (u _ _ a b)).mpr (fun n _ => sameTag q e n))

theorem all_ages {T h : Nat} (p : 0<h) (q : Regular h T) (w : Nat) :
    Book (fun _ => True) w ((T+h)*slots w) := by
  refine ⟨fun t => (T+h)*rank w t+tag T h (startAge w t),
    fun t _ => mul_lt (fitsTag p _ _) (rank_lt _ _),?_⟩
  intro x y _ _ b
  obtain ⟨v,a⟩ := separate (fitsTag p T _) (fitsTag p T _) b
  exact (fibres v).mpr (fun n _ => sameTag q a n)

theorem limit {T h w L : Nat} (p : 0<h) (q : Regular h T) (s : EastRate.Sample w L) :
    L≤(T+h)*slots w := by
  obtain ⟨f,d⟩ := s
  exact RungBound.count (all_ages p q w) f (fun _ _ => trivial) d

theorem problem1_of_rate (a : ∀ C, ∃ w L, C*slots w<L ∧ EastRate.Sample w L) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,b,s⟩ := a (T+h)
  exact Nat.not_lt_of_ge (limit p q s) b

def Diverse (w L : Nat) := ∃ f : Nat → Nat, (∀ i, i<L → Rec (f i) w) ∧
    ∀ i j, i<L → j<L → Read (f i) (f j) w → i=j

private theorem rechoose {w L : Nat} (d : Diverse w L) (A : Nat) :
    ∃ g : Nat → Nat, (∀ i, i<L → A≤g i) ∧
    ∀ i j, i<L → j<L → Read (g i) (g j) w → i=j := by
  obtain ⟨f,r,u⟩ := d
  have vis (i : Nat) : ∃ y, i<L → A≤y ∧ Read (f i) y w := by
    by_cases p : i<L
    · obtain ⟨y,b,e⟩ := r i p A
      exact ⟨y,fun _ => ⟨b,e⟩⟩
    exact ⟨0,fun z => False.elim (p z)⟩
  let g := fun i => Classical.choose (vis i)
  have vv (i : Nat) (l : i<L) : A≤g i ∧ Read (f i) (g i) w :=
    Classical.choose_spec (vis i) l
  refine ⟨g,fun i l => (vv i l).1,?_⟩
  intro i j l b e
  exact u i j l b (fun a t => ((vv i l).2 a t).trans ((e a t).trans ((vv j b).2 a t).symm))

theorem recurrent {T h w L : Nat} (p : 0<h) (q : Regular h T) (s : Diverse w L) :
    L≤h*slots w := by
  obtain ⟨f,l,d⟩ := rechoose s (T+w)
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => h*rank w (f i)+startAge w (f i)%h)
    (fun _ _ => mul_lt (Nat.mod_lt _ p) (rank_lt _ _))
  intro i j b c v
  obtain ⟨u,e⟩ := separate (Nat.mod_lt _ p) (Nat.mod_lt _ p) v
  have late (i : Nat) (b : i<L) : T≤startAge w (f i) := by
    have := Tight.minimum (collision (w:=w) (x:=f i) rfl).2.1
    have := l i b;unfold startAge;omega
  exact d _ _ b c ((fibres u).mpr (fun n _ => aligned q (late i b) (late j c) e rfl n))

end Ruliology.CellularAutomata.Rule30Orbit.Ceiling

namespace Ruliology.CellularAutomata.Rule30Orbit.Bridge
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open Annulus DigitPack RungBound RungScan RungSplit Ceiling
set_option maxHeartbeats 4000000

/-- Two visits to one scan class with k common anchored readings and
at least one later difference before the observations. -/
def Split (w k x y : Nat) :=
  rank w x=rank w y ∧ Word (startAge w x) (startAge w y) k ∧ ¬Read x y w

theorem delay {w k x y : Nat} (s : Split w k x y) :
    k<depth w x ∧ Rim x y (depth w x-k) w := by
  obtain ⟨b,p,d⟩ := s
  have u : k<depth w x := by
    apply Classical.byContradiction
    intro z
    exact d ((fibres b).mpr (fun i a => p i (by omega)))
  obtain ⟨f,g,e⟩ := collision b
  refine ⟨u,(PhaseSuffix.address (show depth w x≤y by rw [f];exact age _ _) g e
    (depth w x-k) (by omega)).mpr ?_⟩
  unfold startAge at p;rw [←f] at p
  exact fun i l => p i (by omega)

/-- Finite two-visit test with no recurrence assumptions. -/
theorem finite {T h w k x y : Nat} (p : 0<h) (q : Regular h T)
    (s : Split w k x y) : 2+k≤T+h := by
  let f := fun i : Nat => if i=0 then startAge w x else startAge w y
  have c : Common f 2 k := by
    intro i _ j l
    simp only [f,ite_true]
    split
    · rfl
    exact (s.2.1 j l).symm
  apply Grow.bound p q (by decide : 2≤2) c
  intro i j l r eq
  rw [show i=0 by omega,show j=1 by omega] at eq
  exact s.2.2 ((fibres s.1).mpr (fun a _ => eq a))

theorem solution_of_splits (a : ∀ k, ∃ w x y, Split w k x y) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,s⟩ := a (T+h)
  have := finite p q s
  omega

private theorem stable (r : Nat) : ∃ A, ∀ t, A≤t → Rec t r := by
  apply Classical.byContradiction
  intro no
  have bad : Often (fun t => ¬ Rec t r) := by
    intro A
    apply Classical.byContradiction
    intro z
    exact no ⟨A, fun t l => Classical.byContradiction (fun n => z ⟨t,l,n⟩)⟩
  obtain ⟨x,o,e⟩ := refine_box bad r
  apply o
  intro B
  obtain ⟨t,l,_,w,_⟩ := e B
  exact ⟨t,l,w⟩

theorem to_target {w k : Nat} (s : ∀ A, ∃ x y, A≤x ∧ A≤y ∧ Split w k x y) :
    Target k := by
  obtain ⟨A,old⟩ := stable w
  obtain ⟨x,y,l,m,u⟩ := s (A+w)
  obtain ⟨_,g,_⟩ := collision u.1
  have := Tight.minimum g
  obtain ⟨b,e⟩ := delay u
  exact RungSplit.extract old (by omega) (Nat.le_refl w) (by omega) (by omega) g e u.2.2

def key (w k x : Nat) :=
  2^k * rank w x + binary k (fun i => center (startAge w x+i))

theorem key_implies {w k x y : Nat} (e : key w k x=key w k y)
    (d : ¬Read x y w) : Split w k x y := by
  unfold key at e
  obtain ⟨g,f⟩ := separate (fits _ _) (fits _ _) e
  exact ⟨g,bits f,d⟩

theorem split_of_many {w k L A : Nat} {f : Nat → Nat}
    (u : ∀ i, i<L → A≤f i)
    (b : ∀ i j, i<L → j<L → Read (f i) (f j) w → i=j)
    (l : 2^k*slots w<L) : ∃ x y, A≤x ∧ A≤y ∧ Split w k x y := by
  apply Classical.byContradiction
  intro z
  apply Nat.not_lt_of_ge _ l
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => key w k (f i))
    (fun _ _ => mul_lt (fits _ _) (rank_lt _ _))
  intro i j a c e
  apply b _ _ a c
  exact Classical.byContradiction (fun d => z ⟨_,_,u i a,u j c,key_implies e d⟩)

/-- Visits may be arbitrarily far apart. Neither equal residues nor
the independent realizability of two prefixes on separate orbits is used. -/
theorem selective {w k L : Nat} (s : Diverse w L) (l : 2^k*slots w<L) : Target k := by
  apply to_target (w:=w)
  intro A
  obtain ⟨f,r,b⟩ := s
  have vis (i : Nat) : ∃ y, i<L → A≤y ∧ Read (f i) y w := by
    by_cases p : i<L
    · obtain ⟨y,v,e⟩ := r i p A
      exact ⟨y,fun _ => ⟨v,e⟩⟩
    exact ⟨0,fun z => False.elim (p z)⟩
  let g := fun i => Classical.choose (vis i)
  have vv (i : Nat) (m : i<L) : A≤g i ∧ Read (f i) (g i) w :=
    Classical.choose_spec (vis i) m
  apply split_of_many (f:=g) (fun i m => (vv i m).1) _ l
  intro i j m n e
  exact b i j m n (fun a t => ((vv i m).2 a t).trans ((e a t).trans ((vv j n).2 a t).symm))

end Ruliology.CellularAutomata.Rule30Orbit.Bridge
