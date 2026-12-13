module

public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Corners

Reconstruct histories from corner data. Compare ranks and nested
observations to derive escape tests and exhibit failures of rigidity.
-/

@[expose] public section

/-!
A nonlinear half-line obstruction to deducing exponential vocabulary
from full triangular rank, even assuming an early-repeat deficit.
The western row here is infinite and the eastern input beyond site 1 is free.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.RankModel
open Rule30Jen
set_option maxHeartbeats 2500000

def s : Nat → Nat
 | 0 => 12
 | i+1 => s i + 2*(3*s i/8)

theorem growth (i : Nat) : 12+i ≤ s i ∧ s i % 2=0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [s];omega

theorem jump (i : Nat) : s i < s (i+1) := by
  have g := growth i
  rw [s];omega

theorem mono {i j : Nat} (e : i≤j) : s i≤s j := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (jump _))

theorem gap {i j : Nat} (e : i<j) :
    s (i+1)≤s j ∧ s (i+1)-s i < s (j+1)-s j := by
  have g := growth i
  have k := mono (Nat.succ_le_of_lt e)
  rw [s] at k
  rw [s,s]
  omega

noncomputable def head (t : Nat) : Bool := by
  classical
  exact decide (¬ ∃ i, s i=t)

theorem mark (t : Nat) : head t=false ↔ ∃ i, s i=t := by
  classical
  simp [head]

theorem empty {t : Nat} (h : ∀ i, s i≠t) : head t=true := by
  cases eq : head t
  · obtain ⟨i,k⟩ := (mark t).mp eq
    exact False.elim (h i k)
  · rfl

theorem next (x : Nat) : ∃ i, x≤s i ∧ 4*s i≤7*x+48 := by
  suffices ∀ n, x≤s n → ∃ i, x≤s i ∧ 4*s i≤7*x+48 from this x (by have := growth x;omega)
  intro n
  induction n with
  | zero => intro p; exact ⟨0,p,by rw [s];omega⟩
  | succ n ih =>
    intro p
    by_cases a : x≤s n
    · exact ih a
    exact ⟨n+1,p,by rw [s];omega⟩

def EqWord (x y n : Nat) := ∀ i, i<n → head (x+i)=head (y+i)

theorem early {x y n : Nat} (lt : x<y) (e : EqWord x y n) : 10*n ≤ 9*y+220 := by
  obtain ⟨i,a,b⟩ := next x
  by_cases f : n≤s i-x
  · omega
  have hit (j : Nat) (b : x≤s j) (d : s j-x<n) : ∃ k, s k=y+(s j-x) := by
    apply (mark _).mp
    rw [←e _ d,Nat.add_sub_of_le b]
    exact (mark _).mpr ⟨_,rfl⟩
  obtain ⟨j,h⟩ := hit i a (by omega)
  have ij : i<j := Nat.lt_of_not_ge (fun g => by have := mono g;omega)
  obtain ⟨u,v⟩ := gap ij
  by_cases c : n≤s (i+1)-x
  · rw [s] at u c
    omega
  obtain ⟨k,l⟩ := hit (i+1) (by have := jump i;omega) (by omega)
  have jk : j<k := Nat.lt_of_not_ge (fun g => by have := mono g;have := jump i;omega)
  have := (gap jk).1
  omega

theorem unique_late {x n i j : Nat} (big : 2*n+2≤x)
    (p : i<n) (q : j<n) (a : head (x+i)=false) (b : head (x+j)=false) :
    i=j := by
  obtain ⟨k,u⟩ := (mark _).mp a
  obtain ⟨l,v⟩ := (mark _).mp b
  rcases Nat.lt_trichotomy k l with h|h|h
  · have := (gap h).1
    rw [s] at this
    have := (growth k).2
    omega
  · rw [h] at u;omega
  · have := (gap h).1
    rw [s] at this
    have := (growth l).2
    omega

def wall (t : Nat) := decide (t%2=1)

noncomputable def west (t : Nat) : Nat → Bool
  | 0 => head t
  | 1 => xor (head (t+1)) (head t)
  | k+2 => xor (west (t+1) (k+1)) (west t (k+1) || west t k)
termination_by k => k

theorem white {t : Nat} (e : head t=false) : wall t=false := by
  obtain ⟨i,rfl⟩ := (mark _).mp e
  simp [wall,(growth i).2]

theorem update (t k : Nat) :
    west (t+1) k = rule (west t (k+1)) (west t k) (if k=0 then wall t else west t (k-1)) := by
  cases k with
  | zero =>
    simp [west,rule]
    cases h : head t
    · rw [white h];cases head (t+1) <;> decide
    · cases head (t+1) <;> simp
  | succ k =>
    rw [ite_eq_right (by omega),Nat.add_sub_cancel]
    rw [west.eq_3,rule]
    exact (show ∀ a b c : Bool, a=xor (xor a (b || c)) (b || c) by decide) _ _ _

noncomputable def east (t : Nat) := !(head (t-t%2))
noncomputable def free (t : Nat) := if t%2=0 then false else head (t+1)

theorem seam (t : Nat) :
    wall (t+1)=rule (west t 0) (wall t) (east t) ∧
    east (t+1)=rule (wall t) (east t) (free t) := by
  unfold wall east free rule
  rw [west.eq_1]
  by_cases b : t%2=0
  · rw [show (t+1)%2=1 by omega,b,show t+1-1=t by omega,Nat.sub_zero]
    cases head t <;> simp
  · have one : t%2=1 := by omega
    have h : head t=true := empty (fun i v => by have := (growth i).2; omega)
    rw [one,h,show (t+1)%2=0 by omega,Nat.sub_zero]
    by_cases a : head (t+1)=true
    · rw [a];cases head (t-1) <;> decide
    have g : head (t-1)=true := by
      have f : head (t+1)=false := Bool.eq_false_iff.mpr a
      obtain ⟨i,u⟩ := (mark _).mp f
      apply empty
      intro j v
      have p : j<i := Nat.lt_of_not_ge (fun z => by have := mono z;omega)
      have w := (gap p).1
      rw [s] at w
      have := (growth j).1
      omega
    rw [g];cases e : head (t+1)
    · decide
    · contradiction

def Same (x y n : Nat) := ∀ k, k<n → west x k=west y k

theorem equiv_word (x y n : Nat) : Same x y n ↔ EqWord x y n := by
  induction n generalizing x y with
  | zero => simp [Same,EqWord]
  | succ n ih =>
    have lens (z t : Nat) : west z (t+1) =
        xor (west (z+1) t) (west z t || if t=0 then false else west z (t-1)) := by
      cases t with
      | zero => simp [west]
      | succ t => rw [west.eq_3,ite_eq_right (by omega),Nat.add_sub_cancel]
    constructor
    · intro e
      have tail : Same (x+1) (y+1) n := by
        intro t g
        have w := e (t+1) (by omega)
        rw [lens,lens,e t (by omega),e (t-1) (by omega)] at w
        exact (show ∀ a b c : Bool, xor a c=xor b c → a=b by decide) _ _ _ w
      intro i l
      cases i with
      | zero => simpa [west] using e 0 (by omega)
      | succ j =>
        have z := (ih _ _).mp tail j (by omega)
        rwa [show x+1+j=x+(j+1) by omega,show y+1+j=y+(j+1) by omega] at z
    · intro e k l
      have u := (ih x y).mpr (fun i p => e _ (by omega))
      have v : Same (x+1) (y+1) n := by
        apply (ih _ _).mpr
        intro i p
        rw [show x+1+i=x+(i+1) by omega,show y+1+i=y+(i+1) by omega]
        exact e _ (by omega)
      cases k with
      | zero => rw [west.eq_1,west.eq_1];exact e 0 (by omega)
      | succ k => rw [lens,lens,v k (by omega),u k (by omega),u (k-1) (by omega)]

theorem deficit {x y n : Nat} (lt : x<y) (a : Same x y n) :
    10*n ≤ 9*y+220 := early lt ((equiv_word x y n).mp a)

theorem linear (n : Nat) :
    ∃ color : Nat → Nat, (∀ x, color x < 3*n+3) ∧
    (∀ x y, color x=color y → Same x y n) ∧
    (∀ x, 2*n+2≤x → color x≤n) := by
  classical
  let key (x : Nat) := fun i => i<n ∧ head (x+i)=false
  let f (x : Nat) := if h : ∃ i, key x i then Classical.choose h else n
  have spec (x : Nat) (u : 2*n+2≤x) (i : Nat) (g : i<n) :
      head (x+i)=false ↔ f x=i := by
    unfold f
    split
    · rename_i h
      have z : Classical.choose h<n ∧ head (x+Classical.choose h)=false := Classical.choose_spec h
      exact ⟨fun e => unique_late u z.1 g z.2 e,fun e => e ▸ z.2⟩
    · rename_i h
      exact ⟨fun e => False.elim (h ⟨i,g,e⟩),by omega⟩
  have bound (x : Nat) : f x≤n := by
    unfold f
    split
    · rename_i h
      exact Nat.le_of_lt (Classical.choose_spec h).1
    · omega
  refine ⟨fun x => if x<2*n+2 then n+1+x else f x, fun x => ?_,fun x y h => ?_,fun x p => ?_⟩
  · have := bound x
    dsimp only;split <;> omega
  · apply (equiv_word _ _ _).mpr
    intro i g
    have hx := bound x
    have hy := bound y
    dsimp only at h
    split at h <;> split at h
    · rw [show x=y by omega]
    · omega
    · omega
    have a := spec x (by omega) i g
    have b := spec y (by omega) i g
    rw [h] at a
    cases e : head (x+i) <;> cases u : head (y+i) <;> simp_all
  · dsimp only;rw [ite_eq_right (by omega)]; exact bound x

theorem common {h : Nat} (p : 0<h) :
    ∃ r, r<h ∧ ∀ B, ∃ i, B≤i ∧ s i%h=r := by
  apply Classical.byContradiction
  intro no
  have bnd (r : Nat) (b : r<h) : ∃ B, ∀ i, B≤i → s i%h≠r := by
    apply Classical.byContradiction
    intro q
    apply no
    refine ⟨r,b,fun B => ?_⟩
    apply Classical.byContradiction
    intro m
    exact q ⟨B,fun i l f => m ⟨i,l,f⟩⟩
  have all (k : Nat) (g : k≤h) : ∃ B, ∀ i, B≤i → k≤s i%h := by
    induction k with
    | zero => exact ⟨0,by intros;omega⟩
    | succ k ih =>
      obtain ⟨A,a⟩ := ih (by omega)
      obtain ⟨B,b⟩ := bnd k (by omega)
      exact ⟨A+B,fun i v => by have := a i (by omega);have := b i (by omega);omega⟩
  obtain ⟨B,b⟩ := all h (by omega)
  exact Nat.not_le_of_lt (Nat.mod_lt _ p) (b B (Nat.le_refl _))

theorem pivots (h : Nat) (p : 0<h) :
    ∃ r, r<h ∧ ∀ d T L, h ∣ d → ∃ x y, T≤x ∧ x+L<y ∧ x%h=r ∧ y%h=r ∧
    Same x y d ∧ west x d≠west y d := by
  obtain ⟨r,b,f⟩ := common p
  refine ⟨r,b,fun d T L z => ?_⟩
  let a := (d+L+1)*h
  have u : d+L<a := by unfold a; have := Nat.mul_le_mul_left (d+L+1) p;omega
  obtain ⟨i,g,v⟩ := f (4*(d+T+a)+1)
  have prev (j : Nat) (l : j<i) : s j+d<s i := by
    have q := (gap l).1
    have m := growth i
    rw [s] at q
    omega
  have nxt (j : Nat) (l : i<j) : s i+a<s j := by
    have q := (gap l).1
    have m := growth i
    rw [s] at q
    omega
  let x := s i-d
  have e : x+d=s i := by unfold x;have := growth i;omega
  have l : T≤x := by have := growth i;omega
  have modx : x%h=r := by
    rw [←v,←e]
    obtain ⟨k,rfl⟩ := z
    rw [Nat.add_mul_mod_self_left]
  have mody : (x+a)%h=r := by unfold a;rw [Nat.add_mul_mod_self_right,modx]
  have eh : EqWord x (x+a) d := by
    intro j q
    -- Take a shift exceeding the whole matching segment, as well as L.
    have x1 : head (x+j)=true := by
      apply empty
      intro k w
      by_cases z : k<i
      · have := prev k z;omega
      · have := mono (show i≤k by omega);omega
    have y1 : head (x+a+j)=true := by
      apply empty
      intro k w
      rcases Nat.lt_trichotomy k i with o|o|o
      · have := prev k o;omega
      · subst k;omega
      · have := nxt k o;omega
    exact x1.trans y1.symm
  have diff : head (x+d)≠head (x+a+d) := by
    have x1 := (mark (x+d)).mpr ⟨i,e.symm⟩
    have y1 : head (x+a+d)=true := by
      apply empty
      intro k w
      by_cases o : i<k
      · have := nxt k o;omega
      · have := mono (show k≤i by omega);omega
    rw [x1,y1];decide
  have agree := (equiv_word _ _ _).mpr eh
  refine ⟨x,x+a,l,by omega,modx,mody,agree,fun w => ?_⟩
  have same : Same x (x+a) (d+1) := by
    intro j q
    by_cases z : j=d
    · rw [z,w]
    exact agree j (by omega)
  exact diff ((equiv_word _ _ _).mp same d (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.RankModel

namespace Ruliology.CellularAutomata.Rule30Orbit.RankEscape
open Rule30Jen RankModel
set_option maxHeartbeats 2200000

def alt (k : Nat) : Bool := decide (k%2=0)
theorem flip (k : Nat) : alt (k+1)= !alt k := by
  unfold alt
  by_cases q : k%2=0
  · rw [decide_eq_true q,decide_eq_false (by omega)];rfl
  · rw [decide_eq_false q,decide_eq_true (by omega)];rfl

theorem inverse (t k : Nat) :
    west t (k+1)=xor (west (t+1) k) (west t k || if k=0 then false else west t (k-1)) := by
  cases k with
  | zero => simp [west]
  | succ k => rw [west.eq_3,ite_eq_right (by omega),Nat.add_sub_cancel]

theorem stripe {n x : Nat} (p : ∀ i, i<n → head (x+i)=true) :
    ∀ k, k<n → west x k=alt k := by
  induction n generalizing x with
  | zero => intros;omega
  | succ n ih =>
    have a := ih (x:=x) (fun i h => p i (by omega))
    have b := ih (x:=x+1) (fun i h => by
      rw [show x+1+i=x+(i+1) by omega]
      exact p _ (by omega))
    intro k g
    cases k with
    | zero =>
      rw [west.eq_1]
      exact p 0 (by omega)
    | succ k =>
      rw [inverse,flip,a k (by omega),b k (by omega)]
      by_cases z : k=0
      · subst k;rfl
      rw [ite_eq_right z,a (k-1) (by omega)]
      have f := flip (k-1)
      rw [show k-1+1=k by omega] at f
      rw [f]
      cases alt (k-1) <;> decide

theorem back (t k : Nat) :
    (∀ j, k≤j → j<k+4 → west (t+1) j=alt j) →
    west t (k+4)=alt (k+4) := by
  intro z
  have i (d : Nat) : west t (d+1+1) =
      xor (west (t+1) (d+1)) (west t (d+1) || west t d) := by
    rw [inverse,ite_eq_right (by omega),Nat.add_sub_cancel]
  rw [i (k+2),i (k+1),i k,inverse t k]
  rw [z _ (by omega) (by omega),z _ (by omega) (by omega),
      z _ (by omega) (by omega),z _ (by omega) (by omega)]
  have f (b c a : Bool) :
      let x := xor a (c || b)
      let y := xor (!a) (x || c)
      let u := xor (!!a) (y || x)
      xor (!!!a) (u || y) = !!!!a := by decide +revert
  rw [flip (k+3),flip (k+2),flip (k+1),flip k]
  exact f _ _ _

theorem retreat (u t n : Nat)
    (run : ∀ i, i<n → head (t+u+i)=true) :
    ∀ k, 4*u≤k → k<n+u → west t k=alt k := by
  induction u generalizing t with
  | zero => exact fun k _ h => stripe run k h
  | succ u ih =>
    have z := ih (t+1) (fun i l => by rw [show t+1+u=t+(u+1) by omega];exact run i l)
    intro k b c
    have w := back t (k-4) (fun j g h => z j (by omega) (by omega))
    rwa [show k-4+4=k by omega] at w

theorem infinite (t W : Nat) : ∃ k, W≤k ∧ west t k=true := by
  obtain ⟨i,hi⟩ : ∃ i, 100*(W+t+10) ≤ i := ⟨_,Nat.le_refl _⟩
  let x := s i+1
  let n := s (i+1)-x
  have big : 100*(W+t+10) ≤ s i := by have := (growth i).1;omega
  have len : 3*x ≤ 4*n+15 := by unfold n x; rw [s];omega
  have run (j : Nat) (h : j<n) : head (x+j)=true := by
    apply empty
    intro l g
    by_cases z : i<l
    · have := (gap z).1; unfold n x at *;omega
    · have := mono (show l≤i by omega);unfold x at *;omega
  let u := x/6
  let y := x-u
  have step : y+u=x := by unfold y u;omega
  have a := retreat u y n (by rw [step];exact run)
  have p : 4*u<n+u := by unfold u x at *;omega
  let K := 2*((n+u-1)/2)
  have value : west y K=true := by
    unfold K
    rw [a _ (by omega) (by omega)]
    unfold alt
    exact decide_eq_true (by omega)
  have move : ∀ b k : Nat, west (t+b) k=true → ∃ j, k≤j+b ∧ west t j=true := by
    intro b
    induction b with
    | zero => exact fun k h => ⟨k,by omega,h⟩
    | succ b ih =>
      intro k h
      rw [←Nat.add_assoc,update] at h
      by_cases z : k=0
      · subst k
        by_cases v : west (t+b) 0=true
        · obtain ⟨j,l,m⟩ := ih _ v;exact ⟨j,by omega,m⟩
        have zero : west (t+b) 0=false := Bool.eq_false_iff.mpr v
        have w := white (show head (t+b)=false by rwa [west.eq_1] at zero)
        simp [rule,zero,w] at h
        obtain ⟨j,l,m⟩ := ih _ h;exact ⟨j,by omega,m⟩
      have q : ∃ j, k≤j+1 ∧ west (t+b) j=true := by
        apply Classical.byContradiction
        intro no
        have bnd (j) (g : k≤j+1) := Bool.eq_false_iff.mpr (fun e => no ⟨j,g,e⟩)
        rw [ite_eq_right z,bnd _ (by omega),bnd _ (by omega),bnd _ (by omega)] at h
        contradiction
      obtain ⟨j,l,m⟩ := q
      obtain ⟨z,r,v⟩ := ih _ m
      exact ⟨z,by omega,v⟩
  obtain ⟨k,m,b⟩ := move (y-t) K (by rw [Nat.add_sub_of_le (by unfold y u x;omega)];exact value)
  have l : W≤k := by unfold K y u x at *;omega
  exact ⟨k,l,b⟩

end Ruliology.CellularAutomata.Rule30Orbit.RankEscape

namespace Ruliology.CellularAutomata.Rule30Orbit.Nested
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 2100000

/-- Sites are listed right to left. The terminal site p m is the center.
The first split delays exceed the requested margins, with no claim
to attain specified exact delays. -/
structure Frame (B Q m : Nat) (margin : Nat → Nat) (N : Nat) (p k : Nat → Nat) : Prop where
  origin : B+p 0=N
  last : p m=0
  down : ∀ i j, i<j → j≤m → p j<p i
  multiple : ∀ i, i≤m → Q ∣ p i
  large : ∀ i, i<m → margin i<k i
  later : ∀ i j, i<j → j<m → k i+margin j<k j
  born : ∀ i, i<m → Gap (p i) (N-p i+k i)

theorem liftGap {p H d D : Nat} (a : Gap p d)
    (mov : ∀ j, j<D → Per j H) (b : d<D) : Gap (p+H) d := by
  exact ⟨a.1,(mov d b p).trans a.2.1,fun j g u => (mov j (by omega) p).trans (a.2.2 j g u)⟩

/-- Unconditional construction on the singleton. A new large return
preserves the entire old list of first splits exactly. -/
theorem grow (B : Nat) {Q : Nat} (q : 0<Q) (margin : Nat → Nat) (m : Nat) :
    ∃ N p k L, Frame B Q m margin N p k ∧ ∀ i, i<m → k i≤L := by
  induction m with
  | zero =>
    refine ⟨B,fun _ => 0,fun _ => 0,0,
      ⟨rfl,rfl,?_,fun _ _ => Nat.dvd_zero _,?_,?_,?_⟩,?_⟩ <;> intros <;> omega
  | succ m ih =>
    obtain ⟨N,p,k,L,f,b⟩ := ih
    let n := N+L+margin m
    let H := 2^n*Q
    have h : 0<H := Nat.mul_pos (Nat.pow_pos (by decide)) q
    have r : Q ∣ H := Nat.dvd_mul_left _ _
    obtain ⟨d,v,_,g,w,_⟩ := transfer (n:=n) h (Nat.dvd_mul_right _ _)
    unfold n at v
    let p' := fun i => if i≤m then p i+H else 0
    let k' := fun i => if i<m then k i else d-N
    refine ⟨N+H,p',k',d-N,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · simp only [p',Nat.zero_le,ite_true,←Nat.add_assoc,f.origin]
    · unfold p'; rw [ite_eq_right (by omega)]
    · intro i j u l
      unfold p'
      rw [ite_eq_left (show i≤m by omega)]
      by_cases a : j≤m
      · rw [ite_eq_left a]
        exact Nat.add_lt_add_right (f.down _ _ u a) H
      · rw [ite_eq_right a];omega
    · intro i _
      unfold p'
      split
      · next a => exact Nat.dvd_add (f.multiple i a) r
      · exact Nat.dvd_zero _
    · intro i u
      unfold k'
      split
      · next a => exact f.large i a
      · rw [show i=m by omega];omega
    · intro i j u l
      unfold k'
      rw [ite_eq_left (by omega)]
      split
      · next a => exact f.later _ _ u a
      · have aa := b i (by omega)
        rw [show j=m by omega];omega
    · intro i u
      unfold p' k'
      rw [ite_eq_left (by omega)]
      split
      · next a =>
          rw [Nat.add_sub_add_right]
          have aa := b i a
          exact liftGap (f.born i a) w (by omega)
      · rw [show i=m by omega,f.last,Nat.zero_add,
            show N+H-H+(d-N)=d by omega]
        exact g
    · intro i u
      unfold k'
      split
      · next a => have aa := b i a;omega
      · exact Nat.le_refl _


variable {B Q m N : Nat} {margin p k : Nat → Nat}

theorem bounds (f : Frame B Q m margin N p k) (i : Nat) (hi : i<m) :
    0<p i ∧ p i+B≤N := by
  have a := f.down i m hi (Nat.le_refl _)
  have b := f.origin
  by_cases z : i=0
  · subst i;omega
  have g := f.down 0 i (by omega) (by omega)
  omega

/-- At all the selected sites, the copied observations are exact through
a long common history when compared to their individual lagged originals.
No assumption about the center's eventual behavior is needed. -/
theorem copies (f : Frame B Q m margin N p k) (i : Nat) (hi : i<m) :
    (∀ t, t<N+k i → p i≤t → cell t (p i)=center (t-p i)) ∧
    cell (N+k i) (p i) = !center (N+k i-p i) := by
  obtain ⟨h,b⟩ := bounds f i hi
  obtain ⟨d,_,_,g,w,z⟩ := transfer (n:=0) h (by simp)
  rw [Clocks.unique g (f.born i hi)] at w z
  have a (t : Nat) (u : p i≤t) : cell t (p i)=R (t-p i) (t-p i+p i) := by
    unfold R
    rw [show (((t-p i+p i):Nat):Int)-(↑(t-p i):Int)=p i by omega,Nat.sub_add_cancel u]
  constructor
  · intro t l u
    rw [a t u,w (t-p i) (by omega)]
    exact (center_eq_R _).symm
  · rw [a (N+k i) (by omega),show N+k i-p i=N-p i+k i by omega,z]
    unfold center
    rw [center_eq_R]

def From (B N m : Nat) (p k : Nat → Nat) : Prop :=
  ∀ i, i<m →
    (∀ t, B+p i≤t → t<N+k i → cell t (p i)=center t) ∧
    cell (N+k i) (p i) ≠ center (N+k i)

/-- Exact failure certificate for any constructed frame. Either it has
the prescribed first splits, or the center differs at an explicit lag
divisible by Q between the same finite slices. -/
theorem alternative (f : Frame B Q m margin N p k) :
    From B N m p k ∨
    ∃ i t, i<m ∧ B≤t ∧ t+p i≤N+k i ∧ center (t+p i) ≠ center t := by
  apply Classical.or_iff_not_imp_right.mpr
  intro none i hi
  have b := (bounds f i hi).2
  have same (t : Nat) (u : B+p i≤t) (v : t≤N+k i) : center t=center (t-p i) := by
    apply Classical.byContradiction
    intro bad
    exact none ⟨i,t-p i,hi,by omega,by omega,
      by rwa [Nat.sub_add_cancel (by omega : p i≤t)]⟩
  obtain ⟨g,a⟩ := copies f i hi
  refine ⟨fun t l u => (g t u (by omega)).trans (same t l (by omega)).symm,?_⟩
  rw [a,same _ (by omega) (Nat.le_refl _)]
  cases center (N+k i-p i) <;> decide

theorem matched {P T : Nat} (per : ∀ t, T≤t → center (t+P)=center t)
    (b : T≤B) (d : P ∣ Q) (f : Frame B Q m margin N p k) :
    From B N m p k := by
  rcases alternative f with h|⟨i,t,u,l,_,z⟩
  · exact h
  obtain ⟨r,e⟩ := Nat.dvd_trans d (f.multiple i (by omega))
  exact False.elim (z (by
    rw [e,Nat.mul_comm P]
    exact periodic_mul per _ _ (by omega)))

theorem common (f : Frame B Q m margin N p k) (a : From B N m p k)
    (i : Nat) (hi : i<m) :
    (∀ t, N≤t → t<N+k i → cell t (p i)=center t) ∧
    cell (N+k i) (p i) ≠ center (N+k i) := by
  have b := (bounds f i hi).2
  exact ⟨fun t l u => (a i hi).1 t (by omega) u,(a i hi).2⟩

/-- At observation time N+k_i the ith selected site disagrees with
the center and every later selected site agrees. These entries give
a unit triangular matrix after XOR with the center bit. -/
theorem triangle (f : Frame B Q m margin N p k) (a : From B N m p k) :
    ∀ i, i<m → cell (N+k i) (p i) ≠ center (N+k i) ∧
      ∀ j, i<j → j<m → cell (N+k i) (p j)=center (N+k i) := by
  intro i hi
  refine ⟨(a i hi).2,fun j u v => ?_⟩
  have e := f.later i j u v
  exact (common f a j v).1 _ (by omega) (by omega)

theorem required (ep : EventuallyPeriodic center) :
    ∃ T P : Nat, 0<P ∧ ∀ B, T≤B → ∀ Q, 0<Q → ∀ m margin,
    ∃ N p k, Frame B (P*Q) m margin N p k ∧ From B N m p k := by
  obtain ⟨T,P,h,per⟩ := ep
  refine ⟨T,P,h,fun B b Q q m margin => ?_⟩
  obtain ⟨N,p,k,_,f,_⟩ := grow B (Nat.mul_pos h q) margin m
  exact ⟨N,p,k,f,matched per b (Nat.dvd_mul_right _ _) f⟩


theorem problem1_of_failure
    (h : ∀ n, ∃ m margin N p k,
        Frame n (Factor.fac n) m margin N p k ∧ ¬ From n N m p k) :
    Problem1 := by
  rintro ⟨T,P,q,per⟩
  obtain ⟨m,margin,N,p,k,f,a⟩ := h (T+P)
  exact a (matched per (by omega) (Factor.divisible q (by omega)) f)

end Ruliology.CellularAutomata.Rule30Orbit.Nested

namespace Ruliology.CellularAutomata.Rule30Orbit.Corner
open Rule30Jen Rule30Diagonals Rule30LeftReset Rule30DrivenLeftComplexity
set_option maxHeartbeats 2000000

private theorem least {p : Nat} (M : Nat) (z : ¬EvPer (D M) p) :
    ∃ j, j≤M ∧ ¬EvPer (D j) p ∧ ∀ i, i<j → EvPer (D i) p := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases b : ∀ i, i<M → EvPer (D i) p
    · exact ⟨M,by omega,z,b⟩
    obtain ⟨i,b⟩ := Classical.not_forall.mp b
    have s : i<M := Nat.lt_of_not_ge (fun e => b (fun h => by omega))
    obtain ⟨j,f⟩ := ih i s (fun u => b (fun _ => u))
    exact ⟨j,by obtain ⟨_,_⟩ := f;omega,f.2⟩

private theorem common {p : Nat} (j : Nat) (a : ∀ i, i<j → EvPer (D i) p) :
    ∃ U, ∀ i, i<j → ∀ t, U≤t → D i (t+p)=D i t := by
  induction j with
  | zero => exact ⟨0,by intros;omega⟩
  | succ j ih =>
    obtain ⟨S,z⟩ := a j (by omega)
    obtain ⟨T,k⟩ := ih (fun i b => a i (by omega))
    refine ⟨S+T,fun i u t h => ?_⟩
    by_cases w : i=j
    · subst i; exact z t (by omega)
    · exact k _ (by omega) _ (by omega)

theorem edge {p m : Nat} (hp : 0<p) (b : 2^m ∣ p) :
    ∃ j U, m<j ∧ j≤2^(2*p) ∧ (∀ i, i<j → ∀ t, U≤t → D i (t+p)=D i t) ∧
      ∀ t, U≤t → D j (t+p)= !D j t := by
  obtain ⟨M,g,z⟩ := Rule30LeftUnbounded.D_period_unbounded p hp
  obtain ⟨j,c,n,v⟩ := least M z
  have big : m<j := by
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨a,q⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) b
    obtain ⟨t,k⟩ := D_periodic j
    exact n ⟨t,by rw [q,Nat.mul_comm];exact periodic_mul k a⟩
  obtain ⟨U,w⟩ := common j v
  refine ⟨j,U,big,by omega,w,?_⟩
  have hh : 2≤j := by
    by_cases e : j=1
    · exact False.elim (n (e ▸ D_one_evper p))
    omega
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  intro t l
  have e : D (i+2) (t+p)≠D (i+2) t := by
    intro f
    apply n
    refine ⟨t,fun u h => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, u=t+k := ⟨u-t,by omega⟩
    induction k with
    | zero => exact f
    | succ k ih =>
      rw [show t+(k+1)+p=t+k+p+1 by omega,←Nat.add_assoc t k 1,
        D_step,D_step i (t+k),w i (by omega) (t+k) (by omega),
        w (i+1) (by omega) (t+k) (by omega),ih (by omega)]
  exact (show ∀ x y : Bool, x≠y → x= !y by decide) _ _ e

theorem history {f : Nat → Bool} {Q p n : Nat} (pos : 0<Q)
    (dvd : ∀ a, 0<a → a≤2^n → a*Q ∣ p)
    (A : Nat) (anti : ∀ t, A≤t → f (t+p)= !f t) :
    ∃ u v, A≤u ∧ u<v ∧ u%Q=v%Q ∧
      (∀ k, k<n → f (u+k)=f (v+k)) ∧ f (u+n)≠f (v+n) := by
  let start := fun i => A+i*Q
  obtain ⟨i,j,lt,b,e⟩ := Rule30Jen.pigeonhole n (fun i => seg f (start i) n)
    (fun i => seg_length _ _ _)
  let x := start i
  let y := start j
  have g : x<y := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) _
  have l : A≤x := Nat.le_add_right _ _
  have t : x%Q=y%Q := by unfold x y start;rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
  have eq := (seg_eq_iff _ _ _ _ _).mp e
  apply Classical.byContradiction
  intro no
  have agree (k : Nat) : f (x+k)=f (y+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases small : k<n
      · exact eq _ small
      apply Classical.byContradiction
      intro bad
      refine no ⟨x+(k-n),y+(k-n),by omega,by omega,?_,?_,?_⟩
      · rw [Nat.add_mod,Nat.add_mod y,t]
      · intro a s
        rw [Nat.add_assoc x (k-n) a,Nat.add_assoc y (k-n) a]
        exact ih (k-n+a) (by omega)
      · rwa [show x+(k-n)+n=x+k by omega,show y+(k-n)+n=y+k by omega]
  have q : ∀ a, x≤a → f (a+(j-i)*Q)=f a := by
    intro a z
    have ex : x+(j-i)*Q=y := by unfold x y start;rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le (by omega : i≤j)]
    have m := agree (a-x)
    symm;rwa [show x+(a-x)=a by omega,show y+(a-x)=a+(j-i)*Q by omega] at m
  obtain ⟨k,d⟩ := dvd (j-i) (by omega) (by omega)
  have u : f (x+p)=f x := by rw [d,Nat.mul_comm];exact periodic_mul q k x (by omega)
  rw [anti x l] at u
  cases w : f x <;> rw [w] at u <;> contradiction

def bit (j t : Nat) : Int := if D j t then 1 else 0

/-- Mixed difference using four translates of one and the same singleton diagram. -/
def mix (j u v p d k : Nat) :=
    bit (j+d) (u+k) - bit (j+d) (u+p+k) - (bit (j+d) (v+k) - bit (j+d) (v+p+k))

theorem isolate (B A m n Q : Nat) (hq : 0<Q) :
    ∃ j u v p, B<j ∧ A+j+m+n≤u ∧ u<v ∧ 0<p ∧ Q ∣ p ∧ u%Q=v%Q ∧
    (∀ d, d<m → ∀ k, mix j u v p d k=0) ∧
    (∀ k, k<n → mix j u v p m k=0) ∧
    (mix j u v p m n=2 ∨ mix j u v p m n= -2) := by
  let p := Factor.fac (2^(B+m)+2^n)*Q
  have pos : 0<p := Nat.mul_pos (Factor.positive _) hq
  have div : 2^(B+m) ∣ p := Nat.dvd_trans
    (Factor.divisible (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)) (Nat.dvd_mul_right _ Q)
  have scale : ∀ a, 0<a → a≤2^n → a*Q ∣ p := by
    intro a h e
    exact Nat.mul_dvd_mul_right (Factor.divisible h (by omega : a≤2^(B+m)+2^n)) _
  obtain ⟨s,U,far,_,period,anti⟩ := edge pos div
  obtain ⟨u,v,l,g,t,e,a⟩ := history (f:=D s) hq scale (U+A+s+n)
    (fun t b => anti _ (by omega))
  let j := s-m
  have eq : j+m=s := by unfold j;omega
  have mixed (d k : Nat) : mix j u v p d k=
      bit (j+d) (u+k)-bit (j+d) (u+k+p) - (bit (j+d) (v+k)-bit (j+d) (v+k+p)) := by
    unfold mix
    rw [show u+p+k=u+k+p by omega,show v+p+k=v+k+p by omega]
  refine ⟨j,u,v,p,by omega,by omega,g,pos,Nat.dvd_mul_left _ _,t,?_,?_,?_⟩
  · intro d b k
    rw [mixed]
    unfold bit
    rw [period (j+d) (by omega) (u+k) (by omega),period (j+d) (by omega) (v+k) (by omega)]
    omega
  · intro k b
    rw [mixed,eq]
    unfold bit
    rw [anti (u+k) (by omega),anti (v+k) (by omega),e k b]
    omega
  · rw [mixed,eq]
    unfold bit
    rw [anti (u+n) (by omega),anti (v+n) (by omega)]
    cases x : D s (u+n) <;> cases y : D s (v+n) <;>
      first | exact False.elim (a (x.trans y.symm)) | decide

end Ruliology.CellularAutomata.Rule30Orbit.Corner

namespace Ruliology.CellularAutomata.Rule30Orbit.Rigid
open Rule30Jen Rule30Diagonals Corner
set_option maxHeartbeats 2200000

/-- A finite signed sum of singleton entries from a translated patch. -/
abbrev Entry := Nat × Nat × Int
def val : List Entry → Nat → Nat → Int
  | [], _, _ => 0
  | (d,k,w)::l, j,t => w*bit (j+d) (t+k) + val l j t

def Before (m n : Nat) (x : Entry) := x.1<m ∨ (x.1=m ∧ x.2.1<n)

private theorem erase {j u v p m n : Nat}
    (e : ∀ d, d<m → ∀ k, mix j u v p d k=0)
    (f : ∀ k, k<n → mix j u v p m k=0)
    {l : List Entry} (good : ∀ x ∈ l, Before m n x) :
    val l j u-val l j (u+p)=val l j v-val l j (v+p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨d,k,w⟩ := x
    have h := good (d,k,w) (by simp)
    have t := ih (fun x a => good _ (by simp [a]))
    have q : mix j u v p d k=0 := by
      rcases h with a|⟨a,b⟩
      · exact e d a k
      · change d=m at a
        subst d
        exact f k b
    unfold mix at q
    have z := congrArg (fun x : Int => w*x) (Int.sub_eq_zero.mp q)
    simp only [Int.mul_sub] at z
    rw [val,val,val,val]
    omega

/-- Given any minimum age and minimum depth j from the left edge,
some deeper pair of later Q-congruent samples differ.
The shape may be any finite nonempty mask with nonzero last coefficient. -/
theorem failure {m n Q : Nat} {w : Int} (nonzero : w≠0)
    {l : List Entry} (good : ∀ x ∈ l, Before m n x)
    (hq : 0<Q) (B A : Nat) :
    ∃ j t p, B<j ∧ A+j+m+n≤t ∧ 0<p ∧ Q ∣ p ∧
      val ((m,n,w)::l) j t≠val ((m,n,w)::l) j (t+p) := by
  obtain ⟨j,u,v,p,g,h,r,q,z,_,e,f,a⟩ := isolate B A m n Q hq
  have b := erase e f good
  apply Classical.byContradiction
  intro no
  have eq (s : Nat) (k : u≤s) :
      val ((m,n,w)::l) j s=val ((m,n,w)::l) j (s+p) := by
    exact Classical.byContradiction (fun d => no ⟨j,s,p,g,by omega,q,z,d⟩)
  have x := eq u (by omega)
  have y := eq v (by omega)
  rw [val,val] at x y
  unfold mix at a
  rcases a with a|a <;> have χ := congrArg (fun e : Int => w*e) a <;>
    simp only [Int.mul_sub, Int.mul_neg] at χ <;> omega

end Ruliology.CellularAutomata.Rule30Orbit.Rigid
