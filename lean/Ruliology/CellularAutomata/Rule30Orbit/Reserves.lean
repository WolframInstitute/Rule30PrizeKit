module

public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Bands
public import Ruliology.CellularAutomata.Rule30Orbit.Extension
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30 orbit comparisons — Reserves

Track the space available when trimming an overlap or reversing a seam.
Derive criteria in terms of alignment, signed returns and predecessors.
-/

@[expose] public section

/-!
Under eventual periodicity and the explicit Unpinned assumption, build
a binary tree of *actual* late visits. The h-step image of each child
matches its parent's strict eastern prefix. Siblings disagree in every
window of length 2h in the indicated range. Different edges can use
different returns to the same parent word.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.PreimageTree
open Rule30Jen Rule30Prize EastCode WestTree LocalEvent Grow Basin Coupling ForkSuffix
set_option maxHeartbeats 3000000

/-- The binary tree uses heap indexing, with the root at 1. -/
def Pair (h K x a b : Nat) : Prop :=
  East x (a+h) (K+h) ∧ East x (b+h) (K+h) ∧
  ¬ Same (a+h) (b+h) ∧ ∀ k, k≤K → ¬ Outer a b k (2*h)

private theorem late {h K A : Nat} {S : Nat → Prop} (r : Often S) :
    ∃ a, A≤a ∧ S (a+h) ∧ Rec a K := by
  have o : Often (fun t => A≤t ∧ S (t+h)) := by
    intro B
    obtain ⟨u,v,w⟩ := r (A+B+h)
    exact ⟨u-h,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : h≤u)]⟩
  obtain ⟨x,⟨l,s⟩,z⟩ := refine_box o K
  exact ⟨x,l,s,fun N => by
    obtain ⟨t,m,_,e,_⟩ := z N
    exact ⟨t,m,e⟩⟩

private theorem extend {T h x K : Nat} (p : 0<h) (q : Regular h T)
    (f : Unpinned) (r : Rec x (K+h)) (A : Nat) :
    ∃ a b, A≤a ∧ a<b ∧ Rec a (K+h) ∧ Rec b (K+h) ∧ Pair h K x a b := by
  obtain ⟨a,la,ea,ra⟩ := late (h:=h) (K:=K+h) (A:=T+A) (S:=fun t => East x t (K+h)) r
  have bad : Often (fun t => East x t (K+h) ∧ ¬ Same (a+h) t) := by
    intro N
    obtain ⟨u,v,l,m,e,g,z⟩ := f x _ r N
    by_cases s : Same (a+h) u
    · exact ⟨v,m,g,fun j => z (fun i => (s i).symm.trans (j i))⟩
    exact ⟨u,l,e,s⟩
  obtain ⟨b,lb,⟨eb,ne⟩,rb⟩ := late (h:=h) (K:=K+h) (A:=a+1) bad
  refine ⟨a,b,by omega,by omega,ra,rb,ea,eb,ne,?_⟩
  intro k lk e
  have w := (inject (h:=h) e (fun i l =>
    (ea i (by omega)).symm.trans (eb i (by omega)))).2
  have phase (u : Nat) (l : T≤u) (i : Nat) :
      center (u+h+i)=center (u+i%h) := by
    apply aligned q (x:=u+h+i) (y:=u+i%h) (r:=(u+i)%h) (by omega) (by omega) _ _ 0
    · rw [show u+h+i=u+i+h by omega,Nat.add_mod_right]
    · exact Nat.add_mod_mod _ _ _
  exact ne (fun i => (phase a (by omega) i).trans
    ((w _ (Nat.mod_lt i p)).trans (phase b (by omega) i).symm))

def Film (h K N : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, 0<i → i<2*N → Rec (f i) (K+h)) ∧
  (∀ i, 0<i → i+1<2*N → f i<f (i+1)) ∧
  (∀ i, 0<i → i<N → Pair h K (f i) (f (2*i)) (f (2*i+1)))

/-- Every recurring root word has arbitrarily large complete finite trees
of inverse returns. All starting ages increase strictly in heap order. -/
theorem returns {T h K x : Nat} (p : 0<h) (q : Regular h T)
    (u : Unpinned) (r : Rec x (K+h)) (N : Nat) (pn : 0<N) :
    ∃ f, f 1=x ∧ Film h K N f := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n; exact ⟨fun _ => x,rfl,fun _ _ _ => r,by intros;omega,by intros;omega⟩
    obtain ⟨f,a,v,l,g⟩ := ih (by omega)
    obtain ⟨b,c,lb,lc,rb,rc,s⟩ := extend p q u (v n (by omega) (by omega)) (f (2*n-1)+1)
    let d := fun i => if i<2*n then f i else if i=2*n then b else c
    have old (i : Nat) (w : i<2*n) : d i=f i := ite_eq_left w
    have mid : d (2*n)=b := by simp [d]
    have top : d (2*n+1)=c := by simp [d];omega
    refine ⟨d,(old 1 (by omega)).trans a,?_,?_,?_⟩
    · intro i pi hi
      rcases (show i<2*n ∨ i=2*n ∨ i=2*n+1 by omega) with o|e|e
      · rw [old _ o]; exact v _ pi o
      · rw [e,mid]; exact rb
      rw [e,top]; exact rc
    · intro i pi hi
      rcases (show i+1<2*n ∨ i=2*n-1 ∨ i=2*n by omega) with o|e|e
      · rw [old _ (by omega),old _ o]; exact l _ pi o
      · rw [e,show 2*n-1+1=2*n by omega,old _ (by omega),mid];exact lb
      rw [e,mid,top];exact lc
    intro i pi hi
    by_cases e : i=n
    · rw [e,old _ (by omega),mid,top];exact s
    rw [old _ (by omega),old _ (by omega),old _ (by omega)]
    exact g i pi (by omega)

private def encode (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * encode u n + (u n).toNat

private theorem below (u : Nat → Bool) (n : Nat) : encode u n<2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.pow_succ]
    cases u n <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem recover {u v : Nat → Bool} {n : Nat} (e : encode u n=encode v n) :
    ∀ i, i<n → u i=v i := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    rw [encode,encode] at e
    have q : encode u n=encode v n ∧ u n=v n := by
      cases a : u n <;> cases b : v n <;>
        simp only [a,b,Bool.toNat_false,Bool.toNat_true] at e <;>
        constructor <;> first | rfl | omega
    intro i hi
    by_cases z : i=n
    · rw [z,q.2]
    exact ih q.1 i (by omega)

def cap (h N : Nat) := 2^((2*h)*(2*N-1))

def Dup (f : Nat → Nat) (h N a b : Nat) :=
  ∀ i, 0<i → i<2*N → ∀ j, j<2*h →
    actual (f i) (a+j+1) = actual (f i) (b+j+1)

private theorem duplicate (f : Nat → Nat) (h N : Nat) (p : 0<h) :
    ∃ a b, a<b ∧ b≤cap h N ∧ Dup f h N a b := by
  let bits := fun k z : Nat => actual (f (z/(2*h)+1)) (k+z%(2*h)+1)
  let code := fun k => encode (bits k) ((2*h)*(2*N-1))
  have hp : 0<2*h := by omega
  have coll : ∃ a b, a<b ∧ b≤cap h N ∧ code a=code b := by
    apply Classical.byContradiction
    intro no
    have u := Rule30LeftUnbounded.pigeonhole (cap h N) (cap h N+1) code
      (fun i _ => below (bits i) _) (by
        intro i j li lj e
        rcases Nat.lt_trichotomy i j with a|a|a
        · exact False.elim (no ⟨i,j,a,by omega,e⟩)
        · exact a
        exact False.elim (no ⟨j,i,a,by omega,e.symm⟩))
    omega
  obtain ⟨a,b,lt,l,e⟩ := coll
  refine ⟨a,b,lt,l,?_⟩
  intro i pi hi j hj
  have v := Nat.mul_le_mul_left (2*h) (show i-1+1≤2*N-1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at v
  have r := recover (u:=bits a) (v:=bits b) (n:=(2*h)*(2*N-1)) e
    (2*h*(i-1)+j) (by omega)
  unfold bits at r
  rwa [Nat.mul_add_div hp,Nat.mul_add_mod,Nat.div_eq_of_lt hj,
       Nat.mod_eq_of_lt hj,Nat.add_zero,Nat.sub_add_cancel pi] at r

/-- Periodic row sampled from the block [a+1,a+P] of an actual age x.
Index 0 on the periodized row represents site a+1. -/
def cyclic (x a P : Nat) (j : Nat) := actual x (a+j%P+1)

private theorem wraps {f : Nat → Nat} {h N a P : Nat} (p : 0<P)
    (d : Dup f h N a (a+P)) {i : Nat} (pi : 0<i) (hi : i<2*N)
    (j : Nat) (l : j<P+2*h) : cyclic (f i) a P j=actual (f i) (a+j+1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases z : j<P
    · unfold cyclic;rw [Nat.mod_eq_of_lt z]
    have eq : cyclic (f i) a P j=cyclic (f i) a P (j-P) := by
      unfold cyclic
      rw [show j%P=(j-P)%P by
        exact (congrArg (fun z => z%P) (show j=j-P+P by omega)).trans (Nat.add_mod_right _ _)]
    rw [eq,ih (j-P) (by omega) (by omega),d i pi hi (j-P) (by omega),
        show a+P+(j-P)+1=a+j+1 by omega]

/-- Ordinary Rule 30 after t ticks, read at spatial site j+t to
avoid negative indices. The parent equations include this same shift. -/
def tick (u : Nat → Bool) : Nat → Nat → Bool
  | 0, j => u j
  | t+1, j => rule (tick u t j) (tick u t (j+1)) (tick u t (j+2))

private theorem cone {f : Nat → Nat} {h N a P : Nat} (p : 0<P)
    (d : Dup f h N a (a+P)) {i : Nat} (pi : 0<i) (hi : i<2*N)
    (t j : Nat) (l : j+2*t<P+2*h) :
    tick (cyclic (f i) a P) t j = actual (f i+t) (a+j+t+1) := by
  induction t generalizing j with
  | zero => exact wraps p d pi hi j l
  | succ t ih =>
    rw [tick,Nat.add_succ (f i),actual_law,ih j (by omega),ih (j+1) (by omega),
      ih (j+2) (by omega),show a+(j+1)+t+1=a+j+(t+1)+1 by omega,
      show a+(j+2)+t+1=a+j+(t+1)+2 by omega,show a+j+t+1=a+j+(t+1) by omega]

private theorem reduce (x a P t j : Nat) :
    tick (cyclic x a P) t (j%P)=tick (cyclic x a P) t j := by
  induction t generalizing j with
  | zero => simp only [tick,cyclic,Nat.mod_mod]
  | succ t ih =>
    have e (k : Nat) : tick (cyclic x a P) t (j%P+k)=tick (cyclic x a P) t (j+k) := by
      rw [←ih (j%P+k),Nat.mod_add_mod,ih (j+k)]
    rw [tick,tick,ih j,e 1,e 2]

def Link (h : Nat) (u v : Nat → Bool) := ∀ j, tick u h j=v (j+h)

private theorem edge {f : Nat → Nat} {h N a P K : Nat} (p : 0<P)
    (lim : a+P≤K) (d : Dup f h N a (a+P)) {i m : Nat}
    (pi : 0<i) (hi : i<2*N) (pm : 0<m) (hm : m<2*N)
    (e : East (f i) (f m+h) (K+h)) :
    Link h (cyclic (f m) a P) (cyclic (f i) a P) := by
  intro j
  have small := Nat.mod_lt j p
  have eq : cyclic (f i) a P (j+h)=cyclic (f i) a P (j%P+h) := by
    unfold cyclic;rw [Nat.mod_add_mod]
  rw [eq,←reduce (f m) a P h j,cone p d pm hm h (j%P) (by omega),
    wraps p d pi hi (j%P+h) (by omega),←Nat.add_assoc]
  exact (e (a+j%P+h) (by omega)).symm

def Tree (h N P : Nat) (g : Nat → Nat → Bool) : Prop :=
  (∀ i k, g i (k+P)=g i k) ∧
  ∀ i, 0<i → i<N → Link h (g (2*i)) (g i) ∧ Link h (g (2*i+1)) (g i) ∧
    ∀ k, ¬ ∀ j, j<2*h → g (2*i) (k+j)=g (2*i+1) (k+j)

/-- A bounded spatial period suffices simultaneously on all levels.
Choosing N=2^d gives a complete binary tree of height d.
Siblings differ inside *every* spatial interval of length 2h. -/
theorem periodize {h N : Nat} (p : 0<h) {f : Nat → Nat}
    (r : Film h (cap h N) N f) :
    ∃ a P, 0<P ∧ a+P≤cap h N ∧ Tree h N P (fun i => cyclic (f i) a P) := by
  obtain ⟨a,b,l,bnd,m⟩ := duplicate f h N p
  let P := b-a
  have pos : 0<P := by unfold P;omega
  have ub : a+P≤cap h N := by unfold P;omega
  have u : Dup f h N a (a+P) := by rwa [show a+P=b by unfold P;omega]
  refine ⟨a,P,pos,ub,fun i k => ?_,?_⟩
  · simp only [cyclic,Nat.add_mod_right]
  intro i pi hi
  obtain ⟨e,g,_,w⟩ := r.2.2 i pi hi
  refine ⟨edge pos ub u pi (by omega) (by omega) (by omega) e,
    edge pos ub u pi (by omega) (by omega) (by omega) g,?_⟩
  intro k bad
  have small := Nat.mod_lt k pos
  apply w (a+k%P) (by omega)
  intro z lz hz
  let j := z-(a+k%P)
  have lj : j<2*h := by unfold j;omega
  have q := bad j lj
  have eq (t : Nat) : cyclic t a P (k+j)=cyclic t a P (k%P+j) := by
    unfold cyclic;rw [Nat.mod_add_mod]
  change cyclic (f (2*i)) a P (k+j)=cyclic (f (2*i+1)) a P (k+j) at q
  rwa [eq,eq,wraps pos u (by omega : 0<2*i) (by omega) _ (by omega),
    wraps pos u (by omega : 0<2*i+1) (by omega) _ (by omega),
    show a+(k%P+j)=z by unfold j;omega] at q

/-- All widths and heights are chosen after h. The common spatial
period P may depend on h and the tree size. -/
theorem required {T h : Nat} (p : 0<h) (q : Regular h T)
    (u : Unpinned) (N A : Nat) (n : 0<N) :
    ∃ (f : Nat → Nat) (a P : Nat), A≤f 1 ∧ Film h (cap h N) N f ∧
      0<P ∧ a+P≤cap h N ∧ Tree h N P (fun i => cyclic (f i) a P) := by
  obtain ⟨x,l,_,r⟩ := late (h:=0) (A:=A) (S:=fun _ => True) (K:=cap h N+h)
    (fun B => ⟨B,by omega,trivial⟩)
  obtain ⟨f,w,v⟩ := returns p q u r N n
  obtain ⟨a,P,s,m,t⟩ := periodize p v
  exact ⟨f,a,P,by rw [w];exact l,v,s,m,t⟩

/-- A uniform bound on the *height* of full binary inverse trees at
one step size h forces an all-future pin under a hypothetical h-tail.
There is no need to bound the number of individual ancestors. -/
theorem pin {T h N : Nat} (p : 0<h) (q : Regular h T) (n : 0<N)
    (absent : ∀ P, 0<P → P≤cap h N → ∀ g, ¬Tree h N P g) :
    ∃ x k A, Rec x k ∧ ∀ a b, A≤a → A≤b → East x a k → East x b k → Same a b := by
  apply Classical.byContradiction
  intro no
  have u : Unpinned := by
    intro x k r L
    apply Classical.byContradiction
    intro z
    exact no ⟨x,k,L,r,fun a b l m d e => Classical.byContradiction
      (fun v => z ⟨a,b,l,m,d,e,v⟩)⟩
  obtain ⟨f,a,P,_,_,v,l,t⟩ := required p q u N 0 n
  exact absent P v (by omega) _ t

end Ruliology.CellularAutomata.Rule30Orbit.PreimageTree

namespace Ruliology.CellularAutomata.Rule30Orbit.PriorFour
open Rule30Jen Rule30Prize EastCode WestTree LocalEvent Grow Basin Coupling ForkSuffix
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 5000

def viable (b c d : Bool) := (!b || c) && (!c || b || d)
def stage1 (t : Nat) := viable (actual t 2) (actual t 3) (actual t 4)=true
def stage2 (t : Nat) := actual t 2=false ∧ actual t 3=false

private theorem table : ∀ a b c d e f g h i j : Bool,
    rule false a b=rule true f g → rule a b c=rule f g h →
    rule b c d=rule g h i → rule c d e=rule h i j →
    viable (rule a b c) (rule b c d) (rule c d e)=true ∧
    (viable b c d=true → viable g h i=true →
     rule a b c=false ∧ rule b c d=false) ∧
    (b=false → c=false → g=false → h=false →
     rule a b c=false → False) := by decide

private theorem test {x a b : Nat} (ha : center a=false) (hb : center b=true)
    (p : East x (a+1) 4) (q : East x (b+1) 4) :
    stage1 x ∧ (stage1 a → stage1 b → stage2 x) ∧
    (stage2 a → stage2 b → ¬stage2 x) := by
  have ea (j : Nat) (l : j<4) : actual x (j+1)=
      rule (actual a j) (actual a (j+1)) (actual a (j+2)) :=
    (p j l).trans (actual_law a j)
  have eq (j : Nat) (l : j<4) : rule (actual a j) (actual a (j+1)) (actual a (j+2))=
      rule (actual b j) (actual b (j+1)) (actual b (j+2)) :=
    (ea j l).symm.trans ((q j l).trans (actual_law b j))
  have z := eq 0 (by decide)
  rw [show actual a 0=false from ha,show actual b 0=true from hb] at z
  obtain ⟨v,w,m⟩ := table _ _ _ _ _ _ _ _ _ _ z (eq 1 (by decide))
    (eq 2 (by decide)) (eq 3 (by decide))
  unfold stage1 stage2
  rw [ea 1 (by decide),ea 2 (by decide),ea 3 (by decide)]
  exact ⟨v,w,fun l r e => m l.1 l.2 r.1 r.2 e.1⟩

/-- With no assumption on the behavior of the center, some recurrent
4-site strict eastern word determines the immediately preceding center
at all sufficiently late occurrences. -/
theorem previous :
    ∃ x A, Rec x 4 ∧ ∀ a b, A≤a → A≤b →
      East x (a+1) 4 → East x (b+1) 4 → center a=center b := by
  apply Classical.byContradiction
  intro no
  have parent (x : Nat) (r : Rec x 4) (v : Bool) :
      ∃ a, Rec a 4 ∧ center a=v ∧ East x (a+1) 4 := by
    have o : Often (fun a => center a=v ∧ East x (a+1) 4) := by
      intro A
      apply Classical.byContradiction
      intro none
      have ne (a : Nat) (l : A≤a) (w : East x (a+1) 4) : center a≠v :=
        fun z => none ⟨a,l,z,w⟩
      exact no ⟨x,A,r,fun a b l m p q =>
        (show ∀ a b v : Bool, a≠v → b≠v → a=b by decide) _ _ _ (ne _ l p) (ne _ m q)⟩
    obtain ⟨a,⟨c,d⟩,u⟩ := refine_box o 4
    exact ⟨a,fun N => by obtain ⟨i,l,_,e,_⟩ := u N; exact ⟨i,l,e⟩,c,d⟩
  have one (x : Nat) (r : Rec x 4) : stage1 x := by
    obtain ⟨_,_,a,p⟩ := parent x r false
    obtain ⟨_,_,b,q⟩ := parent x r true
    exact (test a b p q).1
  have two (x : Nat) (r : Rec x 4) : stage2 x := by
    obtain ⟨_,s,a,p⟩ := parent x r false
    obtain ⟨_,t,b,q⟩ := parent x r true
    exact (test a b p q).2.1 (one _ s) (one _ t)
  obtain ⟨x,_,u⟩ := refine_box (S:=fun _ => True) (fun N => ⟨N,by omega,trivial⟩) 4
  have r : Rec x 4 := fun N => by obtain ⟨i,l,_,e,_⟩ := u N;exact ⟨i,l,e⟩
  obtain ⟨_,s,a,p⟩ := parent x r false
  obtain ⟨_,t,b,q⟩ := parent x r true
  exact (test a b p q).2.2 (two _ s) (two _ t) (two x r)

end Ruliology.CellularAutomata.Rule30Orbit.PriorFour

namespace Ruliology.CellularAutomata.Rule30Orbit.Seam
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight
set_option maxHeartbeats 2000000

/-- The moving interval at age x+s, including the rightmost even site. -/
def Stripe (x s k : Nat) := ∀ i, s ≤ i → i ≤ 4*s+2*k → actual (x+s) i = alt i

/-- The unique local obstruction to gaining a pair on retreat. -/
def scar (t j : Nat) : Bool :=
  actual t (j+1) && !actual t (j+2) && !actual t (j+3) &&
    !actual t (j+4) && actual t (j+5)

def toll (x s k : Nat) := if scar (x+s) (4*s+2*k) then k else k+1

/-- Start the backwards scan with k extra pairs at step n. -/
def sumBack (x : Nat) : Nat → Nat → Nat
  | 0, k => k
  | s+1, k => sumBack x s (toll x s k)

theorem local_rule {t j : Nat}
    (a : actual (t+1) (j+1) = false) (b : actual (t+1) (j+2) = true)
    (c : actual (t+1) (j+3) = false) (d : actual (t+1) (j+4) = true) :
    actual t j = true ∧ (scar t j = false ↔
      actual t (j+1) = false ∧ actual t (j+2) = true) := by
  rw [actual_law] at a
  rw [actual_law t (j+1)] at b
  rw [actual_law t (j+2)] at c
  rw [actual_law t (j+3)] at d
  exact (by decide : ∀ u a b c d e : Bool,
    rule u a b = false → rule a b c = true → rule b c d = false → rule c d e = true →
    u=true ∧ ((a && !b && !c && !d && e)=false ↔ a=false ∧ b=true)) _ _ _ _ _ _ a b c d

theorem retreat_one {x s k : Nat} (a : Stripe x (s+1) k) :
    Stripe x s (toll x s k) := by
  let j := 4*s+2*k
  have ev : alt j = true := decide_eq_true (by unfold j;omega)
  have rhs (i : Nat) (l : 1≤i) (h : i≤4) : actual (x+s+1) (j+i) = alt (j+i) :=
    a _ (by unfold j;omega) (by unfold j;omega)
  have z := local_rule (t:=x+s) (j:=j)
    ((rhs 1 (by decide) (by decide)).trans (by rw [Tight.next,ev];rfl))
    ((rhs 2 (by decide) (by decide)).trans (by rw [Tight.next (j+1),Tight.next,ev];rfl))
    ((rhs 3 (by decide) (by decide)).trans (by rw [Tight.next (j+2),Tight.next (j+1),Tight.next,ev];rfl))
    ((rhs 4 (by decide) (by decide)).trans (by rw [Tight.next (j+3),Tight.next (j+2),Tight.next (j+1),Tight.next,ev];rfl))
  have walk (d : Nat) : ∀ i, s≤i → i+d=j → actual (x+s) i = alt i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i l h
      by_cases he : i=j
      · rw [he,z.1,ev]
      have u := a (i+1) (by omega) (by unfold j at *; omega)
      rw [←Nat.add_assoc x s 1,actual_law,Tight.next,ih (d-1) (by omega) (i+1) (by omega) (by omega),Tight.next] at u
      by_cases p : i+1=j
      · rw [←p,Tight.next] at ev
        exact (by decide : ∀ a b c : Bool, (!b)=true → rule a (!b) c=(!b) → a=b) _ _ _ ev u
      rw [ih (d-2) (by omega) (i+2) (by omega) (by omega),Tight.next (i+1),Tight.next] at u
      exact (by decide : ∀ a b : Bool, rule a (!b) (!(!b))=(!b) → a=b) _ _ u
  intro i l h
  by_cases g : i≤j
  · exact walk (j-i) i l (by omega)
  unfold toll at h
  change i ≤ 4*s+2*(if scar (x+s) j then k else k+1) at h
  cases v : scar (x+s) j with
  | true => rw [v] at h; simp only [ite_true] at h;unfold j at *;omega
  | false =>
    have p := z.2.mp v
    rw [v] at h
    simp only [Bool.false_eq_true,ite_false] at h
    rcases (show i=j+1 ∨ i=j+2 by unfold j at *;omega) with u|u
    · rw [u,p.1,Tight.next,ev];rfl
    rw [u,p.2,Tight.next (j+1),Tight.next,ev];rfl

theorem recover {x n k : Nat} (a : Stripe x n k) :
    Stripe x 0 (sumBack x n k) := by
  induction n generalizing k with
  | zero => exact a
  | succ s ih => exact ih (retreat_one a)

theorem start {x n : Nat} (a : Ladder (x+n+1) (4*(n+1)-1) (n+1)) : Stripe x n 0 := by
  have y := Tight.retreat (Nat.le_refl (n+1)) (exact_shape.mp a)
  exact fun i l g => y _ (by omega) (by omega)

theorem savings {x n : Nat} (a : Ladder (x+n+1) (4*(n+1)-1) (n+1)) :
    Band x 0 (sumBack x n 0 / 2) := by
  have v := recover (start a)
  exact fun i l h => v i l (by omega)

theorem ceiling_at {T h x n : Nat} (p : 0<h) (q : Regular h T)
    (a : Ladder (x+n+1) (4*(n+1)-1) (n+1)) : sumBack x n 0 < 2*(T+h) := by
  have := ceiling p q (savings a)
  omega

theorem problem1_of_savings (g : ∀ k, ∃ x n,
    Ladder (x+n+1) (4*(n+1)-1) (n+1) ∧ k ≤ sumBack x n 0) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨x,n,a,b⟩ := g (2*(T+h))
  exact Nat.not_le_of_gt (ceiling_at p q a) b

def BlackRun (k : Nat) := ∃ t : Nat, ∀ i, i < k → center (t+i) = true

theorem run_of_band {m n t : Nat} (l : m≤n) (a : Band t m n) : BlackRun (n-m) := by
  obtain ⟨w,r⟩ := Tight.descent l a
  refine ⟨t-n,fun i hi => ?_⟩
  rw [show t-n+i=t-(n-i) by omega]
  exact r _ (by omega) (by omega) (by omega)

theorem run_of_savings {x n k : Nat}
    (a : Ladder (x+n+1) (4*(n+1)-1) (n+1)) (b : 2*k≤sumBack x n 0) :
    BlackRun k := by
  obtain ⟨t,u⟩ := run_of_band (Nat.zero_le _) (savings a)
  exact ⟨t,fun i h => u i (by omega)⟩

private theorem many {x n : Nat}
    (prefixes : ∀ s, s≤n → ∀ i, 0<i → i≤4*(n+1) → actual (x+s) i=alt i)
    (m k : Nat) (l : m+k≤n) : sumBack x m k = m+k := by
  induction m generalizing k with
  | zero => simp [sumBack]
  | succ m ih =>
    have w : actual (x+m) (4*m+2*k+1)=false := by
      rw [prefixes _ (by omega) _ (by omega) (by omega)]
      exact decide_eq_false (by omega)
    have no : scar (x+m) (4*m+2*k)=false := by simp [scar,w]
    rw [sumBack,show toll x m k=k+1 by simp [toll,no],ih _ (by omega)]
    omega

/-- The Kit's black shield forces an entire moving interval, hence the
maximum possible gain at every step of one shortest ladder. -/
theorem all_savings_of_run {n : Nat} (r : BlackRun (19*(n+1))) :
    ∃ x, Ladder (x+n+1) (4*(n+1)-1) (n+1) ∧ sumBack x n 0=n := by
  obtain ⟨t,b⟩ := r
  let x := t+9*(2*(n+1))
  have e (s : Nat) (l : s≤n+1) (i : Nat) (p : 0<i) (g : i≤4*(n+1)) :
      actual (x+s) i = alt i := by
    have q := Rule30BlackRuns.black_shield 0 (2*(n+1)) (t+s)
      (fun d h => by
        rw [Nat.add_assoc]
        exact b (s+d) (by omega)) ((i+1)/2) (by omega) (by omega)
    rw [show t+s+9*(2*(n+1))=x+s by unfold x;omega] at q
    unfold actual
    by_cases z : i%2=0
    · have f := q.2
      rw [show (0:Int)+2*↑((i+1)/2)=(i:Int) by omega] at f
      exact f.trans (decide_eq_true z).symm
    have f := q.1
    rw [show (0:Int)+2*↑((i+1)/2)-1=(i:Int) by omega] at f
    exact f.trans (decide_eq_false z).symm
  refine ⟨x,exact_shape.mpr ?_,many (fun s h => e s (by omega)) n 0 (by omega)⟩
  exact fun i h a => e (n+1) (by omega) i (by omega) (by omega)

theorem savings_iff_run : (∀ k, ∃ x n, Ladder (x+n+1) (4*(n+1)-1) (n+1) ∧
    k ≤ sumBack x n 0) ↔ ∀ k, BlackRun k := by
  constructor
  · intro f k
    obtain ⟨x,n,a,b⟩ := f (2*k)
    exact run_of_savings a b
  intro f k
  obtain ⟨x,a,b⟩ := all_savings_of_run (n:=k) (f _)
  exact ⟨x,k,a,Nat.le_of_eq b.symm⟩

theorem two_iff_run : (∀ k, ∃ m n t, m+k≤n ∧ n≤4*m ∧
    Ladder t (4*m-1) m ∧ Ladder t (4*n-1) n) ↔ ∀ k, BlackRun k := by
  constructor
  · intro f k
    obtain ⟨m,n,t,b,l,u,v⟩ := f k
    obtain ⟨q,z⟩ := run_of_band (m:=m) (n:=n) (by omega) (bridge (by omega) l v u (fun _ _ _ => rfl))
    exact ⟨q,fun i h => z i (by omega)⟩
  intro f k
  obtain ⟨x,n,a,b⟩ := savings_iff_run.mpr f (2*(2*k))
  have w := savings a
  exact ⟨k,2*k,x,by omega,by omega,exact_shape.mpr (fun i _ h => w i (by omega) (by omega)),
    exact_shape.mpr (fun i _ h => w i (by omega) (by omega))⟩

def Rail (x a k m : Nat) :=
  ∀ i, i<m → scar (x+(a+i)) (4*(a+i)+2*k)=true

theorem segment (x a m k : Nat) :
    ∃ d, k≤d ∧ sumBack x (a+m) k=sumBack x a d ∧ (d=k → Rail x a k m) := by
  induction m generalizing k with
  | zero =>
    refine ⟨k,by omega,rfl,fun _ i l => ?_⟩
    omega
  | succ m ih =>
    obtain ⟨d,l,e,r⟩ := ih (toll x (a+m) k)
    have b : k≤toll x (a+m) k := by unfold toll;split <;> omega
    refine ⟨d,by omega,?_,?_⟩
    · rw [←Nat.add_assoc a m 1,sumBack,e]
    intro eq
    have w := r (by omega)
    have ek : toll x (a+m) k=k := by omega
    rw [ek] at w
    intro i h
    by_cases z : i<m
    · exact w i z
    rw [show i=m by omega]
    unfold toll at ek
    split at ek
    · assumption
    omega

theorem force_rail {x n k d m : Nat} (l : m*d≤n)
    (b : sumBack x n k<k+d) :
    ∃ a j, a+m≤n ∧ k≤j ∧ j≤sumBack x n k ∧ Rail x a j m := by
  induction d generalizing n k with
  | zero =>
    obtain ⟨j,u,v,_⟩ := segment x 0 n k
    rw [Nat.zero_add,sumBack] at v
    omega
  | succ d ih =>
    rw [Nat.mul_succ] at l
    obtain ⟨j,u,v,r⟩ := segment x (n-m) m k
    rw [Nat.sub_add_cancel (by omega : m≤n)] at v
    by_cases z : j=k
    · obtain ⟨w,h,e,_⟩ := segment x 0 n k
      rw [Nat.zero_add,sumBack] at e
      exact ⟨n-m,k,by omega,by omega,by omega,r z⟩
    obtain ⟨a,q,v',i,w,t⟩ := ih (n:=n-m) (k:=j) (by omega) (by omega)
    exact ⟨a,q,by omega,by omega,by omega,t⟩

theorem rigid_under_period {T h x n m : Nat} (p : 0<h) (q : Regular h T)
    (a : Ladder (x+n+1) (4*(n+1)-1) (n+1)) (l : m*(2*(T+h))≤n) :
    ∃ s k, s+m≤n ∧ k<2*(T+h) ∧ Rail x s k m := by
  have b := ceiling_at p q a
  obtain ⟨s,k,v,_,u,r⟩ := force_rail (x:=x) (k:=0) l (by omega)
  exact ⟨s,k,v,by omega,r⟩

/-- A single minimum-width hit can suffice at each scale. Only its
anchored rectangle is tested for runs of the rigid five-letter word. -/
theorem problem1_of_broken_rails (g : ∀ d, 0<d → ∃ x n m, m*d≤n ∧
    Ladder (x+n+1) (4*(n+1)-1) (n+1) ∧
    ∀ s k, s+m≤n → k<d → ¬ Rail x s k m) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨x,n,m,l,a,b⟩ := g (2*(T+h)) (by omega)
  obtain ⟨s,k,u,v,r⟩ := rigid_under_period p q a l
  exact b s k u v r

/-- A shortest ladder at t+d brings a shorter shortest ladder back to t. -/
theorem ancestry {d t m : Nat}
    (a : Ladder (t+d) (4*(m+d)-1) (m+d)) : Ladder t (4*m-1) m := by
  induction d with
  | zero => exact a
  | succ d ih =>
    apply ih
    have u := Tight.retreat (t:=t+d) (n:=m+d) (Nat.le_refl _) (exact_shape.mp a)
    exact exact_shape.mpr (fun i l h => u _ (by omega) (by omega))

/-- Two hits of *one* height n at different ages, with lag d at most
three quarters of n, force d consecutive black center readings. -/
theorem run_of_returns {t n d : Nat}
    (a : Ladder t (4*n-1) n) (b : Ladder (t+d) (4*n-1) n)
    (h : 4*d≤3*n) : BlackRun d := by
  have w := ancestry (t:=t) (d:=d) (m:=n-d) (by rwa [Nat.sub_add_cancel (by omega : d≤n)])
  have v := run_of_band (m:=n-d) (n:=n) (by omega)
    (bridge (by omega) (by omega) a w (fun _ _ _ => rfl))
  rwa [show n-(n-d)=d by omega] at v

/-- A sufficiently wide alternating interval persists with a moving
inner boundary. We spend one unit of height for each tick. -/
theorem advance {t m n d : Nat} (a : Band t m n) :
    Band (t+d) (m+d) (n-d) := by
  induction d with
  | zero => exact a
  | succ d ih =>
    intro i l h
    cases i with
    | zero => omega
    | succ i =>
      rw [←Nat.add_assoc t d 1,actual_law,ih _ (by omega) (by omega),
        ih _ (by omega) (by omega),ih _ (by omega) (by omega),
        Tight.next (i+1),Tight.next]
      exact (by decide : ∀ x : Bool,rule x (!x) (!(!x))=(!x)) _

theorem returns_iff_run : (∀ k, ∃ t n d, k≤d ∧ 4*d≤3*n ∧
    Ladder t (4*n-1) n ∧ Ladder (t+d) (4*n-1) n) ↔ ∀ k, BlackRun k := by
  constructor
  · intro f k
    obtain ⟨t,n,d,l,h,a,b⟩ := f k
    obtain ⟨x,u⟩ := run_of_returns a b h
    exact ⟨x,fun i v => u i (by omega)⟩
  intro f k
  obtain ⟨x,m,a,b⟩ := savings_iff_run.mpr f (2*(3*k))
  have v := savings a
  have w := advance (d:=k) v
  exact ⟨x,2*k,k,by omega,by omega,
    exact_shape.mpr (fun i _ q => v _ (by omega) (by omega)),
    exact_shape.mpr (fun i _ q => w _ (by omega) (by omega))⟩

end Ruliology.CellularAutomata.Rule30Orbit.Seam

namespace Ruliology.CellularAutomata.Rule30Orbit.Slack
open Rule30Prize EastCode Stock Tight

/-- The taller test makes the one extra site unusable by the smaller test. -/
theorem trim {t m n : Nat} (a : m<n) (b : n≤4*m)
    (hi : Ladder t (4*n-1) n) (lo : Ladder t (4*m) m) :
    Ladder t (4*m-1) m := by
  have p := (exact_shape.mp hi) (4*m) b (by omega)
  have z : alt (4*m)=true := decide_eq_true (by omega)
  exact discard (p.trans z) lo

theorem bridge_one {t m n : Nat} (a : m<n) (b : n≤4*m)
    (hi : Ladder t (4*n-1) n) (lo : Ladder t (4*m) m) :
    Band t m n := bridge (by omega) b hi (trim a b hi lo) (by intros; rfl)

end Ruliology.CellularAutomata.Rule30Orbit.Slack

namespace Ruliology.CellularAutomata.Rule30Orbit.RailSeed
open Rule30Jen Rule30Realization Tight
set_option maxHeartbeats 4000000

abbrev Tape := Nat → Bool

/-- Right half as observed from a point moving right four sites per tick. -/
def Q (w : Tape) : Tape := fun i => rule (w (i+3)) (w (i+4)) (w (i+5))

/-- Two cylinders, 1000111100 or 1000111010, read from site +1 outward. -/
def P (w : Tape) := w 0=true ∧ w 1=false ∧ w 2=false ∧ w 3=false ∧ w 4=true ∧
  w 5=true ∧ w 6=true ∧ w 8=(!w 7) ∧ w 9=false

def Bound (w : Tape) (L : Nat) := ∀ i, L≤i → w i=false

def inv (w : Tape) (L i : Nat) : Bool :=
  if _ : i<L then rule (w i) (inv w L (i+1)) (inv w L (i+2)) else false
termination_by L-i

def lift (w : Tape) (L : Nat) (i : Nat) : Bool :=
  if i<3 then decide (i=0) else inv w L (i-3)

theorem lift_bound (w : Tape) (L : Nat) : Bound (lift w L) (L+3) := by
  intro i h
  rw [lift,ite_eq_right (by omega),inv,dite_eq_right (by omega)]

theorem inverse {w : Tape} {L : Nat} (a : Bound w L) : Q (lift w L)=w := by
  funext i
  have v (j : Nat) : lift w L (j+3)=inv w L j := by
    rw [lift,ite_eq_right (by omega),Nat.add_sub_cancel]
  unfold Q
  rw [v i,v (i+1),v (i+2)]
  by_cases h : i<L
  · rw [inv,dite_eq_left h]
    exact (by decide : ∀ a b c : Bool, rule (rule a b c) b c=a) _ _ _
  rw [inv,dite_eq_right h,inv,dite_eq_right (by omega),inv,dite_eq_right (by omega),a i (by omega)]
  rfl

private theorem core (a b c d e f g h i j k l : Bool)
    (p : rule a b c=true) (q : rule b c d=false) (r : rule c d e=false)
    (s : rule d e f=false) (t : rule e f g=true) (u : rule f g h=true)
    (v : rule g h i=true) (x : rule i j k=(!rule h i j)) (y : rule j k l=false) :
    a=false ∧ b=true ∧ c=true ∧ d=true ∧ f=(!e) ∧ g=false := by
  revert p q r s t u v x y
  revert a b c d e f g h i j k l
  decide

/-- The backward invariant works independently of the two farthest bits. -/
theorem closed {w : Tape} {L : Nat} (a : Bound w L) (p : P w) : P (lift w L) := by
  let u := lift w L
  have z : P (Q u) := by unfold u; rwa [inverse a]
  obtain ⟨r,s,t,v,w',x,y,b,c⟩ := z
  exact ⟨rfl,rfl,rfl,core (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) (u 10)
    (u 11) (u 12) (u 13) (u 14) r s t v w' x y b c⟩

def go (w : Tape) : Nat → Tape
  | 0 => w
  | n+1 => go (Q w) n

theorem arbitrarily_long (n : Nat) :
    ∃ w, Bound w (3*n+10) ∧ ∀ s, s≤n → P (go w s) := by
  induction n with
  | zero =>
    refine ⟨fun i => decide (i=0 ∨ 4≤i ∧ i≤7),fun i h => decide_eq_false (by omega),?_⟩
    intro s h
    rw [show s=0 by omega]
    unfold P;decide
  | succ n ih =>
    obtain ⟨w,a,b⟩ := ih
    refine ⟨lift w (3*n+10),?_,?_⟩
    · rw [show 3*(n+1)+10=3*n+10+3 by omega]
      exact lift_bound w _
    intro s h
    cases s with
    | zero => exact closed a (b 0 (by omega))
    | succ s =>
      rw [go,inverse a]
      exact b s (by omega)

theorem go_succ (w : Tape) (s : Nat) : go w (s+1) = Q (go w s) := by
  induction s generalizing w with
  | zero => rfl
  | succ s ih => exact ih (Q w)

def view (a : Int → Bool) (s : Nat) : Tape := fun i => evol a s (4*(s:Int)+1+i)

theorem view_eq (a : Int → Bool) (s : Nat) : view a s = go (view a 0) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [go_succ,←ih]
    funext i
    unfold view Q
    rw [evol]
    congr 2 <;> omega

private theorem law (a : Int → Bool) (s j : Nat) :
    evol a (s+1) (↑(j+1:Nat)) = rule (evol a s j) (evol a s (↑(j+1:Nat))) (evol a s (↑(j+2:Nat))) := by
  rw [evol,show (↑(j+1:Nat):Int)-1=(j:Int) by omega,show (↑(j+1:Nat):Int)+1=↑(j+2:Nat) by omega]

def Striped (a : Int → Bool) (s : Nat) := ∀ j : Nat, s≤j → j≤4*s → evol a s j=alt j

/-- The obstruction itself produces all alternating bands. -/
theorem forward {a : Int → Bool} {s : Nat} (u : Striped a s) (p : P (view a s)) :
    Striped a (s+1) := by
  intro i l h
  cases i with
  | zero => omega
  | succ j =>
    rw [law]
    by_cases b : j+2≤4*s
    · rw [u _ (by omega) (by omega),u _ (by omega) (by omega),u _ (by omega) (by omega),
          Tight.next (j+1),Tight.next]
      exact (by decide : ∀ x : Bool, rule x (!x) (!(!x))=(!x)) _
    by_cases c : j+1=4*s
    · rw [u _ (by omega) (by omega),u _ (by omega) (by omega)]
      have d : alt (j+1)=true := decide_eq_true (by omega)
      have e : alt j=false := decide_eq_false (by omega)
      rw [d,e];rfl
    obtain ⟨r,w,x,y,z,_⟩ := p
    have f (i : Nat) : view a s i=evol a s (↑(4*s+1+i:Nat)) := by
      unfold view
      congr 1
    rw [f] at r w x y z
    have d := u (4*s) (by omega) (by omega)
    rw [show alt (4*s)=true from decide_eq_true (by omega)] at d
    rcases (show j=4*s ∨ j=4*s+1 ∨ j=4*s+2 ∨ j=4*s+3 by omega) with e|e|e|e
    · rw [e,d,show alt (4*s+1)=false from decide_eq_false (by omega)]
      exact (by decide : ∀ a b : Bool,a=true → rule true a b=false) _ _ r
    · rw [e,show alt (4*s+1+1)=true from decide_eq_true (by omega)]
      exact (by decide : ∀ a b c : Bool,a=true → b=false → c=false → rule a b c=true) _ _ _ r w x
    · rw [e,show alt (4*s+2+1)=false from decide_eq_false (by omega)]
      exact (by decide : ∀ a b c : Bool,a=false → b=false → c=false → rule a b c=false) _ _ _ w x y
    rw [e,show alt (4*s+3+1)=true from decide_eq_true (by omega)]
    exact (by decide : ∀ a b c : Bool,a=false → b=false → c=true → rule a b c=true) _ _ _ x y z

private theorem cone {a b : Int → Bool} {n : Nat}
    (h : ∀ p : Int, -(n:Int) ≤ p → a p=b p) (s : Nat) (i : Int) (l : -(n:Int)+s≤i) :
    evol a s i=evol b s i := by
  induction s generalizing i with
  | zero => exact h i (by omega)
  | succ s ih =>
    rw [evol,evol,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- Every prescribed finite center word beginning black coexists with an
entire maximal-speed checkerboard front in true finite-seed evolutions.
The finite seed depends on both n and the desired center word. -/
theorem finite_decoy (n : Nat) (c : Nat → Bool) (hc : c 0=true) :
    ∃ a : Int → Bool, a 0=true ∧
      (∀ i : Int, i < -(n:Int) ∨ 3*(n:Int)+10 < i → a i=false) ∧
      ∀ s, s≤n → evol a s 0=c s ∧ P (view a s) ∧ Striped a s := by
  obtain ⟨w,b,p⟩ := arbitrarily_long n
  let R : Int → Bool := fun i => w (i-1).toNat
  let a : Int → Bool := fun i => if -(n:Int)≤i then conf R c i else false
  have same (i : Int) (l : -(n:Int)≤i) : a i=conf R c i := ite_eq_left l
  have ctr (s : Nat) (h : s≤n) : evol a s 0=c s :=
    (cone same s 0 (by omega)).trans ((realize R c).2 s)
  have base : a 0=true := (ctr 0 (by omega)).trans hc
  have right (i : Int) (l : 1≤i) : a i=w (i-1).toNat :=
    (same i (by omega)).trans ((realize R c).1 i l)
  have init : view a 0=w := by
    funext i
    unfold view
    rw [evol,right _ (by omega)]
    congr 1
    omega
  have marks (s : Nat) (l : s≤n) : P (view a s) := by
    rw [view_eq,init]
    exact p _ l
  refine ⟨a,base,?_,fun s l => ⟨ctr s l,marks s l,?_⟩⟩
  · intro i h
    rcases h with h|h
    · exact ite_eq_right (by omega)
    exact (right i (by omega)).trans (b _ (by omega))
  induction s with
  | zero =>
    intro i _ h
    rw [show i=0 by omega]
    exact base
  | succ s ih => exact forward (ih (by omega)) (marks s (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.RailSeed

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeReserve
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Basin Black LocalEvent
set_option maxHeartbeats 2300000

/-- A marker can move into the west. The signed right endpoint is
allowed to pass zero. At each retreat the endpoint k must still contain
the earlier row's left edge. -/
def Guide (x : Nat) (r : Int) : Nat → Prop
  | 0 => -(x:Int) ≤ r
  | n+1 => 0 < x ∧ ∃ k : Int, k+3 ≤ r ∧
        cell x (k+1)=false ∧ cell x (k+2)=true ∧ cell x (k+3)=false ∧
        Guide (x-1) k n

def Span (x y d : Nat) (r : Int) :=
  ∀ i : Int, -(d:Int) ≤ i → i ≤ r → cell x i = cell y i

theorem span {x y r d : Nat} (pr : Protect x r d)
    (east : Read x y r) (same : Same x y) : Span x y d r := by
  intro i lo hi
  by_cases h : 0<i
  · have e := east (i.toNat-1) (by omega)
    unfold actual at e
    rwa [show (↑(i.toNat-1+1:Nat):Int)=i by omega] at e
  have w := predict pr east same (-i).toNat (by omega)
  unfold orbit at w
  rwa [show -(↑(-i).toNat:Int)=i by omega] at w

theorem widen {x y d : Nat} {r k : Int} (u : k≤r)
    (a : Span (x+1) (y+1) d r) (v : cell x k = cell y k)
    (b : cell x k = true ∨ cell x (k+1) = cell y (k+1)) :
    Span x y (d+1) k := by
  have walk (n : Nat) : ∀ j : Int, -(↑(d+1):Int)≤j → j+n=k → cell x j=cell y j := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j lo e
      by_cases eq : j=k
      · rwa [eq]
      have z := a (j+1) (by omega) (by omega)
      rw [cell,cell,show j+1-1=j by omega,ih (n-1) (by omega) (j+1) (by omega) (by omega)] at z
      by_cases l : j+1=k
      · rw [l] at z
        rcases b with q|q
        · rw [←v,q] at z
          exact (by decide : ∀ a b c d, rule a true b=rule c true d → a=c) _ _ _ _ z
        · rw [q] at z
          exact (by decide : ∀ a b c d, rule a b c=rule d b c → a=d) _ _ _ _ z
      rw [ih (n-2) (by omega) (j+1+1) (by omega) (by omega)] at z
      exact (by decide : ∀ a b c d, rule a b c=rule d b c → a=d) _ _ _ _ z
  exact fun i lo hi => walk (k-i).toNat i lo (by omega)

private theorem force {x : Nat} {k : Int}
    (a : cell (x+1) (k+1)=false)
    (b : cell (x+1) (k+2)=true)
    (c : cell (x+1) (k+3)=false) : cell x k=true := by
  rw [cell,show k+1-1=k by omega, show k+1+1=k+2 by omega] at a
  rw [cell,show k+2-1=k+1 by omega, show k+2+1=k+3 by omega] at b
  rw [cell,show k+3-1=k+2 by omega] at c
  exact (by decide : ∀ a b c d e, rule a b c=false → rule b c d=true →
    rule c d e=false → a=true) _ _ _ _ _ a b c

theorem threshold {x y d n : Nat} {r : Int} (l : x<y)
    (a : Span x y d r) (g : Guide x r n) : d+2*n<y := by
  induction n generalizing x y d r with
  | zero =>
    change -(x:Int)≤r at g
    apply Nat.lt_of_not_ge
    intro no
    have v := a (-(y:Int)) (by omega) (by omega)
    rw [cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at v
    contradiction
  | succ n ih =>
    obtain ⟨u,k,v,b,c,f,h⟩ := g
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        have p := force b c f
        by_cases left : -(d:Int)≤k+1
        · have q := force ((a (k+1) left (by omega)).symm.trans b)
            ((a (k+2) (by omega) (by omega)).symm.trans c)
            ((a (k+3) (by omega) (by omega)).symm.trans f)
          have := ih (by omega) (widen (k:=k) (by omega) a (p.trans q.symm) (Or.inl p)) h
          omega
        · have empty : Span x y (d+1) k := by intro i lo hi;omega
          have := ih (by omega) empty h
          omega

/-- No eventual-period assumption is used. Reaching the later edge on
the backwards walk suffices for a disagreement of the center futures. -/
theorem change {x y r d n : Nat} (l : x<y) (pr : Protect x r d)
    (m : Read x y r) (guide : Guide x r n) (cover : y≤d+2*n) : ¬Same x y :=
  fun same => Nat.not_le_of_gt (threshold l (span pr m same) guide) cover

/-- Backwards anchors can also be supplied by a matching interval in
the actual pair, with no marker assumption. -/
theorem seam {x y d n : Nat} {r k : Int}
    (a : Span (x+n) (y+n) d r) (hi : k+n≤r+1)
    (e : ∀ j : Int, k≤j → j<k+2*n → cell x j=cell y j) :
    Span x y (d+n) (k-1) := by
  induction n generalizing x y d r k with
  | zero =>
    intro i lo up; exact a _ lo (by omega)
  | succ n ih =>
    have old : Span (x+1+n) (y+1+n) d r := by
      rwa [show x+1+n=x+(n+1) by omega, show y+1+n=y+(n+1) by omega]
    have next : ∀ j : Int, k+1≤j → j<k+1+2*n → cell (x+1) j=cell (y+1) j := by
      intro j lo up
      rw [cell,cell,e _ (by omega) (by omega),e _ (by omega) (by omega),
        e _ (by omega) (by omega)]
    have v := ih old (by omega) next
    have z := widen (k:=k) (by omega) v (e k (by omega) (by omega))
      (Or.inr (e (k+1) (by omega) (by omega)))
    intro i lo up
    exact z _ (by omega) (by omega)

theorem no_seam {x y d n : Nat} {r k : Int} (lt : x<y)
    (a : Span (x+n) (y+n) d r) (hi : k+n≤r+1)
    (lo : -(y:Int)<k) (cover : y≤d+n) :
    ∃ j : Int, k≤j ∧ j<k+2*n ∧ cell x j ≠ cell y j := by
  apply Classical.byContradiction
  intro no
  have e : ∀ j : Int, k≤j → j<k+2*n → cell x j=cell y j :=
    fun j g f => Classical.byContradiction (fun z => no ⟨j,g,f,z⟩)
  have h := seam a hi e (-(y:Int)) (by omega) (by omega)
  rw [cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at h
  contradiction

/-- Ordinary ladders may use all 0 1^(3m+1) 0 markers. The retained
left interval reaches n sites farther west, even if d is smaller than x. -/
theorem recover {x y r d n : Nat} (a : Span x y d r)
    (g : Ladder x r n) :
    n≤x ∧ n≤y ∧ Span (x-n) (y-n) (d+n) 0 := by
  induction n generalizing x y r d with
  | zero => exact ⟨by omega,by omega,fun i l u => a i (by omega) (by omega)⟩
  | succ n ih =>
    have v : Read x y r := fun j z => a _ (by omega) (by omega)
    have yy := old g v
    obtain ⟨u,k,m,w,z,f⟩ := g
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        obtain ⟨p,b⟩ := Stock.back z w v
        have s := widen (k:=(k:Int)) (by omega) a (b k (by omega)) (Or.inl p)
        obtain ⟨lx,ly,h⟩ := ih s f
        rw [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega,
            show d+(n+1)=d+1+n by omega]
        exact ⟨by omega,by omega,h⟩

theorem outer {x y r d n : Nat} (ne : x≠y) (a : Span x y d r)
    (g : Ladder x r n) : d+2*n<max x y := by
  obtain ⟨lx,ly,w⟩ := recover a g
  apply Nat.lt_of_not_ge
  intro no
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have v := w (-((y-n:Nat):Int)) (by omega) (by omega)
    rw [cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at v
    contradiction
  · have v := w (-((x-n:Nat):Int)) (by omega) (by omega)
    rw [cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at v
    contradiction

theorem trimmed {x y r d n m : Nat} (ne : x≠y) (a : Span x y d r)
    (g : Ladder x r n) (age : AllAges.endAt m+n≤max x y) :
    d+2*n+m<max x y := by
  obtain ⟨lx,ly,w⟩ := recover a g
  apply Nat.lt_of_not_ge
  intro no
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · obtain ⟨j,u,v,z⟩ := AllAges.separates (m:=m) (x:=x-n) (y:=y-n) (by omega) (by omega)
    exact z (w _ (by omega) (by omega))
  · obtain ⟨j,u,v,z⟩ := AllAges.separates (m:=m) (x:=y-n) (y:=x-n) (by omega) (by omega)
    exact z (w _ (by omega) (by omega)).symm

theorem close_lag {x y r d n m : Nat} (lt : x<y) (a : Span x y d r)
    (g : Ladder x r n) (age : 2^(3*m+4*(y-x)+8)+n≤x) :
    d+2*n+m<x := by
  obtain ⟨lx,ly,w⟩ := recover a g
  apply Nat.lt_of_not_ge
  intro no
  obtain ⟨j,u,v,z⟩ := LogBand.discrepancy (m:=m) (t:=x-n) (p:=y-x) (by omega) (by omega)
  rw [show x-n+(y-x)=y-n by omega] at z
  exact z (w _ (by omega) (by omega)).symm

private theorem shorter {x r n k : Nat} (g : Ladder x r n) (l : k≤n) :
    Ladder x r k := by
  induction k generalizing x r n with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,a,b,v,z,w⟩ := g
      exact ⟨u,a,b,v,z,ih w (by omega)⟩

/-- A first occurrence of the given word can have been at either age.
The two arms may use entirely different widths and depths. -/
theorem forced {T h x y r d n : Nat} (p : 0<h) (e : Regular h T)
    (g : Ladder x r n) (len : T+h≤n) (pr : Protect x r d) (v : Read x y r) :
    Span x y d r :=
  span pr v (read_future p e (shorter g len) v)

/-- It suffices to pay for a match by combining backwards and forwards
radii. Neither radius itself need reach either age. -/
theorem problem1_of_paid
    (f : ∀ N : Nat, ∃ x y r d n, x≠y ∧ N≤n ∧
      Ladder x r n ∧ Protect x r d ∧ Read x y r ∧ max x y≤d+2*n) :
    Problem1 := by
  rintro ⟨T,h,p,e⟩
  obtain ⟨x,y,r,d,n,ne,z,g,u,v,c⟩ := f (T+h)
  exact Nat.not_le_of_gt (outer ne (forced p e g z u v) g) c

theorem problem1_of_trimmed
    (f : ∀ N : Nat, ∃ x y r d n m, x≠y ∧ N≤n ∧
      Ladder x r n ∧ Protect x r d ∧ Read x y r ∧
      AllAges.endAt m+n≤max x y ∧ max x y≤d+2*n+m) :
    Problem1 := by
  rintro ⟨T,h,p,e⟩
  obtain ⟨x,y,r,d,n,m,ne,z,g,u,v,b,c⟩ := f (T+h)
  exact Nat.not_le_of_gt (trimmed ne (forced p e g z u v) g b) c

end Ruliology.CellularAutomata.Rule30Orbit.EdgeReserve

namespace Ruliology.CellularAutomata.Rule30Orbit.SignedReturns
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Basin EdgeReserve Annulus
set_option maxHeartbeats 2200000

/-- In this direction the marked row is the later one. -/
theorem later {x y d n : Nat} {r : Int} (lt : y<x) (old : n≤y)
    (a : Span x y d r) (g : Guide x r n) : d+2*n<x := by
  induction n generalizing x y d r with
  | zero =>
    change -(x:Int)≤r at g
    apply Nat.lt_of_not_ge
    intro no
    have v := a (-(x:Int)) (by omega) (by omega)
    rw [cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at v
    contradiction
  | succ n ih =>
    obtain ⟨u,k,v,b,c,f,h⟩ := g
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        have anchor (z : Nat) (l : cell (z+1) (k+1)=false)
            (m : cell (z+1) (k+2)=true) (g : cell (z+1) (k+3)=false) : cell z k=true := by
          rw [cell,show k+1-1=k by omega,show k+1+1=k+2 by omega] at l
          rw [cell,show k+2-1=k+1 by omega,show k+2+1=k+3 by omega] at m
          rw [cell,show k+3-1=k+2 by omega] at g
          exact (by decide : ∀ a b c d e, rule a b c=false → rule b c d=true →
            rule c d e=false → a=true) _ _ _ _ _ l m g
        have s : Span x y (d+1) k := by
          by_cases left : -(d:Int)≤k+1
          · have p := anchor x b c f
            have q := anchor y ((a (k+1) left (by omega)).symm.trans b)
              ((a (k+2) (by omega) (by omega)).symm.trans c)
              ((a (k+3) (by omega) (by omega)).symm.trans f)
            exact widen (by omega) a (p.trans q.symm) (Or.inl p)
          · intro i lo hi;omega
        have := ih (by omega) (by omega) s h
        omega

theorem mismatch {x y r d n : Nat} (ne : x≠y) (old : n≤y) (pr : Protect x r d)
    (m : Read x y r) (guide : Guide x r n) (cover : max x y≤d+2*n) : ¬Same x y := by
  intro h
  have v := span pr m h
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have := threshold l v guide;omega
  · have := later l old v guide;omega

/-- No assumption on the center colors, no prescribed growth of n.
Only sites 1 through r need to agree. -/
theorem problem1_of_aligned
    (f : ∀ T h : Nat, 0<h → ∃ x y r d n : Nat, T≤x ∧ T≤y ∧ x≠y ∧ x%h=y%h ∧ n≤y ∧
      Guide x r n ∧ Protect x r d ∧ Read x y r ∧ max x y≤d+2*n) :
    Problem1 := by
  rintro ⟨T,h,p,e⟩
  obtain ⟨x,y,r,d,n,l,b,ne,z,m,g,u,v,c⟩ := f T h p
  exact mismatch ne m u v g c (aligned e l b z rfl)

/-- Omitting a central annulus of sites 1..j also works with a positive
ladder. All ordinary marker lengths are accepted for this statement. -/
theorem problem1_of_annuli
    (f : ∀ N : Nat, ∃ x y r d n j, x≠y ∧
      Ladder x r (N+j+n) ∧ Protect x r d ∧ Rim x y j r ∧ max x y≤d+2*(N+j+n)) :
    Problem1 := by
  rintro ⟨T,h,p,e⟩
  obtain ⟨x,y,r,d,n,j,ne,g,u,v,c⟩ := f (T+h)
  have z : Ladder x r (T+h+j) := by
    have trunc {a b t w : Nat} (l : a≤b) (q : Ladder t w b) : Ladder t w a := by
      induction a generalizing b t w with
      | zero => trivial
      | succ a ih =>
        cases b with
        | zero => omega
        | succ b =>
          obtain ⟨i,o,m,s,y,r⟩ := q
          exact ⟨i,o,m,s,y,ih (by omega) r⟩
    exact trunc (by omega) g
  obtain ⟨_,s,rw⟩ := restore p e z v
  exact Nat.not_le_of_gt (outer ne (span u rw s) g) c

end Ruliology.CellularAutomata.Rule30Orbit.SignedReturns
