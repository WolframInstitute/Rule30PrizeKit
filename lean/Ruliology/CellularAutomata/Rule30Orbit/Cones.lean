module

public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Extension

/-!
# Rule 30 orbit comparisons — Cones

Pack recurrent eastern words in cones and recover their preceding
pairs. Use an ambiguity or a forced pair to constrain the length of a
ladder of recurrent observations.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.ConePin
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix
set_option maxHeartbeats 3000000

abbrev Bits := Nat → Bool

/-- A finite spatial test. At tick u entry i reads input sites i through i+2u. -/
def val (w : Bits) : Nat → Nat → Bool
  | 0, i => w i
  | u+1, i => rule (val w u i) (val w u (i+1)) (val w u (i+2))

def seen (w : Bits) (L u : Nat) := ∃ i m : Nat,
  i+2*u+3*m+3≤L ∧ val w u i=false ∧
  (∀ j, j<3*m+1 → val w u (i+1+j)=true) ∧ val w u (i+3*m+2)=false

def good (w : Bits) (L h : Nat) := ∃ s : Nat, s<L ∧ ∀ j, j<h → seen w L (s+j)

/-- Equivalently, fewer than B different L-bit words fail good. -/
def Test (L h B : Nat) :=
  ∀ w : Nat → Bits,
    (∀ i j, i<B → j<B → (∀ k, k<L → w i k=w j k) → i=j) →
    ∃ i, i<B ∧ good (w i) L h

def block (x n : Nat) : Bits := fun i => actual x (n+i+1)

theorem cone (x n u i : Nat) :
    val (block x n) u i = actual (x+u) (n+i+u+1) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [val,ih,ih,ih,←Nat.add_assoc x u,actual_law]
    rw [show n+(i+1)+u+1=n+i+(u+1)+1 by omega,
      show n+(i+2)+u+1=n+i+(u+1)+2 by omega]
    rfl

private theorem inBlock {w : Bits} {x n L u i : Nat}
    (a : ∀ k, k<L → w k=block x n k) (b : i+2*u<L) :
    val w u i = actual (x+u) (n+i+u+1) := by
  rw [←cone]
  induction u generalizing i with
  | zero => exact a _ (by omega)
  | succ u ih => rw [val,val,ih (i:=i) (by omega),ih (i:=i+1) (by omega),ih (i:=i+2) (by omega)]

private theorem atLayer {w : Bits} {x n L u : Nat}
    (a : ∀ k, k<L → w k=block x n k) (b : seen w L u) :
    ∃ k m, n≤k ∧ k+3*m+3≤n+L ∧ Mark (x+u) k m := by
  obtain ⟨i,m,c,d,e,f⟩ := b
  refine ⟨n+i+u,m,by omega,by omega,?_,?_,?_⟩
  · rwa [←inBlock a (by omega : i+2*u<L)]
  · intro j g
    rw [show n+i+u+2+j=n+(i+1+j)+u+1 by omega,
      ←inBlock a (by omega : i+1+j+2*u<L)]
    exact e _ g
  rw [show n+i+u+3*m+3=n+(i+3*m+2)+u+1 by omega,
    ←inBlock a (by omega : i+3*m+2+2*u<L)]
  exact f

private theorem tail (n : Nat) {x y L s : Nat} (a : Outer x y L (s+2*n)) :
    Outer (x+n) (y+n) (n+L) s := by
  rw [Nat.add_comm n L]
  exact ForkSuffix.suffix a

private theorem recover {x y n L : Nat}
    (a : Outer x y L (2*n)) (b : Outer (x+n) (y+n) n L) :
    East x y L := by
  induction n generalizing x y with
  | zero => exact fun j l => b _ (by omega) (by omega)
  | succ n ih =>
    have z : Outer x y L (2+2*n) := by rw [show 2+2*n=2*(n+1) by omega]; exact a
    have t := tail n z
    have e : Outer (x+n) (y+n) n L := by
      have walk (v : Nat) : ∀ i, n≤i → i+v=n+L+1 →
          actual (x+n) (i+1)=actual (y+n) (i+1) := by
        induction v using Nat.strongRecOn with
        | ind v h =>
          intro i p q
          by_cases endpt : n+L≤i
          · exact t i endpt (by omega)
          have m := b (i+1) (by omega) (by omega)
          rw [←Nat.add_assoc x,←Nat.add_assoc y,actual_law,actual_law,
            h (v-1) (by omega) (i+1) (by omega) (by omega),
            h (v-2) (by omega) (i+2) (by omega) (by omega)] at m
          exact (show ∀ a b c d, rule a b c=rule d b c → a=d by decide) _ _ _ _ m
      exact fun i g u => walk (n+L+1-i) i g (by omega)
    exact ih (fun i l u => a i l (by omega)) e

/-- Every recurrent suffix following L omitted sites has at least B
different recurrent completions of those L sites. -/
def Loads (L B : Nat) := ∀ x s, Often (fun t => Outer t x L s) → Rich x L s B

/-- The growth theorem works immediately before any recurrent suffix,
including one displaced an arbitrary n sites from the center. -/
theorem displaced_at {L B x n s : Nat} (a₀ : ∀ c, Often (fun y => Outer y c L (s+2*n)) → Rich c L (s+2*n) B) (o : Often (fun t => Outer t x (n+L) s)) :
    ∃ g : Nat → Nat, (∀ i, i<B → Often (fun t =>
      Outer t x (n+L) s ∧ Outer t (g i) n (L))) ∧
      ∀ i j, i<B → j<B → Outer (g i) (g j) n (L) → i=j := by
  have v : Often (fun t => Outer (t+n) x (n+L) s) := by
    intro A
    obtain ⟨u,m,a⟩ := o (A+n)
    exact ⟨u-n,by omega,by dsimp only; rwa [show u-n+n=u by omega]⟩
  obtain ⟨c,b,r⟩ := refine_box v (L+(s+2*n))
  have t : Often (fun y => Outer y c (L) (s+2*n)) := by
    intro A
    obtain ⟨u,m,_,e,_⟩ := r A
    exact ⟨u,m,fun i l g => (e i g).symm⟩
  obtain ⟨g,a,u⟩ := a₀ _ t
  have long (i j : Nat) (l : i<B) (z : j<B) : Outer (g i) (g j) (L) (2*n) :=
    fun k e w => ((a i l).2 k e (by omega)).trans ((a j z).2 k e (by omega)).symm
  refine ⟨fun i => g i+n,?_,fun i j l z e => u _ _ l z (recover (long i j l z) e)⟩
  intro i l A
  obtain ⟨y,m,e⟩ := (a i l).1 A
  have z : Outer y (g i) 0 (L+s+2*n) := by
    intro k j w
    exact (e k (by omega)).symm
  have w := tail n (s:=L+s) (L:=0) (x:=y) (y:=g i)
    (fun k j v => z k j (by omega))
  have b' := tail n (s:=s) (a i l).2
  exact ⟨y+n,by omega,fun k j v => (w k (by omega) (by omega)).trans
      ((b' k j v).trans (b k j v)),fun k j v => w k (by omega) (by omega)⟩


theorem displaced {L B x n s : Nat} (a₀ : Loads L B) (o : Often (fun t => Outer t x (n+L) s)) :
    ∃ g : Nat → Nat, (∀ i, i<B → Often (fun t =>
      Outer t x (n+L) s ∧ Outer t (g i) n (L))) ∧
      ∀ i j, i<B → j<B → Outer (g i) (g j) n (L) → i=j := displaced_at (fun c => a₀ c _) o

private theorem palette {h : Nat} (_p : 0<h) (J : Nat)
    (C : Nat → Nat → Prop) (f : ∀ i, i<h^J → ∃ s, s<J ∧ C i s) :
    ∃ s : Nat, s<J ∧ ∃ a : Nat → Nat, (∀ i, i<h → a i<h^J ∧ C (a i) s) ∧
      ∀ i j, i<j → j<h → a i<a j := by
  induction J generalizing C with
  | zero => obtain ⟨_,z,_⟩ := f 0 (by simp); omega
  | succ J ih =>
    let K := h^J
    have cap (i j : Nat) (x : i<h) (y : j<K) : K*i+j<h^(J+1) := by
      rw [Nat.pow_succ]
      have b := Nat.mul_le_mul_left K x
      rw [Nat.mul_succ] at b
      change K*i+j<K*h
      omega
    by_cases all : ∀ i, i<h → ∃ j, j<K ∧ C (K*i+j) J
    · have H (i : Nat) : ∃ j, i<h → j<K ∧ C (K*i+j) J := by
        by_cases w : i<h
        · obtain ⟨j,b,z⟩ := all i w
          exact ⟨j,fun _ => ⟨b,z⟩⟩
        exact ⟨0,fun v => (w v).elim⟩
      let b := fun i => Classical.choose (H i)
      have v (i : Nat) (l : i<h) : b i<K ∧ C (K*i+b i) J := Classical.choose_spec (H i) l
      refine ⟨J,by omega,fun i => K*i+b i,fun i l => ⟨cap i _ l (v i l).1,(v i l).2⟩,?_⟩
      intro i j l m
      have u := (v i (by omega)).1
      have r := Nat.mul_le_mul_left K l
      rw [Nat.mul_succ] at r
      dsimp only
      omega
    obtain ⟨i,e⟩ := Classical.not_forall.mp all
    have a : i<h := Classical.byContradiction (fun v => e (fun l => (v l).elim))
    have z : ∀ j, j<K → ∃ s, s<J ∧ C (K*i+j) s := by
      intro j g
      obtain ⟨s,r,w⟩ := f _ (cap i j a g)
      have ne : s≠J := fun b => e (fun _ => ⟨j,g,b ▸ w⟩)
      exact ⟨s,by omega,w⟩
    obtain ⟨s,b,d,v,r⟩ := ih (fun j => C (K*i+j)) z
    exact ⟨s,by omega,fun j => K*i+d j,fun j l => ⟨cap i _ a (v j l).1,(v j l).2⟩,
      fun j k l m => Nat.add_lt_add_left (r j k l m) _⟩

/-- Insert any number of adjacent good blocks, starting at any offset.
The family of resulting ages is recurrent. -/
theorem repeat_good {L h B : Nat} (f : Loads L B)
    (b : Test (L) h (B)) (N n : Nat) :
    ∃ x, Often (fun t => Outer t x n (N*(L))) ∧
      ∀ i, i<N → good (block x (n+i*(L))) (L) h := by
  induction N generalizing n with
  | zero =>
    exact ⟨0,fun A => ⟨A,by omega,fun j u v => by omega⟩,fun i l => by omega⟩
  | succ N ih =>
    obtain ⟨x,a,c⟩ := ih (n+L)
    obtain ⟨g,w,e⟩ := displaced f a
    obtain ⟨i,l,u⟩ := b (fun j => block (g j) n) (by
      intro i j li lj eq
      apply e _ _ li lj
      intro k v r
      have z := eq (k-n) (by omega)
      dsimp only [block] at z
      rwa [Nat.add_sub_cancel' v] at z)
    obtain ⟨y,_,r,s⟩ := w i l 0
    rw [Nat.succ_mul]
    refine ⟨y,?_,?_⟩
    · intro A
      obtain ⟨z,m,v,u⟩ := w i l A
      refine ⟨z,m,fun k j b => ?_⟩
      by_cases d' : k<n+L
      · exact (u k j d').trans (s k j d').symm
      exact (v k (by omega) (by omega)).trans (r k (by omega) (by omega)).symm
    intro j v
    cases j with
    | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      obtain ⟨m,j,z⟩ := u
      refine ⟨m,j,fun t k => ?_⟩
      obtain ⟨i',a',f',l',b',m'⟩ := z _ k
      have shift (i' : Nat) (z : i'+2*(m+t)<L) :
          val (block y n) (m+t) i'=val (block (g i) n) (m+t) i' := by
        rw [cone,inBlock (L:=L) (w:=block (g i) n) (x:=y) (n:=n)
          (fun k b => (s (n+k) (by omega) (by omega)).symm) z]
      refine ⟨i',a',f',by rw [shift _ (by omega)];exact l',
        fun j h => by rw [shift _ (by omega)];exact b' _ h,by rw [shift _ (by omega)];exact m'⟩
    | succ j =>
      rw [Nat.succ_mul,show n+(j*(L)+L)=n+L+j*L by omega]
      obtain ⟨m,j',z⟩ := c j (by omega)
      refine ⟨m,j',fun t k => ?_⟩
      obtain ⟨i',a',f',l',b',m'⟩ := z _ k
      have cap := Nat.mul_le_mul_right L (show j<N by omega)
      rw [Nat.succ_mul] at cap
      have shift (i' : Nat) (z : i'+2*(m+t)<L) :
          val (block y (n+L+j*L)) (m+t) i'=val (block x (n+L+j*L)) (m+t) i' := by
        rw [cone,inBlock (L:=L) (w:=block x (n+L+j*L)) (x:=y) (n:=n+L+j*L)
          (fun k b => (r (n+L+j*L+k) (by omega) (by omega)).symm) z]
      refine ⟨i',a',f',by rw [shift _ (by omega)];exact l',
        fun j h => by rw [shift _ (by omega)];exact b' _ h,by rw [shift _ (by omega)];exact m'⟩

private theorem climb {x s L : Nat} (old : 0<x) (a : Nat → Nat)
    (n : Nat) (m : ∀ i, i<n → ∃ k b, a i*L≤k ∧ k+3*b+3≤a i*L+L ∧ Mark (x+(s+i)) k b)
    (lt : ∀ i j, i<j → j<n → a i<a j)
    (r : Nat) (fit : ∀ i, i<n → a i*L+L≤r) :
    Ladder (x+(s+n)-1) r n := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    obtain ⟨k,b,c,d,e⟩ := m n (by omega)
    rw [show x+(s+(n+1))-1=x+(s+n) by omega]
    refine ⟨by omega,k,b,Nat.le_trans d (fit _ (by omega)),e,
      ih (fun i v => m i (by omega)) (fun i j u v => lt i j u (by omega)) k ?_⟩
    intro i v
    have t := Nat.mul_le_mul_right L (lt i n v (by omega))
    rw [Nat.succ_mul] at t
    omega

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

/-- A uniform lower bound on left extensions beats the cone-avoidance
count. No periodicity assumption is used to produce a recurrent ladder. -/
theorem frequent {h L B : Nat} (T : Nat) (p : 0<h)
    (a₀ : Loads L B) (b : Test L h B) :
    ∃ R, Often (fun t => T+h≤t ∧ Ladder t R h) := by
  let N := h^L
  let R := N*L
  obtain ⟨x,o,w⟩ := repeat_good a₀ b N 0
  simp only [Nat.zero_add] at w
  obtain ⟨s,g,a,r,l⟩ := palette p L (fun i s => ∀ j, j<h → seen (block x (i*L)) L (s+j)) w
  have fit (i : Nat) (v : i<h) : a i*L+L≤R := by
    have z := Nat.mul_le_mul_right L (r i v).1
    rw [Nat.succ_mul] at z
    exact z
  have all : Often (fun t => T+h≤t ∧ Ladder t R h) := by
    intro A
    obtain ⟨y,u,e⟩ := o (A+T+h+2)
    refine ⟨y+(s+h)-1,by omega,by omega,climb (by omega : 0<y) a h ?_ l R fit⟩
    intro i v
    refine atLayer (x:=y) (n:=a i*L) ?_ ((r i v).2 i v)
    intro k b
    have := fit i v
    exact (e (a i*L+k) (by omega) (by unfold R N at *;omega)).symm
  exact ⟨R,all⟩

/-- A small cone-avoidance language forces a recurrent eastern cylinder
on which every sufficiently late occurrence has the same entire center future. -/
theorem pins {h T d : Nat} (p : 0<h) (q : Regular h T)
    (b : Test (d*h) h (2^d)) :
    ∃ v k A, Rec v k ∧ ∀ t u, A≤t → A≤u → East v t k → East v u k → Same t u := by
  apply Classical.byContradiction
  intro no
  have f : Unpinned := by
    intro v k r A
    apply Classical.byContradiction
    intro absent
    exact no ⟨v,k,A,r,fun t u a b e g => Classical.byContradiction
      (fun z => absent ⟨t,u,a,b,e,g,z⟩)⟩
  obtain ⟨R,all⟩ := frequent T p (fun _ _ o => growth p q f d _ _ o) b
  obtain ⟨z,⟨old,lad⟩,fr⟩ := refine_box all R
  have freq : Rec z R := by
    intro A
    obtain ⟨y,u,_,e,_⟩ := fr A
    exact ⟨y,u,e⟩
  obtain ⟨t,u,m,j,c,v,neq⟩ := f z R freq (T+h)
  have lt := aligned_past p q old m (Stock.history (by omega) lad c).2
  have lu := aligned_past p q old j (Stock.history (by omega) lad v).2
  exact neq (fun i => (lt i).symm.trans (lu i))



/-- Branching in one fixed width iterates, without any assumption
on center behavior. -/
theorem multiply {j : Nat} (z : Loads j 2) (d : Nat) : Loads (d*j) (2^d) := by
  induction d with
  | zero =>
    intro x s o
    simp only [Nat.zero_mul] at o ⊢
    refine ⟨fun _ => x,fun i l => ⟨?_,fun k m n => rfl⟩,fun i k m n _ => by simp at m n;omega⟩
    intro A
    obtain ⟨u,e,w⟩ := o A
    exact ⟨u,e,fun i b => (w i (by omega) (by omega)).symm⟩
  | succ d ih =>
    rw [Nat.succ_mul,Nat.pow_succ]
    intro x s o
    obtain ⟨g,a,b⟩ := displaced (n:=d*j) z o
    have H (i : Nat) : ∃ v : Nat → Nat, i<2 →
        (∀ k, k<2^d → Rec (v k) (d*j+j+s) ∧ Outer (v k) x (d*j+j) s ∧
            Outer (v k) (g i) (d*j) j) ∧
        ∀ k l, k<2^d → l<2^d → East (v k) (v l) (d*j) → k=l := by
      by_cases r : i<2
      case neg => exact ⟨fun _ => 0,fun w => (r w).elim⟩
      obtain ⟨y,_,u,w⟩ := a i r 0
      have fr : Often (fun t => Outer t y (d*j) (j+s)) := by
        intro A
        obtain ⟨t,m,e,f⟩ := a i r A
        refine ⟨t,m,fun k l p => ?_⟩
        by_cases small : k<d*j+j
        · exact (f k l small).trans (w k l small).symm
        exact (e k (by omega) (by omega)).trans (u k (by omega) (by omega)).symm
      obtain ⟨v,h,t⟩ := ih y (j+s) fr
      refine ⟨v,fun _ => ⟨fun k l => ⟨?_,?_,?_⟩,t⟩⟩
      · rw [Nat.add_assoc];exact (h k l).1
      · exact fun n p z => ((h k l).2 n (by omega) (by omega)).trans (u n p z)
      exact fun n p z => ((h k l).2 n p (by omega)).trans (w n p z)
    let v := fun i => Classical.choose (H i)
    have val := fun i => Classical.choose_spec (H i)
    refine ⟨fun k => v (k%2) (k/2),fun k l =>
      ⟨((val _ (Nat.mod_lt k (by decide : 0<2))).1 _ (by omega)).1,
        ((val _ (Nat.mod_lt k (by decide : 0<2))).1 _ (by omega)).2.1⟩,?_⟩
    intro k l m n e
    have q := (val _ (Nat.mod_lt k (by decide : 0<2))).1 (k/2) (by omega)
    have r := (val _ (Nat.mod_lt l (by decide : 0<2))).1 (l/2) (by omega)
    have bit : k%2=l%2 := b _ _ (by omega) (by omega) (fun i p a =>
      (q.2.2 i p a).symm.trans ((e i a).trans (r.2.2 i p a)))
    change East (v (k%2) (k/2)) (v (l%2) (l/2)) (d*j+j) at e
    rw [bit] at e
    have eq := (val _ (Nat.mod_lt l (by decide : 0<2))).2 (k/2) (l/2)
      (by omega) (by omega) (fun i p => e i (by omega))
    omega

/-- The test and two visits refer to different widths. Only the
suffix branching is a condition on the actual singleton. -/
theorem problem1_of_tests
    (a : ∀ n : Nat, 0<n → ∃ j d : Nat, Loads j 2 ∧ Test (d*j) (n+j) (2^d)) :
    Problem1 := by
  apply Annulus.problem1_of_rims
  intro n p
  obtain ⟨j,d,r,m⟩ := a n p
  obtain ⟨R,h⟩ := frequent 0 (by omega : 0<n+j) (multiply r d) m
  obtain ⟨x,⟨_,lad⟩,f⟩ := refine_box h R
  have o : Often (fun t => Outer t x j (R-j)) := by
    intro A
    obtain ⟨y,g,_,e,_⟩ := f A
    exact ⟨y,g,fun i b u => (e i (by omega)).symm⟩
  obtain ⟨v,g,u⟩ := r _ _ o
  have bad : ∃ i, i<2 ∧ ¬Read x (v i) j := by
    by_cases c : Read x (v 0) j
    · refine ⟨1,by decide,fun e => ?_⟩
      have := u 0 1 (by decide) (by decide) (fun i l => (c i l).symm.trans (e i l))
      omega
    exact ⟨0,by decide,c⟩
  obtain ⟨i,l,b⟩ := bad
  refine ⟨x,v i,j,R,lad,fun t z w => ?_,b⟩
  have e := (g i l).2 (t-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at e
  exact e.symm

end Ruliology.CellularAutomata.Rule30Orbit.ConePin

namespace Ruliology.CellularAutomata.Rule30Orbit.ConeGame
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
set_option maxHeartbeats 3000000

/-- Suppose each of d moves offers two distinct j-bit blocks to prepend
to the existing W-bit word. A successful response ensures h consecutive
layers with markers. Opponent choices may depend on all previous moves. -/
def Win (j h : Nat) : Nat → Nat → Bits → Prop
  | 0, W, w => good w W h
  | d+1, W, w => ∀ f : Nat → Bits,
      (∀ i, i<2 → ∀ k, k<W → f i (j+k)=w k) →
      (∀ i l, i<2 → l<2 → (∀ k, k<j → f i k=f l k) → i=l) →
      ∃ i, i<2 ∧ Win j h d (j+W) (f i)

def TestGame (j h d : Nat) := Win j h d 0 (fun _ => false)

private theorem inBlock {w : Bits} {x n L u i : Nat}
    (a : ∀ k, k<L → w k=block x n k) (b : i+2*u<L) :
    val w u i = actual (x+u) (n+i+u+1) := by
  rw [←cone]
  induction u generalizing i with
  | zero => exact a _ (by omega)
  | succ u ih => rw [val,val,ih (i:=i) (by omega),ih (i:=i+1) (by omega),ih (i:=i+2) (by omega)]

private theorem atLayer {w : Bits} {x n L u : Nat}
    (a : ∀ k, k<L → w k=block x n k) (b : seen w L u) :
    ∃ k m, n≤k ∧ k+3*m+3≤n+L ∧ Mark (x+u) k m := by
  obtain ⟨i,m,c,d,e,f⟩ := b
  refine ⟨n+i+u,m,by omega,by omega,?_,?_,?_⟩
  · rwa [←inBlock a (by omega : i+2*u<L)]
  · intro j g
    rw [show n+i+u+2+j=n+(i+1+j)+u+1 by omega,
      ←inBlock a (by omega : i+1+j+2*u<L)]
    exact e _ g
  rw [show n+i+u+3*m+3=n+(i+3*m+2)+u+1 by omega,
    ←inBlock a (by omega : i+3*m+2+2*u<L)]
  exact f

private theorem palette {h : Nat} (_p : 0<h) (J : Nat)
    (C : Nat → Nat → Prop) (f : ∀ i, i<h^J → ∃ s, s<J ∧ C i s) :
    ∃ s : Nat, s<J ∧ ∃ a : Nat → Nat, (∀ i, i<h → a i<h^J ∧ C (a i) s) ∧
      ∀ i j, i<j → j<h → a i<a j := by
  induction J generalizing C with
  | zero => obtain ⟨_,z,_⟩ := f 0 (by simp); omega
  | succ J ih =>
    let K := h^J
    have cap (i j : Nat) (x : i<h) (y : j<K) : K*i+j<h^(J+1) := by
      rw [Nat.pow_succ]
      have b := Nat.mul_le_mul_left K x
      rw [Nat.mul_succ] at b
      change K*i+j<K*h
      omega
    by_cases all : ∀ i, i<h → ∃ j, j<K ∧ C (K*i+j) J
    · have H (i : Nat) : ∃ j, i<h → j<K ∧ C (K*i+j) J := by
        by_cases w : i<h
        · obtain ⟨j,b,z⟩ := all i w
          exact ⟨j,fun _ => ⟨b,z⟩⟩
        exact ⟨0,fun v => (w v).elim⟩
      let b := fun i => Classical.choose (H i)
      have v (i : Nat) (l : i<h) : b i<K ∧ C (K*i+b i) J := Classical.choose_spec (H i) l
      refine ⟨J,by omega,fun i => K*i+b i,fun i l => ⟨cap i _ l (v i l).1,(v i l).2⟩,?_⟩
      intro i j l m
      have u := (v i (by omega)).1
      have r := Nat.mul_le_mul_left K l
      rw [Nat.mul_succ] at r
      dsimp only
      omega
    obtain ⟨i,e⟩ := Classical.not_forall.mp all
    have a : i<h := Classical.byContradiction (fun v => e (fun l => (v l).elim))
    have z : ∀ j, j<K → ∃ s, s<J ∧ C (K*i+j) s := by
      intro j g
      obtain ⟨s,r,w⟩ := f _ (cap i j a g)
      have ne : s≠J := fun b => e (fun _ => ⟨j,g,b ▸ w⟩)
      exact ⟨s,by omega,w⟩
    obtain ⟨s,b,d,v,r⟩ := ih (fun j => C (K*i+j)) z
    exact ⟨s,by omega,fun j => K*i+d j,fun j l => ⟨cap i _ a (v j l).1,(v j l).2⟩,
      fun j k l m => Nat.add_lt_add_left (r j k l m) _⟩

private theorem walk {j h : Nat} (a : Loads j 2) (n s d W x : Nat)
    (o : Often (fun t => Outer t x (n+d*j) (W+s)))
    (g : Win j h d W (block x (n+d*j))) :
    ∃ y, Often (fun t => Outer t y n (d*j+W+s)) ∧ good (block y n) (d*j+W) h ∧
       Outer y x (n+d*j) (W+s) := by
  induction d generalizing W x with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at *
    exact ⟨x,o,g,fun _ _ _ => rfl⟩
  | succ d ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at o
    rw [Nat.succ_mul,←Nat.add_assoc,Win] at g
    obtain ⟨v,b,c⟩ := displaced a o
    let m := n+d*j
    have H (i : Nat) : ∃ y, i<2 → Outer y x (m+j) (W+s) ∧ Outer y (v i) m j ∧
        Often (fun t => Outer t y m (j+W+s)) := by
      by_cases e : i<2
      case neg => exact ⟨0,fun u => (e u).elim⟩
      obtain ⟨y,_,r,w⟩ := b i e 0
      refine ⟨y,fun _ => ⟨r,w,?_⟩⟩
      intro A
      obtain ⟨z,f,p,q⟩ := b i e A
      refine ⟨z,f,fun k l u => ?_⟩
      by_cases small : k<m+j
      · exact (q k l small).trans (w k l small).symm
      exact (p k (by omega) (by omega)).trans (r k (by omega) (by omega)).symm
    let y := fun i => Classical.choose (H i)
    have R := fun i => Classical.choose_spec (H i)
    have held (i : Nat) (l : i<2) (k : Nat) (u : k<W) :
        block (y i) m (j+k)=block x (m+j) k := by
      unfold block
      rw [←Nat.add_assoc]
      exact (R i l).1 _ (by omega) (by omega)
    have diff (i z : Nat) (l : i<2) (u : z<2)
        (q : ∀ k, k<j → block (y i) m k=block (y z) m k) : i=z := by
      refine c _ _ l u (fun k p w => ?_)
      have e := q (k-m) (by omega)
      unfold block at e
      rw [Nat.add_sub_cancel' p] at e
      exact ((R i l).2.1 k p w).symm.trans (e.trans ((R z u).2.1 k p w))
    obtain ⟨i,l,u⟩ := g (fun i => block (y i) m) held diff
    obtain ⟨z,e,p,f⟩ := ih (j+W) (y i) (R i l).2.2 u
    rw [Nat.succ_mul, Nat.add_assoc (d*j) j W, ←Nat.add_assoc n]
    exact ⟨z,e,p,fun k b a => (f k (by omega) (by omega)).trans ((R i l).1 k b a)⟩

/-- The strategy can insert its chosen input block directly before
any recurrent suffix. All data are actual singleton visits. -/
theorem select {j h d n s x : Nat} (a : Loads j 2) (b : TestGame j h d)
    (o : Often (fun t => Outer t x (n+d*j) s)) :
    ∃ y, Often (fun t => Outer t y n (d*j+s)) ∧ good (block y n) (d*j) h ∧
      Outer y x (n+d*j) s := by
  have win : Win j h d 0 (block x (n+d*j)) := by
    cases d with
    | zero =>
      obtain ⟨s,l,_⟩ := (show good _ 0 h from b)
      omega
    | succ d =>
      rw [Win]
      intro f _ c
      exact (show Win j h (d+1) 0 _ from b) f (fun _ _ _ l => by omega) c
  have r := walk a n s d 0 x (by simpa using o) win
  simpa using r

private theorem repeatBlocks {j h d : Nat} (a : Loads j 2) (b : TestGame j h d)
    (N n : Nat) : ∃ x, Often (fun t => Outer t x n (N*(d*j))) ∧
      ∀ i, i<N → good (block x (n+i*(d*j))) (d*j) h := by
  induction N generalizing n with
  | zero =>
    exact ⟨0,fun A => ⟨A,by omega,fun j u v => by omega⟩,fun i l => by omega⟩
  | succ N ih =>
    let L := d*j
    obtain ⟨x,z,c⟩ := ih (n+L)
    obtain ⟨y,r,u,v⟩ := select a b z
    rw [Nat.succ_mul,Nat.add_comm (N*(d*j))]
    refine ⟨y,r,?_⟩
    intro i l
    cases i with
    | zero => simpa using u
    | succ i =>
      rw [Nat.succ_mul,show n+(i*(d*j)+d*j)=n+L+i*L by unfold L;omega]
      obtain ⟨m,z,w⟩ := c i (by omega)
      refine ⟨m,z,fun t k => ?_⟩
      obtain ⟨i',a',f',l',b',m'⟩ := w _ k
      have cap := Nat.mul_le_mul_right L (show i<N by omega)
      rw [Nat.succ_mul] at cap
      have shift (i' : Nat) (z : i'+2*(m+t)<L) :
          val (block y (n+L+i*L)) (m+t) i'=val (block x (n+L+i*L)) (m+t) i' := by
        rw [cone,inBlock (L:=L) (w:=block x (n+L+i*L)) (x:=y) (n:=n+L+i*L)
          (fun k b => (v (n+L+i*L+k) (by omega) (by unfold L at *;omega)).symm) z]
      refine ⟨i',a',f',by rw [shift _ (by omega)];exact l',
        fun j h => by rw [shift _ (by omega)];exact b' _ h,by rw [shift _ (by omega)];exact m'⟩

private theorem climb {x s L : Nat} (old : 0<x) (a : Nat → Nat)
    (n : Nat) (m : ∀ i, i<n → ∃ k b, a i*L≤k ∧ k+3*b+3≤a i*L+L ∧ Mark (x+(s+i)) k b)
    (lt : ∀ i j, i<j → j<n → a i<a j)
    (r : Nat) (fit : ∀ i, i<n → a i*L+L≤r) :
    Ladder (x+(s+n)-1) r n := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    obtain ⟨k,b,c,d,e⟩ := m n (by omega)
    rw [show x+(s+(n+1))-1=x+(s+n) by omega]
    refine ⟨by omega,k,b,Nat.le_trans d (fit _ (by omega)),e,
      ih (fun i v => m i (by omega)) (fun i j u v => lt i j u (by omega)) k ?_⟩
    intro i v
    have t := Nat.mul_le_mul_right L (lt i n v (by omega))
    rw [Nat.succ_mul] at t
    omega

theorem recurrent {h j d : Nat} (T : Nat) (p : 0<h)
    (a₀ : Loads j 2) (b : TestGame j h d) :
    ∃ R, Often (fun t => T+h≤t ∧ Ladder t R h) := by
  let L := d*j
  let N := h^L
  let R := N*L
  obtain ⟨x,o,w⟩ := repeatBlocks a₀ b N 0
  simp only [Nat.zero_add] at w
  obtain ⟨s,g,a,r,l⟩ := palette p L (fun i s => ∀ j, j<h → seen (block x (i*L)) L (s+j)) w
  have fit (i : Nat) (v : i<h) : a i*L+L≤R := by
    have z := Nat.mul_le_mul_right L (r i v).1
    rw [Nat.succ_mul] at z
    exact z
  have all : Often (fun t => T+h≤t ∧ Ladder t R h) := by
    intro A
    obtain ⟨y,u,e⟩ := o (A+T+h+2)
    refine ⟨y+(s+h)-1,by omega,by omega,climb (by omega : 0<y) a h ?_ l R fit⟩
    intro i v
    refine atLayer (x:=y) (n:=a i*L) ?_ ((r i v).2 i v)
    intro k b
    have := fit i v
    exact (e (a i*L+k) (by omega) (by unfold R N L at *;omega)).symm
  exact ⟨R,all⟩

theorem problem1_of_games
    (a : ∀ n : Nat, 0<n → ∃ j d : Nat, Loads j 2 ∧ TestGame j (n+j) d) :
    Problem1 := by
  apply Annulus.problem1_of_rims
  intro n p
  obtain ⟨j,d,r,m⟩ := a n p
  obtain ⟨R,h⟩ := recurrent 0 (by omega : 0<n+j) r m
  obtain ⟨x,⟨_,lad⟩,f⟩ := refine_box h R
  have o : Often (fun t => Outer t x j (R-j)) := by
    intro A
    obtain ⟨y,g,_,e,_⟩ := f A
    exact ⟨y,g,fun i b u => (e i (by omega)).symm⟩
  obtain ⟨v,g,u⟩ := r _ _ o
  have bad : ∃ i, i<2 ∧ ¬Read x (v i) j := by
    by_cases c : Read x (v 0) j
    · refine ⟨1,by decide,fun e => ?_⟩
      have := u 0 1 (by decide) (by decide) (fun i l => (c i l).symm.trans (e i l))
      omega
    exact ⟨0,by decide,c⟩
  obtain ⟨i,l,b⟩ := bad
  refine ⟨x,v i,j,R,lad,fun t z w => ?_,b⟩
  have e := (g i l).2 (t-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at e
  exact e.symm

end Ruliology.CellularAutomata.Rule30Orbit.ConeGame

namespace Ruliology.CellularAutomata.Rule30Orbit.Island
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
open Rule30TwoSidedInverse Rule30AgeEightInverse
open Rule30Realization (evol)
set_option maxHeartbeats 3000000

def FreePair (N : Nat) := ∀ x s, s≤N → Often (fun t => Outer t x 2 s) → Rich x 2 s 2
theorem restrict {k l : Nat} (f : FreePair l) (b : k≤l) : FreePair k :=
  fun x s p => f x s (Nat.le_trans p b)

def Ready (x n w s : Nat) := ∃ y, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧
    ∃ k m, n≤k ∧ k+3*m+3≤n+w ∧ Mark y k m

/-- A repeated suffix admits a recurrent completion avoiding any single
specified preceding pair. This works for both alignments of the pair. -/
theorem avoid {x p s : Nat} (a : FreePair (2*(p+2+s)))
    (o : Often (fun t => Outer t x (p+2) s)) (u v : Bool) :
    ∃ y, Rec y (p+2+s) ∧ Outer y x (p+2) s ∧
      (actual y (p+1)≠u ∨ actual y (p+2)≠v) := by
  obtain ⟨g,h,b⟩ := displaced_at (n:=p) (B:=2) (fun c => a c _ (by omega)) o
  have other : ∃ i, i<2 ∧ (actual (g i) (p+1)≠u ∨ actual (g i) (p+2)≠v) := by
    apply Classical.byContradiction
    intro no
    have eq (i : Nat) (l : i<2) : actual (g i) (p+1)=u ∧ actual (g i) (p+2)=v :=
      ⟨Classical.byContradiction (fun z => no ⟨i,l,Or.inl z⟩),
       Classical.byContradiction (fun z => no ⟨i,l,Or.inr z⟩)⟩
    have z : 0=1 := b 0 1 (by decide) (by decide) (by
      intro j l m
      rcases (show j=p ∨ j=p+1 by omega) with rfl|rfl
      · exact (eq _ (by decide)).1.trans (eq _ (by decide)).1.symm
      exact (eq _ (by decide)).2.trans (eq _ (by decide)).2.symm)
    omega
  obtain ⟨i,l,d⟩ := other
  obtain ⟨y,⟨w,e⟩,r⟩ := refine_box (h i l) (p+2+s)
  refine ⟨y,?_,w,?_⟩
  · intro A
    obtain ⟨z,m,_,q,_⟩ := r A
    exact ⟨z,m,q⟩
  rw [e p (by omega) (by omega),e (p+1) (by omega) (by omega)]
  exact d

private theorem pick {x p R : Nat} (a : FreePair (2*R))
    (o : Rec x R) (b : p+2≤R) (u v : Bool) :
    ∃ y, Rec y R ∧ (∀ i, p+2<i → i≤R → actual y i=actual x i) ∧
      (actual y (p+1)≠u ∨ actual y (p+2)≠v) := by
  have h : Often (fun t => Outer t x (p+2) (R-(p+2))) := by
    intro A
    obtain ⟨z,m,q⟩ := o A
    exact ⟨z,m,fun i l g => (q i (by omega)).symm⟩
  obtain ⟨y,r,e,z⟩ := avoid (restrict a (by omega)) h u v
  rw [show p+2+(R-(p+2))=R by omega] at r
  refine ⟨y,r,fun i l g => ?_,z⟩
  have d := e (i-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤i)] at d

private theorem entrance {x n w s : Nat} (a : FreePair (2*(n+w+s)))
    (o : Often (fun t => Outer t x (n+w) s)) (c : 4≤w) :
    ∃ y b, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧ n+w≤b+2 ∧ b≤n+w ∧
      actual y (b-1)=false ∧ actual y b=true := by
  let p := n+w-4
  have p4 : p+4=n+w := by unfold p;omega
  rw [←p4] at o ⊢
  obtain ⟨y,r,e,z⟩ := avoid (p:=p+2) (restrict a (by omega)) o false false
  obtain ⟨t,u,g,f⟩ := pick (p:=p) (restrict a (by omega)) r (by omega) true true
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

private theorem prolong {x n w s b : Nat} (a : FreePair (2*(n+w+s))) (f : ¬Ready x n w s)
    (hb : b≤n+w) (r : Nat) (u : n+2≤r) (l : r<b)
    (y : Nat) (v : Rec y (n+w+s)) (e : Outer y x (n+w) s)
    (z : ∀ i, r≤i → i≤b → actual y i=decide (i=b)) :
    ∃ t, Rec t (n+w+s) ∧ Outer t x (n+w) s ∧
      ∀ i, n+2≤i → i≤b → actual t i=decide (i=b) := by
  induction r using Nat.strongRecOn generalizing y with
  | ind r ih =>
    by_cases m : r=n+2
    · exact ⟨y,v,e,by rwa [←m]⟩
    obtain ⟨t,c,d,h⟩ := pick (p:=r-3) a v (by omega) true true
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
theorem corridor {x n w s : Nat} (a : FreePair (2*(n+w+s)))
    (o : Often (fun t => Outer t x (n+w) s)) (c : 5≤w) (f : ¬Ready x n w s) :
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
theorem island {x n w s r : Nat} (a : FreePair (2*(n+w+s)))
    (o : Often (fun t => Outer t x (n+w) s)) (b : 8≤r) (c : 2*r+16≤w)
    (f : ¬Ready x n w s) :
    ∃ y, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧
      ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m := by
  obtain ⟨z,h,g⟩ := refine_box o (n+w+s)
  have o' : Often (fun t => Outer t z (n+(w-7)) (7+s)) := by
    intro A
    obtain ⟨t,p,_,e,_⟩ := g A
    exact ⟨t,p,fun i l u => (e i (by omega)).symm⟩
  have pass (y : Nat) (e : Outer y z (n+(w-7)) (7+s)) : Outer y x (n+w) s :=
    fun i l u => (e i (by omega) (by omega)).trans (h i l u)
  have f' : ¬Ready z n (w-7) (7+s) := by
    rintro ⟨y,v,e,k,m,t,u,d⟩
    rw [show n+(w-7)+(7+s)=n+w+s by omega] at v
    exact f ⟨y,v,pass y e,k,m,t,by omega,d⟩
  obtain ⟨y,j,v,e,d,l,t⟩ := corridor (restrict a (by omega)) o' (by omega) f'
  rw [show n+(w-7)+(7+s)=n+w+s by omega] at v
  obtain ⟨k,m,l',u,d'⟩ := edge b (by omega : n+2+2*r≤j) t
  exact ⟨y,v,pass y e,k,m,by omega,by omega,d'⟩

end Ruliology.CellularAutomata.Rule30Orbit.Island

namespace Ruliology.CellularAutomata.Rule30Orbit.Packing
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
set_option maxHeartbeats 2700000

def Occ (x n s : Nat) := Often (fun t => Outer t x n s)

def Can (x n w s : Nat) := ∃ y, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧
  ∃ k m, n≤k ∧ k+3*m+3≤n+w ∧ Mark y k m

/-- In a block without an available present marker, place a marker
on a chosen later layer. The same exterior must be maintained. -/
def Fallback (M : Nat) := ∀ x n w s r, n+w+s≤M → Occ x (n+w) s → 8≤r → 2*r+16≤w → ¬Can x n w s →
  ∃ y, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧
    ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m

def Height (h : Nat) := ∃ R, Often (fun t => Ladder t R h)

theorem carry {x y k m n r : Nat} (a : Outer y x n r)
    (p : n≤k) (l : k+3*m+3≤n+r) (b : Mark x k m) : Mark y k m := by
  refine ⟨(a _ p (by omega)).trans b.1,fun j h => ?_,
    (a (k+3*m+2) (by omega) (by omega)).trans b.2.2⟩
  rw [show k+2+j=k+1+j+1 by omega]
  rw [a (k+1+j) (by omega) (by omega),show k+1+j+1=k+2+j by omega];exact b.2.1 j h

theorem leftOcc {y r n s : Nat} (f : Rec y r) (z : n+s≤r) : Occ y n s := by
  intro A
  obtain ⟨t,l,e⟩ := f A
  exact ⟨t,l,fun i _ j => (e _ (by omega)).symm⟩

/-- From the outermost subinterval towards the inside, appoint the
target layers in decreasing order. The delays leave a full light cone
inside each subinterval. -/
theorem occupy {x n h w s : Nat} (law : Fallback (n+h*w+s)) (size : 2*(8+h)+16≤w)
    (o : Occ x (n+h*w) s) (f : ¬Can x n (h*w) s) : Often (fun t => Ladder t (n+h*w) h) := by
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
      obtain ⟨y,ry,u,k,m,d,j,e⟩ := law _ _ _ _ (8+i) (by omega) ov (by omega) (by omega) sub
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
  obtain ⟨t,l,_,r⟩ := go h (by omega) x po (fun _ _ _ => rfl) A
  exact ⟨t+7+h,by omega,r⟩

end Ruliology.CellularAutomata.Rule30Orbit.Packing

namespace Ruliology.CellularAutomata.Rule30Orbit.PairLink
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
set_option maxHeartbeats 2400000

/-- Every recurrent strict-east prefix, of any width, admits arbitrarily
late visits differing in the next two center readings as a block. -/
def Split := ∀ w k, Rec w k → ∀ A, ∃ t u, A≤t ∧ A≤u ∧
  East w t k ∧ East w u k ∧ ¬ Word t u 2

private theorem common {x s : Nat} (o : Often (fun t => Outer t x 2 s))
    (z : ¬Rich x 2 s 2) :
    ∃ y A, ∀ t, A≤t → Outer t x 2 s → East y t 2 := by
  obtain ⟨y,v,f⟩ := refine_box o (2+s)
  have ry : Rec y (2+s) := by
    intro A
    obtain ⟨t,l,_,a,_⟩ := f A
    exact ⟨t,l,a⟩
  by_cases e : Often (fun t => Outer t x 2 s ∧ ¬East y t 2)
  · obtain ⟨w,⟨q,m⟩,r⟩ := refine_box e (2+s)
    have rw' : Rec w (2+s) := by
      intro A
      obtain ⟨t,l,_,a,_⟩ := r A
      exact ⟨t,l,a⟩
    apply False.elim
    apply z
    refine ⟨fun i => if i=0 then y else w,?_,?_⟩
    · intro i l
      rcases (show i=0 ∨ i=1 by omega) with h|h
      · subst i; exact ⟨ry,v⟩
      subst i;exact ⟨rw',q⟩
    intro i j l g a
    by_cases u : i=j
    · exact u
    rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (m a)
    exact False.elim (m (fun i b => (a i b).symm))
  obtain ⟨A,b⟩ := Classical.not_forall.mp e
  exact ⟨y,A,fun t l w => Classical.byContradiction (fun u => b ⟨t,l,w,u⟩)⟩

/-- Pull back the suffix two ticks. On a recurrent longer input prefix
each prescribed center block has a different pair of output bits. -/
theorem loads (f : Split) : Loads 2 2 := by
  intro x s o
  apply Classical.byContradiction
  intro z
  obtain ⟨y,A,m⟩ := common o z
  have fr : Often (fun t => Outer (t+2) x 2 s) := by
    intro B
    obtain ⟨u,l,b⟩ := o (B+2)
    exact ⟨u-2,by omega,by dsimp only; rwa [show u-2+2=u by omega]⟩
  obtain ⟨w,g,q⟩ := refine_box fr (s+4)
  have r : Rec w (s+4) := by
    intro B
    obtain ⟨u,l,_,b,_⟩ := q B
    exact ⟨u,l,b⟩
  have fixed (t : Nat) (l : A≤t) (e : East w t (s+4)) : East y (t+2) 2 := by
    apply m _ (by omega)
    have past : Outer t w 0 (s+2*2) := fun i _ h => (e i (by omega)).symm
    have b := ForkSuffix.suffix (h:=2) past
    exact fun i v u => (b i v u).trans (g i v u)
  obtain ⟨t,u,l,v,a,b,d⟩ := f w _ r A
  apply d
  exact (ForkSuffix.inject (n:=0) (x:=t) (y:=u) (h:=2)
    (fun i _ h => (a i (by omega)).symm.trans (b i (by omega)))
    (fun i h => (fixed t l a i h).symm.trans (fixed u v b i h))).2

/-- Failure of two-way extension fixes an entire two-bit center block
on all sufficiently late visits to one recurrent eastern cylinder. -/
theorem rigid (z : ¬Loads 2 2) :
    ∃ w k A, Rec w k ∧ ∀ t u, A≤t → A≤u →
      East w t k → East w u k → Word t u 2 := by
  apply Classical.byContradiction
  intro f
  apply z
  apply loads
  intro w k r A
  apply Classical.byContradiction
  intro b
  exact f ⟨w,k,A,r,fun t u l h e q => Classical.byContradiction (fun v => b ⟨t,u,l,h,e,q,v⟩)⟩

end Ruliology.CellularAutomata.Rule30Orbit.PairLink

namespace Ruliology.CellularAutomata.Rule30Orbit.Three
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
set_option maxHeartbeats 2400000

/-- A predicate on the two sites after n. -/
def PairAt (P : Bool → Bool → Bool) (x n : Nat) :=
  P (actual x (n+1)) (actual x (n+2)) = true

def nextTwo (P : Bool → Bool → Bool) :=
  ∀ a b c d e f : Bool, P a b=false → P c d=false → P e f=false →
    (a=c ∧ b=d) ∨ (a=e ∧ b=f) ∨ (c=e ∧ d=f)

theorem rightmost {x y j : Nat} (a : actual x (j+1)≠actual y (j+1))
    (u : Nat) (w : Outer x y (j+1) (2*u)) :
    actual (x+u) (j+u+1)≠actual (y+u) (j+u+1) := by
  induction u with
  | zero => exact a
  | succ u ih =>
    have b := ih (fun i k l => w i k (by omega))
    have v := suffix (x:=x) (y:=y) (n:=j+1) (s:=2) (h:=u)
      (fun i k l => w i k (by omega))
    intro e
    rw [←Nat.add_assoc x u,←Nat.add_assoc y u,actual_law,actual_law,←Nat.add_assoc j u,
      v (j+u+1) (by omega) (by omega),v (j+u+2) (by omega) (by omega)] at e
    exact b ((by decide : ∀ a b c d : Bool, rule a c d=rule b c d → a=b) _ _ _ _ e)

/-- Fix a recurrent exterior. At any appointed future time u, any two
of the four pair values contain an attainable one in the moving frame. -/
theorem choose_pair (f : Loads 2 3) {x n s : Nat}
    (o : Often (fun t => Outer t x (n+2) s)) (u : Nat) (l : 2*u≤s)
    (P : Bool → Bool → Bool) (hp : nextTwo P) :
    ∃ y, Outer y x (n+2) s ∧ Often (fun t => Outer t y n (2+s)) ∧ PairAt P (y+u) (n+u) := by
  obtain ⟨g,a,b⟩ := displaced f o
  have ex (i : Nat) : ∃ y, i<3 → (Outer y x (n+2) s ∧ Outer y (g i) n 2) ∧
      Often (fun t => Outer t y n (2+s)) := by
    by_cases r : i<3
    · obtain ⟨y,_,e,h⟩ := a i r 0
      refine ⟨y,fun _ => ⟨⟨e,h⟩,fun A => ?_⟩⟩
      obtain ⟨t,v,j,k⟩ := a i r A
      refine ⟨t,v,fun q m l => ?_⟩
      by_cases p : q<n+2
      · exact (k q m p).trans (h q m p).symm
      exact (j q (by omega) (by omega)).trans (e q (by omega) (by omega)).symm
    exact ⟨0,fun z => (r z).elim⟩
  let y i := Classical.choose (ex i)
  have e (i : Nat) (p : i<3) := Classical.choose_spec (ex i) p
  let A i := actual (y i+u) (n+u+1)
  let B i := actual (y i+u) (n+u+2)
  have sep (i j : Nat) (p : i<3) (q : j<3) (eq : A i=A j ∧ B i=B j) : i=j := by
    have r : Outer (y i) (y j) (n+2) s :=
      fun k h v => ((e i p).1.1 k h v).trans ((e j q).1.1 k h v).symm
    have z : actual (y i) (n+2)=actual (y j) (n+2) := by
      apply Classical.byContradiction
      intro ne
      apply rightmost (j:=n+1) ne u (fun k h v => r k h (by omega))
      rw [show n+1+u+1=n+u+2 by omega]
      exact eq.2
    have h : actual (y i) (n+1)=actual (y j) (n+1) := by
      apply Classical.byContradiction
      intro ne
      apply rightmost ne u _ eq.1
      intro k w v
      by_cases m : k=n+1
      · rw [m];exact z
      exact r _ (by omega) (by omega)
    apply b i j p q
    intro k v w
    rw [←(e i p).1.2 k v w,←(e j q).1.2 k v w]
    rcases (show k=n ∨ k=n+1 by omega) with m|m
    · rw [m];exact h
    · rw [m];exact z
  have win : ∃ i, i<3 ∧ P (A i) (B i)=true := by
    apply Classical.byContradiction
    intro no
    have bad (i : Nat) (r : i<3) := Bool.eq_false_iff.mpr
      (show P (A i) (B i)≠true from fun w => no ⟨i,r,w⟩)
    rcases hp _ _ _ _ _ _ (bad 0 (by decide)) (bad 1 (by decide)) (bad 2 (by decide)) with w|w|w
    · have := sep 0 1 (by decide) (by decide) w;omega
    · have := sep 0 2 (by decide) (by decide) w;omega
    · have := sep 1 2 (by decide) (by decide) w;omega
  obtain ⟨i,p,m⟩ := win
  exact ⟨y i,(e i p).1.1,(e i p).2,m⟩

end Ruliology.CellularAutomata.Rule30Orbit.Three

namespace Ruliology.CellularAutomata.Rule30Orbit.Packing
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
set_option maxHeartbeats 2200000

/-- With every recurrent exterior, a marker in the current window
suffices. Pull the exterior back one tick before asking for the next
marker. The new choice need not preserve anything further west. -/
theorem assemble {W M : Nat} (all : ∀ x n s, n+W+s≤M → Occ x (n+W) s → Can x n W s) (h : Nat) :
    ∃ R, R=h*(W+1) ∧ ∀ x s, R+s+h≤M → Occ x R s → Often (fun t => Outer t x R s ∧ Ladder t R h) := by
  induction h with
  | zero =>
    refine ⟨0,by simp,fun x s _ a A => ?_⟩
    obtain ⟨t,l,z⟩ := a A
    exact ⟨t,l,z,trivial⟩
  | succ h ih =>
    obtain ⟨R,eq,supply⟩ := ih
    refine ⟨R+1+W,by rw [Nat.succ_mul];omega,fun x s cap a => ?_⟩
    obtain ⟨y,recY,e,k,m,b,r,mark⟩ := all _ _ _ (by omega) a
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
    intro A
    obtain ⟨u,l,g,d⟩ := supply _ _ (by omega) t A
    have f : Outer (u+1) y (R+1) (W+s) :=
      fun i j k => (suffix (n:=R) (s:=W+s) (h:=1) g i j k).trans (p i j k)
    exact ⟨u+1,by omega,fun i j k => (f i (by omega) (by omega)).trans (e i j k),
      by omega,k,m,r,carry f b (by omega) mark,wider d (by omega)⟩

def width (h : Nat) := h*(h*(2*(8+h)+16)+2)

/-- The width bound is independent of the visiting ages. -/
theorem recurrent {h : Nat} (a : Fallback (width h)) :
    ∃ R, R≤width h ∧ Often (fun t => Ladder t R h) := by
  apply Classical.byContradiction
  intro no
  let W := h*(2*(8+h)+16)
  have all (x n s : Nat) (l : n+W+s≤width h) (o : Occ x (n+W) s) : Can x n W s := by
    have b : Fallback (n+W+s) := fun i j k u t m => a i j k u t (Nat.le_trans m l)
    exact Classical.byContradiction (fun f => no ⟨n+W,by omega,occupy b (Nat.le_refl _) o f⟩)
  obtain ⟨r,eq,f⟩ := assemble all h
  have z : Occ 0 r 0 := fun A => ⟨A,by omega,fun i j k => by omega⟩
  have bound : width h=r+h := by
    change h*(W+1+1)=r+h
    rw [Nat.mul_succ,eq]
  refine no ⟨r,by omega,fun A => ?_⟩
  obtain ⟨t,l,_,u⟩ := f _ _ (by omega) z A
  exact ⟨t,l,u⟩

/-- The height n+2 is needed at only one recurrent width. The second
occurrence needs a different initial pair, no particular center. -/
theorem conflict {n R : Nat} (A : Nat) (o : Often (fun t => Ladder t R (n+2)))
    (f : ∀ x, Occ x 2 (R-2) → Rich x 2 (R-2) 2) :
    ∃ x y, A≤x ∧ A≤y ∧ Ladder x R (n+2) ∧ Annulus.Rim x y 2 R ∧ ¬Read x y 2 := by
  have late : Often (fun t => A≤t ∧ Ladder t R (n+2)) := by
    intro B
    obtain ⟨t,l,r⟩ := o (A+B)
    exact ⟨t,by omega,by omega,r⟩
  obtain ⟨x,⟨old,lad⟩,v⟩ := refine_box late R
  have s : Occ x 2 (R-2) := by
    intro B
    obtain ⟨t,l,_,e,_⟩ := v B
    exact ⟨t,l,fun i j k => (e i (by omega)).symm⟩
  obtain ⟨g,w,u⟩ := f _ s
  have bad : ∃ i, i<2 ∧ ¬Read x (g i) 2 := by
    by_cases c : Read x (g 0) 2
    · refine ⟨1,by decide,fun e => ?_⟩
      have := u 0 1 (by decide) (by decide) (fun i l => (c i l).symm.trans (e i l))
      omega
    exact ⟨0,by decide,c⟩
  obtain ⟨i,b,z⟩ := bad
  obtain ⟨y,q,a⟩ := (w i b).1 A
  refine ⟨x,y,old,q,lad,?_,fun c => z (fun j p => (c j p).trans (a j (by omega)).symm)⟩
  intro t l h
  have r := (w i b).2 (t-1) (by omega) (by omega)
  have m := a (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at r m
  exact r.symm.trans m

end Ruliology.CellularAutomata.Rule30Orbit.Packing

namespace Ruliology.CellularAutomata.Rule30Orbit.Three
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
set_option maxHeartbeats 2400000

/-- Put a 010 marker on one appointed time layer using six new input
sites on the left of an arbitrary prescribed recurrent suffix. -/
theorem plant (f : Loads 2 3) {x n s : Nat} (o : Often (fun t => Outer t x (n+6) s))
    (u : Nat) (l : 2*u≤s) :
    ∃ y, Outer y x (n+6) s ∧ Often (fun t => Outer t y n (6+s)) ∧
      ∃ k, n+u≤k ∧ k+3≤n+u+6 ∧ Mark (y+u) k 0 := by
  obtain ⟨a,sa,oa,za⟩ := choose_pair (n:=n+4) f o u l (fun a _ => !a) (by unfold nextTwo;decide)
  obtain ⟨b,sb,ob,zb⟩ := choose_pair (n:=n+2) f oa u (by omega) (fun a b => xor a b)
      (by unfold nextTwo;decide)
  obtain ⟨c,sc,oc,zc⟩ := choose_pair (n:=n) f ob u (by omega) (fun _ b => !b)
      (by unfold nextTwo;decide)
  refine ⟨c,fun i j k => (sc i (by omega) (by omega)).trans
    ((sb i (by omega) (by omega)).trans (sa i j k)),?_,?_⟩
  · rw [show 6+s=2+(2+(2+s)) by omega];exact oc
  have hb := suffix (x:=c) (y:=b) (h:=u) (n:=n+2) (s:=2)
    (fun i j k => sc i j (by omega))
  have ha := suffix (x:=c) (y:=a) (h:=u) (n:=n+4) (s:=1)
    (fun i j k => (sc i (by omega) (by omega)).trans (sb i j (by omega)))
  unfold PairAt at za zb zc
  have r : actual (c+u) (n+u+5)=false := by
    rw [show n+u+5=n+4+u+1 by omega,ha _ (by omega) (by omega)]
    simpa using za
  have w : xor (actual (c+u) (n+u+3)) (actual (c+u) (n+u+4))=true := by
    rw [show n+u+3=n+2+u+1 by omega,show n+u+4=n+2+u+1+1 by omega,
        hb _ (by omega) (by omega),hb _ (by omega) (by omega)]
    exact zb
  have z : actual (c+u) (n+u+2)=false := by simpa using zc
  rcases (by decide : ∀ a b : Bool, xor a b=true →
    (a=true ∧ b=false) ∨ (a=false ∧ b=true)) _ _ w with q|q
  · refine ⟨n+u+1,by omega,by omega,z,?_,q.2⟩
    intro j b;rw [show j=0 by omega];exact q.1
  refine ⟨n+u+2,by omega,by omega,q.1,?_,r⟩
  intro j b; rw [show j=0 by omega];exact q.2

def Strip (x n u m : Nat) := ∀ i, i<m →
  ∃ k, n+u+7*i≤k ∧ k+3≤n+u+7*i+6 ∧ Mark (x+(u+i)) k 0

theorem shift {x y n u m : Nat} (w : Outer y x n (6*m+2*(u+m))) (a : Strip x n u m) :
    Strip y n u m := by
  intro i l
  obtain ⟨k,e,b,p,z,q⟩ := a i l
  have t := suffix (x:=y) (y:=x) (n:=n) (h:=u+i) (s:=6*m)
    (fun i j k => w i j (by omega))
  refine ⟨k,e,b,(t k (by omega) (by omega)).trans p,?_,(t (k+2) (by omega) (by omega)).trans q⟩
  intro j u
  rw [show j=0 by omega]
  exact (t (k+1) (by omega) (by omega)).trans (z 0 (by decide))

theorem strip (f : Loads 2 3) (m u n : Nat) :
    ∃ x, Often (fun t => Outer t x n (6*m+2*(u+m))) ∧ Strip x n u m := by
  induction m generalizing u n with
  | zero =>
    obtain ⟨x,_,o⟩ := refine_box (S:=fun _ => True) (fun A => ⟨A,by omega,trivial⟩) (n+(6*0+2*(u+0)))
    exact ⟨x,fun A => by
      obtain ⟨y,h,_,e,_⟩ := o A; exact ⟨y,h,fun i j k => (e i k).symm⟩,fun i h => by omega⟩
  | succ m ih =>
    obtain ⟨x,o,a⟩ := ih (u+1) (n+6)
    obtain ⟨y,v,w,k,j,z,g⟩ := plant f o u (by omega)
    refine ⟨y,?_,?_⟩
    · rw [show 6*(m+1)+2*(u+(m+1))=6+(6*m+2*(u+1+m)) by omega];exact w
    intro i b
    cases i with
    | zero => exact ⟨k,by omega,by omega,g⟩
    | succ i =>
      obtain ⟨l,p,r,s⟩ := shift v a i (by omega)
      exact ⟨l,by omega,by omega,by rw [show u+(i+1)=u+1+i by omega];exact s⟩

theorem ladder {x m : Nat} (l : 0<x) (z : Strip x 0 0 m) (r : Nat) (b : 7*m≤r) :
    Ladder (x+m-1) r m := by
  induction m generalizing r with
  | zero => trivial
  | succ m ih =>
    obtain ⟨k,u,v,t⟩ := z m (by omega)
    rw [show x+(m+1)-1=x+m by omega]
    rw [Nat.zero_add] at t
    exact ⟨by omega,k,0,by omega,t,ih (fun i l => z i (by omega)) k (by omega)⟩

theorem many (f : Loads 2 3) (m : Nat) : Often (fun t => Ladder t (7*m) m) := by
  obtain ⟨x,o,w⟩ := strip f m 0 0
  intro A
  obtain ⟨t,l,z⟩ := o (A+1)
  exact ⟨t+m-1,by omega,ladder (by omega) (shift z w) _ (by omega)⟩

end Ruliology.CellularAutomata.Rule30Orbit.Three

namespace Ruliology.CellularAutomata.Rule30Orbit.PairFreedom
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 2500000

/-- Only ages with exactly the same finite suffix from site +3 are
compared. Neither terminal center nor a prescribed pair is required. -/
def Split := ∀ x s, Occ x 2 s → ∀ A, ∃ y z, A≤y ∧ A≤z ∧
    Outer y x 2 s ∧ Outer z x 2 s ∧ ¬Read y z 2

def Divide (x s : Nat) := ∀ A, ∃ y z, A≤y ∧ A≤z ∧
    Outer y x 2 s ∧ Outer z x 2 s ∧ ¬Read y z 2

theorem two_at {x s : Nat} (o : Occ x 2 s) (p : Divide x s) : Rich x 2 s 2 := by
  obtain ⟨y,ey,oy⟩ := refine_box o (2+s)
  have ry : Rec y (2+s) := by
    intro A
    obtain ⟨t,u,_,a,_⟩ := oy A
    exact ⟨t,u,a⟩
  have other : Often (fun t => Outer t x 2 s ∧ ¬Read y t 2) := by
    intro A
    obtain ⟨a,b,u,v,e,f,z⟩ := p A
    by_cases l : Read y a 2
    · exact ⟨b,v,f,fun r => z (fun i h => (l i h).symm.trans (r i h))⟩
    exact ⟨a,u,e,l⟩
  obtain ⟨z,⟨ez,n⟩,oz⟩ := refine_box other (2+s)
  have rz : Rec z (2+s) := by
    intro A
    obtain ⟨t,u,_,a,_⟩ := oz A
    exact ⟨t,u,a⟩
  refine ⟨fun i => if i=0 then y else z,fun i _ => ?_,fun i j l u e => ?_⟩
  · dsimp only; split
    · exact ⟨ry,ey⟩
    exact ⟨rz,ez⟩
  dsimp only at e;split at e <;> split at e <;> try omega
  · exact False.elim (n e)
  exact False.elim (n (fun k h => (e k h).symm))

theorem two (a : Split) : Loads 2 2 :=
  fun x s o => two_at o (a x s o)

theorem enough {M : Nat} (a : Island.FreePair (2*M)) : Fallback M :=
  fun _ _ _ _ _ l o b c f => Island.island (Island.restrict a (by omega)) o b c f

theorem recurrent_ladders (p : Split) (n : Nat) : Height n := by
  obtain ⟨r,_,v⟩ := recurrent (h:=n) (enough (fun _ _ _ => two p _ _))
  exact ⟨r,v⟩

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


/-- One length suffices. Take a recurrent extension of a shorter
suffix, then apply the two-choice premise to the longer word. -/
theorem shorter {N : Nat} (f : ∀ x, Occ x 2 N → Divide x N) : Island.FreePair N := by
  intro x s l o
  obtain ⟨y,e,r⟩ := refine_box o (2+N)
  have a := f y (fun A => by
    obtain ⟨t,b,_,w,_⟩ := r A
    exact ⟨t,b,fun i j k => (w i k).symm⟩)
  apply two_at o
  intro A
  obtain ⟨u,v,b,c,p,q,z⟩ := a A
  exact ⟨u,v,b,c,fun i j k => (p i j (by omega)).trans (e i j k),
    fun i j k => (q i j (by omega)).trans (e i j k),z⟩

def limit (h : Nat) := 2*width (h+2)

/-- Uniform in the onset. The suffix is at +3 through +(N+2).
The threshold for its visits is not required to be uniform. -/
theorem fixed_pair {T h N : Nat} (p : 0<h) (q : Regular h T) (b : limit h≤N) :
    ∃ x A, Occ x 2 N ∧ ∀ y z, A≤y → A≤z → Outer y x 2 N → Outer z x 2 N → Read y z 2 := by
  apply Classical.byContradiction
  intro no
  have f : Island.FreePair N := by
    apply shorter
    intro x o A
    apply Classical.byContradiction
    intro z
    exact no ⟨x,A,o,fun y u l r a c => Classical.byContradiction (fun m => z ⟨y,u,l,r,a,c,m⟩)⟩
  unfold limit at b
  obtain ⟨R,w,o⟩ := recurrent (h:=h+2) (enough (Island.restrict f b))
  obtain ⟨x,y,l,r,m,e,d⟩ := conflict (T+h+2) o (fun i => f i _ (by omega))
  obtain ⟨_,_,u,v⟩ := Annulus.retreat p m e
  have z : Same (x-2) (y-2) := by
    apply aligned_past p q (by omega) (by omega)
    rw [show x-2-h=x-(h+2) by omega,show y-2-h=y-(h+2) by omega]
    exact u
  have len := Tight.minimum m
  exact d (fun i l => v (fun j _ => z j) i (by omega))

theorem problem1_of_pairs (a : Split) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨x,A,o,e⟩ := fixed_pair p q (Nat.le_refl _)
  obtain ⟨y,z,l,m,b,c,d⟩ := a _ _ o A
  exact d (e y z l m b c)

/-- A cofinal family of lengths is enough, and the observation at
the shorter lengths can be discarded. -/
theorem problem1_of_lengths (a : ∀ M, ∃ N, M≤N ∧ ∀ x, Occ x 2 N → Divide x N) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨N,b,f⟩ := a (limit h)
  obtain ⟨x,A,o,e⟩ := fixed_pair p q b
  obtain ⟨y,z,l,m,w,c,d⟩ := f _ o A
  exact d (e y z l m w c)

/-- The stronger three-choice hypothesis gives explicit linear widths. -/
theorem linear (p : Loads 2 3) (n : Nat) :
    Often (fun t => Ladder t (7*n) n) := Three.many p n

end Ruliology.CellularAutomata.Rule30Orbit.PairFreedom

namespace Ruliology.CellularAutomata.Rule30Orbit.Signals
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing

theorem problem1_of_loads (a : Loads 2 2) : Problem1 := by
  apply PairFreedom.problem1_of_pairs
  intro x s o A
  obtain ⟨g,w,z⟩ := a x s o
  obtain ⟨y,l,b⟩ := (w 0 (by decide)).1 A
  obtain ⟨v,u,c⟩ := (w 1 (by decide)).1 A
  refine ⟨y,v,l,u,fun i j k => (b i k).symm.trans ((w 0 (by decide)).2 i j k),
    fun i j k => (c i k).symm.trans ((w 1 (by decide)).2 i j k),fun q => ?_⟩
  have t : 0=1 := z 0 1 (by decide) (by decide)
    (fun i l => (b i (by omega)).trans ((q i l).trans (c i (by omega)).symm))
  omega

theorem problem1_of_two_ticks (a : PairLink.Split) : Problem1 :=
  problem1_of_loads (PairLink.loads a)

theorem pinned {T h : Nat} (l : 0<h) (q : Regular h T) :
    ∃ w k A, Rec w k ∧ ∀ t u, A≤t → A≤u → East w t k → East w u k → Word t u 2 :=
  PairLink.rigid (fun a => problem1_of_loads a ⟨T,h,l,q⟩)

end Ruliology.CellularAutomata.Rule30Orbit.Signals
