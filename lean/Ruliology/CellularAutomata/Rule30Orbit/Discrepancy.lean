module

public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry

/-!
# Rule 30 orbit comparisons — Discrepancy

Compare traces with flipping reference bits on arithmetic grids.
Characterize nonperiodicity by high agreement and apply the criterion
to differences of rows on the same orbit.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Phase
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity
set_option maxHeartbeats 1800000

def Split (f : Nat → Bool) (x y k : Nat) :=
    (∀ i, i<k → f (x+i)=f (y+i)) ∧ f (x+k)≠f (y+k)

def Event (f : Nat → Bool) (h r n : Nat) :=
    ∃ x y k, n≤x ∧ x+n<y ∧ n≤k ∧ (x+k)%h=r ∧ (y+k)%h=r ∧ Split f x y k

private theorem first {f : Nat → Bool} (ne : ¬EventuallyPeriodic f)
    {x y n : Nat} (lt : x<y) (same : ∀ i, i<n → f (x+i)=f (y+i)) :
    ∃ k, n≤k ∧ Split f x y k := by
  apply Classical.byContradiction
  intro no
  have agree (i : Nat) : f (x+i)=f (y+i) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases b : i<n
      · exact same i b
      · exact Classical.byContradiction (fun z => no ⟨i,by omega,ih,z⟩)
  apply ne
  refine ⟨x,y-x,by omega,fun t b => ?_⟩
  have a := agree (t-x)
  rw [show x+(t-x)=t by omega,show y+(t-x)=t+(y-x) by omega] at a
  exact a.symm

theorem at_scale {f : Nat → Bool} (ne : ¬EventuallyPeriodic f)
    {h : Nat} (hp : 0<h) (n : Nat) : ∃ r, r<h ∧ Event f h r n := by
  let age := fun i => n+i*((n+1)*h)
  obtain ⟨i,j,lt,_,e⟩ := pigeonhole n (fun i => seg f (age i) n)
    (fun i => seg_length _ _ _)
  have l : age i+n<age j := by
    have a := Nat.mul_le_mul_right ((n+1)*h) (Nat.succ_le_of_lt lt)
    have b := Nat.mul_le_mul_left (n+1) hp
    rw [Nat.succ_mul] at a
    unfold age;omega
  obtain ⟨k,u,v⟩ := first ne (by omega : age i<age j) ((seg_eq_iff _ _ _ _ _).mp e)
  refine ⟨_,Nat.mod_lt (age i+k) hp,age i,age j,k,by unfold age;omega,l,u,rfl,?_,v⟩
  unfold age
  rw [Nat.add_right_comm n (j*_ ) k,Nat.add_right_comm n (i*_) k,
    ←Nat.mul_assoc,←Nat.mul_assoc,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]

private theorem limited {f : Nat → Bool} {h : Nat} (b : Nat)
    (no : ∀ r, r<b → ¬∀ n, Event f h r n) :
    ∃ N, ∀ r, r<b → ¬Event f h r N := by
  induction b with
  | zero => exact ⟨0,by intros;omega⟩
  | succ b ih =>
    obtain ⟨N,u⟩ := ih (fun r a => no r (by omega))
    obtain ⟨M,v⟩ := Classical.not_forall.mp (no b (by omega))
    refine ⟨N+M,fun r l g => ?_⟩
    obtain ⟨x,y,k,a,c,d,p,q,w⟩ := g
    by_cases e : r=b
    · rw [e] at p q;exact v ⟨x,y,k,by omega,by omega,by omega,p,q,w⟩
    · exact u r (by omega) ⟨x,y,k,by omega,by omega,by omega,p,q,w⟩

/-- The residue is chosen once, before every requested length, minimum age
and minimum separation. The matched histories are contiguous. -/
theorem recurrent {f : Nat → Bool} (ne : ¬EventuallyPeriodic f)
    {h : Nat} (hp : 0<h) : ∃ r, r<h ∧ ∀ n, Event f h r n := by
  apply Classical.byContradiction
  intro a
  obtain ⟨N,u⟩ := limited (h:=h) (f:=f) h (fun r l g => a ⟨r,l,g⟩)
  obtain ⟨r,l,g⟩ := at_scale ne hp N
  exact u r l g

theorem exact_delay {f : Nat → Bool} {h r : Nat} (a : ∀ n, Event f h r n)
    (A D i : Nat) : ∃ x y, A≤x ∧ x+D<y ∧ x%h=r ∧ y%h=r ∧ Split f x y (i*h) := by
  obtain ⟨x,y,k,b,c,d,p,q,s,z⟩ := a (A+D+i*h)
  let j := k-i*h
  have e : j+i*h=k := by unfold j;omega
  have m (u : Nat) : (u+j)%h=(u+k)%h := by
    rw [←e,←Nat.add_assoc,Nat.add_mul_mod_self_right]
  refine ⟨x+j,y+j,by omega,by omega,(m _).trans p,(m _).trans q,?_,?_⟩
  · intro l u
    rw [Nat.add_assoc,Nat.add_assoc]
    exact s _ (by omega)
  · rwa [Nat.add_assoc,Nat.add_assoc,e]

end Ruliology.CellularAutomata.Rule30Orbit.Phase

namespace Ruliology.CellularAutomata.Rule30Orbit.Panel
open Rule30Jen Rule30Prize Rule30Diagonals Balance Clocks Phase
set_option maxHeartbeats 2000000
abbrev Pairs := List (Nat × Nat)
abbrev Data := Nat → Nat → Bool

def Spaced (h r D : Nat) : Nat → Pairs → Prop
  | _, [] => True
  | A, (x,y)::l => A≤x ∧ x+D<y ∧ x%h=r ∧ y%h=r ∧ Spaced h r D (y+D+1) l

def Pivot (F : Data) (x y k : Nat) :=
  (∀ i, i<k → F x i=F y i) ∧ F x k≠F y k

def Tri (F : Data) : Pairs → Prop
  | [] => True
  | (x,y)::l => Pivot F x y l.length ∧ Tri F l

def Select : Pairs → List Nat → Prop
  | [], [] => True
  | (x,y)::l, z::zs => (z=x ∨ z=y) ∧ Select l zs
  | _, _ => False

def read (F : Data) : List Nat → Nat → Bool
  | [], _ => false
  | x::l, i => xor (F x i) (read F l i)

def sample (f : Nat → Bool) (h : Nat) : Data := fun x i => f (x+i*h)

theorem select_size {l : Pairs} {js : List Nat} (s : Select l js) :
    js.length=l.length := by
  induction l generalizing js with
  | nil => cases js <;> simp_all [Select]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    cases js with
    | nil => contradiction
    | cons j js => simp only [List.length_cons,ih (js:=js) s.2]

theorem late {h r D A : Nat} {l : Pairs} {js : List Nat}
    (a : Spaced h r D A l) (b : Select l js) :
    ∀ j ∈ js, A≤j ∧ j%h=r := by
  induction l generalizing A js with
  | nil => cases js <;> simp_all [Select]
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    cases js with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨u,v,w,k,c⟩ := a
      obtain ⟨q,g⟩ := b
      intro j m
      rcases List.mem_cons.mp m with e|e
      · subst j
        rcases q with rfl|rfl
        · exact ⟨u,w⟩
        · exact ⟨by omega,k⟩
      · obtain ⟨p,q⟩ := ih c g j e
        exact ⟨by omega,q⟩

/-- The pairs are fixed before the requested word. Pick one age per pair. -/
theorem program {l : Pairs} {F : Data} (a : Tri F l) (w : Nat → Bool) :
    ∃ js, Select l js ∧ ∀ i, i<l.length → read F js i=w i := by
  induction l generalizing w with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨⟨eq,ne⟩,g⟩ := a
    obtain ⟨js,u,v⟩ := ih g (fun i => xor (F x i) (w i))
    have can : ∃ z, (z=x ∨ z=y) ∧ xor (F z l.length) (read F js l.length)=w l.length := by
      by_cases e : xor (F x l.length) (read F js l.length)=w l.length
      · exact ⟨x,.inl rfl,e⟩
      exact ⟨y,.inr rfl,(show ∀ a b c d : Bool, a≠b → xor a c≠d → xor b c=d by decide)
        _ _ _ _ ne e⟩
    obtain ⟨z,b,d⟩ := can
    refine ⟨z::js,⟨b,u⟩,?_⟩
    intro i m
    rw [read]
    by_cases e : i=l.length
    · rwa [e]
    have lt : i<l.length := by simp only [List.length_cons] at m;omega
    have q : F z i=F x i := by
      rcases b with rfl|rfl
      · rfl
      · exact (eq i lt).symm
    rw [q,v i lt]
    exact (show ∀ x y : Bool, xor x (xor x y)=y by decide) _ _

def Full (f : Nat → Bool) (h : Nat) : Pairs → Prop
  | [] => True
  | (x,y)::l => Split f x y (l.length*h) ∧ Full f h l

theorem build {f : Nat → Bool} {h r : Nat} (p : ∀ n, Event f h r n)
    (A D n : Nat) :
    ∃ l : Pairs, l.length=n ∧ Spaced h r D A l ∧ Full f h l := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,trivial⟩
  | succ n ih =>
    obtain ⟨x,y,b,c,d,e,g⟩ := exact_delay p A D n
    obtain ⟨l,u,v,w⟩ := ih (y+D+1)
    exact ⟨(x,y)::l,by simp [u],⟨b,c,d,e,v⟩,⟨by rwa [u],w⟩⟩

theorem triangle {f : Nat → Bool} {h : Nat} (hp : 0<h) {l : Pairs}
    (f0 : Full f h l) : Tri (sample f h) l := by
  induction l with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨⟨a,b⟩,c⟩ := f0
    exact ⟨⟨fun i t => a _ (Nat.mul_lt_mul_of_pos_right t hp),b⟩,ih c⟩

theorem universal {f : Nat → Bool} (ne : ¬EventuallyPeriodic f) {h : Nat} (hp : 0<h) :
    ∃ r, r<h ∧ ∀ A D n, ∃ l : Pairs, l.length=n ∧ Spaced h r D A l ∧
      Full f h l ∧ ∀ w : Nat → Bool, ∃ js, Select l js ∧ ∀ i, i<n → read (sample f h) js i=w i := by
  obtain ⟨r,q,p⟩ := recurrent ne hp
  refine ⟨r,q,fun A D n => ?_⟩
  obtain ⟨l,e,u,v⟩ := build p A D n
  exact ⟨l,e,u,v,by rw [←e];exact program (triangle hp v)⟩

end Ruliology.CellularAutomata.Rule30Orbit.Panel

namespace Ruliology.CellularAutomata.Rule30Orbit.Spectrum
open Rule30Jen Rule30Prize Rule30Diagonals Balance Clocks Phase Panel
set_option maxHeartbeats 2000000

/-- js contains absolute start ages. Column i reads at j+i*h for each j. -/
def score (f : Nat → Bool) (h d t : Nat) (js : List Nat) (i : Nat) : Int :=
    sign (R d (t+i*h)) (read (sample f h) js i)

/-- Each of the N time-shifted streams may be chosen from two alternatives
fixed in advance, all starts in a single residue class. -/
theorem saturate {f : Nat → Bool} (ne : ¬EventuallyPeriodic f) {h : Nat} (p : 0<h) :
    ∃ r, r<h ∧ ∀ A D n, ∃ l : Pairs, l.length=n ∧ Spaced h r D A l ∧
      ∀ d t, ∃ js, Select l js ∧ tally (score f h d t js) 0 n=n := by
  obtain ⟨r,b,q⟩ := universal ne p
  refine ⟨r,b,fun A D n => ?_⟩
  obtain ⟨l,e,u,_,v⟩ := q A D n
  refine ⟨l,e,u,fun d t => ?_⟩
  obtain ⟨js,g,z⟩ := v (fun i => R d (t+i*h))
  refine ⟨js,g,?_⟩
  suffices ∀ m : Nat, m≤n → tally (score f h d t js) 0 m=(m:Int) from this n (by omega)
  intro m
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    intro b
    rw [tally,ih (by omega),Nat.zero_add]
    unfold score
    rw [z _ (by omega)]
    simp [sign]

theorem periodic {f : Nat → Bool} {T v k : Nat}
    (per : ∀ t, T≤t → f (t+(2*k+1)*2^v)=f t)
    {h d : Nat} (p : 0<h) (g : Gap h d) (b : 2^v ∣ h)
    (js : List Nat) (late : ∀ j∈js, T≤j) (t a n : Nat) :
    -((2*k+1:Nat):Int)≤tally (score f h d t js) a n ∧
    tally (score f h d t js) a n≤((2*k+1:Nat):Int) := by
  apply bounded
  · intro i;unfold score sign;split <;> omega
  intro i
  have eq : read (sample f h) js (i+(2*k+1))=read (sample f h) js i := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have l := late j (by simp)
      rw [Panel.read,Panel.read,ih (fun j m => late _ (by simp [m]))]
      unfold sample
      obtain ⟨u,w⟩ := b
      rw [Nat.add_mul,←Nat.add_assoc,show (2*k+1)*h=u*((2*k+1)*2^v) by rw [w];ac_rfl,
        periodic_mul per _ _ (by omega)]
  unfold score
  rw [eq,Nat.add_mul,←Nat.add_assoc,toggle p g]
  exact (show ∀ x y : Bool, sign (!x) y= -sign x y by decide) _ _

def High (f : Nat → Bool) :=
    ∀ M : Nat, ∃ d js, Gap (2^M) d ∧ (∀ j∈js, M≤j) ∧
      List.length js=M+1 ∧ tally (score f (2^M) d d js) 0 (M+1)=((M+1:Nat):Int)

/-- At scale M use exactly M+1 streams, M+1 samples and just the dyadic stride.
Both the reference and the time offsets refer to genuine cells for f=center. -/
theorem iff_high (f : Nat → Bool) : ¬EventuallyPeriodic f ↔ High f := by
  constructor
  · intro ne M
    have b : 0<2^M := Nat.pow_pos (by decide)
    obtain ⟨d,_,_,g,_⟩ := transfer b (Nat.dvd_refl (2^M))
    obtain ⟨_,_,u⟩ := saturate ne b
    obtain ⟨l,e,a,v⟩ := u M M (M+1)
    obtain ⟨js,s,t⟩ := v d d
    exact ⟨d,js,g,fun j m => (Panel.late a s j m).1,(select_size s).trans e,t⟩
  · rintro w ⟨T,P,p,per⟩
    obtain ⟨v,k,e⟩ := oddpart P p
    rw [e] at per
    let M := T+v+2*k+1
    obtain ⟨d,js,g,a,_,t⟩ := w M
    have u := periodic per (Nat.pow_pos (by decide : 0<2) (n:=M)) g
      (Nat.pow_dvd_pow 2 (by unfold M;omega)) js
      (fun j b => Nat.le_trans (by unfold M;omega : T≤M) (a j b)) d 0 (M+1)
    unfold M at *
    omega

theorem target : Problem1 ↔ High center := iff_high center

end Ruliology.CellularAutomata.Rule30Orbit.Spectrum

namespace Ruliology.CellularAutomata.Rule30Orbit.Coupling
open Rule30Jen Rule30Prize Sight Black WestTree Phase Panel
set_option maxHeartbeats 2000000

def across (h : Nat) : Data := fun t i => orbit t (i*h+1)

theorem western {x y w : Nat} (s : Same x y) (v : Split a x y w) :
    splitAt orbit x y w := by
  have b (n : Nat) : low x n=low y n ↔ ∀ k, k<n → a (x+k)=a (y+k) := by
    apply Relay.view
    intro i _
    rw [Local.center_drive,Local.center_drive,s i,Nat.add_assoc x i 1,
      Nat.add_assoc y i 1,s (i+1)]
  apply (Black.fork_iff _ _ _).mp
  exact ⟨(b _).mpr v.1,fun z => v.2 ((b _).mp z w (by omega))⟩

theorem white {x y : Nat} (s : Same x y) (v : a x≠a y) : center x=false := by
  cases g : center x with
  | false => rfl
  | true =>
    have l : center y=true := (s 0).symm.trans g
    have h : (!a x)= (!a y) := (legal x g).symm.trans ((s 1).trans (legal y l))
    exact False.elim (v (by simpa using h))

theorem reflected {x y : Nat} (s : Same x y) (b : center x=false) :
    a x=a y ↔ e x=e y := by
  have l := s 1
  change rule (a x) (center x) (e x) = rule (a y) (center y) (e y) at l
  rw [b,show center y=false from (s 0).symm.trans b] at l
  exact (show ∀ i j k m : Bool, rule i false k=rule j false m →
    (i=j ↔ k=m) by decide) _ _ _ _ l

def Regular (h T : Nat) := ∀ t, T≤t → center (t+h)=center t

theorem aligned {h T r x y : Nat} (q : Regular h T)
    (u : T≤x) (v : T≤y) (i : x%h=r) (j : y%h=r) : Same x y := by
  intro k
  exact Residues.same (P:=h) (T:=T) q ⟨by omega,by omega,by rw [Nat.add_mod,Nat.add_mod y,i,j]⟩

def WhiteClass (h T r : Nat) := ∀ t, T≤t → t%h=r → center t=false

theorem joint {h T A r D : Nat} {l : Pairs} (hp : 0<h) (q : Regular h T)
    (u : T≤A) (b : WhiteClass h T r) (sp : Spaced h r D A l) (f : Full a h l) :
    Tri (sample e h) l ∧ Tri (across h) l := by
  induction l generalizing A with
  | nil => exact ⟨trivial,trivial⟩
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨v,c,d,g,z⟩ := sp
    obtain ⟨k,m⟩ := f
    have s := aligned q (by omega : T≤x) (by omega : T≤y) d g
    have w := western s k
    have rel (j : Nat) : sample a h x j=sample a h y j ↔ sample e h x j=sample e h y j := by
      apply reflected
      · intro n;rw [Nat.add_assoc,Nat.add_assoc,s (j*h+n)]
      · exact b _ (by omega) (by rw [Nat.add_mul_mod_self_right,d])
    obtain ⟨lt,ne⟩ := (triangle hp (l:=(x,y)::l) ⟨k,m⟩).1
    obtain ⟨i,j⟩ := ih (by omega : T≤y+D+1) z m
    exact ⟨⟨⟨fun t r => (rel t).mp (lt _ r),fun r => ne ((rel _).mpr r)⟩,i⟩,
      ⟨⟨fun t r => w.1 _ (Nat.mul_lt_mul_of_pos_right r hp),w.2⟩,j⟩⟩

def Common (h T : Nat) :=
  ∃ r, r<h ∧ WhiteClass h T r ∧ ∀ A D n, ∃ l : Pairs,
    l.length=n ∧ Spaced h r D A l ∧ Full a h l ∧
    Tri (sample a h) l ∧ Tri (sample e h) l ∧ Tri (across h) l

/-- At every putative period and every positive multiple, a fixed white
phase supports the same set of pivots for three different observations. -/
theorem necessary {h T : Nat} (hp : 0<h) (q : Regular h T) : Common h T := by
  have ne : ¬EventuallyPeriodic a := fun g =>
    not_adjacent (-1) g (show EventuallyPeriodic center from ⟨T,h,hp,q⟩)
  obtain ⟨r,j,v⟩ := recurrent ne hp
  have b : WhiteClass h T r := by
    obtain ⟨x,y,g,w,m,n,k⟩ := exact_delay v T 0 0
    have z := white (aligned q g (by omega : T≤y) m n) (by simpa using k.2)
    exact fun t u e => ((aligned q u g e m) 0).trans z
  refine ⟨r,j,b,fun A D n => ?_⟩
  obtain ⟨l,e,u,f⟩ := build v (T+A) D n
  have s : Spaced h r D A l := by
    cases l with
    | nil => trivial
    | cons p l =>
      obtain ⟨x,y⟩ := p
      exact ⟨by have := u.1;omega,u.2⟩
  exact ⟨l,e,s,f,triangle hp f,joint hp q (by omega : T≤T+A) b u f⟩

theorem problem1_of_missing (m : ∀ P, 0<P → ∀ T, ∃ h, 0<h ∧ P ∣ h ∧ ¬Common h T) :
    Problem1 := by
  rintro ⟨T,P,p,q⟩
  obtain ⟨h,b,⟨k,e⟩,z⟩ := m P p T
  apply z
  apply necessary b
  rw [e,Nat.mul_comm]
  exact periodic_mul q k

end Ruliology.CellularAutomata.Rule30Orbit.Coupling
