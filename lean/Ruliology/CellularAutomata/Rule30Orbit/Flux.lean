module

public import Ruliology.CellularAutomata.Rule30Orbit.Bands
public import Ruliology.CellularAutomata.Rule30Orbit.Discrepancy

/-!
# Rule 30 orbit comparisons — Flux

Use first disagreement and patch bounds to obtain comparison deadlines.
Group repeated events to extract recurring classes and schedule tests.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Flux
open Rule30Jen Rule30Prize Sight Black WestTree Phase Coupling AllAges
set_option maxHeartbeats 2400000

def E (x j t : Nat) := cell (x+t) (j:Int)

def First (x y j t : Nat) :=
  (∀ i, i<t → E x j i=E y j i) ∧ E x j t≠E y j t

/-- At a tick with a discrepancy on site j+1, the sites through
j have agreed through that tick. The right input differs while the center input is white. -/
def Gate (x y j t : Nat) :=
  (∀ i, i≤j → ∀ k, k≤t → E x i k=E y i k) ∧
  E x j t=false ∧ E x (j+1) t≠E y (j+1) t

private theorem least {P : Nat → Prop} {k : Nat} (u : P k) :
    ∃ t, t≤k ∧ P t ∧ ∀ i, i<t → ¬P i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : ∃ i, i<k ∧ P i
    · obtain ⟨i,l,w⟩ := b
      obtain ⟨t,h,v,a⟩ := ih i l w
      exact ⟨t,by omega,v,a⟩
    · exact ⟨k,by omega,u,fun i a c => b ⟨i,a,c⟩⟩

theorem inward {x y j k : Nat} (s : Gate x y j k)
    (init : E x (j+1) 0=E y (j+1) 0) :
    ∃ t, t<k ∧ Gate x y (j+1) t ∧ First x y (j+1) (t+1) := by
  obtain ⟨v,b,u,a⟩ := least (P:=fun i => E x (j+1) i≠E y (j+1) i) s.2.2
  cases v with
  | zero => exact False.elim (u init)
  | succ t =>
    have q (i : Nat) (l : i<t+1) : E x (j+1) i=E y (j+1) i :=
      Classical.byContradiction (a i l)
    refine ⟨t,by omega,⟨?_,?_⟩,q,u⟩
    · intro i l m n
      by_cases g : i≤j
      · exact s.1 i g m (by omega)
      rw [show i=j+1 by omega];exact q m (by omega)
    · have f := q t (by omega)
      have w := s.1 j (by omega) t (by omega)
      unfold E at *
      rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell,
        show ((↑(j+1:Nat):Int)-1)=(j:Int) by omega,←w,←f] at u
      exact (show ∀ a b c d : Bool, rule a b c≠rule a b d → b=false ∧ c≠d by decide)
        _ _ _ _ u

def Chain (x y n d : Nat) :=
  ∃ f : Nat → Nat, f 0=d ∧
    (∀ i, i≤n → i≤f 0 ∧ f i+i≤d ∧ Gate x y i (f i)) ∧
    (∀ i, i<n → f (i+1)<f i ∧ First x y (i+1) (f (i+1)+1))

theorem climb {x y d : Nat} (z : Gate x y 0 d) (n : Nat)
    (eq : ∀ j, j<n → E x (j+1) 0=E y (j+1) 0) : Chain x y n d := by
  induction n with
  | zero =>
    refine ⟨fun _ => d,rfl,?_,by intros;omega⟩
    intro i l;rw [show i=0 by omega];dsimp only;exact ⟨by omega,by omega,z⟩
  | succ n ih =>
    obtain ⟨f,r,b,w⟩ := ih (fun j l => eq j (by omega))
    obtain ⟨_,u,g⟩ := b n (by omega)
    obtain ⟨t,l,h,v⟩ := inward g (eq n (by omega))
    refine ⟨fun i => if i=n+1 then t else f i,by simpa,?_,?_⟩
    · intro i a
      dsimp only
      rw [ite_eq_right (by omega : 0≠n+1)]
      split
      · subst i;exact ⟨by omega,by omega,h⟩
      exact b _ (by omega)
    · intro i a
      dsimp only
      rw [ite_eq_right (by omega : i≠n+1)]
      by_cases a : i=n
      · subst i;rw [ite_eq_left rfl];exact ⟨l,v⟩
      rw [ite_eq_right (by omega)]
      exact w _ (by omega)

theorem impact {x y m : Nat} (s : Same x y) (lt : x<y) (b : endAt m≤y) :
    ∃ d, d+m<y ∧ Split a x y d ∧ splitAt orbit x y d ∧ Gate x y 0 d := by
  have var : ∃ t, a (x+t)≠a (y+t) := by
    apply Classical.byContradiction
    intro bad
    have per (f : Nat → Bool) (h : ∀ t, f (x+t)=f (y+t)) : EventuallyPeriodic f := by
      refine ⟨x,y-x,by omega,fun t u => ?_⟩
      have w := h (t-x)
      rw [show x+(t-x)=t by omega,show y+(t-x)=t+(y-x) by omega] at w
      exact w.symm
    exact not_adjacent (-1) (per a (fun t => Classical.byContradiction (fun z => bad ⟨t,z⟩)))
      (per center s)
  obtain ⟨t,h⟩ := var
  obtain ⟨d,_,u,g⟩ := least (P:=fun i => a (x+i)≠a (y+i)) h
  have sp : Split a x y d := ⟨fun i b => Classical.byContradiction (g i b),u⟩
  have z := western s sp
  have sd : Same (x+d) (y+d) := fun i => by rw [Nat.add_assoc,Nat.add_assoc,s (d+i)]
  have wh := white sd u
  refine ⟨d,?_,sp,z,⟨?_,wh,fun e => u ((reflected sd wh).mpr e)⟩⟩
  · obtain ⟨j,v,w,e⟩ := separates b lt
    by_cases h : j=y
    · rw [h,Int.sub_self] at e
      exact False.elim (e (s 0))
    apply Classical.byContradiction
    intro bad
    have k := z.1 (y-j-1) (by omega)
    unfold orbit at k
    rw [show -((↑(y-j-1+1:Nat)):Int)=(j:Int)-y by omega] at k
    exact e k
  · intro i l k _
    rw [show i=0 by omega];exact s k

/-- The first west difference is at d+1.  The east one is at n+1.
The first-loss times on 1..n decrease strictly outward. -/
def TwoSided (x y m n d : Nat) :=
    d+m<y ∧ n≤d ∧ Split a x y d ∧ splitAt orbit x y d ∧
    (∀ j, j<n → E x (j+1) 0=E y (j+1) 0) ∧
    E x (n+1) 0≠E y (n+1) 0 ∧ Chain x y n d

theorem cancellation {x y m : Nat} (s : Same x y) (lt : x<y) (b : endAt m≤y) :
    ∃ n d, TwoSided x y m n d := by
  obtain ⟨d,l,v,w,g⟩ := impact s lt b
  have a : ∃ j, j≤d ∧ E x (j+1) 0≠E y (j+1) 0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨f,h,u,_⟩ := climb g (d+1) (fun j z =>
      Classical.byContradiction (fun e => no ⟨j,by omega,e⟩))
    have := (u (d+1) (by omega)).1
    omega
  obtain ⟨j,u,e⟩ := a
  obtain ⟨n,c,r,q⟩ := least (P:=fun i => E x (i+1) 0≠E y (i+1) 0) e
  have eq : ∀ i, i<n → E x (i+1) 0=E y (i+1) 0 :=
    fun i h => Classical.byContradiction (q i h)
  exact ⟨n,d,l,by omega,v,w,eq,r,climb g n eq⟩

/-- At each phase, in every sufficiently late block of 2^N+1
successive period returns, two ages exhibit an ordered common-white
ladder of at least N+1 gates. Neither an assumed repeat on the west
nor any free-boundary input is needed. -/
theorem forced {h T : Nat} (hp : 0<h) (q : Regular h T)
    (N m A : Nat) (old : T≤A) (late : endAt m≤A) :
    ∃ i j n d, i<j ∧ j≤2^N ∧ N≤n ∧ TwoSided (A+i*h) (A+j*h) m n d := by
  let bits := fun i r => E (A+i*h) (r+1) 0
  let z := fun i => Rule30LeftUnbounded.code (bits i) N
  have coll : ∃ i j, i<j ∧ j≤2^N ∧ z i=z j := by
    apply Classical.byContradiction
    intro bad
    have a := Rule30LeftUnbounded.pigeonhole (2^N) (2^N+1) z
      (fun _ _ => Rule30LeftUnbounded.code_lt _ _)
      (fun i j hi hj e => by
        rcases Nat.lt_trichotomy i j with v|v|v
        · exact False.elim (bad ⟨i,j,v,by omega,e⟩)
        · exact v
        · exact False.elim (bad ⟨j,i,v,by omega,e.symm⟩))
    omega
  obtain ⟨i,j,a,b,c⟩ := coll
  have s := aligned (x:=A+i*h) (y:=A+j*h) (r:=A%h) q (by omega) (by omega)
    (by rw [Nat.add_mul_mod_self_right]) (by rw [Nat.add_mul_mod_self_right])
  have lt := Nat.mul_lt_mul_of_pos_right a hp
  obtain ⟨n,d,g⟩ := cancellation (m:=m) s (by omega) (by omega)
  refine ⟨i,j,n,d,a,b,?_,g⟩
  apply Classical.byContradiction
  intro v
  exact g.2.2.2.2.2.1 (Rule30LeftUnbounded.code_inj (bits i) (bits j) N c n (by omega))


private theorem calc4 (p q r a b c d : Bool) (w4 : d=false)
    (w3 : rule b c d=false)
    (w2 : rule (rule p a b) (rule a b c) (rule b c d)=false)
    (w1 : rule r (rule q (rule p a b) (rule a b c))
      (rule (rule p a b) (rule a b c) (rule b c d))=false)
    (z : p=true) : q=r := by
  subst d; subst p
  revert w3 w2 w1
  cases a <;> cases b <;> cases c <;> cases q <;> cases r <;> decide

/-- Four consecutive inward white gates constrain the trace at
the arrival site, independently of any earlier history. -/
theorem four {x t : Nat} (w4 : E x 4 t=false) (w3 : E x 3 (t+1)=false)
    (w2 : E x 2 (t+2)=false) (w1 : E x 1 (t+3)=false) (z : E x 0 t=true) :
    E x 0 (t+1)=E x 0 (t+2) :=
  calc4 (E x 0 t) (E x 0 (t+1)) (E x 0 (t+2))
    (E x 1 t) (E x 2 t) (E x 3 t) (E x 4 t) w4 w3 w2 w1 z

/-- A center history 101?0 or 110?0 forces a delay over strict
light speed whenever at least four eastern sites initially agree.
This includes every white phase of a repeated 011 tail. -/
theorem delay {x y n t : Nat} (ch : Chain x y n (t+4))
    (k : 4≤n) (b : E x 0 t=true) (u : E x 0 (t+1)≠E x 0 (t+2)) :
    n<t+4 := by
  obtain ⟨f,r,h,l⟩ := ch
  have lower (i : Nat) (v : i≤n) : n≤f i+i := by
    have step (j : Nat) (a : j≤n) : n≤f (n-j)+(n-j) := by
      induction j with
      | zero => rw [Nat.sub_zero];omega
      | succ j ih =>
        have q := (l (n-(j+1)) (by omega)).1
        rw [show n-(j+1)+1=n-j by omega] at q
        have := ih (by omega)
        omega
    simpa [Nat.sub_sub_self v] using step (n-i) (by omega)
  apply Classical.byContradiction
  intro no
  have whiteAt (i j : Nat) (v : i+j=4) : E x i (t+j)=false := by
    obtain ⟨_,z,g⟩ := h i (by omega)
    have := lower i (by omega)
    rw [←show f i=t+j by omega]
    exact g.2.1
  exact u (four (whiteAt 4 0 rfl) (whiteAt 3 1 rfl) (whiteAt 2 2 rfl)
    (whiteAt 1 3 rfl) b)

end Ruliology.CellularAutomata.Rule30Orbit.Flux

namespace Ruliology.CellularAutomata.Rule30Orbit.Cluster
open Rule30Jen Rule30Prize Sight Flux Phase
set_option maxHeartbeats 2200000

private theorem least {P : Nat → Prop} {k : Nat} (e : P k) :
    ∃ a, P a ∧ ∀ b, P b → a≤b := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases v : ∃ b, b<k ∧ P b
    · obtain ⟨b,l,w⟩ := v
      exact ih b l w
    exact ⟨k,e,fun b g => Nat.le_of_not_gt fun r => v ⟨b,r,g⟩⟩

def Copy (w : Nat → Bool) (k t a p : Nat) :=
    0<p ∧ p≤a ∧ a≤k ∧ ∀ i, i≤k → w (t+a-p+i)=w (t+a+i)

/-- In an aperiodic stream there are arbitrarily late windows whose first
k+1 positions all start different length-(k+1) words, in the same window. -/
theorem distinct {w : Nat → Bool} (ne : ¬EventuallyPeriodic w) (A k : Nat) :
    ∃ t, A≤t ∧ ∀ a p, ¬Copy w k t a p := by
  apply Classical.byContradiction
  intro no
  have full (t : Nat) (l : A≤t) : ∃ a p, Copy w k t a p := by
    apply Classical.byContradiction
    intro z
    exact no ⟨t,l,fun a p e => z ⟨a,p,e⟩⟩
  obtain ⟨a₀,p₀,o⟩ := full A (Nat.le_refl _)
  obtain ⟨a,⟨b,p,l,hp,pa,ak,g⟩,mn⟩ :=
    least (P:=fun a => ∃ b p, A≤b ∧ Copy w k b a p) (k:=a₀)
      ⟨A,p₀,Nat.le_refl _,o⟩
  apply ne
  refine ⟨b+a-p,p,hp,?_⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro late
    by_cases small : t≤b+a-p+k
    · have h := g (t-(b+a-p)) (by omega)
      rw [show b+a-p+(t-(b+a-p))=t by omega,show b+a+(t-(b+a-p))=t+p by omega] at h
      exact h.symm
    let u := t+p-k-a
    have z : b<u ∧ u+a+k=t+p := by unfold u;omega
    obtain ⟨d,q,h⟩ := full u (by omega)
    have ad := mn d ⟨u,q,by omega,h⟩
    obtain ⟨hq,e,r,c⟩ := h
    have tie (j : Nat) (lo : t≤j) (hi : j≤t+p) : w (j-q)=w j := by
      have v := c (j-(u+d)) (by omega)
      rwa [show u+d-q+(j-(u+d))=j-q by omega,show u+d+(j-(u+d))=j by omega] at v
    have m := ih (t-q) (by omega) (by omega)
    rw [show t-q+p=t+p-q by omega] at m
    exact (tie (t+p) (by omega) (by omega)).symm.trans (m.trans (tie t (by omega) (by omega)))

/-- At arbitrarily late ages, both the lag and the first two radii
are bounded by the same number, fixed before the age cutoff. -/
theorem bounded {h T : Nat} (hp : 0<h) (q : Coupling.Regular h T) (N A : Nat) :
    ∃ x p n d, A≤x ∧ T≤x ∧ 0<p ∧ h ∣ p ∧ p≤2^N*h ∧ N≤n ∧ n≤d ∧
      d≤2^N*h ∧ TwoSided x (x+p) 0 n d := by
  have ne : ¬EventuallyPeriodic a := fun s =>
    not_adjacent (-1) s (show EventuallyPeriodic center from ⟨T,h,hp,q⟩)
  obtain ⟨t,l,o⟩ := distinct ne (A+T+AllAges.endAt 0) (2^N*h)
  obtain ⟨i,j,n,d,r,u,v,e⟩ := forced hp q N 0 t (by omega) (by omega)
  have f := Nat.mul_lt_mul_of_pos_right r hp
  have g := Nat.mul_le_mul_right h u
  let p := (j-i)*h
  have m : i*h+p=j*h := by unfold p;rw [Nat.sub_mul];omega
  have d0 := e.2.1
  refine ⟨t+i*h,p,n,d,by omega,by omega,by omega,⟨j-i,Nat.mul_comm _ _⟩,
    by omega,v,d0,?_,?_⟩
  · apply Classical.byContradiction
    intro large
    apply o (j*h) p
    refine ⟨by omega,by omega,g,fun s b => ?_⟩
    rw [show t+j*h-p=t+i*h by omega]
    exact e.2.2.1.1 s (by omega)
  rwa [show t+i*h+p=t+j*h by omega]

private theorem select {q : Nat → Nat → Prop} (k : Nat)
    (every : ∀ A, ∃ i, i≤k ∧ ∃ x, A≤x ∧ q i x) :
    ∃ i, i≤k ∧ ∀ A, ∃ x, A≤x ∧ q i x := by
  induction k with
  | zero =>
    refine ⟨0,by omega,fun A => ?_⟩
    obtain ⟨i,u,e⟩ := every A
    rwa [show i=0 by omega] at e
  | succ k ih =>
    by_cases b : ∀ A, ∃ x, A≤x ∧ q (k+1) x
    · exact ⟨_,Nat.le_refl _,b⟩
    obtain ⟨A,z⟩ := Classical.not_forall.mp b
    have small (B : Nat) : ∃ i, i≤k ∧ ∃ x, B≤x ∧ q i x := by
      obtain ⟨i,u,x,l,g⟩ := every (A+B)
      by_cases e : i=k+1
      · subst i; exact False.elim (z ⟨x,by omega,g⟩)
      exact ⟨i,by omega,x,by omega,g⟩
    obtain ⟨i,l,v⟩ := ih small
    exact ⟨i,by omega,v⟩

def Good (h T N p n d x : Nat) :=
    T≤x ∧ 0<p ∧ h ∣ p ∧ N≤n ∧ n≤d ∧ TwoSided x (x+p) 0 n d

/-- The same three numbers work for all lower age cutoffs and for
every required margin inside both original light cones. -/
theorem recurring {h T : Nat} (hp : 0<h) (q : Coupling.Regular h T) (N : Nat) :
    ∃ p n d, 0<p ∧ h ∣ p ∧ p≤2^N*h ∧ N≤n ∧ n≤d ∧ d≤2^N*h ∧
      ∀ A m, ∃ x, T≤x ∧ A≤x ∧ d+m<x ∧ TwoSided x (x+p) m n d := by
  let k := 2^N*h
  obtain ⟨p,bp,P⟩ := select (q:=fun p x => ∃ n d, n≤k ∧ d≤k ∧ Good h T N p n d x) k
    (fun A => by
      obtain ⟨x,p,n,d,g,a,b,c,z,u,v,w,r⟩ := bounded hp q N A
      exact ⟨p,z,x,g,n,d,Nat.le_trans v w,w,a,b,c,u,v,r⟩)
  obtain ⟨n,_,Q⟩ := select (q:=fun n x => ∃ d, d≤k ∧ Good h T N p n d x) k
    (fun A => by
      obtain ⟨x,l,n,d,g,t,y⟩ := P A
      exact ⟨n,g,x,l,d,t,y⟩)
  obtain ⟨d,bd,R⟩ := select (q:=fun d x => Good h T N p n d x) k (fun A => by
    obtain ⟨x,l,d,g,y⟩ := Q A
    exact ⟨d,g,x,l,y⟩)
  obtain ⟨_,_,_,a,b,c,e,_⟩ := R 0
  refine ⟨p,n,d,a,b,bp,c,e,bd,fun A m => ?_⟩
  obtain ⟨x,l,u,_,_,_,_,v⟩ := R (A+m+d+1)
  exact ⟨x,u,by omega,by omega,by omega,v.2⟩

end Ruliology.CellularAutomata.Rule30Orbit.Cluster

namespace Ruliology.CellularAutomata.Rule30Orbit.Schedule
open Rule30Jen Rule30Prize Sight Flux Phase WestTree
set_option maxHeartbeats 2600000

def Event (k h N x y n d : Nat) :=
    x<y ∧ h ∣ y-x ∧ y-x≤k ∧ N≤n ∧ d≤2*k ∧ TwoSided x y 0 n d

/-- For every sufficiently large A, an ordered cancellation starts
at x in [A,2A+K]. Both starting ages, the delay and the lag are bounded. -/
theorem deadline {h T N A : Nat} (hp : 0<h) (q : Coupling.Regular h T)
    (old : T≤A) (late : AllAges.endAt 0≤A)
    (age : 2^(4*(2^N*h)+8)≤A) :
    ∃ x y n d, A≤x ∧ y≤2*A+2^N*h ∧ Event (2^N*h) h N x y n d := by
  let K := 2^N*h
  apply Classical.byContradiction
  intro no
  have repeatAt (t : Nat) (l : A≤t) (r : t≤2*A) :
      ∃ u v, t≤u ∧ u<v ∧ v≤t+K ∧ Same u v ∧
        ∀ i, i<2*K → a (u+i)=a (v+i) := by
    obtain ⟨i,j,n,d,e,b,s,w⟩ := forced hp q N 0 t (by omega) (by omega)
    have f := Nat.mul_lt_mul_of_pos_right e hp
    have g := Nat.mul_le_mul_right h b
    have c := Coupling.aligned (x:=t+i*h) (y:=t+j*h) (r:=t%h) q (by omega) (by omega)
      (by rw [Nat.add_mul_mod_self_right]) (by rw [Nat.add_mul_mod_self_right])
    have v : 2*K≤d := by
      apply Classical.byContradiction
      intro short
      apply no
      refine ⟨t+i*h,t+j*h,n,d,by omega,by omega,by omega,
        ⟨j-i,?_⟩,by omega,s,by unfold K at *;omega,w⟩
      rw [Nat.mul_comm h, Nat.sub_mul];omega
    exact ⟨t+i*h,t+j*h,by omega,by omega,by unfold K;omega,c,
      fun z b => w.2.2.1.1 _ (by omega)⟩
  obtain ⟨x,y,u,v,b,c,g⟩ := repeatAt A (by omega) (by omega)
  let p := y-x
  have lin : x+p=y ∧ 0<p ∧ p≤K := by unfold p;omega
  have dur : 2^(3*0+4*p+8)≤x := by
    apply Nat.le_trans _ (Nat.le_trans age u)
    apply Nat.pow_le_pow_right (by decide : 0<2)
    unfold K at lin;omega
  obtain ⟨i,s,bad⟩ := LogBand.window lin.2.1 dur
  have all (j : Nat) : j<x → a (x+j)=a (y+j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro z
      by_cases small : j<2*K
      · exact g j small
      let t := y+j-2*K
      have num : t+2*K=y+j ∧ A≤t ∧ t≤2*A := by unfold t;omega
      obtain ⟨r,s,l,m,o,_,h0⟩ := repeatAt t num.2.1 num.2.2
      let q := s-r
      have f (k : Nat) (l' : x+j≤k) (r' : k≤y+j) :
          a (k-q)=a k := by
        have eq := h0 (k-s) (by omega)
        rwa [show r+(k-s)=k-q by unfold q;omega,show s+(k-s)=k by omega] at eq
      have bound : 0<q ∧ q≤j := by unfold q;omega
      have eq := ih (j-q) (by omega) (by omega)
      rw [show x+(j-q)=x+j-q by omega,show y+(j-q)=y+j-q by omega] at eq
      exact (f _ (by omega) (by omega)).symm.trans (eq.trans (f _ (by omega) (by omega)))
  have r := c i
  have r' := all i (by omega)
  rw [show x+i+p=y+i by omega] at bad
  exact bad.elim (fun e => e r.symm) (fun e => e r'.symm)
end Ruliology.CellularAutomata.Rule30Orbit.Schedule

namespace Ruliology.CellularAutomata.Rule30Orbit.Schedule
open Rule30Jen Rule30Prize

theorem threshold : AllAges.endAt 0=20+2^88 := by decide

/-- This condition uses finite observations only at each selected A.
N can depend on both h and the proposed onset B. -/
def Misses :=
    ∀ h : Nat, 0<h → ∀ B : Nat, ∃ A N : Nat,
      B≤A ∧ 20+2^88≤A ∧ 2^(4*(2^N*h)+8)≤A ∧
        ¬∃ x y n d, A≤x ∧ y≤2*A+2^N*h ∧ Event (2^N*h) h N x y n d

theorem problem1_of_misses (f : Misses) : Problem1 := by
  rintro ⟨T,h,hp,q⟩
  obtain ⟨A,N,l,s,b,z⟩ := f h hp T
  rw [←threshold] at s
  exact z (deadline (N:=N) hp q l s b)

end Ruliology.CellularAutomata.Rule30Orbit.Schedule
