module

public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Gate

Count repeated markers in rounds of a driven western row. Translate the
resulting deficit into a time bound for premature tile repetitions.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Rounds
set_option maxHeartbeats 2400000
variable {α : Type} {w : Nat → α}

/-- A length-n copy at second start b and lag p. -/
def Repeat (w : Nat → α) (n b p : Nat) :=
  0<p ∧ p≤b ∧ ∀ i, b≤i → i<b+n → w (i-p)=w i

def Peak (w : Nat → α) (n b p : Nat) :=
  Repeat w n b p ∧ w (b+n-p)≠w (b+n)

def Edge (w : Nat → α) (M : Nat) :=
  ∀ n b p, M≤2*n → Repeat w n b p → n≤b

def Packed (w : Nat → α) (M : Nat) :=
  ∀ k, M≤k → k≤2*M → ∃ b p, 250*b≤309*k ∧ Repeat w (k+1) b p

private theorem maxPick {P : Nat → Prop} {x t : Nat}
    (existsP : P x) (cap : ∀ y, P y → y≤t) :
    ∃ y, P y ∧ ∀ v, P v → v≤y := by
  suffices ∀ d v, P v → v+d=t → ∃ y, P y ∧ ∀ u, P u → u≤y from
    this (t-x) x existsP (by have := cap x existsP; omega)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v h e
    by_cases r : ∃ j, v<j ∧ P j
    · obtain ⟨j,l,f⟩ := r
      have c := cap j f
      exact ih (t-j) (by omega) j f (by omega)
    exact ⟨v,h,fun u hu => Nat.le_of_not_gt fun z => r ⟨u,z,hu⟩⟩

private theorem choose {M k bound : Nat} (h : Edge w M) (l : M≤k)
    (r : ∃ b p, b≤bound ∧ Repeat w (k+1) b p) :
    ∃ n b p, k<n ∧ n≤b ∧ b≤bound ∧ Peak w n b p ∧
      ∀ B P, Repeat w (n+1) B P → b<B := by
  let Q := fun n => k<n ∧ ∃ b p, b≤bound ∧ Repeat w n b p
  have z : Q (k+1) := ⟨by omega,r⟩
  have cap (y : Nat) (s : Q y) : y≤bound := by
    obtain ⟨t,b,p,a,e⟩ := s
    have := h _ _ _ (by omega) e
    omega
  obtain ⟨n,⟨t,b,p,a,e⟩,last⟩ := maxPick z cap
  have ord (B P : Nat) (f : Repeat w (n+1) B P) : b<B := by
    apply Nat.lt_of_not_ge
    intro small
    have z := last (n+1) ⟨by omega,B,P,by omega,f⟩
    omega
  refine ⟨n,b,p,t,h _ _ _ (by omega) e,a,⟨e,?_⟩,ord⟩
  intro eq
  have r : Repeat w (n+1) b p := by
    refine ⟨e.1,e.2.1,fun i a d => ?_⟩
    by_cases s : i=b+n
    · rwa [s]
    exact e.2.2 i a (by omega)
  exact Nat.lt_irrefl _ (ord b p r)

private theorem step {M k : Nat} (h : Edge w M) (all : Packed w M)
    (l : M≤k) (r : k≤2*M) :
    ∃ n b p, k<n ∧ n≤b ∧ 250*b≤309*k ∧ Peak w n b p ∧
      ∀ B P, Repeat w (n+1) B P → b<B := by
  obtain ⟨n,b,p,t,u,v,e,f⟩ :=
    choose h l (bound:=309*k/250) (by obtain ⟨b,p,l,r⟩ := all k l r;exact ⟨b,p,by omega,r⟩)
  exact ⟨n,b,p,t,u,by omega,e,f⟩

private theorem trim {n b p m : Nat} (e : Repeat w n b p) (l : m≤n) :
    Repeat w m b p := ⟨e.1,e.2.1,fun i u v => e.2.2 i u (by omega)⟩

/-- Overlap gives a copy earlier, shifted by the smaller lag. -/
private theorem overlap {M n b p m c q : Nat} (edge : Edge w M)
    (first : Peak w n b p) (next : Peak w m c q)
    (l : M≤n) (k : n≤b) (r : b<c) (a : n<m) (t : 2*c≤3*n) :
    p+n+b≤2*c ∨ q+n+b≤2*c := by
  have u := first.1
  have v := next.1
  obtain ⟨p0,pb,old⟩ := u
  obtain ⟨q0,qc,new⟩ := v
  have ne : p≠q := by
    rintro rfl
    exact first.2 (new (b+n) (by omega) (by omega))
  let L := n+b-c
  have ov (i : Nat) (f : c≤i) (e : i<b+n) : w (i-p)=w (i-q) :=
    (old i (by omega) e).trans (new i f (by omega)).symm
  rcases Nat.lt_or_gt_of_ne ne with g|g
  · have back : Repeat w L (c-p) (q-p) := by
      refine ⟨by omega,by omega,?_⟩
      intro i x y
      have o := ov (i+p) (by omega) (by unfold L at *;omega)
      rwa [show i+p-p=i by omega,show i+p-q=i-(q-p) by omega,eq_comm] at o
    have := edge _ _ _ (by unfold L;omega) back
    left; unfold L at *;omega
  · have back : Repeat w L (c-q) (p-q) := by
      refine ⟨by omega,by omega,?_⟩
      intro i x y
      have o := ov (i+q) (by omega) (by unfold L at *;omega)
      rwa [show i+q-q=i by omega,show i+q-p=i-(p-q) by omega] at o
    have := edge _ _ _ (by unfold L;omega) back
    right; unfold L at *;omega

private theorem small {M n b p m c q : Nat} (edge : Edge w M)
    (first : Peak w n b p) (next : Peak w m c q)
    (l : M≤n) (k : n≤b) (r : b<c) (a : n<m) (t : 250*c≤309*n) :
    250*p≤118*n ∨ 250*q≤118*n := by
  have := overlap edge first next l k r a (by omega)
  omega

/-- At a split, subtracting the two lags in opposite orders cannot agree. -/
private theorem conflict {n b p m c q : Nat}
    (first : Peak w n b p) (next : Peak w m c q)
    (l : b<c) (r : n<m) (f : c+p≤b+n) (g : q≤n) : False := by
  obtain ⟨⟨u,_,one⟩,ne⟩ := first
  obtain ⟨⟨v,_,two⟩,_⟩ := next
  have x := two (b+n-p) (by omega) (by omega)
  have y := one (b+n-q) (by omega) (by omega)
  have z := two (b+n) (by omega) (by omega)
  rw [show b+n-p-q=b+n-q-p by omega] at x
  exact ne (x.symm.trans (y.trans z))

private theorem slide {M n b p m c q s d u : Nat} (edge : Edge w M)
    (first : Peak w n b p) (next : Peak w m c q) (last : Peak w s d u)
    (l : M≤n) (k : n≤b) (r : b<c) (a : n<m) (t : 250*c≤309*n)
    (j : m≤c) (r' : c<d) (a' : m<s) (t' : 250*d≤309*m)
    (w0 : 250*p≤118*n) : False := by
  rcases small edge next last (by omega) j r' a' t' with z|z
  · exact conflict first next r a (by omega) (by omega)
  · exact conflict first last (by omega) (by omega) (by omega) (by omega)

/-- Any sufficiently fresh stream has a long duplicate-free initial segment at
some width between M+1 and 2M+1. No finite-alphabet assumption is needed. -/
theorem block {M : Nat} (edge : Edge w M) :
    ∃ k, M≤k ∧ k≤2*M ∧ ∀ b p, 250*b≤309*k → ¬Repeat w (k+1) b p := by
  apply Classical.byContradiction
  intro no
  have all : Packed w M := by
    intro k l t
    apply Classical.byContradiction
    intro x
    exact no ⟨k,l,t,fun b p z r => x ⟨b,p,z,r⟩⟩
  obtain ⟨n,b,p,hn,nb,zb,f,o⟩ := step edge all (k:=M) (by omega) (by omega)
  obtain ⟨m,c,q,hm,mc,zc,g,o'⟩ := step edge all (k:=n) (by omega) (by omega)
  have bc := o c q (trim g.1 (by omega))
  obtain ⟨s,d,u,hs,sd,zd,i,o''⟩ := step edge all (k:=m) (by omega) (by omega)
  have cd := o' d u (trim i.1 (by omega))
  rcases small edge f g (by omega) nb bc hm zc with e|e
  · exact slide edge f g i (by omega) nb bc hm zc mc cd hs zd e
  obtain ⟨a,v,r,ha,_,zv,j,_⟩ := step edge all (k:=s) (by omega) (by omega)
  have dv := o'' v r (trim j.1 (by omega))
  exact slide edge g i j (by omega) mc cd hs zd sd dv ha zv (by omega)



/-- The second lag at a short jump may be charged against the *preceding*
length. The constants use (12599/10000)^3 < 2. -/
private theorem squeeze {M n b p m c q s d u : Nat} (edge : Edge w M)
    (first : Peak w n b p) (next : Peak w m c q) (last : Peak w s d u)
    (l : M≤n) (k : n≤b) (r : b<c) (a : n<m) (t : 10000*c≤12599*n)
    (j : m≤c) (r' : c<d) (a' : m<s) (t' : 10000*d≤12599*m)
    (w0 : 12599*p≤5198*b) : False := by
  rcases overlap edge next last (by omega) j r' a' (by omega) with z|z
  · exact conflict first next r a (by omega) (by omega)
  · exact conflict first last (by omega) (by omega) (by omega) (by omega)

theorem triple {M : Nat} (edge : Edge w M) :
    ∃ k, M≤k ∧ k≤3*M ∧ ∀ b p, 10000*b≤12599*k → ¬Repeat w (k+1) b p := by
  apply Classical.byContradiction
  intro no
  have go (k : Nat) (l : M≤k) (r : k≤3*M) :
      ∃ n b p, k<n ∧ n≤b ∧ 10000*b≤12599*k ∧ Peak w n b p ∧
        ∀ B P, Repeat w (n+1) B P → b<B := by
    have seed : ∃ b p, b≤12599*k/10000 ∧ Repeat w (k+1) b p := by
      apply Classical.byContradiction
      intro x
      exact no ⟨k,l,r,fun b p z h => x ⟨b,p,by omega,h⟩⟩
    obtain ⟨n,b,p,t,u,v,e,f⟩ := choose edge l seed
    exact ⟨n,b,p,t,u,by omega,e,f⟩
  obtain ⟨n,b,p,hn,nb,zb,f,o⟩ := go M (by omega) (by omega)
  obtain ⟨m,c,q,hm,mc,zc,g,o'⟩ := go n (by omega) (by omega)
  have bc := o c q (trim g.1 (by omega))
  obtain ⟨s,d,u,hs,sd,zd,i,o''⟩ := go m (by omega) (by omega)
  have cd := o' d u (trim i.1 (by omega))
  obtain ⟨a,v,r,ha,av,zv,j,o₃⟩ := go s (by omega) (by omega)
  have dv := o'' v r (trim j.1 (by omega))
  by_cases e : 12599*q≤5198*c
  · exact squeeze edge g i j (by omega) mc cd hs zd sd dv ha zv e
  obtain ⟨y,z,w',hy,_,zz,k,_⟩ := go a (by omega) (by omega)
  have vz := o₃ z w' (trim k.1 (by omega))
  rcases overlap edge f g (by omega) nb bc hm (by omega) with t|t
  · have big : n<q := Nat.lt_of_not_ge (fun h => conflict f g bc hm (by omega) h)
    have small := overlap edge g i (by omega) mc cd hs (by omega)
    exact squeeze edge i j k (by omega) sd dv ha zv av vz hy zz (by omega)
  · omega

end Ruliology.CellularAutomata.Rule30Orbit.Rounds

namespace Ruliology.CellularAutomata.Rule30Orbit.GateGrowth
open Rule30Jen Rule30Prize Rule30MaskedJen Rounds
set_option maxHeartbeats 1400000

variable {α : Type}

/-- The initial offset A lets the moving edge get a head start. Allow that
many extra symbols of observation in each sampled window. -/
def DistinctAt (w : Nat → α) (A h k B : Nat) :=
  ∀ i j, i<j → j≤B →
    ∃ t, t<A+(k+1)*h ∧ w (A+i*h+t)≠w (A+j*h+t)

def Separate (w : Nat → α) (A h k : Nat) := DistinctAt w A h k (309*k/250)

def Guard (w : Nat → α) (A h : Nat) :=
  ∀ i j, i<j → (∀ t, t≤A+j*h → w (A+i*h+t)=w (A+j*h+t)) → False

private def blockAt (w : Nat → α) (A h i : Nat) : Fin (A+h) → α :=
  fun d => w (A+i*h+d.val)

private theorem flatten {A h i j n : Nat} {w : Nat → α}
    (matchAt : ∀ a, a<n+1 → blockAt w A h (i+a)=blockAt w A h (j+a))
    (t : Nat) (l : t<A+(n+1)*h) : w (A+i*h+t)=w (A+j*h+t) := by
  induction n with
  | zero =>
    have u := matchAt 0 (by omega)
    simp only [Nat.zero_add,Nat.add_zero,Nat.one_mul] at l u
    exact congrFun u ⟨t,l⟩
  | succ n ih =>
    by_cases g : t<A+(n+1)*h
    · exact ih (fun a b => matchAt a (by omega)) g
    rw [Nat.succ_mul] at l
    let s : Fin (A+h) := ⟨t-(n+1)*h,by omega⟩
    have y := congrFun (matchAt (n+1) (by omega)) s
    simp only [blockAt,s,Nat.add_mul] at y
    simp only [Nat.add_mul] at g l ⊢
    rw [show A+(i*h+(n*h+1*h))+(t-(n*h+1*h))=A+i*h+t by omega,
        show A+(j*h+(n*h+1*h))+(t-(n*h+1*h))=A+j*h+t by omega] at y
    exact y

private theorem avoid {A h : Nat} {w : Nat → α} (hp : 0<h) (guard : Guard w A h)
    (M : Nat) : Edge (blockAt w A h) M := by
    rintro n b p _ ⟨l,r,g⟩
    apply Nat.le_of_not_gt
    intro big
    have aligned : ∀ a, a<b+1 → blockAt w A h (b-p+a)=blockAt w A h (b+a) := by
      intro a e
      rw [show b-p+a=b+a-p by omega]
      exact g _ (by omega) (by omega)
    apply guard (b-p) b (by omega)
    intro t f
    exact flatten aligned t (by rw [Nat.succ_mul];omega)


private theorem transfer {w : Nat → α} {A h k B : Nat}
    (v : ∀ b p, b≤B → ¬Repeat (blockAt w A h) (k+1) b p) : DistinctAt w A h k B := by
  intro i j lt cap
  apply Classical.byContradiction
  intro bad
  apply v j (j-i) cap
  refine ⟨by omega,by omega,?_⟩
  intro a l r
  funext s
  have e : a=j+(a-j) := by omega
  have z : a-(j-i)=i+(a-j) := by omega
  have size := Nat.mul_le_mul_right h (show a-j≤k by omega)
  have q := s.isLt
  have eq : w (A+i*h+((a-j)*h+s.val)) = w (A+j*h+((a-j)*h+s.val)) :=
    Classical.byContradiction fun x => bad ⟨_,by rw [Nat.succ_mul];omega,x⟩
  unfold blockAt
  rw [z,show a*h=j*h+(a-j)*h by exact (congrArg (· * h) e).trans (Nat.add_mul _ _ _),
    Nat.add_mul]
  simpa only [Nat.add_assoc] using eq

theorem expansion {A h : Nat} {w : Nat → α} (hp : 0<h) (guard : Guard w A h)
    (M : Nat) : ∃ k, M≤k ∧ k≤2*M ∧ Separate w A h k := by
  obtain ⟨k,z,u,v⟩ := block (avoid hp guard M)
  exact ⟨k,z,u,transfer (fun b p t => v b p (by omega))⟩

theorem expansion_three {A h : Nat} {w : Nat → α} (hp : 0<h) (guard : Guard w A h)
    (M : Nat) : ∃ k, M≤k ∧ k≤3*M ∧ DistinctAt w A h k (12599*k/10000) := by
  obtain ⟨k,z,u,v⟩ := triple (avoid hp guard M)
  exact ⟨k,z,u,transfer (fun b p t => v b p (by omega))⟩

def record (t : Nat) := (center t, orCol 0 t)

/-- The paired observations are unconditionally separated on all grids. -/
private theorem trueEdge (A : Nat) {h : Nat} (hp : 0<h) :
    Guard record A h := by
  intro i j l matchAt
  have lt := Nat.mul_lt_mul_of_pos_right l hp
  apply window_jen (t₁:=A+i*h) (t₂:=A+j*h) (by omega)
  · exact fun t le => congrArg Prod.fst (matchAt t le)
  · exact fun t le => congrArg Prod.snd (matchAt t (by omega))

theorem singleton (A M : Nat) {h : Nat} (hp : 0<h) :
    ∃ k, M≤k ∧ k≤2*M ∧ Separate record A h k :=
  expansion hp (trueEdge A hp) M

theorem singleton_three (A M : Nat) {h : Nat} (hp : 0<h) :
    ∃ k, M≤k ∧ k≤3*M ∧ DistinctAt record A h k (12599*k/10000) :=
  expansion_three hp (trueEdge A hp) M

theorem same {h T A : Nat} (q : ∀ t, T≤t → center (t+h)=center t)
    (old : T≤A) (i j t : Nat) :
    center (A+i*h+t)=center (A+j*h+t) := by
  rw [show A+i*h+t=A+t+i*h by omega,show A+j*h+t=A+t+j*h by omega,
    periodic_mul q i (A+t) (by omega),periodic_mul q j (A+t) (by omega)]

/-- Under a center period the witnesses are all simultaneous differences at
both adjacent cells through white. The width k works for every tested pair. -/
theorem clashes {h T A : Nat} (hp : 0<h) (q : ∀ t, T≤t → center (t+h)=center t)
    (old : T≤A) (M : Nat) :
    ∃ k, M≤k ∧ k≤2*M ∧ ∀ i j, i<j → 250*j≤309*k →
      ∃ t, t<A+(k+1)*h ∧ center (A+i*h+t)=false ∧
        cell (A+i*h+t) (-1)≠cell (A+j*h+t) (-1) ∧
        cell (A+i*h+t) 1≠cell (A+j*h+t) 1 := by
  obtain ⟨k,l,u,m⟩ := singleton A M hp
  refine ⟨k,l,u,?_⟩
  intro i j s z
  obtain ⟨t,b,w⟩ := m _ _ s (by omega)
  have c := same q old i j t
  have e : orCol 0 (A+i*h+t) ≠ orCol 0 (A+j*h+t) :=
    fun h => w (Prod.ext c h)
  refine ⟨t,b,?_,?_,?_⟩
  · cases y : center (A+i*h+t)
    · rfl
    have g : center (A+j*h+t)=true := c.symm.trans y
    unfold center at y g
    exact False.elim (e (by simp [orCol,y,g]))
  · have r := same q old i j (t+1)
    unfold center at r
    rw [←Nat.add_assoc,←Nat.add_assoc (A+j*h)] at r
    have x := cell_left' (A+i*h+t) 0
    have y := cell_left' (A+j*h+t) 0
    rw [r] at x
    intro eq
    exact e ((show ∀ a b c : Bool, xor a b=xor a c → b=c by decide)
      _ _ _ (x.symm.trans (eq.trans y)))
  · intro g
    unfold center at c
    exact e (by simp [orCol,c,g])

theorem masked {h T A : Nat} (hp : 0<h) (q : ∀ t, T≤t → center (t+h)=center t)
    (old : T≤A) (M : Nat) :
    ∃ k, M≤k ∧ k≤2*M ∧ Separate (orCol 0) A h k := by
  obtain ⟨k,l,u,m⟩ := singleton A M hp
  refine ⟨k,l,u,?_⟩
  intro i j s z
  obtain ⟨t,b,w⟩ := m _ _ s (by omega)
  exact ⟨t,b,fun e => w (Prod.ext (same q old i j t) e)⟩

/-- A sufficient obstruction using only the one-bit masked eastern stream. -/
theorem problem1_of_repeats (bad : ∀ h, 0<h → ∀ T, ∃ A, T≤A ∧ ∃ M,
    ∀ k, M≤k → k≤2*M → ¬Separate (orCol 0) A h k) : Problem1 := by
  rintro ⟨T,h,hp,q⟩
  obtain ⟨A,l,M,r⟩ := bad _ hp T
  obtain ⟨k,u,v,w⟩ := masked hp q l M
  exact r k u v w



/-- On a positive proportion of the nearby widths, more than 5k/4
starts must have different masked words, all starting on the given phase. -/
theorem streak {h T A : Nat} (hp : 0<h) (q : ∀ t, T≤t → center (t+h)=center t)
    (old : T≤A) (M : Nat) :
    ∃ k, M≤k ∧ k≤3*M ∧ ∀ r, k≤r → r≤k+M/128 →
      DistinctAt (orCol 0) A h r (5*r/4) := by
  obtain ⟨k,l,u,m⟩ := singleton_three A M hp
  refine ⟨k,l,u,?_⟩
  intro r f e i j s z
  obtain ⟨t,b,w⟩ := m _ _ s (by omega)
  have lt := Nat.mul_le_mul_right h (show k+1≤r+1 by omega)
  exact ⟨t,by omega,fun h => w (Prod.ext (same q old i j t) h)⟩

end Ruliology.CellularAutomata.Rule30Orbit.GateGrowth

namespace Ruliology.CellularAutomata.Rule30Orbit.TileTime
open Rule30Jen Rule30Prize Rule30MaskedJen Rounds GateGrowth
set_option maxHeartbeats 1800000
variable {α β : Type}

/-- Tile names in s encode observable w from the physical age time 0.
No unique decoding, frequency, or comparison of tile lengths is required. -/
structure Tiles (s : Nat → α) (w : Nat → β) where
  time : Nat → Nat
  duration : α → Nat
  positive : ∀ c, 0<duration c
  step : ∀ i, time (i+1)=time i + duration (s i)
  identical : ∀ i j, s i=s j → ∀ t, t<duration (s j) → w (time i+t)=w (time j+t)

variable {s : Nat → α} {w : Nat → β}

private theorem advance (T : Tiles s w) {i j : Nat} (u : i<j) :
    T.time i < T.time j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [T.step]
    have h := T.positive (s j)
    by_cases f : i=j
    · subst i;omega
    have := ih (by omega)
    omega

private theorem expand (T : Tiles s w) (n i j : Nat)
    (same : ∀ k, k<n → s (i+k)=s (j+k)) :
    ∀ t, T.time j+t<T.time (j+n) → w (T.time i+t)=w (T.time j+t) := by
  induction n generalizing i j with
  | zero => intro t h; rw [Nat.add_zero] at h;omega
  | succ n ih =>
    intro t e
    have eq : s i=s j := same 0 (by omega)
    by_cases small : t<T.duration (s j)
    · exact T.identical i j eq t small
    have g (k : Nat) (l : k<n) : s (i+1+k)=s (j+1+k) := by
      rw [Nat.add_assoc,Nat.add_assoc j]
      exact same _ (by omega)
    have a : T.time (i+1)+(t-T.duration (s j))=T.time i+t := by rw [T.step,eq]; omega
    have b : T.time (j+1)+(t-T.duration (s j))=T.time j+t := by rw [T.step]; omega
    have h := ih (i+1) (j+1) g (t-T.duration (s j)) (by
      rw [b,show j+1+n=j+(n+1) by omega];exact e)
    rwa [a,b] at h

def Deadline (T : Tiles s w) :=
   ∀ n b p, Repeat s n b p → T.time (b+n)≤2*T.time b

private theorem limited (T : Tiles s w)
    (g : ∀ i j, i<j → (∀ t, t≤T.time j → w (T.time i+t)=w (T.time j+t)) → False) :
    Deadline T := by
  rintro n b p ⟨l,u,e⟩
  have r (k : Nat) (z : k<n) : s (b-p+k)=s (b+k) := by
    rw [show b-p+k=b+k-p by omega]
    exact e (b+k) (by omega) (by omega)
  apply Nat.le_of_not_gt
  intro no
  exact g (b-p) b (by omega) (fun t h => expand T n _ _ r t (by omega))

theorem actual (T : Tiles s record) : Deadline T := by
  apply limited
  intro i j l e
  apply window_jen (advance T l)
  · exact fun t f => congrArg Prod.fst (e t f)
  · exact fun t f => congrArg Prod.snd (e t (by omega))

theorem aligned (T : Tiles s (orCol 0)) {h A : Nat}
    (q : ∀ t, A≤t → center (t+h)=center t)
    (phase : ∀ i, ∃ r, T.time i=A+r*h) : Deadline T := by
  apply limited
  intro i j l e
  apply window_jen (advance T l)
  · intro t f
    obtain ⟨r,er⟩ := phase i
    obtain ⟨v,ev⟩ := phase j
    rw [er,ev]
    exact same q (Nat.le_refl A) r v t
  · exact fun t f => e t (by omega)

/-- Finite discrepancy form of the transfer to tile index. -/
theorem deficit (T : Tiles s w) (d : Deadline T)
    {n b p L D E : Nat} (eq : Repeat s n b p)
    (up : D*T.time b≤L*b+E)
    (lo : L*(b+n)≤D*T.time (b+n)+E) :
    L*n≤L*b+3*E := by
  have e := Nat.mul_le_mul_left D (d n b p eq)
  rw [Nat.mul_left_comm D 2] at e
  rw [Nat.mul_add] at lo
  omega

/-- Mean duration can be approximated by a rational slope with sublinear
uniform prefix error. This is a hypothesis about the time stamps, not an
assumption on repeats or frequencies of blocks. -/
def LinearMean (T : Tiles s w) :=
  ∀ Q : Nat, 0<Q → ∃ N, ∀ n, N≤n → ∃ L D E : Nat,
    0<L ∧ 0<D ∧ Q*E<L*n ∧
    ∀ j, j≤2*n → D*T.time j≤L*j+E ∧ L*j≤D*T.time j+E

theorem no_early (T : Tiles s w) (d : Deadline T) (m : LinearMean T)
    (a q : Nat) (l : a<q) :
    ∃ N, ∀ n, N≤n → ∀ b p, q*b≤a*n → ¬Repeat s n b p := by
  obtain ⟨N,z⟩ := m (3*q) (by omega)
  refine ⟨N,?_⟩
  intro n u b p r e
  obtain ⟨L,D,E,v,_,g,f⟩ := z n u
  have le : a*n≤q*n := Nat.mul_le_mul_right _ (by omega)
  have bnd : b≤n := Nat.le_of_mul_le_mul_left (Nat.le_trans r le) (by omega)
  have h := deficit T d e (f b (by omega)).1 (f (b+n) (by omega)).2
  have step : q*b+n≤q*n := by
    have s := Nat.mul_le_mul_right n (show a+1≤q by omega)
    rw [Nat.succ_mul] at s
    omega
  have le' := Nat.mul_le_mul_left L step
  rw [Nat.mul_add,Nat.mul_left_comm L q,Nat.mul_left_comm L q n] at le'
  have d' := Nat.mul_le_mul_left q h
  rw [Nat.mul_add,←Nat.mul_assoc q 3 E,Nat.mul_comm q 3] at d'
  omega

end Ruliology.CellularAutomata.Rule30Orbit.TileTime
