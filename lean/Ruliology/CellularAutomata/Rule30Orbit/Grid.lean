module

public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# Rule 30 orbit comparisons — Grid

Compare overlapping copies of binary words. Apply the resulting uniform
repetition test to the center bond and western head.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.UniformGrowth
open Rule30Jen Rule30Prize Rule30MaskedJen
set_option maxHeartbeats 2000000

variable {α : Type} {w : Nat → α}

/-- Equal words of length n at starts b-p and b. -/
def Copy (w : Nat → α) (n b p : Nat) : Prop :=
  0 < p ∧ p ≤ b ∧ ∀ i, b ≤ i → i < b+n → w (i-p) = w i

/-- No repeated block is longer than its second starting index. -/
def Guard (w : Nat → α) := ∀ n b p, Copy w n b p → n ≤ b

def Split (w : Nat → α) (n b p : Nat) :=
  Copy w n b p ∧ w (b+n-p) ≠ w (b+n)

/-- UniformGrowth finite-sample formulation.  The samples are indices below B. -/
def Words (w : Nat → α) (n B count : Nat) :=
  ∃ f : Nat → Nat, (∀ i, i<count → f i<B) ∧
    ∀ i j, i<j → j<count → ∃ t, t<n ∧ w (f i+t) ≠ w (f j+t)

private theorem selectMax {P : Nat → Prop} {x L : Nat} (hx : P x)
    (bounded : ∀ y, P y → y≤L) : ∃ z, P z ∧ ∀ y, P y → y≤z := by
  suffices ∀ d t, P t → t+d=L → ∃ z, P z ∧ ∀ y, P y → y≤z from
    this (L-x) x hx (by have := bounded _ hx; omega)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t q e
    by_cases h : ∃ y, P y ∧ t<y
    · obtain ⟨y,p,l⟩ := h
      have := bounded _ p
      exact ih (L-y) (by omega) y p (by omega)
    exact ⟨t,q,fun y p => Nat.le_of_not_gt fun l => h ⟨y,p,l⟩⟩

/-- Among later occurrences starting at or before L, use a longest copy. -/
private theorem best {k L : Nat} (g : Guard w)
    (h : ∃ b p, b≤L ∧ Copy w k b p) :
    ∃ n b p, k≤n ∧ n≤b ∧ b≤L ∧ Split w n b p ∧
      ∀ m c q, n<m → Copy w m c q → b<c := by
  let Q (m : Nat) := k≤m ∧ ∃ b p, b≤L ∧ Copy w m b p
  have bound (m : Nat) (e : Q m) : m≤L := by
    obtain ⟨_,b,p,l,r⟩ := e
    exact Nat.le_trans (g _ _ _ r) l
  obtain ⟨n,⟨lo,b,p,hi,r⟩,last⟩ := selectMax (P:=Q) ⟨Nat.le_refl k,h⟩ bound
  refine ⟨n,b,p,lo,g _ _ _ r,hi,⟨r,?_⟩,?_⟩
  case refine_2 =>
    intro m c q late z
    apply Classical.byContradiction
    intro not_late
    have := last m ⟨by omega,c,q,by omega,z⟩
    omega
  intro eq
  have plus : Copy w (n+1) b p := by
    refine ⟨r.1,r.2.1,fun i l u => ?_⟩
    by_cases z : i=b+n
    · rwa [z]
    exact r.2.2 i l (by omega)
  have := last (n+1) ⟨by omega,b,p,hi,plus⟩
  omega

/-- Two consecutive splits with starts at most D beyond the previous length
have at least one lag at most 2D.  Pull the overlap back by both lags. -/
private theorem overlap {n b p m c q D : Nat} (g : Guard w)
    (f : Split w n b p) (h : Split w m c q) (wide : 4*D≤n)
    (late : b<c) (long : n<m) (soon : c≤n+D) : p≤2*D ∨ q≤2*D := by
  have nb := g _ _ _ f.1
  have pb := f.1.2.1
  have qc := h.1.2.1
  have ne : p≠q := by
    rintro rfl
    exact f.2 (h.1.2.2 (b+n) (by omega) (by omega))
  have both (u : Nat) (l : c≤u) (r : u<b+n) : w (u-p)=w (u-q) :=
    (f.1.2.2 _ (by omega) r).trans (h.1.2.2 _ l (by omega)).symm
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · have old : Copy w (b+n-c) (c-p) (q-p) := by
      refine ⟨by omega,by omega,fun i l r => ?_⟩
      have z := both (i+p) (by omega) (by omega)
      rwa [show i+p-p=i by omega,show i+p-q=i-(q-p) by omega,eq_comm] at z
    have := g _ _ _ old
    omega
  · have old : Copy w (b+n-c) (c-q) (p-q) := by
      refine ⟨by omega,by omega,fun i l r => ?_⟩
      have z := both (i+q) (by omega) (by omega)
      rwa [show i+q-q=i by omega,show i+q-p=i-(p-q) by omega] at z
    have := g _ _ _ old
    omega

private theorem cross {n b p m c q : Nat}
    (f : Split w n b p) (h : Split w m c q)
    (late : b<c) (long : n<m) (x : c+p≤b+n) (y : q≤n) : False := by
  have p0 := f.1.1
  have q0 := h.1.1
  have a := h.1.2.2 (b+n-p) (by omega) (by omega)
  have t := f.1.2.2 (b+n-q) (by omega) (by omega)
  have z := h.1.2.2 (b+n) (by omega) (by omega)
  rw [show b+n-p-q=b+n-q-p by omega] at a
  exact f.2 (a.symm.trans (t.trans z))

private theorem slide {n b p m c q s d r D : Nat} (g : Guard w)
    (f : Split w n b p) (h : Split w m c q) (j : Split w s d r)
    (wide : 4*D≤n) (one : b<c) (two : c<d) (a : n<m) (z : m<s)
    (soon : c≤n+D) (next : d≤m+D) (low : p≤2*D) : False := by
  have nb := g _ _ _ f.1
  have mc := g _ _ _ h.1
  rcases overlap g h j (by omega) two z next with l|l
  · exact cross f h one a (by omega) (by omega)
  · exact cross f j (by omega) (by omega) (by omega) (by omega)

/-- A width in [4D,7D] admits D extra successive starts. -/
theorem peak {D : Nat} (g : Guard w) (pos : 0<D) :
    ∃ k, 4*D≤k ∧ k≤7*D ∧ ∀ b p, b<k+D → ¬Copy w k b p := by
  apply Classical.byContradiction
  intro no
  have packed (k : Nat) (a : 4*D≤k) (z : k≤7*D) :
      ∃ b p, b≤k+D-1 ∧ Copy w k b p := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨k,a,z,fun b p r eq => bad ⟨b,p,by omega,eq⟩⟩
  obtain ⟨n,b,p,lo,nb,cap,f,u⟩ := best g (packed (4*D) (by omega) (by omega))
  obtain ⟨m,c,q,y,mc,cc,h,v⟩ := best g (packed (n+1) (by omega) (by omega))
  have bc := u _ _ _ (by exact y) h.1
  obtain ⟨s,d,r,z,sd,dc,i,y'⟩ := best g (packed (m+1) (by omega) (by omega))
  have cd := v _ _ _ (by exact z) i.1
  obtain ⟨t,e,a,l,te,ec,j,_⟩ := best g (packed (s+1) (by omega) (by omega))
  have de := y' _ _ _ (by exact l) j.1
  rcases overlap (D:=D) g f h lo bc y (by omega) with small|small
  · exact slide g f h i lo bc cd y z (by omega) (by omega) small
  · exact slide (D:=D) g h i j (by omega) cd de z l (by omega) (by omega) small

private theorem direct {k B count : Nat} (large : count≤B)
    (e : ∀ b p, b<count → ¬Copy w k b p) : Words w k B count := by
  refine ⟨id,fun i r => Nat.lt_of_lt_of_le r large,?_⟩
  intro i j l r
  apply Classical.byContradiction
  intro same
  apply e j (j-i) r
  refine ⟨by omega,by omega,fun a lo hi => ?_⟩
  have eq : w (i+(a-j))=w (j+(a-j)) :=
    Classical.byContradiction fun x => same ⟨a-j,by omega,x⟩
  rwa [show i+(a-j)=a-(j-i) by omega, show j+(a-j)=a by omega] at eq

/-- A repeated k-word yields a same-length right-special word in the sample,
so any family gains one distinct word when the width is incremented. -/
private theorem grow {k B D : Nat} (g : Guard w) (large : k+2*D<B)
    (old : Words w k B (k+D)) : Words w (k+1) B (k+1+D) := by
  by_cases r : ∃ b p, b≤k+D ∧ Copy w k b p
  · obtain ⟨n,b,p,lo,nb,cap,f,_⟩ := best g r
    let x := b+n-k-p
    let y := b+n-k
    have pb := f.1.2.1
    have bx : x<B := by unfold x; omega
    have by' : y<B := by unfold y; omega
    have eq (t : Nat) (l : t<k) : w (x+t) = w (y+t) := by
      rw [show x+t=y+t-p by unfold x y; omega]
      exact f.1.2.2 _ (by unfold y; omega) (by unfold y; omega)
    have ne : w (x+k) ≠ w (y+k) := by
      rw [show x+k=b+n-p by unfold x; omega, show y+k=b+n by unfold y; omega]
      exact f.2
    obtain ⟨u,bound,diff⟩ := old
    let Fresh (a : Nat) := ∀ i, i<k+D → ∃ t, t<k+1 ∧ w (u i+t) ≠ w (a+t)
    have pick : ∃ a, a<B ∧ Fresh a := by
      by_cases z : Fresh x
      · exact ⟨x,bx,z⟩
      refine ⟨y,by',?_⟩
      intro j l
      apply Classical.byContradiction
      intro bad
      have same (t : Nat) (h : t≤k) : w (u j+t)=w (y+t) :=
        Classical.byContradiction fun v => bad ⟨t,by omega,v⟩
      apply z
      intro i hi
      rcases Nat.lt_trichotomy i j with s|s|s
      · obtain ⟨t,tb,u'⟩ := diff i j s l
        exact ⟨t,by omega,by rw [eq t tb, ←same t (by omega)]; exact u'⟩
      · subst i
        exact ⟨k,by omega,by rw [same k (by omega)]; exact Ne.symm ne⟩
      · obtain ⟨t,tb,u'⟩ := diff j i s hi
        exact ⟨t,by omega,by rw [eq t tb, ←same t (by omega)]; exact Ne.symm u'⟩
    obtain ⟨a,al,fresh⟩ := pick
    refine ⟨fun i => if i<k+D then u i else a,?_,?_⟩
    · intro i _
      dsimp only
      split
      · exact bound _ (by omega)
      · exact al
    intro i j l q
    simp only [ite_eq_left (show i<k+D by omega)]
    by_cases v : j<k+D
    · simp only [ite_eq_left v]
      obtain ⟨t,b',d'⟩ := diff i j l v
      exact ⟨t,by omega,d'⟩
    · simp only [ite_eq_right v]
      exact fresh i (by omega)
  · exact direct (by omega) (fun b p l e =>
      r ⟨b,p,by omega,e.1,e.2.1,fun i a s => e.2.2 i a (by omega)⟩)

/-- An all-width, bounded-sample lower bound, with no limiting assumption. -/
theorem uniform {D N : Nat} (g : Guard w) (pos : 0<D) (size : 7*D≤N) :
    Words w N (N+2*D) (N+D) := by
  obtain ⟨k,lo,hi,h⟩ := peak g pos
  have step (j : Nat) (a : k≤j) (z : j≤N) : Words w j (N+2*D) (j+D) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases l : j+1=k
      · rw [l]
        exact direct (by omega) h
      exact grow g (by omega) (ih (by omega) (by omega))
  exact step N (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.UniformGrowth

namespace Ruliology.CellularAutomata.Rule30Orbit.Grid
open Rule30Jen Rule30Prize Rule30MaskedJen UniformGrowth
set_option maxHeartbeats 1800000

variable {α : Type} {w : Nat → α}

def bond (t : Nat) := center t && center (t+1)
def head (t : Nat) := cell t (-1)

/-- Periodicity on a grid can stop at a finite horizon. -/
def Truncated (w : Nat → α) (A h B : Nat) :=
  ∀ t, A≤t → t+h<2*A+B*h → w (t+h) = w t

/-- One extra tag at and beyond B ensures the proof never reads the future. -/
def block (w : Nat → α) (A h B i : Nat) : Sum Nat (Fin (A+h) → α) :=
  if i<B then .inr (fun t => w (A+i*h+t.val)) else .inl i

private theorem localBlock {A h B i j : Nat}
    (equal : block w A h B i = block w A h B j) (lt : i<j) :
    j<B ∧ ∀ r, r<A+h → w (A+i*h+r) = w (A+j*h+r) := by
  unfold block at equal
  by_cases hi : i<B
  · rw [ite_eq_left hi] at equal
    by_cases hj : j<B
    · rw [ite_eq_left hj] at equal
      exact ⟨hj, fun r l => congrFun (Sum.inr.inj equal) ⟨r,l⟩⟩
    · rw [ite_eq_right hj] at equal
      contradiction
  · rw [ite_eq_right hi,ite_eq_right (show ¬j<B by omega)] at equal
    have := Sum.inl.inj equal
    omega

private theorem covered {h A b n : Nat} (pos : 0<h) (s : Nat) (l : s<A+b*h)
    (g : b<n) : ∃ k r, k<n ∧ r<A+h ∧ s=k*h+r := by
  by_cases v : s<b*h
  · have q := Nat.div_add_mod s h
    have := Nat.div_lt_of_lt_mul (show s<h*b by rw [Nat.mul_comm];exact v)
    exact ⟨s/h,s%h,by omega,by have := Nat.mod_lt s pos; omega,
      by rw [Nat.mul_comm (s/h) h]; exact q.symm⟩
  · exact ⟨b,s-b*h,g,by omega,by omega⟩

/-- A grid repeat of more than b names is long enough to see the moving edge. -/
theorem guarded {A h B : Nat} (pos : 0<h)
    (hit : ∀ i j, i<j → j+j<B → ∃ t, t<A+j*h ∧ w (A+i*h+t)≠w (A+j*h+t)) :
    Guard (block w A h B) := by
  intro n b p e
  apply Nat.le_of_not_gt
  intro bad
  have p0 := e.1
  have pb := e.2.1
  have lim := (localBlock (e.2.2 (b+b) (by omega) (by omega)) (by omega)).1
  obtain ⟨s,l,neq⟩ := hit (b-p) b (by omega) lim
  obtain ⟨k,r,kn,rl,sr⟩ := covered pos s l bad
  have z := (localBlock (e.2.2 (b+k) (by omega) (by omega)) (by omega)).2 r rl
  rw [show b+k-p=b-p+k by omega, Nat.add_mul,Nat.add_mul] at z
  rw [sr] at neq
  exact neq (by simpa only [Nat.add_assoc] using z)

/-- All window comparisons use indices below B. -/
theorem windows {A h N D : Nat} (pos : 0<h) (d : 0<D) (size : 7*D≤N)
    (hit : ∀ i j, i<j → j+j<2*N+2*D →
      ∃ t, t<A+j*h ∧ w (A+i*h+t)≠w (A+j*h+t)) :
    ∃ f : Nat → Nat, (∀ i, i<N+D → f i<N+2*D) ∧
      ∀ i j, i<j → j<N+D → ∃ t, t<A+N*h ∧ w (A+f i*h+t)≠w (A+f j*h+t) := by
  obtain ⟨f,small,diff⟩ := uniform (guarded pos hit) d size
  refine ⟨f,small,?_⟩
  intro i j l r
  obtain ⟨t,b,ne⟩ := diff i j l r
  have il := small i (by omega)
  have jl := small j r
  unfold block at ne
  rw [ite_eq_left (show f i+t<2*N+2*D by omega),
    ite_eq_left (show f j+t<2*N+2*D by omega)] at ne
  apply Classical.byContradiction
  intro bad
  apply ne
  apply congrArg Sum.inr
  funext s
  have hi := Nat.mul_le_mul_right h (show t+1≤N by omega)
  rw [Nat.add_mul,Nat.one_mul] at hi
  have he : w (A+f i*h+(t*h+s.val)) = w (A+f j*h+(t*h+s.val)) :=
    Classical.byContradiction fun no => bad ⟨_,by have := s.isLt;omega,no⟩
  simpa only [Nat.add_mul,Nat.add_assoc] using he

private theorem aligned {A h B : Nat} (reg : Truncated w A h B)
    (i t : Nat) (lim : A+i*h+t<2*A+B*h) : w (A+i*h+t)=w (A+t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul] at lim ⊢
    rw [show A+(i*h+h)+t=A+i*h+t+h by omega,reg _ (by omega) (by omega),ih (by omega)]

private theorem wall {A h B : Nat} (reg : Truncated bond A h B)
    (i j t : Nat) (lt : i<j) (l : j+j<B) (k : t<A+j*h) :
    bond (A+i*h+t)=bond (A+j*h+t) := by
  have a := Nat.mul_le_mul_right h (show j+j≤B by omega)
  rw [Nat.add_mul] at a
  have b := Nat.mul_le_mul_right h (show i≤j by omega)
  rw [aligned reg i t (by omega),aligned reg j t (by omega)]

/-- Only the adjacent-black clock is used. The center can be nonperiodic. -/
theorem hit {A h B : Nat} (pos : 0<h) (reg : Truncated bond A h B)
    (i j : Nat) (lt : i<j) (l : j+j<B) :
    ∃ t, t<A+j*h ∧ head (A+i*h+t)≠head (A+j*h+t) := by
  apply Classical.byContradiction
  intro no
  have eq (s : Nat) (bound : s<A+j*h) :
      cell (A+i*h+s) (-1)=cell (A+j*h+s) (-1) :=
    Classical.byContradiction fun e => no ⟨s,bound,e⟩
  have u := Nat.mul_lt_mul_of_pos_right lt pos
  apply window_jen_col (t₁:=A+i*h) (t₂:=A+j*h) (i:=-1) (A+j*h-1)
    (by omega) (by omega) (fun s z => eq s (by omega))
  intro s z
  change (cell (A+i*h+s) (-1) || center (A+i*h+s)) =
    (cell (A+j*h+s) (-1) || center (A+j*h+s))
  rw [effective_boundary, effective_boundary (A+j*h+s),eq s (by omega)]
  have e := wall reg i j s lt l (by omega)
  unfold bond at e
  rw [e]

theorem temporal {A h N D : Nat} (pos : 0<h) (d : 0<D) (size : 7*D≤N)
    (reg : Truncated bond A h (2*N+2*D)) :
    ∃ f : Nat → Nat, (∀ i, i<N+D → f i<N+2*D) ∧
      ∀ i j, i<j → j<N+D → ∃ t, t<A+N*h ∧
        head (A+f i*h+t) ≠ head (A+f j*h+t) :=
  windows pos d size (hit pos reg)


def west (t d : Nat) := cell t (-(d:Int))

private theorem propagate {x y L : Nat} (law : ∀ t, t<L → bond (x+t)=bond (y+t))
    (row : ∀ d, 0<d → d≤L → west x d = west y d) (t : Nat) :
    ∀ d, 0<d → d+t≤L → west (x+t) d = west (y+t) d := by
  induction t with
  | zero => exact row
  | succ t ih =>
    intro d pos lim
    have near := ih d pos (by omega)
    have far := ih (d+1) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc y]
    unfold west at *
    by_cases one : d=1
    · subst d
      have a := law t (by omega)
      unfold bond at a
      change cell _ (-1)=cell _ (-1)
      change cell _ (-1)=cell _ (-1) at near
      change cell _ (-2)=cell _ (-2) at far
      rw [effective_step,effective_step,near,far,a]
    · have rest := ih (d-1) (by omega) (by omega)
      unfold west at rest
      rw [cell,cell,show -(d:Int)-1=-((d+1:Nat):Int) by omega,
        show -(d:Int)+1=-((d-1:Nat):Int) by omega,near,far,rest]

/-- A family of N+D distinct western rows from fewer than N+2D+1 sampled
ages. The driver need only repeat through the stated finite horizon. -/
def Variety (A h N D : Nat) :=
  ∃ f : Nat → Nat, (∀ i, i<N+D → f i<N+2*D) ∧
    ∀ i j, i<j → j<N+D → ∃ d, 0<d ∧ d≤A+N*h ∧
      west (A+f i*h) d ≠ west (A+f j*h) d

theorem spatial {A h N D : Nat} (pos : 0<h) (d : 0<D) (size : 7*D≤N)
    (reg : Truncated bond A h (2*N+2*D)) : Variety A h N D := by
  obtain ⟨f,b,hf⟩ := temporal pos d size reg
  refine ⟨f,b,?_⟩
  intro i j l r
  obtain ⟨t,tl,ne⟩ := hf i j l r
  have ok (a v : Nat) (ha : a<N+D) (u : v<A+N*h) :
      bond (A+f a*h+v)=bond (A+v) := by
    have q := b a ha
    have z := Nat.mul_le_mul_right h (show f a+N≤2*N+2*D by omega)
    rw [Nat.add_mul] at z
    exact aligned reg _ _ (by omega)
  apply Classical.byContradiction
  intro bad
  apply ne
  exact propagate (L:=A+N*h) (x:=A+f i*h) (y:=A+f j*h)
    (fun v u => (ok i v (by omega) u).trans (ok j v r u).symm)
    (fun a lo hi => Classical.byContradiction fun e => bad ⟨a,lo,hi,e⟩) t 1
    (by omega) (by omega)

def joint (t : Nat) := (head t, bond t)

theorem actual (A : Nat) {h N D : Nat} (pos : 0<h) (d : 0<D) (size : 7*D≤N) :
    ∃ f : Nat → Nat, (∀ i, i<N+D → f i<N+2*D) ∧
      ∀ i j, i<j → j<N+D → ∃ t, t<A+N*h ∧
        joint (A+f i*h+t) ≠ joint (A+f j*h+t) := by
  apply windows pos d size
  intro i j l _
  apply Classical.byContradiction
  intro bad
  have eq (s : Nat) (u : s<A+j*h) : joint (A+i*h+s)=joint (A+j*h+s) :=
    Classical.byContradiction fun e => bad ⟨s,u,e⟩
  have := Nat.mul_lt_mul_of_pos_right l pos
  apply window_jen_col (i:=-1) (t₁:=A+i*h) (t₂:=A+j*h) (A+j*h-1)
    (by omega) (by omega) (fun s u => congrArg Prod.fst (eq s (by omega)))
  intro s u
  change (cell (A+i*h+s) (-1) || center (A+i*h+s)) =
    (cell (A+j*h+s) (-1) || center (A+j*h+s))
  rw [effective_boundary,effective_boundary (A+j*h+s)]
  exact congrArg (fun x : Bool × Bool => x.1 || x.2) (eq s (by omega))

theorem masked {A h N D : Nat} (pos : 0<h) (d : 0<D) (size : 7*D≤N)
    (reg : Truncated center A h (2*N+2*D)) :
    ∃ f : Nat → Nat, (∀ i, i<N+D → f i<N+2*D) ∧
      ∀ i j, i<j → j<N+D → ∃ t, t<A+N*h ∧
        orCol 0 (A+f i*h+t) ≠ orCol 0 (A+f j*h+t) := by
  apply windows pos d size
  intro i j l z
  apply Classical.byContradiction
  intro no
  have := Nat.mul_lt_mul_of_pos_right l pos
  apply window_jen (t₁:=A+i*h) (t₂:=A+j*h) (by omega) _
    (fun s u => Classical.byContradiction fun e => no ⟨s,u,e⟩)
  intro s u
  have v := Nat.mul_lt_mul_of_pos_right z pos
  rw [Nat.add_mul j j] at v
  exact (aligned reg i s (by omega)).trans (aligned reg j s (by omega)).symm

theorem criterion (test : ∀ h, 0<h → ∀ T, ∃ A N D, T≤A ∧ 0<D ∧
    7*D≤N ∧ ¬Variety A h N D) : Problem1 := by
  rintro ⟨T,h,pos,reg⟩
  obtain ⟨A,N,D,l,d,s,bad⟩ := test h pos T
  apply bad
  apply spatial pos d s
  intro t old _
  unfold bond
  rw [show t+h+1=t+1+h by omega,reg t (by omega),reg (t+1) (by omega)]

end Ruliology.CellularAutomata.Rule30Orbit.Grid
