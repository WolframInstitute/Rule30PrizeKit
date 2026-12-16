module

public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30Orbit.Valuations
public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Rule 30 orbit comparisons — Ancestry

Trace a difference through its backward cone to a flipping diagonal.
Bound agreement imbalance under a hypothetical period by separating its
odd factor from its power of two. Test the role of the initial row by coding
free blocks.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Enclose
open Rule30Jen Rule30Prize WestTree Depth Sight Cylinder
set_option maxHeartbeats 1200000

def Hidden (h t : Nat) := a t ≠ a (t+h) ∧ center t=false ∧
    center (t+h)=false ∧ e t ≠ e (t+h)

/-- A two-sided maximal interval of west agreement at lag y-x.
All ages used are between N and 8N inclusive. -/
def Box (w N x y : Nat) := x<y ∧ ∃ l r, N≤l ∧ l<x ∧ x+w≤r ∧ r+(y-x)<8*N ∧
    Hidden (y-x) l ∧ Hidden (y-x) r ∧
    (∀ t, l<t → t<r → a t=a (t+(y-x))) ∧
    (∀ t, l≤t → t≤r+1 → center t=center (t+(y-x))) ∧
    (∀ t, l<t → t≤r → Fork t (t+(y-x)) (r-t)) ∧ Trace w x y

private theorem hide {t h : Nat} (z : a t ≠ a (t+h)) (s : Same t (t+h)) :
    Hidden h t := by
  have b := s 0
  have c := s 1
  cases u : a t <;> cases v : a (t+h)
  · exact False.elim (z (u.trans v.symm))
  · obtain ⟨p,q,r,_⟩ := Back.opposite b c u v
    exact ⟨z,p,q,r⟩
  · obtain ⟨p,q,r,_⟩ := Back.opposite b.symm c.symm v u
    exact ⟨z,q,p,Ne.symm r⟩
  · exact False.elim (z (u.trans v.symm))

private theorem prior (p : Nat → Prop) {N x : Nat} (z : ∃ k, N≤k ∧ k<x ∧ p k) :
    ∃ l, N≤l ∧ l<x ∧ p l ∧ ∀ t, l<t → t<x → ¬p t := by
  induction x with
  | zero => obtain ⟨_,_,q,_⟩ := z;omega
  | succ x ih =>
    by_cases b : p x
    · obtain ⟨_,h,q,_⟩ := z
      exact ⟨x,by omega,by omega,b,by intros;omega⟩
    · obtain ⟨v,h,q,a⟩ := z
      have d : v≠x := by rintro rfl;contradiction
      obtain ⟨l,k,j,e,f⟩ := ih ⟨v,h,by omega,a⟩
      exact ⟨l,k,by omega,e,fun i u r => by
        by_cases m : i=x
        · rwa [m]
        exact f i u (by omega)⟩

theorem close {w N x y : Nat} (hw : 8≤w) (lo : 3*N≤x) (lt : x<y) (hi : y<4*N)
    (s : ∀ t, N≤t → Same t (t+(y-x))) (f : Trace w x y) : Box w N x y := by
  let h := y-x
  have hh : 0<h ∧ h<N ∧ x+h=y := by unfold h;omega
  have eq (t : Nat) (b : N≤t) (k : Nat) :
      low t k=low (t+h) k ↔ ∀ i, i<k → a (t+i)=a (t+h+i) := by
    apply Relay.view
    intro i _
    have z : Same t (t+h) := s t b
    rw [Local.center_drive,Local.center_drive,z i,Nat.add_assoc t i 1,Nat.add_assoc (t+h) i 1,z (i+1)]
  have occ : ∃ k, N≤k ∧ k<x ∧ a k≠a (k+h) := by
    apply Classical.byContradiction
    intro none
    apply different (show N<N+h by omega)
    apply (eq N (by omega) (N+h)).mpr
    intro i j
    apply Classical.byContradiction
    intro bad
    exact none ⟨N+i,by omega,by omega,by rwa [show N+i+h=N+h+i by omega]⟩
  obtain ⟨l,p,q,z,v⟩ := prior (fun t => a t≠a (t+h)) occ
  obtain ⟨d,k,m,u,g,_⟩ := (trace_iff hw lt).mp f
  have ne : a (x+d)≠a (x+d+h) := by rwa [show x+d+h=y+d by omega]
  have aok (t : Nat) (b : l<t) (c : t<x+d) : a t=a (t+h) := by
    by_cases j : t<x
    · exact Classical.byContradiction (v t b j)
    have a0 := u (t-x) (by omega)
    rwa [show x+(t-x)=t by omega,show y+(t-x)=t+h by omega] at a0
  refine ⟨lt,l,x+d,p,q,by omega,by omega,hide z (s l p),hide ne (s _ (by omega)),
    aok,fun t b _ => s t (by omega) 0,?_,f⟩
  intro t b c
  constructor
  · apply (eq t (by omega) _).mpr
    intro i j
    rw [show t+h+i=t+i+h by omega]
    exact aok _ (by omega) (by omega)
  · intro e
    have bad := (eq t (by omega) _).mp e (x+d-t) (by omega)
    rw [show t+(x+d-t)=x+d by omega,show t+h+(x+d-t)=x+d+h by omega] at bad
    exact ne bad

/-- The eight-phase examples cannot bracket even a single pair
within their pre-contact region, regardless of both exterior tails. -/
theorem before_wave (outside : Nat → Int → Bool) (m : Nat) {x y : Nat}
    (lt : x<y) (p : x%8=y%8) (early : y<Wave.deadline m) :
    ∀ t, t≤x → Wave.A outside m t=Wave.A outside m (t+(y-x)) := by
  intro t h
  unfold Wave.A
  rw [Wave.before _ _ _ (by omega) _ (by decide) (by decide),
      Wave.before _ _ _ (by omega) _ (by decide) (by decide)]
  unfold Ring.row
  rw [show t%8=(t+(y-x))%8 by omega]

end Ruliology.CellularAutomata.Rule30Orbit.Enclose

namespace Ruliology.CellularAutomata.Rule30Orbit.Selection
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Budget Cylinder WestTree Enclose
set_option maxHeartbeats 1200000

private theorem code {α : Type} {l : List Nat} (f : Nat → α)
    (nd : l.Nodup) (inc : ∀ x∈l, ∀ y∈l, x<y → f x≠f y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,r⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro m
      obtain ⟨x,h,e⟩ := List.mem_map.mp m
      rcases Nat.lt_trichotomy x a with g|g|g
      · exact inc x (by simp [h]) a (by simp) g e
      · exact n (g ▸ h)
      · exact inc a (by simp) x (by simp [h]) g e.symm
    · exact ih r (fun x p y q => inc x (by simp [p]) y (by simp [q]))

private theorem cat {α : Type} (l : List Nat) (f : Nat → List α) (k : Nat)
    (h : ∀ r, (f r).length≤k) : (l.flatMap f).length ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

theorem small {P n : Nat} (hp : 0<P) (large : 24*564*P<n) :
    P*budget (4*n)<2^n := by
  apply Classical.byContradiction
  intro no
  let D := List.replicate (2^n-1) (0:Nat)
  have p : 0<2^n := Nat.pow_pos (by decide)
  have len : D.length+1=2^n := by simp only [D,List.length_replicate];omega
  have b : 4^n ≤ 0+budget (4*n)*(D.length+1)*P := by
    rw [len,Nat.zero_add,show 4^n=2^n*2^n by rw [←Nat.mul_pow],
        Nat.mul_right_comm (budget (4*n)),Nat.mul_comm (budget (4*n)) P]
    exact Nat.mul_le_mul_right _ (by omega)
  have u := Window.amplify hp (by omega) b
  omega

/-- Select starts in any order-preserving fashion. -/
def Sample (w N k : Nat) (f : Nat → Nat) :=
    (∀ i, i<k → 3*N≤f i ∧ f i<4*N) ∧
    (∀ i j, i<j → j<k → f i<f j) ∧ 8≤w

theorem extract {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    {N w k : Nat} (l : T≤N) (cost : P*budget w<k)
    {f : Nat → Nat} (h : Sample w N k f) :
    ∃ i j, i<j ∧ j<k ∧ (f i)%P=(f j)%P ∧ Box w N (f i) (f j) := by
  let good := fun (r : Nat) (L : List (List Bool)) =>
    L.length≤budget w ∧ (∀ i, stamp w (T+r+i*P) ∈ L) ∧
      ∀ i j, i<j → 0<P → stamp w (T+r+i*P)=stamp w (T+r+j*P) →
        Trace w (T+r+i*P) (T+r+j*P)
  have z (r : Nat) : ∃ L, good r L :=
    color (T:=T+r) (P:=P) (fun t g => per t (by omega)) w h.2.2
  let L (r : Nat) := Classical.choose (z r)
  have spec (r : Nat) : good r (L r) := Classical.choose_spec (z r)
  let phase (i : Nat) := (f i-T)%P
  let num (i : Nat) := (f i-T)/P
  have eq (i : Nat) (a : i<k) : f i=T+phase i+num i*P := by
    have p := (h.1 i a).1
    have d := Nat.mod_add_div (f i-T) P
    rw [Nat.mul_comm P] at d
    unfold phase num
    omega
  let tag (i : Nat) := (phase i,stamp w (f i))
  let labels (r : Nat) := (L r).map (fun x => (r,x))
  have len (r : Nat) : (labels r).length≤budget w := by
    rw [show labels r=(L r).map (fun x => (r,x)) from rfl,List.length_map]
    exact (spec r).1
  have collide : ∃ i j, i<j ∧ j<k ∧ tag i=tag j := by
    apply Classical.byContradiction
    intro no
    have a : ((List.range k).map tag).Nodup := code tag List.nodup_range
      (fun i _ j mj lt e => no ⟨i,j,lt,List.mem_range.mp mj,e⟩)
    have b : ∀ y∈(List.range k).map tag, y∈(List.range P).flatMap labels := by
      intro y hy
      obtain ⟨i,g,rfl⟩ := List.mem_map.mp hy
      refine List.mem_flatMap.mpr ⟨phase i,List.mem_range.mpr (Nat.mod_lt _ hp),?_⟩
      apply List.mem_map.mpr
      refine ⟨stamp w (f i),?_,rfl⟩
      rw [eq i (List.mem_range.mp g)]
      exact (spec _).2.1 _
    have u := Nat.le_trans (nodup_length_le_cover a b) (cat _ labels _ len)
    rw [List.length_map,List.length_range,List.length_range] at u
    omega
  obtain ⟨i,j,p,q,e⟩ := collide
  have g := h.2.1 i j p q
  have a := eq i (by omega)
  have b := eq j q
  have r : phase i=phase j := congrArg Prod.fst e
  have y : stamp w (f i)=stamp w (f j) := congrArg Prod.snd e
  rw [r] at a
  have div : f j=f i+(num j-num i)*P := by
    rw [Nat.sub_mul];omega
  refine ⟨i,j,p,q,by rw [div,Nat.add_mul_mod_self_right],?_⟩
  apply Enclose.close h.2.2 (h.1 i (by omega)).1 g (h.1 j q).2
  · intro t ht
    apply Arithmetic.same_mod per (by omega) (by omega)
    rw [show f j-f i=(num j-num i)*P by omega,Nat.add_mul_mod_self_right]
  · rw [a,b] at y ⊢
    apply (spec _).2.2 _ _ _ hp y
    apply Nat.lt_of_mul_lt_mul_right (a:=P)
    omega

theorem any_sample (ep : EventuallyPeriodic center) :
    ∃ M, ∀ n, M<n → ∀ f, Sample (4*n) (4^n) (2^n) f →
      ∃ i j, i<j ∧ j<2^n ∧ Box (4*n) (4^n) (f i) (f j) := by
  obtain ⟨T,P,hp,per⟩ := ep
  refine ⟨T+24*564*P,fun n b f h => ?_⟩
  have a : n<4^n := Nat.lt_pow_self (by decide)
  obtain ⟨i,j,r,q,_,g⟩ := extract hp per (by omega : T≤4^n)
    (small hp (by omega : 24*564*P<n)) h
  exact ⟨i,j,r,q,g⟩

theorem problem1_of_samples (h : ∀ M, ∃ n f, M<n ∧ Sample (4*n) (4^n) (2^n) f ∧
    ∀ i j, i<j → j<2^n → ¬ Box (4*n) (4^n) (f i) (f j)) : Problem1 := by
  intro ep
  obtain ⟨M,p⟩ := any_sample ep
  obtain ⟨n,f,b,s,no⟩ := h M
  obtain ⟨i,j,u,v,g⟩ := p n b f s
  exact no i j u v g

end Ruliology.CellularAutomata.Rule30Orbit.Selection

namespace Ruliology.CellularAutomata.Rule30Orbit.Clocks
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods
open Rule30AgedLeftDiagonals Enclose Selection
set_option maxHeartbeats 1800000

/-- R is measured leftwards from the right edge and D rightwards from
the left edge. Their arguments are depth and age, in that order. -/
private theorem left : Recurrence D := by
  refine ⟨fun t => by rw [D_zero,D_zero],fun t => ?_,D_step⟩
  rw [D_one,D_zero];rfl

theorem edges {n x y : Nat} (age : 2^n≤x) (lt : x<y) (m : x%2^n=y%2^n) :
    ∀ j, j≤n → ∀ k, R j (x+k)=R j (y+k) ∧ D j (x+k)=D j (y+k) := by
  intro j b k
  have p := Nat.pow_dvd_pow 2 b
  have eq : (x+k)%2^j=(y+k)%2^j := by
    rw [←Nat.mod_mod_of_dvd (x+k) p,←Nat.mod_mod_of_dvd (y+k) p,
        ←Nat.mod_add_mod,←Nat.mod_add_mod y,m]
  have q := Nat.pow_le_pow_right (by decide : 0<2) b
  exact ⟨Residues.same (T:=0) (P:=2^j) (fun t _ => R_periodic j t)
    ⟨by omega,by omega,eq⟩,Residues.same (T:=2^j-1) (P:=2^j)
    (uniform_period left j) ⟨by omega,by omega,eq⟩⟩

def Gap (h d : Nat) := 0<d ∧ R d h=true ∧ ∀ j, 0<j → j<d → R j h=false

private theorem stop (h : Nat) : ∀ l i, Per i h → ¬Per (i+l) h →
    ∃ j, i≤j ∧ j<i+l ∧ Per j h ∧ ¬Per (j+1) h
  | 0,_,p,v => False.elim (v p)
  | l+1,i,p,v => by
    by_cases t : Per (i+1) h
    · obtain ⟨j,a,b,c,e⟩ := stop h l (i+1) t (by rwa [show i+1+l=i+(l+1) by omega])
      exact ⟨j,by omega,by omega,c,e⟩
    · exact ⟨i,by omega,by omega,p,t⟩

/-- The first non-edge black determines exactly where a translated
copy of the central trace first disagrees. -/
theorem transfer {n h : Nat} (p : 0<h) (v : 2^n ∣ h) :
    ∃ d, n<d ∧ d<2*h ∧ Gap h d ∧
      (∀ j, j<d → Per j h) ∧ (∀ t, R d (t+h)= !R d t) := by
  have a : Per n h := by
    obtain ⟨k,e⟩ := v
    rw [e,Nat.mul_comm]
    exact (per_R_periodic n).mul k
  have b : ¬Per (n+2*h) h := fun e => by
    have r := period_gt (by omega) p e
    omega
  obtain ⟨j,q,_,r,z⟩ := stop h (2*h) n a b
  have small : j+1<2*h := by
    by_cases w : j=0
    · omega
    have k := period_gt (by omega) p r
    omega
  have c := antiperiod r z
  refine ⟨j+1,by omega,small,⟨by omega,?_,?_⟩,fun i e => per_mono_le (by omega) r,c⟩
  · have k := c 0
    rw [Nat.zero_add,R_init (by omega)] at k;exact k
  · intro i l m
    have k := per_mono_le (show i≤j by omega) r 0
    rwa [Nat.zero_add,R_init l] at k

theorem unique {h d f : Nat} (a : Gap h d) (b : Gap h f) : d=f := by
  rcases Nat.lt_trichotomy d f with e|e|e
  · have z := b.2.2 d a.1 e
    rw [a.2.1] at z;contradiction
  · exact e
  · have z := a.2.2 f b.1 e
    rw [b.2.1] at z;contradiction

def Echo (T h d : Nat) :=
   (∀ t, T≤t → t<d → cell (t+h) h=center (t+h)) ∧ cell (d+h) h≠center (d+h)

theorem echo {T h d : Nat} (p : 0<h) (period : ∀ t, T≤t → center (t+h)=center t)
    (g : Gap h d) (l : T≤d) : Echo T h d := by
  obtain ⟨v,_,_,w,u,z⟩ := transfer (n:=0) p (by simp)
  rw [unique w g] at u z
  have eq (t : Nat) : cell (t+h) h=R t (t+h) := by
    unfold R
    rw [show ((t+h:Nat):Int)-t=h by omega]
  constructor
  · intro t a b
    rw [eq,u _ b,period _ a];exact (center_eq_R t).symm
  · rw [eq,z,period _ l]
    change (!R d d)≠cell d 0
    rw [center_eq_R]
    cases R d d <;> decide

theorem problem1_of_hits (hit : ∀ n, ∃ h d, 0<h ∧ 2^n ∣ h ∧
    (∀ m, 0<m → m≤n → m ∣ h) ∧ Gap h d ∧ cell (d+h) h=center (d+h)) : Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨h,d,b,v,l,g,e⟩ := hit (T+P)
  obtain ⟨f,q,_,r,_⟩ := transfer b v
  have a := unique g r
  have k (t : Nat) (u : T≤t) : center (t+h)=center t := by
    obtain ⟨m,z⟩ := l P hp (by omega)
    rw [z,Nat.mul_comm P]
    exact periodic_mul per m t u
  exact (echo b k g (by omega)).2 e

end Ruliology.CellularAutomata.Rule30Orbit.Clocks

namespace Ruliology.CellularAutomata.Rule30Orbit.Link
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Selection Clocks Enclose
set_option maxHeartbeats 1500000

def start (n r i : Nat) := 9*4^n+r+i*2^n

theorem bounds {n r i : Nat} (u : r<2^n) (b : i<2^n) :
    9*4^n≤start n r i ∧ start n r i<10*4^n := by
  have p := Nat.mul_le_mul_right (2^n) (Nat.succ_le_of_lt b)
  rw [Nat.succ_mul,show 2^n*2^n=4^n by rw [←Nat.mul_pow]] at p
  unfold start;omega

theorem step (n r : Nat) {i j : Nat} (b : i<j) : start n r i<start n r j := by
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide))) _

def Test (n x y : Nat) :=
  Box (4*n) (3*4^n) x y ∧
  (∀ j, j≤n → ∀ k, R j (x+k)=R j (y+k) ∧ D j (x+k)=D j (y+k)) ∧
  ∃ d, n<d ∧ d<2*(y-x) ∧ d+(y-x)<3*4^n ∧ Gap (y-x) d ∧ Echo n (y-x) d ∧
    ∀ t, R d (t+(y-x))= !R d t

/-- The row checks for Echo end before the first allowed age of Box. -/
theorem required (ep : EventuallyPeriodic center) :
    ∃ M, ∀ n, M<n → ∀ r, r<2^n →
      ∃ i j, i<j ∧ j<2^n ∧ Test n (start n r i) (start n r j) := by
  obtain ⟨T,P,hp,per⟩ := ep
  refine ⟨T+24*564*P+2,fun n big r b => ?_⟩
  have n4 : n<4^n := Nat.lt_pow_self (by decide)
  have k2 : 2^n≤4^n := Nat.pow_le_pow_left (by decide) n
  have smp : Sample (4*n) (3*4^n) (2^n) (start n r) := by
    refine ⟨fun i p => ?_,fun i j g _ => step n r g,by omega⟩
    obtain ⟨u,v⟩ := bounds b p
    omega
  obtain ⟨i,j,ij,jl,p,box⟩ := extract hp per (by omega : T≤3*4^n)
    (small hp (by omega : 24*564*P<n)) smp
  let x := start n r i
  let y := start n r j
  have x1 : 9*4^n≤x := (bounds b (by omega : i<2^n)).1
  have y1 : y<10*4^n := (bounds b jl).2
  have lt : x<y := step n r ij
  have md : x%2^n=y%2^n := by
    unfold x y start;rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
  have v : 2^n ∣ y-x := by
    refine ⟨j-i,?_⟩
    unfold x y start
    rw [Nat.add_sub_add_left,←Nat.sub_mul,Nat.mul_comm]
  have cp (t : Nat) (ht : n≤t) : center (t+(y-x))=center t := by
    refine Residues.same per (i:=t+(y-x)) (j:=t) ⟨by omega,by omega,?_⟩
    have e : (y-x)%P=0 := by
      have ex := Nat.mod_add_div x P
      have ey := Nat.mod_add_div y P
      have m : x%P=y%P := p
      rw [show y-x=P*(y/P-x/P) by rw [Nat.mul_sub]; omega,Nat.mul_mod_right]
    rw [Nat.add_mod,e,Nat.add_zero,Nat.mod_mod]
  obtain ⟨d,g,u,w,_,z⟩ := transfer (by omega : 0<y-x) v
  exact ⟨i,j,ij,jl,box,edges (by omega) lt md,d,g,u,by omega,w,echo (by omega) cp w
    (by omega),z⟩

theorem problem1_of_miss (h : ∀ M, ∃ n r, M<n ∧ r<2^n ∧
    ∀ i j, i<j → j<2^n → ¬Test n (start n r i) (start n r j)) : Problem1 := by
  intro ep
  obtain ⟨M,k⟩ := required ep
  obtain ⟨n,r,b,c,z⟩ := h M
  obtain ⟨i,j,p,q,f⟩ := k n b r c
  exact z i j p q f

end Ruliology.CellularAutomata.Rule30Orbit.Link

namespace Ruliology.CellularAutomata.Rule30Orbit.HalfAge
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals Clocks
set_option maxHeartbeats 1500000

def Faithful (B r : Nat) (x : Int → Bool) :=
    (∀ p : Int, p < -(B:Int)+r → x p=cell B p) ∧
    ∀ p : Int, 0≤p → x p=cell B p

def Before (B k : Nat) (x : Int → Bool) :=
    ∀ t, t<k → evol x t 0=center (B+t)

def edit (B k : Nat) (p : Int) := if p= -(k:Int) then !cell B p else cell B p

theorem shadow {B : Nat} {x : Int → Bool} {p : Int}
    (agree : ∀ z, p<z → x z=cell B z) (t : Nat) :
    (∀ z, p+t<z → evol x t z=cell (B+t) z) ∧
    (evol x t (p+t)=cell (B+t) (p+t) ↔ x p=cell B p) := by
  induction t with
  | zero => simpa [evol]
  | succ t ih =>
    obtain ⟨r,f⟩ := ih
    rw [←Nat.add_assoc]
    constructor
    · intro z g
      rw [evol,cell,r (z-1) (by omega),r z (by omega),r (z+1) (by omega)]
    · rw [evol,cell,r (p+((t+1:Nat):Int)) (by omega),r (p+((t+1:Nat):Int)+1) (by omega),
          show p+((t+1:Nat):Int)-1=p+t by omega,←f]
      exact (show ∀ a b c d : Bool, rule a c d=rule b c d ↔ a=b by decide) _ _ _ _

theorem recover {B k : Nat} {x : Int → Bool}
    (a : ∀ p : Int, 0≤p → x p=cell B p) (v : Before B k x) :
    ∀ z : Int, -(k:Int)<z → x z=cell B z := by
  induction k with
  | zero => exact fun z e => a z (by omega)
  | succ k ih =>
    have s := ih (fun t b => v t (by omega))
    intro z b
    by_cases q : -(k:Int)<z
    · exact s z q
    have u := (shadow s k).2
    rw [show -(k:Int)+k=0 by omega] at u
    rw [show z= -(k:Int) by omega]
    exact u.mp (v k (by omega))

theorem exact_site {B k : Nat} {x : Int → Bool}
    (a : ∀ p : Int, 0≤p → x p=cell B p) (v : Before B k x) :
    evol x k 0=center (B+k) ↔ x (-(k:Int))=cell B (-(k:Int)) := by
  have u := (shadow (recover a v) k).2
  rw [show -(k:Int)+k=0 by omega] at u
  exact u

theorem unchanged (B k t : Nat) (z : Int) (g : z< -(k:Int)-t ∨ -(k:Int)+t<z) :
    evol (edit B k) t z=cell (B+t) z := by
  induction t generalizing z with
  | zero =>
    unfold edit
    rw [evol,ite_eq_right (by omega),Nat.add_zero]
  | succ t ih =>
    rw [←Nat.add_assoc,evol,cell,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]

theorem alternative {B k r : Nat} (p : 0<k) (room : k+r≤B) :
    Faithful B r (edit B k) ∧ Before B k (edit B k) ∧ evol (edit B k) k 0≠center (B+k) := by
  have a : Faithful B r (edit B k) := by
    constructor <;> intro z b <;> unfold edit <;> rw [ite_eq_right (by omega)]
  have v : Before B k (edit B k) := fun t b => unchanged B k t 0 (by omega)
  refine ⟨a,v,fun f => ?_⟩
  have n := (exact_site a.2 v).mp f
  unfold edit at n
  rw [ite_eq_left rfl] at n
  cases h : cell B (-(k:Int)) <;> rw [h] at n <;> contradiction

theorem threshold (B r k : Nat) :
    (∃ x, Faithful B r x ∧ Before B k x ∧ evol x k 0≠center (B+k)) ↔
      0<k ∧ k+r≤B := by
  constructor
  · rintro ⟨x,a,v,n⟩
    have z := fun h => n ((exact_site a.2 v).mpr h)
    exact ⟨Nat.lt_of_not_ge (fun b => z (a.2 _ (by omega))),
      Nat.le_of_not_gt (fun b => z (a.1 _ (by omega)))⟩
  · exact fun ⟨p,q⟩ => ⟨_,alternative p q⟩

theorem forced {B r k : Nat} {x : Int → Bool} (a : Faithful B r x)
    (v : Before B k x) (limit : B<k+r) : x=cell B := by
  funext z
  by_cases e : z< -(B:Int)+r
  · exact a.1 z e
  exact recover a.2 v z (by omega)

/-- The edit is invisible on the two moving edge bands forever. At age h
it even preserves the whole segment of the right edge defining the gap. -/
theorem preserve {B k r h d : Nat} (p : 0<k) (room : k+r≤B)
    (hb : B≤h) (pos : 0<h) (target : B+k=d+h) :
    Faithful B r (edit B k) ∧ Before B k (edit B k) ∧
    evol (edit B k) k 0≠center (d+h) ∧
    evol (edit B k) k h=cell (d+h) h ∧
    (∀ j : Nat, j≤d → evol (edit B k) (h-B) ((h:Int)-j)=R j h) ∧
    ∀ t j : Nat, j<r →
      evol (edit B k) t (-(↑(B+t):Int)+j)=cell (B+t) (-(↑(B+t):Int)+j) ∧
      evol (edit B k) t ((↑(B+t):Int)-j)=cell (B+t) ((↑(B+t):Int)-j) := by
  obtain ⟨a,v,n⟩ := alternative p room
  rw [target] at n
  refine ⟨a,v,n,by rw [←target];exact unchanged _ _ _ _ (by omega),?_,?_⟩
  · intro j b
    rw [unchanged B k (h-B) _ (by omega),Nat.add_sub_of_le hb]
    rfl
  · intro t j b
    exact ⟨unchanged _ _ _ _ (by omega),unchanged _ _ _ _ (by omega)⟩

end Ruliology.CellularAutomata.Rule30Orbit.HalfAge

namespace Ruliology.CellularAutomata.Rule30Orbit.Ancestry
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals HalfAge
set_option maxHeartbeats 1800000

/-- One earlier row agreeing sufficiently far to the right is forced
on a larger half-line by a later observation. -/
private theorem pullAux {A s : Nat} {x : Int → Bool} (l : Int)
    (out : ∀ z, l+s<z → evol x s z=cell (A+s) z)
    (n : Nat) (base : ∀ z, l+n<z → x z=cell A z) :
    ∀ z, l<z → x z=cell A z := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    apply ih
    intro z b
    by_cases a : l+((n+1:Nat):Int)<z
    · exact base z a
    apply (shadow (p:=z) (B:=A) (x:=x) (fun w f => base w (by omega)) s).2.mp
    exact out _ (by omega)

theorem pull {A s : Nat} {x : Int → Bool} {l : Int}
    (tail : ∀ z : Int, (A:Int)<z → x z=cell A z)
    (out : ∀ z, l+s<z → evol x s z=cell (A+s) z) :
    ∀ z, l<z → x z=cell A z :=
  pullAux l out ((A:Int)-l).toNat (fun z h => tail z (by omega))

theorem advance (x : Int → Bool) (s k : Nat) (z : Int) :
    evol (evol x s) k z=evol x (s+k) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,evol,ih,ih,ih];rfl

/-- At age A only the exterior and the outer r cells at the left edge
are fixed. At age A+s the nonnegative half is observed. -/
def Ancestor (A s r : Nat) (x : Int → Bool) :=
    (∀ z : Int, (A:Int)<z → x z=cell A z) ∧
    (∀ z : Int, z< -(A:Int)+r → x z=cell A z) ∧
    ∀ z : Int, 0≤z → evol x s z=cell (A+s) z

theorem lift {A s r k : Nat} {x : Int → Bool}
    (a : Ancestor A s r x) (v : Before (A+s) k (evol x s)) :
    ∀ z : Int, -((s+k:Nat):Int)<z → x z=cell A z := by
  apply pull a.1
  intro z b
  exact recover a.2.2 v z (by omega)

theorem fork {A s r k : Nat} {x : Int → Bool}
    (a : Ancestor A s r x) (v : Before (A+s) k (evol x s)) :
    evol (evol x s) k 0=center (A+s+k) ↔
    x (-((s+k:Nat):Int))=cell A (-((s+k:Nat):Int)) := by
  have b := (shadow (lift a v) (s+k)).2
  rw [show -((s+k:Nat):Int)+((s+k:Nat):Int)=0 by omega,←Nat.add_assoc] at b
  rw [advance]
  exact b

theorem threshold (A s r k : Nat) :
    (∃ x, Ancestor A s r x ∧ Before (A+s) k (evol x s) ∧
      evol (evol x s) k 0≠center (A+s+k)) ↔ 0<k ∧ s+k+r≤A := by
  constructor
  · rintro ⟨x,a,v,w⟩
    have n : 0<k := by
      apply Classical.byContradiction;intro h
      have e : k=0 := by omega
      subst k
      exact w (a.2.2 0 (by decide))
    exact ⟨n,Nat.le_of_not_gt (fun b => w ((fork a v).mpr (a.2.1 _ (by omega))))⟩
  · rintro ⟨p,b⟩
    obtain ⟨f,q,n⟩ := alternative (by omega : 0<s+k) b
    refine ⟨edit A (s+k),⟨fun z h => f.2 z (by omega),f.1,
      fun z h => unchanged _ _ _ _ (by omega)⟩,?_,?_⟩
    · intro t b
      rw [advance,Nat.add_assoc]
      exact q (s+t) (by omega)
    · rwa [advance,Nat.add_assoc]

theorem unique {A s r k : Nat} {x : Int → Bool}
    (a : Ancestor A s r x) (v : Before (A+s) k (evol x s)) (b : A<s+k+r) :
    x=cell A := by
  funext z
  by_cases u : z< -(A:Int)+r
  · exact a.2.1 _ u
  · exact lift a v z (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Ancestry

namespace Ruliology.CellularAutomata.Rule30Orbit.FreeBlock
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals HalfAge Ancestry
set_option maxHeartbeats 1900000

private theorem cone {x y : Int → Bool} {p : Int}
    (e : ∀ z, p≤z → x z=y z) (t : Nat) :
    ∀ z, p+t≤z → evol x t z=evol y t z := by
  induction t with
  | zero => simpa [evol]
  | succ t ih =>
    intro z b
    rw [evol,evol,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]

theorem left {A r : Nat} {x : Int → Bool}
    (a : ∀ z : Int, z< -(A:Int)+r → x z=cell A z) (t : Nat) :
    ∀ z : Int, z< -((A+t:Nat):Int)+r → evol x t z=cell (A+t) z := by
  induction t with
  | zero => simpa [evol]
  | succ t ih =>
    intro z b
    rw [←Nat.add_assoc,evol,cell,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]

/-- The preserved right diagonals extend from the right edge all the
way through the center of the observed row at age A+s. -/
def Stable (A s r : Nat) (x : Int → Bool) :=
    (∀ t j : Nat, j≤A+s → evol x t ((↑(A+t):Int)-j)=R j (A+t)) ∧
    ∀ t : Nat, ∀ z : Int, z< -((A+t:Nat):Int)+r → evol x t z=cell (A+t) z

theorem stable {A s r : Nat} {x : Int → Bool} (a : Ancestor A s r x) :
    Stable A s r x := by
  have e : ∀ z : Int, -((s+1:Nat):Int)<z → x z=cell A z :=
    pull a.1 (fun z b => a.2.2 z (by omega))
  refine ⟨fun t j h => ?_,left a.2.1⟩
  exact (shadow e t).1 _ (by omega)

/-- There is a single finite row realizing all the prescribed readings.
Outside its [-(s+q), -s) interval it can be the literal singleton row. -/
theorem write {A s q r : Nat} (b : s+q+r≤A) (w : Nat → Bool) :
    ∃ x, Ancestor A s r x ∧ Stable A s r x ∧
      (∀ z : Int, z< -((s+q:Nat):Int) ∨ -(s:Int)≤z → x z=cell A z) ∧
      ∀ i, 0<i → i≤q → evol x (s+i) 0=w i := by
  let target := fun t => if t≤s then center (A+t) else w (t-s)
  let y := conf (cell A) target
  have h := realize (cell A) target
  have g : ∀ z : Int, 0≤z → y z=cell A z := by
    intro z p
    by_cases e : z=0
    · subst z
      have a : y 0=target 0 := h.2 0
      rw [a]; simp [target,center]
    exact h.1 z (by omega)
  have pre : Before A (s+1) y := by
    intro t j
    exact (h.2 t).trans (ite_eq_left (by omega))
  have c := recover g pre
  let x := fun z : Int => if z< -((s+q:Nat):Int) then cell A z else y z
  have same (z : Int) (u : z< -((s+q:Nat):Int) ∨ -(s:Int)≤z) :
      x z=cell A z := by
    unfold x
    split
    · rfl
    · exact c z (by omega)
  have a : Ancestor A s r x := by
    refine ⟨fun z p => same _ (by omega),fun z p => same _ (by omega),?_⟩
    intro z p
    exact (shadow (B:=A) (p:= -((s+1:Nat):Int)) (x:=x)
      (fun z h => same _ (by omega)) s).1 z (by omega)
  refine ⟨x,a,stable a,same,?_⟩
  intro i p v
  have f : ∀ z, -((s+q:Nat):Int)≤z → x z=y z :=
    fun z u => by unfold x;rw [ite_eq_right (by omega)]
  rw [cone f (s+i) 0 (by omega)]
  change evol (conf (cell A) target) _ _=_
  rw [h.2]
  unfold target
  rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem capacity (A s r q : Nat) (p : 0<q) :
    (∀ w : Nat → Bool, ∃ x, Ancestor A s r x ∧ Stable A s r x ∧
      ∀ i, 0<i → i≤q → evol x (s+i) 0=w i) ↔ s+q+r≤A := by
  constructor
  · intro can
    let w := fun i => if i=q then !center (A+s+i) else center (A+s+i)
    obtain ⟨x,a,_,u⟩ := can w
    apply ((Ancestry.threshold A s r q).mp _).2
    refine ⟨x,a,?_,?_⟩
    · intro t l
      by_cases e : t=0
      · subst t
        exact a.2.2 0 (by decide)
      rw [advance,u _ (by omega) (by omega)]
      unfold w
      rw [ite_eq_right (by omega)]
    · rw [advance,u _ p (by omega)]
      unfold w
      rw [ite_eq_left rfl]
      cases center (A+s+q) <;> decide
  · intro b w
    obtain ⟨x,a,h,_,v⟩ := write b w
    exact ⟨x,a,h,v⟩
end Ruliology.CellularAutomata.Rule30Orbit.FreeBlock

namespace Ruliology.CellularAutomata.Rule30Orbit.Balance
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 1800000

theorem oddpart (P : Nat) (p : 0<P) :
    ∃ v k : Nat, P=(2*k+1)*2^v := by
  induction P using Nat.strongRecOn with
  | ind P ih =>
    by_cases even : P%2=0
    · obtain ⟨v,k,f⟩ := ih (P/2) (by omega) (by omega)
      exact ⟨v+1,k,by rw [Nat.pow_succ,←Nat.mul_assoc,←f];omega⟩
    · exact ⟨0,P/2,by rw [Nat.pow_zero,Nat.mul_one];omega⟩

theorem toggle {h d : Nat} (p : 0<h) (g : Gap h d) (k t : Nat) :
    R d (t+(2*k+1)*h)= !R d t := by
  obtain ⟨e,_,_,u,_,f⟩ := transfer (n:=0) p (by simp)
  rw [Clocks.unique u g] at f
  induction k with
  | zero => simpa using f t
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega,Nat.succ_mul,Nat.succ_mul,
      ←Nat.add_assoc,←Nat.add_assoc,f,f,ih]
    simp

def sign (a b : Bool) : Int := if a=b then 1 else -1

def observe (h d t i : Nat) : Int :=
    sign (R d (t+i*h)) (center (t+i*h))

def tally (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | n+1 => tally f a n + f (a+n)

private theorem add (f : Nat → Int) (a m n : Nat) :
    tally f a (m+n)=tally f a m + tally f (a+m) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [←Nat.add_assoc,tally,ih,tally,Int.add_assoc,Nat.add_assoc]

theorem bounded {f : Nat → Int} {q : Nat}
    (unit : ∀ i, -1≤f i ∧ f i≤1) (flips : ∀ i, f (i+q)= -f i)
    (a n : Nat) : -(q:Int)≤tally f a n ∧ tally f a n≤q := by
  have size (b m : Nat) : -(m:Int)≤tally f b m ∧ tally f b m≤m := by
    induction m with
    | zero => simp [tally]
    | succ m ih => rw [tally];have u := unit (b+m);omega
  have neg : tally f (a+q) n= -tally f a n := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [tally,tally,show a+q+n=a+n+q by omega,flips,ih];omega
  have l := add f a n q
  rw [Nat.add_comm n q,add f a q n,neg] at l
  have x := size a q
  have y := size (a+n) q
  omega

theorem shift {T v k : Nat}
    (per : ∀ t, T≤t → center (t+(2*k+1)*2^v)=center t)
    {h d t : Nat} (p : 0<h) (g : Gap h d) (b : 2^v ∣ h) (late : T≤t)
    (i : Nat) : observe h d t (i+(2*k+1))= -observe h d t i := by
  have e : center (t+i*h+(2*k+1)*h)=center (t+i*h) := by
    obtain ⟨u,w⟩ := b
    rw [show (2*k+1)*h=u*((2*k+1)*2^v) by rw [w];ac_rfl]
    exact periodic_mul per _ _ (by omega)
  unfold observe
  rw [Nat.add_mul,←Nat.add_assoc,e,toggle p g]
  exact (show ∀ a b : Bool, sign (!a) b= -sign a b by decide) _ _

/-- One odd bound, simultaneous for every lag with a sufficiently large
power of two dividing it, every starting index and every length. -/
theorem uniform (ep : EventuallyPeriodic center) :
    ∃ m q : Nat, ∀ h d t, 0<h → 2^m ∣ h → Gap h d → d≤t →
    ∀ a n, -(q:Int)≤tally (observe h d t) a n ∧ tally (observe h d t) a n≤q := by
  obtain ⟨T,P,p,per⟩ := ep
  obtain ⟨v,k,e⟩ := oddpart P p
  rw [e] at per
  refine ⟨T+v,2*k+1,fun h d t pos div g ht => ?_⟩
  obtain ⟨u,b,_,f,_⟩ := transfer pos div
  have eq := Clocks.unique f g
  apply bounded _ (shift per pos g (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) div)
    (by omega : T≤t))
  intro i
  unfold observe sign
  split <;> omega

theorem problem1_of_bias (b : ∀ M : Nat, ∃ h d t a n, 0<h ∧ 2^M ∣ h ∧
    Gap h d ∧ d≤t ∧ ((M:Int)<tally (observe h d t) a n ∨
    tally (observe h d t) a n< -(M:Int))) : Problem1 := by
  intro ep
  obtain ⟨m,q,v⟩ := uniform ep
  obtain ⟨h,d,t,a,n,p,k,g,u,f⟩ := b (m+q)
  have l := v h d t p (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) k) g u a n
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Balance

namespace Ruliology.CellularAutomata.Rule30Orbit.Imitation
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals Clocks Ancestry FreeBlock Balance
set_option maxHeartbeats 2000000

/-- All comparisons are made on one trajectory starting at age A.
At ages A+1+i*h the second site is exactly d places from the right edge. -/
def observed (x : Int → Bool) (A h d i : Nat) :=
  let k := 1+i*h
  sign (evol x k ((↑(A+k):Int)-d)) (evol x k 0)

/-- One ordinary finite configuration realizes any desired string of
matches and mismatches. Its entire moving diagonal d is genuine. -/
theorem patterns {A h d r n : Nat} (p : 0<h) (c : d≤A)
    (room : 1+n*h+r≤A) (w : Nat → Bool) :
    ∃ x, Ancestor A 0 r x ∧ Stable A 0 r x ∧
      ∀ i, i≤n → observed x A h d i=(if w i then (1:Int) else -1) := by
  let target := fun j : Nat => if w ((j-1)/h) then R d (A+j) else !R d (A+j)
  obtain ⟨x,a,b,_,f⟩ := write (s:=0) (q:=1+n*h) (A:=A) (r:=r) (by omega) target
  refine ⟨x,a,b,fun i l => ?_⟩
  have u := f (1+i*h) (by omega) (by have := Nat.mul_le_mul_right h l;omega)
  rw [Nat.zero_add] at u
  unfold observed
  dsimp only
  rw [b.1 _ d c,u]
  unfold target
  rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel _ p]
  cases w i <;> cases R d (A+(1+i*h)) <;> decide

theorem full_bias {A h d r n : Nat} (p : 0<h) (c : d≤A)
    (room : 1+n*h+r≤A) :
    ∃ x, Ancestor A 0 r x ∧ Stable A 0 r x ∧
      tally (observed x A h d) 0 (n+1)=((n+1:Nat):Int) := by
  obtain ⟨x,a,b,z⟩ := patterns p c room (fun _ => true)
  refine ⟨x,a,b,?_⟩
  suffices ∀ m : Nat, m≤n+1 → tally (observed x A h d) 0 m=(m:Int) from this _ (by omega)
  intro m
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    intro l
    rw [tally,ih (by omega),z _ (by omega)]
    simp

/-- Example at every scale. The start A increases with the scale.
This is deliberately NOT a common singleton prehistory. -/
theorem grids (n : Nat) :
    ∃ A d x, Gap (2^n) d ∧ Ancestor A 0 (2^n) x ∧ Stable A 0 (2^n) x ∧
      tally (observed x A (2^n) d) 0 (2^n+1)=((2^n+1:Nat):Int) := by
  have p : 0<2^n := Nat.pow_pos (by decide)
  obtain ⟨d,_,_,g,_⟩ := transfer (n:=n) p (Nat.dvd_refl _)
  let A := d+1+2^n*2^n+2^n
  obtain ⟨x,a,b,e⟩ := full_bias (A:=A) (d:=d) (n:=2^n) (r:=2^n) p
    (by unfold A;omega) (by unfold A;omega)
  exact ⟨A,d,x,g,a,b,e⟩

end Ruliology.CellularAutomata.Rule30Orbit.Imitation
