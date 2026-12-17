module

public import Ruliology.CellularAutomata.Rule30Orbit.Bands
public import Ruliology.CellularAutomata.Rule30Orbit.Discrepancy
public import Ruliology.CellularAutomata.Rule30Orbit.Landings
public import Ruliology.CellularAutomata.Rule30Orbit.Phases
public import Ruliology.CellularAutomata.Rule30Orbit.Valuations

/-!
# Rule 30 orbit comparisons — Lags

Count meetings at related lags using common divisors. Apply the bounds
to switching and return tests without fixing the hypothetical period.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.LagFrame
open Rule30Jen Rule30Prize WestTree Sight Budget Coupling
set_option maxHeartbeats 3500000

/-- Both full windows are confined to [n,2n). Only the two neighbors
are observed. The center is not a test input. -/
def Visible (n w p : Nat) := ∃ t, n≤t ∧ t+p+w<2*n ∧
  (∀ i, i<w → a (t+i)=a (t+p+i)) ∧
  a (t+w)≠a (t+p+w) ∧ e (t+w)≠e (t+p+w)

/-- On vertices i with i*h≤H, distinct vertices of equal color must
give a visible lag. Equivalently, color the graph of missing lags. -/
def Paint (n H w h : Nat) :=
  ∃ f : Nat → Nat, (∀ i, f i<budget w) ∧
    ∀ i j, i<j → j*h≤H → f i=f j → Visible n w ((j-i)*h)

private theorem first {n H w x y : Nat} (s : Same x y) (l : n≤x) (u : y≤n+H)
    (big : 2^(7*H+8)≤n) (lt : x<y) (lead : Cylinder.Lead a center w x y) :
    Visible n w (y-x) := by
  obtain ⟨d,b,_,g,z,_⟩ := lead
  have old : 2^(3*(2*H-(y-x))+4*(y-x)+8)≤x :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : 3*(2*H-(y-x))+4*(y-x)+8≤7*H+8))
      (Nat.le_trans big l)
  obtain ⟨i,r,v⟩ := LogBand.window (p:=y-x) (m:=2*H-(y-x)) (by omega) old
  rw [show x+i+(y-x)=y+i by omega] at v
  have le : d≤i := by
    apply Classical.byContradiction
    intro bad
    rcases v with t|t
    · exact t (s i).symm
    exact t (g i (by omega)).symm
  have late : Same (x+d) (y+d) := fun k => by
    rw [Nat.add_assoc,Nat.add_assoc y];exact s _
  have e' : e (x+d)≠e (y+d) :=
    fun b => z ((reflected late (white late z)).mpr b)
  refine ⟨x+(d-w),by omega,by omega,?_,?_,?_⟩
  · intro j rj
    rw [show x+(d-w)+(y-x)=y+(d-w) by omega,Nat.add_assoc,Nat.add_assoc y]
    exact g _ (by omega)
  · rwa [show x+(d-w)+(y-x)+w=y+d by omega,show x+(d-w)+w=x+d by omega]
  · rwa [show x+(d-w)+(y-x)+w=y+d by omega,show x+(d-w)+w=x+d by omega]

theorem paint {T h n w H : Nat} (p : 0<h) (q : Regular h T) (a : T≤n)
    (large : 8≤w) (old : 2^(7*H+8)≤n) : Paint n H w h := by
  obtain ⟨L,b,c,g⟩ := color (T:=n) (P:=h) (fun t u => q t (by omega)) w large
  let f := fun i => L.idxOf (stamp w (n+i*h))
  have len (i : Nat) : f i<L.length := List.idxOf_lt_length_iff.mpr (c i)
  refine ⟨f,fun i => Nat.lt_of_lt_of_le (len i) b,?_⟩
  intro i j ij lim eq
  have e : stamp w (n+i*h)=stamp w (n+j*h) := by
    have a1 : L[f i]'(len i)=stamp w (n+i*h) := List.getElem_idxOf (len i)
    have a2 : L[f j]'(len j)=stamp w (n+j*h) := List.getElem_idxOf (len j)
    rw [←a1,←a2];congr
  have lt := Nat.mul_lt_mul_of_pos_right ij p
  have s : Same (n+i*h) (n+j*h) :=
    aligned q (by omega) (by omega) (Nat.add_mul_mod_self_right _ _ _) (Nat.add_mul_mod_self_right _ _ _)
  rw [show (j-i)*h=(n+j*h)-(n+i*h) by rw [Nat.sub_mul];omega]
  exact first s (by omega) (by omega) old (by omega)
    ((Cylinder.trace_iff large (by omega)).mp (g i j ij p e))

/-- At most budget w left translates of the visible index set together
with zero cover [0,H/h]. Unused representatives may be zero. -/
def Tiles (n H w h : Nat) := ∃ b : Nat → Nat, ∀ i, i*h≤H →
  ∃ j, j<budget w ∧ (b j=i ∨ (b j<i ∧ Visible n w ((i-b j)*h)))

private theorem least (f : Nat → Nat) (j : Nat) :
    ∃ b, ∀ i, f i=j → b≤i ∧ f b=j := by
  by_cases e : ∃ i, f i=j
  · obtain ⟨i,v⟩ := e
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases u : ∃ a, a<i ∧ f a=j
      · obtain ⟨a,l,g⟩ := u;exact ih a l g
      exact ⟨i,fun a g => ⟨Classical.byContradiction fun b => u ⟨a,by omega,g⟩,v⟩⟩
  exact ⟨0,fun i g => False.elim (e ⟨_,g⟩)⟩

theorem tiles {n H w h : Nat} (f : Paint n H w h) : Tiles n H w h := by
  obtain ⟨g,b,u⟩ := f
  let m := fun j => Classical.choose (least g j)
  refine ⟨m,fun i l => ⟨g i,b i,?_⟩⟩
  have p : m (g i)≤i ∧ g (m (g i))=g i := Classical.choose_spec (least g (g i)) i rfl
  by_cases q : m (g i)=i
  · exact Or.inl q
  exact Or.inr ⟨by omega,u _ _ (by omega) l p.2⟩

/-- On arbitrarily chosen shifts, not only a consecutive progression. -/
theorem clique {n H w h L : Nat} (f : Paint n H w h)
    (s : Nat → Nat) (b : ∀ j, j<L → s j*h≤H)
    (bad : ∀ i j, i<j → j<L → s i<s j ∧ ¬Visible n w ((s j-s i)*h)) :
    L≤budget w := by
  obtain ⟨g,k,u⟩ := f
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => g (s i)) (fun i _ => k _)
  intro i j hi hj e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim ((bad i j l hj).2 (u _ _ (bad i j l hj).1 (b j hj) e))
  · exact l
  exact False.elim ((bad j i l hi).2 (u _ _ (bad j i l hi).1 (b i hi) e.symm))

theorem short_lag {T h n w : Nat} (p : 0<h) (q : Regular h T) (a : T≤n)
    (large : 8≤w) (old : 2^(7*(budget w*h)+8)≤n) :
    ∃ j, 0<j ∧ j≤budget w ∧ Visible n w (j*h) := by
  apply Classical.byContradiction
  intro no
  have u := paint p q a large old
  have m := clique (L:=budget w+1) u (fun i => i)
    (fun i l => Nat.mul_le_mul_right _ (by omega))
    (fun i j v b => ⟨v,fun z => no ⟨j-i,by omega,by omega,z⟩⟩)
  omega

/-- Testing a cofinal system of candidate multiples suffices. -/
theorem problem1_of_missing
    (test : ∀ h A, 0<h → ∃ d n H w, 0<d ∧ A≤n ∧ 8≤w ∧
      2^(7*H+8)≤n ∧ ¬Paint n H w (h*d)) : Problem1 := by
  rintro ⟨A,h,p,q⟩
  obtain ⟨d,n,H,w,v,a,b,l,c⟩ := test h A p
  have per : Regular (h*d) A := by
    intro t g;rw [Nat.mul_comm]
    exact periodic_mul q d t g
  exact c (paint (Nat.mul_pos p v) per a b l)

end Ruliology.CellularAutomata.Rule30Orbit.LagFrame

namespace Ruliology.CellularAutomata.Rule30Orbit.RungLag
open Rule30Jen Rule30Prize Stock EastCode Placement Coupling WestTree Grow
open RungScan Ceiling Bridge
set_option maxHeartbeats 3000000

/-- A lag divisible by g only compares phases inside g residue classes.
If the last h−g comparisons all agree, the next comparison agrees too. -/
theorem step {T h g a L : Nat} (p : 0<h) (q : Regular h T) (u : T≤a)
    (gh : g ∣ h) (gl : g ∣ L) (w : Word a (a+L) (h-g)) :
    center (a+(h-g))=center (a+L+(h-g)) := by
  let d := h-g
  have dg : g ∣ d := Nat.dvd_sub gh (Nat.dvd_refl _)
  have gg : 0<g := by
    apply Classical.byContradiction
    intro f
    rw [show g=0 by omega,Nat.zero_dvd] at gh
    omega
  have jump {s b : Nat} (sb : s%h=b%h) (v : T≤s) (z : T≤b) :
      center s=center b := aligned q v z sb rfl 0
  have chain (s i : Nat) (l : i+s=h) : center (a+d+i*L)=center (a+d) := by
    induction s generalizing i with
    | zero =>
      rw [show i=h by omega]
      apply jump _ (by omega) (by omega)
      rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
    | succ s ih =>
      have ih := ih (i+1) (by omega)
      let r := (d+i*L)%h
      have eql : (a+d+i*L)%h=(a+r)%h := by
        unfold r;rw [Nat.add_assoc,Nat.add_mod_mod]
      have modg : g ∣ r :=
        (Nat.dvd_mod_iff gh).mpr (Nat.dvd_add dg (Nat.dvd_trans gl (Nat.dvd_mul_left _ i)))
      have lt : r<h := Nat.mod_lt _ p
      have low := Nat.le_of_dvd (show 0<h-r by omega) (Nat.dvd_sub gh modg)
      have s : r≤d := by unfold d;omega
      have c := jump eql (by omega) (by omega)
      by_cases eq : r=d
      · rwa [eq] at c
      rw [c,w r (by omega)]
      apply Eq.trans _ ih
      apply jump _ (by omega) (by omega)
      rw [Nat.succ_mul,show a+d+(i*L+L)=a+d+i*L+L by omega,
        show a+L+r=a+r+L by omega,Nat.add_mod,Nat.add_mod (a+d+i*L),eql]
  have e := chain (h-1) 1 (by omega)
  rw [Nat.one_mul,show a+d+L=a+L+d by omega] at e
  exact e.symm

/-- Floor is applied to the two decoded ages. An early first visit
charges at most the distance to entry. -/
theorem force {T h g a L k : Nat} (p : 0<h) (q : Regular h T)
    (gh : g ∣ h) (gl : g ∣ L) (w : Word a (a+L) k)
    (m : h+(T-a)≤k+g) : Same a (a+L) := by
  have := Nat.le_of_dvd p gh
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n<k
    · exact w n e
    have eq := step p q (a:=a+n-(h-g)) (by omega) gh gl (by
      intro i hi
      rw [show a+n-(h-g)+i=a+(n-(h-g)+i) by omega,
        show a+n-(h-g)+L+i=a+L+(n-(h-g)+i) by omega]
      exact ih _ (by omega))
    rwa [show a+n-(h-g)+(h-g)=a+n by omega,
       show a+n-(h-g)+L+(h-g)=a+L+n by omega] at eq

theorem bound {T h w k x L g : Nat} (p : 0<h) (q : Regular h T)
    (gh : g ∣ h) (gl : g ∣ L) (s : Split w k x (x+L)) :
    k+g<h+(T-startAge w x) := by
  have ages : startAge w (x+L)=startAge w x+L := by
    unfold startAge
    rw [←(collision s.1).1]
    have := age w x
    omega
  obtain ⟨r,a,d⟩ := s
  rw [ages] at a
  apply Classical.byContradiction
  intro z
  apply d
  rw [fibres r]
  change Word (startAge w x) (startAge w (x+L)) _
  rw [ages]
  exact fun _ _ => force p q gh gl a (by omega) _

theorem gcd_bound {T h w k x L : Nat} (p : 0<h) (q : Regular h T)
    (s : Split w k x (x+L)) :
    k+Nat.gcd h L<h+(T-startAge w x) :=
  bound p q (Nat.gcd_dvd_left h L) (Nat.gcd_dvd_right h L) s

theorem problem1_of_lags
    (a : ∀ T h : Nat, 0<h → ∃ w k x L, Split w k x (x+L) ∧
      h+(T-startAge w x)≤k+Nat.gcd h L) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,_,s,g⟩ := a T h p
  exact Nat.not_lt_of_ge g (gcd_bound p q s)

end Ruliology.CellularAutomata.Rule30Orbit.RungLag

namespace Ruliology.CellularAutomata.Rule30Orbit.LagEscape
open Rule30Jen Rule30Prize WestTree Coupling Stock EastCode Annulus DigitPack EscapePatch
set_option maxHeartbeats 3500000

def Tile (x L w : Nat) := ∀ j, j≤w → actual x (j+L)=actual x j

def Clash (t p n w : Nat) := Rim t (t+p) n w ∧ ¬Read t (t+p) n

private theorem fill {x y L w : Nat} (v : 0<L) (a : Tile x L w) (b : Tile y L w)
    (z : ∀ j, j<L → actual x j=actual y j) :
    ∀ j, j≤w → actual x j=actual y j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l
    by_cases h : j<L
    · exact z _ h
    have e := (a (j-L) (by omega)).trans ((ih (j-L) (by omega) (by omega)).trans
      (b (j-L) (by omega)).symm)
    rwa [Nat.sub_add_cancel (by omega : L≤j)] at e

private theorem forbid {t p n L w : Nat} (v : 0<L) (a : Tile t L w) (b : Tile (t+p) L w)
    (l : n≤w) : ¬Clash t p n (n+L) := by
  rintro ⟨r,h⟩
  apply h
  have eq (d : Nat) : ∀ i, i+d=n → actual t i=actual (t+p) i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hi
      rw [←a i (by omega),←b i (by omega)]
      by_cases u : n<i+L
      · exact r _ u (by omega)
      exact ih (d-L) (by omega) (i+L) (by omega)
  exact fun j l => eq (n-(j+1)) (j+1) (by omega)

private theorem forward {x y w : Nat} (e : Read x y w) (s : Same x y) (u : Nat) :
    ∀ i, i+u≤w → actual (x+u) i=actual (y+u) i := by
  induction u with
  | zero =>
    intro i l
    cases i with
    | zero => exact s 0
    | succ j => exact e j l
  | succ u ih =>
    intro i l
    cases i with
    | zero => exact s (u+1)
    | succ j =>
      rw [←Nat.add_assoc,←Nat.add_assoc,actual_law,actual_law,ih j (by omega),
        ih (j+1) (by omega),ih (j+2) (by omega)]

private theorem collision {t L w : Nat}
    (v : 0<L) (tile : ∀ i, i≤2^L → Tile (t+i) L w) :
    ∃ a b, a<b ∧ b≤2^L ∧ ∀ i, i≤w → actual (t+a) i=actual (t+b) i := by
  apply Classical.byContradiction
  intro bad
  have c := Rule30LeftUnbounded.pigeonhole (2^L) (2^L+1)
    (fun i => binary L (actual (t+i))) (fun i _ => fits _ _) (by
      intro a b x y e
      rcases Nat.lt_trichotomy a b with u|u|u
      · exact False.elim (bad ⟨a,b,u,by omega,fill v (tile a (by omega)) (tile b (by omega)) (bits e)⟩)
      · exact u
      exact False.elim (bad ⟨b,a,u,by omega,fill v (tile b (by omega)) (tile a (by omega)) (bits e.symm)⟩))
  omega

private theorem cycle {t h T a b L w : Nat} (v : 0<L) (hp : 0<h) (q : Regular h T)
    (old : T≤t) (bound : h+L≤w)
    (pre : ∀ i, i≤w → actual (t+a) i=actual (t+b) i)
    (tile : ∀ i, i≤b+h → Tile (t+i) L w)
    (lt : a<b) : Same (t+a) (t+b) := by
  have eq (u : Nat) (ul : u<h) :
      ∀ i, i+u≤w → actual (t+a+u) i=actual (t+b+u) i := by
    induction u with
    | zero => exact pre
    | succ u ih =>
      have k (i : Nat) (l : i+u≤w) : actual (t+a+u) i=actual (t+b+u) i := ih (by omega) _ l
      intro i l
      cases i with
      | succ j =>
        rw [←Nat.add_assoc,←Nat.add_assoc,actual_law,actual_law,k j (by omega),
          k (j+1) (by omega),k (j+2) (by omega)]
      | zero =>
        rw [Nat.add_assoc t a,Nat.add_assoc t b,←tile (a+(u+1)) (by omega) 0 (by omega),
          ←tile (b+(u+1)) (by omega) 0 (by omega),Nat.zero_add,
          ←Nat.add_assoc,←Nat.add_assoc]
        obtain ⟨j,rfl⟩ : ∃ j, L=j+1 := ⟨L-1,by omega⟩
        rw [←Nat.add_assoc,←Nat.add_assoc,actual_law,actual_law,k j (by omega),
          k (j+1) (by omega),k (j+2) (by omega)]
  intro i
  have red (r : Nat) : center (r+t+i)=center (r+t+i%h) := by
    exact aligned q (x:=r+t+i) (y:=r+t+i%h) (by omega) (by omega)
      (Nat.add_mod_mod (r+t) i h).symm rfl 0
  rw [Nat.add_comm t a, Nat.add_comm t b,red a,red b,Nat.add_comm a t,Nat.add_comm b t]
  exact eq _ (Nat.mod_lt i hp) 0 (by have := Nat.mod_lt i hp;omega)


/-- A lagged disagreement with matching sites n+1 through n+L
cannot be preceded by an entire strip of L-periodic windows.
No relation between p and h is required. -/
theorem leave {t h T p n L N w : Nat} (v : 0<L) (hp : 0<h) (q : Regular h T)
    (old : T≤t) (wait : 2^L+h≤N) (wide : n+L+N+p≤w)
    (bad : Clash (t+N) p n (n+L)) :
    ∃ i, i≤2^L+h+p ∧ ¬Tile (t+i) L w := by
  apply Classical.byContradiction
  intro no
  have tile (i : Nat) (l : i≤2^L+h+p) : Tile (t+i) L w :=
    Classical.byContradiction fun n => no ⟨i,l,n⟩
  obtain ⟨a,b,l,r,e⟩ := collision v (fun i f => tile i (by omega))
  have clock := cycle v hp q old (by omega) e (fun i f => tile i (by omega)) l
  have walk := forward (w:=w) (x:=t+a) (y:=t+b) (fun j h => e _ h) clock
  have avoid (m : Nat) (u : m≤N) : ¬Clash (t+m) p n (n+L) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases y : m<b
      · apply forbid v (tile m (by omega)) _ (by omega)
        rw [Nat.add_assoc]
        exact tile _ (by omega)
      let j := a+(m-b)
      have go (s i : Nat) (z : s≤p) (f : i≤n+L) :
          actual (t+j+s) i=actual (t+m+s) i := by
        have g := walk (m-b+s) i (by omega)
        rwa [show t+a+(m-b+s)=t+j+s by unfold j;omega,
          show t+b+(m-b+s)=t+m+s by omega] at g
      intro clash
      apply ih j (by unfold j;omega) (by unfold j;omega)
      constructor
      · intro i d z
        exact (go 0 i (by omega) z).trans ((clash.1 _ d z).trans (go p i (by omega) z).symm)
      intro read
      apply clash.2
      intro i z
      exact (go 0 (i+1) (by omega) (by omega)).symm.trans
        ((read i z).trans (go p _ (by omega) (by omega)))
  exact avoid N (by omega) bad

private theorem cone {t L : Nat} {a b : Int} (p : Patch t L a b) (u : Nat) :
    Patch (t+u) L (a+u) (b-u) := by
  induction u with
  | zero => simpa using p
  | succ u ih =>
    intro i l r
    rw [←Nat.add_assoc,cell,cell,
      show i+L-1=i-1+L by omega,show i+L+1=i+1+L by omega,
      ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),
      ih (i+1) (by omega) (by omega)]

/-- If one goes N ticks back from the first visit, an L-periodic
spatial patch there cannot cover the indicated interval. -/
theorem ancestor {t h T p n L N : Nat} (v : 0<L) (hp : 0<h) (q : Regular h T)
    (old : T≤t) (wait : 2^L+h+p+n+1≤N)
    (bad : Clash (t+N) p n (n+L)) :
    ¬Patch t L ((n:Int)+1-N) (n+L+2*(N:Int)+p) := by
  intro patch
  obtain ⟨i,z,g⟩ := leave (w:=n+L+N+p) v hp q old (by omega) (by omega) bad
  apply g
  intro j u
  have f := cone patch i (j:Int) (by omega) (by omega)
  simpa [actual] using f


private theorem up {N t L K : Nat} {a b : Int}
    (l : 0<L) (u : 6^N*L≤K) (g : Patch (t+N) L a b) :
    ∃ d, 0<d ∧ d≤K ∧ Patch t d (a-N) (b-↑(N*(10*K))) := by
  induction N generalizing a b L with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at u
    exact ⟨L,l,u,by simpa using g⟩
  | succ N ih =>
    have le : L≤K := Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.pow_pos (by decide))) u
    rw [←Nat.add_assoc] at g
    have p := retreat l g
    rw [Nat.pow_succ,Nat.mul_assoc] at u
    obtain ⟨d,v,j,f⟩ := ih (by omega) u p
    refine ⟨d,v,j,?_⟩
    rw [Nat.succ_mul]
    exact fun i s z => f i (by omega) (by omega)

def cap (p N : Nat) := 6^N * 2^(2*p)
def reach (p n M N : Nat) := n+M+2*N+p+N*(10*cap p N)+2*2^(2*p)+1

private theorem tiled {x p n w K : Nat}
    (u : 0<p) (l : n+K+2*2^(2*p)+1≤w) (g : Rim x (x+p) n w) :
    ∃ L, 0<L ∧ L≤2^(2*p) ∧ Patch x L (n+1:Int) (n+K:Int) := by
  have b : Confinement.Band p (x+n+1) x (x+w) := by
    intro j s z
    have h := g (j-x) (by omega) (by omega)
    unfold actual at h
    rw [show (j:Int)-x=↑(j-x) by omega]
    exact h.symm
  obtain ⟨L,d,e,f⟩ := Confinement.segment u (by omega) b
  refine ⟨L,d,e,?_⟩
  intro i s z
  have h := f (x+i.toNat) (by omega) (by omega)
  unfold Rule30Diagonals.D at h
  rw [show (↑(x+i.toNat):Int)-x=i by omega,
      show (↑(x+i.toNat+L):Int)-x=i+L by omega] at h
  exact h.symm

/-- Long fixed-lag conflicts imply spatially periodic ancestors whose
least period escapes every prescribed bound M. Only the upper estimate
uses spatial repetition of the matching suffix. -/
theorem escape {t h T p n w M N : Nat} (u : 0<p) (hp : 0<h) (q : Regular h T)
    (old : T≤t) (wait : 2^M+h+p+n+1≤N)
    (wide : reach p n M N≤w) (bad : Clash (t+N) p n w) :
    (∃ d, 0<d ∧ d≤cap p N ∧ Patch t d ((n:Int)+1-N) (n+M+2*(N:Int)+p)) ∧
    (∀ d, 0<d → d≤M → ¬Patch t d ((n:Int)+1-N) (n+M+2*(N:Int)+p)) := by
  unfold reach at wide
  constructor
  · obtain ⟨L,z,v,e⟩ := tiled (K:=M+2*N+p+N*(10*cap p N)) u (by omega) bad.1
    have l : 6^N*L≤cap p N := Nat.mul_le_mul_left _ v
    obtain ⟨d,r,s,g⟩ := up z l e
    refine ⟨d,r,s,fun i a b => g _ a ?_⟩
    omega
  intro d z r g
  have b := Nat.pow_le_pow_right (by decide : 0<2) r
  exact ancestor z hp q old (by omega : 2^d+h+p+n+1≤N)
    ⟨fun i s v => bad.1 i s (by omega),bad.2⟩ (fun i s v => g _ s (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.LagEscape

namespace Ruliology.CellularAutomata.Rule30Orbit.LagFan
open Rule30Jen Rule30Prize Stock EastCode Placement Coupling WestTree Grow
open RungScan Ceiling Bridge RungAddress
set_option maxHeartbeats 3500000

/-- A phase-restricted version of the distinguishable-prefix
construction of Grow. The first disagreement is aligned to a whole
block of g readings, so every chosen shift is divisible by g. -/
private theorem expand {T x y g t : Nat} (p : 0<g) (late : T≤x) (later : T≤y)
    (a : x%g=y%g) (w : Word x y t) (d : center (x+t)≠center (y+t))
    (n : Nat) (b : n*g≤t) :
    ∃ f : Nat → Nat, (∀ i, i<n+1 → T≤f i ∧ f i%g=x%g) ∧
      ∀ i j, i<j → j<n+1 → ¬Word (f i) (f j) (n*g) := by
  induction n with
  | zero => exact ⟨fun _ => x,fun _ _ => ⟨late,rfl⟩,by intros;omega⟩
  | succ n ih =>
    rw [Nat.succ_mul] at b
    obtain ⟨f,good,sep⟩ := ih (by omega)
    let s := (t/g-n)*g
    have bs : s+n*g=t/g*g := by
      have uv := Nat.div_le_div_right (show n*g≤t by omega) (c:=g)
      rw [Nat.mul_comm n,Nat.mul_div_cancel_left n p] at uv
      unfold s;rw [←Nat.add_mul,Nat.sub_add_cancel uv]
    have lo := Nat.div_mul_le_self t g
    have up : t<t/g*g+g := by
      have := Nat.mod_add_div t g
      rw [Nat.mul_comm g] at this
      have := Nat.mod_lt t p
      omega
    have word : Word (x+s) (y+s) (n*g) := by
      intro j l;rw [Nat.add_assoc,Nat.add_assoc y]
      exact w _ (by omega)
    have no : ¬Word (x+s) (y+s) ((n+1)*g) := by
      intro yes;rw [Nat.succ_mul] at yes
      have v := yes (t-s) (by omega)
      rw [show x+s+(t-s)=x+t by omega, show y+s+(t-s)=y+t by omega] at v
      exact d v
    have pick : ∃ z, (z=x+s ∨ z=y+s) ∧ ∀ i, i<n+1 → ¬Word (f i) z ((n+1)*g) := by
      by_cases hit : ∃ i, i<n+1 ∧ Word (f i) (x+s) ((n+1)*g)
      case neg => exact ⟨x+s,.inl rfl,fun i e h => hit ⟨i,e,h⟩⟩
      obtain ⟨i,hi,v⟩ := hit
      refine ⟨y+s,.inr rfl,fun j hj z => ?_⟩
      have span : n*g≤(n+1)*g := by rw [Nat.succ_mul]; omega
      have close : Word (f i) (f j) (n*g) := fun k hk =>
        (v k (by omega)).trans ((word k hk).trans (z k (by omega)).symm)
      rcases Nat.lt_trichotomy i j with r|r|r
      · exact sep i j r hj close
      · subst j
        exact no (fun m l => (v m l).symm.trans (z m l))
      exact sep j i r hi (fun k h => (close k h).symm)
    obtain ⟨z,l,u⟩ := pick
    refine ⟨fun i => if i=n+1 then z else f i,fun i hi => ?_,fun i j ij hj => ?_⟩
    · dsimp only
      split
      · rcases l with l|l
        · exact ⟨by omega,by rw [l];unfold s;rw [Nat.add_mul_mod_self_right]⟩
        exact ⟨by omega,by rw [l];unfold s;rw [Nat.add_mul_mod_self_right,a]⟩
      exact good _ (by omega)
    · dsimp only
      rw [ite_eq_right (by omega : i≠n+1)]
      split
      · exact u _ (by omega)
      exact fun h => sep i j ij (by omega) (fun k z => h k (by rw [Nat.succ_mul];omega))

private theorem cutoff {x y : Nat} (d : ¬Same x y) :
    ∃ t, Word x y t ∧ center (x+t)≠center (y+t) := by
  obtain ⟨t,g⟩ := Classical.not_forall.mp d
  clear d
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases b : Word x y t
    · exact ⟨t,b,g⟩
    obtain ⟨u,q⟩ := Classical.not_forall.mp b
    exact ih u (Classical.byContradiction fun z => q (fun w => False.elim (z w)))
      (fun a => q (fun _ => a))

private theorem enrich {f : Nat → Nat} {T g L n : Nat} (p : 0<g)
    (a : Common f L (n*g)) (u : Distinct f L) (two : 2≤L)
    (b : ∀ i, i<L → T≤f i ∧ f i%g=f 0%g) :
    ∃ r : Nat → Nat, Distinct r (L+n) ∧ ∀ i, i<L+n → T≤r i ∧ r i%g=f 0%g := by
  obtain ⟨t,w,d⟩ := cutoff (u 0 1 (by omega) (by omega))
  have nt : n*g≤t := Nat.le_of_not_gt (fun v => d ((a 1 (by omega)) t v).symm)
  obtain ⟨z,r,e⟩ := expand p (b 0 (by omega)).1 (b 1 (by omega)).1
    (b 1 (by omega)).2.symm w d n nt
  have drop : ∃ h, ∀ i, i<n+1 → Word (z i) (f 0) (n*g) → i=h := by
    by_cases hit : ∃ i, i<n+1 ∧ Word (z i) (f 0) (n*g)
    case neg => exact ⟨0,fun i hi h => False.elim (hit ⟨i,hi,h⟩)⟩
    obtain ⟨i,hi,h⟩ := hit
    refine ⟨i,fun j hj d => ?_⟩
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact False.elim (e i j l hj (fun k hk => (h k hk).trans (d k hk).symm))
    · exact l.symm
    exact False.elim (e j i l hi (fun k hk => (d k hk).trans (h k hk).symm))
  obtain ⟨h,v⟩ := drop
  let j := fun i : Nat => if i-L<h then i-L else i-L+1
  have small (i : Nat) (l : L≤i) (m : i<L+n) : j i<n+1 ∧ j i≠h := by
    unfold j;split <;> omega
  refine ⟨fun i => if i<L then f i else z (j i),fun i k c d => ?_, fun i l => ?_⟩
  · dsimp only
    split <;> split
    · exact u _ _ c (by omega)
    · have m := small k (by omega) d
      exact fun y => m.2 (v _ m.1 (fun q z' => (y q).symm.trans ((a _ (by omega : i<L)) q z')))
    · omega
    have inc : j i<j k := by unfold j;split <;> split <;> omega
    exact fun y => e _ _ inc (small k (by omega) d).1 (fun q _ => y q)
  dsimp only
  split
  · exact b i (by omega)
  exact r _ (small i (by omega) l).1

/-- L distinct tails in a common class modulo g, with the same first k
readings, need L + floor(k/g) different positions in that class. -/
theorem bound {f : Nat → Nat} {T h g L k : Nat} (p : 0<h)
    (q : Regular h T) (gh : g ∣ h)
    (a : Common f L k) (u : Distinct f L) (two : 2≤L)
    (b : ∀ i, i<L → T≤f i ∧ f i%g=f 0%g) :
    L+k/g≤h/g := by
  have gp : 0<g := by
    apply Classical.byContradiction
    intro z
    rw [show g=0 by omega,Nat.zero_dvd] at gh
    omega
  obtain ⟨r,d,c⟩ := enrich (n:=k/g) gp
    (fun i l j m => a i l j (Nat.lt_of_lt_of_le m (Nat.div_mul_le_self _ _))) u two b
  let label := fun i => r i%h/g
  have low (i : Nat) : label i<h/g := by
    unfold label
    rw [Nat.div_lt_iff_lt_mul gp,Nat.div_mul_cancel gh]
    exact Nat.mod_lt _ p
  apply Rule30LeftUnbounded.pigeonhole _ _ label (fun i _ => low i)
  intro i j bi bj eq
  have same : r i%h=r j%h := by
    unfold label at eq
    rw [←Nat.mod_add_div (r i%h) g,←Nat.mod_add_div (r j%h) g,eq,
      Nat.mod_mod_of_dvd _ gh,Nat.mod_mod_of_dvd _ gh,(c i bi).2,(c j bj).2]
  rcases Nat.lt_trichotomy i j with m|m|m
  · exact False.elim (d i j m bj (aligned q (c i bi).1 (c j bj).1 same rfl))
  · exact m
  exact False.elim (d j i m bi (aligned q (c j bj).1 (c i bi).1 same.symm rfl))

theorem fan {f : Nat → Nat} {T h g L H j r : Nat} (p : 0<h)
    (q : Regular h T) (gh : g ∣ h) (u : Fan f L H j r)
    (b : ∀ i, i<L → T+H≤f i ∧ f i%g=f 0%g) :
    L+(H-j)/g≤h/g := by
  obtain ⟨x,y⟩ := fan_code u
  apply bound p q gh x y u.1
  intro i l
  have z := (b i l).2
  have a := (b i l).1
  have d := (b 0 (by have := u.1;omega)).1
  refine ⟨by omega,?_⟩
  have gp : 0<g := by
    apply Classical.byContradiction
    intro u
    rw [show g=0 by omega,Nat.zero_dvd] at gh
    omega
  have t := Nat.le_mul_of_pos_right H gp
  rw [← Nat.add_mul_mod_self_right (f i-H) H g, ← Nat.add_mul_mod_self_right (f 0-H) H g,
    show f i-H+H*g=f i+(H*g-H) by omega,show f 0-H+H*g=f 0+(H*g-H) by omega,
    Nat.add_mod,Nat.add_mod (f 0),z]

/-- Each pair may have its own width, depth and rank. A fixed anchor
can be witnessed by many observations ending at different times. -/
def Meetings (a : Nat → Nat) (L k : Nat) : Prop :=
  ∀ i j, i<j → j<L → ∃ w x y, startAge w x=a i ∧ startAge w y=a j ∧ Split w k x y

theorem meeting_bound {a : Nat → Nat} {T h g L k : Nat} (p : 0<h)
    (q : Regular h T) (gh : g ∣ h) (two : 2≤L)
    (u : Meetings a L k) (b : ∀ i, i<L → T≤a i ∧ a i%g=a 0%g) :
    L+k/g≤h/g := by
  refine bound p q gh ?_ ?_ two b
  · intro i c
    by_cases z : i=0
    · rw [z];exact fun _ _ => rfl
    obtain ⟨_,_,_,l,r,v⟩ := u 0 i (by omega) c
    rw [←r,←l]
    exact fun j t => (v.2.1 j t).symm
  intro i j l c e
  obtain ⟨_,_,_,v,r,s⟩ := u i j l c
  rw [←v,←r] at e
  exact s.2.2 ((fibres s.1).mpr (fun n _ => e n))

theorem problem1_of_meetings (c : ∀ T h : Nat, 0<h → ∃ a L k g,
    g ∣ h ∧ 2≤L ∧ Meetings a L k ∧ (∀ i, i<L → T≤a i ∧ a i%g=a 0%g) ∧
      h/g<L+k/g) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,_,b,u,m,l,no⟩ := c T h p
  exact Nat.not_lt_of_ge (meeting_bound p q b u m l) no
end Ruliology.CellularAutomata.Rule30Orbit.LagFan

namespace Ruliology.CellularAutomata.Rule30Orbit.OddSwitch
open Rule30Jen Rule30Prize EastCode Stock WestTree Coupling Grow Ceiling
set_option maxHeartbeats 4000000

/-- Agreement for k ticks and an observable future disagreement, at any later delay. -/
def Red (k x y : Nat) := Word x y k ∧ ¬Same x y

def Live (k : Nat) := ∃ x y, Red k x y

/-- The predecessor color of a visit is read from its marked eastern prefix.
The arguments here are predecessor ages, so the prefixes are at x+1 and y+1. -/
def Blue (x y : Nat) :=
  ∃ r, Ladder (x+1) r 1 ∧ Read (x+1) (y+1) r

/-- Red then blue. The next red edge can belong to a different k-word. -/
def Step (k x z : Nat) :=
  ∃ y, Red k (x+1) (y+1) ∧ Blue y z

def Walk (k : Nat) : Nat → Nat → Nat → Prop
  | 0, x, y => x=y
  | n+1, x, y => ∃ z, Step k x z ∧ Walk k n z y

def Loop (k : Nat) := ∃ x n, Walk k (2*n+1) x x

theorem observe {w k x y : Nat} (s : Bridge.Split w k x y) :
    Red k (startAge w x) (startAge w y) :=
  ⟨s.2.1,fun e => s.2.2 ((fibres s.1).mpr (fun i _ => e i))⟩

theorem decode {x y : Nat} (s : Blue x y) : center x = center y := by
  obtain ⟨r,p,v⟩ := s
  have e := (Stock.history (by omega) p v).2 0 (by decide)
  simpa using e

theorem grow {k x y : Nat} (u : Red k (x+1) (y+1)) (p : center x=center y) :
    Red (k+1) x y := by
  refine ⟨?_,?_⟩
  · intro i b
    cases i with
    | zero => exact p
    | succ i => rw [show x+(i+1)=x+1+i by omega,show y+(i+1)=y+1+i by omega]
                exact u.1 i (by omega)
  · intro e
    apply u.2
    intro i
    rw [Nat.add_assoc,Nat.add_assoc]
    exact e _

theorem flip {k x z : Nat} (fail : ¬Live (k+1)) (s : Step k x z) :
    center x ≠ center z := by
  obtain ⟨y,a,b⟩ := s
  intro e
  exact fail ⟨x,y,grow a (e.trans (decode b).symm)⟩

/-- Failure to extend puts a specific two-coloring on the entire candidate graph. -/
theorem even {k n x y : Nat} (fail : ¬Live (k+1)) (s : Walk k (2*n) x y) :
    center x=center y := by
  induction n generalizing x with
  | zero => exact congrArg center (show x=y from s)
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega] at s
    obtain ⟨z,a,v,b,c⟩ := s
    have f := flip fail a
    have g := flip fail b
    exact ((by decide : ∀ a b c : Bool, a≠b → b≠c → a=c) _ _ _ f g).trans (ih c)

/-- An odd switch loop guarantees an increase without specifying the winning
pair. The visit pair and its common k-word may change at each step. -/
theorem gain {k : Nat} (w : Loop k) : Live (k+1) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,n,y,s,t⟩ := w
  exact flip fail s (even fail t).symm

theorem bound {T h k : Nat} (p : 0<h) (q : Regular h T) (l : Live k) :
    2+k ≤ T+h := by
  obtain ⟨x,y,w,d⟩ := l
  let f := fun i : Nat => if i=0 then x else y
  have c : Common f 2 k := by
    intro i _ j t
    simp only [f,ite_true]
    split
    · rfl
    exact (w j t).symm
  apply Grow.bound p q (by decide : 2≤2) c
  intro i j a b e
  rw [show i=0 by omega,show j=1 by omega] at e
  exact d e

private theorem base : Live 0 := by
  refine ⟨1,2,fun _ z => False.elim (by omega),fun e => ?_⟩
  exact (by decide : center (1+0)≠center (2+0)) (e 0)

theorem terminal {T h : Nat} (p : 0<h) (q : Regular h T) :
    ∃ k, 2+k≤T+h ∧ Live k ∧ ¬ Live (k+1) ∧
      (∀ x z, Step k x z → center x ≠ center z) ∧ ¬Loop k := by
  have top (n : Nat) (b : ¬ Live (n+1)) : ∃ k, Live k ∧ ¬Live (k+1) := by
    induction n with
    | zero => exact ⟨0,base,b⟩
    | succ n ih =>
      by_cases u : Live (n+1)
      · exact ⟨_,u,b⟩
      exact ih u
  obtain ⟨k,l,f⟩ := top (T+h) (fun v => by have := bound p q v;omega)
  exact ⟨k,bound p q l,l,f,fun _ _ s => flip f s,fun s => f (gain s)⟩

theorem problem1_of_switch (loop : ∀ k, Live k → Loop k) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨k,_,l,_,_,n⟩ := terminal p q
  exact n (loop k l)
end Ruliology.CellularAutomata.Rule30Orbit.OddSwitch

namespace Ruliology.CellularAutomata.Rule30Orbit.PhaseWalk
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow
open Annulus RungScan Bridge Ceiling
set_option maxHeartbeats 3800000

private theorem shorter {x w d : Nat} (a : Ladder x w d) (j : Nat) (b : j≤d) :
    Ladder x w j := by
  induction j generalizing x w d with
  | zero => trivial
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨g,p,m,v,r,z⟩ := a
      exact ⟨g,p,m,v,r,ih z (by omega)⟩

/-- Only one visit has to have a ladder. The comparison includes the
outermost possible omitted site. -/
theorem sign {x y j w : Nat} (v : j+1≤y)
    (a : Ladder x w (j+1)) (r : Rim x y (j+1) w) :
    (center (x-(j+1)) ^^ center (y-(j+1))) =
      (actual x (j+1) ^^ actual y (j+1)) := by
  have width := Tight.minimum a
  have eq : center (x-(j+1))=center (y-(j+1)) ↔ actual x (j+1)=actual y (j+1) := by
    constructor
    · intro c
      exact PhaseSuffix.first v a r c _ (by omega) (by omega)
    intro b
    have s : Rim x y j w := by
      intro i lo hi
      by_cases g : i=j+1
      · rwa [g]
      exact r _ (by omega) hi
    exact ((PhaseSuffix.address v a r j (by omega)).mp s) 0 (by omega)
  exact (by decide : ∀ x y z u : Bool, (x=y ↔ z=u) → (x ^^ y)=(z ^^ u)) _ _ _ _ eq

/-- The sign of a link is read directly from the eastern bits. The
floor bound applies only to the two compared center ages. -/
def Link (h A i j : Nat) (b : Bool) :=
  ∃ x y w k : Nat, A+k+1≤x ∧ A+k+1≤y ∧ Ladder x w (k+1) ∧
    Rim x y (k+1) w ∧ (x-(k+1))%h=i ∧ (y-(k+1))%h=j ∧
    (actual x (k+1) ^^ actual y (k+1))=b

/-- A finite sequence of signed comparisons. Widths, depths and ages
may all change at every step. -/
inductive Walk (h A : Nat) : Nat → Nat → Bool → Prop
  | point (i : Nat) : Walk h A i i false
  | step {i j k : Nat} {b c : Bool} :
    Link h A i j b → Walk h A j k c → Walk h A i k (b ^^ c)

def Odd (h A : Nat) := ∃ i, Walk h A i i true

theorem consistent {h A i j : Nat} {b : Bool} (p : 0<h) (q : Regular h A)
    (s : Walk h A i j b) :
    (center (A*h+i) ^^ center (A*h+j))=b := by
  have label (t : Nat) (u : A≤t) : center (A*h+t%h)=center t := by
    have := Nat.le_mul_of_pos_right A p
    exact aligned q (x:=A*h+t%h) (y:=t) (by omega) u (by
      rw [Nat.mul_comm A,Nat.mul_add_mod,Nat.mod_mod]) rfl 0
  induction s with
  | point i => exact (by decide : ∀ x : Bool,(x ^^ x)=false) _
  | @step i j k b c l _ ih =>
    obtain ⟨x,y,w,t,lx,ly,a,r,rfl,rfl,z⟩ := l
    rw [label _ (by omega)] at ih
    rw [label _ (by omega)]
    exact (by decide : ∀ x y z b c : Bool, (x ^^ y)=b → (y ^^ z)=c → (x ^^ z)=(b ^^ c))
      _ _ _ _ _ ((sign (by omega) a r).trans z) ih

theorem impossible {h A : Nat} (p : 0<h) (q : Regular h A) : ¬Odd h A := by
  rintro ⟨i,s⟩
  have e := consistent p q s
  exact (by decide : ∀ x : Bool,(x ^^ x)≠true) _ e

theorem problem1_of_odd (s : ∀ h, 0<h → ∀ A, Odd h A) : Problem1 := by
  rintro ⟨A,h,p,q⟩
  exact impossible p q (s _ p A)


private theorem rightmost {x y w : Nat} (d : ¬Read x y w) :
    ∃ i, i<w ∧ actual x (i+1)≠actual y (i+1) ∧ Rim x y (i+1) w := by
  induction w with
  | zero => exact False.elim (d (fun i u => by omega))
  | succ w ih =>
    by_cases c : actual x (w+1)=actual y (w+1)
    · have prev : ¬Read x y w := by
        intro f;apply d
        intro i l
        by_cases e : i=w
        · rwa [e]
        exact f i (by omega)
      obtain ⟨i,l,b,p⟩ := ih prev
      refine ⟨i,by omega,b,?_⟩
      intro j u v
      by_cases e : j=w+1
      · rwa [e]
      exact p _ u (by omega)
    exact ⟨w,by omega,c,fun _ l u => by omega⟩

/-- One sufficiently deep split supplies the two links at displacements
j and j+h. The odd-walk test also permits links from unrelated pairs. -/
theorem of_split {h A x y w k : Nat} (p : 0<h) (s : Split w k x y)
    (b : A+h≤k) : Odd h A := by
  obtain ⟨i,l,ne,u⟩ := rightmost s.2.2
  obtain ⟨d,v,r⟩ := collision s.1
  obtain ⟨f,g⟩ := delay s
  have j : i+1≤depth w x-k :=
    Nat.le_of_not_gt (fun bad => ne (g _ bad l))
  have q := age w x
  have q' := age w y
  have a : Link h A ((x-(i+1))%h) ((y-(i+1))%h) true :=
    ⟨x,y,w,i,by omega,by omega,shorter v _ (by omega),u,rfl,rfl,
      (by decide : ∀ x y : Bool, x≠y → (x ^^ y)=true) _ _ ne⟩
  have width := Tight.minimum v
  have m (t : Nat) (ht : i+1+h≤t) : (t-(i+h+1))%h=(t-(i+1))%h := by
    have w := Nat.add_mod_right (t-(i+h+1)) h
    rwa [show t-(i+h+1)+h=t-(i+1) by omega,eq_comm] at w
  have e : Rim x y (i+h+1) w := fun j a l => u _ (by omega) l
  have z := RungAddress.address (y:=y) (shorter v (i+h+1) (by omega))
    (fun t a l => u t (by omega) l)
  have c : Link h A ((y-(i+1))%h) ((x-(i+1))%h) false := by
    refine ⟨y,x,w,i+h,by omega,by omega,z.1,fun t a l => (e t a l).symm,
      m _ (by omega),m _ (by omega),?_⟩
    rw [u _ (by omega) (by omega)]
    exact (by decide : ∀ x : Bool, (x ^^ x)=false) _
  exact ⟨_,Walk.step a (Walk.step c (Walk.point _))⟩

/-- Cofinal diagonal version. No lower bound on ladder height or number
of edges is imposed at any modulus. -/
theorem problem1_of_factorial (s : ∀ n, Odd (Factor.fac n) n) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  let n := T+h
  have div := Factor.divisible (p:=h) (n:=n) p (by unfold n;omega)
  apply impossible (Factor.positive n) _ (s n)
  intro t l
  have t0 : T≤t := by unfold n at l;omega
  exact aligned q (x:=t+Factor.fac n) (y:=t) (by omega) t0 (by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.add_zero,Nat.mod_mod]) rfl 0

end Ruliology.CellularAutomata.Rule30Orbit.PhaseWalk

namespace Ruliology.CellularAutomata.Rule30Orbit.LagSharp
open Rule30Jen Rule30Prize Stock EastCode Placement Coupling WestTree Grow
open RungScan Ceiling Bridge LagFan
set_option maxHeartbeats 4000000

private theorem advanced {a : Nat → Nat} {L k : Nat}
    (c : Common a L k) (d : Distinct a L) (s : Nat) (e : s≤k) :
    Common (fun i => a i+s) L (k-s) ∧ Distinct (fun i => a i+s) L := by
  constructor
  · intro i l j z
    rw [Nat.add_assoc,Nat.add_assoc (a 0)]
    exact c i l _ (by omega)
  intro i j h l y
  apply d i j h l
  intro n
  by_cases f : n<s
  · exact (c _ (by omega : i<L) n (by omega)).trans (c _ l n (by omega)).symm
  have v := y (n-s)
  rwa [show a i+s+(n-s)=a i+n by omega,show a j+s+(n-s)=a j+n by omega] at v

/-- Up to the onset, count possible ages on the tailed cycle and
on the attached finite path in the same residue class. -/
private theorem early {T h g A L : Nat} {f : Nat → Nat} (p : 0<h)
    (q : Regular h T) (gh : g ∣ h) (a : A≤T)
    (v : ∀ i, i<L → A≤f i ∧ f i%g=f 0%g) (d : Distinct f L) :
    A+(L-1)*g<T+h := by
  have gp : 0<g := by
    apply Classical.byContradiction
    intro z
    rw [show g=0 by omega,Nat.zero_dvd] at gh
    omega
  let tick := fun x => if x<T then x else T+(x-T)%h
  have limits (x : Nat) (b : A≤x) :
      A≤tick x ∧ tick x<T+h ∧ tick x%g=x%g ∧ Same x (tick x) := by
    unfold tick
    split
    · exact ⟨b,by omega,rfl,fun _ => rfl⟩
    have m : (T+(x-T)%h)%h=x%h := by
      rw [Nat.add_mod_mod,show T+(x-T)=x by omega]
    have e : (T+(x-T)%h)%g=x%g := by
      rw [←Nat.mod_mod_of_dvd (T+(x-T)%h) gh,m,Nat.mod_mod_of_dvd _ gh]
    have l := Nat.mod_lt (x-T) p
    exact ⟨by omega,by omega,e,aligned q (by omega) (by omega) m.symm rfl⟩
  apply Classical.byContradiction
  intro z
  let label := fun i => (tick (f i)-A)/g
  have low (i : Nat) (u : i<L) : label i<L-1 := by
    obtain ⟨b,l,_,_⟩ := limits _ (v i u).1
    unfold label
    rw [Nat.div_lt_iff_lt_mul gp]
    omega
  have inj (i j : Nat) (l : i<j) (b : j<L) (y : label i=label j) : False := by
    obtain ⟨u,w⟩ := v i (by omega)
    obtain ⟨r,s⟩ := v j b
    obtain ⟨fi,_,e,eq⟩ := limits _ u
    obtain ⟨fj,_,m,jq⟩ := limits _ r
    have a' := Nat.le_mul_of_pos_right A gp
    have same : (tick (f i)-A)%g=(tick (f j)-A)%g := by
      rw [←Nat.add_mul_mod_self_right (tick (f i)-A) A g,
          ←Nat.add_mul_mod_self_right (tick (f j)-A) A g,
          show tick (f i)-A+A*g=tick (f i)+(A*g-A) by omega,
          show tick (f j)-A+A*g=tick (f j)+(A*g-A) by omega,
          Nat.add_mod,Nat.add_mod (tick (f j)),e,m,w,s]
    have pair : tick (f i)-A=tick (f j)-A := by
      unfold label at y
      rw [←Nat.mod_add_div (tick (f i)-A) g,←Nat.mod_add_div (tick (f j)-A) g,
        same,y]
    have tickeq : tick (f i)=tick (f j) := by omega
    apply d i j l b
    intro t
    exact (eq t).trans (by rw [tickeq];exact (jq t).symm)
  have n := Rule30LeftUnbounded.pigeonhole (L-1) L label low (by
    intro i j b c e
    rcases Nat.lt_trichotomy i j with t|t|t
    · exact False.elim (inj _ _ t c e)
    · exact t
    exact False.elim (inj _ _ t b e.symm))
  have : L=0 := by omega
  subst L;simp at z;omega
/-- Sharp lag-packing bound with an arbitrary earlier floor A.
The expression T−A denotes natural subtraction, so this also applies
when A≥T. We require g to divide the proposed period. -/
theorem exact_bound {T h g A L k : Nat} {f : Nat → Nat} (p : 0<h)
    (q : Regular h T) (gh : g ∣ h) (two : 2≤L)
    (c : Common f L k) (d : Distinct f L)
    (v : ∀ i, i<L → A≤f i ∧ f i%g=f 0%g) :
    k+(L-1)*g<h+(T-A) := by
  have gp : 0<g := by
    apply Classical.byContradiction
    intro z
    rw [show g=0 by omega,Nat.zero_dvd] at gh
    omega
  have move (s i : Nat) (l : i<L) : A+s≤f i+s ∧ (f i+s)%g=(f 0+s)%g :=
    ⟨Nat.add_le_add_right (v i l).1 _,by rw [Nat.add_mod,Nat.add_mod (f 0),(v i l).2]⟩
  by_cases b : A+k≤T
  · have n := early p q gh b (fun i => move k i) (advanced c d k (Nat.le_refl _)).2
    omega
  obtain ⟨x,y⟩ := advanced c d (T-A) (by omega)
  have u := LagFan.bound p q gh x y two (by
    intro i l
    obtain ⟨lo,eq⟩ := move (T-A) i l
    exact ⟨by omega,eq⟩)
  have w := (Nat.div_lt_iff_lt_mul gp).mp
    (show (k-(T-A))/g<h/g-(L-1) by omega)
  rw [Nat.sub_mul,Nat.div_mul_cancel gh] at w
  omega

theorem meetings {T h g A L k : Nat} {f : Nat → Nat} (p : 0<h)
    (q : Regular h T) (gh : g ∣ h) (two : 2≤L)
    (m : Meetings f L k) (v : ∀ i, i<L → A≤f i ∧ f i%g=f 0%g) :
    k+(L-1)*g<h+(T-A) := by
  refine exact_bound p q gh two ?_ ?_ v
  · intro i c
    by_cases z : i=0
    · rw [z];exact fun _ _ => rfl
    obtain ⟨_,_,_,l,r,e⟩ := m 0 i (by omega) c
    rw [←r,←l]
    exact fun j t => (e.2.1 j t).symm
  intro i j l c e
  obtain ⟨_,_,_,y,r,s⟩ := m i j l c
  rw [←y,←r] at e
  exact s.2.2 ((fibres s.1).mpr (fun n _ => e n))

theorem problem1_of_scores (c : ∀ T h : Nat, 0<h → ∃ a L k g A,
    g ∣ h ∧ 2≤L ∧ Meetings a L k ∧ (∀ i, i<L → A≤a i ∧ a i%g=a 0%g) ∧
      h+(T-A)≤k+(L-1)*g) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,_,_,b,u,m,l,no⟩ := c T h p
  exact Nat.not_lt_of_ge no (meetings p q b u m l)

end Ruliology.CellularAutomata.Rule30Orbit.LagSharp
