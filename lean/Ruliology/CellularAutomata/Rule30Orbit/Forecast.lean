module

public import Ruliology.CellularAutomata.Rule30Orbit.Eastern
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Rule 30 orbit comparisons — Forecast

Use shielding and agreement of radial observations to limit the possible
future readings. Convert conflicting forecasts into tests for Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Erase
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals Rule30RightPeriods
set_option maxHeartbeats 2400000

/-- Every moving right ray is black just before each full dyadic return. -/
theorem black {d t : Nat} (h : 2^d ∣ t+1) : R d t = true := by
  obtain ⟨j,e⟩ := h
  cases j with
  | zero => simp at e
  | succ k =>
    have u := Nat.one_le_two_pow (n:=d)
    rw [Nat.mul_succ] at e
    have ht : t = 2^d - 1 + 2^d*k := by omega
    rw [ht]
    clear ht e
    induction k with
    | zero => simpa using (last_one d d (R_periodic d))
    | succ k ih => rw [Nat.mul_succ, ←Nat.add_assoc, R_periodic, ih]

/-- Within any arithmetic progression q=r+j·p a subprogression has
a black marker on x−q+f=i−B at relative time f, as late as desired. -/
theorem marker (r p i B T : Nat) (hp : 0 < p) :
    ∃ f a b : Nat, T ≤ f ∧ 0 < b ∧ ∀ j : Nat,
      let q := r+(a+j*b)*p
      cell (q+f) ((q:Int)-B+i-f) = true := by
  let m := T+i+r+2
  let f := m*p-r-1
  have hmp : m ≤ m*p := Nat.le_mul_of_pos_right _ hp
  have hf : T ≤ f ∧ i ≤ f ∧ r+f+1=m*p := by unfold f m at *; omega
  let d := f+f+B-i
  let P := 2^d
  have hP : 0<P := by unfold P; exact Nat.two_pow_pos _
  refine ⟨f,(P-1)*m,P,hf.1,hP,?_⟩
  intro j
  let q := r+((P-1)*m+j*P)*p
  have hit : P ∣ q+f+1 := by
    refine ⟨m*p+j*p,?_⟩
    unfold q
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc j P p,
        Nat.mul_left_comm j P p, Nat.mul_add P]
    have h : (P-1)*(m*p)+m*p=P*(m*p) := by
      rw [← Nat.succ_mul, show (P-1).succ = P by omega]
    omega
  have k := black (d:=d) hit
  unfold R at k
  rw [show (↑(q+f : Nat):Int)-d=(q:Int)-B+i-f by unfold d; omega] at k
  exact k

def Agrees (q : Nat) (x : Int → Bool) (f : Nat) (z : Int) : Prop :=
  ∀ y : Int, y ≤ z → evol x f y = cell (q+f) y

theorem advance {q f : Nat} {x : Int → Bool} {z z' : Int}
    (a : Agrees q x f z) (h : z' < z ∨ (z' = z ∧ cell (q+f) z = true)) :
    Agrees q x (f+1) z' := by
  intro y l
  have u : y ≤ z := by omega
  rw [evol, ← Nat.add_assoc, cell, a _ (by omega), a _ u]
  by_cases v : y<z
  · rw [a _ (by omega)]
  · have c : cell (q+f) y=true := by
      have e : y=z := by omega
      rw [e]
      exact (h.resolve_left (by omega)).2
    simp [rule,c]

theorem descend {q f g : Nat} {x : Int → Bool} {z : Int}
    (a : Agrees q x f (z-f)) (h : f ≤ g) : Agrees q x g (z-g) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact a
  | succ k ih => exact advance ih (.inl (by omega))

/-- Initial agreement at all sites through q−B. -/
def Starts (q B : Nat) (x : Int → Bool) := ∀ y : Int, y ≤ (q:Int)-B → x y=cell q y

/-- By relative age T, i additional diagonals are immune to arbitrary changes. -/
def Gain (B i T q : Nat) :=
  ∀ x, Starts q B x → Agrees q x T ((q:Int)-B+i-T)

theorem ladder (B i r p : Nat) (hp : 0<p) :
    ∃ T a b : Nat, 0<b ∧ ∀ j, Gain B i T (r+(a+j*b)*p) := by
  induction i with
  | zero =>
    refine ⟨0,0,1,by decide,?_⟩
    intro j x u y l
    exact u y (by omega)
  | succ i ih =>
    obtain ⟨T,a,b,hb,h⟩ := ih
    obtain ⟨f,u,v,hf,hv,m⟩ := marker (r+a*p) (b*p) i B T (Nat.mul_pos hb hp)
    refine ⟨f+1,a+u*b,v*b,Nat.mul_pos hv hb,?_⟩
    intro j
    rw [show a+u*b+j*(v*b) = a+(u+j*v)*b by
       rw [Nat.add_mul, Nat.mul_assoc j v, Nat.add_assoc]]
    let q := r+(a+(u+j*v)*b)*p
    have k : cell (q+f) ((q:Int)-B+i-f) = true := by
      have eq : q=r+a*p+(u+j*v)*(b*p) := by
        unfold q
        rw [Nat.add_mul, Nat.mul_assoc (u+j*v), Nat.add_assoc]
      rw [eq]
      exact m j
    intro x hx
    have h1 := descend (z:=(q:Int)-B+i) (h (u+j*v) x hx) hf
    exact advance h1 (.inr ⟨by omega,k⟩)

theorem shield {B K T q : Nat} (l : B + T ≤ q)
    (h : Gain B (B+K) T q) (x : Int → Bool) (hx : Starts q B x) :
    ∀ t, t ≤ q+K → evol x t 0 = center (q+t) := by
  intro t ht
  by_cases b : T ≤ t
  · exact descend (z:=(q:Int)-B+↑(B+K:Nat)) (h x hx) b 0 (by omega)
  · have i : Agrees q x 0 ((q:Int)-B-0) := by
      intro y hy
      exact hx y (by omega)
    exact descend (z:=(q:Int)-B) i (Nat.zero_le t) 0 (by omega)

/-- After thinning any arithmetic progression, every singleton row
may have its last B eastern sites and arbitrary farther exterior overwritten,
without changing the center through absolute age 2q+K. -/
theorem block (B K r p : Nat) (hp : 0<p) :
    ∃ a b : Nat, 0<b ∧ ∀ j : Nat,
      let q := r+(a+j*b)*p
      B ≤ q ∧ ∀ x, Starts q B x →
        ∀ t, t ≤ q+K → evol x t 0 = center (q+t) := by
  obtain ⟨T,a,b,hb,h⟩ := ladder B (B+K) r p hp
  let g := T+B
  refine ⟨a+g*b,b,hb,?_⟩
  intro j
  rw [Nat.add_assoc a, ← Nat.add_mul]
  have hg := Nat.le_mul_of_pos_right (g+j) hb
  have hq := Nat.le_mul_of_pos_right (a+(g+j)*b) hp
  have h1 : T+B ≤ r+(a+(g+j)*b)*p := by unfold g at *; omega
  exact ⟨by omega, shield (by omega) (h (g+j))⟩

end Ruliology.CellularAutomata.Rule30Orbit.Erase

namespace Ruliology.CellularAutomata.Rule30Orbit.Erase
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals
set_option maxHeartbeats 1200000

theorem forward {x y : Int → Bool} {z : Int} (e : ∀ p : Int, z ≤ p → x p = y p)
    (t : Nat) (i : Int) (u : z+t ≤ i) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact e i (by omega)
  | succ t ih =>
    rw [evol,evol,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem reflect {x y : Int → Bool} {n : Nat}
    (e : ∀ p : Int, 1 ≤ p → x p = y p)
    (c : ∀ t, t ≤ n → evol x t 0 = evol y t 0) :
    ∀ p : Int, -(n:Int) ≤ p → x p = y p := by
  have step (d : Nat) (h : d ≤ n) :
      ∀ t, t+d ≤ n → ∀ i : Int, -(d:Int) ≤ i → evol x t i=evol y t i := by
    induction d with
    | zero =>
      intro t u
      induction t with
      | zero =>
        intro i l
        by_cases g : i=0
        · subst i; exact c 0 (by omega)
        exact e i (by omega)
      | succ t it =>
        intro i l
        by_cases g : i=0
        · subst i; exact c _ (by omega)
        rw [evol, evol, it (by omega) _ (by omega), it (by omega) _ (by omega),
          it (by omega) _ (by omega)]
    | succ d ih =>
      intro t u i l
      have eq := ih (by omega) (t+1) (by omega) (i+1) (by omega)
      rw [evol, evol, show i+1-1=i by omega,
        ih (by omega) t (by omega) (i+1) (by omega),
        ih (by omega) t (by omega) (i+1+1) (by omega)] at eq
      have l₁ := rule_left (evol x t i) (evol y t (i+1)) (evol y t (i+1+1))
      rw [eq] at l₁
      exact l₁.trans (rule_left _ _ _).symm
  exact step n (by omega) 0 (by omega)

def Exact (B K q : Nat) : Prop :=
  B ≤ q ∧ ∀ x : Int → Bool, (∀ i : Int, 1 ≤ i → i ≤ (q:Int)-B → x i=cell q i) →
    ∀ n, n ≤ q+K →
      ((∀ t, t ≤ n → evol x t 0 = center (q+t)) ↔
       (∀ i : Int, -(n:Int) ≤ i → i ≤ 0 → x i = cell q i))

theorem exact_of_shield {B K q : Nat} (l : B ≤ q)
    (s : ∀ x, Starts q B x → ∀ t, t ≤ q+K → evol x t 0 = center (q+t)) :
    Exact B K q := by
  refine ⟨l,?_⟩
  intro x hx n hn
  let y : Int → Bool := fun i => if 1 ≤ i then x i else cell q i
  have e : ∀ p : Int, 1 ≤ p → x p = y p := by intro p h; simp [y,h]
  have seed : Starts q B y := by
    intro i h
    by_cases g : 1≤i
    · rw [←e i g]; exact hx i g h
    simp [y,g]
  have Y := s y seed
  constructor
  · intro c i hi b
    have a := reflect (n:=n) e (fun t u => (c t u).trans (Y t (by omega)).symm) i hi
    rw [a]
    simp [y,show ¬ 1≤i by omega]
  · intro a t ht
    have r : ∀ i : Int, -(n:Int) ≤ i → x i=y i := by
      intro i hi
      by_cases b : 1 ≤ i
      · exact e i b
      simp [y,b,a i hi (by omega)]
    exact (forward r t 0 (by omega)).trans (Y t (by omega))

theorem exact_progression (B K r p : Nat) (hp : 0<p) :
    ∃ a b : Nat, 0<b ∧ ∀ j : Nat, Exact B K (r+(a+j*b)*p) := by
  obtain ⟨a,b,v,h⟩ := block B K r p hp
  exact ⟨a,b,v,fun j => exact_of_shield (h j).1 (h j).2⟩

theorem later (q t : Nat) (z : Int) : evol (cell q) t z = cell (q+t) z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih => rw [evol, ← Nat.add_assoc, cell, ih, ih, ih]

theorem return_gap {B K q y : Nat} (e : Exact B K q) (l : q<y)
    (p : ∀ t, t ≤ q+K → center (y+t)=center (q+t))
    (r : ∀ i : Int, 1 ≤ i → i ≤ (q:Int)-B → cell y i=cell q i) :
    q+K<y ∧ cell y (-(q:Int))=true ∧
      ∀ i : Nat, q<i → i≤q+K → cell y (-(i:Int))=false := by
  have v := (e.2 (cell y) r (q+K) (by omega)).mp
    (fun t u => by rw [later]; exact p t u)
  have w : ∀ i : Nat, q<i → i≤q+K → cell y (-(i:Int))=false := by
    intro i a b
    exact (v _ (by omega) (by omega)).trans (cell_eq_false_of_lt q _ (by omega))
  refine ⟨?_, (v _ (by omega) (by omega)).trans (cell_left_edge q),w⟩
  apply Classical.byContradiction
  intro h
  have z := w y l (by omega)
  rw [cell_left_edge] at z
  contradiction

end Ruliology.CellularAutomata.Rule30Orbit.Erase

namespace Ruliology.CellularAutomata.Rule30Orbit.Erase
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals

def Fresh (B q y : Nat) := ∃ i : Int, 1 ≤ i ∧ i ≤ (q:Int)-B ∧ cell y i ≠ cell q i

/-- On the selected progressions, every previous observation with the same
center trace, and each of the next K such ages, must split inside 1..q-B. -/
theorem novelty {B K q y : Nat} (e : Exact B K q) (l : y ≠ q) (b : y ≤ q+K)
    (p : ∀ t, t ≤ q+K → center (y+t)=center (q+t)) : Fresh B q y := by
  apply Classical.byContradiction
  intro h
  have r : ∀ i : Int, 1 ≤ i → i ≤ (q:Int)-B → cell y i = cell q i := by
    intro i li ui
    exact Classical.byContradiction (fun v => h ⟨i,li,ui,v⟩)
  by_cases u : q<y
  · exact Nat.not_lt.mpr b (return_gap e u p r).1
  have v := (e.2 (cell y) r (q+K) (by omega)).mp
    (fun t a => by rw [later]; exact p t a)
  have w := v (-(q:Int)) (by omega) (by omega)
  rw [cell_eq_false_of_lt y _ (by omega), cell_left_edge] at w
  contradiction

private theorem repeats {T P : Nat} (hp : ∀ t, T≤t → center (t+P)=center t)
    (u n : Nat) (b : T≤u) : center (u+n*P)=center u := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← Nat.add_assoc,hp _ (by omega),ih]

/-- A necessary condition for every candidate period, inside each chosen
phase and after arbitrary arithmetic thinning of that phase. -/
theorem required {T P : Nat} (hp : ∀ t, T≤t → center (t+P)=center t)
    (pos : 0<P) (B K r p : Nat) (step : 0<p) (old : T≤r) :
    ∃ a b : Nat, 0<b ∧ ∀ j : Nat,
      let m := (a+j*b)*p
      let q := r+m*P
      ∀ n : Nat, n ≠ m → r+n*P≤q+K → Fresh B q (r+n*P) := by
  obtain ⟨a,b,v,h⟩ := exact_progression B K r (p*P) (Nat.mul_pos step pos)
  refine ⟨a,b,v,?_⟩
  intro j m q n le g
  have X : Exact B K q := by unfold q m; rw [Nat.mul_assoc]; exact h j
  have z : r+n*P ≠ q := by
    intro eq
    have eq' : n*P = m*P := Nat.add_left_cancel eq
    exact le (Nat.eq_of_mul_eq_mul_right pos eq')
  apply novelty X z g
  intro t _
  unfold q
  rw [show r+n*P+t=r+t+n*P by omega,show r+m*P+t=r+t+m*P by omega,
    repeats hp _ _ (by omega),repeats hp _ _ (by omega)]

end Ruliology.CellularAutomata.Rule30Orbit.Erase

namespace Ruliology.CellularAutomata.Rule30Orbit.Erase
open Rule30Jen Rule30Prize
set_option maxHeartbeats 900000

/-- Any finite family of nonconstant increasing affine times can be
protected simultaneously along an arithmetic progression of inputs. -/
theorem joint (B K N : Nat) (r p : Nat → Nat) (pos : ∀ i, 0 < p i) :
    ∃ a b : Nat, 0 < b ∧ ∀ j i : Nat, i<N →
      Exact B K (r i + (a+j*b)*p i) := by
  induction N with
  | zero => exact ⟨0,1,by decide,fun _ _ h => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨a,b,v,h⟩ := ih
    obtain ⟨u,t,w,g⟩ := exact_progression B K (r N+a*p N) (b*p N)
      (Nat.mul_pos v (pos N))
    refine ⟨a+u*b,t*b,Nat.mul_pos w v,?_⟩
    intro j i l
    rw [show a+u*b+j*(t*b)=a+(u+j*t)*b by
      rw [Nat.add_mul, Nat.mul_assoc j t, Nat.add_assoc]]
    by_cases eq : i=N
    · subst i
      rw [Nat.add_mul, Nat.mul_assoc (u+j*t), ← Nat.add_assoc]
      exact g j
    exact h (u+j*t) i (by omega)

theorem consecutive (B K L r p : Nat) (hp : 0 < p) :
    ∃ a b : Nat, 0 < b ∧ ∀ j i : Nat, i<L →
      Exact B K (r+(a+j*b)*p+i) := by
  obtain ⟨a,b,v,h⟩ := joint B K L (fun i => r+i) (fun _ => p) (fun _ => hp)
  exact ⟨a,b,v,fun j i l => by
    have g := h j i l
    rw [show r+(a+j*b)*p+i = r+i+(a+j*b)*p by omega]
    exact g⟩

/-- The all-period constraint holds throughout arbitrarily long blocks. -/
theorem independent {T P : Nat} (hp : ∀ t, T≤t → center (t+P)=center t)
    (B K L r p : Nat) (step : 0<p) (old : T≤r) :
    ∃ a b : Nat, 0<b ∧ ∀ j i : Nat, i<L →
      let q := r+(a+j*b)*p+i
      ∀ y, T≤y → y≠q → y≤q+K → y%P=q%P → Fresh B q y := by
  obtain ⟨a,b,v,h⟩ := consecutive B K L r p step
  refine ⟨a,b,v,?_⟩
  intro j i l q y low ne u align
  apply novelty (h j i l) ne u
  intro t _
  have per (w : Nat) (bound : T≤w) (m : Nat) : center (w+m*P)=center w := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul,← Nat.add_assoc,hp _ (by omega),ih]
  have e : y+t+(q/P)*P = q+t+(y/P)*P := by
    have v1 := Nat.mod_add_div q P
    have v2 := Nat.mod_add_div y P
    rw [Nat.mul_comm P] at v1 v2
    omega
  have lq : r ≤ q := by unfold q; omega
  rw [← per (y+t) (by omega) (q/P),e,per _ (by omega)]

end Ruliology.CellularAutomata.Rule30Orbit.Erase

namespace Ruliology.CellularAutomata.Rule30Orbit.Radial
open Rule30Jen Rule30Prize WestTree Black Short LocalEvent Coupling Greater
set_option maxHeartbeats 1800000

/-- Purely spatial. At some radius the rows match strictly east of
zero, but already differ strictly west of zero. No readings at zero. -/
def ClashAt (x y r : Nat) :=
    East x y r ∧ ∃ j, j<r ∧ orbit x (j+1) ≠ orbit y (j+1)
def Clash (x y : Nat) := ∃ r, ClashAt x y r

/-- Periodicity would make west a prefix-preserving function of east
on each phase of the tail. -/
theorem lip {x y r : Nat} (l : x<y) (s : Same x y) (b : East x y r) :
    ∀ j, j<r → orbit x (j+1)=orbit y (j+1) := by
  obtain ⟨n,d,u,z⟩ := collision l s b
  exact fun j w => z.2.2.2.1.1 j (Nat.lt_of_lt_of_le w (Nat.le_trans u z.2.1))

theorem different {x y : Nat} (l : x<y) (c : Clash x y) : ¬Same x y := by
  obtain ⟨r,b,j,u,z⟩ := c
  exact fun s => z (lip l s b j u)

/-- A single color covers at most one member. -/
theorem capacity {L h T : Nat} (hp : 0<h) (q : Regular h T) (x : Nat → Nat)
    (s : ∀ i j, i<j → j<L → x i<x j)
    (distinct : ∀ i j, i<j → j<L → Clash (x i) (x j)) : L≤T+h := by
  let col (t : Nat) := if t<T then t else T+t%h
  have cap (i : Nat) : col (x i)<T+h := by
    have := Nat.mod_lt (x i) hp
    unfold col; split <;> omega
  have sep (i j : Nat) (l : i<j) (u : j<L) (e : col (x i)=col (x j)) : False := by
    have b := s i j l u
    unfold col at e
    split at e <;> split at e <;> try omega
    exact different b (distinct i j l u)
      (aligned q (by omega : T≤x i) (by omega : T≤x j) (Nat.add_left_cancel e) rfl)
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => col (x i)) (fun i _ => cap i)
  intro i j u v e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (sep i j l v e)
  · exact l
  · exact False.elim (sep j i l u e.symm)

/-- Arbitrarily large cliques suffice. The radii, ages and growth
rate are unrestricted and there is no required initial segment length. -/
theorem problem1_of_cliques
    (b : ∀ L, ∃ x : Nat → Nat, (∀ i j, i<j → j<L → x i<x j) ∧
        ∀ i j, i<j → j<L → Clash (x i) (x j)) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨x,s,e⟩ := b (T+h+1)
  have := capacity p q x s e
  omega

/-- The radius may change with each conflicting pair. Equality
of scan codes suffices at starts k or more after the putative onset. -/
theorem code_test
    (b : ∀ L, ∃ x : Nat → Nat, (∀ i j, i<j → j<L → x i<x j) ∧
      ∀ i j, i<j → j<L → ∃ k, L+k≤x i ∧
        EastScan.code k (x i)=EastScan.code k (x j) ∧
        ∃ m, m<k ∧ orbit (x i) (m+1) ≠ orbit (x j) (m+1)) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨x,s,e⟩ := b (T+h+1)
  have sep (i j : Nat) (l : i<j) (u : j<T+h+1) (eq : x i%h=x j%h) : False := by
    obtain ⟨k,v,c,m,f,z⟩ := e i j l u
    have a := s i j l u
    have b := (codec (T:=T) (h:=h) q (by omega : T+k≤x i)).2 _ _ (by omega) a eq c
    have same := aligned (T:=T) (h:=h) q (by omega : T≤x i) (by omega : T≤x j) eq rfl
    exact z (lip a same b m f)
  have u := Rule30LeftUnbounded.pigeonhole h (T+h+1) (fun i => x i%h)
    (fun _ _ => Nat.mod_lt _ p) (fun i j u v a => by
      rcases Nat.lt_trichotomy i j with l|l|l
      · exact False.elim (sep i j l v a)
      · exact l
      · exact False.elim (sep j i l u a.symm))
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Radial

namespace Ruliology.CellularAutomata.Rule30Orbit.Basin
open Rule30Jen Rule30Prize Rule30Realization Erase WestTree Black LocalEvent Coupling
set_option maxHeartbeats 2400000

/-- Only the actual age x is tested for blocking incoming information. -/
def Protect (x k d : Nat) :=
  ∀ z : Int → Bool, (∀ i : Int, i≤k → z i=cell x i) →
    ∀ t, t≤d → evol z t 0=center (x+t)

/-- A sufficient, deterministic, finite path test in the actual diagram. -/
def edge (x k : Nat) : Nat → Int
  | 0 => (k:Int)
  | t+1 => if cell (x+t) (edge x k t) then edge x k t else edge x k t-1

theorem barrier {x k d : Nat} (good : 0≤edge x k d) : Protect x k d := by
  intro z e t b
  have lan (s : Nat) : Agrees x z s (edge x k s) := by
    induction s with
    | zero => exact e
    | succ s ih =>
      apply advance ih
      rw [edge]
      split
      · exact .inr ⟨rfl,by assumption⟩
      exact .inl (by omega)
  have mono (u : Nat) : t≤u → edge x k u ≤ edge x k t := by
    induction u with
    | zero => intro l;rw [show t=0 by omega];exact Int.le_refl _
    | succ u ih =>
      intro v
      by_cases a : t=u+1
      · rw [a];exact Int.le_refl _
      have := ih (by omega)
      rw [edge];split <;> omega
  exact lan t 0 (Int.le_trans good (mono _ b))

theorem plain (x k : Nat) : Protect x k k := by
  apply barrier
  have lower (t : Nat) : (k:Int)-t ≤ edge x k t := by
    induction t with
    | zero => simp [edge]
    | succ t ih => rw [edge];split <;> omega
  have := lower k;omega

/-- Asymmetric prediction. A shared east prefix determines a potentially
longer west prefix if the future centers coincide. -/
theorem predict {x y k d : Nat} (g : Protect x k d) (e : East x y k)
    (s : Same x y) (j : Nat) (h : j≤d) : orbit x j=orbit y j := by
  let z : Int → Bool := fun i => if 1≤i then cell y i else cell x i
  have i : ∀ a : Int, a≤k → z a=cell x a := by
    intro a l
    unfold z; split
    · have q := e (a.toNat-1) (by omega)
      unfold Flux.E at q
      rw [show (↑(a.toNat-1+1:Nat):Int)=a by omega] at q
      exact q.symm
    exact rfl
  have zc := reflect (x:=z) (y:=cell y) (n:=d)
    (fun p u => by simp [z,u]) (fun t b => by rw [g z i t b,later];exact s t)
    (-(j:Int)) (by omega)
  unfold orbit
  simpa [z,show ¬ 1≤-(j:Int) by omega] using zc

/-- A cylinder never reads the center. -/
def Box (c r x : Nat) := East c x r ∧ ∀ j, j<r → orbit c (j+1)=orbit x (j+1)
def Often (S : Nat → Prop) := ∀ A, ∃ y, A≤y ∧ S y

private theorem bit {S : Nat → Prop} (freq : Often S) (b : Nat → Bool) :
    ∃ v, Often (fun t => S t ∧ b t=v) := by
  by_cases h : Often (fun t => S t ∧ b t=true)
  · exact ⟨true,h⟩
  obtain ⟨a,q⟩ := Classical.not_forall.mp h
  refine ⟨false,fun A => ?_⟩
  obtain ⟨y,u,g⟩ := freq (a+A)
  exact ⟨y,by omega,g,Bool.eq_false_iff.mpr (fun z => q ⟨y,by omega,g,z⟩)⟩

theorem refine_box {S : Nat → Prop} (freq : Often S) (r : Nat) :
    ∃ c, S c ∧ Often (fun y => S y ∧ Box c r y) := by
  induction r generalizing S with
  | zero =>
    obtain ⟨c,_,u⟩ := freq 0
    exact ⟨c,u,fun A => by obtain ⟨y,b,h⟩ := freq A; exact ⟨y,b,h,by constructor <;> intro j l <;> omega⟩⟩
  | succ r ih =>
    obtain ⟨v,p⟩ := bit freq (fun t => Flux.E t (r+1) 0)
    obtain ⟨w,q⟩ := bit p (fun t => orbit t (r+1))
    -- Retain the original set in the infinite subset.
    obtain ⟨c,⟨⟨g,cv⟩,cw⟩,o⟩ := ih q
    refine ⟨c,g,fun A => ?_⟩
    obtain ⟨y,b,⟨⟨s,v'⟩,w'⟩,a,u⟩ := o A
    refine ⟨y,b,s,fun j l => ?_,fun j l => ?_⟩
    · by_cases z : j=r
      · subst j;exact cv.trans v'.symm
      exact a j (by omega)
    by_cases z : j=r
    · subst j;exact cw.trans w'.symm
    exact u j (by omega)


/-- One actual age and infinitely many competitors. Only the first age
has to carry a protection certificate. -/
def Surprise (c r A : Nat) :=
  ∃ x k d, A≤x ∧ Box c r x ∧ 0<d ∧ Protect x k d ∧
    Often (fun y => Box c r y ∧ East x y k ∧ orbit x d≠orbit y d)

private theorem transfer {c r x y k d s : Nat} (b : Box c r x)
    (e : Box x s y) (l : r≤s) (u : k≤s) (v : 0<d) (w : d≤s) :
    Box c r y ∧ East x y k ∧ orbit x d=orbit y d := by
  refine ⟨⟨fun j z => (b.1 j z).trans (e.1 j (by omega)),
    fun j z => (b.2 j z).trans (e.2 j (by omega))⟩,fun j z => e.1 j (by omega),?_⟩
  have g := e.2 (d-1) (by omega)
  rwa [show d-1+1=d by omega] at g

/-- Descend by deleting the first age's color. The coloring itself is
allowed to have arbitrary dependence on the row. -/
theorem descend (A : Nat) (n : Nat) {c r : Nat} (o : Often (Box c r))
    (f : Nat → Nat) (fit : ∀ x, A≤x → Box c r x → f x<n)
    (agree : ∀ x y, A≤x → A≤y → Box c r x → Box c r y → f x=f y → Same x y) :
    ∃ b s, r≤s ∧ Often (Box b s) ∧ (∀ y, Box b s y → Box c r y) ∧ ¬Surprise b s A := by
  induction n generalizing c r f with
  | zero =>
    obtain ⟨x,l,g⟩ := o A
    have := fit x l g
    omega
  | succ n ih =>
    by_cases u : Surprise c r A
    case neg => exact ⟨c,r,by omega,o,fun _ h => h,u⟩
    obtain ⟨x,k,d,l,g,v,p,m⟩ := u
    let s := r+k+d
    obtain ⟨b,⟨bc,ex,h⟩,o'⟩ := refine_box m s
    have sub (y : Nat) (u : Box b s y) :
        Box c r y ∧ East x y k ∧ orbit x d≠orbit y d := by
      obtain ⟨a,e,z⟩ := transfer bc u (by unfold s;omega)
        (by unfold s;omega : k≤s) v (by unfold s;omega)
      exact ⟨a,fun j w => (ex j w).trans (e j w),fun q => h (q.trans z.symm)⟩
    have neq (y : Nat) (b0 : A≤y) (byy : Box b s y) : f y≠f x := by
      intro eq
      obtain ⟨i,j,z⟩ := sub y byy
      exact z (predict p j (agree x y l b0 g i eq.symm) d (by omega))
    let label := fun y => if f y<f x then f y else f y-1
    have freq : Often (Box b s) := fun B => by
      obtain ⟨y,a,_,z⟩ := o' B
      exact ⟨y,a,z⟩
    have small (y : Nat) (a : A≤y) (t : Box b s y) : label y<n := by
      have := neq y a t
      have := fit y a (sub y t).1
      have := fit x l g
      unfold label;split <;> omega
    obtain ⟨z,t,w,bz,q,no⟩ := ih freq label small (by
      intro i j ai aj bi bj eq
      apply agree i j ai aj (sub i bi).1 (sub j bj).1
      have := neq i ai bi
      have := neq j aj bj
      unfold label at eq;split at eq <;> split at eq <;> omega)
    exact ⟨z,t,by unfold s at w;omega,bz,fun y b => (sub y (q y b)).1,no⟩

/-- In *every* infinitely visited cylinder, some infinitely visited
refinement has the prediction property for every individual age ≥ T.
The exceptional finite set may depend on that age, k and d. -/
theorem stable {h T c r : Nat} (hp : 0<h) (q : Regular h T) (u : Often (Box c r)) :
    ∃ b s, r≤s ∧ Often (Box b s) ∧ (∀ y, Box b s y → Box c r y) ∧ ¬Surprise b s T :=
  descend T h u (fun y => y%h) (fun _ _ _ => Nat.mod_lt _ hp)
    (fun _ _ a b _ _ e => aligned q a b e rfl)

/-- No phase, initial width, onset rate, or modular alignment in this test. -/
theorem problem1_of_surprises
    (w : ∃ c r, Often (Box c r) ∧
      ∀ b s, r≤s → Often (Box b s) → (∀ y, Box b s y → Box c r y) →
        ∀ A, Surprise b s A) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨c,r,f,z⟩ := w
  obtain ⟨b,s,v,o,i,g⟩ := stable p q f
  exact g (z b s v o i T)

end Ruliology.CellularAutomata.Rule30Orbit.Basin

namespace Ruliology.CellularAutomata.Rule30Orbit.Perfect
open Rule30Jen Rule30Prize WestTree Flux LocalEvent
open Radial (Clash)
open Black (orbit)
set_option maxHeartbeats 2400000

def Color (S : Nat → Prop) (n : Nat) :=
  ∃ f : Nat → Nat, (∀ t, S t → f t<n) ∧
    ∀ i j, S i → S j → Clash i j → f i≠f j

def Clique (S : Nat → Prop) (n : Nat) :=
  ∃ f : Nat → Nat, (∀ i, i<n → S (f i)) ∧
    ∀ i j, i<j → j<n → Clash (f i) (f j)

def Exact (S : Nat → Prop) (n : Nat) := Color S n ∧ Clique S n

theorem reverse {x y : Nat} (c : Clash x y) : Clash y x := by
  obtain ⟨r,b,j,l,h⟩ := c
  exact ⟨r,fun i p => (b i p).symm,j,l,Ne.symm h⟩

theorem le {S : Nat → Prop} {m n : Nat} (a : Clique S m) (b : Color S n) : m≤n := by
  obtain ⟨f,u,v⟩ := a
  obtain ⟨g,l,r⟩ := b
  apply Rule30LeftUnbounded.pigeonhole n m (fun i => g (f i)) (fun i h => l _ (u i h))
  intro i j hi hj eq
  rcases Nat.lt_trichotomy i j with c|c|c
  · exact False.elim (r _ _ (u _ hi) (u _ hj) (v i j c hj) eq)
  · exact c
  · exact False.elim (r _ _ (u _ hj) (u _ hi) (v j i c hi) eq.symm)

def Part (S : Nat → Prop) (f : Nat → Bool) (u : Bool) := fun x => S x ∧ f x=u

theorem parallel {S : Nat → Prop} {f : Nat → Bool} {m n : Nat}
    (l : Exact (Part S f false) m) (r : Exact (Part S f true) n)
    (no : ∀ x y, S x → S y → Clash x y → f x=f y) : Exact S (max m n) := by
  obtain ⟨⟨a,p,u⟩,⟨g,b,i⟩⟩ := l
  obtain ⟨⟨c,q,v⟩,⟨h,d,j⟩⟩ := r
  constructor
  · refine ⟨fun x => if f x then c x else a x,fun x hx => ?_,fun x y hx hy z => ?_⟩
    · dsimp only
      cases e : f x
      · exact Nat.le_trans (p x ⟨hx,e⟩) (Nat.le_max_left _ _)
      · exact Nat.le_trans (q x ⟨hx,e⟩) (Nat.le_max_right _ _)
    · have eq := no x y hx hy z
      dsimp only
      rw [←eq]
      cases e : f x
      · exact u _ _ ⟨hx,e⟩ ⟨hy,eq.symm.trans e⟩ z
      · exact v _ _ ⟨hx,e⟩ ⟨hy,eq.symm.trans e⟩ z
  · rcases Nat.le_total m n with lo|lo
    · rw [Nat.max_eq_right lo];exact ⟨h,fun t e => (d t e).1,j⟩
    · rw [Nat.max_eq_left lo];exact ⟨g,fun t e => (b t e).1,i⟩

theorem series {S : Nat → Prop} {f : Nat → Bool} {m n : Nat}
    (l : Exact (Part S f false) m) (r : Exact (Part S f true) n)
    (all : ∀ x y, Part S f false x → Part S f true y → Clash x y) : Exact S (m+n) := by
  obtain ⟨⟨a,p,u⟩,⟨g,b,i⟩⟩ := l
  obtain ⟨⟨c,q,v⟩,⟨h,d,j⟩⟩ := r
  constructor
  · refine ⟨fun x => if f x then m+c x else a x,fun x hx => ?_,fun x y hx hy z => ?_⟩
    · dsimp only
      split
      · rename_i e;have := q x ⟨hx,e⟩;omega
      · rename_i e;have := p x ⟨hx,Bool.eq_false_iff.mpr e⟩;omega
    · dsimp only
      cases ex : f x <;> cases ey : f y
      · exact u _ _ ⟨hx,ex⟩ ⟨hy,ey⟩ z
      · have := p x ⟨hx,ex⟩
        exact (show a x ≠ m+c y by omega)
      · have := p y ⟨hy,ey⟩
        exact (show m+c x ≠ a y by omega)
      · exact fun e => v _ _ ⟨hx,ex⟩ ⟨hy,ey⟩ z (Nat.add_left_cancel e)
  · refine ⟨fun t => if t<m then g t else h (t-m),fun t e => ?_,fun x y l e => ?_⟩
    · dsimp only;split
      · exact (b t (by omega)).1
      · exact (d (t-m) (by omega)).1
    · dsimp only;split <;> split
      · exact i x y l (by omega)
      · exact all _ _ (b x (by omega)) (d (y-m) (by omega))
      · omega
      · exact j (x-m) (y-m) (by omega) (by omega)

def Common (S : Nat → Prop) (d : Nat) := ∀ x y, S x → S y → East x y d ∧
   ∀ j, j<d → orbit x (j+1)=orbit y (j+1)

private theorem base {S : Nat → Prop} {d : Nat} (a : ∀ x, S x → x≤d)
    (b : Common S d) : ∃ n, Exact S n := by
  by_cases nt : ∃ x, S x
  · obtain ⟨t,ht⟩ := nt
    refine ⟨1,⟨fun _ => 0,by intros;exact Nat.zero_lt_one,fun x y hx hy z => ?_⟩,
      fun _ => t,fun _ _ => ht,by intros;omega⟩
    have unique (i j : Nat) (p : S i) (q : S j) : j≤i := by
      apply Nat.le_of_not_gt
      intro ij
      have := (Black.low_iff i j d).mpr (b i j p q).2
      exact Depth.different ij (Depth.truncate (a j q) this)
    have e := Nat.le_antisymm (unique y x hy hx) (unique x y hx hy)
    subst x
    obtain ⟨_,_,_,_,v⟩ := z
    exact False.elim (v rfl)
  · refine ⟨0,⟨fun _ => 0,fun x h => False.elim (nt ⟨x,h⟩),
      fun x _ h => False.elim (nt ⟨x,h⟩)⟩,fun _ => 0,by intros;omega,by intros;omega⟩

theorem tree (w d : Nat) {S : Nat → Prop}
    (a : ∀ x, S x → x≤d+w) (b : Common S d) : ∃ n, Exact S n := by
  induction w generalizing d S with
  | zero => exact base a b
  | succ w ih =>
    let e := fun x => E x (d+1) 0
    let u := fun x => orbit x (d+1)
    have side (v : Bool) : ∃ m, Exact (Part S e v) m := by
      have east (x y : Nat) (p : Part S e v x) (q : Part S e v y) : East x y (d+1) := by
        intro j l
        by_cases eq : j=d
        · subst j; exact p.2.trans q.2.symm
        exact (b x y p.1 q.1).1 j (by omega)
      have sub (z : Bool) : ∃ m, Exact (Part (Part S e v) u z) m := by
        apply ih (d:=d+1)
        · intro x p; have := a x p.1.1;omega
        intro x y p q
        refine ⟨east x y p.1 q.1,fun j l => ?_⟩
        by_cases eq : j=d
        · subst j;exact p.2.trans q.2.symm
        exact (b x y p.1.1 q.1.1).2 j (by omega)
      obtain ⟨m,l⟩ := sub false
      obtain ⟨n,r⟩ := sub true
      refine ⟨m+n,series l r (fun x y hx hy => ⟨d+1,east x y hx.1 hy.1,d,by omega,?_⟩)⟩
      exact fun eq => Bool.false_ne_true (hx.2.symm.trans (eq.trans hy.2))
    obtain ⟨m,l⟩ := side false
    obtain ⟨n,r⟩ := side true
    refine ⟨max m n, parallel l r (fun x y hx hy z => ?_)⟩
    obtain ⟨k,p,j,h,q⟩ := z
    have dj : d≤j := Nat.le_of_not_gt (fun h => q ((b x y hx hy).2 j h))
    exact p d (by omega)

/-- The graph is perfect on all finite age sets, not just on initial intervals. -/
theorem finite {S : Nat → Prop} {M : Nat} (a : ∀ t, S t → t≤M) :
    ∃ n, Exact S n :=
  tree M 0 (fun t h => by have := a t h;omega) (by
    intro x y _ _;constructor <;> intro j l <;> omega)

theorem iff_color {S : Nat → Prop} {M n : Nat} (a : ∀ t, S t → t≤M) :
    Color S n ↔ ¬Clique S (n+1) := by
  constructor
  · intro c k;have := le k c;omega
  intro z
  obtain ⟨m,⟨f,p,q⟩,⟨g,l,r⟩⟩ := finite a
  have u : m≤n := by
    apply Nat.le_of_not_gt
    intro bad
    exact z ⟨g,fun i h => l i (by omega),fun i j e h => r i j e (by omega)⟩
  exact ⟨f,fun t h => Nat.lt_of_lt_of_le (p t h) u,q⟩

end Ruliology.CellularAutomata.Rule30Orbit.Perfect

namespace Ruliology.CellularAutomata.Rule30Orbit.Forecast
open Rule30Jen Rule30Prize Basin Black WestTree LocalEvent Coupling
set_option maxHeartbeats 2000000

/-- R and W are arbitrary reference strings, indexed by positive distance.
Neither is required to come from any actual age. -/
def Fits (R : Nat → Bool) (x k : Nat) :=
    ∀ i, i<k → Flux.E x (i+1) 0=R (i+1)

def Diff (W : Nat → Bool) (x d : Nat) :=
    0<d ∧ (∀ j, 0<j → j<d → orbit x j=W j) ∧ orbit x d≠W d

def Hit (R W : Nat → Bool) (x d : Nat) :=
    Diff W x d ∧ ∃ k, Fits R x k ∧ Protect x k d

theorem trim {R : Nat → Bool} {x y k m : Nat}
    (f : Fits R x k) (g : Fits R y m) (b : k≤m) : East x y k :=
  fun i u => (f i u).trans (g i (by omega)).symm

theorem shorter {R : Nat → Bool} {x y k m d b : Nat}
    (f : Fits R x k) (p : Protect x k d) (g : Fits R y m) (q : Protect y m b)
    (s : Same x y) (j : Nat) (l : j≤d) (u : j≤b) : orbit x j=orbit y j := by
  rcases Nat.le_total k m with h|h
  · exact predict p (trim f g h) s j l
  exact (predict q (trim g f h) (fun t => (s t).symm) j u).symm

/-- Ages with different first western deviations from W force
different center futures. No ordering of the eastern lengths. -/
theorem unique {R W : Nat → Bool} {x y d b : Nat}
    (a : Hit R W x d) (z : Hit R W y b) (s : Same x y) : d=b := by
  obtain ⟨⟨ld,fx,nx⟩,k,e,p⟩ := a
  obtain ⟨⟨lb,fy,ny⟩,m,f,q⟩ := z
  have g := shorter e p f q s
  rcases Nat.lt_trichotomy d b with l|l|l
  · exact False.elim (nx ((g d (by omega) (by omega)).trans (fy d ld l)))
  · exact l
  · exact False.elim (ny ((g b (by omega) (by omega)).symm.trans (fx b lb l)))

theorem bound {h T L : Nat} (p : 0<h) (r : Regular h T)
    (R W : Nat → Bool) (x d : Nat → Nat)
    (v : ∀ i, i<L → Hit R W (x i) (d i))
    (sep : ∀ i j, i<L → j<L → d i=d j → i=j) : L≤T+h := by
  let label := fun y => if y<T then y else T+y%h
  apply Rule30LeftUnbounded.pigeonhole (T+h) L (fun i => label (x i))
    (fun i _ => by have := Nat.mod_lt (x i) p;unfold label;split <;> omega)
  intro i j a b e
  apply sep i j a b
  apply unique (v i a) (v j b)
  unfold label at e
  split at e <;> split at e <;> try omega
  · rw [e];exact fun _ => rfl
  exact aligned r (by omega) (by omega) (Nat.add_left_cancel e) rfl

/-- A certificate for each size consists of two reference strings
and individual finite paths on the singleton, with distinct depths. -/
theorem problem1_of_depths
    (w : ∀ L, ∃ (R W : Nat → Bool) (x k d : Nat → Nat),
      (∀ i, i<L → Diff W (x i) (d i) ∧ Fits R (x i) (k i) ∧
        0≤edge (x i) (k i) (d i)) ∧
      ∀ i j, i<L → j<L → d i=d j → i=j) : Problem1 := by
  rintro ⟨T,h,p,r⟩
  obtain ⟨R,W,x,k,d,v,s⟩ := w (T+h+1)
  have := bound p r R W x d (fun i l =>
    ⟨(v i l).1,k i,(v i l).2.1,barrier (v i l).2.2⟩) s
  omega

/-- In a stable class, a shared recurrent eastern word coordinates
the forecasts of two individual ages. The western side does not
need to recur for either one. -/
theorem local_read {b s A x y k d : Nat} (no : ¬Surprise b s A)
    (l : A≤x) (u : A≤y) (a : Box b s x) (z : Box b s y) (g : 0<d)
    (p : Protect x k d) (q : Protect y k d) (e : East x y k)
    (v : Often (fun t => Box b s t ∧ East x t k)) : orbit x d=orbit y d := by
  by_cases h : Often (fun t => Box b s t ∧ East x t k ∧ orbit x d≠orbit t d)
  · exact False.elim (no ⟨x,k,d,l,a,g,p,h⟩)
  obtain ⟨B,n⟩ := Classical.not_forall.mp h
  apply Classical.byContradiction
  intro bad
  refine no ⟨y,k,d,u,z,g,q,fun C => ?_⟩
  obtain ⟨t,w,c,f⟩ := v (B+C)
  refine ⟨t,by omega,c,fun j i => (e j i).symm.trans (f j i),?_⟩
  exact fun m => n ⟨t,by omega,c,f,fun eq => bad (eq.trans m.symm)⟩

end Ruliology.CellularAutomata.Rule30Orbit.Forecast

namespace Ruliology.CellularAutomata.Rule30Orbit.Forecast
open Rule30Jen Rule30Prize Basin Black WestTree LocalEvent Coupling

/-- Variable depths and variable eastern lengths, all compared against
one common arbitrary eastern tape. West words must be incomparable
by the prefix relation, with no hypothesis on their order. -/
def Family (L : Nat) (R : Nat → Bool) (x k d : Nat → Nat) :=
   (∀ i, i<L → Fits R (x i) (k i) ∧ Protect (x i) (k i) (d i)) ∧
   ∀ i j, i<j → j<L → ∃ u, 0<u ∧ u≤d i ∧ u≤d j ∧ orbit (x i) u≠orbit (x j) u

theorem capacity {T h L : Nat} (hp : 0<h) (q : Regular h T)
    {R : Nat → Bool} {x k d : Nat → Nat} (a : Family L R x k d) : L≤T+h := by
  let label := fun y => if y<T then y else T+y%h
  have sep (i j : Nat) (l : i<j) (u : j<L) (e : label (x i)=label (x j)) : False := by
    have s : Same (x i) (x j) := by
      unfold label at e
      split at e <;> split at e <;> try omega
      · rw [e];exact fun _ => rfl
      exact aligned q (by omega) (by omega) (Nat.add_left_cancel e) rfl
    obtain ⟨m,_,r,t,f⟩ := a.2 i j l u
    obtain ⟨b,c⟩ := a.1 i (by omega)
    obtain ⟨v,w⟩ := a.1 j u
    exact f (shorter b c v w s m r t)
  apply Rule30LeftUnbounded.pigeonhole (T+h) L (fun i => label (x i))
    (fun i _ => by have := Nat.mod_lt (x i) hp;unfold label;split <;> omega)
  intro i j ib jb e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (sep i j l jb e)
  · exact l
  · exact False.elim (sep j i l ib e.symm)

theorem problem1_of_families
    (f : ∀ L, ∃ R x k d, Family L R x k d) : Problem1 := by
  rintro ⟨T,h,hp,q⟩
  obtain ⟨_,_,_,_,g⟩ := f (T+h+1)
  have := capacity hp q g
  omega

/-- In particular, a *single* eastern word of fixed width k for each L
suffices if its protected western responses at depth d are unbounded
in number. Neither k nor d is fixed across the outer quantifier. -/
theorem problem1_of_fixed
    (f : ∀ L : Nat, ∃ (R : Nat → Bool) (x : Nat → Nat) (k d : Nat),
      (∀ i, i<L → Fits R (x i) k ∧ 0≤edge (x i) k d) ∧
      ∀ i j, i<j → j<L → ∃ u, 0<u ∧ u≤d ∧ orbit (x i) u≠orbit (x j) u) :
    Problem1 := by
  apply problem1_of_families
  intro L
  obtain ⟨R,x,k,d,s,m⟩ := f L
  refine ⟨R,x,fun _ => k,fun _ => d,fun i l => ⟨(s i l).1,barrier (s i l).2⟩,?_⟩
  intro i j l u
  obtain ⟨a,b,c,g⟩ := m i j l u
  exact ⟨a,b,c,c,g⟩

end Ruliology.CellularAutomata.Rule30Orbit.Forecast

namespace Ruliology.CellularAutomata.Rule30Orbit.Order
open Rule30Jen Rule30Prize Flux LocalEvent
open Radial (Clash)
open Black (orbit)
open Perfect (Color Clique)
set_option maxHeartbeats 2500000

/-- Compare the first unequal western site, under equality of eastern sites
at least as far from the center. The dates in this order need not increase. -/
def At (x y d : Nat) :=
  East x y (d+1) ∧ (∀ j, j<d → orbit x (j+1)=orbit y (j+1)) ∧
  orbit x (d+1)=false ∧ orbit y (d+1)=true

def Before (x y : Nat) := ∃ d, At x y d

theorem clash {x y : Nat} (h : Before x y) : Clash x y := by
  obtain ⟨d,e,_,a,b⟩ := h
  exact ⟨d+1,e,d,by omega,fun u => Bool.false_ne_true (a.symm.trans (u.trans b))⟩

private theorem least {P : Nat → Prop} {j : Nat} (p : P j) :
    ∃ d, d≤j ∧ P d ∧ ∀ i, i<d → ¬P i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases a : ∃ i, i<j ∧ P i
    · obtain ⟨i,l,v⟩ := a
      obtain ⟨d,g,w,b⟩ := ih i l v
      exact ⟨d,by omega,w,b⟩
    exact ⟨j,by omega,p,fun i b h => a ⟨i,b,h⟩⟩

theorem orientation (x y : Nat) : Clash x y ↔ Before x y ∨ Before y x := by
  constructor
  · rintro ⟨n,e,j,l,w⟩
    obtain ⟨d,a,p,v⟩ := least (P:=fun i => orbit x (i+1)≠orbit y (i+1)) w
    have agree (i : Nat) (b : i<d) : orbit x (i+1)=orbit y (i+1) :=
      Classical.byContradiction (v i b)
    rcases (show ∀ a b : Bool, a≠b → a=false ∧ b=true ∨ a=true ∧ b=false by decide) _ _ p
      with h|h
    · exact Or.inl ⟨d,fun i u => e i (by omega),agree,h⟩
    · exact Or.inr ⟨d,fun i u => (e i (by omega)).symm,fun i u => (agree i u).symm,h.2,h.1⟩
  · exact fun h => h.elim clash (fun z => Perfect.reverse (clash z))

theorem compose {x y z d e : Nat} (a : At x y d) (b : At y z e) :
    d≠e ∧ At x z (min d e) := by
  have ne : d≠e := by
    rintro rfl
    exact Bool.false_ne_true (b.2.2.1.symm.trans a.2.2.2)
  refine ⟨ne,fun j l => (a.1 j (by omega)).trans (b.1 j (by omega)),
    fun j l => (a.2.1 j (by omega)).trans (b.2.1 j (by omega)),?_⟩
  rcases Nat.lt_or_gt_of_ne ne with u|u
  · rw [Nat.min_eq_left (by omega : d≤e)]
    exact ⟨a.2.2.1,(b.2.1 d u).symm.trans a.2.2.2⟩
  · rw [Nat.min_eq_right (by omega : e≤d)]
    exact ⟨(a.2.1 e u).trans b.2.2.1,b.2.2.2⟩

theorem trans {x y z : Nat} (a : Before x y) (b : Before y z) : Before x z := by
  obtain ⟨d,a⟩ := a
  obtain ⟨e,b⟩ := b
  exact ⟨_,(compose a b).2⟩

/-- Heights count edges, so an age alone has height zero. -/
def Chain (S : Nat → Prop) : Nat → Nat → Prop
  | 0, t => S t
  | k+1, t => S t ∧ ∃ u, Chain S k u ∧ Before u t

theorem ends {S : Nat → Prop} {k x : Nat} (a : Chain S k x) : S x := by
  cases k with
  | zero => exact a
  | succ _ => exact a.1

theorem realize {S : Nat → Prop} {k t : Nat} (a : Chain S k t) :
    ∃ f : Nat → Nat, f k=t ∧ (∀ i, i≤k → S (f i)) ∧
      ∀ i j, i<j → j≤k → Before (f i) (f j) := by
  induction k generalizing t with
  | zero => exact ⟨fun _ => t,rfl,fun _ _ => a,by intros;omega⟩
  | succ k ih =>
    obtain ⟨ht,u,g,p⟩ := a
    obtain ⟨f,e,h,l⟩ := ih g
    refine ⟨fun i => if i=k+1 then t else f i,by simp,fun i u => ?_,fun i j lt b => ?_⟩
    · dsimp only;split
      · exact ht
      · exact h i (by omega)
    · dsimp only
      rw [ite_eq_right (by omega : i≠k+1)]
      split
      · by_cases z : i=k
        · rw [z,e];exact p
        have v := l i k (by omega) (by omega)
        rw [e] at v
        exact trans v p
      exact l i j lt (by omega)

theorem clique {S : Nat → Prop} {k t : Nat} (a : Chain S k t) : Clique S (k+1) := by
  obtain ⟨f,_,h,p⟩ := realize a
  exact ⟨f,fun i l => h i (by omega),fun i j l b => clash (p i j l (by omega))⟩

private theorem maximal {P : Nat → Prop} {n : Nat} (e : P 0) :
    ∃ m, m≤n ∧ P m ∧ ∀ k, k≤n → P k → k≤m := by
  induction n with
  | zero => exact ⟨0,by omega,e,by intros;omega⟩
  | succ n ih =>
    by_cases a : P (n+1)
    · exact ⟨_,by exact Nat.le_refl _,a,fun _ h _ => h⟩
    obtain ⟨m,h,p,b⟩ := ih
    refine ⟨m,by omega,p,fun k l u => b k ?_ u⟩
    exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne l (fun z => a ((congrArg P z).mp u)))

theorem ranks {S : Nat → Prop} {n : Nat} (no : ¬Clique S (n+1)) :
    ∃ r : Nat → Nat, (∀ x, S x → r x<n ∧ Chain S (r x) x) ∧
      ∀ x y, S x → S y → Before x y → r x<r y := by
  classical
  have cap {t k : Nat} (a : Chain S k t) : k<n := by
    apply Nat.lt_of_not_ge
    intro g
    obtain ⟨f,p,q⟩ := clique a
    exact no ⟨f,fun i h => p i (by omega),fun i j l b => q i j l (by omega)⟩
  have point (x : Nat) : ∃ v, S x → v<n ∧ Chain S v x ∧ ∀ k, Chain S k x → k≤v := by
    by_cases e : S x
    · obtain ⟨v,_,p,b⟩ := maximal (n:=n) (P:=fun k => Chain S k x) e
      exact ⟨v,fun _ => ⟨cap p,p,fun _ z => b _ (Nat.le_of_lt (cap z)) z⟩⟩
    exact ⟨0,fun u => False.elim (e u)⟩
  let r := fun x => Classical.choose (point x)
  have prop (x : Nat) (h : S x) : r x<n ∧ Chain S (r x) x ∧ ∀ k, Chain S k x → k≤r x :=
    Classical.choose_spec (point x) h
  refine ⟨r,fun x h => ⟨(prop x h).1,(prop x h).2.1⟩,fun x y a b p => ?_⟩
  exact (prop y b).2.2 (r x+1) ⟨b,x,(prop x a).2.1,p⟩

/-- For arbitrary subsets of the infinite singleton orbit, without a cutoff. -/
theorem iff_color (S : Nat → Prop) (n : Nat) : Color S n ↔ ¬Clique S (n+1) := by
  constructor
  · intro c k;have := Perfect.le k c;omega
  intro z
  obtain ⟨r,p,l⟩ := ranks z
  refine ⟨r,fun x h => (p x h).1,fun x y a b c => ?_⟩
  rcases (orientation x y).mp c with v|v
  · exact Nat.ne_of_lt (l x y a b v)
  · exact Ne.symm (Nat.ne_of_lt (l y x b a v))

def Cylinder (x y r : Nat) := East x y r ∧ ∀ j, j<r → orbit x (j+1)=orbit y (j+1)

theorem pinned {S : Nat → Prop} {k t : Nat} (a : Chain S (k+1) t)
    (peak : ∀ v, ¬Chain S (k+2) v) :
    ∃ d, d<t ∧ orbit t (d+1)=true ∧
      ∀ x y, S x → S y → Cylinder t x (d+1) → Cylinder t y (d+1) →
        ∀ r, East x y r → Cylinder x y r := by
  obtain ⟨_,u,g,d,ed⟩ := a
  have black := ed.2.2.2
  have dt : d<t := by
    apply Nat.lt_of_not_ge
    intro p
    have eq := cell_eq_false_of_lt t (-(↑(d+1:Nat):Int)) (by omega)
    exact Bool.false_ne_true (eq.symm.trans black)
  have top (x : Nat) (s : S x) (c : Cylinder t x (d+1)) : Chain S (k+1) x := by
    refine ⟨s,u,g,d,fun j h => (ed.1 j h).trans (c.1 j h),
      fun j h => (ed.2.1 j h).trans (c.2 j (by omega)),ed.2.2.1,?_⟩
    exact (c.2 d (by omega)).symm.trans black
  refine ⟨d,dt,black,fun x y sx sy bx byy r e => ⟨e,fun j h => ?_⟩⟩
  apply Classical.byContradiction
  intro ne
  rcases (orientation x y).mp ⟨r,e,j,h,ne⟩ with z|z
  · exact peak y ⟨sy,x,top x sx bx,z⟩
  · exact peak x ⟨sx,y,top y sy byy,z⟩

end Ruliology.CellularAutomata.Rule30Orbit.Order
