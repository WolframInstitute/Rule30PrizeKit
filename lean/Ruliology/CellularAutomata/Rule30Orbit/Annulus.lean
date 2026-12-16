module

public import Ruliology.CellularAutomata.Rule30Orbit.Placement

/-!
# Rule 30 orbit comparisons — Annulus

Restore inner data from matching rims. Bound the inner vocabulary and
convert conflicts between overlapping bands into sufficient conditions.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Tight
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling
set_option maxHeartbeats 2400000

/-- The last usable letter of a nonempty ladder must be white. -/
theorem discard {x k n : Nat} (p : actual x k=true) (l : Ladder x k n) :
    Ladder x (k-1) n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨b,j,m,r,g,a⟩ := l
    have ne : j+3*m+3≠k := by
      intro eq
      have f := g.2.2
      rw [eq,p] at f
      contradiction
    exact ⟨b,j,m,by omega,g,a⟩

theorem minimum {t r n : Nat} (a : Ladder t r n) : 4*n≤r+1 := by
  induction n generalizing t r with
  | zero => omega
  | succ n ih =>
    obtain ⟨o,k,m,z,u,v⟩ := a
    cases t with
    | zero => omega
    | succ t =>
      by_cases p : k=0
      · have := ih v;omega
      have := ih (discard (Stock.black u) v)
      omega

def alt (i : Nat) := decide (i%2=0)
def Band (t b n : Nat) := ∀ j : Nat, b≤j → j<4*n → actual t j=alt j

theorem next (j : Nat) : alt (j+1) = !alt j := by
  unfold alt
  by_cases h : j%2=0
  · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

theorem top {t b n : Nat} (l : b≤n+1) (a : Band (t+1) b (n+1)) :
    Mark (t+1) (4*n) 0 := by
  have z : alt (4*n)=true := decide_eq_true (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [a _ (by omega) (by omega),next,z];rfl
  · intro j h
    rw [show 4*n+2+j=4*n+1+1 by omega,a _ (by omega) (by omega), next,next,z];rfl
  rw [show 4*n+3*0+3=4*n+1+1+1 by omega,a _ (by omega) (by omega),next,next,next,z];rfl

theorem retreat {t b n : Nat} (l : b≤n+1) (a : Band (t+1) b (n+1)) :
    ∀ j, b≤j+1 → j≤4*n → actual t j=alt j := by
  have hi := Stock.black (top l a)
  have h (d : Nat) : ∀ j, b≤j+1 → j+d=4*n → actual t j=alt j := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro j u v
      by_cases eq : j=4*n
      · rw [eq,hi];exact (decide_eq_true (by omega : 4*n%2=0)).symm
      have z := a (j+1) u (by omega)
      rw [actual_law,next,ih (d-1) (by omega) (j+1) (by omega) (by omega),next] at z
      by_cases c : j+1=4*n
      · have y : alt (j+1)=true := decide_eq_true (by omega)
        rw [next] at y
        exact (by decide : ∀ a b d : Bool, (!b)=true → rule a (!b) d=(!b) → a=b) _ _ _ y z
      rw [ih (d-2) (by omega) (j+2) (by omega) (by omega),next,next] at z
      exact (by decide : ∀ a b : Bool, rule a (!b) (!(!b))=(!b) → a=b) _ _ z
  exact fun j u v => h (4*n-j) j u (by omega)

theorem impossible {b n : Nat} (l : b≤n+1) (a : Band 0 b (n+1)) : False := by
  have u := a (4*n+2) (by omega) (by omega)
  have z : alt (4*n+2)=true := decide_eq_true (by omega)
  rw [z] at u
  simp [actual,cell] at u
  omega

/-- Equality at the universal minimum is rigid. The n−1 innermost
eastern sites are unrestricted by this test. -/
theorem exact_shape {t n : Nat} : Ladder t (4*n-1) n ↔ Band t n n := by
  induction n generalizing t with
  | zero => exact ⟨fun _ j l u => by omega,fun _ => trivial⟩
  | succ n ih =>
    cases t with
    | zero =>
      exact ⟨fun a => False.elim ((Nat.lt_irrefl 0) a.1),fun a => False.elim (impossible (by omega) a)⟩
    | succ t =>
      constructor
      · rintro ⟨_,k,m,g,v,x⟩
        have p := Stock.black v
        have y := discard p x
        have u := minimum y
        have w := minimum x
        have eq : k=4*n := by omega
        have e : m=0 := by omega
        subst k m
        have prev := ih.mp y
        have bit (j : Nat) (l : n≤j) (r : j≤4*n) : actual t j=alt j := by
          by_cases f : j=4*n
          · rw [f,p];exact (decide_eq_true (by omega : 4*n%2=0)).symm
          exact prev _ l (by omega)
        have z : alt (4*n)=true := decide_eq_true (by omega)
        intro j l r
        by_cases endpt : 4*n<j
        · rcases (show j=4*n+1 ∨ j=4*n+2 ∨ j=4*n+3 by omega) with f|f|f
          · rw [f,v.1,next,z];rfl
          · have hh := v.2.1 0 (by omega)
            rw [f,hh,next,next,z];rfl
          · have hh := v.2.2
            rw [f,show 4*n+3=4*n+3*0+3 by omega,hh]
            rw [Nat.mul_zero,Nat.add_zero,next,next,next,z];rfl
        cases j with
        | zero => omega
        | succ j =>
          rw [actual_law,bit _ (by omega) (by omega),bit _ (by omega) (by omega)]
          by_cases b : j+1=4*n
          · rw [b,z]
            have s := next j
            rw [b,z] at s
            exact (by decide : ∀ a b : Bool, true=(!a) → rule a true b=true) _ _ s
          rw [bit _ (by omega) (by omega),next,next,next]
          exact (by decide : ∀ a : Bool, rule a (!a) (!(!a))=(!a)) _
      intro a
      refine ⟨by omega,4*n,0,by omega,top (by omega) a,?_⟩
      apply wider _ (by omega : 4*n-1≤4*n)
      exact ih.mpr (fun j l r => retreat (by omega) a j (by omega) (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.Tight

namespace Ruliology.CellularAutomata.Rule30Orbit.Tight
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling
set_option maxHeartbeats 1800000

theorem descent {t n b : Nat} (l : b≤n) (a : Band t b n) :
    n≤t ∧ ∀ s, 0<s → s≤n → b≤s → center (t-s)=true := by
  induction n generalizing t b with
  | zero => exact ⟨by omega,by intros;omega⟩
  | succ n ih =>
    cases t with
    | zero => exact False.elim (impossible l a)
    | succ t =>
      have u := retreat l a
      have old : Band t (b-1) n := fun j e p => u _ (by omega) (by omega)
      obtain ⟨x,y⟩ := ih (by omega) old
      refine ⟨by omega,fun s p h z => ?_⟩
      by_cases f : s=1
      · rw [f,Nat.add_sub_cancel]
        exact u 0 (by omega) (by omega)
      rw [show t+1-s=t-(s-1) by omega]
      exact y _ (by omega) (by omega) (by omega)

/-- Two tight tests, on the same row or on rows sharing just the
overlap, fill a single band. Equal centers are not required. -/
theorem bridge {t u m n : Nat} (_l : m≤n) (b : n≤4*m)
    (x : Ladder t (4*n-1) n) (y : Ladder u (4*m-1) m)
    (a : ∀ j, m≤j → j<n → actual t j=actual u j) : Band t m n := by
  intro j p q
  by_cases z : j<n
  · exact (a j p z).trans (exact_shape.mp y j p (by omega))
  exact exact_shape.mp x j (by omega) q

private theorem dark {T h z : Nat} (p : 0<h) (q : Regular h T) (r : T≤z)
    (c : ∀ i, i<h → center (z+i)=true) : False := by
  have u (t : Nat) (l : z≤t) : center t=true := by
    have y : z+(t-z)%h≤t := by have := Nat.mod_le (t-z) h;omega
    have e : t%h=(z+(t-z)%h)%h := by
      rw [Nat.add_mod_mod, Nat.add_sub_of_le l]
    exact (aligned q (by omega : T≤t) (by omega : T≤z+(t-z)%h) e rfl 0).trans
      (c _ (Nat.mod_lt _ p))
  have v (t : Nat) (l : z≤t) : cell t (-1)=false := by
    have w := u (t+1) (by omega)
    change rule (cell t (-1)) (center t) (cell t 1)=true at w
    rw [u t l] at w
    exact (by decide : ∀ a b : Bool,rule a true b=true → a=false) _ _ w
  exact not_adjacent (-1)
    ⟨z,1,by decide,fun t l => (v (t+1) (by omega)).trans (v t l).symm⟩
    ⟨z,1,by decide,fun t l => (u (t+1) (by omega)).trans (u t l).symm⟩

theorem ceiling {T h t m n : Nat} (p : 0<h) (q : Regular h T)
    (a : Band t m n) : n < m+T+h := by
  apply Nat.lt_of_not_ge
  intro v
  obtain ⟨w,c⟩ := descent (by omega) a
  apply dark p q (by omega : T≤t-n+T)
  intro i l
  rw [show t-n+T+i=t-(n-(T+i)) by omega]
  exact c _ (by omega) (by omega) (by omega)

/-- The gap, rather than the height of either test alone, must grow.
Neither opposite colors nor duplicate eastern words are needed. -/
theorem problem1_of_two (f : ∀ k, ∃ m n t, m+k≤n ∧ n≤4*m ∧
    Ladder t (4*m-1) m ∧ Ladder t (4*n-1) n) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨m,n,t,v,b,y,x⟩ := f (T+h)
  have := ceiling p q (bridge (by omega) b x y (fun _ _ _ => rfl))
  omega

/-- One eastern word at one age for each k. An arbitrarily long
initial portion of the word can be left unspecified. -/
theorem problem1_of_bands
    (f : ∀ k, ∃ m n t, m+k≤n ∧ Band t m n) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨m,n,t,v,a⟩ := f (T+h)
  have := ceiling p q a
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Tight

namespace Ruliology.CellularAutomata.Rule30Orbit.Tight
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow
set_option maxHeartbeats 2000000

def Shortest (t n : Nat) := Ladder t (4*n-1) n

theorem inner {x y n : Nat} (a : Shortest x n) (b : Shortest y n)
    (w : Word (x-n) (y-n) n) : Read x y (4*n-1) := by
  induction n generalizing x y with
  | zero => intro j h;omega
  | succ n ih =>
    have s := exact_shape.mp a
    have t := exact_shape.mp b
    cases x with
    | zero => exact False.elim (impossible (by omega) s)
    | succ x =>
      cases y with
      | zero => exact False.elim (impossible (by omega) t)
      | succ y =>
        have px := retreat (by omega) s
        have py := retreat (by omega) t
        have hx : Shortest x n := exact_shape.mpr (fun j l r => px _ (by omega) (by omega))
        have hy : Shortest y n := exact_shape.mpr (fun j l r => py _ (by omega) (by omega))
        rw [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega] at w
        have prev := ih hx hy (fun j l => w j (by omega))
        have xp := old hx (y:=x) (fun _ _ => rfl)
        have yp := old hy (y:=y) (fun _ _ => rfl)
        have z := w n (by omega)
        rw [Nat.sub_add_cancel xp,Nat.sub_add_cancel yp] at z
        have eq (j : Nat) (l : j≤4*n) : actual x j=actual y j := by
          cases j with
          | zero => exact z
          | succ j =>
            by_cases last : j+1=4*n
            · exact (px _ (by omega) l).trans (py _ (by omega) l).symm
            exact prev _ (by omega)
        intro j l
        by_cases e : n≤j
        · exact (s _ (by omega) (by omega)).trans (t _ (by omega) (by omega)).symm
        rw [actual_law,actual_law,eq _ (by omega),eq _ (by omega),eq _ (by omega)]

/-- On the actual occurrences, the free inner sites are an exact
encoding of the preceding center block, whose earliest tick is black. -/
theorem coding {x y n : Nat} (a : Shortest x n) (b : Shortest y n) :
    Read x y (n-1) ↔ Word (x-n) (y-n) n := by
  constructor
  · intro h
    have e : Read x y (4*n-1) := by
      intro j l
      by_cases d : j<n-1
      · exact h j d
      exact (exact_shape.mp a _ (by omega) (by omega)).trans
        (exact_shape.mp b _ (by omega) (by omega)).symm
    exact (Stock.history (old a e) a e).2
  intro h j l
  exact inner a b h j (by omega)

/-- The terminal centers may all be the same. The eastern words
are distinguished using only sites +1 through +(n-1). -/
theorem ceiling_words {T h n L : Nat} (p : 0<h) (q : Regular h T)
    {f : Nat → Nat} (a : ∀ i, i<L → Shortest (f i) n)
    (v : ∀ i j, i<L → j<L → Read (f i) (f j) (n-1) → i=j) : L≤T+h := by
  let label := fun i => if f i-n<T then f i-n else T+(f i-n)%h
  apply Rule30LeftUnbounded.pigeonhole _ _ label
    (fun i _ => by have := Nat.mod_lt (f i-n) p;unfold label;split <;> omega)
  intro i j l r e
  apply v i j l r
  apply (coding (a i l) (a j r)).mpr
  intro u _
  unfold label at e
  split at e <;> split at e <;> try omega
  · rw [e]
  exact aligned q (by omega) (by omega) (Nat.add_left_cancel e) rfl u

theorem problem1_of_inner
    (a : ∀ L, ∃ (n : Nat) (f : Nat → Nat), (∀ i, i<L → Shortest (f i) n) ∧
      ∀ i j, i<L → j<L → Read (f i) (f j) (n-1) → i=j) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨n,f,u,v⟩ := a (T+h+1)
  have := ceiling_words p q u v
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Tight

namespace Ruliology.CellularAutomata.Rule30Orbit.Annulus
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow
set_option maxHeartbeats 2600000

/-- The data omit sites 0 through j, even on the eastern side. -/
def Rim (x y j r : Nat) := ∀ i : Nat, j<i → i≤r → actual x i=actual y i

theorem zero {x y r : Nat} : Rim x y 0 r ↔ Read x y r := by
  constructor
  · exact fun h j l => h _ (by omega) (by omega)
  intro h i l u
  have := h (i-1) (by omega)
  rwa [Nat.sub_add_cancel l] at this

/-- When the current rows match over the marker and down through site
j+2, their predecessors match from j+1 through the black anchor. -/
theorem back {x y j r k m : Nat} (z : j+1≤k) (p : Mark (x+1) k m)
    (u : k+3*m+3≤r) (e : Rim (x+1) (y+1) (j+1) r) : Rim x y j k := by
  have p' : Mark (y+1) k m := by
    refine ⟨(e _ (by omega) (by omega)).symm.trans p.1,fun i l => ?_,
      (e _ (by omega) (by omega)).symm.trans p.2.2⟩
    exact (e _ (by omega) (by omega)).symm.trans (p.2.1 i l)
  have a := Stock.black p
  have b := Stock.black p'
  have walk (d : Nat) : ∀ i, j<i → i+d=k → actual x i=actual y i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i l r
      by_cases endpt : i=k
      · rw [endpt,a,b]
      have h := e (i+1) (by omega) (by omega)
      rw [actual_law,actual_law,ih (d-1) (by omega) (i+1) (by omega) (by omega)] at h
      by_cases last : i+1=k
      · rw [last,b] at h
        exact (by decide : ∀ a b c d, rule a true b=rule c true d → a=c) _ _ _ _ h
      rw [ih (d-2) (by omega) (i+2) (by omega) (by omega)] at h
      exact (by decide : ∀ a b c d, rule a b c=rule d b c → a=d) _ _ _ _ h
  exact fun i l r => walk (k-i) i l (by omega)

/-- The same pair pays one marker per omitted site. After exactly
j steps the old strict east prefixes agree. This suffices to update
the omitted sites forward given their j center inputs. -/
theorem retreat {n j x y r : Nat} (pos : 0<n)
    (a : Ladder x r (n+j)) (e : Rim x y j r) :
    n+j≤x ∧ n+j≤y ∧
    Word (x-(n+j)) (y-(n+j)) n ∧
    (Word (x-j) (y-j) j → Read x y r) := by
  induction j generalizing x y r with
  | zero =>
    have v := zero.mp e
    have oldY := old a v
    obtain ⟨l,u⟩ := Stock.history oldY a v
    exact ⟨l,oldY,u,fun _ => v⟩
  | succ j ih =>
    obtain ⟨u,k,m,f,b,c⟩ := a
    change Ladder (x-1) k (n+j) at c
    have big := Tight.minimum c
    have q : j+2≤k := by omega
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero =>
        have h : actual 0 (k+2)=true :=
          (e (k+2) (by omega) (by omega)).symm.trans (b.2.1 0 (by omega))
        simp [actual,cell] at h
        omega
      | succ y =>
        obtain ⟨l,g,w,o⟩ := ih c (back (by omega) b f e)
        refine ⟨by omega,by omega,?_,?_⟩
        · rwa [show x+1-(n+(j+1))=x-(n+j) by omega,show y+1-(n+(j+1))=y-(n+j) by omega]
        intro d i v
        by_cases hi : j+1<i+1
        · exact e _ hi (by omega)
        rw [show x+1-(j+1)=x-j by omega,show y+1-(j+1)=y-j by omega] at d
        have read := o (fun s b => d s (by omega))
        have h := d j (by omega)
        rw [Nat.sub_add_cancel (by omega : j≤x),Nat.sub_add_cancel (by omega : j≤y)] at h
        have prev (v : Nat) (t : v≤k) : actual x v=actual y v := by
          cases v with
          | zero => exact h
          | succ v => exact read _ (by omega)
        rw [actual_law,actual_law,prev _ (by omega),prev _ (by omega),prev _ (by omega)]

/-- The first n old center readings are determined by the outer segment
alone. A period lets us restore all omitted eastern sites too. -/
theorem restore {T h j x y r : Nat} (p : 0<h) (ep : Regular h T)
    (a : Ladder x r (T+h+j)) (e : Rim x y j r) :
    Same (x-j) (y-j) ∧ Same x y ∧ Read x y r := by
  obtain ⟨l,u,g,w⟩ := retreat (by omega) a e
  have same : Same (x-j) (y-j) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨i,v,d⟩ := Rear.history p ep (by omega) (by omega) no
    have b := g (T+h-(i+1)) (by omega)
    rw [show x-(T+h+j)+(T+h-(i+1))=x-j-(i+1) by omega,
        show y-(T+h+j)+(T+h-(i+1))=y-j-(i+1) by omega] at b
    exact d b
  refine ⟨same,fun i => ?_,w (fun i _ => same i)⟩
  have b := same (j+i)
  rwa [←Nat.add_assoc,←Nat.add_assoc (y-j),
    Nat.sub_add_cancel (by omega : j≤x),Nat.sub_add_cancel (by omega : j≤y)] at b

/-- A fully spatial two-witness criterion. Either age may be larger.
No equality test at or near site zero and no opposite colors required. -/
theorem problem1_of_rims
    (f : ∀ n, 0<n → ∃ x y j r, Ladder x r (n+j) ∧ Rim x y j r ∧ ¬Read x y j) :
    Problem1 := by
  rintro ⟨T,h,p,ep⟩
  obtain ⟨x,y,j,r,a,e,d⟩ := f (T+h) (by omega)
  have m := Tight.minimum a
  exact d (fun i l => (restore p ep a e).2.2 i (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.Annulus

namespace Ruliology.CellularAutomata.Rule30Orbit.Annulus
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Black
set_option maxHeartbeats 2700000

def Locked (J B K x : Nat) :=
    ∀ y, Rim x y J (x-B) →
      Same (x-J) (y-J) ∧ Read x y (x-B) ∧ Same x y ∧
      (∀ d, d≤x+K → orbit x d=orbit y d) ∧ (y=x ∨ x+K<y)

/-- Arbitrarily many consecutive ages, simultaneously on a full
subprogression. Agreement is requested only from +J+1 to +(x-B). -/
theorem locks {T h : Nat} (p : 0<h) (ep : Regular h T)
    (J B K L r P : Nat) (z : 0<P) :
    ∃ a b : Nat, 0<b ∧ ∀ v i, i<L → Locked J B K (r+(a+v*b)*P+i) := by
  obtain ⟨a,b,s,g⟩ := parallel (T+h+J) B K L (fun i => r+i) (fun _ => P) (fun _ => z)
  refine ⟨a,b,s,fun v i l => ?_⟩
  rw [show r+(a+v*b)*P+i=r+i+(a+v*b)*P by omega]
  let x := r+i+(a+v*b)*P
  have f : Certificate (T+h+J) B K x := g v i l
  intro y e
  obtain ⟨d,u,w⟩ := restore p ep f.1 e
  have east (q : Int) (lo : 1≤q) (hi : q≤(x:Int)-B) : cell y q=cell x q := by
    have a := w (q.toNat-1) (by omega)
    unfold actual at a
    rw [show (↑(q.toNat-1+1:Nat):Int)=q by omega] at a
    exact a.symm
  have eq := (f.2.2 (cell y) east (x+K) (by omega)).mp
    (fun t _ => by rw [Erase.later];exact (u t).symm)
  refine ⟨d,w,u,fun j b => (eq (-(j:Int)) (by omega) (by omega)).symm,?_⟩
  by_cases a : y=x
  · exact Or.inl a
  apply Or.inr
  apply Nat.lt_of_not_ge
  intro m
  obtain ⟨q,l,b,t⟩ := Erase.novelty f.2 a m (fun t _ => (u t).symm)
  exact t (east q l b)

/-- The spatial observations at x and y can disagree on either side
of zero. A witness is a single chronological pair in the actual orbit. -/
def Rival (J B K x : Nat) :=
  ∃ y, Rim x y J (x-B) ∧ (¬Read x y J ∨ ∃ d, d≤x+K ∧ orbit x d≠orbit y d)

theorem excludes {J B K x : Nat} (z : Locked J B K x) (e : J≤x-B) :
    ¬Rival J B K x := by
  rintro ⟨y,w,u|⟨d,b,n⟩⟩
  · exact u (fun j l => (z y w).2.1 j (by omega))
  exact n ((z y w).2.2.2.1 d b)

/-- Fixed omissions, bounded search distance L within arbitrarily
long windows. Neither the onset nor a putative period is specified. -/
theorem problem1_of_blocks {J B K L : Nat}
    (w : ∀ N, ∃ A, ∀ j, j<N → ∃ i, i<L ∧ Rival J B K (A+j+i)) : Problem1 := by
  rintro ⟨T,h,p,e⟩
  obtain ⟨a,b,v,z⟩ := locks p e J B K L (J+B) 1 (by decide)
  obtain ⟨A,c⟩ := w (J+B+a+b+1)
  let j := A/b+1
  have q1 := Nat.mod_add_div A b
  have q2 := Nat.mod_lt A v
  rw [Nat.mul_comm b] at q1
  have eq : j*b=A/b*b+b := Nat.succ_mul _ _
  obtain ⟨i,l,u⟩ := c (J+B+a+j*b-A) (by omega)
  rw [show A+(J+B+a+j*b-A)+i=J+B+(a+j*b)*1+i by omega] at u
  exact excludes (z j i l) (by omega) u

/-- A test entirely on the strict east. At height n shared terminal
sites n through 4n-1 may have arbitrary free inner words. Different
inner words cannot share too many outer letters under a period. -/
theorem separated {T h x y n j : Nat} (p : 0<h) (e : Regular h T)
    (b : T+h+j=n) (a : Tight.Shortest x n)
    (v : Rim x y j (4*n-1)) : Read x y (4*n-1) := by
  subst n
  exact (restore p e a v).2.2

end Ruliology.CellularAutomata.Rule30Orbit.Annulus
