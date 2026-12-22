module

public import Ruliology.CellularAutomata.Rule30Orbit.Annulus

/-!
# Rule 30 orbit comparisons — Drift

Slide a comparison forward and account for the loss at its edges.
Exclude specified alignments and analyze the cost of an odd displacement.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Drift
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight WestTree Grow
set_option maxHeartbeats 2400000

/-- Coordinates following the right-moving front at unit speed. -/
def atLag (x s d : Nat) := actual (x+s) (s-d)

theorem recent {y n s : Nat} (a : Shortest (y+n) n) (l : s≤n) :
    Shortest (y+s) s := by
  induction n with
  | zero => cases (show s=0 by omega); trivial
  | succ n ih =>
    by_cases e : s=n+1
    · rwa [e]
    apply ih _ (by omega)
    have u : Band (y+n+1) (n+1) (n+1) := exact_shape.mp a
    exact exact_shape.mpr (fun i h b => Tight.retreat (by omega) u i (by omega) (by omega))

theorem face {y n s : Nat} (a : Shortest (y+n) n) (p : 0<s) (l : s≤n) :
    atLag y s 0 = alt s ∧ actual (y+s) (s+1)=alt (s+1) := by
  have f := exact_shape.mp (recent a l)
  exact ⟨f s (by omega) (by omega), f _ (by omega) (by omega)⟩

theorem lipstep {y n s : Nat} (a : Shortest (y+n) n) (p : 0<s) (l : s≤n) :
    atLag y (s+1) 1 = !atLag y s 1 := by
  have ⟨f,g⟩ := face a p l
  change actual (y+s) s = _ at f
  unfold atLag
  rw [show s+1-1=s-1+1 by omega,←Nat.add_assoc,actual_law,show s-1+1=s by omega,show s-1+2=s+1 by omega,f,g,Tight.next]
  exact (by decide : ∀ a b : Bool, rule a b (!b) = !a) _ _

theorem step (y : Nat) {d s : Nat} (e : 2≤d) (l : d≤s) :
    atLag y (s+1) d = rule (atLag y s d) (atLag y s (d-1)) (atLag y s (d-2)) := by
  unfold atLag
  rw [show s+1-d=s-d+1 by omega,←Nat.add_assoc,actual_law,
      show s-d+1=s-(d-1) by omega,show s-d+2=s-(d-2) by omega]

/-- A repeated terminal word at spacing D forces the same spacing at
every earlier point of the triangular region. Site zero is allowed. -/
theorem slide {y n D L : Nat} (a : Shortest (y+(n+D)) (n+D)) (p : D%2=0)
    (w : ∀ d, d≤L → atLag y n d = atLag y (n+D) d) :
    ∀ d s, d≤L → 0<d → d≤s → s≤n → atLag y s d = atLag y (s+D) d := by
  have go (b : Nat) : ∀ d s, d≤L → d≤s → 0<s → s+b=n →
      atLag y s d = atLag y (s+D) d := by
    induction b with
    | zero => intro d s z l h e;rw [show s=n by omega]; exact w d z
    | succ b ih =>
      intro d s z l h e
      induction d using Nat.strongRecOn with
      | ind d earlier =>
       have r := ih d (s+1) z (by omega) (by omega) (by omega)
       rw [show s+1+D=s+D+1 by omega] at r
       by_cases k : d=0
       · rw [k,(face a h (by omega)).1,(face a (s:=s+D) (by omega) (by omega)).1]
         unfold alt
         rw [show (s+D)%2=s%2 by omega]
       by_cases k1 : d=1
       · rw [k1,lipstep a h (by omega),lipstep a (s:=s+D) (by omega) (by omega)] at r
         rw [k1];simpa using r
       have t : 2≤d := by omega
       rw [step _ t l,step _ t (by omega : d≤s+D)] at r
       have v (i : Nat) (low : i<d) : atLag y s i = atLag y (s+D) i := by
         exact earlier i low (by omega) (by omega)
       rw [v (d-1) (by omega),v (d-2) (by omega)] at r
       exact (by decide : ∀ x y a b, rule x a b=rule y a b → x=y) _ _ _ _ r
  exact fun d s z h l u => go (n-s) d s z l (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Drift

namespace Ruliology.CellularAutomata.Rule30Orbit.LooseBands
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight
set_option maxHeartbeats 1800000

private theorem empty {t j : Nat} (l : t<j) : actual t j=false := by
  induction t generalizing j with
  | zero =>
    simp [actual,cell]
    omega
  | succ t ih =>
    cases j with
    | zero => omega
    | succ i => rw [actual_law,ih (by omega),ih (by omega),ih (by omega)];rfl

theorem age {t n : Nat} (a : Shortest t n) : 4*n≤t+2 := by
  by_cases g : 4*n≤t+2
  · exact g
  have z := exact_shape.mp a (4*n-2) (by omega) (by omega)
  rw [empty (by omega),show alt (4*n-2)=true from decide_eq_true (by omega)] at z
  contradiction

/-- The first site inside a shortest test reads one additional bit. -/
theorem lip {t j : Nat} (a : Shortest t (j+1)) :
    center (t-j)=true ↔ actual t j=alt j := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    cases t with
    | zero => have := age a;omega
    | succ t =>
      have p := retreat (by omega : j+1+1≤j+1+1) (exact_shape.mp a)
      have u : Shortest t (j+1) := exact_shape.mpr (fun i l b => p _ (by omega) (by omega))
      rw [show t+1-(j+1)=t-j by omega,ih u,actual_law,
        p (j+1) (by omega) (by omega),p (j+2) (by omega) (by omega),next,next,next]
      exact (show ∀ x y : Bool, x=y ↔ rule x (!y) (!(!y))=(!y) by decide) _ _

/-- No upper bound on j/m, and no observations in the gap. -/
theorem conflict {T h t m j : Nat} (ep : Regular h T) (l : T≤j)
    (p : 0<m) (b : m≤j) (d : h ∣ j-m)
    (a : Shortest t (j+1)) (w : Shortest t m) : actual t j=alt j := by
  have e := age a
  have z := (descent (by omega : m≤m) (exact_shape.mp w)).2 m p (by omega) (by omega)
  apply (lip a).mp
  obtain ⟨u,f⟩ := d
  rw [Nat.mul_comm] at f
  have q := periodic_mul ep u (t-j) (by omega)
  rw [←f,show t-j+(j-m)=t-m by omega] at q
  exact q.symm.trans z

theorem problem1_of_sparse
    (f : ∀ H : Nat, 0<H → ∃ t m j, 0<m ∧ m<j ∧ H ∣ j-m ∧
      Shortest t (j+1) ∧ Shortest t m ∧ actual t j≠alt j) : Problem1 := by
  rintro ⟨T,h,p,ep⟩
  have a := Nat.le_mul_of_pos_right (T+1) p
  obtain ⟨t,m,j,b,c,d,g,k,u⟩ := f ((T+1)*h) (by omega)
  have y := Nat.le_of_dvd (by omega : 0<j-m) d
  exact u (conflict ep (by omega) b (by omega) (Nat.dvd_trans (Nat.dvd_mul_left _ _) d) g k)

end Ruliology.CellularAutomata.Rule30Orbit.LooseBands

namespace Ruliology.CellularAutomata.Rule30Orbit.Drift
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight WestTree Grow
set_option maxHeartbeats 2400000

/-- A terminal segment alternating except for an arbitrary gap next
to the front. The input only concerns sites strictly east of the origin. -/
def Patch (x n g L : Nat) (v : Nat → Bool) :=
  L<n ∧ Shortest (x+n) n ∧
  (∀ d, d≤L → d<g → atLag x n d=v d) ∧
  (∀ d, g≤d → d≤L → atLag x n d=alt (n-d))

theorem revisit {x y n D L g : Nat} {v : Nat → Bool}
    (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (p : D%2=0) (e : Same x y) :
    ∀ d, d≤L → atLag y n d = atLag y (n+D) d := by
  have lo := a.1
  have code := inner a.2.1 (recent b.2.1 (Nat.le_add_right n D))
    (fun i _ => by rw [Nat.add_sub_cancel,Nat.add_sub_cancel];exact e i)
  intro d l
  have z := code (n-d-1) (by omega)
  rw [show n-d-1+1=n-d by omega] at z
  have prev : atLag x n d=atLag y n d := z
  rw [←prev]
  by_cases lt : d<g
  · rw [a.2.2.1 _ l lt,b.2.2.1 _ l lt]
  rw [a.2.2.2 _ (by omega) l,b.2.2.2 _ (by omega) l]
  unfold alt
  rw [show (n+D-d)%2=(n-d)%2 by omega]

theorem advance {y n L g : Nat} (l : L<n) (w : ∀ d, g≤d → d≤L → atLag y n d=alt (n-d))
    (i d : Nat) (a : g+2*i≤d) (b : d≤L) : atLag y (n+i) d=alt (n+i-d) := by
  induction i generalizing d with
  | zero => exact w d (by omega) b
  | succ i ih =>
    rw [←Nat.add_assoc,step _ (d:=d) (by omega) (by omega),
      ih d (by omega) b,ih (d-1) (by omega) (by omega),ih (d-2) (by omega) (by omega),
      show n+i-(d-1)=n+i-d+1 by omega,show n+i-(d-2)=n+i-d+1+1 by omega,
      show n+i+1-d=n+i-d+1 by omega,Tight.next (n+i-d+1), Tight.next]
    exact (by decide : ∀ u : Bool, rule u (!u) (!(!u))=(!u)) _

/-- No periodicity assumption. Matching initial center streams and two
nearby occurrences force a block of black at the later-height start. -/
theorem black_window {x y n D L g : Nat} {v : Nat → Bool}
    (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (p : D%2=0) (pos : 0<D) (e : Same x y) :
    ∀ d, g+2*D≤d → d≤L → center (y+d)=true := by
  have lo := a.1
  have r := revisit a b p e
  have w (d : Nat) (t : g≤d) (l : d≤L) : atLag y n d=alt (n-d) := by
    rw [r _ l,b.2.2.2 _ t l]
    unfold alt
    rw [show (n+D-d)%2=(n-d)%2 by omega]
  intro d lb ub
  have go (k : Nat) : ∀ s, d≤s → s≤n+D → s+k=n+D → (s-d)%2=0 → atLag y s d=true := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s j f z pa
      by_cases h : n≤s
      · have o := advance lo w (s-n) d (by omega) ub
        rw [Nat.add_sub_of_le h] at o
        exact o.trans (decide_eq_true pa)
      rw [slide b.2.1 p r _ _ ub (by omega) j (by omega)]
      exact ih (k-D) (by omega) _ (by omega) (by omega) (by omega) (by omega)
  have endpt := go (n+D-d) d (by omega) (by omega) (by omega) (by omega)
  unfold atLag at endpt
  rw [Nat.sub_self] at endpt
  exact endpt

end Ruliology.CellularAutomata.Rule30Orbit.Drift

namespace Ruliology.CellularAutomata.Rule30Orbit.Drift
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight WestTree Grow
set_option maxHeartbeats 2200000
-- Reuse the elementary all-black exclusion from Tight (private there).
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


/-- The height controls its own onset by finite support. -/
theorem late {x n g L : Nat} {v : Nat → Bool} (a : Patch x n g L v) : L≤x := by
  have := LooseBands.age a.2.1
  have := a.1
  omega

/-- Matched starts mean phases of x,y, not those of the terminal ages.
The gap can be arbitrarily long and its common contents arbitrary. -/
theorem exclusion {x y n D L g T h : Nat} {v : Nat → Bool}
    (p : 0<h) (q : Regular h T) (l : T≤L) (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (ep : D%2=0) (pos : 0<D) (align : x%h=y%h) :
    L+1 < g+2*D+h := by
  have lx := late a
  have ly := late b
  have r := black_window a b ep pos (aligned q (by omega) (by omega) align rfl)
  apply Nat.lt_of_not_ge
  intro f
  apply dark p q (by omega : T≤y+(g+2*D))
  intro i u
  rw [Nat.add_assoc]
  exact r _ (by omega) (by omega)

/-- Heights in the family must be distinct. Different starts are not
assumed. A common parity lets us compare the alternating backgrounds. -/
def Group (g L K : Nat) :=
  ∃ (x n : Nat → Nat) (v : Nat → Bool), (∀ i, i<K → Patch (x i) (n i) g L v) ∧
    ∀ i j, i<j → j<K → n i<n j ∧ n i%2=n j%2 ∧ g+2*(n j-n i)+K≤L+1

theorem capacity {T h g L K : Nat} (p : 0<h) (q : Regular h T)
    (l : T≤L) (f : Group g L K) : K≤h := by
  obtain ⟨x,n,v,w,b⟩ := f
  by_cases z : K≤h
  · exact z
  have inj (i j : Nat) (u : i<j) (t : j<K) (e : x i%h=x j%h) : False := by
    obtain ⟨l1,l2,l3⟩ := b i j u t
    have j' : Patch (x j) (n i+(n j-n i)) g L v := by rw [Nat.add_sub_of_le (by omega)]; exact w j t
    have := exclusion p q l (w i (by omega)) j' (by omega) (by omega) e
    omega
  apply Rule30LeftUnbounded.pigeonhole h K (fun i => x i%h) (fun i _ => Nat.mod_lt _ p)
  intro i j u t e
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (inj i j a t e)
  · exact a
  exact False.elim (inj j i a u e.symm)

theorem problem1_of_groups (f : ∀ K, ∃ g L, Group g L K) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨g,L,a⟩ := f (T+h+2)
  have l : T≤L := by
    obtain ⟨x,n,v,w,b⟩ := a
    have := b 0 1 (by omega) (by omega)
    omega
  have := capacity p q l a
  omega

/-- Two rows per modulus suffice, regardless of the size of the gap.
Taking the test at a multiple of h covers the unknown initial transient. -/
theorem problem1_of_aligned (f : ∀ H, 0<H → ∃ x y n D g L v, Patch x n g L v ∧
    Patch y (n+D) g L v ∧ 0<D ∧ D%2=0 ∧ x%H=y%H ∧ g+2*D+H≤L+1) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  have lh := Nat.le_mul_of_pos_right (T+1) p
  obtain ⟨x,y,n,D,g,L,v,a,b,z,r,s,t⟩ := f ((T+1)*h) (by omega)
  have eq : x%h=y%h := by
    have div := Nat.dvd_mul_left h (T+1)
    rw [←Nat.mod_mod_of_dvd x div,←Nat.mod_mod_of_dvd y div,s]
  have := exclusion p q (by omega) a b r z eq
  have := Nat.le_mul_of_pos_left h (by omega : 0<T+1)
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Drift

namespace Ruliology.CellularAutomata.Rule30Orbit.Drift
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight WestTree Grow
set_option maxHeartbeats 2400000

/-- In fixed spatial coordinates, the rightmost black of an alternating
interval is protected from every continuation on its right. The left
endpoint advances one site per step. -/
theorem protected_edge {y n L g : Nat} (l : L<n)
    (w : ∀ d, g≤d → d≤L → atLag y n d=alt (n-d))
    (i d : Nat) (a : g+i≤d) (b : d≤L) (par : g+i<d ∨ (n+i-d)%2=0) :
    atLag y (n+i) d=alt (n+i-d) := by
  induction i generalizing d with
  | zero => exact w d (by omega) b
  | succ i ih =>
    have old := ih d (by omega) b (.inl (by omega))
    have mid := ih (d-1) (by omega) (by omega) (by omega)
    unfold atLag at old mid ⊢
    rw [←Nat.add_assoc n i 1,←Nat.add_assoc y (n+i) 1,show n+i+1-d=n+i-d+1 by omega,
        actual_law,old,←show n+i-(d-1)=n+i-d+1 by omega,mid]
    by_cases c : (n+i-(d-1))%2=0
    · have z : alt (n+i-(d-1))=true := decide_eq_true c
      have f : alt (n+i-d)=false := decide_eq_false (by omega)
      rw [z,f];rfl
    have right := ih (d-2) (by omega) (by omega) (by omega)
    unfold atLag at right
    have z : alt (n+i-(d-1))=false := decide_eq_false c
    have f : alt (n+i-d)=true := decide_eq_true (by omega)
    have h : alt (n+i-(d-2))=true := decide_eq_true (by omega)
    rw [←show n+i-(d-2)=n+i-d+2 by omega,right,h,z,f];rfl

/-- A triangular return at stride D sends an alternating inner segment
to the center, losing at most D minus one sites. -/
theorem transport {y n D L g : Nat}
    (u : Shortest (y+(n+D)) (n+D)) (lo : L<n)
    (r : ∀ d, d≤L → atLag y n d = atLag y (n+D) d)
    (w : ∀ d, g≤d → d≤L → atLag y n d=alt (n-d))
    (p : D%2=0) (pos : 0<D) :
    ∀ d, g+D-1≤d → d≤L → center (y+d)=true := by
  intro d lb ub
  have go (k : Nat) : ∀ s, d≤s → s<n+D → s+k=n+D → (s-d)%2=0 → atLag y s d=true := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s j f z pa
      by_cases h : n≤s
      · have o := protected_edge lo w (s-n) d (by omega) ub (.inr (by omega))
        rw [Nat.add_sub_of_le h] at o
        exact o.trans (decide_eq_true pa)
      rw [slide u p r _ _ ub (by omega) j (by omega)]
      exact ih (k-D) (by omega) _ (by omega) (by omega) (by omega) (by omega)
  have endpt := go (n+D-d) d (by omega) (by omega) (by omega) (by omega)
  unfold atLag at endpt
  rw [Nat.sub_self] at endpt
  exact endpt

theorem sharp_window {x y n D L g : Nat} {v : Nat → Bool}
    (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (p : D%2=0) (pos : 0<D) (e : Same x y) :
    ∀ d, g+D-1≤d → d≤L → center (y+d)=true := by
  have lo := a.1
  have r := revisit a b p e
  refine transport b.2.1 lo r ?_ p pos
  intro d t l
  rw [r _ l,b.2.2.2 _ t l]
  unfold alt
  rw [show (n+D-d)%2=(n-d)%2 by omega]

theorem short_black {y L g D T h : Nat} (p : 0<h) (q : Regular h T) (ly : T≤y)
    (pd : 0<D) (r : ∀ d, g+D-1≤d → d≤L → center (y+d)=true) : L+2<g+D+h := by
  apply Nat.lt_of_not_ge
  intro f
  apply center_not_eventually_constant
  refine ⟨y+(g+D-1), true, ?_⟩
  intro t z
  let j := (t-(y+(g+D-1)))%h
  have pos : j<h := Nat.mod_lt _ p
  have e : t%h=(y+(g+D-1)+j)%h := by
    unfold j
    rw [Nat.add_mod_mod, Nat.add_sub_of_le z]
  have v := aligned q (by omega : T≤t) (by omega : T≤y+(g+D-1)+j) e rfl 0
  rw [Nat.add_assoc y] at v
  exact v.trans (r _ (by omega) (by omega))

theorem sharp_exclusion {x y n D L g T h : Nat} {v : Nat → Bool}
    (p : 0<h) (q : Regular h T) (ly : T≤y) (lx : T≤x)
    (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (ep : D%2=0) (pos : 0<D) (align : x%h=y%h) :
    L+2 < g+D+h := by
  exact short_black p q ly pos (sharp_window a b ep pos (aligned q lx ly align rfl))

theorem problem1_of_sharp_aligned
    (f : ∀ H, 0<H → ∃ x y n D g L v, Patch x n g L v ∧
    Patch y (n+D) g L v ∧ 0<D ∧ D%2=0 ∧ x%H=y%H ∧ g+D+H≤L+2) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  have lh := Nat.le_mul_of_pos_right (T+1) p
  obtain ⟨x,y,n,D,g,L,v,a,b,z,r,s,t⟩ := f ((T+1)*h) (by omega)
  have eq : x%h=y%h := by
    have div := Nat.dvd_mul_left h (T+1)
    rw [←Nat.mod_mod_of_dvd x div,←Nat.mod_mod_of_dvd y div,s]
  have := late a
  have := late b
  have reject := sharp_exclusion p q (by omega) (by omega) a b r z eq
  have := Nat.le_mul_of_pos_left h (by omega : 0<T+1)
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Drift

namespace Ruliology.CellularAutomata.Rule30Orbit.Drift
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight WestTree Grow
set_option maxHeartbeats 2500000

/-- If a Boolean sequence returns after an odd number of strides and
equality with its stride-shift is constant, it returns after one stride. -/
theorem odd_chain {n D E u : Nat} (A : Nat → Bool)
    (shape : D=(2*u+1)*E) (ret : A n=A (n+D))
    (step_eq : ∀ s, n≤s → s+E<n+D →
      (A (s+1)=A (s+1+E) ↔ A s=A (s+E))) :
    ∀ s, n≤s → s+E≤n+D → A s=A (s+E) := by
  have shape' : D=E+u*(E+E) := by
    rw [shape,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  have eq (s : Nat) (l : n≤s) (h : s+E≤n+D) :
      A s=A (s+E) ↔ A n=A (n+E) := by
    induction s with
    | zero => rw [show n=0 by omega]
    | succ s ih =>
      by_cases e : s+1=n
      · rw [e]
      exact (step_eq s (by omega) (by omega)).trans (ih (by omega) (by omega))
  intro s l h
  apply (eq s l h).mpr
  apply Classical.byContradiction
  intro ne
  have bad (t : Nat) (a : n≤t) (b : t+E≤n+D) : A t≠A (t+E) :=
    fun y => ne ((eq t a b).mp y)
  have stay (k : Nat) (p : k≤u) : A (n+E+k*(E+E))=A (n+E) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have b := Nat.mul_le_mul_right (E+E) p
      rw [Nat.succ_mul] at b ⊢
      rw [←Nat.add_assoc, ←Nat.add_assoc]
      have a := bad (n+E+k*(E+E)) (by omega) (by omega)
      have c := bad (n+E+k*(E+E)+E) (by omega) (by omega)
      exact (by decide : ∀ x y z : Bool, x≠y → y≠z → z=x) _ _ _ a c |>.trans (ih (by omega))
  rw [shape',←Nat.add_assoc] at ret
  exact ne (ret.trans (stay u (by omega)))

/-- The moving-frame transition is triangular with each bit acting by
identity or negation on itself. Strip *any* odd factor of a return
without requiring a return outside the displayed finite triangle. -/
theorem strip_odd {y n D E L u : Nat}
    (a : Shortest (y+(n+D)) (n+D)) (lo : L<n)
    (r : ∀ d, d≤L → atLag y n d=atLag y (n+D) d)
    (shape : D=(2*u+1)*E) (ep : E%2=0) :
    ∀ d, d≤L → ∀ s, n≤s → s+E≤n+D → atLag y s d=atLag y (s+E) d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro l
    by_cases zero : d=0
    · intro s h b
      rw [zero,(face a (by omega : 0<s) (by omega)).1,
        (face a (by omega : 0<s+E) b).1]
      unfold alt
      rw [show (s+E)%2=s%2 by omega]
    apply odd_chain (n:=n) (fun s => atLag y s d) shape (r d l)
    intro s b t
    rw [show s+1+E=s+E+1 by omega]
    by_cases one : d=1
    · rw [one,lipstep a (by omega : 0<s) (by omega),lipstep a (by omega : 0<s+E) (by omega)]
      simp
    have size : 2≤d := by omega
    rw [step y size (by omega : d≤s),step y size (by omega : d≤s+E)]
    rw [ih (d-1) (by omega) (by omega) s b (by omega),
        ih (d-2) (by omega) (by omega) s b (by omega)]
    exact (by decide : ∀ x z a b, rule x a b=rule z a b ↔ x=z) _ _ _ _

/-- When D is an odd multiple of the even stride E, a patch pair
with equal initial center histories loses only E−1 sites. -/
theorem odd_window {x y n D E L g u : Nat} {v : Nat → Bool}
    (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (shape : D=(2*u+1)*E) (ep : E%2=0) (pos : 0<E) (e : Same x y) :
    ∀ d, g+E-1≤d → d≤L → center (y+d)=true := by
  have dp : D%2=0 := by rw [shape,Nat.mul_mod,ep]; simp
  have le : E≤D := by rw [shape]; exact Nat.le_mul_of_pos_left _ (by omega)
  have r := revisit a b dp e
  have f := strip_odd b.2.1 a.1 r shape ep
  refine transport (recent b.2.1 (Nat.add_le_add_left le n)) a.1
    (fun d l => f d l n (by omega) (by omega)) ?_ ep pos
  intro d t l
  have lo := a.1
  rw [r _ l,b.2.2.2 _ t l]
  unfold alt
  rw [show (n+D-d)%2=(n-d)%2 by omega]

theorem odd_exclusion {x y n D E L g T h u : Nat} {v : Nat → Bool}
    (p : 0<h) (q : Regular h T) (ly : T≤y) (lx : T≤x)
    (a : Patch x n g L v) (b : Patch y (n+D) g L v)
    (shape : D=(2*u+1)*E) (ep : E%2=0) (pos : 0<E) (align : x%h=y%h) :
    L+2 < g+E+h := by
  exact short_black p q ly pos (odd_window a b shape ep pos (aligned q lx ly align rfl))

theorem problem1_of_odd_aligned
    (f : ∀ H, 0<H → ∃ x y n D E g L u v, Patch x n g L v ∧
    Patch y (n+D) g L v ∧ D=(2*u+1)*E ∧ 0<E ∧ E%2=0 ∧ x%H=y%H ∧ g+E+H≤L+2) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  have lh := Nat.le_mul_of_pos_right (T+1) p
  obtain ⟨x,y,n,D,E,g,L,u,v,a,b,c,z,r,s,t⟩ := f ((T+1)*h) (by omega)
  have eq : x%h=y%h := by
    have div := Nat.dvd_mul_left h (T+1)
    rw [←Nat.mod_mod_of_dvd x div,←Nat.mod_mod_of_dvd y div,s]
  have := late a
  have := late b
  have reject := odd_exclusion p q (by omega) (by omega) a b c r z eq
  have := Nat.le_mul_of_pos_left h (by omega : 0<T+1)
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Drift

namespace Ruliology.CellularAutomata.Rule30Orbit.Drift
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling Tight WestTree Grow
set_option maxHeartbeats 2500000

/-- On a return in two ticks, every lag except possibly the last is
forced. A first wrong lag would flip in phase with the previous lag and
so would toggle the next one exactly once over the two ticks. -/
theorem two_rigid {y n L : Nat}
    (a : Shortest (y+(n+2)) (n+2)) (lo : L<n)
    (r : ∀ d, d≤L → atLag y n d = atLag y (n+2) d) :
    ∀ d, d<L → atLag y n d=alt (n-d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro b
    by_cases z : d=0
    · rw [z,Nat.sub_zero]
      exact (face a (by omega : 0<n) (by omega)).1
    have prev := ih (d-1) (by omega) (by omega)
    have flips : atLag y (n+1) d= !atLag y n d := by
      by_cases e : d=1
      · rw [e]; exact lipstep a (by omega) (by omega)
      rw [step y (by omega : 2≤d) (by omega : d≤n),prev,ih (d-2) (by omega) (by omega),
          show n-(d-2)=n-(d-1)+1 by omega,Tight.next]
      exact (by decide : ∀ a b : Bool,rule a b (!b)=(!a)) _ _
    have before : atLag y (n+1) (d-1)= !atLag y n (d-1) := by
      by_cases e : d=1
      · rw [e,show 1-1=0 by omega,(face a (by omega : 0<n+1) (by omega)).1,
            (face a (by omega : 0<n) (by omega)).1,Tight.next]
      by_cases k : d=2
      · rw [k,show 2-1=1 by omega];exact lipstep a (by omega) (by omega)
      rw [step y (by omega : 2≤d-1) (by omega : d-1≤n),
          ih (d-1-1) (by omega) (by omega),ih (d-1-2) (by omega) (by omega),
          show n-(d-1-2)=n-(d-1-1)+1 by omega,Tight.next]
      exact (by decide : ∀ a b : Bool,rule a b (!b)=(!a)) _ _
    have eq := r (d+1) (by omega)
    rw [step y (by omega : 2≤d+1) (by omega : d+1≤n+1),
        step y (by omega : 2≤d+1) (by omega : d+1≤n),
        show d+1-1=d by omega,show d+1-2=d-1 by omega,flips,before] at eq
    have e := (by decide : ∀ z x y : Bool, z=rule (rule z x y) (!x) (!y) → x=(!y)) _ _ _ eq
    rw [e,prev,show n-(d-1)=n-d+1 by omega,Tight.next,Bool.not_not]

/-- Equal moving-frame words at heights differing by two modulo four.
There is no prescribed alternating part of the common word. -/
theorem two_band {x y n D L u : Nat}
    (a : Shortest (x+n) n) (b : Shortest (y+(n+D)) (n+D))
    (lo : L<n) (shape : D=4*u+2)
    (v : ∀ d, d≤L → atLag x n d=atLag y (n+D) d)
    (e : Same x y) : Band (x+n) (n-(L-1)) n := by
  have d2 : 2≤D := by omega
  have code := inner a (recent b (Nat.le_add_right n D))
    (fun i _ => by rw [Nat.add_sub_cancel,Nat.add_sub_cancel];exact e i)
  have eq (d : Nat) (l : d≤L) : atLag x n d=atLag y n d := by
    have z := code (n-d-1) (by omega)
    rw [show n-d-1+1=n-d by omega] at z
    exact z
  have r := strip_odd (E:=2) (u:=u) b lo
    (fun d l => (eq d l).symm.trans (v d l)) (by omega) (by decide)
  have k := two_rigid (recent b (Nat.add_le_add_left d2 n)) lo
    (fun d l => r d l n (by omega) (by omega))
  intro i h z
  by_cases w : n≤i
  · exact exact_shape.mp a i w z
  have bit := (eq (n-i) (by omega)).trans (k _ (by omega))
  unfold atLag at bit
  rw [show n-(n-i)=i by omega] at bit
  exact bit

/-- One pair per modulus. Both starts and terminal ages may differ.
Only two shortest tests and agreement on the indicated lags are needed. -/
theorem problem1_of_two_return
    (f : ∀ H : Nat, 0<H → ∃ x y n D u, Shortest (x+n) n ∧
      Shortest (y+(n+D)) (n+D) ∧ H+1<n ∧ D=4*u+2 ∧ x%H=y%H ∧
      ∀ d, d≤H+1 → atLag x n d=atLag y (n+D) d) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  let H := (T+h)*h
  have lh : T+h≤H := Nat.le_mul_of_pos_right (T+h) p
  obtain ⟨x,y,n,D,u,a,b,z,r,s,t⟩ := f H (by omega)
  have align : x%h=y%h := by
    have div : h ∣ H := Nat.dvd_mul_left h (T+h)
    rw [←Nat.mod_mod_of_dvd x div,←Nat.mod_mod_of_dvd y div,s]
  have lx := LooseBands.age a
  have ly := LooseBands.age b
  have q' := two_band a b z r t (aligned q (by omega) (by omega) align rfl)
  have := Tight.ceiling p q q'
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Drift
