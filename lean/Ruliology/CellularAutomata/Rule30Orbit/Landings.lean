module

public import Ruliology.CellularAutomata.Rule30Orbit.Relay
public import Ruliology.CellularAutomata.Rule30Orbit.WestTree

/-!
# Rule 30 orbit comparisons — Landings

Charge each first disagreement to a center phase. Combine residue bounds
with recurrent 00 and 11 visits to obtain modular tests for nonperiodicity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Black
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity WestTree Depth
set_option maxHeartbeats 1800000

/-- Column 0 is the center, column k is site -k. -/
abbrev Half := Nat → Nat → Bool
def Law (x : Half) := ∀ t k, x (t+1) (k+1) = rule (x t (k+2)) (x t (k+1)) (x t k)
def splitAt (x : Half) (i j w : Nat) :=
  (∀ d<w, x i (d+1)=x j (d+1)) ∧ x i (w+1)≠x j (w+1)
def hit (x : Half) (i j w : Nat) :=
  splitAt x i j w ∧ (x (i+w) 0=true ∨ x (j+w) 0=true)
def injection (x : Half) (i : Nat) := x i 0 && x (i+1) 0
def Legal (x : Half) := ∀ t, x t 0=true → x (t+1) 0= !(x t 1)

theorem at_one {x : Half} (r : Law x) (l : Legal x) (t : Nat) :
    x (t+1) 1 = xor (xor (x t 2) (x t 1)) (injection x t) := by
  have u : ∀ a b c d : Bool, (c=true → d= !b) →
      rule a b c=xor (xor a b) (c && d) := by decide
  exact (r t 0).trans (u _ _ _ _ (l t))

theorem keep {x : Half} (r : Law x) (l : Legal x) {i j w : Nat}
    (drive : injection x i=injection x j)
    (f : splitAt x i j (w+1)) : splitAt x (i+1) (j+1) w := by
  have step (k : Nat) (le : k≤w) :
      x (i+1) (k+1)=x (j+1) (k+1) ↔ x i (k+2)=x j (k+2) := by
    have same := f.1 k (by omega)
    have cancel : ∀ a b c : Bool, xor a c=xor b c ↔ a=b := by decide
    cases k with
    | zero =>
      rw [at_one r l,at_one r l,drive,same,cancel,cancel]
    | succ m =>
      rw [r,r,same,f.1 m (by omega)]
      exact cancel _ _ _
  refine ⟨fun k hk => (step k (by omega)).mpr (f.1 (k+1) (by omega)),?_⟩
  exact fun e => f.2 ((step w (Nat.le_refl _)).mp e)

theorem split_zero {x : Half} {i j : Nat} :
    splitAt x i j 0 ↔ x i 1≠x j 1 := by simp [splitAt]

theorem change {x : Half} (r : Law x) (l : Legal x) {i j : Nat}
    (d : injection x i ≠ injection x j) :
    hit x i j 0 ∨ hit x i j 1 ∨ hit x (i+1) (j+1) 0 := by
  have case1 : ∀ a b c e : Bool, (a && b) ≠ (c && e) →
      (a=true ∨ c=true) ∧ (b=true ∨ e=true) := by decide
  obtain ⟨p,q⟩ := case1 _ _ _ _ d
  by_cases a : x i 1=x j 1
  · by_cases b : x i 2=x j 2
    · right;right
      refine ⟨split_zero.mpr ?_,q⟩
      rw [at_one r l,at_one r l,a,b]
      exact (show ∀ u v z : Bool, u≠v → xor z u≠xor z v by decide) _ _ _ d
    · right;left
      refine ⟨⟨fun m h => ?_,b⟩,q⟩
      have : m=0 := by omega
      subst m;exact a
  · exact Or.inl ⟨split_zero.mpr a,p⟩

/-- A black landing at any depth has a depth-0 or depth-1 witness
on the same lag inside the original observation window. -/
theorem short {x : Half} (r : Law x) (l : Legal x) {i j w : Nat}
    (s : hit x i j w) :
    ∃ k d, d≤1 ∧ k+d≤w ∧ hit x (i+k) (j+k) d := by
  induction w generalizing i j with
  | zero => exact ⟨0,0,by decide,by decide,s⟩
  | succ w ih =>
    by_cases eq : injection x i=injection x j
    · have h : hit x (i+1) (j+1) w := by
        refine ⟨keep r l eq s.1,?_⟩
        rw [show i+1+w=i+(w+1) by omega,show j+1+w=j+(w+1) by omega]
        exact s.2
      obtain ⟨k,d,e,le,v⟩ := ih h
      exact ⟨1+k,d,e,by omega,by simpa only [Nat.add_assoc] using v⟩
    · rcases change r l eq with h|h|h
      · exact ⟨0,0,by decide,by omega,h⟩
      · exact ⟨0,1,by decide,by omega,h⟩
      · exact ⟨1,0,by decide,by omega,h⟩

/-- The entire family of depth tests is equivalent to two local comparisons. -/
theorem iff_guard {x : Half} (r : Law x) (l : Legal x) (i j : Nat) :
    (∀ k w, ¬hit x (i+k) (j+k) w) ↔
    (∀ k, injection x (i+k)=injection x (j+k) ∧ ¬hit x (i+k) (j+k) 0) := by
  constructor
  · intro none k
    refine ⟨Classical.byContradiction (fun bad => ?_),none k 0⟩
    rcases change r l bad with h|h|h
    · exact none k 0 h
    · exact none k 1 h
    · exact none (k+1) 0 (by simpa only [Nat.add_assoc] using h)
  · intro ok k w
    induction w generalizing k with
    | zero => exact (ok k).2
    | succ w ih =>
      rintro ⟨f,p⟩
      have g := keep r l (ok k).1 f
      apply ih (k+1)
      refine ⟨by simpa only [Nat.add_assoc] using g,?_⟩
      rw [show i+(k+1)+w=i+k+(w+1) by omega,show j+(k+1)+w=j+k+(w+1) by omega]
      exact p


def allBlack (x : Half) (i : Nat) := x i 1=true ∧ x i 0=true
def allWhite (x : Half) (i : Nat) := x i 1=false ∧ x i 0=false
def Clash (x : Half) (i j : Nat) :=
    injection x i≠injection x j ∨
    (allBlack x i ∧ allWhite x j) ∨ (allBlack x j ∧ allWhite x i)

theorem local_iff {x : Half} (l : Legal x) (i j : Nat) :
    Clash x i j ↔ injection x i≠injection x j ∨ hit x i j 0 := by
  have tab : ∀ a b c d u v : Bool, (a=true → u= !b) → (c=true → v= !d) →
    (((a && u)≠(c && v) ∨ ((b=true ∧ a=true) ∧ d=false ∧ c=false) ∨
       ((d=true ∧ c=true) ∧ b=false ∧ a=false)) ↔
    ((a && u)≠(c && v) ∨ (b≠d ∧ (a=true ∨ c=true)))) := by decide
  unfold Clash allBlack allWhite hit injection
  rw [split_zero]
  exact tab _ _ _ _ _ _ (l i) (l j)

theorem local_test {x : Half} (r : Law x) (l : Legal x) (i j : Nat) :
    (∀ k w, ¬hit x (i+k) (j+k) w) ↔ ∀ k, ¬Clash x (i+k) (j+k) := by
  rw [iff_guard r l]
  simp only [local_iff l,not_or,Classical.not_not]

theorem small_window {x : Half} (r : Law x) (l : Legal x) {i j w : Nat}
    (s : hit x i j w) : ∃ k≤w, Clash x (i+k) (j+k) := by
  induction w generalizing i j with
  | zero => exact ⟨0,by decide,(local_iff l i j).mpr (.inr s)⟩
  | succ w ih =>
    by_cases eq : injection x i=injection x j
    · have h : hit x (i+1) (j+1) w := by
        refine ⟨keep r l eq s.1,?_⟩
        rw [show i+1+w=i+(w+1) by omega,show j+1+w=j+(w+1) by omega]
        exact s.2
      obtain ⟨k,hk,g⟩ := ih h
      exact ⟨1+k,by omega,by simpa only [Nat.add_assoc] using g⟩
    · exact ⟨0,by omega,(local_iff l i j).mpr (.inl eq)⟩

def orbit : Half := fun t k => cell t (-(k:Int))

theorem rule_law : Law orbit := by
  intro t k
  unfold orbit
  rw [cell,show -((k+1:Nat):Int)-1= -((k+2:Nat):Int) by omega,
    show -((k+1:Nat):Int)+1= -(k:Int) by omega]

theorem legal : Legal orbit := by
  intro t h
  change cell t 0=true at h
  change cell (t+1) 0= !(cell t (-1))
  rw [cell,h]
  change xor (cell t (-1)) true= _
  cases cell t (-1) <;> rfl

theorem low_iff (i j w : Nat) :
    low i w=low j w ↔ ∀ d<w, orbit i (d+1)=orbit j (d+1) := by
  unfold low
  constructor
  · intro e d lt
    have h := congrArg (fun n : Nat => n.testBit d) e
    simp only [Nat.testBit_mod_two_pow,lt,decide_true,Bool.true_and,testBit_leftInt] at h
    exact h
  · intro e
    apply Nat.eq_of_testBit_eq
    intro d
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases lt : d<w
    · rw [testBit_leftInt,testBit_leftInt]
      exact congrArg (fun b => decide (d<w) && b) (e d lt)
    · simp [lt]

theorem fork_iff (i j w : Nat) : Fork i j w ↔ splitAt orbit i j w := by
  rw [Fork,low_iff,Ne,low_iff]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun e => b (fun k h => ?_)⟩
    by_cases p : k=w
    · subst k;exact e
    · exact a k (by omega)
  · rintro ⟨a,b⟩
    exact ⟨a,fun e => b (e w (by omega))⟩

def Match (T P i j : Nat) := T≤i ∧ T≤j ∧ i%P=j%P
def Found (T P : Nat) := ∃ i j, Match T P i j ∧ Clash orbit i j

theorem shift {T P i j : Nat} (m : Match T P i j) (k : Nat) : Match T P (i+k) (j+k) := by
  obtain ⟨a,b,c⟩ := m
  refine ⟨by omega,by omega,?_⟩
  rw [←Nat.mod_add_mod,c,Nat.mod_add_mod]

theorem found_iff (T P : Nat) : Found T P ↔
    ∃ i j w, Match T P i j ∧ hit orbit i j w := by
  constructor
  · rintro ⟨i,j,m,c⟩
    rcases (local_iff legal i j).mp c with d|h
    · rcases change rule_law legal d with a|a|a
      · exact ⟨i,j,0,m,a⟩
      · exact ⟨i,j,1,m,a⟩
      · exact ⟨_,_,0,shift m 1,a⟩
    · exact ⟨i,j,0,m,h⟩
  · rintro ⟨i,j,w,m,h⟩
    obtain ⟨k,_,c⟩ := small_window rule_law legal h
    exact ⟨_,_,shift m k,c⟩

theorem shallow_iff (T P : Nat) : Found T P ↔
    ∃ i j w, Match T P i j ∧ w≤1 ∧ hit orbit i j w := by
  constructor
  · intro h
    obtain ⟨i,j,w,m,f⟩ := (found_iff T P).mp h
    obtain ⟨k,d,b,_,s⟩ := short rule_law legal f
    exact ⟨_,_,d,shift m k,b,s⟩
  · rintro ⟨i,j,w,m,_,h⟩
    exact (found_iff T P).mpr ⟨i,j,w,m,h⟩

def Test := ∀ P, 0<P → ∀ T, Found T P

theorem excludes {T P : Nat} (per : ∀ t, T≤t → center (t+P)=center t) :
    ¬ Found T P := by
  intro h
  obtain ⟨i,j,w,⟨a,b,c⟩,f,v⟩ := (found_iff T P).mp h
  have same := Arithmetic.same_mod per a b c
  have m := ((Depth.signal same).mp ((fork_iff i j w).mpr f)).2
  have u : center (i+w)=true := v.elim (fun x => x) (fun y => (same w).trans y)
  have r : center (j+w)=true := (same w).symm.trans u
  change cell _ 0=true at u r
  simp [orCol,u,r] at m

theorem problem1_of_test (h : Test) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  exact excludes per (h P hp T)

end Ruliology.CellularAutomata.Rule30Orbit.Black

namespace Ruliology.CellularAutomata.Rule30Orbit.Landing
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Depth Black
set_option maxHeartbeats 2200000

/-- If local tests fail everywhere after T, every late spatial split
lands in a phase containing no black at all after T. -/
theorem clear {T P i j w : Nat} (quiet : ¬Found T P)
    (m : Match T P i j) (f : Fork i j w)
    {t : Nat} (ht : T≤t) (eq : t%P=(i+w)%P) : center t=false := by
  have reset : ∀ a b, Match T P a b → ¬Clash orbit a b :=
    fun a b p e => quiet ⟨a,b,p,e⟩
  have reach : ∀ d i j, Match T P i j → splitAt orbit i j d →
      orbit (i+d) 1 ≠ orbit (j+d) 1 := by
    intro d
    induction d with
    | zero => exact fun _ _ _ s => split_zero.mp s
    | succ d ih =>
      intro u v mv g
      have same : injection orbit u=injection orbit v :=
        Classical.byContradiction (fun bad => reset u v mv (.inl bad))
      have h := ih (u+1) (v+1) (shift mv 1) (Black.keep rule_law legal same g)
      rw [show u+1+d=u+(d+1) by omega,show v+1+d=v+(d+1) by omega] at h
      exact h
  have ne := reach w i j m ((fork_iff ..).mp f)
  have mm := shift m w
  cases black : center t with
  | false => rfl
  | true =>
    have fixed (k : Nat) (a : T≤k) (b : t%P=k%P) : orbit t 1=orbit k 1 := by
      apply Classical.byContradiction
      intro h
      exact reset t k ⟨ht,a,b⟩ ((local_iff legal t k).mpr
        (.inr ⟨split_zero.mpr h,Or.inl black⟩))
    exact False.elim (ne ((fixed _ mm.1 eq).symm.trans
      (fixed _ mm.2.1 (eq.trans mm.2.2))))

def LandingAt (P s : Nat) := ∃ i j w, i<j ∧ i%P=j%P ∧ i+w=s ∧ hit orbit i j w

private theorem sym {i j w : Nat} (h : hit orbit i j w) : hit orbit j i w :=
  ⟨⟨fun k b => (h.1.1 k b).symm,Ne.symm h.1.2⟩,h.2.symm⟩

theorem found_landing {T P : Nat} (h : Found T P) : ∃ s, T≤s ∧ LandingAt P s := by
  obtain ⟨i,j,w,⟨a,b,e⟩,g⟩ := (found_iff T P).mp h
  rcases Nat.lt_trichotomy i j with u|u|u
  · exact ⟨i+w,by omega,i,j,w,u,e,rfl,g⟩
  · subst j;exact False.elim (g.1.2 rfl)
  · exact ⟨j+w,by omega,j,i,w,u,e.symm,rfl,sym g⟩

def Paid (T P i w : Nat) :=
  ∃ j, T≤j ∧ i%P=j%P ∧ Fork i j w ∧ ∃ t, T≤t ∧ t%P=(i+w)%P ∧ center t=true

theorem early {T P i w : Nat} (quiet : ¬Found T P) (p : Paid T P i w) : i<T := by
  obtain ⟨j,b,e,f,t,h,r,x⟩ := p
  apply Classical.byContradiction;intro a
  have y := clear quiet (i:=i) (j:=j) ⟨by omega,b,e⟩ f h r
  rw [x] at y;contradiction

private theorem earlier {T P i w d : Nat} (quiet : ¬Found T P)
    (p : Paid T P i w) (q : Paid T P i d) : d≤w := by
  obtain ⟨j,b,e,f,t,h,r,x⟩ := p
  obtain ⟨k,c,g,l,_⟩ := q
  apply Classical.byContradiction;intro u
  have z : Fork k j w := by
    unfold Fork
    rw [←truncate (show w≤d by omega) l.1,←truncate (show w+1≤d by omega) l.1]
    exact f
  have m : t%P=(k+w)%P := by rw [r,←Nat.mod_add_mod,g,Nat.mod_add_mod]
  have y := clear quiet ⟨c,b,g.symm.trans e⟩ z h m
  rw [x] at y;contradiction

/-- All multiples of P combined cost at most one depth per early starting age. -/
theorem unique {T P i w d : Nat} (quiet : ¬Found T P) (p : Paid T P i w)
    (q : Paid T P i d) : w=d := Nat.le_antisymm (earlier quiet q p) (earlier quiet p q)

theorem accounts {T P : Nat} (quiet : ¬Found T P) :
    ∃ f : Nat → Nat, ∀ i w, Paid T P i w → i<T ∧ w=f i := by
  classical
  let f := fun i => if h : ∃ w, Paid T P i w then Classical.choose h else 0
  refine ⟨f,fun i w p => ⟨early quiet p,?_⟩⟩
  have ex : ∃ w, Paid T P i w := ⟨w,p⟩
  simp only [f,dite_eq_left ex]
  exact unique quiet p (Classical.choose_spec ex)

theorem cash {P Q i j w t T : Nat} (div : P ∣ Q)
    (hj : T≤j) (e : i%Q=j%Q) (f : Fork i j w) (ht : T≤t)
    (r : t%P=(i+w)%P) (c : center t=true) : Paid T P i w := by
  have h : i%P=j%P := by
    rw [←Nat.mod_mod_of_dvd i div,e,Nat.mod_mod_of_dvd _ div]
  exact ⟨j,hj,h,f,t,ht,r,c⟩

theorem bound {T P : Nat} (quiet : ¬Found T P) :
    ∃ L : List Nat, L.length≤T ∧ ∀ s, 2*T≤s → LandingAt P s → s∈L := by
  obtain ⟨f,ok⟩ := accounts quiet
  refine ⟨(List.range T).map (fun i => i+f i),by simp,?_⟩
  rintro s late ⟨i,j,w,lt,e,rfl,h⟩
  have f' := (fork_iff i j w).mpr h.1
  have small : w<j := by
    apply Classical.byContradiction;intro u
    exact different lt (truncate (by omega) f'.1)
  have pay : Paid T P i w := by
    refine ⟨j,by omega,e,f',?_⟩
    rcases h.2 with a|a
    · exact ⟨i+w,by omega,rfl,a⟩
    · exact ⟨j+w,by omega,by rw [←Nat.mod_add_mod,←e,Nat.mod_add_mod],a⟩
  obtain ⟨a,b⟩ := ok i w pay
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr a,by rw [b]⟩

def Unbounded := ∀ P, 0<P → ∀ N, ∃ s, N≤s ∧ LandingAt P s

theorem exact_test : Unbounded ↔ Test := by
  constructor
  · intro hits P hp T
    apply Classical.byContradiction
    intro q
    obtain ⟨L,_,ok⟩ := bound q
    have top (l : List Nat) : ∃ m, ∀ s∈l, s<m := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons a l ih =>
        obtain ⟨m,g⟩ := ih
        refine ⟨m+a+1,fun s h => ?_⟩
        rcases List.mem_cons.mp h with rfl|mem
        · omega
        · have := g s mem;omega
    obtain ⟨m,b⟩ := top L
    obtain ⟨s,ge,e⟩ := hits P hp (2*T+m)
    have := b s (ok s (by omega) e)
    omega
  · exact fun test P hp T => found_landing (test P hp T)

theorem problem1_of_unbounded (h : Unbounded) : Rule30Prize.Problem1 :=
  problem1_of_test (exact_test.mp h)


/-- Long intervals from the earlier criterion force the simpler local test.
The multiple Q is chosen AFTER the target P and T. -/
theorem of_runs (test : Runs) : Test := by
  intro P hp T
  apply Classical.byContradiction;intro quiet
  obtain ⟨Q,s,dvd,room,existsW⟩ := test P hp ((T+1)*P)
  obtain ⟨f,ok⟩ := accounts quiet
  let B := (List.range T).map (fun i => (i+f i)%Q)
  have any : ∃ t, T≤t ∧ center t=true := by
    apply Classical.byContradiction
    intro h
    apply center_not_eventually_constant
    refine ⟨T,false,fun t ht => ?_⟩
    cases e : center t with
    | false => rfl
    | true => exact False.elim (h ⟨_,ht,e⟩)
  obtain ⟨t,ht,black⟩ := any
  let d := (P-s%P+t)%P
  have small : d<P := Nat.mod_lt _ hp
  have align : (s+d)%P=t%P := by
    have u := Nat.mod_lt s hp
    unfold d
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,←Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt u),Nat.add_mod_left]
  let a := fun k => s+d+k*P
  have all (k : Nat) (hk : k≤T) : a k∈B := by
    have m := Nat.mul_le_mul_right P hk
    have top : a k≤s+(T+1)*P := by dsimp [a];rw [Nat.add_mul,Nat.one_mul];omega
    obtain ⟨w,i,j,_,_,ei,ej,fork⟩ := existsW (a k) (by dsimp [a];omega) top
    have pos : 0<Q := by omega
    have eq : i%Q=j%Q := by
      have b := congrArg (fun x => (x+(Q-w%Q))%Q) (ei.trans ej.symm)
      have aux (x : Nat) : ((x+w)%Q+(Q-w%Q))%Q = x%Q := by
        have lt := Nat.mod_lt w pos
        rw [←Nat.add_mod_mod x w Q,Nat.mod_add_mod,Nat.add_assoc,
          Nat.add_sub_of_le (Nat.le_of_lt lt),Nat.add_mod_right]
      exact (aux _).symm.trans (b.trans (aux _))
    have ne : i≠j := by rintro rfl;exact fork.2 rfl
    have large : T<Q := by
      have l := Nat.mul_le_mul_left (T+1) hp
      rw [Nat.mul_one] at l;omega
    have late : T≤i ∨ T≤j := by
      apply Classical.byContradiction
      intro h
      rw [Nat.mod_eq_of_lt (by omega : i<Q),Nat.mod_eq_of_lt (by omega : j<Q)] at eq
      contradiction
    have r (u : Nat) (e : (u+w)%Q=a k) : t%P=(u+w)%P := by
      rw [←Nat.mod_mod_of_dvd (u+w) dvd,e]
      dsimp [a];rw [Nat.add_mul_mod_self_right,align]
    rcases late with hi|hj
    · have rev : Fork j i w := ⟨fork.1.symm,Ne.symm fork.2⟩
      obtain ⟨u,v⟩ := ok j w (cash dvd hi eq.symm rev ht (r j ej) black)
      exact List.mem_map.mpr ⟨j,List.mem_range.mpr u,by simpa only [v] using ej⟩
    · obtain ⟨u,v⟩ := ok i w (cash dvd hj eq fork ht (r i ei) black)
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr u,by simpa only [v] using ei⟩
  have nd : ((List.range (T+1)).map a).Nodup := by
    have inject : ∀ i j, a i=a j → i=j :=
      fun i j e => Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel e)
    apply List.pairwise_map.mpr
    exact (show (List.range (T+1)).Nodup from List.nodup_range).imp
      (fun h e => h (inject _ _ e))
  have h := nodup_length_le_cover (cov:=B) nd (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact all i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  simp only [B,List.length_map,List.length_range] at h
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Landing

namespace Ruliology.CellularAutomata.Rule30Orbit.Residues
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Black
set_option maxHeartbeats 1600000

def b := injection orbit
def Opposite := ∀ P, 0<P → ∀ T, ∃ i j, Match T P i j ∧
    allWhite orbit i ∧ allBlack orbit j

theorem same {u : Nat → Bool} {T P : Nat}
    (per : ∀ t, T≤t → u (t+P)=u t) {i j : Nat} (m : Match T P i j) :
    u i=u j := by
  have h1 := Nat.mod_add_div i P
  have h2 := Nat.mod_add_div j P
  rw [Nat.mul_comm P] at h1 h2
  have x := m.2.2
  have e : i+j/P*P=j+i/P*P := by omega
  rw [←periodic_mul per (j/P) i m.1,e,periodic_mul per _ j m.2.1]

/-- The two clauses may be separated globally, despite the quantifiers
on the period and the starting threshold. -/
theorem alternatives : Test ↔ ¬EventuallyPeriodic b ∨ Opposite := by
  constructor
  · intro test
    by_cases h : EventuallyPeriodic b
    · right
      obtain ⟨A,R,hr,per⟩ := h
      intro P hp T
      obtain ⟨i,j,⟨e,f,g⟩,c⟩ := test (P*R) (Nat.mul_pos hp hr) (T+A)
      have co (q : Nat) (d : q ∣ P*R) : i%q=j%q := by
        rw [←Nat.mod_mod_of_dvd i d,g,Nat.mod_mod_of_dvd _ d]
      have r := co R (Nat.dvd_mul_left R P)
      have p := co P (Nat.dvd_mul_right P R)
      rcases c with d|⟨x,y⟩|⟨x,y⟩
      · exact False.elim (d (same per ⟨by omega,by omega,r⟩))
      · exact ⟨j,i,⟨by omega,by omega,p.symm⟩,y,x⟩
      · exact ⟨i,j,⟨by omega,by omega,p⟩,y,x⟩
    · exact .inl h
  · rintro (e|f) P hp T
    · apply Classical.byContradiction
      intro none
      apply e
      refine ⟨T,P,hp,fun t ht => ?_⟩
      apply Classical.byContradiction
      exact fun ne => none ⟨t+P,t,⟨by omega,ht,Nat.add_mod_right _ _⟩,.inl ne⟩
    · obtain ⟨i,j,m,x,y⟩ := f P hp T
      exact ⟨i,j,m,.inr (.inr ⟨y,x⟩)⟩

theorem black_late (T : Nat) : ∃ t, T≤t ∧ allBlack orbit t := by
  apply Classical.byContradiction
  intro none
  have exists1 : ∃ t, T≤t ∧ center t=true := by
    apply Classical.byContradiction
    intro h
    apply center_not_eventually_constant
    refine ⟨T,false,fun t ht => ?_⟩
    cases e : center t with
    | false => rfl
    | true => exact False.elim (h ⟨_,ht,e⟩)
  obtain ⟨t,ht,x⟩ := exists1
  have all (k : Nat) : center (t+k)=true := by
    induction k with
    | zero => exact x
    | succ k ih =>
      have z : orbit (t+k) 1=false := by
        cases a : orbit (t+k) 1 with
        | false => rfl
        | true => exact False.elim (none ⟨t+k,by omega,a,ih⟩)
      exact (legal (t+k) ih).trans (by rw [z];rfl)
  exact center_not_eventually_constant ⟨t,true,fun i hi => by
    simpa only [show t+(i-t)=i by omega] using all (i-t)⟩

theorem head_aperiodic (e : EventuallyPeriodic b) :
    ¬EventuallyPeriodic (fun t => orbit t 1) := by
  obtain ⟨A,P,hp,per⟩ := e
  let M := A+1
  let q := fun t => b (M+t)
  have p : ∀ t, q (t+P)=q t := by
    intro t
    unfold q
    rw [←Nat.add_assoc,per _ (by dsimp [M];omega)]
  have no := drivenL_parity_not_eventually_periodic (singleton_leftInt_pos
    (t:=M) (by dsimp [M];omega)) hp q p
  have read (t : Nat) : drivenParity (leftInt M) q t = orbit (M+t) 1 := by
    unfold drivenParity
    change (drivenL (leftInt M) (fun u => center (M+u) && center (M+u+1)) t).testBit 0=_
    rw [←singleton_leftInt_eq_drivenL,testBit_leftInt]
    rfl
  rintro ⟨S,R,hr,h⟩
  apply no
  refine ⟨S,R,hr,fun t ht => ?_⟩
  rw [read,read,←Nat.add_assoc]
  exact h _ (by omega)

theorem white_late (e : EventuallyPeriodic b) (T : Nat) :
    ∃ t, T≤t ∧ allWhite orbit t := by
  apply Classical.byContradiction
  intro no
  have a := head_aperiodic e
  obtain ⟨A,P,hp,h⟩ := e
  have agree (t : Nat) (ht : T≤t) : orbit t 1= !(b t) := by
    unfold b injection
    cases y : orbit t 0 with
    | false =>
      cases x : orbit t 1 with
      | false => exact False.elim (no ⟨t,ht,x,y⟩)
      | true => rfl
    | true => rw [legal t y];simp
  apply a
  refine ⟨T+A,P,hp,fun t ht => ?_⟩
  change orbit (t+P) 1=orbit t 1
  rw [agree (t+P) (by omega),agree t (by omega),h t (by omega)]

theorem problem1_of_alternatives (h : ¬EventuallyPeriodic b ∨ Opposite) :
    Rule30Prize.Problem1 := problem1_of_test (alternatives.mpr h)

end Ruliology.CellularAutomata.Rule30Orbit.Residues

namespace Ruliology.CellularAutomata.Rule30Orbit.Factor
open Rule30Jen Rule30Prize Black Residues
set_option maxHeartbeats 1600000

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem positive (n : Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem divisible {p n : Nat} (hp : 0<p) (hn : p≤n) : p ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    by_cases h : p=n+1
    · subst p;exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Only one comparison per scale. The two ages can be in either order. -/
def Contacts := ∀ n, ∃ i j, Match n (fac n) i j ∧
    allWhite orbit i ∧ allBlack orbit j

theorem cofinal : Contacts ↔ Opposite := by
  constructor
  · intro hits p hp T
    obtain ⟨i,j,⟨a,b,e⟩,c⟩ := hits (T+p)
    have d : p ∣ fac (T+p) := divisible hp (by omega)
    refine ⟨i,j,⟨by omega,by omega,?_⟩,c⟩
    rw [←Nat.mod_mod_of_dvd i d,e,Nat.mod_mod_of_dvd _ d]
  · exact fun h n => h _ (positive n) n

/-- A direct black hit at depth zero. -/
theorem zero {i j : Nat} (x : allWhite orbit i) (y : allBlack orbit j) : hit orbit i j 0 := by
  refine ⟨split_zero.mpr ?_,Or.inr y.2⟩
  rw [x.1,y.1]
  decide

def pair (T P : Nat) (e : Nat × Nat) :=
  Match T P e.1 e.2 ∧ hit orbit e.1 e.2 0
def apart (e f : Nat × Nat) := max e.1 e.2 < min f.1 f.2

/-- For a fixed modulus, arbitrarily many disjoint actual pairs are
available from Contacts. The same residue can occur repeatedly. -/
theorem disjoint (h : Contacts) (P : Nat) (hp : 0<P) (n T : Nat) :
    ∃ L : List (Nat × Nat), L.length=n ∧ L.Pairwise apart ∧ ∀ e∈L, pair T P e := by
  induction n generalizing T with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨i,j,m,a,b⟩ := cofinal.mp h P hp T
    obtain ⟨L,len,ordered,good⟩ := ih (max i j+1)
    refine ⟨(i,j)::L,by simp [len],List.pairwise_cons.mpr ⟨?_,ordered⟩,?_⟩
    · intro e he
      obtain ⟨⟨u,v,_⟩,_⟩ := good e he
      change max i j < min e.1 e.2
      omega
    · intro e he
      rcases List.mem_cons.mp he with rfl|late
      · exact ⟨m,zero a b⟩
      · obtain ⟨⟨u,v,r⟩,s⟩ := good e late
        obtain ⟨x,y,_⟩ := m
        exact ⟨⟨by omega,by omega,r⟩,s⟩

theorem target : Test ↔ ¬EventuallyPeriodic b ∨ Contacts := by
  rw [alternatives,cofinal]

theorem problem1_of_match (h : EventuallyPeriodic b → Contacts) :
    Rule30Prize.Problem1 := by
  apply problem1_of_test
  apply target.mpr
  by_cases e : EventuallyPeriodic b
  · exact .inr (h e)
  · exact .inl e

end Ruliology.CellularAutomata.Rule30Orbit.Factor

namespace Ruliology.CellularAutomata.Rule30Orbit.Finite
open Rule30Jen Black Factor Coupled
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

-- The packed singleton identification is the earlier Seed.singleton proof.
private theorem singleton (t : Nat) : unpack (run 1 t) t = cell t := by
  have e : unpack (run 1 t) t = evolve (unpack 1 0) t := by simpa using run_sound 1 0 t
  rw [e]
  clear e
  induction t with
  | zero =>
    funext p
    by_cases z : p=0
    · subst p; rfl
    rw [evolve,cell,unpack]
    have one (k : Nat) : (1:Nat).testBit (k+1) = false := by
      rw [Nat.testBit_succ]; simp
    split
    · rename_i h
      rw [show ((0:Nat)+p : Int).toNat = (p.toNat-1)+1 by omega,one]
      simp [z]
    · simp [z]
  | succ t ih =>
    funext p
    rw [evolve,ih,cell]

def packed (i k : Nat) := unpack (run 1 i) i (-(k:Int))
theorem compute (i k : Nat) : orbit i k=packed i k := by rw [packed,singleton];rfl

theorem one_needed :
    hit orbit 0 6 1 ∧ ¬hit orbit 0 6 0 ∧ ¬hit orbit 1 7 0 := by
  have a : orbit 0 1=orbit 6 1 := by rw [compute,compute 6];decide +kernel
  have b : orbit 0 2≠orbit 6 2 := by rw [compute,compute 6];decide +kernel
  have c : orbit 1 0=true := by rw [compute];decide +kernel
  have d : orbit 1 1=orbit 7 1 := by rw [compute,compute 7];decide +kernel
  refine ⟨⟨⟨fun k h => ?_,b⟩,.inl c⟩,fun e => split_zero.mp e.1 a,fun e => split_zero.mp e.1 d⟩
  have : k=0 := by omega
  subst k;exact a

def start : Nat → Nat
  | 0 => 12
  | 1 => 12
  | 2 => 17
  | 3 => 18
  | 4 => 6
  | 5 => 12
  | 6 => 6
  | _ => 12

def Good (n : Nat) :=
  let i := start n
  let j := i+fac n
  n≤i ∧ packed i 1=false ∧ packed i 0=false ∧ packed j 1=true ∧ packed j 0=true

private theorem scan : ∀ n : Fin 8, Good n.val := by
  unfold Good
  decide +kernel

theorem small (n : Nat) (h : n≤7) :
    ∃ i j, Match n (fac n) i j ∧ allWhite orbit i ∧ allBlack orbit j ∧ hit orbit i j 0 := by
  have g := scan ⟨n,by omega⟩
  dsimp only [Good] at g
  let i := start n
  let j := i+fac n
  have a : allWhite orbit i := by rw [allWhite,compute,compute i 0];exact ⟨g.2.1,g.2.2.1⟩
  have b : allBlack orbit j := by rw [allBlack,compute,compute j 0];exact g.2.2.2
  have s : n≤i := g.1
  exact ⟨i,j,⟨s,by dsimp [j];omega,(Nat.add_mod_right _ _).symm⟩,a,b,Factor.zero a b⟩
end Ruliology.CellularAutomata.Rule30Orbit.Finite
