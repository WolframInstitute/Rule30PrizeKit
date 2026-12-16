module

public import Ruliology.CellularAutomata.Rule30Orbit.Discrepancy
public import Ruliology.CellularAutomata.Rule30Orbit.Eastern
public import Ruliology.CellularAutomata.Rule30Orbit.Forecast
public import Ruliology.CellularAutomata.Rule30Window

/-!
# Rule 30 orbit comparisons — Extension

Count distinguishable western observations by their remaining center
futures. Bound any such family by onset plus period, and analyze when a
further split increases its size.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Grow
open Rule30Jen Rule30Prize WestTree Coupling
set_option maxHeartbeats 1800000

/-- Agreement on the first n readings only. -/
def Word (x y n : Nat) := ∀ j, j<n → center (x+j)=center (y+j)
def Distinct (f : Nat → Nat) (L : Nat) :=
  ∀ i j, i<j → j<L → ¬Same (f i) (f j)
def Common (f : Nat → Nat) (L n : Nat) :=
  ∀ i, i<L → Word (f i) (f 0) n

private theorem least {x y : Nat} (d : ¬Same x y) :
    ∃ t, Word x y t ∧ center (x+t)≠center (y+t) := by
  obtain ⟨t,g⟩ := Classical.not_forall.mp d
  clear d
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : Word x y t
    · exact ⟨t,h,g⟩
    obtain ⟨u,b⟩ := Classical.not_forall.mp h
    exact ih u (Classical.byContradiction fun z => b (fun w => False.elim (z w)))
      (fun a => b (fun _ => a))

private theorem expand {x y t : Nat} (w : Word x y t)
    (d : center (x+t)≠center (y+t)) (n : Nat) (l : n≤t) :
    ∃ g : Nat → Nat,
      (∀ i, i<n+1 → ∃ s, s≤t ∧ (g i=x+s ∨ g i=y+s)) ∧
      ∀ i j, i<j → j<n+1 → ¬Word (g i) (g j) n := by
  induction n with
  | zero => exact ⟨fun _ => x, fun i _ => ⟨0,by omega, .inl rfl⟩,by intros;omega⟩
  | succ n ih =>
    obtain ⟨g,r,u⟩ := ih (by omega)
    let a := x+(t-n)
    let b := y+(t-n)
    have eq : Word a b n := by
      intro j z
      unfold a b
      rw [Nat.add_assoc, Nat.add_assoc y]
      exact w _ (by omega)
    have ne : center (a+n)≠center (b+n) := by
      unfold a b
      rwa [show x+(t-n)+n=x+t by omega, show y+(t-n)+n=y+t by omega]
    have pick : ∃ c, (c=a ∨ c=b) ∧ ∀ i, i<n+1 → ¬Word (g i) c (n+1) := by
      by_cases hit : ∃ i, i<n+1 ∧ Word (g i) a (n+1)
      case neg => exact ⟨a,.inl rfl,fun i e h => hit ⟨i,e,h⟩⟩
      obtain ⟨i,hi,v⟩ := hit
      refine ⟨b,.inr rfl,fun j hj z => ?_⟩
      have close : Word (g i) (g j) n := fun k hk =>
        (v k (by omega)).trans ((eq k hk).trans (z k (by omega)).symm)
      rcases Nat.lt_trichotomy i j with p|p|p
      · exact u i j p hj close
      · subst j
        exact ne ((v n (by omega)).symm.trans (z n (by omega)))
      exact u j i p hi (fun k h => (close k h).symm)
    obtain ⟨c,p,a'⟩ := pick
    refine ⟨fun i => if i=n+1 then c else g i,fun i hi => ?_,fun i j ij hj => ?_⟩
    · dsimp only
      split
      · exact ⟨t-n,by omega,p⟩
      exact r _ (by omega)
    · dsimp only
      rw [ite_eq_right (by omega : i≠n+1)]
      split
      · exact a' _ (by omega)
      exact fun h => u i j ij (by omega) (fun k z => h _ (by omega))

/-- A common n-letter prefix of L≥2 different futures generates at
least L+n different futures. Each additional start is a forward shift
of just one of the first two starts, up to their first split. -/
theorem grow {f : Nat → Nat} {L n : Nat} (two : 2≤L)
    (a : Common f L n) (u : Distinct f L) :
    ∃ (t : Nat) (g : Nat → Nat), Word (f 0) (f 1) t ∧
      center (f 0+t) ≠ center (f 1+t) ∧
      (∀ i, i<L → g i=f i) ∧
      (∀ i, L≤i → i<L+n → ∃ s, s≤t ∧ (g i=f 0+s ∨ g i=f 1+s)) ∧
      Distinct g (L+n) := by
  obtain ⟨t,w,d⟩ := least (u 0 1 (by omega) (by omega))
  have nt : n≤t := Nat.le_of_not_gt (fun v => d ((a 1 (by omega)) t v).symm)
  obtain ⟨g,r,e⟩ := expand w d n nt
  have drop : ∃ z, ∀ i, i<n+1 → Word (g i) (f 0) n → i=z := by
    by_cases hit : ∃ i, i<n+1 ∧ Word (g i) (f 0) n
    case neg => exact ⟨0,fun i hi h => False.elim (hit ⟨i,hi,h⟩)⟩
    obtain ⟨i,hi,h⟩ := hit
    refine ⟨i,fun j hj b => ?_⟩
    rcases Nat.lt_trichotomy i j with p|p|p
    · exact False.elim (e i j p hj (fun k hk => (h k hk).trans (b k hk).symm))
    · exact p.symm
    exact False.elim (e j i p hi (fun k hk => (b k hk).trans (h k hk).symm))
  obtain ⟨z,v⟩ := drop
  let j := fun i : Nat => if i-L<z then i-L else i-L+1
  have small (i : Nat) (l : L≤i) (h : i<L+n) : j i<n+1 ∧ j i≠z := by
    unfold j;split <;> omega
  refine ⟨t,fun i => if i<L then f i else g (j i),w,d,
    fun i b => ite_eq_left b, fun i l h => ?_, fun i k b c => ?_⟩
  · dsimp only
    rw [ite_eq_right (by omega : ¬i<L)]
    exact r _ (small i l h).1
  · dsimp only
    split <;> split
    · exact u _ _ b (by omega)
    · have m := small k (by omega) c
      exact fun h => m.2 (v _ m.1 (fun q z => (h q).symm.trans ((a _ (by omega : i<L)) q z)))
    · omega
    have inc : j i<j k := by unfold j;split <;> split <;> omega
    exact fun h => e _ _ inc (small k (by omega) c).1 (fun q _ => h q)

theorem bound {f : Nat → Nat} {L n T h : Nat} (p : 0<h) (q : Regular h T)
    (two : 2≤L) (a : Common f L n) (u : Distinct f L) : L+n≤T+h := by
  obtain ⟨_,g,_,_,_,_,b⟩ := grow two a u
  let label := fun x : Nat => if x<T then x else T+x%h
  have inj (i j : Nat) (l : i<j) (v : j<L+n) (e : label (g i)=label (g j)) : False := by
    apply b i j l v
    unfold label at e
    split at e <;> split at e <;> try omega
    · rw [e];exact fun _ => rfl
    exact aligned q (by omega) (by omega) (Nat.add_left_cancel e) rfl
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => label (g i))
    (fun i _ => by have := Nat.mod_lt (g i) p; unfold label; split <;> omega)
  intro i j a b e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (inj i j l b e)
  · exact l
  exact False.elim (inj j i l a e.symm)

end Ruliology.CellularAutomata.Rule30Orbit.Grow

namespace Ruliology.CellularAutomata.Rule30Orbit.Stock
open Rule30Jen Rule30Prize EastCode WestTree Coupling Grow
set_option maxHeartbeats 2400000

/-- A zero, 3m+1 ones, and another zero on the strict eastern half.
The first zero sits at k+1. -/
def Mark (t k m : Nat) :=
  actual t (k+1)=false ∧
  (∀ j, j<3*m+1 → actual t (k+2+j)=true) ∧
  actual t (k+3*m+3)=false

private theorem ones {x k m : Nat}
    (u : ∀ j, j<3*m+1 → actual (x+1) (k+1+j)=true)
    (v : actual (x+1) (k+3*m+2)=false) :
    actual x k ≠ actual x (k+1) := by
  induction m generalizing k with
  | zero =>
    have d := u 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at v d
    rw [actual_law] at d
    rw [actual_law x (k+1)] at v
    exact (show ∀ a b c d : Bool, rule a b c=true → rule b c d=false → a≠b by decide)
      _ _ _ _ d v
  | succ m ih =>
    have e := ih (k:=k+3) (fun j h => by
      rw [show k+3+1+j=k+1+(3+j) by omega]
      exact u _ (by omega)) (by
        rw [show k+3+3*m+2=k+3*(m+1)+2 by omega]
        exact v)
    have a := u 0 (by omega)
    have b := u 1 (by omega)
    have c := u 2 (by omega)
    rw [Nat.add_zero,actual_law] at a
    rw [actual_law] at b
    rw [actual_law x (k+2)] at c
    exact (show ∀ a b c d e : Bool, rule a b c=true → rule b c d=true →
      rule c d e=true → d≠e → a≠b by decide) _ _ _ _ _ a b c e

theorem black {x k m : Nat} (u : Mark (x+1) k m) : actual x k=true := by
  obtain ⟨a,b,c⟩ := u
  have e := ones (x:=x) (k:=k+1) (m:=m) b (by
    rw [show k+1+3*m+2=k+3*m+3 by omega]; exact c)
  rw [actual_law] at a
  exact (show ∀ a b c : Bool, rule a b c=false → b≠c → a=true by decide) _ _ _ a e

abbrev Read (x y r : Nat) := Canonical.Agree actual actual x y r

/-- Marker at the right of a shared word permits one backward step,
including recovery of the center of the preceding rows. -/
theorem back {x y k m r : Nat} (u : Mark (x+1) k m) (len : k+3*m+3≤r)
    (v : Read (x+1) (y+1) r) :
    actual x k=true ∧ ∀ j, j≤k → actual x j=actual y j := by
  have t : Mark (y+1) k m := by
    obtain ⟨a,b,c⟩ := u
    refine ⟨(v k (by omega)).symm.trans a,fun j h => ?_,?_⟩
    · rw [show k+2+j=k+1+j+1 by omega,←v (k+1+j) (by omega),
        show k+1+j+1=k+2+j by omega]
      exact b _ h
    exact (v (k+3*m+2) (by omega)).symm.trans c
  exact ⟨black u,Canonical.backward actual_law actual_law (by omega : 0<x+1)
    (by omega : 0<y+1) (m:=k) (fun j h => v j (by omega)) (black u) (black t)⟩

/-- No period, second trajectory or west word enters the test on x. -/
def Ladder (x r : Nat) : Nat → Prop
  | 0 => True
  | n+1 => 0<x ∧ ∃ k m, k+3*m+3≤r ∧ Mark x k m ∧ Ladder (x-1) k n

theorem history {x y r n : Nat} (hy : n≤y) (a : Ladder x r n) (s : Read x y r) :
    n≤x ∧ Word (x-n) (y-n) n := by
  induction n generalizing x y r with
  | zero => exact ⟨by omega,by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨h,k,m,b,z,u⟩ := a
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        have q := (back z b s).2
        obtain ⟨g,w⟩ := ih (x:=x) (y:=y) (r:=k) (by omega) u (fun i l => q _ l)
        refine ⟨by omega,fun j hj => ?_⟩
        by_cases last : j=n
        · rw [last,show x+1-(n+1)+n=x by omega,show y+1-(n+1)+n=y by omega]
          exact q 0 (by omega)
        rw [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega]
        exact w j (by omega)

/-- Each pair is allowed its own width and ladder. -/
def Shared (f : Nat → Nat) (L n : Nat) :=
  ∀ i, i<L → n≤f i ∧ ∃ r, Ladder (f 0) r n ∧ Read (f 0) (f i) r

theorem move {f : Nat → Nat} {L n : Nat} (u : Distinct f L) (a : Shared f L n) :
    Common (fun i => f i-n) L n ∧ Distinct (fun i => f i-n) L := by
  constructor
  · intro i hi k hk
    obtain ⟨l,r,v,b⟩ := a i hi
    exact ((history l v b).2 k hk).symm
  intro i j l h g
  apply u i j l h
  intro t
  have m := (a i (by omega)).1
  have p := (a j h).1
  have e := g (n+t)
  dsimp only at e
  rwa [show f i-n+(n+t)=f i+t by omega, show f j-n+(n+t)=f j+t by omega] at e

theorem limit {L n T h : Nat} {f : Nat → Nat} (p : 0<h) (q : Regular h T)
    (two : 2≤L) (u : Distinct f L) (a : Shared f L n) : L+n≤T+h :=
  bound p q two (move u a).1 (move u a).2

/-- Only a pair, a matching eastern prefix and a different center
are needed at the terminal date. Width may depend on n. -/
theorem problem1_of_pairs
    (a : ∀ n, ∃ x y r, n≤y ∧ Ladder x r n ∧ Read x y r ∧ center x ≠ center y) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨x,y,r,v,b,s,d⟩ := a (T+h)
  have g := history v b s
  let f := fun i : Nat => if i=0 then x else y
  have u : Distinct f 2 := by
    intro i j ij hj e
    rw [show i=0 by omega,show j=1 by omega] at e
    exact d (e 0)
  have m : Shared f 2 (T+h) := by
    intro i hi
    by_cases z : i=0
    · subst i; exact ⟨g.1,r,b,fun _ _ => rfl⟩
    rw [show i=1 by omega]
    exact ⟨v,r,b,s⟩
  have := limit p q (by decide : 2≤2) u m
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Stock

namespace Ruliology.CellularAutomata.Rule30Orbit.ForkSuffix
open Rule30Jen Rule30Prize EastCode Coupling WestTree LocalEvent Grow Basin
set_option maxHeartbeats 2400000

/-- Compare only sites n+1,...,n+s. -/
def Outer (x y n s : Nat) :=
  ∀ i, n≤i → i<n+s → actual x (i+1)=actual y (i+1)
def Rec (x k : Nat) := Often (fun t => East x t k)
def Unpinned := ∀ x k, Rec x k → ∀ A, ∃ t u, A≤t ∧ A≤u ∧
  East x t k ∧ East x u k ∧ ¬ Same t u

private theorem past {x y n : Nat} (a : Outer x y n 2)
    (e : East (x+1) (y+1) (n+1)) : East x y n ∧ center x=center y := by
  have go (d : Nat) : ∀ i, i+d≤n+2 → i+d=n+2 → actual x i = actual y i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i _ eq
      by_cases m : n<i
      · have u := a (i-1) (by omega) (by omega)
        rwa [show i-1+1=i by omega] at u
      have b : actual (x+1) (i+1)=actual (y+1) (i+1) := e i (by omega)
      rw [actual_law,actual_law,ih (d-1) (by omega) (i+1) (by omega) (by omega),
        ih (d-2) (by omega) (i+2) (by omega) (by omega)] at b
      exact (show ∀ a b c d, rule a b c=rule d b c → a=d by decide) _ _ _ _ b
  exact ⟨fun j l => go (n+1-j) (j+1) (by omega) (by omega),
    go (n+2) 0 (by omega) (by omega)⟩

private theorem advance {x y n s : Nat} (a : Outer x y n (s+2)) :
    Outer (x+1) (y+1) (n+1) s := by
  intro i l u
  have e := a (i-1) (by omega) (by omega)
  rw [show i-1+1=i by omega] at e
  rw [actual_law,actual_law,e,a i (by omega) (by omega),a (i+1) (by omega) (by omega)]

theorem suffix {x y n s h : Nat} (a : Outer x y n (s+2*h)) :
    Outer (x+h) (y+h) (n+h) s := by
  induction h generalizing x y n with
  | zero => simpa using a
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega,←Nat.add_assoc] at a
    simpa only [show x+1+h=x+(h+1) by omega,show y+1+h=y+(h+1) by omega,
      show n+1+h=n+(h+1) by omega] using ih (advance a)

/-- With a fixed suffix of length 2h, the new prefix distinguishes
every pair of old prefix and center block. -/
theorem inject {x y n h : Nat} (a : Outer x y n (2*h))
    (e : East (x+h) (y+h) (n+h)) : East x y n ∧ Word x y h := by
  induction h generalizing x y n with
  | zero => exact ⟨e,by intro i l;omega⟩
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega] at a
    have d := ih (advance a) (by
      rwa [show x+1+h=x+(h+1) by omega,show y+1+h=y+(h+1) by omega,
        show n+1+h=n+(h+1) by omega])
    obtain ⟨w,z⟩ := past (fun j l u => a j l (by omega)) d.1
    refine ⟨w,fun i l => ?_⟩
    cases i with
    | zero => exact z
    | succ i =>
      rw [show x+(i+1)=x+1+i by omega,show y+(i+1)=y+1+i by omega]
      exact d.2 i (by omega)

private theorem forward {x y r h : Nat} (e : East x y (r+h)) (z : Word x y h) :
    East (x+h) (y+h) r := by
  induction h generalizing x y with
  | zero => exact e
  | succ h ih =>
    rw [show x+(h+1)=x+1+h by omega,show y+(h+1)=y+1+h by omega]
    apply ih
    · intro i l
      have u (j : Nat) (m : j≤r+h+1) : actual x j=actual y j := by
        cases j with
        | zero => exact z 0 (by omega)
        | succ j => exact e j (by omega)
      change actual (x+1) (i+1)=actual (y+1) (i+1)
      rw [actual_law,actual_law,u i (by omega),u (i+1) (by omega),u (i+2) (by omega)]
    intro i l
    rw [show x+1+i=x+(i+1) by omega,show y+1+i=y+(i+1) by omega]
    exact z _ (by omega)

private theorem focus {S : Nat → Prop} (o : Often S) (h : Nat) :
    ∃ t, S t ∧ Often (fun u => S u ∧ Word t u h) := by
  induction h generalizing S with
  | zero =>
    obtain ⟨t,_,s⟩ := o 0
    refine ⟨t,s,fun A => ?_⟩
    obtain ⟨u,m,v⟩ := o A
    exact ⟨u,m,v,by intro i l;omega⟩
  | succ h ih =>
    have p : ∃ b, Often (fun u => S u ∧ center (u+h)=b) := by
      by_cases a : Often (fun u => S u ∧ center (u+h)=true)
      · exact ⟨true,a⟩
      obtain ⟨A,z⟩ := Classical.not_forall.mp a
      refine ⟨false,fun B => ?_⟩
      obtain ⟨u,l,g⟩ := o (A+B)
      exact ⟨u,by omega,g,Bool.eq_false_iff.mpr (fun v => z ⟨u,by omega,g,v⟩)⟩
    obtain ⟨b,f⟩ := p
    obtain ⟨t,⟨s,c⟩,v⟩ := ih f
    refine ⟨t,s,fun A => ?_⟩
    obtain ⟨u,l,⟨a,z⟩,w⟩ := v A
    refine ⟨u,l,a,fun i m => ?_⟩
    by_cases e : i=h
    · subst i;exact c.trans z.symm
    exact w i (by omega)

private theorem per {T h x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T≤x) (r : T≤y) (c : Word x y h) : Same x y := by
  intro t
  have eq (a : Nat) (u : T≤a) : center (a+t)=center (a+t%h) :=
    aligned q (x:=a+t) (y:=a+t%h) (by omega) (by omega) (Nat.add_mod_mod a t h).symm rfl 0
  exact (eq x l).trans ((c _ (Nat.mod_lt t p)).trans (eq y r).symm)

private theorem fork {T h x r : Nat} (p : 0<h) (q : Regular h T)
    (f : Unpinned) (o : Rec x (r+h)) :
    ∃ g : Bool → Nat, (∀ b, East x (g b) (r+h) ∧ Rec (g b+h) r) ∧
      ∀ a b, Word (g a) (g b) h → a=b := by
  let S := fun t => East x t (r+h)
  obtain ⟨t,m,v⟩ := focus (S:=S) o h
  have more : Often (fun u => S u ∧ ¬Word t u h) := by
    intro A
    obtain ⟨a,b,l,z,ea,eb,no⟩ := f x _ o (A+T)
    by_cases e : Word t a h
    · exact ⟨b,by omega,eb,fun g => no (per p q (by omega) (by omega)
        (fun i m => (e i m).symm.trans (g i m)))⟩
    exact ⟨a,by omega,ea,e⟩
  obtain ⟨u,⟨a,b⟩,w⟩ := focus more h
  have go {t : Nat} (l : S t) (a : Often (fun y => S y ∧ Word t y h)) :
      Rec (t+h) r := by
    intro A
    obtain ⟨y,b,c,d⟩ := a A
    exact ⟨y+h,by omega,forward (fun j g => (l j g).symm.trans (c j g)) d⟩
  have ou : Rec (u+h) r := go a (fun A => by
    obtain ⟨y,l,⟨e,_⟩,g⟩ := w A
    exact ⟨y,l,e,g⟩)
  refine ⟨fun i => if i then u else t,?_,?_⟩
  · intro i;cases i
    · exact ⟨m,go m v⟩
    exact ⟨a,ou⟩
  intro i j e
  cases i <;> cases j <;> try rfl
  · exact False.elim (b e)
  exact False.elim (b (fun i l => (e i l).symm))

def Rich (x n s L : Nat) :=
  ∃ g : Nat → Nat, (∀ i, i<L → Rec (g i) (n+s) ∧ Outer (g i) x n s) ∧
    ∀ i j, i<L → j<L → East (g i) (g j) n → i=j

private theorem tree {T h : Nat} (p : 0<h) (q : Regular h T) (f : Unpinned)
    (d s x : Nat) (o : Rec x (d*h+s+d*h)) : Rich (x+d*h) (d*h) s (2^d) := by
  induction d generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.pow_zero] at o ⊢
    exact ⟨fun _ => x,fun _ _ => ⟨by simpa only [Nat.zero_add] using o,fun _ _ _ => rfl⟩,by intros;omega⟩
  | succ d ih =>
    rw [Nat.succ_mul] at o ⊢
    let n := d*h
    let r := n+h+s
    have z := ih (s+2*h) (by rw [show d*h+(s+2*h)+d*h=d*h+h+s+(d*h+h) by omega];exact o)
    obtain ⟨g,a,b⟩ := z
    have v (i : Nat) : ∃ u : Bool → Nat,
        i<2^d → (∀ j, East (g i) (u j) (r+h) ∧ Rec (u j+h) r) ∧
          ∀ j k, Word (u j) (u k) h → j=k := by
      by_cases e : i<2^d
      · have k : Rec (g i) (r+h) := by
          rw [show r+h=d*h+(s+2*h) by unfold r n;omega]
          exact (a i e).1
        obtain ⟨u,c⟩ := fork p q f k
        exact ⟨u,fun _ => c⟩
      exact ⟨fun _ => 0,fun l => False.elim (e l)⟩
    let u := fun i => Classical.choose (v i)
    have spec := fun i => Classical.choose_spec (v i)
    let bit := fun i : Nat => decide (i%2=1)
    let y := fun i : Nat => u (i/2) (bit i)
    have facts (i : Nat) (l : i<2^(d+1)) :
        East (g (i/2)) (y i) (r+h) ∧ Rec (y i+h) r ∧ Outer (y i) (x+n) n (s+2*h) := by
      rw [Nat.pow_succ] at l
      have e : i/2<2^d := by omega
      obtain ⟨m,c⟩ := (spec (i/2) e).1 (bit i)
      refine ⟨m,c,fun j k t => ?_⟩
      exact (m j (by unfold r;omega)).symm.trans ((a _ e).2 j k t)
    refine ⟨fun i => y i+h,fun i l => ?_,fun i j m l c => ?_⟩
    · obtain ⟨_,c,w⟩ := facts i l
      refine ⟨c,?_⟩
      rw [←Nat.add_assoc]
      exact suffix w
    obtain ⟨ei,_,wi⟩ := facts i m
    obtain ⟨ej,_,wj⟩ := facts j l
    obtain ⟨old,word⟩ := inject (n:=n) (x:=y i) (y:=y j) (h:=h)
      (fun t u v => (wi t u (by omega)).trans (wj t u (by omega)).symm) c
    rw [Nat.pow_succ] at m l
    have same : i/2=j/2 := b _ _ (by omega) (by omega) (fun k w =>
      (ei k (by unfold r;omega)).trans ((old k w).trans (ej k (by unfold r;omega)).symm))
    have last : bit i=bit j := by
      unfold y at word
      rw [←same] at word
      exact (spec (i/2) (by omega)).2 _ _ word
    unfold bit at last
    simp only [decide_eq_decide] at last
    omega

/-- Every recurring suffix at sites dh+1 through dh+s admits at
least 2^d recurrent left extensions of length dh, on the singleton.
No single switched driver is asserted to be the true center trace. -/
theorem growth {T h : Nat} (p : 0<h) (q : Regular h T) (f : Unpinned)
    (d s x : Nat) (o : Often (fun t => Outer t x (d*h) s)) :
    Rich x (d*h) s (2^d) := by
  have v : Often (fun t => Outer (t+d*h) x (d*h) s) := by
    intro A
    obtain ⟨t,l,e⟩ := o (A+d*h)
    exact ⟨t-d*h,by omega,by dsimp only; rwa [show t-d*h+d*h=t by omega]⟩
  obtain ⟨a,r,z⟩ := refine_box v (d*h+s+d*h)
  have c : Rec a (d*h+s+d*h) := by
    intro A
    obtain ⟨t,l,_,b,_⟩ := z A
    exact ⟨t,l,b⟩
  obtain ⟨g,w,m⟩ := tree p q f d s a c
  exact ⟨g,fun i h => ⟨(w i h).1,fun j b u => ((w i h).2 j b u).trans (r j b u)⟩,m⟩

/-- One recurrent suffix with too few recurrent extensions ensures
a fully pinned recurrent cylinder, using no western cells. -/
theorem pin_of_shortage {T h : Nat} (p : 0<h) (q : Regular h T)
    {d s x : Nat} (o : Often (fun t => Outer t x (d*h) s)) (short : ¬Rich x (d*h) s (2^d)) :
    ∃ v k A, Rec v k ∧ ∀ t u, A≤t → A≤u → East v t k → East v u k → Same t u := by
  apply Classical.byContradiction
  intro no
  apply short
  apply growth p q _ d s x o
  intro v k r A
  apply Classical.byContradiction
  intro absent
  exact no ⟨v,k,A,r,fun t u a b e g => Classical.byContradiction
    (fun z => absent ⟨t,u,a,b,e,g,z⟩)⟩

end Ruliology.CellularAutomata.Rule30Orbit.ForkSuffix

namespace Ruliology.CellularAutomata.Rule30Orbit.Graft
open Rule30Jen Rule30Prize EastCode Black WestTree Coupling Grow Stock Forecast
set_option maxHeartbeats 1800000

/-- Includes the center itself, indexed zero. -/
def West (x y d : Nat) := ∀ j, j<d → orbit x j = orbit y j
def Split (x y d : Nat) := West x y d ∧ ¬ West x y (d+1)

private theorem iff0 {x y k : Nat} (black : actual x k=true)
    (e : ∀ j, j≤k → actual x j=actual y j) :
    orbit (x+1) 0=orbit (y+1) 0 ↔ orbit x 1=orbit y 1 := by
  change rule (orbit x 1) (actual x 0) (actual x 1) =
      rule (orbit y 1) (actual y 0) (actual y 1) ↔ _
  rw [←e 0 (by omega)]
  by_cases z : k=0
  · subst k
    rw [black]
    exact (show ∀ a b c d : Bool, rule a true b=rule c true d ↔ a=c by decide) _ _ _ _
  rw [←e 1 (by omega)]
  exact (show ∀ a b c d : Bool, rule a c d=rule b c d ↔ a=b by decide) _ _ _ _

theorem extend {x y d k m r : Nat} (a : Mark (x+1) k m)
    (len : k+3*m+3≤r) (v : Read (x+1) (y+1) r) :
    West (x+1) (y+1) d ↔ West x y (d+1) := by
  obtain ⟨b,e⟩ := back a len v
  have one (j : Nat) (g : West x y (j+1)) :
      orbit (x+1) j=orbit (y+1) j ↔ orbit x (j+1)=orbit y (j+1) := by
    cases j with
    | zero => exact iff0 b e
    | succ j =>
      rw [Black.rule_law,Black.rule_law,g j (by omega),g (j+1) (by omega)]
      exact (show ∀ a b c d : Bool, rule a c d=rule b c d ↔ a=b by decide) _ _ _ _
  constructor
  · intro z j hj
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero =>
        change cell x 0=cell y 0
        exact e 0 (by omega)
      | succ j =>
        exact (one j (fun i hi => ih i hi (by omega))).mp (z j (by omega))
  intro z j hj
  exact (one j (fun i hi => z i (by omega))).mpr (z _ (by omega))

/-- An arbitrary ladder shifts every exact first split by its height.
No protection assumption on either age and no shift to another orbit. -/
theorem transfer {x y n r : Nat} (h : n≤y) (a : Ladder x r n) (s : Read x y r)
    (d : Nat) : West x y d ↔ West (x-n) (y-n) (d+n) := by
  induction n generalizing x y r d with
  | zero => simp
  | succ n ih =>
    obtain ⟨g,k,m,b,z,u⟩ := a
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        rw [extend z b s]
        have q := (back z b s).2
        rw [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega,
            show d+(n+1)=d+1+n by omega]
        exact ih (x:=x) (y:=y) (r:=k) (by omega) u (fun i l => q _ l) (d+1)

theorem depth {x y n r d : Nat} (h : n≤y) (a : Ladder x r n) (s : Read x y r) :
    Split x y d ↔ Split (x-n) (y-n) (d+n) := by
  unfold Split
  rw [transfer h a s,transfer h a s (d+1),show d+1+n=d+n+1 by omega]

theorem separate {L : Nat} {R : Nat → Bool} {f k d : Nat → Nat}
    (a : Family L R f k d) : Distinct f L := by
  intro i j l h v
  obtain ⟨w,_,p,q,z⟩ := a.2 i j l h
  obtain ⟨u,m⟩ := a.1 i (by omega)
  obtain ⟨t,r⟩ := a.1 j h
  exact z (shorter u m t r v w p q)

/-- The additive gain is available at arbitrary widths and horizons
in the terminal family. It needs a common backward ladder of height n.
All added witnesses are obtained by the explicit shifts in Grow.grow. -/
theorem capacity {L n T h : Nat} {R : Nat → Bool} {f k d : Nat → Nat}
    (p : 0<h) (q : Regular h T) (two : 2≤L)
    (a : Family L R f k d) (b : Shared f L n) : L+n≤T+h :=
  Stock.limit p q two (separate a) b

/-- Every family with shared strict east prefix 010 gets one more
distinguishable singleton future, without presupposing a period. -/
theorem plus_one {L : Nat} {R : Nat → Bool} {f k d : Nat → Nat}
    (two : 2≤L) (a : Family L R f k d) (old : ∀ i, i<L → 1≤f i)
    (size : ∀ i, i<L → 3≤k i)
    (m : R 1=false ∧ R 2=true ∧ R 3=false) :
    ∃ g : Nat → Nat, (∀ i, i<L → g i=f i-1) ∧ Distinct g (L+1) := by
  have east (i j : Nat) (hi : i<L) (hj : j<3) :
      actual (f i) (j+1)=R (j+1) :=
    (a.1 i hi).1 j (by have := size i hi;omega)
  have l : 0<L := by omega
  have b : Shared f L 1 := by
    intro i v
    refine ⟨old i v,3,⟨old 0 l,0,0,by decide,?_,trivial⟩,
      fun j h => (east 0 j l h).trans (east i j v h).symm⟩
    refine ⟨(east 0 0 l (by decide)).trans m.1,fun j h => ?_,
      (east 0 2 l (by decide)).trans m.2.2⟩
    rw [show j=0 by omega]
    exact (east 0 1 l (by decide)).trans m.2.1
  obtain ⟨p,q⟩ := move (separate a) b
  obtain ⟨_,g,_,_,z,_,u⟩ := grow two p q
  exact ⟨g,z,u⟩

end Ruliology.CellularAutomata.Rule30Orbit.Graft

namespace Ruliology.CellularAutomata.Rule30Orbit.Stop
open Rule30Jen Rule30Prize Rule30Window Rule30Realization Graft Stock Forecast Black Basin
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rowAt (x : Nat) (i : Int) :=
    if 0≤i+256 then (row 256 x).testBit (i+256).toNat else false
def flip (x : Nat) (k i : Int) := if k=i then !(rowAt x i) else rowAt x i

private theorem actual (x : Nat) (b : x≤256) : cell x=rowAt x := by
  funext i
  unfold rowAt
  split
  · rw [row_testBit _ x b,show (↑(i+256).toNat:Int)-↑(256:Nat)=i by omega]
  rw [cell_eq_false_of_lt _ _ (by omega)]

/-- These terminal ages from the finite family are protected,
agree strictly east through 0101, and split at western site four. -/
theorem before :
    Protect 67 4 4 ∧ Protect 227 4 4 ∧ Read 67 227 4 ∧ Mark 67 0 0 ∧
    cell 67 4=true ∧ Split 67 227 4 := by
  have h : ∀ i : Fin 5, rowAt 67 (-(i.val:Int))=rowAt 227 (-(i.val:Int)) ↔ i.val<4 := by
    decide +kernel
  refine ⟨plain 67 4,plain 227 4,?_,?_,?_,?_⟩
  · intro i hi
    have t : ∀ i : Fin 4, rowAt 67 (↑(i.val+1:Nat))=rowAt 227 (↑(i.val+1:Nat)) := by
      decide +kernel
    unfold EastCode.actual
    rw [actual 67 (by decide),actual 227 (by decide)]
    exact t ⟨i,hi⟩
  · unfold Mark EastCode.actual
    rw [actual 67 (by decide)]
    exact ⟨by decide +kernel,fun j l => by rw [show j=0 by omega];decide +kernel,by decide +kernel⟩
  · rw [actual 67 (by decide)]
    decide +kernel
  unfold Split West orbit
  rw [actual 67 (by decide),actual 227 (by decide)]
  exact ⟨fun j l => (h ⟨j,by omega⟩).mpr l,
    fun f => Nat.lt_irrefl 4 ((h ⟨4,by decide⟩).mp (f 4 (by omega)))⟩

/-- The first split retreats by one. Their eastern first sites
disagree. Real perturbations defeat every protection through five
using zero eastern sites, independently of the sufficient pointer. -/
theorem after :
    Split 66 226 5 ∧ cell 66 1≠cell 226 1 ∧
    ¬Protect 66 0 5 ∧ ¬Protect 226 0 5 := by
  obtain ⟨_,_,s,m,_,f⟩ := before
  have u : Ladder 67 4 1 := ⟨by decide,0,0,by decide,m,trivial⟩
  refine ⟨(depth (by decide : 1≤227) u s).mp f,?_,?_,?_⟩
  · rw [actual 66 (by decide),actual 226 (by decide)]
    decide +kernel
  · intro a
    have e := a (flip 66 1) (fun i l => by
      rw [actual 66 (by decide),flip,ite_eq_right (by omega : (1:Int)≠i)]) 3 (by decide)
    unfold center at e
    rw [actual (66+3) (by decide)] at e
    exact (show evol (flip 66 1) 3 0≠rowAt (66+3) 0 by decide +kernel) e
  intro a
  have e := a (flip 226 2) (fun i l => by
    rw [actual 226 (by decide),flip,ite_eq_right (by omega : (2:Int)≠i)]) 3 (by decide)
  unfold center at e
  rw [actual (226+3) (by decide)] at e
  exact (show evol (flip 226 2) 3 0≠rowAt (226+3) 0 by decide +kernel) e

/-- No common reference, even with different widths and horizons,
can accommodate these two predecessor ages together. -/
theorem incompatible {L : Nat} {R : Nat → Bool} {f k d : Nat → Nat}
    (a : Family L R f k d) {i j : Nat} (hi : i<L) (hj : j<L)
    (x : f i=66) (y : f j=226) : False := by
  obtain ⟨⟨p,_⟩,ne,b,c⟩ := after
  obtain ⟨e,u⟩ := a.1 i hi
  obtain ⟨g,v⟩ := a.1 j hj
  rw [x] at e u
  rw [y] at g v
  have both : ∃ t, t≤d i ∧ t≤d j ∧ orbit 66 t≠orbit 226 t := by
    rcases Nat.lt_trichotomy i j with l|l|l
    · obtain ⟨t,_,a,b,w⟩ := a.2 i j l hj
      rw [x,y] at w
      exact ⟨t,a,b,w⟩
    · subst j;omega
    obtain ⟨t,_,a,b,w⟩ := a.2 j i l hi
    rw [y,x] at w
    exact ⟨t,b,a,Ne.symm w⟩
  obtain ⟨t,l,h,w⟩ := both
  have lt : 5≤t := Nat.le_of_not_gt fun z => w (p t z)
  by_cases z : k i=0
  · rw [z] at u
    exact b (fun r eq t tl => u r eq t (by omega))
  by_cases z' : k j=0
  · rw [z'] at v
    exact c (fun r eq t tl => v r eq t (by omega))
  exact ne ((e 0 (by omega)).trans (g 0 (by omega)).symm)

end Ruliology.CellularAutomata.Rule30Orbit.Stop
