module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30PeriodicRightPreimage
public import Ruliology.CellularAutomata.Rule30TwoSidedInverse

/-!
# Rule 30 orbit comparisons — Bands

Force discrepancies along bands by bounding the cost of a repeated
finite patch. Give age and lag estimates for when a match must end.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Confinement
open Rule30Jen Rule30Diagonals Rule30LeftUnbounded
set_option maxHeartbeats 2000000

def Band (p m t r : Nat) := ∀ j, m≤j → j≤r → cell (t+p) ((j:Int)-t)=cell t ((j:Int)-t)

/-- A row is equal to its lagged copy throughout the west, except possibly
for a margin of m sites at its moving left edge. -/
def Hit (p m t : Nat) := ∀ j, m≤j → j≤t → cell (t+p) ((j:Int)-t)=cell t ((j:Int)-t)

def bit (t j i : Nat) := cell (t+i) ((j:Int)-t)
def sig (p t j : Nat) :=
  pairCode p (win (bit t j) p 0,win (bit t (j+1)) p 0)
def size (p : Nat) := 2^(2*p)

private theorem lt (p t j : Nat) : sig p t j < size p := pairCode_lt _ _

private theorem eq {p t u j k : Nat} :
    sig p t j=sig p u k ↔
      (∀ i, i<p → bit t j i=bit u k i) ∧ (∀ i, i<p → bit t (j+1) i=bit u (k+1) i) := by
  constructor
  · intro h
    have a := pairCode_inj (p:=(win (bit t j) p 0,win (bit t (j+1)) p 0))
      (p':=(win (bit u k) p 0,win (bit u (k+1)) p 0))
      (win_trunc _ _ _) (win_trunc _ _ _) (win_trunc _ _ _) (win_trunc _ _ _) h
    rw [Prod.mk.injEq] at a
    exact ⟨fun i b => by simpa [win,b] using congrFun a.1 i,
      fun i b => by simpa [win,b] using congrFun a.2 i⟩
  · rintro ⟨x,y⟩
    have aux {t u j k : Nat} (v : ∀ i, i<p → bit t j i=bit u k i) :
        win (bit t j) p 0=win (bit u k) p 0 := by
      funext i
      by_cases b : i<p
      · simp [win,b,v _ b]
      · simp [win,b]
    unfold sig;rw [aux x,aux y]

private theorem down {p t j : Nat} :
    bit t j p=bit t j 0 → ∀ i, i<p →
    bit t (j-1) i = xor (if i+1<p then bit t j (i+1) else bit t j 0)
                         (bit t j i || bit t (j+1) i) ∨ j=0 := by
  intro w i g
  by_cases z : j=0
  · exact .inr z
  left
  have h : (if i+1<p then bit t j (i+1) else bit t j 0)=bit t j (i+1) := by
    split
    · rfl
    · rw [show i+1=p by omega,w]
  rw [h]
  unfold bit
  rw [show ((↑(j-1):Int)-t)= (j:Int)-t-1 by omega,cell_left,
    show ((↑(j+1):Int)-t)= (j:Int)-t+1 by omega, Nat.add_assoc]

private theorem advance {p t j k m r : Nat} (z : Band p m t r) (a : m≤j) (b : j+1≤r)
    (c : m≤k) (d : k+1≤r) (h : sig p t (j+1)=sig p t (k+1)) :
    sig p t j=sig p t k := by
  obtain ⟨v,w⟩ := eq.mp h
  refine eq.mpr ⟨fun i l => ?_,v⟩
  have x := (down (t:=t) (j:=j+1) (z _ (by omega) b) i l).resolve_right (by omega)
  have y := (down (t:=t) (j:=k+1) (z _ (by omega) d) i l).resolve_right (by omega)
  simp only [Nat.add_sub_cancel] at x y
  rw [x,y,v i l,w i l]
  by_cases hh : i+1<p
  · rw [ite_eq_left hh,ite_eq_left hh,v _ hh]
  · rw [ite_eq_right hh,ite_eq_right hh,v _ (by omega)]

private theorem slide {p t m r : Nat} (x : Band p m t r) {k l : Nat} (a : m≤k) (b : k+l≤r)
    (e : sig p t k=sig p t (k+l)) :
    ∀ j, m≤j → j≤k → sig p t j=sig p t (j+l) := by
  intro j low high
  obtain ⟨n,rfl⟩ : ∃ n, k=j+n := ⟨k-j,by omega⟩
  induction n with
  | zero => exact e
  | succ n ih =>
    apply ih (by omega) (by omega) _ (by omega)
    apply advance x (by omega) (by omega) (by omega) (by omega)
    rwa [show j+n+l+1=j+(n+1)+l by omega]

private theorem localPeriod {p m t r : Nat} (age : m+size p≤r) (h : Band p m t r) :
    ∃ L, 0<L ∧ L≤size p ∧ ∀ j, m≤j → j+L+size p≤r → sig p t j=sig p t (j+L) := by
  let k := r-size p
  have coll : ∃ a b, a<b ∧ b≤size p ∧ sig p t (k+a)=sig p t (k+b) := by
    apply Classical.byContradiction
    intro no
    have bad := Rule30LeftUnbounded.pigeonhole (size p) (size p+1) (fun a => sig p t (k+a))
      (fun _ _ => lt _ _ _)
      (fun a b ha hb e => by
        rcases Nat.lt_trichotomy a b with v|v|v
        · exact False.elim (no ⟨a,b,v,by omega,e⟩)
        · exact v
        · exact False.elim (no ⟨b,a,v,by omega,e.symm⟩))
    omega
  obtain ⟨a,b,v,w,f⟩ := coll
  have z : k+a+(b-a)=k+b := by omega
  rw [←z] at f
  exact ⟨b-a,by omega,by omega,fun j l u => slide h (by unfold k;omega)
    (by unfold k;omega) f j l (by unfold k;omega)⟩

theorem segment {p m t r : Nat} (hp : 0<p) (age : m+2^(2*p)≤r) (h : Band p m t r) :
    ∃ L, 0<L ∧ L≤2^(2*p) ∧ ∀ j, m≤j → j+L+2^(2*p)≤r → D j t=D (j+L) t := by
  obtain ⟨L,b,c,v⟩ := localPeriod age h
  exact ⟨L,b,c,fun j x y => (eq.mp (v j x y)).1 0 hp⟩


theorem patch {p m t : Nat} (hp : 0<p) (age : m+2^(2*p)≤t) (h : Hit p m t) :
    ∃ L, 0<L ∧ L≤2^(2*p) ∧ ∀ j, m≤j → j+L+2^(2*p)≤t → D j t=D (j+L) t :=
  segment hp age h

end Ruliology.CellularAutomata.Rule30Orbit.Confinement

namespace Ruliology.CellularAutomata.Rule30Orbit.EscapePatch
open Rule30Jen Rule30Diagonals Rule30PeriodicRightPreimage
open Rule30Realization (evol seed evol_seed)
open Rule30PeriodicRightPreimage (run)
open Rule30AgeEightInverse Rule30TwoSidedInverse
set_option maxHeartbeats 3000000

def Patch (t L : Nat) (b c : Int) :=
  ∀ q : Int, b≤q → q≤c → cell t (q+L)=cell t q

theorem copies {t L : Nat} {b c : Int} (p : Patch t L b c) (k : Nat)
    {q : Int} (l : b≤q) (u : q+(↑(k*L):Int)≤c) :
    cell t (q+(↑(k*L):Int))=cell t q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc] at u ⊢
    exact (p _ (by omega) (by omega)).trans (ih (by omega))

private theorem finite_shift (y : Int → Bool) (q d : Int) (w : Nat) (s : Pair)
    (h : ∀ z, q<z → z≤q+w → y (z+d)=y z) :
    pull y (q+d) w s=pull y q w s := by
  induction w generalizing q with
  | zero => rfl
  | succ w ih =>
    simp only [pull]
    rw [show q+d+1=q+1+d by omega,h (q+1) (by omega) (by omega),
      ih (q+1) (fun z l u => h z (by omega) (by omega))]

private theorem upto (f : Pair → Pair) (a : Nat → Pair)
    (h : ∀ i, i<10 → f (a (i+1))=a i) (n k : Nat) (b : n+k≤10) :
    run f k (a (n+k))=a n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [run,show n+(k+1)=n+1+k by omega,ih (n+1) (by omega),h n (by omega)]

/-- A finite strip costs ten current periods per inverse step.
The left endpoint moves one cell west in physical coordinates. -/
theorem retreat {t L : Nat} {b c : Int} (pos : 0<L) (p : Patch (t+1) L b c) :
    Patch t (6*L) (b-1) (c-10*L) := by
  intro q l u
  let f := pull (evol (cell t) 1) q L
  let a := fun n : Nat => pairAt (cell t) (q+(↑(n*L):Int))
  have h (i : Nat) (hi : i<10) : f (a (i+1))=a i := by
    have k := Nat.mul_le_mul_right L hi
    rw [Nat.succ_mul] at k
    have z : ∀ x, q<x → x≤q+L →
        evol (cell t) 1 (x+(↑(i*L):Int))=evol (cell t) 1 x :=
      fun x el eu => copies p i (by omega) (by omega)
    unfold f a
    rw [←finite_shift (evol (cell t) 1) q (↑(i*L):Int) L _ z,
      Nat.succ_mul,Int.natCast_add,←Int.add_assoc]
    exact pull_actual _ _ _
  have k := upto f a h 0 10 (by decide)
  have z : run f 10 (a 10)=run f 4 (a 10) := by
    cases L with
    | zero => omega
    | succ L => exact plateau_of_collision _ (pull_collision _ _ L) _
  have e : a 6=a 0 := by
    have k' := upto f a h 6 4 (by decide)
    exact k'.symm.trans (z.symm.trans k)
  have g := congrArg Prod.fst e
  simpa only [a,pairAt,Nat.zero_mul,Int.natCast_zero,Int.add_zero] using g

private theorem above (L : Nat) (p : 0<L) (z : Nat) :
    ∃ k : Nat, z≤k*L ∧ k*L<z+L := by
  induction z with
  | zero => exact ⟨0,by simp,by simp [p]⟩
  | succ z ih =>
    obtain ⟨k,l,u⟩ := ih
    by_cases e : z=k*L
    · exact ⟨k+1,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩
    exact ⟨k,by omega,by omega⟩

private theorem marker {t : Nat} (old : 8≤t) :
    EdgeGood8 (band (cell t) (-(t:Int)) 8)=true := by
  have h := good8_of_age (x:=seed) (lo:=0) (by rfl)
    (fun p hp => by simp [seed]; omega) t old
  rw [show evol seed t=cell t from funext (evol_seed t),Int.zero_sub] at h
  exact h

private theorem parent {t : Nat} {q : Int}
    (m : EdgeGood8 (band (cell (t+1)) q 8)=true) :
    pairAt (cell t) (q-1)=(false,false) := by
  have r := prun_spec (cell (t+1)) (cell t) (fun _ => rfl) q 8 8 (by decide)
  rw [prun_reset8 _ m] at r
  unfold pairAt
  rw [show q-1+1=q by omega]
  rw [show q+((8:Nat):Int)-1-((8:Nat):Int)=q-1 by omega,
      show q+((8:Nat):Int)-((8:Nat):Int)=q by omega] at r
  exact r.symm

/-- Once the repeated word contains the age-eight edge reset, every
further backward step can keep the same period. -/
theorem preserve {t L : Nat} {b c : Int} (pos : 0<L) (old : 8≤t+1)
    (p : Patch (t+1) L b c) (left : b≤ -((t+1:Nat):Int))
    (wide : -((t+1:Nat):Int)+L+8≤c) :
    Patch t L (b-1) (c-L-8) := by
  intro q l u
  let f := -((t+1:Nat):Int)
  obtain ⟨k,r,v⟩ := above L pos (q+1-f).toNat
  let a := f+(↑(k*L):Int)
  have ar : q<a := by unfold a;omega
  have av : a+7≤c := by unfold a f at *;omega
  have al : f≤a := by unfold a;omega
  have z : EdgeGood8 (band (cell (t+1)) a 8)=true := by
    rw [band_congr (d:=cell (t+1)) (g:=f) 8]
    · exact marker old
    · intro j h
      rw [show a+j=f+j+(↑(k*L):Int) by unfold a;omega]
      exact copies p k (by unfold f at *;omega) (by unfold a at *;omega)
  have z' : EdgeGood8 (band (cell (t+1)) (a+L) 8)=true := by
    rw [band_congr (d:=cell (t+1)) (g:=a) 8]
    · exact z
    · intro j h
      rw [show a+L+j=a+j+L by omega]
      exact p _ (by unfold f at *;omega) (by omega)
  let w := (a-1-q).toNat
  have eq : q+w=a-1 := by unfold w; omega
  have skip := finite_shift (evol (cell t) 1) q (L:Int) w (false,false)
    (fun z x y => p z (by omega) (by omega))
  have e₁ := pull_actual (cell t) (q+L) w
  have e₂ := pull_actual (cell t) q w
  rw [show q+L+w=a+L-1 by omega,parent z'] at e₁
  rw [eq,parent z] at e₂
  exact congrArg Prod.fst (e₁.symm.trans (skip.trans e₂))

theorem blocked {L : Nat} (pos : 0<L) (k : Nat) {t : Nat} {b c : Int}
    (old : 8+k≤t) (width : (↑(L+8+k*(L+9)):Int)≤c+t)
    (left : b+t≤0) (reach : b+t+L≤2*k) (p : Patch t L b c) : False := by
  induction k generalizing t b c with
  | zero =>
    have e := p (-(t:Int)-L) (by omega) (by omega)
    rw [show -(t:Int)-L+L= -(t:Int) by omega,cell_left_edge,
      cell_eq_false_of_lt t _ (by omega)] at e
    contradiction
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.succ_mul] at width
      have x := preserve pos (by omega) p (by omega) (by omega)
      exact ih (by omega) (by omega) (by omega) (by omega) x

def reserve (k K : Nat) : Nat := k*(10*K+1)+K+8+K*(K+9)

theorem barrier (k K : Nat) {L t : Nat} {b c : Int} (pos : 0<L)
    (size : 6^k*L≤K) (old : 8+k+K≤t) (width : (↑(reserve k K):Int)≤c+t)
    (left : b+t≤2*k) (p : Patch t L b c) : False := by
  induction k generalizing t L b c with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at size
    have a := Nat.mul_le_mul_left K (Nat.add_le_add_right size 9)
    unfold reserve at width
    exact blocked pos K (by omega) (by omega) (by omega) (by omega) p
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      have le : L≤K := Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.pow_pos (by decide))) size
      have pn := retreat pos p
      rw [Nat.pow_succ,Nat.mul_assoc] at size
      apply ih (by omega) size (by omega) _ (by omega) pn
      unfold reserve at *
      rw [Nat.succ_mul] at width
      omega

def price (m L : Nat) := L+reserve m (6^m*L)
def cost (m L C : Nat) := C+price m L

theorem cost_mono {m L K C : Nat} (le : L≤K) : cost m L C ≤ cost m K C := by
  have r := Nat.mul_le_mul_left (6^m) le
  have g := Nat.mul_le_mul_left m (show 10*(6^m*L)+1≤10*(6^m*K)+1 by omega)
  have h := Nat.mul_le_mul r (Nat.add_le_add_right r 9)
  unfold cost price reserve;omega

theorem impossible {m L t C : Nat} (hl : 0<L) (age : cost m L C ≤ t)
    (per : ∀ j, m≤j → j+L+C≤t → D j t = D (j+L) t) : False := by
  have p : Patch t L ((m:Int)-t) (-((L+C:Nat):Int)) := by
    intro q b c
    have x := (per (q+t).toNat (by omega) (by omega)).symm
    unfold D at x
    rwa [show ((↑((q+t).toNat+L):Int)-t)=q+L by omega,
         show ((↑((q+t).toNat):Int)-t)=q by omega] at x
  have old : 8+m+6^m*L≤t := by
    have g : m≤m*(10*(6^m*L)+1) := Nat.le_mul_of_pos_right _ (by omega)
    unfold cost price reserve at age;omega
  exact barrier m (6^m*L) hl (Nat.le_refl _) old
    (by unfold cost price at age;omega) (by omega) p

end Ruliology.CellularAutomata.Rule30Orbit.EscapePatch

namespace Ruliology.CellularAutomata.Rule30Orbit.Margin
open Rule30Jen Rule30Diagonals Confinement
set_option maxHeartbeats 1600000

/-- For each lower depth m, a common upper depth after which the band
from m to that depth cannot repeat in place after lag p. -/
def Barrier (p : Nat) (f : Nat → Nat) :=
  ∀ m, m<f m ∧ ∀ t, f m≤t → ¬Band p m t (f m)

def diff (p t j : Nat) := cell (t+p) ((j:Int)-t) ≠ D j t

theorem find {p : Nat} {f : Nat → Nat} (s : Barrier p f) (m t : Nat) (b : f m≤t) :
    ∃ j, m≤j ∧ j≤f m ∧ diff p t j := by
  apply Classical.byContradiction
  intro no
  apply (s m).2 t b
  exact fun j l r => Classical.byContradiction (fun h => no ⟨j,l,r,h⟩)

def cut (f : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => f (cut f m n)+1

/-- Uniformly divergent Hamming distance in the physical west,
even if both a fixed edge band and a fixed central band are discarded. -/
theorem hamming {p : Nat} {f : Nat → Nat} (s : Barrier p f) (m z n t : Nat)
    (old : cut f m n+z≤t) :
    ∃ a : Nat → Nat, (∀ i, i<n → m≤a i ∧ a i+z<t ∧ diff p t (a i)) ∧
      ∀ i j, i<j → j<n → a i<a j := by
  have grow : ∀ i, cut f m i<cut f m (i+1) := by
    intro i
    rw [cut]
    have b := (s (cut f m i)).1
    omega
  have mono (i j : Nat) (h : i≤j) : cut f m i≤cut f m j := by
    induction j with
    | zero => rw [show i=0 by omega];exact Nat.le_refl _
    | succ j ih =>
      by_cases v : i≤j
      · exact Nat.le_trans (ih v) (Nat.le_of_lt (grow j))
      · rw [show i=j+1 by omega];exact Nat.le_refl _
  have get (i : Nat) : ∃ j, i<n →
      cut f m i≤j ∧ j<cut f m (i+1) ∧ diff p t j := by
    by_cases b : i<n
    · have k := mono (i+1) n b
      rw [cut] at k
      obtain ⟨j,l,h,e⟩ := find s (cut f m i) t (by omega)
      exact ⟨j,fun _ => ⟨l,by rw [cut];omega,e⟩⟩
    · exact ⟨0,fun a => False.elim (b a)⟩
  let a := fun i => Classical.choose (get i)
  have test (i : Nat) (b : i<n) : cut f m i≤a i ∧ a i<cut f m (i+1) ∧ diff p t (a i) :=
    Classical.choose_spec (get i) b
  refine ⟨a,?_,?_⟩
  · intro i h
    have x := mono 0 i (by omega)
    rw [cut] at x
    have y := mono (i+1) n h
    obtain ⟨l,r,e⟩ := test i h
    exact ⟨by omega,by omega,e⟩
  · intro i j b l
    exact Nat.lt_of_lt_of_le (test i (by omega)).2.1
      (Nat.le_trans (mono (i+1) j b) (test j l).1)

theorem hit {t p m : Nat} (old : m<t)
    (pair : ∀ i, i<t-m → cell (t+i+p) 0=cell (t+i) 0 ∧
      cell (t+i+p) (-1)=cell (t+i) (-1)) : Hit p m t := by
  have read (n : Nat) : ∀ i, n+i<t-m →
      cell (t+i+p) (-(n:Int))=cell (t+i) (-(n:Int)) ∧
      cell (t+i+p) (-(n:Int)-1)=cell (t+i) (-(n:Int)-1) := by
    induction n with
    | zero =>
      intro i b
      simpa using pair i (by omega)
    | succ n ih =>
      intro i b
      obtain ⟨x,y⟩ := ih i (by omega)
      have z := (ih (i+1) (by omega)).2
      rw [show t+(i+1)+p=t+i+p+1 by omega,show t+(i+1)=t+i+1 by omega] at z
      rw [show -((n+1:Nat):Int)= -(n:Int)-1 by omega]
      refine ⟨y,?_⟩
      rw [cell_left,cell_left (t+i),show -(n:Int)-1+1= -(n:Int) by omega,z,y,x]
  intro j a b
  by_cases e : j=t
  · subst j
    rw [Int.sub_self]
    exact (pair 0 (by omega)).1
  obtain ⟨n,en⟩ : ∃ n : Nat, (j:Int)-t= -(n:Int)-1 ∧ n<t-m := ⟨t-j-1,by omega,by omega⟩
  rw [en.1]
  exact (read n 0 (by omega)).2

theorem mismatch {p : Nat} {f : Nat → Nat} (s : Barrier p f) (m t : Nat) (b : f m≤t) :
    ∃ i, i<t-m ∧ (cell (t+i+p) 0≠cell (t+i) 0 ∨ cell (t+i+p) (-1)≠cell (t+i) (-1)) := by
  apply Classical.byContradiction
  intro no
  apply (s m).2 t b
  have x := (s m).1
  have k := hit (p:=p) (m:=m) (t:=t) (by omega) (fun i l => ⟨
    Classical.byContradiction (fun w => no ⟨i,l,.inl w⟩),
    Classical.byContradiction (fun w => no ⟨i,l,.inr w⟩)⟩)
  exact fun j h r => k j h (by omega)

theorem hidden {p : Nat} {f : Nat → Nat} (s : Barrier p f) (m t : Nat) (b : f m≤t)
    (per : ∀ u, t≤u → cell (u+p) 0=cell u 0) :
    ∃ u, t≤u ∧ u+m<2*t ∧ cell u 0=false ∧
      cell (u+p) (-1)≠cell u (-1) ∧ cell (u+p) 1≠cell u 1 := by
  obtain ⟨i,k,x⟩ := mismatch s m t b
  let u := t+i
  have c := per u (by unfold u;omega)
  have d := x.resolve_left (fun e => e c)
  refine ⟨u,by unfold u;omega,by unfold u;omega,?_⟩
  have e := per (u+1) (by unfold u;omega)
  rw [show u+1+p=u+p+1 by omega,cell,cell,c] at e
  exact (show ∀ a b c d e : Bool, a≠b → rule a c d=rule b c e →
    c=false ∧ a≠b ∧ d≠e by decide) _ _ _ _ _ d e

end Ruliology.CellularAutomata.Rule30Orbit.Margin

namespace Ruliology.CellularAutomata.Rule30Orbit.LogBand
open Rule30Jen Rule30Diagonals Margin Confinement EscapePatch
set_option maxHeartbeats 2600000

def limit (p m : Nat) := 2^(3*m+4*p+8)

private theorem bound {k m p : Nat} (k0 : k=(m+1)/2) :
    ∃ K, 6^k*2^(2*p) ≤ K ∧
       m+2^(2*p)≤limit p m ∧ 8+k+K≤limit p m ∧
       2*2^(2*p)+reserve k K≤limit p m := by
  let K := 2^(3*k+2*p)
  have a : 6^k*2^(2*p)≤K := by
    unfold K
    rw [Nat.pow_add,Nat.pow_mul 2 3 k]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 6 ≤ 2^3) k)
  have z : 0<K := Nat.two_pow_pos _
  have b : 2^(2*p)≤K := Nat.pow_le_pow_right (by decide) (by omega)
  have c : k≤K := by
    have := Nat.lt_pow_self (a:=2) (n:=3*k+2*p) (by decide)
    unfold K; omega
  have d : K≤K*K := Nat.le_mul_of_pos_left K z
  have e : 32*(K*K)≤limit p m := by
    unfold K limit
    rw [←Nat.pow_add,show 32=2^5 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u := Nat.mul_le_mul_right (10*K+1) c
  rw [Nat.mul_add K (10*K),Nat.mul_left_comm K 10,Nat.mul_one] at u
  refine ⟨K,a,by omega,by omega,?_⟩
  unfold reserve
  rw [Nat.mul_add K K 9,Nat.mul_comm K 9]
  omega

/-- Both p and m may vary with t. The time bound is exponential in
the sum, rather than a tower involving a spatial template period. -/
theorem barrier {p : Nat} (hp : 0<p) : Barrier p (limit p) := by
  intro m
  let k := (m+1)/2
  obtain ⟨K,w,v,u,s⟩ := bound (m:=m) (p:=p) (k:=k) rfl
  have n : 0<2^(2*p) := Nat.two_pow_pos _
  refine ⟨by omega,fun t age h => ?_⟩
  obtain ⟨L,a,b,r⟩ := segment hp v h
  have sz := Nat.le_trans (Nat.mul_le_mul_left (6^k) b) w
  have e : Patch t L ((m:Int)-t)
      ((↑(limit p m):Int)-t-(↑(2^(2*p):Nat):Int)-L) := by
    intro q l d
    have x := (r (q+t).toNat (by omega) (by omega)).symm
    unfold D at x
    rwa [show ((↑((q+t).toNat+L):Int)-t)=q+L by omega,
         show ((↑((q+t).toNat):Int)-t)=q by omega] at x
  apply EscapePatch.barrier k K a sz (by omega) _ (by unfold k;omega) e
  omega

theorem discrepancy {p m t : Nat} (hp : 0<p) (old : 2^(3*m+4*p+8)≤t) :
    ∃ j, m≤j ∧ j≤2^(3*m+4*p+8) ∧ cell (t+p) ((j:Int)-t) ≠ cell t ((j:Int)-t) :=
  Margin.find (barrier hp) m t old

theorem window {p m t : Nat} (hp : 0<p) (old : 2^(3*m+4*p+8)≤t) :
    ∃ i, i<t-m ∧ (cell (t+i+p) 0≠cell (t+i) 0 ∨ cell (t+i+p) (-1)≠cell (t+i) (-1)) :=
  Margin.mismatch (barrier hp) m t old

theorem hidden {p m t : Nat} (hp : 0<p) (old : 2^(3*m+4*p+8)≤t)
    (per : ∀ u, t≤u → cell (u+p) 0=cell u 0) :
    ∃ u, t≤u ∧ u+m<2*t ∧ cell u 0=false ∧
      cell (u+p) (-1)≠cell u (-1) ∧ cell (u+p) 1≠cell u 1 :=
  Margin.hidden (barrier hp) m t old per
end Ruliology.CellularAutomata.Rule30Orbit.LogBand

namespace Ruliology.CellularAutomata.Rule30Orbit.MovingBand
open Rule30Jen Rule30Diagonals Margin Confinement
set_option maxHeartbeats 1600000

def edge (p m : Nat) := m+size p+EscapePatch.price m (size p)

theorem barrier {p : Nat} (hp : 0<p) : Barrier p (edge p) := by
  intro m
  have z : 0<size p := Nat.pow_pos (by decide)
  constructor
  · unfold edge;omega
  intro t old h
  have u : m+size p≤edge p m := by unfold edge;omega
  obtain ⟨L,a,b,r⟩ := segment hp u h
  let C := t-edge p m+size p
  have limit : EscapePatch.cost m L C ≤t := by
    apply Nat.le_trans (EscapePatch.cost_mono (K:=size p) b)
    have v : edge p m=m+size p+EscapePatch.price m (size p) := rfl
    unfold EscapePatch.cost C
    omega
  apply EscapePatch.impossible a limit
  intro j l k
  exact r j l (by unfold C size at *;omega)

/-- A discrepancy is forced inside a band of fixed depth, for every
lag and every lower depth. Both observations use the same site. -/
theorem band {p m t : Nat} (hp : 0<p) (old : edge p m≤t) :
    ∃ j, m≤j ∧ j≤edge p m ∧ cell (t+p) ((j:Int)-t) ≠ cell t ((j:Int)-t) :=
  Margin.find (barrier hp) m t old

/-- For fixed lag the Hamming distance of the two western rows grows
without bound, even after discarding m edge and z central sites. -/
theorem many {p m z n t : Nat} (hp : 0<p) (old : cut (edge p) m n+z≤t) :
    ∃ a : Nat → Nat, (∀ i, i<n → m≤a i ∧ a i+z<t ∧
          cell (t+p) ((a i:Int)-t)≠cell t ((a i:Int)-t)) ∧
      ∀ i j, i<j → j<n → a i<a j :=
  Margin.hamming (barrier hp) m z n t old

/-- No center hypothesis in this two-column test. -/
theorem window {p m t : Nat} (hp : 0<p) (old : edge p m≤t) :
    ∃ i, i<t-m ∧ (cell (t+i+p) 0≠cell (t+i) 0 ∨ cell (t+i+p) (-1)≠cell (t+i) (-1)) :=
  Margin.mismatch (barrier hp) m t old

theorem hidden {p m t : Nat} (hp : 0<p) (old : edge p m≤t)
    (per : ∀ u, t≤u → cell (u+p) 0=cell u 0) :
    ∃ u, t≤u ∧ u+m<2*t ∧ cell u 0=false ∧
      cell (u+p) (-1)≠cell u (-1) ∧ cell (u+p) 1≠cell u 1 :=
  Margin.hidden (barrier hp) m t old per

end Ruliology.CellularAutomata.Rule30Orbit.MovingBand

namespace Ruliology.CellularAutomata.Rule30Orbit.AllAges
open Rule30Jen Rule30Diagonals EscapePatch
set_option maxHeartbeats 2000000

/-- A moving left band at any sufficiently late age separates that row
from every earlier one, at the same physical coordinates. -/
def reach (m : Nat) := m + price m 1
def endAt (m : Nat) := reach m + LogBand.limit (reach m) m

theorem nonzero {m y : Nat} (old : reach m≤y) :
    ∃ j, m≤j ∧ j≤reach m ∧ D j y=true := by
  apply Classical.byContradiction
  intro no
  have z (j : Nat) (l : m≤j) (u : j≤reach m) : D j y=false := by
    cases b : D j y
    · rfl
    exact False.elim (no ⟨j,l,u,b⟩)
  have age : cost m 1 (y-reach m)≤y := by unfold cost reach at *;omega
  apply impossible (by decide : 0<1) age
  intro j l b
  rw [z _ l (by omega),z _ (by omega) (by omega)]

theorem increasing (m : Nat) : m≤endAt m := by unfold endAt reach;omega

theorem separates {m x y : Nat} (old : endAt m≤y) (lt : x<y) :
    ∃ j, m≤j ∧ j≤endAt m ∧ cell x ((j:Int)-y)≠cell y ((j:Int)-y) := by
  by_cases far : reach m<y-x
  · obtain ⟨j,l,u,z⟩ := nonzero (m:=m) (y:=y) (by omega)
    refine ⟨j,l,by unfold endAt;omega,?_⟩
    unfold D at z
    rw [z,cell_eq_false_of_lt _ _ (by omega)]
    decide
  let p := y-x
  have a : p≤reach m := by unfold p;omega
  have b : LogBand.limit p m≤LogBand.limit (reach m) m :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have f : x+p=y := by unfold p;omega
  unfold endAt at old
  obtain ⟨j,l,u,e⟩ := LogBand.discrepancy (p:=p) (t:=x) (m:=m)
    (by omega) (by unfold LogBand.limit at *;omega)
  change j≤LogBand.limit p m at u
  refine ⟨j+p,by omega,by unfold endAt;omega,?_⟩
  rw [show ((↑(j+p):Int)-y)=(j:Int)-x by omega,←f]
  exact Ne.symm e

def stop (m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => endAt (stop m n)+1

theorem many (m n : Nat) {x y : Nat} (old : stop m n ≤ y) (lt : x<y) :
    ∃ a : Nat → Nat, (∀ i, i<n → m≤a i ∧ a i<stop m n ∧
      cell x ((a i:Int)-y)≠cell y ((a i:Int)-y)) ∧
      ∀ i j, i<j → j<n → a i<a j := by
  induction n with
  | zero => exact ⟨fun _ => 0,by intros;omega,by intros;omega⟩
  | succ n ih =>
    have l := increasing (stop m n)
    rw [stop] at old
    obtain ⟨a,v,u⟩ := ih (by omega)
    obtain ⟨j,f,g,e⟩ := separates (m:=stop m n) (by omega : endAt (stop m n)≤y) lt
    have b : m≤stop m n := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ k => obtain ⟨s,t,_⟩ := v 0 (by omega);omega
    let w := fun i => if i=n then j else a i
    refine ⟨w,?_,?_⟩
    · intro i k
      rw [stop]
      unfold w
      split
      · exact ⟨by omega,by omega,e⟩
      · obtain ⟨r,s,t⟩ := v i (by omega)
        exact ⟨r,by omega,t⟩
    · intro i k t q
      unfold w
      rw [ite_eq_right (by omega)]
      split
      · have s := (v i (by omega)).2.1;omega
      · exact u i k t (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.AllAges

namespace Ruliology.CellularAutomata.Rule30Orbit.LagGap
open Rule30Jen

def Event (p t : Nat) :=
  cell (t+p) 0≠cell t 0 ∨ cell (t+p) (-1)≠cell t (-1)

/-- A lag mismatch is unavoidable strictly inside every old enough
interval between a dyadic scale and its double, away from both ends. -/
theorem away {p n b : Nat} (hp : 0<p)
    (old : 2^(3*(3*b+2)+4*p+8)≤n) :
    ∃ u, n+b<u ∧ u+b<2*n ∧ Event p u := by
  obtain ⟨i,r,e⟩ := LogBand.window (m:=3*b+2) (t:=n+b+1) hp (by omega)
  exact ⟨n+b+1+i,by omega,by omega,e⟩

/-- This applies in particular to consecutive lag-p event ages x<y. -/
theorem deadline {p x y m : Nat} (hp : 0<p) (old : 2^(3*m+4*p+8)≤x+1)
    (silent : ∀ u, x<u → u<y → ¬Event p u) : y+m≤2*x+1 := by
  obtain ⟨i,r,e⟩ := LogBand.window (m:=m) (t:=x+1) hp old
  by_cases b : x+1+i<y
  · exact False.elim (silent (x+1+i) (by omega) b e)
  omega

theorem west_deadline {p x y m : Nat} (hp : 0<p) (old : 2^(3*m+4*p+8)≤x+1)
    (per : ∀ u, x<u → cell (u+p) 0=cell u 0)
    (silent : ∀ u, x<u → u<y → cell (u+p) (-1)=cell u (-1)) :
    y+m≤2*x+1 := by
  apply deadline hp old
  intro u a b
  exact fun h => h.elim (fun c => c (per _ a)) (fun d => d (silent _ a b))

end Ruliology.CellularAutomata.Rule30Orbit.LagGap
