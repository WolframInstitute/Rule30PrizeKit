module

public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Cones
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Rungs

Pack eastern data as digits and count possible addresses. Use phase
suffixes and marked rungs to refine the word bounds.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.RungCodec

/-- No complete reset marker lies in positions 0 through w-1. -/
def Free (w : Nat) (v : Nat → Bool) : Prop :=
  ∀ i m : Nat, i+3*m+3 ≤ w →
    ¬ (v i=false ∧ (∀ j : Nat, j<3*m+1 → v (i+1+j)=true) ∧ v (i+3*m+2)=false)

inductive State
  | start | z | a | b

def next : State → State
  | .start => .start
  | .z => .a
  | .a => .b
  | .b => .z

def canZero : State → Bool
  | .a => false
  | _ => true

def bad : State → Nat → Prop
  | .start, _ => False
  | .z, j => j%3=1
  | .a, j => j%3=0
  | .b, j => j%3=2

def Good (s : State) (w : Nat) (v : Nat → Bool) : Prop :=
  Free w v ∧ ∀ i, i<w → (∀ j, j<i → v j=true) → v i=false → ¬ bad s i

def drop (v : Nat → Bool) := fun i => v (i+1)

private theorem tail_free {w : Nat} {v : Nat → Bool} (h : Free (w+1) v) :
    Free w (drop v) := by
  intro i m l q
  apply h (i+1) m (by omega)
  refine ⟨q.1, fun j b => ?_, ?_⟩
  · rw [show i+1+1+j=i+1+j+1 by omega]
    exact q.2.1 j b
  · rw [show i+1+3*m+2=i+3*m+2+1 by omega]
    exact q.2.2

private theorem on_zero {s : State} {w : Nat} {v : Nat → Bool}
    (h : Good s (w+1) v) (e : v 0=false) :
    canZero s = true ∧ Good .z w (drop v) := by
  have q := h.2 0 (by omega) (fun j l => by omega) e
  refine ⟨by cases s <;> simp [canZero,bad] at *,tail_free h.1,?_⟩
  intro i l a b c
  change i%3=1 at c
  have p : i=3*(i/3)+1 := by omega
  apply h.1 0 (i/3) (by omega)
  refine ⟨e, fun j k => ?_, ?_⟩
  · rw [show 0+1+j=j+1 by omega]
    exact a j (by omega)
  · rw [show 0+3*(i/3)+2=i+1 by omega]
    exact b

private theorem on_one {s : State} {w : Nat} {v : Nat → Bool}
    (h : Good s (w+1) v) (e : v 0=true) : Good (next s) w (drop v) := by
  refine ⟨tail_free h.1,?_⟩
  intro i l a b c
  apply h.2 (i+1) (by omega) _ b
  · cases s <;> simp [next,bad] at * <;> omega
  · intro j k
    cases j with
    | zero => exact e
    | succ j => exact a j (by omega)

/-- Capacities for, respectively, no zero yet and 0,1,2 mod 3 trailing ones
after a zero. Updating the tuple keeps evaluation linear in the width. -/
def table : Nat → Nat × Nat × Nat × Nat
  | 0 => (1,1,1,1)
  | n+1 =>
    let (f,z,a,b) := table n
    (z+f,z+a,b,z+z)

def cap (w : Nat) (s : State) : Nat :=
  match s with
  | .start => (table w).1
  | .z => (table w).2.1
  | .a => (table w).2.2.1
  | .b => (table w).2.2.2

def offset (s : State) (w : Nat) := if canZero s then cap w .z else 0

private theorem cap_step (w : Nat) (s : State) :
    cap (w+1) s = offset s w + cap w (next s) := by
  cases s <;> simp [offset,cap,canZero,next,table]

def rank : Nat → State → (Nat → Bool) → Nat
  | 0, _, _ => 0
  | n+1, s, v => if v 0 then offset s n + rank n (next s) (drop v)
                 else rank n .z (drop v)

private theorem bound {w : Nat} {s : State} {v : Nat → Bool} (h : Good s w v) :
    rank w s v < cap w s := by
  induction w generalizing s v with
  | zero => cases s <;> exact Nat.zero_lt_succ 0
  | succ w ih =>
    rw [rank,cap_step]
    cases e : v 0 with
    | false =>
      obtain ⟨c,g⟩ := on_zero h e
      simp only [Bool.false_eq_true, ite_false,offset,c,ite_true]
      have := ih g
      omega
    | true =>
      simp only [ite_true]
      exact Nat.add_lt_add_left (ih (on_one h e)) _

private theorem unique {w : Nat} {s : State} {v u : Nat → Bool}
    (h : Good s w v) (h' : Good s w u) (e : rank w s v=rank w s u) :
    ∀ i, i<w → v i=u i := by
  induction w generalizing s v u with
  | zero => intro i l; omega
  | succ w ih =>
    rw [rank,rank] at e
    cases a : v 0 <;> cases b : u 0 <;> simp only [a,b,Bool.false_eq_true,ite_true,ite_false] at e
    · intro i l
      cases i with
      | zero => exact a.trans b.symm
      | succ i => exact ih (on_zero h a).2 (on_zero h' b).2 e i (by omega)
    · obtain ⟨c,g⟩ := on_zero h a
      have := bound g
      simp only [offset,c,ite_true] at e
      omega
    · obtain ⟨c,g⟩ := on_zero h' b
      have := bound g
      simp only [offset,c,ite_true] at e
      omega
    · intro i l
      cases i with
      | zero => exact a.trans b.symm
      | succ i => exact ih (on_one h a) (on_one h' b) (Nat.add_left_cancel e) i (by omega)

def cost (w : Nat) := cap w .start
def code (w : Nat) (v : Nat → Bool) := rank w .start v

theorem pos (w : Nat) : 0<cost w := by
  unfold cost
  induction w with
  | zero => decide
  | succ w ih =>
    rw [cap_step]
    change 0 < _ + cap w .start
    omega

theorem small {w : Nat} {v : Nat → Bool} (h : Free w v) : code w v < cost w :=
  bound (s:=.start) ⟨h,fun _ _ _ _ => id⟩

theorem inj {w : Nat} {v u : Nat → Bool}
    (h : Free w v) (h' : Free w u) (e : code w v=code w u) :
    ∀ i, i<w → v i=u i :=
  unique (s:=.start) ⟨h,fun _ _ _ _ => id⟩ ⟨h',fun _ _ _ _ => id⟩ e

private theorem identity (w : Nat) :
    (table w).2.1 + (table w).2.2.1 + (table w).2.2.2 = 2*(table w).1 + 1 := by
  induction w with
  | zero => decide
  | succ w ih =>
    simp only [table]
    generalize table w = t at *
    rcases t with ⟨f,z,a,b⟩
    simp only at *
    omega

theorem recurrence (w : Nat) : cost (w+3) = cost (w+2) + 2*cost w + 1 := by
  have := identity w
  simp only [cost,cap,table]
  generalize table w = t at *
  rcases t with ⟨f,z,a,b⟩
  simp only at *
  omega

private theorem strict_step (w : Nat) (a : cost w ≤ 2^w) (b : cost (w+2) ≤ 2^(w+2)) :
    cost (w+3) < 2^(w+3) := by
  have : 0 < 2^w := Nat.pow_pos (by decide)
  rw [recurrence]
  simp only [Nat.pow_succ] at b ⊢
  omega

theorem strict (w : Nat) : cost (w+3) < 2^(w+3) := by
  have h (n : Nat) : cost n ≤ 2^n ∧ cost (n+1) ≤ 2^(n+1) ∧ cost (n+2) ≤ 2^(n+2) := by
    induction n with
    | zero => decide
    | succ n ih => exact ⟨ih.2.1,ih.2.2,Nat.le_of_lt (strict_step n ih.1 ih.2.2)⟩
  exact strict_step w (h w).1 (h w).2.2

end Ruliology.CellularAutomata.Rule30Orbit.RungCodec

namespace Ruliology.CellularAutomata.Rule30Orbit.RungAddress
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow Annulus
set_option maxHeartbeats 2400000

/-- Every ladder is recognized by the outer segment alone. Within one
such segment, omitting j interior cells is exactly equivalent to
dropping j final ticks of agreement in the past center word. -/
theorem address {x y r m : Nat} (a : Ladder x r (m+1)) (e : Rim x y m r) :
    Ladder y r (m+1) ∧ ∀ j, j≤m →
      (Rim x y j r ↔ Word (x-(m+1)) (y-(m+1)) (m+1-j)) := by
  have forward {x y r m : Nat} (a : Ladder x r (m+1)) (j : Nat) (l : j≤m)
      (d : Rim x y j r) : Word (x-(m+1)) (y-(m+1)) (m+1-j) := by
    have h : m+1-j+j=m+1 := by omega
    have c := Annulus.retreat (n:=m+1-j) (by omega) (h.symm ▸ a) d
    rw [h] at c
    exact c.2.2.1
  induction m generalizing x y r with
  | zero =>
    obtain ⟨_,p,_⟩ := Annulus.retreat (n:=1) (by decide) a e
    obtain ⟨l,k,u,b,v,w⟩ := a
    have d : Mark y k u :=
      ⟨(e _ (by omega) (by omega)).symm.trans v.1,
       fun i hi => (e _ (by omega) (by omega)).symm.trans (v.2.1 i hi),
       (e _ (by omega) (by omega)).symm.trans v.2.2⟩
    refine ⟨⟨by omega,k,u,b,d,trivial⟩,?_⟩
    intro j hj
    rw [show j=0 by omega]
    exact ⟨forward ⟨l,k,u,b,v,w⟩ 0 (by omega),fun _ => e⟩
  | succ m ih =>
    obtain ⟨l,p,_⟩ := Annulus.retreat (n:=1) (by decide)
      (by rw [show 1+(m+1)=m+1+1 by omega];exact a) e
    have f := forward a (y:=y)
    obtain ⟨_,k,u,b,v,w⟩ := a
    have big := Tight.minimum w
    have d : Mark y k u :=
      ⟨(e _ (by omega) (by omega)).symm.trans v.1,
       fun i hi => (e _ (by omega) (by omega)).symm.trans (v.2.1 i hi),
       (e _ (by omega) (by omega)).symm.trans v.2.2⟩
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        obtain ⟨q,z⟩ := ih (x:=x) (y:=y) w (Annulus.back (by omega) v b e)
        refine ⟨⟨by omega,k,u,b,d,q⟩,fun j hj => ⟨f j hj,?_⟩⟩
        intro g i hi hr
        by_cases h : m+1<i
        · exact e i h hr
        rw [show x+1-(m+1+1)=x-(m+1) by omega,
          show y+1-(m+1+1)=y-(m+1) by omega] at g
        have prev := (z (j-1) (by omega)).mpr (fun t ht => g t (by omega))
        have eq (s : Nat) (l' : j≤s) (h' : s≤k) : actual x s=actual y s := by
          cases s with
          | zero =>
            have b := g (m+1) (by omega)
            rw [Nat.sub_add_cancel (by omega : m+1≤x),Nat.sub_add_cancel (by omega : m+1≤y)] at b
            exact b
          | succ s => exact prev _ (by omega) h'
        cases i with
        | zero => omega
        | succ i => rw [actual_law,actual_law,eq _ (by omega) (by omega),
            eq _ (by omega) (by omega),eq _ (by omega) (by omega)]

end Ruliology.CellularAutomata.Rule30Orbit.RungAddress

namespace Ruliology.CellularAutomata.Rule30Orbit.RungAddress
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow Annulus
set_option maxHeartbeats 2400000

/-- Each member is one visit on the singleton. The interval +1..j
can vary; sites +(j+1)..r agree at every visit. -/
def Fan (f : Nat → Nat) (L H j r : Nat) :=
  2≤L ∧ j<H ∧ Ladder (f 0) r H ∧
  (∀ i, i<L → Rim (f 0) (f i) j r) ∧
  (∀ i k, i<k → k<L → ¬Read (f i) (f k) j)

theorem fan_code {f : Nat → Nat} {L H j r : Nat} (a : Fan f L H j r) :
    Common (fun i => f i-H) L (H-j) ∧ Distinct (fun i => f i-H) L := by
  obtain ⟨_,l,b,c,d⟩ := a
  cases H with
  | zero => omega
  | succ m =>
    have s (i : Nat) (hi : i<L) := address b (y:=f i)
      (fun t h u => c i hi t (by omega) u)
    constructor
    · exact fun i hi t ht => (((s i hi).2 j (by omega)).mp (c i hi) t ht).symm
    intro i k ik kl v
    have e : Rim (f i) (f k) m r :=
      fun t h u => (c i (by omega) t (by omega) u).symm.trans (c k kl t (by omega) u)
    have w := ((address (s i (by omega)).1 e).2 0 (by omega)).mpr (fun t _ => v t)
    have big := Tight.minimum b
    exact d i k ik kl (fun t h => w _ (by omega) (by omega))

theorem fan_bound {f : Nat → Nat} {L H j r T p : Nat} (pos : 0<p) (reg : Regular p T)
    (a : Fan f L H j r) : L+(H-j)≤T+p :=
  Grow.bound pos reg a.1 (fan_code a).1 (fan_code a).2

/-- Once all visits lie H ticks past the onset the onset disappears.
No shared residue class is assumed. -/
theorem late_bound {f : Nat → Nat} {L H j r T p : Nat} (pos : 0<p) (reg : Regular p T)
    (a : Fan f L H j r) (late : ∀ i, i<L → T+H≤f i) : L+(H-j)≤p := by
  obtain ⟨_,g,_,_,own,extra,distinct⟩ := Grow.grow a.1 (fan_code a).1 (fan_code a).2
  have big (i : Nat) (hi : i<L+(H-j)) : T≤g i := by
    by_cases l : i<L
    · rw [own i l];have := late i l;omega
    obtain ⟨s,_,u⟩ := extra i (by omega) hi
    have := a.1
    have l₀ := late 0 (by omega)
    have l₁ := late 1 (by omega)
    rcases u with b|b <;> rw [b] <;> omega
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => g i % p) (fun i _ => Nat.mod_lt _ pos)
  intro i k l m eq
  rcases Nat.lt_trichotomy i k with u|u|u
  · exact False.elim (distinct i k u m (aligned reg (big i l) (big k m) eq rfl))
  · exact u
  exact False.elim (distinct k i u l (aligned reg (big k m) (big i l) eq.symm rfl))

/-- Finite witnesses suffice. Neither width, height, nor the number
of alternatives needs to be fixed beforehand. -/
theorem problem1_of_fans
    (a : ∀ n, ∃ f L H j r, Fan f L H j r ∧ n<L+(H-j)) : Problem1 := by
  rintro ⟨T,p,h,q⟩
  obtain ⟨_,_,_,_,_,b,c⟩ := a (T+p)
  exact Nat.not_lt_of_ge (fan_bound h q b) c

end Ruliology.CellularAutomata.Rule30Orbit.RungAddress

namespace Ruliology.CellularAutomata.Rule30Orbit.PhaseSuffix
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow Annulus
set_option maxHeartbeats 3000000

-- Inherited private helper copied from Stock.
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

/-- A ladder on only the first visit suffices. The next bit inwards
is determined by the earliest center reading, with no other phases given. -/
theorem first {x y w j : Nat} (l : j+1≤y) (a : Ladder x w (j+1))
    (e : Rim x y (j+1) w) (g : center (x-(j+1))=center (y-(j+1))) :
    Rim x y j w := by
  induction j generalizing x y w with
  | zero =>
    obtain ⟨u,k,m,b,d,_⟩ := a
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        have c : actual x 0=actual y 0 := g
        intro i h r
        by_cases small : i=1
        · rw [small]
          by_cases z : k=0
          · subst k
            have f : actual y 1 ≠ actual y 2 := by
              apply ones (m:=m)
              · intro j v
                exact (e _ (by omega) (by omega)).symm.trans (d.2.1 j v)
              have z := d.2.2
              rw [show 1+3*m+2=0+3*m+3 by omega]
              exact (e _ (by omega) (by omega)).symm.trans z
            rw [d.1,actual_law,←c,Stock.black d]
            exact (by decide : ∀ a b, a≠b → false=rule true a b) _ _ f
          have p := Annulus.back (show 1≤k by omega) d b e
          rw [actual_law,actual_law,←c,←p 1 (by omega) (by omega)]
          by_cases o : k=1
          · subst k;rw [Stock.black d];rfl
          rw [p 2 (by omega) (by omega)]
        exact e _ (by omega) r
  | succ j ih =>
    obtain ⟨u,k,m,b,d,v⟩ := a
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        have big := Tight.minimum v
        have p := Annulus.back (show j+1+1≤k by omega) d b e
        rw [show x+1-(j+1+1)=x-(j+1) by omega,show y+1-(j+1+1)=y-(j+1) by omega] at g
        have r := ih (x:=x) (y:=y) (by omega) v p g
        intro i h t
        by_cases s : i=j+1+1
        · rw [s,actual_law,actual_law,r _ (by omega) (by omega),r _ (by omega) (by omega)]
          rw [r _ (by omega) (by omega)]
        exact e _ (by omega) t

/-- Inside one tail beyond site H, sites H,H−1,...,1 encode successive
past center readings exactly. Only one visit has to supply a ladder. -/
theorem address {H x y w : Nat} (l : H≤y) (a : Ladder x w H) (e : Rim x y H w)
    (j : Nat) (u : j≤H) :
    Rim x y j w ↔ Word (x-H) (y-H) (H-j) := by
  by_cases z : j=H
  · subst j;exact ⟨fun _ _ g => by omega,fun _ => e⟩
  cases H with
  | zero => omega
  | succ H =>
    have q : H+1-j+j=H+1 := by omega
    constructor
    · intro r
      have h := Annulus.retreat (n:=H+1-j) (by omega) (q.symm ▸ a) r
      rw [q] at h
      exact h.2.2.1
    intro t
    have f := first l a e (t 0 (by omega))
    exact ((RungAddress.address a f).2 j (by omega)).mpr t

end Ruliology.CellularAutomata.Rule30Orbit.PhaseSuffix

namespace Ruliology.CellularAutomata.Rule30Orbit.DigitPack
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 3000000

def digits (b : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b*digits b g n+g n

theorem mul_lt {a b u v : Nat} (l : u<a) (r : v<b) : a*v+u<a*b := by
  have z := Nat.mul_le_mul_left a r
  rw [Nat.mul_succ] at z
  omega

theorem separate {a u v i j : Nat} (l : u<a) (r : v<a) (e : a*i+u=a*j+v) :
    i=j ∧ u=v := by
  rcases Nat.lt_trichotomy i j with b|b|b
  · have := mul_lt l b;omega
  · subst i;omega
  have := mul_lt r b;omega

theorem fit {n b : Nat} {g : Nat → Nat} (p : ∀ i, i<n → g i<b) :
    digits b g n < b^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits,Nat.pow_succ,Nat.mul_comm (b^n)]
    exact mul_lt (p _ (by omega)) (ih (fun i l => p i (by omega)))

theorem read {n b : Nat} {g f : Nat → Nat} (p : ∀ i, i<n → g i<b)
    (q : ∀ i, i<n → f i<b) (e : digits b g n=digits b f n) :
    ∀ i, i<n → g i=f i := by
  induction n with
  | zero => intro _ h;omega
  | succ n ih =>
    rw [digits,digits] at e
    have z := separate (p _ (by omega)) (q _ (by omega)) e
    intro i l
    by_cases t : i=n
    · rw [t];exact z.2
    exact ih (fun i h => p i (by omega)) (fun i h => q i (by omega)) z.1 i (by omega)

def binary (n : Nat) (g : Nat → Bool) := digits 2 (fun i => (g i).toNat) n

theorem fits (n : Nat) (g : Nat → Bool) : binary n g < 2^n :=
  fit (fun i _ => (by decide : ∀ x : Bool, x.toNat<2) (g i))

theorem bits {n : Nat} {g f : Nat → Bool} (e : binary n g=binary n f) :
    ∀ i, i<n → g i=f i := by
  intro i l
  have b := read (g:=fun i => (g i).toNat) (f:=fun i => (f i).toNat)
    (fun i _ => (by decide : ∀ x : Bool, x.toNat<2) (g i))
    (fun i _ => (by decide : ∀ x : Bool, x.toNat<2) (f i)) e i l
  exact (by decide : ∀ x y : Bool, x.toNat=y.toNat → x=y) _ _ b

end Ruliology.CellularAutomata.Rule30Orbit.DigitPack

namespace Ruliology.CellularAutomata.Rule30Orbit.RungBound
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open DigitPack RungCodec
set_option maxHeartbeats 3200000
open scoped Classical

def tail (x n : Nat) : Nat → Bool := fun i => actual x (n+i+1)

def Book (P : Nat → Prop) (r B : Nat) :=
  ∃ g : Nat → Nat, (∀ t, P t → g t<B) ∧
    ∀ x y, P x → P y → g x=g y → Read x y r

theorem join {P Q : Nat → Prop} {r a b : Nat}
    (u : Book P r a) (v : Book Q r b) : Book (fun t => P t ∨ Q t) r (a+b) := by
  obtain ⟨f,lf,g⟩ := u
  obtain ⟨h,lh,z⟩ := v
  refine ⟨fun t => if P t then f t else a+h t,fun t p => ?_,fun x y p q e => ?_⟩
  · dsimp only;split
    next l => have := lf _ l;omega
    next l => have := lh _ (p.resolve_left l);omega
  dsimp only at e
  split at e <;> split at e
  · exact g _ _ (by assumption) (by assumption) e
  · next l _ => have := lf _ l; omega
  · next _ l => have := lf _ l; omega
  next l m => exact z _ _ (p.resolve_left l) (q.resolve_left m) (by omega)

theorem lift {P Q : Nat → Prop} {r a b : Nat}
    (u : Book P r a) (v : ∀ t, Q t → P t) (l : a≤b) : Book Q r b := by
  obtain ⟨f,s,z⟩ := u
  exact ⟨f,fun t q => Nat.lt_of_lt_of_le (s t (v t q)) l,fun x y p q => z x y (v x p) (v y q)⟩

def Miss (H r x : Nat) := ¬Ladder x r H

private theorem append {x y r w : Nat} (a : Read x y r)
    (z : ∀ i, i<w → tail x r i=tail y r i) : Read x y (r+w) := by
  intro i l
  by_cases h : i<r
  · exact a _ h
  have e := z (i-r) (by omega)
  unfold tail at e
  rwa [show r+(i-r)=i by omega] at e

private theorem absent {r w H t : Nat} (z : Miss H (r+w) t) : Miss H r t :=
  fun a => z (wider a (by omega))

private theorem present {r w H t : Nat} (z : Miss (H+1) (r+w) t)
    (p : ¬Free w (tail t r)) : 0<t ∧ Miss H r (t-1) := by
  have nonzero : 0<t := by
    apply Classical.byContradiction
    intro a
    apply p
    intro i m _ b
    have q := b.2.1 0 (by omega)
    rw [show t=0 by omega] at q
    simp [tail,actual,cell] at q
    omega
  refine ⟨nonzero,fun l => ?_⟩
  apply p
  intro i m s g
  apply z
  refine ⟨nonzero,r+i,m,by omega,⟨g.1,?_,?_⟩,wider l (by omega)⟩
  · intro j b
    have h := g.2.1 j b
    unfold tail at h
    rwa [show r+(i+1+j)+1=r+i+2+j by omega] at h
  have h := g.2.2
  unfold tail at h
  rwa [show r+(i+3*m+2)+1=r+i+3*m+3 by omega] at h

theorem unmarked {H r a : Nat} (w : Nat) (b : Book (Miss H r) r a) :
    Book (fun t => Miss H (r+w) t ∧ Free w (tail t r)) (r+w) (cost w*a) := by
  obtain ⟨g,l,e⟩ := b
  refine ⟨fun t => cost w*g t+code w (tail t r),
    fun t p => mul_lt (small p.2) (l _ (absent p.1)),?_⟩
  intro x y p q h
  obtain ⟨u,v⟩ := separate (small p.2) (small q.2) h
  exact append (e x y (absent p.1) (absent q.1) u) (inj p.2 q.2 v)

private def tag (r x : Nat) :=
  binary 2 (fun i => actual (x-1) (i*(r+1)))

private theorem stepback {x y r : Nat}
    (l : 0<x) (m : 0<y) (e : Read (x-1) (y-1) r) (v : tag r x=tag r y) : Read x y r := by
  have inner (i : Nat) (a : i≤r+1) : actual (x-1) i=actual (y-1) i := by
    have z := bits v
    by_cases left : i=0
    · simpa [left] using z 0 (by decide)
    by_cases right : i=r+1
    · simpa [right] using z 1 (by decide)
    have h := e (i-1) (by omega)
    rwa [show i-1+1=i by omega] at h
  intro i a
  have h : actual (x-1+1) (i+1)=actual (y-1+1) (i+1) := by
    rw [actual_law,actual_law,inner _ (by omega),inner _ (by omega),inner _ (by omega)]
  rwa [Nat.sub_add_cancel l,Nat.sub_add_cancel m] at h

theorem marked {H r a : Nat} (w : Nat) (b : Book (Miss H r) r a) :
    Book (fun t => Miss (H+1) (r+w) t ∧ ¬Free w (tail t r)) (r+w) (2^(w+2)*a) := by
  obtain ⟨g,l,e⟩ := b
  have fitTag (t : Nat) : tag r t < 2^2 := fits _ _
  rw [Nat.pow_add,Nat.mul_assoc]
  refine ⟨fun t => 2^w*(2^2*g (t-1)+tag r t)+binary w (tail t r),
    fun t p => mul_lt (fits _ _) (mul_lt (fitTag _) (l _ (present p.1 p.2).2)),?_⟩
  intro x y p q h
  obtain ⟨v,z⟩ := separate (fits _ _) (fits _ _) h
  obtain ⟨f,t⟩ := separate (fitTag x) (fitTag y) v
  obtain ⟨u,c⟩ := present p.1 p.2
  obtain ⟨d,s⟩ := present q.1 q.2
  exact append (stepback u d (e _ _ c s f) t) (bits z)

end Ruliology.CellularAutomata.Rule30Orbit.RungBound

namespace Ruliology.CellularAutomata.Rule30Orbit.PhaseRead
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree Grow Annulus
open RungBound DigitPack
set_option maxHeartbeats 3000000

/-- When BOTH visits carry ladders, one may omit all H innermost
sites, provided that the previous H center readings agree. -/
theorem decode {H x y w : Nat} (a : Ladder x w H) (b : Ladder y w H)
    (e : Rim x y H w) (g : Word (x-H) (y-H) H) : Read x y w := by
  induction H generalizing x y w with
  | zero => exact Annulus.zero.mp e
  | succ j ih =>
    obtain ⟨lx,k,m,u,z,p⟩ := a
    obtain ⟨ly,l,n,v,d,q⟩ := b
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero => omega
      | succ y =>
        have past (t r i : Nat) (h : Ladder t r i) : i≤t := by
          induction i generalizing t r with
          | zero => omega
          | succ i ii =>
            obtain ⟨o,_,_,_,_,s⟩ := h
            have := ii _ _ s
            omega
        rw [Nat.add_sub_cancel] at p q
        rw [show x+1-(j+1)=x-j by omega,show y+1-(j+1)=y-j by omega] at g
        have centerEq : actual x 0=actual y 0 := by
          have eq := g j (by omega)
          rwa [Nat.sub_add_cancel (past _ _ _ p),Nat.sub_add_cancel (past _ _ _ q)] at eq
        have prev : Word (x-j) (y-j) j := fun i h => g i (by omega)
        have a₀ := Tight.minimum p
        have b₀ := Tight.minimum q
        have resume {r : Nat} (l : j+1≤r) (f : Read x y r)
            (black : actual y r=true) : Read (x+1) (y+1) w := by
          have eq (i : Nat) (h : i≤r) : actual x i=actual y i := by
            cases i with
            | zero => exact centerEq
            | succ i => exact f i h
          intro i hi
          by_cases s : j<i
          · exact e _ (by omega) hi
          rw [actual_law,actual_law,eq _ (by omega),eq _ (by omega)]
          by_cases last : i+1=r
          · rw [last,black];rfl
          rw [eq _ (by omega)]
        by_cases first : j+1≤k ∧ l≤k
        · have r := Annulus.back first.1 z u e
          apply resume first.1 (ih p (wider q first.2) r prev)
          exact (Annulus.back first.1 z u e _ (by omega) (by omega)).symm.trans (Stock.black z)
        by_cases second : j+1≤l ∧ k≤l
        · have r := Annulus.back second.1 d v (y:=x) (fun i s t => (e i s t).symm)
          exact resume second.1 (ih (wider p second.2) q (fun i s t => (r i s t).symm) prev)
            (Stock.black d)
        have small : j=0 ∧ k=0 ∧ l=0 := by omega
        intro i hi
        cases i with
        | zero =>
          rw [small.2.1] at z
          rw [small.2.2] at d
          exact z.1.trans d.1.symm
        | succ i => exact e _ (by omega) hi

/-- Prefix code of size h·2^(w−H) for all late height-H words.
The phase is sampled H steps before the visit. -/
theorem sharp {h T w H : Nat} (p : 0<h) (q : Regular h T) :
    Book (fun t => T+H≤t ∧ Ladder t w H) w (h*2^(w-H)) := by
  refine ⟨fun t => h*binary (w-H) (RungBound.tail t H)+(t-H)%h,
    fun t _ => mul_lt (Nat.mod_lt _ p) (fits _ _),?_⟩
  intro x y a b e
  obtain ⟨f,g⟩ := separate (Nat.mod_lt _ p) (Nat.mod_lt _ p) e
  have s := aligned q (show T≤x-H by have := a.1;omega)
    (show T≤y-H by have := b.1;omega) g rfl
  apply decode a.2 b.2 _ (fun j _ => s j)
  intro i l r
  have z := bits f (i-H-1) (by omega)
  unfold RungBound.tail at z
  rwa [show H+(i-H-1)+1=i by omega] at z

theorem book {h T w j : Nat} (p : 0<h) (q : Regular h T) (l : j+1≤w) :
    Book (fun t => T+j+1≤t ∧ Ladder t w (j+1)) w (h*2^(w-j)) := by
  apply RungBound.lift (sharp (H:=j+1) p q) (fun t v => ⟨by have := v.1;omega,v.2⟩)
  apply Nat.mul_le_mul_left
  rw [show w-j=w-(j+1)+1 by omega,Nat.pow_succ]
  omega

end Ruliology.CellularAutomata.Rule30Orbit.PhaseRead

namespace Ruliology.CellularAutomata.Rule30Orbit.RungBound
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open DigitPack RungCodec
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000

/-- Cost of describing words at visits for which no ladder of height H
fits. Works for every age, even if the window extends past the edge. -/
theorem missing {w B e : Nat} (budget : 2^(w+2)≤B*e) (n H : Nat) :
    Book (Miss H (n*w)) (n*w) (B^H*(cost w+e)^n) := by
  have pb : 0<B := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) budget)
  induction n generalizing H with
  | zero =>
    rw [Nat.zero_mul,Nat.pow_zero,Nat.mul_one]
    exact ⟨fun _ => 0,fun _ _ => Nat.pow_pos pb, fun _ _ _ _ _ i l => by omega⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    cases H with
    | zero =>
      refine ⟨fun _ => 0,fun t h => False.elim (h trivial),fun _ _ h => False.elim (h trivial)⟩
    | succ H =>
      apply lift (join (unmarked w (ih (H+1))) (marked w (ih H)))
      · intro t a
        by_cases z : Free w (tail t (n*w))
        · exact Or.inl ⟨a,z⟩
        exact Or.inr ⟨a,z⟩
      rw [Nat.pow_succ (cost w+e),←Nat.mul_assoc (B^(H+1)),Nat.mul_add]
      apply Nat.add_le_add
      · exact Nat.le_of_eq (Nat.mul_comm _ _)
      apply Nat.le_trans (Nat.mul_le_mul_right _ budget)
      rw [Nat.pow_succ B]
      exact Nat.le_of_eq (by ac_rfl)

theorem base_cost : cost 15=4213 := by
  have a : cost 0=1 := by decide
  have b : cost 1=2 := by decide
  have c : cost 2=4 := by decide
  have t3 : cost 3=cost 2+2*cost 0+1 := recurrence 0
  have t4 : cost 4=cost 3+2*cost 1+1 := recurrence 1
  have t5 : cost 5=cost 4+2*cost 2+1 := recurrence 2
  have t6 : cost 6=cost 5+2*cost 3+1 := recurrence 3
  have t7 : cost 7=cost 6+2*cost 4+1 := recurrence 4
  have t8 : cost 8=cost 7+2*cost 5+1 := recurrence 5
  have t9 : cost 9=cost 8+2*cost 6+1 := recurrence 6
  have t10 : cost 10=cost 9+2*cost 7+1 := recurrence 7
  have t11 : cost 11=cost 10+2*cost 8+1 := recurrence 8
  have t12 : cost 12=cost 11+2*cost 9+1 := recurrence 9
  have t13 : cost 13=cost 12+2*cost 10+1 := recurrence 10
  have t14 : cost 14=cost 13+2*cost 11+1 := recurrence 11
  have t15 : cost 15=cost 14+2*cost 12+1 := recurrence 12
  omega

/-- At width 660n a code of 645n bits handles every missing ladder
of height 15n. No assumption on periodicity or recurrence. -/
theorem cap (n : Nat) : Book (Miss (15*n) (660*n)) (660*n) (2^(645*n)) := by
  have a := missing (w:=15) (B:=64) (e:=2048) (by decide) (44*n) (15*n)
  rw [base_cost, show (44*n)*15=660*n by omega,
    Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow] at a
  rw [Nat.pow_mul]
  exact lift a (fun _ h => h) (Nat.pow_le_pow_left (by decide) _)

/-- Turn any code into a bound for an arbitrary list of distinct words. -/
theorem count {P : Nat → Prop} {r B L : Nat} (bk : Book P r B)
    (f : Nat → Nat) (h : ∀ i, i<L → P (f i))
    (d : ∀ i j, i<L → j<L → Read (f i) (f j) r → i=j) : L≤B := by
  obtain ⟨g,b,e⟩ := bk
  exact Rule30LeftUnbounded.pigeonhole _ _ (fun i => g (f i))
    (fun i l => b _ (h i l)) (fun i j l m z => d i j l m (e _ _ (h i l) (h j m) z))

end Ruliology.CellularAutomata.Rule30Orbit.RungBound
