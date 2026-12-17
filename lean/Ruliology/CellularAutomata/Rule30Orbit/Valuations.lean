module

public import Ruliology.CellularAutomata.Rule30BlackLaunch
public import Ruliology.CellularAutomata.Rule30Orbit.Resets
public import Ruliology.CellularAutomata.Rule30SevenCellChannel

/-!
# Rule 30 orbit comparisons — Valuations

Use the first differing diagonal and its power-of-two scale to label
cylinders. Count admissible lags and relate their scarcity to Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Valuation
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Black Sight
open Rule30CenterRuns (ev ev_succ)
open Rule30BlackLaunch (tip)

set_option maxHeartbeats 2000000
/-- The same two templates as BlackLaunch, shifted to site -1.
The two-adic reading here is an equivalence at every precision. -/
def target (b : Bool) : Int := if b then 8 else 2
def hits (t n : Nat) := (2:Int)^n ∣ 3*(leftInt t : Int)-target (center t)
def exactAt (t g : Nat) := hits t g ∧ ¬hits t (g+1)
def run (t n : Nat) := ∀ j, j<n → a (t+j)=true

private def carry (b : Bool) : Nat → Int
  | 0 => target b
  | 1 => if b then 4 else 1
  | 2 => if b then 2 else -1
  | 3 => if b then 1 else -2
  | k+4 => if k%2=0 then -1 else -2

private theorem carry_step (b : Bool) (k : Nat) :
    carry b k = 3*(if tip b k then (1:Int) else 0)+2*carry b (k+1) := by
  match k with
  | 0 | 1 | 2 | 3 => cases b <;> decide
  | n+4 =>
    by_cases h : n%2=0
    · simp [tip,carry,ev,h,show (n+4)%2=0 by omega,show ¬ (n+1)%2=0 by omega]
    · simp [tip,carry,ev,h,show ¬(n+4)%2=0 by omega,show (n+1)%2=0 by omega]

private theorem digit (v : Nat) (b : Bool) (n k : Nat) :
    ((2:Int)^n ∣ 3*(v:Int)-carry b k) ↔
      (∀ j, j<n → v.testBit j=tip b (k+j)) := by
  induction n generalizing v k with
  | zero => simp
  | succ n ih =>
    have one : ((2:Int)^(n+1) ∣ 3*(v:Int)-carry b k) ↔
        v.testBit 0=tip b k ∧ ((2:Int)^n ∣ 3*((v/2:Nat):Int)-carry b (k+1)) := by
      rw [carry_step b k,show (2:Int)^(n+1)=2*2^n by rw [Int.pow_succ,Int.mul_comm]]
      have vt : v.testBit 0=decide (v%2=1) := by rw [Nat.testBit_eq_decide_div_mod_eq];simp
      constructor
      · rintro ⟨q,e⟩
        rw [Int.mul_assoc] at e
        constructor
        · rw [vt]
          cases h : tip b k
          · rw [h] at e; simp only [Bool.false_eq_true,↓reduceIte] at e
            exact decide_eq_false (by omega)
          · rw [h] at e; simp only [↓reduceIte] at e
            exact decide_eq_true (by omega)
        · refine ⟨q,?_⟩
          cases h : tip b k <;> rw [h] at e <;> simp only [Bool.false_eq_true,↓reduceIte] at e <;> omega
      · rintro ⟨w,q,e⟩
        refine ⟨q,?_⟩
        rw [Int.mul_assoc,← e,← w,vt]
        by_cases h : v%2=1
        · rw [decide_eq_true h];simp only [↓reduceIte];omega
        · rw [decide_eq_false h];simp only [Bool.false_eq_true,↓reduceIte];omega
    rw [one,ih]
    constructor
    · rintro ⟨x,y⟩ j hj
      cases j with
      | zero => exact x
      | succ j =>
        rw [Nat.testBit_succ,show k+(j+1)=k+1+j by omega]
        exact y j (by omega)
    · intro h
      refine ⟨h 0 (by omega), fun j hj => ?_⟩
      rw [←Nat.testBit_succ,show k+1+j=k+(j+1) by omega]
      exact h _ (by omega)

def col (t k : Nat) := orbit t (k+1)
def shows (t n : Nat) (f : Nat → Bool) := ∀ k, k<n → col t k=f k

theorem row_read (t n : Nat) : hits t n ↔ shows t n (tip (center t)) := by
  have h := digit (leftInt t) (center t) n 0
  simp only [testBit_leftInt, Nat.zero_add] at h
  exact h

private theorem pull (t n : Nat) (f : Nat → Bool)
    (ok : ∀ k, rule (f (k+1)) (f k) (if k=0 then center t else f (k-1))=ev k) :
    shows t (n+1) f ↔ a t=f 0 ∧ shows (t+1) n ev := by
  have step (k : Nat) : col (t+1) k =
      rule (col t (k+1)) (col t k) (if k=0 then center t else col t (k-1)) := by
    cases k with
    | zero => rfl
    | succ j => exact rule_law t (j+1)
  constructor
  · intro h
    refine ⟨h 0 (by omega),fun k hk => ?_⟩
    rw [step,h (k+1) (by omega),h k (by omega),h (k-1) (by omega)]
    exact ok _
  · rintro ⟨x,y⟩ k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      cases k with
      | zero => exact x
      | succ j =>
        have u := y j (by omega)
        rw [step,ih j (by omega) (by omega)] at u
        have r : (if j=0 then center t else col t (j-1)) =
            (if j=0 then center t else f (j-1)) := by
          rw [ih (j-1) (by omega) (by omega)]
        rw [r,←ok] at u
        exact (show ∀ x y b d : Bool, rule x b d=rule y b d → x=y by decide) _ _ _ _ u

private theorem stripe (t n : Nat) : shows t n ev ↔ run t n := by
  induction n generalizing t with
  | zero => simp [shows,run]
  | succ n ih =>
    have ok : ∀ k, rule (ev (k+1)) (ev k) (if k=0 then center t else ev (k-1))=ev k := by
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,ev_succ]
        cases ev k <;> rfl
    rw [pull t n ev ok,ih]
    constructor
    · rintro ⟨x,y⟩ j hj
      cases j with
      | zero => exact x
      | succ j =>
        rw [show t+(j+1)=t+1+j by omega]
        exact y j (by omega)
    · intro w
      refine ⟨w 0 (by omega),fun j hj => ?_⟩
      rw [show t+1+j=t+(j+1) by omega]
      exact w _ (by omega)

theorem launch (t n : Nat) : hits t (n+1) ↔ a t=false ∧ run (t+1) n := by
  let f := tip (center t)
  have ok : ∀ k, rule (f (k+1)) (f k) (if k=0 then center t else f (k-1))=ev k := by
    intro k
    unfold f
    match k with
    | 0 | 1 | 2 | 3 | 4 => cases center t <;> decide
    | j+5 =>
      change rule (ev (j+4+1+1)) (ev (j+4+1)) (ev (j+4))=ev (j+4+1)
      rw [ev_succ,ev_succ];cases ev (j+4) <;> rfl
  rw [row_read,pull _ _ _ ok,stripe]
  rfl

theorem next_zero {g : Nat} (p : 0<g) (t : Nat) :
    exactAt t g ↔ a t=false ∧ Rise.Next t g := by
  cases g with
  | zero => omega
  | succ g =>
    rw [exactAt,launch,launch]
    constructor
    · rintro ⟨⟨x,h⟩,no⟩
      refine ⟨x,by omega,?_,?_⟩
      · cases v : a (t+(g+1)) with
        | false => rfl
        | true =>
          exfalso
          apply no
          refine ⟨x,fun j hj => ?_⟩
          by_cases b : j=g
          · rw [b,show t+1+g=t+(g+1) by omega];exact v
          · exact h j (by omega)
      · intro k hk hl
        rw [show t+k=t+1+(k-1) by omega]
        exact h _ (by omega)
    · rintro ⟨x,_,z,r⟩
      refine ⟨⟨x,fun j hj => ?_⟩,fun w => ?_⟩
      · rw [show t+1+j=t+(j+1) by omega];exact r _ (by omega) (by omega)
      · have h := w.2 g (by omega)
        rw [show t+1+g=t+(g+1) by omega,z] at h
        contradiction

end Ruliology.CellularAutomata.Rule30Orbit.Valuation

namespace Ruliology.CellularAutomata.Rule30Orbit.Back
open Rule30Jen Rule30Prize Black Sight Valuation
set_option maxHeartbeats 2000000

def End (t : Nat) := center t=false ∧ e t=false
def Last (s g : Nat) := a s=false ∧ ∀ k, 0<k → k<g → a (s+k)=true
def Zig (s g : Nat) := ∀ k, 0<k → k≤g →
    center (s+k)=decide ((g-k)%2=1) ∧ ((g-k)%2=0 → e (s+k)=false)
def Kind (b : Bool) (g : Nat) :=
    1≤g ∧ g≤8 ∧ (b=true → g%2=0) ∧ (g=2 → b=true)

theorem reverse (t : Nat) (p : a t=true) :
    (End (t+1) → center t=true) ∧ (center (t+1)=true → End t) := by
  have u : e (t+1)=rule (center t) (e t) (cell t 2) := rfl
  unfold End
  rw [feed,p,u]
  exact (show ∀ c x y : Bool,
    ((rule true c x=false ∧ rule c x y=false) → c=true) ∧
    (rule true c x=true → c=false ∧ x=false) by decide) _ _ _

theorem zig {s g : Nat} (l : Last s g) (z : End (s+g)) : Zig s g := by
  have h (j : Nat) (b : j<g) :
      center (s+(g-j))=decide (j%2=1) ∧ (j%2=0 → e (s+(g-j))=false) := by
    induction j with
    | zero => exact ⟨z.1,fun _ => z.2⟩
    | succ j ih =>
      have w := ih (by omega)
      have r := reverse _ (l.2 (g-(j+1)) (by omega) (by omega))
      rw [show s+(g-(j+1))+1=s+(g-j) by omega] at r
      by_cases y : j%2=1
      · have p := r.2 (w.1.trans (decide_eq_true y))
        rw [decide_eq_false (by omega : ¬ (j+1)%2=1)]
        exact ⟨p.1,fun _ => p.2⟩
      · rw [decide_eq_true (by omega : (j+1)%2=1)]
        exact ⟨r.1 ⟨w.1.trans (decide_eq_false y),w.2 (by omega)⟩,fun m => by omega⟩
  intro k p q
  have r := h (g-k) (by omega)
  rwa [show g-(g-k)=k by omega] at r

theorem opposite {i j : Nat} (c : center i=center j) (n : center (i+1)=center (j+1))
    (x : a i=false) (y : a j=true) :
    center i=false ∧ center j=false ∧ e i≠e j ∧ (End i ∨ End j) := by
  rw [feed,feed,c,x,y] at n
  have r := (show ∀ b d f : Bool, rule false b d=rule true b f →
      b=false ∧ d≠f ∧ (d=false ∨ f=false) by decide) _ _ _ n
  rw [c]
  exact ⟨r.1,r.1,r.2.1,r.2.2.imp (fun v => ⟨c.trans r.1,v⟩) (fun v => ⟨r.1,v⟩)⟩

private theorem prev8 {x : Nat} (n : Nat) :
    (∀ k, k<n → a (x+k)=true) ∨
    ∃ g, 0<g ∧ g≤n ∧ Last (x+(n-g)) g := by
  induction n with
  | zero => exact .inl (fun k p => by omega)
  | succ n ih =>
    cases h : a (x+n) with
    | false => exact .inr ⟨1,by omega,by omega,h,fun k p q => by omega⟩
    | true =>
      rcases ih with r|⟨g,p,q,u,v⟩
      · left
        intro k b
        by_cases m : k=n
        · subst k;exact h
        · exact r k (by omega)
      · refine .inr ⟨g+1,by omega,by omega,?_,?_⟩
        · rwa [show n+1-(g+1)=n-g by omega]
        · intro k a b
          by_cases e : k=g
          · rw [show x+(n+1-(g+1))+k=x+n by omega];exact h
          · rw [show n+1-(g+1)=n-g by omega];exact v k a (by omega)

theorem find {i j : Nat} (h : ∀ k, k<8 → a (i+k)=a (j+k))
    (w : center (i+8)=false) (z : center (j+8)=false) (r : e (i+8)≠e (j+8)) :
    ∃ g, 0<g ∧ g≤8 ∧ Last (i+(8-g)) g ∧ Last (j+(8-g)) g := by
  rcases prev8 (x:=i) 8 with u|⟨g,p,q,b,c⟩
  · have v : ∀ k, k<8 → a (j+k)=true := fun k l => (h _ l).symm.trans (u _ l)
    exact False.elim (r ((read8 i u w).trans (read8 j v z).symm))
  · refine ⟨g,p,q,⟨b,c⟩,(h _ (by omega)).symm.trans b,?_⟩
    intro k hk hl
    rw [Nat.add_assoc,←h _ (by omega),←Nat.add_assoc]
    exact c k hk hl

private theorem two {s : Nat} (l : Last s 2) (b : center s=false)
    (u : center (s+1)=true) : e (s+2)=false := by
  have v : e s=true := (Rise.up_iff l.1 b).mp ⟨⟨l.1,b⟩,u⟩
  have w : e (s+1)=true := by
    change rule (center s) (e s) (cell s 2)=true
    rw [b,v];rfl
  change rule (center (s+1)) (e (s+1)) (cell (s+1) 2)=false
  rw [u,w];rfl

theorem type_of {i j g : Nat} (p : 0<g) (q : g≤8) (l : Last i g) (r : Last j g)
    (c : center i=center j) (n : center (i+1)=center (j+1))
    (w : e (i+g)≠e (j+g)) (b : End (i+g) ∨ End (j+g)) :
    Kind (center i) g ∧ (Zig i g ∨ Zig j g) := by
  have z := b.imp (zig l) (zig r)
  have x : center (i+1)=decide ((g-1)%2=1) := by
    rcases z with v|v
    · exact (v 1 (by omega) p).1
    · exact n.trans (v 1 (by omega) p).1
  refine ⟨⟨p,q,?_,?_⟩,z⟩
  · intro y
    have h : center (i+1)= !(a i) := legal _ y
    rw [l.1,x] at h
    have := of_decide_eq_true h
    omega
  · intro y
    subst g
    cases v : center i with
    | true => rfl
    | false =>
      exact False.elim (w ((two l v x).trans (two r (c.symm.trans v) (n.symm.trans x)).symm))

theorem compare {i j g : Nat} (p : 0<g) (l : Last i g) (r : Last j g)
    (x : a (i+g)=false) (y : a (j+g)=true) :
    exactAt i g ∧ hits j (g+1) := by
  refine ⟨(next_zero p i).mpr ⟨l.1,p,x,l.2⟩,(launch j g).mpr ⟨r.1,?_⟩⟩
  intro k b
  rw [show j+1+k=j+(k+1) by omega]
  by_cases h : k+1=g
  · rw [h];exact y
  · exact r.2 _ (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Back

namespace Ruliology.CellularAutomata.Rule30Orbit.Cylinder
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Black Sight Valuation Back
open WestTree Depth
set_option maxHeartbeats 500000

/-- Launches at i and j. At i the given valuation is exact, at j
the next bit also agrees with the 2-adic reference. -/
def Pair (b : Bool) (g i j : Nat) :=
  Kind b g ∧ center i=b ∧ center j=b ∧
  exactAt i g ∧ hits j (g+1) ∧
  (Zig i g ∨ Zig j g) ∧
  center (i+g)=false ∧ center (j+g)=false ∧
  e (i+g)≠e (j+g) ∧ a (i+g)=false ∧ a (j+g)=true

/-- For every row on the incoming diagonal the two west prefixes
agree below that diagonal and differ exactly on it. -/
def Cone (i j n g : Nat) :=
  ∀ r, r≤n+g → Fork (i-r) (j-r) r

def Witness (T Q n : Nat) (b : Bool) (g i j : Nat) :=
  Match (T+n) Q i j ∧ Pair b g i j ∧ Cone (i+g) (j+g) n g ∧
  ∀ r, r≤n+g → center (i+g-r)=center (j+g-r)

/-- The arithmetic comparison can be read without the clock value
at intermediate times. -/
def label (b : Bool) (g t : Nat) : Prop := center t=b ∧ exactAt t g

theorem different {b : Bool} {g i j : Nat} (h : Pair b g i j) :
    label b g i ∧ ¬label b g j :=
  ⟨⟨h.2.1,h.2.2.2.1⟩,fun z => z.2.2 h.2.2.2.2.1⟩

private theorem diagonal {u v d : Nat} (s : ∀ k, k≤d+1 → center (u+k)=center (v+k))
    (h : ∀ k, k<d → a (u+k)=a (v+k)) (z : a (u+d)≠a (v+d)) :
    Fork u v d := by
  have sync (k : Nat) (hk : k<d) : Local.drive (Local.west (u+k))=Local.drive (Local.west (v+k)) := by
    rw [Local.center_drive,Local.center_drive,s k (by omega), Nat.add_assoc, Nat.add_assoc v, s (k+1) (by omega)]
  have read (m : Nat) (l : m≤d+1) : low u m=low v m ↔ ∀ k, k<m → a (u+k)=a (v+k) :=
    Relay.view (fun k h => sync k (by omega))
  exact ⟨(read _ (by omega)).mpr h,fun e => z ((read _ (by omega)).mp e d (by omega))⟩

private theorem trail {u v n : Nat} (s : ∀ k, k≤n+1 → center (u+k)=center (v+k))
    (h : ∀ k, k<n → a (u+k)=a (v+k)) (z : a (u+n)≠a (v+n)) :
    ∀ r, r≤n → Fork (u+n-r) (v+n-r) r ∧ center (u+n-r)=center (v+n-r) := by
  intro r p
  have c : ∀ k, k≤r+1 → center (u+n-r+k) = center (v+n-r+k) := by
    intro k hk
    rw [show u+n-r+k=u+(n-r+k) by omega,show v+n-r+k=v+(n-r+k) by omega]
    exact s _ (by omega)
  refine ⟨diagonal (d:=r) c ?_ ?_,c 0 (by omega)⟩
  · intro k q
    rw [show u+n-r+k=u+(n-r+k) by omega,show v+n-r+k=v+(n-r+k) by omega]
    exact h _ (by omega)
  · rwa [Nat.sub_add_cancel (by omega : r≤u+n),Nat.sub_add_cancel (by omega : r≤v+n)]

theorem located {T Q u v n : Nat} (m : Match T Q u v) (s : ∀ k, k≤n+8+1 → center (u+k)=center (v+k))
    (h : ∀ k, k<n+8 → a (u+k)=a (v+k)) (x : a (u+(n+8))=false)
    (y : a (v+(n+8))=true) : ∃ b g i j, Witness T Q n b g i j ∧
      i+g=u+(n+8) ∧ j+g=v+(n+8) := by
  have r := trail (n:=n+8) s h (fun q => by rw [x,y] at q;contradiction)
  have X : a (u+n+8)=false := by rw [Nat.add_assoc];exact x
  have Y : a (v+n+8)=true := by rw [Nat.add_assoc];exact y
  have ss (k : Nat) (hk : k≤9) : center (u+n+k)=center (v+n+k) := by
    rw [Nat.add_assoc,Nat.add_assoc];exact s _ (by omega)
  obtain ⟨c,f,e0,e1⟩ := opposite (ss 8 (by decide)) (ss 9 (by decide)) X Y
  have ah (k : Nat) (p : k<8) : a (u+n+k)=a (v+n+k) := by
    rw [Nat.add_assoc,Nat.add_assoc];exact h _ (by omega)
  obtain ⟨g,p,q,l,o⟩ := Back.find ah c f e0
  let i := u+n+(8-g)
  let j := v+n+(8-g)
  have bi : i+g=u+n+8 := by unfold i;omega
  have bj : j+g=v+n+8 := by unfold j;omega
  have a1 : a (i+g)=false := by rw [bi];exact X
  have a2 : a (j+g)=true := by rw [bj];exact Y
  have v0 : e (i+g)≠e (j+g) := by rw [bi,bj];exact e0
  have v1 : End (i+g) ∨ End (j+g) := by rw [bi,bj];exact e1
  have l1 : center i=center j := ss _ (by omega)
  have l2 : center (i+1)=center (j+1) := by
    unfold i j
    rw [Nat.add_assoc (u+n),Nat.add_assoc (v+n)];exact ss _ (by omega)
  obtain ⟨typ,zig⟩ := type_of p q l o l1 l2 v0 v1
  obtain ⟨a3,a4⟩ := Back.compare p l o a1 a2
  have y0 := shift (shift m n) (8-g)
  have t1 := m.1
  have t2 := m.2.1
  refine ⟨center i,g,i,j,⟨⟨?_,?_,y0.2.2⟩,⟨typ,rfl,l1.symm,a3,a4,zig,
    by rw [bi];exact c,by rw [bj];exact f,v0,a1,a2⟩,?_,?_⟩,by omega,by omega⟩
  · unfold i;omega
  · unfold j;omega
  · intro k hk
    rw [bi,bj,Nat.add_assoc,Nat.add_assoc]
    exact (r _ (by omega)).1
  · intro k hk
    rw [bi,bj,Nat.add_assoc,Nat.add_assoc]
    exact (r _ (by omega)).2

/-- No asymptotic hypothesis about the western head is built into
this estimate. Escape.branch obtains the split from the moving edge. -/
theorem bounded {T Q : Nat} (hq : 0<Q) (per : ∀ t, T≤t → center (t+Q)=center t)
    (n : Nat) : ∃ b g i j, Witness T Q n b g i j ∧
      max i j < 2*(T+2^(n+8)*Q)+n+8 := by
  have d : Mixed.Driver Q T := by
    intro t ht
    change (center (t+Q) && center (t+Q+1))=(center t && center (t+1))
    rw [per t ht,show t+Q+1=t+1+Q by omega,per _ (by omega)]
  obtain ⟨u,v,m,_,w,h,x,y⟩ := Escape.branch hq d (n+8)
  have s := Arithmetic.same_mod per m.1 m.2.1 m.2.2
  obtain ⟨b,g,i,j,z,r,f⟩ := located (n:=n) m (fun k _ => s k) h x y
  exact ⟨b,g,i,j,z,by omega⟩

/-- The start ages are preserved. The orientation is the one on which
the lower valuation appears first in the ordered pair. -/
def Trace (w x y : Nat) := ∃ d b g i j, w≤d ∧ d<max x y ∧
   Fork x y d ∧
   (∀ r, r≤d → Fork (x+d-r) (y+d-r) r ∧ center (x+d-r)=center (y+d-r)) ∧
   center (x+(d+1))=center (y+(d+1)) ∧ Witness 0 1 (d-8) b g i j ∧
   ((i+g=x+d ∧ j+g=y+d) ∨ (i+g=y+d ∧ j+g=x+d))

/-- The first western-head mismatch arrives at least two ticks before
any central mismatch. Only finite readings are required. -/
def Lead (A C : Nat → Bool) (w x y : Nat) := ∃ d, w≤d ∧ d<y ∧
    (∀ k, k<d → A (x+k)=A (y+k)) ∧ A (x+d)≠A (y+d) ∧
    ∀ k, k≤d+1 → C (x+k)=C (y+k)

theorem trace_iff {w x y : Nat} (large : 8≤w) (lt : x<y) :
    Trace w x y ↔ Lead a center w x y := by
  constructor
  · rintro ⟨d,_,_,_,_,p,q,f,r,nxt,_⟩
    have s (k : Nat) (hk : k≤d+1) : center (x+k)=center (y+k) := by
      by_cases t : k=d+1
      · rwa [t]
      have c := (r (d-k) (by omega)).2
      rwa [show x+d-(d-k)=x+k by omega,show y+d-(d-k)=y+k by omega] at c
    have e (m : Nat) (hm : m≤d+1) :
        low x m=low y m ↔ ∀ k, k<m → a (x+k)=a (y+k) := by
      apply Relay.view
      intro k hk
      rw [Local.center_drive,Local.center_drive,s k (by omega),Nat.add_assoc,Nat.add_assoc y,
        s (k+1) (by omega)]
    have v := (e d (by omega)).mp f.1
    refine ⟨d,p,by omega,v,?_,s⟩
    intro eq
    apply f.2
    apply (e _ (by omega)).mpr
    intro k hk
    by_cases z : k=d
    · rwa [z]
    exact v k (by omega)
  rintro ⟨d,p,q,v,u,s⟩
  have f := diagonal (d:=d) s v u
  have full := trail (n:=d) s v u
  have nxt := s (d+1) (by omega)
  have h : d-8+8=d := by omega
  rw [←h] at u v s
  have m (a b : Nat) : Match 0 1 a b := ⟨by omega,by omega,by omega⟩
  cases r : a (x+(d-8+8)) <;> cases t : a (y+(d-8+8))
  · exact False.elim (u (r.trans t.symm))
  · obtain ⟨b,g,i,j,z,r1,r2⟩ := located (n:=d-8) (m x y) s v r t
    exact ⟨d,b,g,i,j,p,by omega,f,full,nxt,z,.inl ⟨by omega,by omega⟩⟩
  · have sy := fun k hk => (s k hk).symm
    obtain ⟨b,g,i,j,z,r1,r2⟩ := located (n:=d-8) (m y x) sy (fun k hk => (v k hk).symm) t r
    exact ⟨d,b,g,i,j,p,by omega,f,full,nxt,z,.inr ⟨by omega,by omega⟩⟩
  · exact False.elim (u (r.trans t.symm))

theorem trace {w x y : Nat} (large : 8≤w) (lt : x<y) (s : Same x y)
    (l : low x w=low y w) : Trace w x y := by
  obtain ⟨d,p,q,f⟩ := Depth.first lt l
  have e : ∀ n, low x n=low y n ↔ ∀ k, k<n → a (x+k)=a (y+k) := by
    intro n
    apply Relay.view
    intro k _
    rw [Local.center_drive,Local.center_drive,s k,Nat.add_assoc,Nat.add_assoc y,s (k+1)]
  have v := (e d).mp f.1
  have u : a (x+d)≠a (y+d) := by
    intro same
    apply f.2
    apply (e _).mpr
    intro k h
    by_cases r : k=d
    · subst k;exact same
    · exact v _ (by omega)
  exact (trace_iff large lt).mpr ⟨d,p,q,v,u,fun k _ => s k⟩

def Seen (b : Bool) (g T Q n : Nat) := ∃ i j, Witness T Q n b g i j

theorem shrink {b : Bool} {g T Q n U P k : Nat}
    (s : Seen b g T Q n) (a : U≤T) (d : P ∣ Q) (l : k≤n) : Seen b g U P k := by
  obtain ⟨i,j,⟨x,y,z⟩,p,c,e⟩ := s
  exact ⟨i,j,⟨by omega,by omega,Cyclic.lift_mod d z⟩,p,
    fun t h => c _ (by omega),fun t h => e _ (by omega)⟩

theorem every (ep : EventuallyPeriodic center) (T Q n : Nat) (hq : 0<Q) :
    ∃ b g, Kind b g ∧ Seen b g T Q n := by
  obtain ⟨A,P,hp,per⟩ := ep
  have cp (t : Nat) (ht : A+T≤t) : center (t+Q*P)=center t := by
    refine Residues.same per ⟨by omega,by omega,Nat.add_mul_mod_self_right _ _ _⟩
  obtain ⟨b,g,i,j,w,_⟩ := bounded (Nat.mul_pos hq hp) cp n
  exact ⟨b,g,w.2.1.1,shrink ⟨i,j,w⟩ (by omega) (Nat.dvd_mul_right Q P) (by omega)⟩

def Universal (b : Bool) (g : Nat) := ∀ Q, 0<Q → ∀ T n, Seen b g T Q n

private theorem avoid {L : List (Bool × Nat)}
    (bad : ∀ z∈L, Kind z.1 z.2 → ¬Universal z.1 z.2) :
    ∃ T Q n, 0<Q ∧ ∀ z∈L, Kind z.1 z.2 → ¬Seen z.1 z.2 T Q n := by
  induction L with
  | nil => exact ⟨0,1,0,by decide,by simp⟩
  | cons z L ih =>
    obtain ⟨T,Q,n,p,h⟩ := ih (fun y l => bad y (List.mem_cons_of_mem _ l))
    by_cases k : Kind z.1 z.2
    · have e : ∃ U P m, 0<P ∧ ¬Seen z.1 z.2 U P m := by
        apply Classical.byContradiction
        intro no
        apply bad z (by simp) k
        intro P hp U m
        exact Classical.byContradiction (fun x => no ⟨U,P,m,hp,x⟩)
      obtain ⟨U,P,m,q,f⟩ := e
      refine ⟨T+U,Q*P,n+m,Nat.mul_pos p q,fun y w ky a => ?_⟩
      rcases List.mem_cons.mp w with rfl|r
      · exact f (shrink a (by omega) (Nat.dvd_mul_left P Q) (by omega))
      · exact h y r ky (shrink a (by omega) (Nat.dvd_mul_right Q P) (by omega))
    · refine ⟨T,Q,n,p,fun y w ky => ?_⟩
      rcases List.mem_cons.mp w with rfl|r
      · exact False.elim (k ky)
      · exact h y r ky

/-- The pair of parameters is fixed before the modulus, threshold,
or cone depth. In particular it cannot drift with the factorial clock. -/
theorem uniform (ep : EventuallyPeriodic center) : ∃ b g, Kind b g ∧ Universal b g := by
  apply Classical.byContradiction
  intro no
  let L := ((List.range 9).map (fun g => (false,g))) ++
    ((List.range 9).map (fun g => (true,g)))
  obtain ⟨T,Q,n,p,h⟩ := avoid (L:=L) (fun z _ k u => no ⟨z.1,z.2,k,u⟩)
  obtain ⟨b,g,k,v⟩ := every ep T Q n p
  have bound : g<9 := Nat.lt_succ_of_le k.2.1
  have m : (b,g)∈L := by cases b <;> simp [L,bound]
  exact h (b,g) m k v

theorem label_aperiodic {b : Bool} {g : Nat} (u : Universal b g) :
    ¬∃ T P, 0<P ∧ ∀ t, T≤t → (label b g (t+P) ↔ label b g t) := by
  rintro ⟨T,P,hp,f⟩
  obtain ⟨i,j,⟨x,y,m⟩,p,_⟩ := u P hp T 0
  obtain ⟨r,s⟩ := different p
  have v (t : Nat) (l : T≤t) (n : Nat) : label b g (t+n*P) ↔ label b g t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,f _ (by omega),ih]
  have l := Nat.mod_add_div i P
  have z := Nat.mod_add_div j P
  rw [Nat.mul_comm P] at l z
  have a : i+j/P*P=j+i/P*P := by omega
  have w := (v i x (j/P)).mpr r
  rw [a] at w
  exact s ((v j y _).mp w)

theorem problem1_of_exclusion (no : ∀ b g, Kind b g → ¬Universal b g) : Problem1 := by
  intro ep
  obtain ⟨b,g,k,v⟩ := uniform ep
  exact no b g k v

end Ruliology.CellularAutomata.Rule30Orbit.Cylinder

namespace Ruliology.CellularAutomata.Rule30Orbit.Budget
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity Rule30Realization
open Rule30SevenCellChannel (segment words masked_word_count observations_mem)
open WestTree Cylinder
set_option maxHeartbeats 2000000

def budget (w : Nat) := 24*63^w/53^w
def stamp (w t : Nat) := segment orCol t w

private theorem length (f : Nat → Bool) (t w : Nat) : (segment f t w).length=w := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih => simp [segment,ih]

private theorem inject (f : Nat → Bool) (i j w : Nat) :
    segment f i w=segment f j w ↔ ∀ k, k<w → f (i+k)=f (j+k) := by
  induction w generalizing i j with
  | zero => simp [segment]
  | succ w ih =>
    rw [segment,segment,List.cons.injEq,ih]
    constructor
    · rintro ⟨x,y⟩ k hk
      cases k with
      | zero => exact x
      | succ k =>
        rw [show i+(k+1)=i+1+k by omega,show j+(k+1)=j+1+k by omega]
        exact y k (by omega)
    · intro h
      refine ⟨h 0 (by omega), fun k g => ?_⟩
      rw [show i+1+k=i+(k+1) by omega,show j+1+k=j+(k+1) by omega]
      exact h _ (by omega)

theorem color {T P : Nat} (per : ∀ t, T≤t → center (t+P)=center t)
    (w : Nat) (large : 8≤w) : ∃ L : List (List Bool), L.length≤budget w ∧
      (∀ k, stamp w (T+k*P) ∈ L) ∧
      ∀ i j, i<j → 0<P → stamp w (T+i*P)=stamp w (T+j*P) → Trace w (T+i*P) (T+j*P) := by
  let c := segment center T w
  have same (i j : Nat) : Same (T+i*P) (T+j*P) := by
    apply Arithmetic.same_mod per (by omega) (by omega)
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
  refine ⟨words c 0,?_,?_,?_⟩
  · have u := masked_word_count c
    have n : c.length=w := length _ _ _
    rw [n] at u
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<53))).mpr u
  · intro k
    have h := observations_mem seed (T+k*P) w
    simp only [evol_seed] at h
    change stamp w (T+k*P) ∈ words (segment center (T+k*P) w) 0 at h
    have x : Same (T+k*P) T := Arithmetic.same_mod per (by omega) (by omega)
      (Nat.add_mul_mod_self_right T k P)
    rw [(inject _ _ _ _).mpr (fun u _ => x u)] at h
    exact h
  · intro i j lt hp eq
    have u := same i j
    apply Cylinder.trace large (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt hp) T) u
    exact (WestTree.read u w).mpr ((inject _ _ _ _).mp eq)

private theorem earliest (p : Nat → Prop) (n : Nat) : ∃ r,
    (∃ i, i<n ∧ p i) → r<n ∧ p r ∧ ∀ i, i<n → p i → r≤i := by
  by_cases h : ∃ i, i<n ∧ p i
  · obtain ⟨i,u,v⟩ := h
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases a : ∃ j, j<i ∧ p j
      · obtain ⟨j,g,f⟩ := a
        exact ih _ g (by omega) f
      · exact ⟨i,fun _ => ⟨u,v,fun j _ f => Classical.byContradiction
          (fun b => a ⟨j,by omega,f⟩)⟩⟩
  · exact ⟨0,fun f => False.elim (h f)⟩

private theorem mapped {l : List Nat} {f : Nat → List Bool × Nat}
    (inj : ∀ x∈l, ∀ y∈l, f x=f y → x=y) (ok : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp ok
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact u ((inj x (by simp [hx]) a (by simp) e) ▸ hx)
    · exact ih (fun x hx y hy => inj _ (by simp [hx]) _ (by simp [hy])) v

private def catalogue (L : List (List Bool)) (D : List Nat) :=
  L.flatMap (fun l => D.map (fun d => (l,d)))

private theorem size (L : List (List Bool)) (D : List Nat) :
    (catalogue L D).length=L.length*D.length := by
  unfold catalogue
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

private theorem code_count (n : Nat) (f : Nat → List Bool) (L : List (List Bool))
    (D : List Nat) (inside : ∀ i, i<n → f i∈L)
    (good : ∀ i j, i<j → j<n → f i=f j → j-i ∈ D) :
    n≤L.length*(D.length+1) := by
  classical
  let r (s : List Bool) := Classical.choose (earliest (fun i => f i=s) n)
  have spec (i : Nat) (h : i<n) : r (f i)<n ∧ f (r (f i))=f i ∧ r (f i)≤i := by
    obtain ⟨x,y,z⟩ := Classical.choose_spec (earliest (fun j => f j=f i) n) ⟨i,h,rfl⟩
    exact ⟨x,y,z _ h rfl⟩
  let code (i : Nat) := (f i,i-r (f i))
  have nd : ((List.range n).map code).Nodup := by
    refine mapped ?_ List.nodup_range
    intro i a j b u
    obtain ⟨_,_,hi⟩ := spec i (List.mem_range.mp a)
    obtain ⟨_,_,hj⟩ := spec j (List.mem_range.mp b)
    have c : f i=f j := congrArg Prod.fst u
    have e : i-r (f i)=j-r (f j) := congrArg Prod.snd u
    rw [c] at e hi
    omega
  have sub : ∀ p, p ∈ (List.range n).map code → p ∈ catalogue L (0::D) := by
    intro p hp
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hp
    have k := List.mem_range.mp m
    obtain ⟨x,y,z⟩ := spec i k
    apply List.mem_flatMap.mpr
    refine ⟨f i,inside i k,List.mem_map.mpr ⟨i-r (f i),?_,rfl⟩⟩
    change i-r (f i) ∈ 0::D
    by_cases e : r (f i)=i
    · simp [e]
    · exact List.mem_cons_of_mem _ (good _ _ (by omega) k y)
  have count := nodup_length_le_cover nd sub
  rw [size] at count
  simpa using count

/-- D covers the positive index differences that have an arithmetic
fork in the chosen sample. Each such lag is counted just once. -/
def Cover (T P w n : Nat) (D : List Nat) :=
  ∀ i j, i<j → j<n → Trace w (T+i*P) (T+j*P) → j-i ∈ D

theorem bound {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    {w n : Nat} (hw : 8≤w) {D : List Nat} (h : Cover T P w n D) :
    n≤budget w*(D.length+1) := by
  obtain ⟨L,p,x,r⟩ := color per w hw
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ p)
  exact code_count n (fun i => stamp w (T+i*P)) L D (fun i _ => x i)
    (fun i j a b eq => h i j a b (r i j a hp eq))

theorem first {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    (w : Nat) (hw : 8≤w) :
    ∃ i j, i<j ∧ j≤budget w ∧ Trace w (T+i*P) (T+j*P) := by
  apply Classical.byContradiction
  intro no
  have h : Cover T P w (budget w+1) [] :=
    fun i j l m u => False.elim (no ⟨_,_,l,by omega,u⟩)
  have b := bound hp per hw h
  simp at b
  omega

theorem problem1_of_lag_bound (h : ∀ T P, 0<P → ∃ w n D,
    8≤w ∧ Cover T P w n D ∧ budget w*(D.length+1)<n) : Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨w,n,D,p,q,m⟩ := h T P hp
  exact Nat.not_lt_of_ge (bound hp per p q) m

end Ruliology.CellularAutomata.Rule30Orbit.Budget

namespace Ruliology.CellularAutomata.Rule30Orbit.Window
open Rule30Jen Rule30Prize Budget Cylinder
set_option maxHeartbeats 2000000

/-- Physical lags, no phase restriction. A finite list need only cover them. -/
def Covers (s N w : Nat) (D : List Nat) :=
  ∀ x y, s≤x → x<y → y<s+N → Trace w x y → y-x ∈ D

theorem bound {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    {w s N : Nat} (hw : 8≤w) {D : List Nat} (h : Covers s N w D) :
    N ≤ T + budget w*(D.length+1)*P := by
  apply Classical.byContradiction
  intro bad
  let u := budget w*(D.length+1)
  have z : T+u*P<N := Nat.lt_of_not_ge bad
  have c : Cover (s+T) P w (u+1) (D.map (fun k => k/P)) := by
    intro i j ij hj t
    have l := Nat.mul_lt_mul_of_pos_right ij hp
    have r := Nat.mul_le_mul_right P (Nat.le_of_lt_succ hj)
    have m := h (s+T+i*P) (s+T+j*P) (by omega) (by omega) (by omega) t
    rw [Nat.add_sub_add_left,←Nat.sub_mul] at m
    exact List.mem_map.mpr ⟨_,m,Nat.mul_div_cancel _ hp⟩
  have a := Budget.bound hp (T:=s+T) (fun t ht => per t (by omega)) hw c
  rw [List.length_map] at a
  exact Nat.not_succ_le_self u a

/-- Partial test, with no onset or period in the premise. -/
theorem problem1_of_windows (h : ∀ M, ∃ w s N D, 8≤w ∧ Covers s N w D ∧
    M+budget w*(D.length+1)*M<N) : Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨_,_,_,_,a,b,z⟩ := h (T+P)
  have m := bound hp per a b
  exact Nat.not_lt_of_ge (Nat.le_trans m (Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (by omega)))) z

private theorem slack (n : Nat) :
    (564+n)*(63^4)^n ≤ 564*(2*53^4)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a : (564+n.succ)*63^4 ≤ (564+n)*(2*53^4) := by omega
    rw [Nat.pow_succ (63^4) n,Nat.pow_succ (2*53^4) n,←Nat.mul_assoc,←Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [Nat.mul_right_comm, Nat.mul_right_comm (564+n)]
    exact Nat.mul_le_mul_right _ a

private theorem scaled (n : Nat) :
    (564+n)*budget (4*n) ≤ 24*564*2^n := by
  have h := Nat.div_mul_le_self (24*63^(4*n)) (53^(4*n))
  change budget (4*n)*53^(4*n) ≤ _ at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<53) (n:=4*n))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.pow_mul,Nat.pow_mul]
  have k := Nat.mul_le_mul_left 24 (slack n)
  rw [Nat.mul_pow] at k
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans k (Nat.le_of_eq (by ac_rfl)))

theorem amplify {T P n : Nat} (_hp : 0<P) (large : 24*564*(T+P)<n)
    {D : List Nat} (b : 4^n ≤ T + budget (4*n)*(D.length+1)*P) :
    2^n ≤ D.length := by
  apply Classical.byContradiction
  intro small
  have p : 1 ≤ 2^n := Nat.pow_pos (by decide)
  have q : 1 ≤ budget (4*n) := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<53))).mpr
    rw [Nat.one_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 53≤63) _)
    exact Nat.le_mul_of_pos_left _ (by decide)
  have h1 : 4^n ≤ budget (4*n)*2^n*(T+P) := by
    rw [Nat.mul_add]
    exact Nat.le_trans b (Nat.add_le_add
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos q p))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  have h2 : (564+n)*4^n ≤ 24*564*(T+P)*4^n := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ h1)
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (scaled n)))
    rw [show 4^n = 2^n*2^n by rw [←Nat.mul_pow]]
    exact Nat.le_of_eq (by ac_rfl)
  exact Nat.not_lt_of_ge h2 (Nat.mul_lt_mul_of_pos_right (by omega)
    (Nat.pow_pos (by decide)))

/-- At least sqrt(N) different lags in EVERY interval of N=4^n starts,
when the minimum fork depth is 4n. The estimates use a linear lower
bound on the small exponential gain to avoid any analytic imports. -/
theorem many {T P : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    {n s : Nat} (large : 24*564*(T+P)<n) {D : List Nat}
    (h : Covers s (4^n) (4*n) D) : 2^n ≤ D.length := by
  exact amplify hp large (bound hp per (by omega) h)

theorem problem1_of_sparse (h : ∀ M, ∃ n s D,
    M<n ∧ Covers s (4^n) (4*n) D ∧ D.length<2^n) : Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨n,s,D,a,b,c⟩ := h (24*564*(T+P))
  exact Nat.not_lt_of_ge (many hp per a b) c

end Ruliology.CellularAutomata.Rule30Orbit.Window

namespace Ruliology.CellularAutomata.Rule30Orbit.Collision
open Rule30Jen Rule30Prize Rule30Realization Cylinder Sight
set_option maxHeartbeats 500000

/-- Cover the lags of a finite two-column test. -/
def Lags (A C : Nat → Bool) (n s : Nat) (D : List Nat) :=
  ∀ x y, s≤x → x<y → y<s+4^n → Lead A C (4*n) x y → y-x ∈ D

theorem dense (ep : EventuallyPeriodic center) :
    ∃ M, ∀ n, M<n → ∀ s D, Lags a center n s D → 2^n ≤ D.length := by
  obtain ⟨T,P,hp,per⟩ := ep
  refine ⟨24*564*(T+P),fun n big s D h => Window.many (s:=s) hp per big ?_⟩
  exact fun x y p q r z => h x y p q r ((trace_iff (by omega) q).mp z)

theorem problem1_of_sparse_lags
    (h : ∀ M, ∃ n s D, M<n ∧ Lags a center n s D ∧ D.length<2^n) : Problem1 := by
  intro ep
  obtain ⟨M,f⟩ := dense ep
  obtain ⟨n,s,D,k,r,q⟩ := h M
  exact Nat.not_lt_of_ge (f n k s D r) q

/-- Two isolated black cells at ±(H+1). -/
def seed2 (H : Nat) (p : Int) := decide (p= -(H:Int)-1 ∨ p=(H:Int)+1)
def row (H t : Nat) (p : Int) := evol (seed2 H) t p

theorem fronts (H t : Nat) (ht : t≤H) (p : Int)
    (l : -(H:Int)-1+t≤p) (r : p≤(H:Int)+1-t) :
    row H t p = decide (p= -(H:Int)-1+t ∨ p=(H:Int)+1-t) := by
  induction t generalizing p with
  | zero => simp [row,evol,seed2]
  | succ t ih =>
    change rule (row H t (p-1)) (row H t p) (row H t (p+1))=_
    rw [ih (by omega) _ (by omega) (by omega),ih (by omega) _ (by omega) (by omega),
      ih (by omega) _ (by omega) (by omega)]
    by_cases b : p= -(H:Int)-1+(t+1:Nat) ∨ p=(H:Int)+1-(t+1:Nat)
    · rw [decide_eq_true b]
      rcases b with b|b
      · rw [decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]
        rfl
      · rw [decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_true (by omega)]
        rfl
    · rw [decide_eq_false b,decide_eq_false (by omega),decide_eq_false (by omega),
        decide_eq_false (by omega)]
      rfl

def head2 (H t : Nat) := row H t (-1)
def center2 (H t : Nat) := row H t 0

theorem contact (H t : Nat) (ht : t≤H) :
    head2 H t = decide (t=H) ∧ row H t 1 = decide (t=H) ∧ center2 H t=false := by
  unfold head2 center2
  rw [fronts H t ht (-1) (by omega) (by omega),fronts H t ht 1 (by omega) (by omega),
    fronts H t ht 0 (by omega) (by omega)]
  by_cases e : t=H
  · simp only [decide_eq_true e, decide_eq_true (show (-1:Int)= -(H:Int)-1+t ∨ -1=(H:Int)+1-t by omega),
      decide_eq_true (show (1:Int)= -(H:Int)-1+t ∨ 1=(H:Int)+1-t by omega)]
    exact ⟨True.intro,True.intro,decide_eq_false (by omega)⟩
  · rw [decide_eq_false e]
    exact ⟨decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_false (by omega)⟩

theorem clear (H t : Nat) (ht : t≤H+1) : center2 H t=false := by
  by_cases k : t≤H
  · exact (contact H t k).2.2
  rw [show t=H+1 by omega]
  change rule (head2 H H) (center2 H H) (row H H 1) = false
  obtain ⟨p,q,r⟩ := contact H H (by omega)
  rw [p,q,r,decide_eq_true (by rfl)];rfl

/-- All pairs succeed on the entire prescribed interval. The seed here
depends on both the tested width and the interval length. -/
theorem all_pairs (N w : Nat) :
    ∃ H s, ∀ x y, s≤x → x<y → y<s+N → Lead (head2 H) (center2 H) w x y := by
  let H := 2*(N+w)+1
  let s := N+w+1
  refine ⟨H,s,?_⟩
  intro x y l r b
  unfold s at l b
  refine ⟨H-y,by unfold H;omega,by unfold H;omega,?_,?_,?_⟩
  · intro k hk
    rw [(contact H (x+k) (by unfold H at *;omega)).1,
        (contact H (y+k) (by unfold H at *;omega)).1,
        decide_eq_false (by unfold H at *;omega), decide_eq_false (by unfold H at *;omega)]
  · rw [(contact H (x+(H-y)) (by unfold H at *;omega)).1,
        (contact H (y+(H-y)) (by unfold H at *;omega)).1,
        decide_eq_false (by unfold H at *;omega),decide_eq_true (by unfold H at *;omega)]
    decide
  · intro k hk
    rw [clear H _ (by unfold H at *;omega),clear H _ (by unfold H at *;omega)]

end Ruliology.CellularAutomata.Rule30Orbit.Collision

namespace Ruliology.CellularAutomata.Rule30Orbit.Marked
open Rule30Jen Rule30Prize Cylinder Sight Budget Black
set_option maxHeartbeats 1000000

/-- Physical lags. Both starts have west and center black in one
specified residue class. There is no condition on the other starts. -/
def Covers (q r n s : Nat) (D : List Nat) :=
  ∀ x y, s≤x → x<y → y<s+4^n →
    x%q=r → y%q=r → allBlack orbit x → allBlack orbit y →
    Lead a center (4*n) x y → y-x ∈ D

theorem repeat_mark {T P : Nat} (per : ∀ t, T≤t → center (t+P)=center t)
    {u : Nat} (l : T≤u) (b : allBlack orbit u) (i : Nat) :
    allBlack orbit (u+i*P) := by
  have v : center (u+i*P)=true := (periodic_mul per i u l).trans b.2
  have z : center (u+1)=false := (legal _ b.2).trans (by rw [b.1]; rfl)
  have k : center (u+i*P+1)=false := by
    rw [show u+i*P+1=u+1+i*P by omega]
    exact (periodic_mul per i _ (by omega)).trans z
  have e : center (u+i*P+1) = !(orbit (u+i*P) 1) := legal _ v
  rw [k] at e
  refine ⟨?_,v⟩
  cases a : orbit (u+i*P) 1 with
  | false => rw [a] at e; contradiction
  | true => rfl

theorem bound {T P q : Nat} (hp : 0<P) (per : ∀ t, T≤t → center (t+P)=center t)
    (div : q ∣ P) {u : Nat} (l : T≤u) (b : allBlack orbit u)
    {n s : Nat} (large : 8≤4*n) {D : List Nat} (h : Covers q (u%q) n s D) :
    4^n ≤ u+P + budget (4*n)*(D.length+1)*P := by
  apply Classical.byContradiction
  intro bad
  let v := u+(s/P+1)*P
  have g : s ≤ v ∧ v≤s+u+P ∧ T≤v := by
    have eq := Nat.mod_add_div s P
    have sm := Nat.mod_lt s hp
    unfold v
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (s/P)]
    omega
  have m (i : Nat) : (v+i*P)%q=u%q ∧ allBlack orbit (v+i*P) := by
    rw [show v+i*P=u+(s/P+1+i)*P by unfold v;rw [Nat.add_mul (s/P+1) i P,Nat.add_assoc]]
    exact ⟨Cyclic.lift_mod div (Nat.add_mul_mod_self_right _ _ _),repeat_mark per l b _⟩
  let K := budget (4*n)*(D.length+1)
  have z : u+P+K*P<4^n := Nat.lt_of_not_ge bad
  have c : Cover v P (4*n) (K+1) (D.map (fun k => k/P)) := by
    intro i j ij hj t
    have lt := Nat.mul_lt_mul_of_pos_right ij hp
    have r := Nat.mul_le_mul_right P (Nat.le_of_lt_succ hj)
    have e := h (v+i*P) (v+j*P) (by omega) (by omega) (by omega)
      (m i).1 (m j).1 (m i).2 (m j).2 ((trace_iff large (by omega)).mp t)
    rw [Nat.add_sub_add_left,←Nat.sub_mul] at e
    exact List.mem_map.mpr ⟨_,e,Nat.mul_div_cancel _ hp⟩
  have a := Budget.bound hp (T:=v) (fun t ht => per t (by omega)) large c
  rw [List.length_map] at a
  exact Nat.not_succ_le_self K a

/-- Fix the residue before choosing either the scale or the window. -/
theorem dense (ep : EventuallyPeriodic center) (q : Nat) (hq : 0<q) :
    ∃ r M, r<q ∧ ∀ n, M<n → ∀ s D, Covers q r n s D → 2^n ≤ D.length := by
  obtain ⟨T,P,hp,per⟩ := ep
  obtain ⟨u,l,b⟩ := Residues.black_late T
  have g := Nat.mul_pos hq hp
  have d (t : Nat) (ht : T≤t) : center (t+q*P)=center t := periodic_mul per q _ ht
  refine ⟨u%q,24*564*(u+q*P+q*P),Nat.mod_lt u hq,fun n big s D h => ?_⟩
  exact Window.amplify g big (bound g d (Nat.dvd_mul_right q P) l b (by omega) h)

/-- The same observed age u may be fixed before the modulus.
In fact every sufficiently late 11 age works. -/
theorem anchored (ep : EventuallyPeriodic center) :
    ∃ T, ∀ u, T≤u → allBlack orbit u → ∀ q, 0<q → ∃ M,
      ∀ n, M<n → ∀ s D, Covers q (u%q) n s D → 2^n ≤ D.length := by
  obtain ⟨T,P,hp,per⟩ := ep
  refine ⟨T,fun u l b q hq => ?_⟩
  have g := Nat.mul_pos hq hp
  have d (t : Nat) (ht : T≤t) : center (t+q*P)=center t := periodic_mul per q _ ht
  refine ⟨24*564*(u+q*P+q*P),fun n big s D h => ?_⟩
  exact Window.amplify g big (bound g d (Nat.dvd_mul_right q P) l b (by omega) h)

theorem problem1_of_anchors
    (h : ∀ A, ∃ u q, A≤u ∧ allBlack orbit u ∧ 0<q ∧
      ∀ M, ∃ n s D, M<n ∧ Covers q (u%q) n s D ∧ D.length<2^n) : Problem1 := by
  intro ep
  obtain ⟨T,f⟩ := anchored ep
  obtain ⟨u,q,l,b,g,v⟩ := h T
  obtain ⟨M,k⟩ := f u l b q g
  obtain ⟨n,s,D,a,e,m⟩ := v M
  exact Nat.not_lt_of_ge (k n a s D e) m

theorem problem1_of_sparse {q : Nat} (hq : 0<q)
    (h : ∀ r, r<q → ∀ M, ∃ n s D, M<n ∧ Covers q r n s D ∧ D.length<2^n) :
    Problem1 := by
  intro ep
  obtain ⟨r,M,rq,f⟩ := dense ep q hq
  obtain ⟨n,s,D,k,e,l⟩ := h r rq M
  exact Nat.not_lt_of_ge (f n k s D e) l

end Ruliology.CellularAutomata.Rule30Orbit.Marked

namespace Ruliology.CellularAutomata.Rule30Orbit.Wave
open Rule30Jen Rule30Realization Cylinder
set_option maxHeartbeats 1800000

def deadline (m : Nat) := 8*m+2
def west (m i : Nat) : Int := -8*(m:Int)-3+4*i
def east (m i : Nat) : Int := 4*(m:Int)+3-2*i

variable (outside : Nat → Int → Bool)

def initial (m : Nat) (p : Int) :=
  if p=west m 0 then true
  else if west m 0<p ∧ p<east m 0 then Ring.row 0 p
  else if p=east m 0 then false else outside m p
def X (m t : Nat) (p : Int) := evol (initial outside m) t p
def A (m t : Nat) := X outside m t (-1)
def C (m t : Nat) := X outside m t 0

theorem exterior (m : Nat) (p : Int) (h : p<west m 0 ∨ east m 0<p) :
    initial outside m p=outside m p := by
  unfold initial
  unfold west east at *
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem tick (m t : Nat) (p : Int) :
    X outside m (t+1) p = rule (X outside m t (p-1)) (X outside m t p) (X outside m t (p+1)) := rfl

def Strip (m t : Nat) (l r : Int) :=
  X outside m t l ≠ Ring.row t l ∧ ∀ p, l<p → p<r → X outside m t p=Ring.row t p

theorem march {m t : Nat} {l r : Int} (h : Strip outside m t l r)
    (k : Nat) (far : l+2*k<r) : Strip outside m (t+k) (l+k) (r-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨ne,b⟩ := ih (by omega)
    rw [←Nat.add_assoc]
    constructor
    · rw [tick,Ring.full,show l+((k+1:Nat):Int)-1=l+k by omega,
        b (l+((k+1:Nat):Int)) (by omega) (by omega),
        b (l+((k+1:Nat):Int)+1) (by omega) (by omega)]
      exact (show ∀ x y a b : Bool, x≠y → rule x a b≠rule y a b by decide) _ _ _ _ ne
    · intro p a c
      rw [tick,Ring.full,b (p-1) (by omega) (by omega),b p (by omega) (by omega),
          b (p+1) (by omega) (by omega)]

private def two (a b c d e : Bool) := rule (rule a b c) (rule b c d) (rule c d e)
private def four (a b c d e f g h i : Bool) :=
  two (two a b c d e) (two b c d e f) (two c d e f g) (two d e f g h) (two e f g h i)

private theorem pair (m t : Nat) (p : Int) :
    X outside m (t+2) p = two (X outside m t (p-2)) (X outside m t (p-1)) (X outside m t p)
      (X outside m t (p+1)) (X outside m t (p+2)) := by
  rw [tick,tick,tick,tick]
  rw [show p-1-1=p-2 by omega,show p-1+1=p by omega,
    show p+1-1=p by omega,show p+1+1=p+2 by omega]
  rfl

private theorem quad (m t : Nat) (p : Int) :
    X outside m (t+4) p = four (X outside m t (p-4)) (X outside m t (p-3)) (X outside m t (p-2)) (X outside m t (p-1))
      (X outside m t p) (X outside m t (p+1)) (X outside m t (p+2)) (X outside m t (p+3)) (X outside m t (p+4)) := by
  rw [show t+4=t+2+2 by omega,pair,pair outside m t,pair outside m t,pair outside m t,pair outside m t,pair outside m t]
  unfold four
  simp only [Int.sub_eq_add_neg,Int.add_assoc]
  rw [show p+(-2+2)=p by omega,show p+(-1+1)=p by omega,show p+(1+ -1)=p by omega,show p+(2+ -2)=p by omega]; rfl

theorem pattern (m i : Nat) (z : Int) : Ring.row (4*i) (east m i+z) =
    decide (z%4=0) := by
  unfold Ring.row east
  by_cases k : i%2=0
  · rw [show 4*i%8=0 by omega,
        show (4*(m:Int)+3-2*i+z+1)%4=z%4 by omega]
    have t : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
    rcases t with h|h|h|h <;> rw [h] <;> decide
  · rw [show 4*i%8=4 by omega,
        show (4*(m:Int)+3-2*i+z+1)%4=(z+2)%4 by omega]
    have t : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
    rcases t with h|h|h|h
    · rw [show (z+2)%4=2 by omega,h];decide
    · rw [show (z+2)%4=3 by omega,h];decide
    · rw [show (z+2)%4=0 by omega,h];decide
    · rw [show (z+2)%4=1 by omega,h];decide

def Band (m i : Nat) :=
  Strip outside m (4*i) (west m i) (east m i) ∧ X outside m (4*i) (east m i)=false


theorem push {m i : Nat} (h : Band outside m i) (small : i<2*m) :
    Band outside m (i+1) := by
  let p := east m i
  have far : west m i+11<p := by unfold p east west; omega
  have u (z : Int) (a : -8≤z) (b : z<0) :
      X outside m (4*i) (p+z)=decide (z%4=0) := by
    rw [h.1.2 (p+z) (by omega) (by change p+z<p;omega)]
    exact pattern m i z
  have v : X outside m (4*i) p=false := h.2
  have f4 : X outside m (4*i+4) (p-4)=false := by
    rw [quad,
      show (p-4-4)=p+(-8) by omega,
      show (p-4-3)=p+(-7) by omega,
      show (p-4-2)=p+(-6) by omega,
      show (p-4-1)=p+(-5) by omega,
      show (p-4+1)=p+(-3) by omega,
      show (p-4+2)=p+(-2) by omega,
      show (p-4+3)=p+(-1) by omega,
      show (p-4+4)=p by omega,
      show (p-4)=p+(-4) by omega,
      u (-8) (by decide) (by decide),
      u (-7) (by decide) (by decide),
      u (-6) (by decide) (by decide),
      u (-5) (by decide) (by decide),
      u (-4) (by decide) (by decide),
      u (-3) (by decide) (by decide),
      u (-2) (by decide) (by decide),
      u (-1) (by decide) (by decide),v]
    decide
  have f3 : X outside m (4*i+4) (p-3)=false := by
    rw [quad,
      show (p-3-4)=p+(-7) by omega,
      show (p-3-3)=p+(-6) by omega,
      show (p-3-2)=p+(-5) by omega,
      show (p-3-1)=p+(-4) by omega,
      show (p-3+1)=p+(-2) by omega,
      show (p-3+2)=p+(-1) by omega,
      show (p-3+3)=p by omega,
      show (p-3+4)=p+1 by omega,
      show (p-3)=p+(-3) by omega,
      u (-7) (by decide) (by decide),
      u (-6) (by decide) (by decide),
      u (-5) (by decide) (by decide),
      u (-4) (by decide) (by decide),
      u (-3) (by decide) (by decide),
      u (-2) (by decide) (by decide),
      u (-1) (by decide) (by decide),v]
    exact (show ∀ a : Bool, four false false false true false false false false a = false by decide) _
  have f2 : X outside m (4*i+4) (p-2)=false := by
    rw [quad,
      show (p-2-4)=p+(-6) by omega,
      show (p-2-3)=p+(-5) by omega,
      show (p-2-2)=p+(-4) by omega,
      show (p-2-1)=p+(-3) by omega,
      show (p-2+1)=p+(-1) by omega,
      show (p-2+2)=p by omega,
      show (p-2+3)=p+1 by omega,
      show (p-2+4)=p+2 by omega,
      show (p-2)=p+(-2) by omega,
      u (-6) (by decide) (by decide),
      u (-5) (by decide) (by decide),
      u (-4) (by decide) (by decide),
      u (-3) (by decide) (by decide),
      u (-2) (by decide) (by decide),
      u (-1) (by decide) (by decide),v]
    exact (show ∀ a b : Bool, four false false true false false false false a b = false by decide) _ _
  have g : Strip outside m (4*i+4) (west m i+4) (p-4) := march outside h.1 4 (by change west m i+2*(4:Int)<p;omega)
  have a : west m (i+1)=west m i+4 := by unfold west;omega
  have b : east m (i+1)=p-2 := by unfold p east;omega
  unfold Band
  rw [a,b,show 4*(i+1)=4*i+4 by omega]
  refine ⟨⟨g.1,?_⟩,f2⟩
  intro q l r
  by_cases d : q<p-4
  · exact g.2 q l d
  have k (z : Int) : Ring.row (4*i+4) (p-2+z) = decide (z%4=0) := by
    rw [←b,show 4*i+4=4*(i+1) by omega];exact pattern m (i+1) z
  rcases (show q=p-4 ∨ q=p-3 by omega) with e|e
  · rw [e,f4,show p-4=p-2+(-2) by omega,k];decide
  · rw [e,f3,show p-3=p-2+(-1) by omega,k];decide

theorem band (m i : Nat) (l : i≤2*m) : Band outside m i := by
  induction i with
  | zero =>
    have q : west m 0<east m 0 := by unfold west east;omega
    have z : Ring.row 0 (west m 0)=false := by
      unfold Ring.row west
      rw [show (-8*(m:Int)-3+4*(0:Nat)+1)%4=2 by omega]
      decide
    change (initial outside m (west m 0)≠Ring.row 0 (west m 0) ∧
      ∀ p, west m 0<p → p<east m 0 → initial outside m p=Ring.row 0 p) ∧ initial outside m (east m 0)=false
    refine ⟨⟨by simp [initial,z],fun p x y => ?_⟩,by simp [initial,Int.ne_of_gt q]⟩
    rw [initial,ite_eq_right (by omega),ite_eq_left ⟨x,y⟩]
  | succ i ih => exact push outside (ih (by omega)) (by omega)


theorem before (m t : Nat) (lt : t<deadline m) (p : Int) (l : -1≤p) (r : p≤1) :
    X outside m t p = Ring.row t p := by
  unfold deadline at lt
  have b := band outside m (t/4) (by omega)
  have k := march outside b.1 (t%4) (by unfold west east;omega)
  rw [show 4*(t/4)+t%4=t by omega] at k
  exact k.2 p (by unfold west;omega) (by unfold east;omega)

theorem hit (m : Nat) :
    A outside m (deadline m)=true ∧ C outside m (deadline m)=false ∧ X outside m (deadline m) 1=true := by
  have b := band outside m (2*m) (by omega)
  rw [Band,show 4*(2*m)=8*m by omega,show east m (2*m)=3 by unfold east;omega,
    show west m (2*m)= -3 by unfold west;omega] at b
  have q := march outside b.1 2 (by decide)
  have k : (8*m+2)%8=2 := by omega
  have y : Ring.row (8*m+2) (-1)=false ∧ Ring.row (8*m+2) 0=false := by
    unfold Ring.row;rw [k];decide
  have s : X outside m (8*m+2) (-1)≠false := by rw [←y.1];exact q.1
  have z : X outside m (8*m+2) 0=false := (q.2 _ (by decide) (by decide)).trans y.2
  refine ⟨(show ∀ v : Bool, v≠false → v=true by decide) _ s,z,?_⟩
  unfold deadline
  rw [pair,b.1.2 (1-2) (by decide) (by decide),b.1.2 (1-1) (by decide) (by decide),
    b.1.2 1 (by decide) (by decide),b.1.2 (1+1) (by decide) (by decide),
    show (1:Int)+2=3 by decide,b.2]
  unfold Ring.row
  rw [show 8*m%8=0 by omega]
  decide

theorem center_through (m t : Nat) (l : t≤deadline m+1) : C outside m t=Ring.c t := by
  by_cases f : t<deadline m
  · exact before outside m t f _ (by decide) (by decide)
  obtain ⟨a,c,e⟩ := hit outside m
  have k : (deadline m)%8=2 := by unfold deadline;omega
  rcases (show t=deadline m ∨ t=deadline m+1 by omega) with b|b
  · rw [b,c];unfold Ring.c Ring.row;rw [k];decide
  rw [b]
  change rule (A outside m (deadline m)) (C outside m (deadline m)) (X outside m (deadline m) 1) = _
  rw [a,c,e]
  unfold Ring.c Ring.row
  rw [show (deadline m+1)%8=3 by omega]
  decide

theorem lead (m w x y : Nat) (lt : x<y) (mod : x%8=y%8)
    (l : deadline m<2*y) (r : y+w≤deadline m) :
    Lead (A outside m) (C outside m) w x y := by
  refine ⟨deadline m-y,by omega,by omega,?_,?_,?_⟩
  · intro k p
    unfold A
    rw [before outside m (x+k) (by omega) _ (by decide) (by decide),
        before outside m (y+k) (by omega) _ (by decide) (by decide)]
    unfold Ring.row
    rw [show (x+k)%8=(y+k)%8 by omega]
  · rw [show y+(deadline m-y)=deadline m by omega,(hit outside m).1]
    unfold A
    rw [before outside m _ (by omega) _ (by decide) (by decide)]
    unfold Ring.row
    rw [show (x+(deadline m-y))%8=2 by unfold deadline at *;omega]
    decide
  · intro k p
    rw [center_through outside _ _ (by omega),center_through outside _ _ (by omega)]
    unfold Ring.c Ring.row
    rw [show (x+k)%8=(y+k)%8 by omega]

theorem marked (m x : Nat) (l : x<deadline m) (z : x%8=1) :
    A outside m x=true ∧ C outside m x=true := by
  unfold A C
  rw [before outside _ _ l _ (by decide) (by decide),before outside _ _ l _ (by decide) (by decide)]
  unfold Ring.row
  rw [z];decide


/-- A single finite seed for a prescribed scale and q. All the lags
8q, 16q, ..., 8q * 2^n have a marked witness in the same window. -/
theorem grid (q n : Nat) (hq : 0<q) (big : 8*q<2^n) :
    ∃ m s, A outside m s=true ∧ C outside m s=true ∧
      ∀ k, 1≤k → k≤2^n → ∃ y, s<y ∧ y<s+4^n ∧ y-s=8*q*k ∧ y%q=s%q ∧
        A outside m y=true ∧ C outside m y=true ∧ Lead (A outside m) (C outside m) (4*n) s y := by
  let m := 2*(4^n+4*n)
  let s := 4*m+1
  have u : s+4^n+4*n≤deadline m := by unfold deadline s m;omega
  have z : s%8=1 := by unfold s m;omega
  have p := Nat.pow_pos (n:=n) (by decide : 0<4)
  obtain ⟨a,c⟩ := marked outside m s (by omega) z
  refine ⟨m,s,a,c,fun k l r => ?_⟩
  have b : 0<8*q*k := Nat.mul_pos (by omega) l
  have f : 8*q*k<4^n := by
    rw [show 4^n=2^n*2^n by rw [←Nat.mul_pow]]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ r)
      (Nat.mul_lt_mul_of_pos_right big (by omega))
  let y := s+8*q*k
  have g : y%8=s%8 := by unfold y;rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have h : y%q=s%q := by unfold y;rw [Nat.mul_right_comm,Nat.add_mul_mod_self_right]
  have t : y<s+4^n := by unfold y;omega
  have e : s<y := by unfold y;omega
  obtain ⟨a1,c1⟩ := marked outside m y (by omega) (g.trans z)
  have v : deadline m=2*s := by unfold deadline s;omega
  exact ⟨y,e,t,by unfold y;omega,h,a1,c1,lead outside m _ s y e g.symm (by omega) (by omega)⟩

/-- Copying the singleton outside the inserted interval preserves
both exterior regions for every subsequent tick. -/
theorem shadow (base : Nat → Nat) (m t : Nat) (p : Int)
    (h : p<west m 0-t ∨ east m 0+t<p) :
    X (fun i => cell (base i)) m t p=cell (base m+t) p := by
  induction t generalizing p with
  | zero => exact exterior (fun i => cell (base i)) m p (by omega)
  | succ t ih =>
    rw [tick,←Nat.add_assoc,cell,ih (p-1) (by omega),ih p (by omega),ih (p+1) (by omega)]

end Ruliology.CellularAutomata.Rule30Orbit.Wave
