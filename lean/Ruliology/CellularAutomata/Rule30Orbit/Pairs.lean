module

public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Orbit.Cones
public import Ruliology.CellularAutomata.Rule30Orbit.Eastern
public import Ruliology.CellularAutomata.Rule30Orbit.Placement
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Pairs

Study returns to recurrent words with prescribed preceding pairs. Use
phase, carry and spacing constraints to test which returns can coexist.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.DoubleGate
open Rule30Jen Rule30Prize Rule30CoincidentForks
set_option maxHeartbeats 1400000

def Z (u : Nat → Int → Bool) (n : Nat) := ∀ t, t ≤ n → u t ((n:Int)-t) = false

theorem cone {u : Nat → Int → Bool} (h : IsR30 u) {n : Nat}
    (a : Z u n) (b : ∀ t, t ≤ n → u t ((n:Int)+1-t) = false) :
    ∀ t, t ≤ n → ∀ j : Int, (t:Int)-n ≤ j → j ≤ (n:Int)+1-t → u t j = false := by
  have recu (d : Nat) : ∀ t, t+d=n → ∀ j : Int,
      (t:Int)-n ≤ j → j ≤ (n:Int)+1-t → u t j = false := by
    induction d with
    | zero =>
      intro t et j lo hi
      by_cases e : j=(n:Int)-t
      · rw [e]; exact a t (by omega)
      rw [show j=(n:Int)+1-t by omega];exact b t (by omega)
    | succ d ih =>
      intro t et
      have down (k : Nat) : ∀ j : Int, (t:Int)-n ≤ j → j+k=(n:Int)+1-t → u t j=false := by
        induction k using Nat.strongRecOn with
        | ind k prev =>
          intro j lo eq
          by_cases e : k=0
          · rw [show j=(n:Int)+1-t by omega]; exact b t (by omega)
          by_cases e' : k=1
          · rw [show j=(n:Int)-t by omega];exact a t (by omega)
          have q := ih (t+1) (by omega) (j+1) (by omega) (by omega)
          rw [h,show j+1-1=j by omega, prev (k-1) (by omega) (j+1) (by omega) (by omega),
              prev (k-2) (by omega) (j+1+1) (by omega) (by omega)] at q
          simpa [rule] using q
      exact fun j lo hi => down (((n:Int)+1-t-j).toNat) j lo (by omega)
  exact fun t ht => recu (n-t) t (by omega)

theorem close {u : Nat → Int → Bool} (h : IsR30 u) {n m : Nat}
    (a : Z u n) (b : Z u m) (gap : m=n+1 ∨ m=n+2) :
    ∀ t, t ≤ n → ∀ j : Int, (t:Int)-n ≤ j → j ≤ (n:Int)+1-t → u t j = false := by
  apply cone h a
  intro t ht
  rcases gap with r|r
  · rw [show (n:Int)+1-t=(m:Int)-t by omega];exact b t (by omega)
  have q:=b (t+1) (by omega)
  rw [h, show (m:Int)-↑(t+1)-1=(n:Int)-t by omega,
    show (m:Int)-↑(t+1)=(n:Int)+1-t by omega,a t ht,
    show (n:Int)+1-t+1=(m:Int)-t by omega,b t (by omega)] at q
  simpa [rule] using q

def Fork (u v : Nat → Int → Bool) (n : Nat) :=
  westFirstDiff u v 0 n ∧ eastFirstDiff u v 0 n ∧ ∀ i ≤ n+1, u i 0=v i 0

theorem gate {u v : Nat → Int → Bool} (hu : IsR30 u) (hv : IsR30 v) {n : Nat}
    (f : Fork u v n) : Z u n := by
  obtain ⟨e,g⟩:=coincident_fork_requires_white_and_live u v hu hv n f.1 f.2.1 f.2.2
  intro t ht
  by_cases z : t=n
  · subst t;simpa using e
  rw [← Int.natCast_sub (by omega : t≤n)]
  exact g t (by omega)

theorem pair {u v w : Nat → Int → Bool} (hu : IsR30 u) (hv : IsR30 v) (hw : IsR30 w)
    {n m : Nat} (a : Fork u v n) (b : Fork u w m) (gap : m=n+1 ∨ m=n+2) :
    (∀ j : Int, -(n:Int) ≤ j → j ≤ (n:Int)+1 → u 0 j=false) ∧
    (∀ t, t ≤ n → u t 0 = false) := by
  have z:=close hu (gate hu hv a) (gate hu hw b) gap
  exact ⟨fun j l r => z 0 (by omega) j (by omega) (by omega),
    fun t ht => z t ht 0 (by omega) (by omega)⟩


theorem gapThree {u : Nat → Int → Bool} (h : IsR30 u) {n : Nat}
    (a : Z u n) (b : Z u (n+3)) :
    ∀ t, t ≤ n → u t 0 = false := by
  have eq (i : Nat) (hi : i≤n+2) :
      u i ((n:Int)+1-i) = u i ((n:Int)+2-i) := by
    have q:=b (i+1) (by omega)
    rw [h, show (↑(n+3:Nat):Int)-↑(i+1)-1=(n:Int)+1-i by omega,
       show (↑(n+3:Nat):Int)-↑(i+1)=(n:Int)+2-i by omega,
       show (n:Int)+2-i+1=(↑(n+3:Nat):Int)-i by omega, b i (by omega)] at q
    exact (by decide : ∀ p q : Bool, rule p q false=false → p=q) _ _ q
  have left (i : Nat) (hi : i ≤ n) : u i ((n:Int)-1-i)=false := by
    have q:=eq (i+1) (by omega)
    rw [h,h,show (n:Int)+1-↑(i+1)=(n:Int)-i by omega,
      show (n:Int)+2-↑(i+1)=(n:Int)+1-i by omega,
      show (n:Int)-i-1=(n:Int)-1-i by omega,
      show (n:Int)-i+1=(n:Int)+1-i by omega,
      show (n:Int)+1-i-1=(n:Int)-i by omega,
      show (n:Int)+1-i+1=(n:Int)+2-i by omega,
      a i hi,eq i (by omega)] at q
    exact (by decide : ∀ p q : Bool, rule p false q=rule false q q → p=false) _ _ q
  intro t ht
  by_cases e : t=n
  · subst t;simpa using a n (by omega)
  have z : Z u (n-1) := by
    intro i hi
    rw [show (↑(n-1:Nat):Int)=(n:Int)-1 by omega];exact left i (by omega)
  exact cone h z (fun i hi => by
    rw [show (↑(n-1:Nat):Int)+1=(n:Int) by omega]
    exact a i (by omega)) t (by omega) 0 (by omega) (by omega)

def row (x t : Nat) (i : Int) := cell (x+t) i

theorem spacing {T p x y z n m : Nat} (hp : 0 < p)
    (per : ∀ t, T ≤ t → center (t+p)=center t) (old : T ≤ x)
    (a : Fork (row x) (row y) n) (b : Fork (row x) (row z) m)
    (wide : p ≤ n+1) (lt : n<m) : n+4 ≤ m := by
  apply Classical.byContradiction
  intro small
  have hx : IsR30 (row x) := singleton_shift_isR30 x
  have hz : ∀ i, i≤n → row x i 0=false := by
    by_cases e : m=n+3
    · subst m; exact gapThree hx (gate hx (singleton_shift_isR30 y) a)
        (gate hx (singleton_shift_isR30 z) b)
    exact (pair hx (singleton_shift_isR30 y) (singleton_shift_isR30 z) a b (by omega)).2
  apply center_not_eventually_constant
  refine ⟨x,false,?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i prev =>
    intro hi
    by_cases e : i≤x+n
    · have q := hz (i-x) (by omega)
      unfold row at q
      rw [show x+(i-x)=i by omega] at q
      exact q
    have q := per (i-p) (by omega)
    rw [show i-p+p=i by omega] at q
    exact q.trans (prev (i-p) (by omega) (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.DoubleGate

namespace Ruliology.CellularAutomata.Rule30Orbit.RangeCarry
open Rule30Jen

abbrev Row := Nat → Bool
abbrev Quad := Bool → Bool → Row
def Local (f : Row → Bool) (d : Nat) :=
  ∀ x y : Row, (∀ i, i ≤ d → x i = y i) → f x = f y
def Ends (x : Quad) (d : Nat) :=
  (∀ a b c i, 0 < i → x a b i = x c b i) ∧
  (∀ a b c i, i ≠ d → x a b i = x a c i)
def Mixed (f : Row → Bool) (d : Nat) :=
  ∃ x : Quad, Ends x d ∧
    xor (f (x false false)) (f (x true false)) ≠
    xor (f (x false true)) (f (x true true))
def tick (x : Row) (i : Nat) := rule (x i) (x (i+1)) (x (i+2))

def revRow (y : Row) (d : Nat) (i : Nat) : Bool :=
  if i < d then rule (y i) (revRow y d (i+1)) (revRow y d (i+2)) else false
termination_by d-i

private theorem dep (y z : Row) (d i : Nat)
    (h : ∀ j, i ≤ j → j < d → y j = z j) :
    revRow y d i = revRow z d i := by
  rw [revRow.eq_1 y d i, revRow.eq_1 z d i]
  split
  · rename_i p
    rw [h _ (Nat.le_refl _) p, dep y z d (i+1) (fun j hj => h j (by omega)),
      dep y z d (i+2) (fun j hj => h j (by omega))]
  · rfl
termination_by d-i

def lift (y : Row) (d i : Nat) : Bool :=
  if i = d+2 then y d else revRow y d i

theorem invert (y : Row) (d i : Nat) (h : i ≤ d) :
    tick (lift y d) i = y i := by
  unfold tick lift
  by_cases k : i = d
  · subst i
    simp only [ite_eq_right (show d ≠ d+2 by omega), ite_eq_right (show d+1 ≠ d+2 by omega),
      ite_true]
    rw [revRow.eq_1 y d d, revRow.eq_1 y d (d+1)]
    simp [rule, show ¬d+1 < d by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      revRow, ite_eq_left (by omega)]
    cases y i <;> cases revRow y d (i+1) <;> cases revRow y d (i+2) <;> rfl

theorem lift_ends {x : Quad} {d : Nat} (p : 0<d) (e : Ends x d) :
    Ends (fun a b => lift (x a b) d) (d+2) := by
  constructor
  · intro a b c i h
    simp only [lift]
    split
    · exact e.1 a b c d p
    · exact dep _ _ _ _ (fun j l _ => e.1 a b c j (by omega))
  · intro a b c i h
    simp only [lift]
    rw [ite_eq_right h, ite_eq_right h]
    exact dep _ _ _ _ (fun j _ l => e.2 a b c j (by omega))

theorem pull {f : Row → Bool} {d : Nat} (p : 0<d) (l : Local f d) (m : Mixed f d) :
    Local (f ∘ tick) (d+2) ∧ Mixed (f ∘ tick) (d+2) := by
  constructor
  · intro x y h
    apply l
    intro i j
    simp only [tick,h i (by omega),h (i+1) (by omega),h (i+2) (by omega)]
  obtain ⟨x,e,b⟩ := m
  refine ⟨_,lift_ends p e,?_⟩
  have k (a b : Bool) : (f ∘ tick) (lift (x a b) d) = f (x a b) :=
    l _ _ (invert _ _)
  simp only [k]
  exact b

def advance (f : Row → Bool) : Nat → Row → Bool
  | 0 => f
  | n+1 => advance f n ∘ tick

theorem grows {f : Row → Bool} {d : Nat} (p : 0<d) (l : Local f d) (m : Mixed f d)
    (n : Nat) : Local (advance f n) (d+2*n) ∧ Mixed (advance f n) (d+2*n) := by
  induction n with
  | zero => exact ⟨l,m⟩
  | succ n ih =>
    rw [show d+2*(n+1)=d+2*n+2 by omega]
    exact pull (by omega) ih.1 ih.2

theorem no_seam {f : Row → Bool} {d : Nat} (m : Mixed f d)
    (a b : Row → Bool)
    (l : ∀ x y : Row, (∀ i, i ≠ d → x i = y i) → a x = a y)
    (r : ∀ x y : Row, (∀ i, 0 < i → x i = y i) → b x = b y) :
    ¬∀ x, f x = xor (a x) (b x) := by
  intro h
  obtain ⟨x,e,c⟩ := m
  apply c
  have ha (v : Bool) : a (x v true) = a (x v false) := l _ _ (e.2 _ _ _)
  have hb (v : Bool) : b (x true v) = b (x false v) := r _ _ (e.1 _ _ _)
  simp only [h,ha,hb]
  cases a (x false false) <;> cases a (x true false) <;> cases b (x false false) <;>
    cases b (x false true) <;> rfl


theorem no_flux {f : Row → Bool} {d n : Nat}
    (p : 0<d) (l : Local f d) (m : Mixed f d) (q : 0<n)
    (g : Row → Bool) (lg : Local g (d+2*n-1)) :
    ¬∀ x, advance f n x = xor (xor (f (fun i => x (i+n))) (g x))
      (g (fun i => x (i+1))) := by
  apply no_seam (grows p l m n).2
  · intro x y h
    have u : f (fun i => x (i+n)) = f (fun i => y (i+n)) :=
      l _ _ (fun i b => h _ (by omega))
    rw [u, lg x y (fun i b => h _ (by omega))]
  · intro x y h
    exact lg _ _ (fun i _ => h _ (by omega))

def back (y : Row) (d : Nat) : Nat → Row
  | 0 => y
  | n+1 => lift (back y d n) (d+2*n)

private theorem blank (x : Row) (k d : Nat) (p : k≤d)
    (u : ∀ i, k≤i → i<d → x i = false)
    (i : Nat) (b : k ≤ i) : revRow x d i = false := by
  rw [revRow]
  split
  · rename_i r
    rw [u i b r, blank x k d p u (i+1) (by omega), blank x k d p u (i+2) (by omega)]
    rfl
  · rfl
termination_by d-i

theorem corridor (y : Row) (d n i : Nat) (a : d ≤ i) (b : i < d+2*n) :
    back y d n i = false := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [back,lift,ite_eq_right (by omega)]
    exact blank _ _ _ (by omega) ih _ a

private theorem shrink {t s : Nat} {z : Int}
    (w : ∀ i : Int, z-s ≤ i → i ≤ z+s → cell t i = false) :
    cell (t+s) z = false := by
  induction s generalizing z with
  | zero => exact w _ (by omega) (by omega)
  | succ s ih =>
    rw [← Nat.add_assoc,cell,ih (z:=z-1) (fun i a b => w _ (by omega) (by omega)),
      ih (z:=z) (fun i a b => w _ (by omega) (by omega)),
      ih (z:=z+1) (fun i a b => w _ (by omega) (by omega))]
    rfl

open Rule30Prize

/-- The target at age t+n begins at site +1. No canonical lift can be
present at time t if it would whiten a full period starting there. -/
theorem no_canonical {T P t d n : Nat} (p : 0<P)
    (h : ∀ i, T ≤ i → center (i+P) = center i) (a : T ≤ t) (q : d+P ≤ n)
    (y : Row) :
    ¬∀ i : Nat, i ≤ d+2*n → cell t (1-(n:Int)+i) = back y d n i := by
  intro m
  have w (s : Nat) (r : s < P) : center (t+s) = false := by
    apply shrink
    intro i b c
    let j := (i-1+n).toNat
    have e : i = 1-(n:Int)+j := by unfold j; omega
    rw [e,m _ (by omega)]
    exact corridor y d n j (by omega) (by omega)
  apply center_not_eventually_constant
  refine ⟨t,false,?_⟩
  intro i b
  suffices z : ∀ k : Nat, center (t+k) = false by
    exact (show center i = center (t+(i-t)) by rw [Nat.add_sub_of_le b]).trans (z _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases r : k < P
    · exact w k r
    rw [show t+k=t+(k-P)+P by omega,h _ (by omega)]
    exact ih _ (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.RangeCarry

namespace Ruliology.CellularAutomata.Rule30Orbit.Switch
open Rule30Jen Rule30Prize Rule30MaskedJen
set_option maxHeartbeats 2000000

def Hit (x y i k : Nat) : Prop :=
  (∀ j, j ≤ k → ∀ d : Nat, d ≤ i → cell (x+j) d = cell (y+j) d) ∧
  (∀ j, j < k → orCol i (x+j) = orCol i (y+j)) ∧
  orCol i (x+k) ≠ orCol i (y+k)

theorem white {x y i k : Nat} (z : Hit x y i k) :
    cell (x+k) i = false ∧ cell (y+k) i = false ∧
    cell (x+k) ((i:Int)+1) ≠ cell (y+k) ((i:Int)+1) :=
  (by decide : ∀ a b c d : Bool, a=c → (a || b) ≠ (c || d) →
    a=false ∧ c=false ∧ b≠d) _ _ _ _ (z.1 k (by omega) i (by omega)) z.2.2

theorem unique {x y i k l : Nat} (z : Hit x y i k) (w : Hit x y i l) : k=l := by
  by_cases a : k<l
  · exact False.elim (z.2.2 (w.2.1 k a))
  by_cases b : l<k
  · exact False.elim (w.2.2 (z.2.1 l b))
  omega

private theorem first {P : Nat → Prop} {t : Nat} (a : ¬ ∀ k, k<t → P k) :
    ∃ k, k<t ∧ (∀ j, j<k → P j) ∧ ¬ P k := by
  induction t with
  | zero => exact False.elim (a (by intros;omega))
  | succ t ih =>
    by_cases s : ∀ j, j<t → P j
    · refine ⟨t,by omega,s,fun v => a (fun j b => ?_)⟩
      by_cases e : j=t
      · rwa [e]
      exact s j (by omega)
    obtain ⟨k,b,c,d⟩ := ih s
    exact ⟨k,by omega,c,d⟩

theorem start {x y : Nat} (lt : x<y)
    (c : ∀ t, t≤y → cell (x+t) 0=cell (y+t) 0) :
    ∃ m, m<y ∧ Hit x y 0 m := by
  obtain ⟨m,b,a,d⟩ := first (P:=fun t => orCol 0 (x+t)=orCol 0 (y+t)) (t:=y)
    (fun v => window_jen lt c v)
  exact ⟨m,b,fun j u i z => by rw [show i=0 by omega];exact c j (by omega),a,d⟩

theorem next {x y i k : Nat} (z : Hit x y i k)
    (e : cell x ((i:Int)+1)=cell y ((i:Int)+1)) :
    ∃ l, l<k ∧ Hit x y (i+1) l := by
  have same (j : Nat) (u : j≤k)
      (a : ∀ t, t<j → orCol ((i:Int)+1) (x+t)=orCol ((i:Int)+1) (y+t)) :
      cell (x+j) ((i:Int)+1)=cell (y+j) ((i:Int)+1) := by
    induction j with
    | zero => exact e
    | succ j ih =>
      have q := a j (by omega)
      unfold orCol at q
      rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell,Int.add_sub_cancel,
        z.1 j (by omega) i (by omega)]
      exact congrArg (xor (cell (y+j) i)) q
  obtain ⟨l,b,a,d⟩ := first (P:=fun j => orCol ((i:Int)+1) (x+j)=orCol ((i:Int)+1) (y+j))
    (t:=k) (fun v => (white z).2.2 (same k (by omega) v))
  refine ⟨l,b,fun j u t r => ?_,?_,?_⟩
  · by_cases h : t≤i
    · exact z.1 j (by omega) t h
    rw [show (t:Int)=i+1 by omega]
    exact same j (by omega) (fun w f => a w (by omega))
  · simpa using a
  · simpa using d

theorem chain {x y i m : Nat} (s : Hit x y 0 m)
    (e : ∀ d : Nat, d≤i → cell x d=cell y d) :
    ∃ k, k+i≤m ∧ Hit x y i k := by
  induction i with
  | zero => exact ⟨m,by omega,s⟩
  | succ i ih =>
    obtain ⟨k,b,z⟩ := ih (fun d u => e d (by omega))
    obtain ⟨l,c,w⟩ := next z (by simpa using e (i+1) (by omega))
    exact ⟨l,by omega,w⟩

def mirror (t i : Nat) := xor (cell t (-(i:Int)-1)) (cell t ((i:Int)+1))

theorem switch {x y i m k : Nat} (s : Hit x y 0 m) (z : Hit x y i k)
    (c : cell (x+(m+1)) 0=cell (y+(m+1)) 0) :
    k+i≤m ∧ (mirror (x+k) i ≠ mirror (y+k) i ↔ k+i<m) := by
  obtain ⟨r,u,v⟩ := chain (i:=i) s (fun d b => z.1 0 (by omega) d b)
  have := unique v z
  have eq := determine (i:=0) (t₁:=x) (t₂:=y) m
    (fun j h => s.1 j h 0 (by omega)) s.2.1
  have edge (n : Nat) (a : n≤m) :
      cell (x+(m-n)) (-(n:Int)-1) ≠ cell (y+(m-n)) (-(n:Int)-1) := by
    induction n with
    | zero =>
      have h := s.2.2
      simp only [Int.natCast_zero,Int.neg_zero,Nat.sub_zero]
      rw [cell_left,cell_left (y+m),Nat.add_assoc,Nat.add_assoc,c]
      exact (by decide : ∀ a b d : Bool, b≠d → xor a b≠xor a d) _ _ _ h
    | succ n ih =>
      have o := (eq (n+1) (m-(n+1)) (by omega)).1
      have p := (eq n (m-(n+1)) (by omega)).1
      rw [cell_left,cell_left (y+_),Nat.add_assoc,Nat.add_assoc,
          show m-(n+1)+1=m-n by omega,
          show -(↑(n+1:Nat):Int)=0-↑(n+1:Nat) by omega,
          show (0:Int)-↑(n+1:Nat)+1=0-n by omega,o,p,
          show (0:Int)-↑(n+1:Nat)= -(n:Int)-1 by omega]
      exact (by decide : ∀ a b d : Bool, a≠b → xor a d≠xor b d) _ _ _ (ih (by omega))
  refine ⟨by omega,?_⟩
  unfold mirror
  by_cases b : k+i<m
  · have h := (eq (i+1) k (by omega)).1
    rw [show -(i:Int)-1=0-↑(i+1:Nat) by omega,h]
    exact iff_of_true ((by decide : ∀ a b d : Bool, b≠d → xor a b≠xor a d)
      _ _ _ (white z).2.2) b
  have f := edge i (by omega)
  rw [show m-i=k by omega] at f
  exact iff_of_false (fun g => g ((by decide : ∀ a b d e : Bool, a≠d → b≠e →
    xor a b=xor d e) _ _ _ _ f (white z).2.2)) b


theorem order {x y i j k l : Nat} (a : Hit x y i k) (b : Hit x y j l)
    (ij : i≤j) : l+j≤k+i := by
  induction j generalizing l with
  | zero =>
    have eq := unique (show Hit x y 0 k by rwa [show i=0 by omega] at a) b
    omega
  | succ j ih =>
    by_cases h : i=j+1
    · subst i
      have := unique a b
      omega
    have upper : ∀ d : Nat, d≤j → cell x d=cell y d := fun d u => b.1 0 (by omega) d (by omega)
    have down (q : Nat) (iq : i≤q) (qj : q≤j) : ∃ r, Hit x y q r := by
      induction q with
      | zero => exact ⟨k,by rwa [show i=0 by omega] at a⟩
      | succ q ind =>
        by_cases e : i=q+1
        · exact ⟨k,by rwa [e] at a⟩
        obtain ⟨r,w⟩ := ind (by omega) (by omega)
        obtain ⟨s,_,t⟩ := next w (by simpa using upper (q+1) (by omega))
        exact ⟨s,t⟩
    obtain ⟨r,w⟩ := down j (by omega) (by omega)
    obtain ⟨s,d,t⟩ := next w (by simpa using b.1 0 (by omega) (j+1) (by omega))
    have := unique t b
    have := ih w (by omega)
    omega

theorem persists {x y i j k l m : Nat} (s : Hit x y 0 m)
    (c : cell (x+(m+1)) 0=cell (y+(m+1)) 0)
    (a : Hit x y i k) (b : Hit x y j l) (ij : i≤j)
    (d : mirror (x+k) i ≠ mirror (y+k) i) :
    mirror (x+l) j ≠ mirror (y+l) j :=
  (switch s b c).2.mpr (Nat.lt_of_le_of_lt (order a b ij) ((switch s a c).2.mp d))

/-- If timing is still exact at radius i, all earlier hit sites are
white on the same diagonal. This is a necessary condition for cancellation. -/
theorem diagonal {x y i k m : Nat} (s : Hit x y 0 m) (z : Hit x y i k)
    (c : cell (x+(m+1)) 0=cell (y+(m+1)) 0)
    (d : mirror (x+k) i = mirror (y+k) i) :
    ∀ j, j≤i → Hit x y j (m-j) ∧ cell (x+(m-j)) j=false := by
  intro j b
  obtain ⟨r,u,v⟩ := chain (i:=j) s (fun p l => z.1 0 (by omega) p (by omega))
  have := order v z b
  have f : ¬ k+i<m := fun a => (switch s z c).2.mpr a d
  rw [show m-j=r by omega]
  exact ⟨v,(white v).1⟩

/-- Every pair of sufficiently late aligned starts sharing an eastern
prefix has the ordered crossings. Initial visits may be restricted to
a locked word, but there is no return assertion at the later crossings. -/
theorem aligned {T P x y n : Nat}
    (clock : ∀ t, T≤t → center (t+P)=center t)
    (old : T≤x) (lt : x<y) (dv : P ∣ y-x)
    (e : ∀ d : Nat, 0<d → d≤n → cell x d=cell y d) :
    ∃ m, m<y ∧ Hit x y 0 m ∧ ∀ i, i≤n → ∃ k, k+i≤m ∧ Hit x y i k ∧
      (mirror (x+k) i ≠ mirror (y+k) i ↔ k+i<m) := by
  obtain ⟨a,f⟩ := dv
  have eq (t : Nat) : cell (x+t) 0=cell (y+t) 0 := by
    rw [Nat.mul_comm] at f
    rw [show y+t=x+t+a*P by omega]
    exact (periodic_mul clock a _ (by omega)).symm
  obtain ⟨m,b,s⟩ := start lt (fun t _ => eq t)
  refine ⟨m,b,s,fun i h => ?_⟩
  obtain ⟨k,u,z⟩ := chain (i:=i) s (by
    intro d w
    by_cases p : d=0
    · subst d; exact eq 0
    exact e d (by omega) (by omega))
  exact ⟨k,u,z,(switch s z (eq (m+1))).2⟩

end Ruliology.CellularAutomata.Rule30Orbit.Switch

namespace Ruliology.CellularAutomata.Rule30Orbit.WhiteRay
open Rule30Jen Rule30Prize Rule30Diagonals Rule30AgeEightInverse Rule30TwoSidedInverse
open Rule30Realization (seed evol evol_seed)
set_option maxHeartbeats 2000000

private theorem left {t : Nat} (ht : 8≤t) :
    cell t (-(t:Int)+4)=true ∧
    cell t (-(t:Int)+5)=cell t (-(t:Int)+6) ∧
    cell t (-(t:Int)+7)=false := by
  let v := band (cell t) (-(t:Int)) 8
  have good : EdgeGood8 v=true := by
    have h := good8_of_age (x:=seed) (lo:=0) (by rfl)
      (fun p hp => by simp [seed];omega) t ht
    rw [show evol seed t=cell t from funext (evol_seed t),Int.zero_sub] at h
    exact h
  have bits (j : Nat) (b : j≤7) : cell t (-(t:Int)+j)=v.testBit (7-j) := by
    unfold v
    rw [testBit_band_lt _ _ _ _ (by omega)]
    congr 1
    omega
  simp only [EdgeGood8,Bool.or_eq_true,beq_iff_eq] at good
  change cell t (-(t:Int)+↑(4:Nat))=true ∧
    cell t (-(t:Int)+↑(5:Nat))=cell t (-(t:Int)+↑(6:Nat)) ∧
    cell t (-(t:Int)+↑(7:Nat))=false
  rw [bits 4 (by decide),bits 5 (by decide),bits 6 (by decide),bits 7 (by decide)]
  rcases good with h|h <;> rw [h] <;> decide

private theorem flip {t : Nat} (ht : 8≤t) :
    cell (t+1) (-(↑(t+1:Nat):Int)+6) = !(cell t (-(t:Int)+6)) := by
  obtain ⟨a,b,_⟩ := left ht
  rw [cell,show -(↑(t+1:Nat):Int)+6-1= -(t:Int)+4 by omega,
    show -(↑(t+1:Nat):Int)+6+1= -(t:Int)+6 by omega,
    show -(↑(t+1:Nat):Int)+6= -(t:Int)+5 by omega,a,b]
  exact (by decide : ∀ b, rule true b b = !b) _

/-- One diagonal of white sites need not give a white cone, even
arbitrarily late and deep in the strict eastern half of the singleton.
At every other layer its two western neighbors are both black. -/
theorem alternating (A B L : Nat) :
    ∃ q n : Nat, A≤q ∧ B+L+2<n ∧ n+B<q ∧
      ∀ j, j≤L →
        cell (q+j) ((n:Int)-j)=false ∧
        cell (q+j) ((n:Int)-j-1)=decide (j%2=0) ∧
        cell (q+j) ((n:Int)-j-2)=decide (j%2=0) := by
  obtain ⟨u,b,v⟩ : ∃ u, B+8≤u ∧ cell u (-(u:Int)+6)=true := by
    let t := B+8
    cases h : cell t (-(t:Int)+6) with
    | true => exact ⟨t,Nat.le_refl _,h⟩
    | false =>
      exact ⟨t+1,by unfold t;omega,by rw [flip (by unfold t;omega),h];rfl⟩
  have alt (j : Nat) : cell (u+j) (-(↑(u+j:Nat):Int)+6)=decide (j%2=0) := by
    induction j with
    | zero => exact v
    | succ j ih =>
      rw [←Nat.add_assoc,flip (by omega),ih]
      by_cases h : j%2=0
      · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
      rw [decide_eq_false h,decide_eq_true (by omega)];rfl
  let M := 2^(2*(u+L))
  let a := A+B+L+u+1
  let q := u+M*a
  let n := q-2*u+7
  have big : A+B+L+2*u+1≤q := by
    have h := Nat.le_mul_of_pos_left a (Nat.two_pow_pos (2*(u+L)))
    unfold q M; unfold a at *;omega
  refine ⟨q,n,by omega,by unfold n;omega,by unfold n;omega,?_⟩
  intro j l
  have per : (q+j)%2^(2*(u+j))=(u+j)%2^(2*(u+j)) := by
    have div := Nat.pow_dvd_pow 2 (show 2*(u+j)≤2*(u+L) by omega)
    have qj : q+j=u+j+2^(2*(u+L))*a := by unfold q M;omega
    rw [qj,←Nat.mod_mod_of_dvd _ div,Nat.add_mul_mod_self_left,Nat.mod_mod_of_dvd _ div]
  have cp (k : Nat) (hk : k≤2) :
      cell (q+j) ((n:Int)-j-k)=cell (u+j) (-(↑(u+j:Nat):Int)+(7-k:Nat)) := by
    rw [show (n:Int)-j-k= ↑(q+j:Nat)-2*(↑(u+j:Nat):Int)+(7-k:Nat) by unfold n;omega]
    exact Placement.copy per _ (by omega)
  obtain ⟨_,eq,white⟩ := left (show 8≤u+j by omega)
  exact ⟨by simpa using (cp 0 (by decide)).trans white,(cp 1 (by decide)).trans (alt j),
    (cp 2 (by decide)).trans (eq.trans (alt j))⟩

end Ruliology.CellularAutomata.Rule30Orbit.WhiteRay

namespace Ruliology.CellularAutomata.Rule30Orbit.MarkedFork
open Rule30Jen Rule30Prize Coupling Sight Flux Phase LocalEvent WestTree
set_option maxHeartbeats 3000000

/-- Every G consecutive ages after A have an occurrence of the given B-bit strict east prefix. -/
def Returns (w B G A : Nat) := ∀ t, A≤t → ∃ i, i<G ∧ East w (t+i) B

/-- For a given history pair, a gate at N within G ticks and a first spatial difference
somewhere in the G new cells. The same pair has the full two-sided cancellation. -/
def Branch (w B G N h p x : Nat) :=
  0<p ∧ h ∣ p ∧ East w x B ∧ East w (x+p) B ∧ East x (x+p) N ∧
  ∃ n d k, N≤n ∧ n<N+G ∧ d≤2^(N-B)*G*h+G ∧ TwoSided x (x+p) 0 n d ∧
    k<G ∧ Gate x (x+p) N k ∧ First x (x+p) N (k+1)

private theorem near {w B G A h T : Nat} (r : Returns w B G A)
    (hp : 0<h) (q : Regular h T) (b : T≤A) (m : Nat) :
    ∃ x y n d, A≤x ∧ x<y ∧ h ∣ y-x ∧ y-x≤2^m*G*h ∧ East w x B ∧
      B+m≤n ∧ d≤2^m*G*h+G ∧ TwoSided x y 0 n d := by
  let M := 2^m*G
  let K := M*h+G
  have ne : ¬EventuallyPeriodic a := fun s =>
    not_adjacent (-1) s (show EventuallyPeriodic center from ⟨T,h,hp,q⟩)
  obtain ⟨t,l,distinct⟩ := Cluster.distinct ne A K
  have f (i : Nat) := r (t+i*h) (by omega)
  let s := fun i => Classical.choose (f i)
  have g (i : Nat) : s i<G ∧ East w (t+i*h+s i) B := Classical.choose_spec (f i)
  let bits := fun i j => E (t+i*h+s i) (B+j+1) 0
  let c := fun i => Rule30LeftUnbounded.code (bits i) m
  have bound (i : Nat) : c i < 2^m := Rule30LeftUnbounded.code_lt _ _
  let z := fun i => 2^m*s i+c i
  have coll : ∃ i j, i<j ∧ j≤M ∧ z i=z j := by
    apply Classical.byContradiction
    intro bad
    have u := Rule30LeftUnbounded.pigeonhole M (M+1) z (fun i _ => by
      have v := Nat.mul_le_mul_left (2^m) (g i).1
      rw [Nat.mul_succ] at v
      unfold z M
      have := bound i
      omega) (fun i j a b e => by
        rcases Nat.lt_trichotomy i j with v|v|v
        · exact False.elim (bad ⟨i,j,v,by omega,e⟩)
        · exact v
        · exact False.elim (bad ⟨j,i,v,by omega,e.symm⟩))
    omega
  obtain ⟨i,j,u,v,e⟩ := coll
  unfold z at e
  have ss := congrArg (fun n => n/(2^m)) e
  have cc := congrArg (fun n => n%(2^m)) e
  simp only [Nat.mul_add_div (Nat.two_pow_pos m),Nat.div_eq_of_lt (bound _),Nat.add_zero] at ss
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (bound _)] at cc
  have lt := Nat.mul_lt_mul_of_pos_right u hp
  have hi := Nat.mul_le_mul_right h v
  let x := t+i*h+s i
  let y := t+j*h+s j
  have eq : East x y (B+m) := by
    intro k d
    by_cases a : k<B
    · exact ((g i).2 k a).symm.trans ((g j).2 k a)
    have h0 := Rule30LeftUnbounded.code_inj (bits i) (bits j) m cc (k-B) (by omega)
    unfold bits at h0
    rwa [Nat.add_sub_cancel' (by omega : B≤k)] at h0
  have lm : A≤x ∧ x<y ∧ y-x≤M*h := by unfold x y; omega
  have modEq : x%h=y%h := by
    unfold x y
    rw [ss,Nat.add_right_comm t (i*h), Nat.add_right_comm t (j*h),
      Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
  obtain ⟨n,d,k,z⟩ := Short.collision lm.2.1 (aligned q (by omega) (by omega) modEq rfl) eq
  refine ⟨x,y,n,d,lm.1,lm.2.1,⟨j-i,?_⟩,lm.2.2,(g i).2,k,?_,z⟩
  · rw [Nat.mul_comm h,Nat.sub_mul];unfold x y;omega
  apply Classical.byContradiction
  intro no
  apply distinct (j*h+s j) (y-x)
  have := (g j).1
  have k0 : K<d := Nat.lt_of_not_ge no
  refine ⟨by omega,by unfold x y;omega,by unfold K;omega,fun a c => ?_⟩
  rw [show t+(j*h+s j)-(y-x)=x by unfold x y;omega,show t+(j*h+s j)=y by unfold y;omega]
  exact z.2.2.1.1 a (by omega)


/-- A finite collision can be moved to a visit strictly less than G ticks
before the first loss at N. This step uses the mark only on the first row. -/
theorem localize {w B G x y N n d : Nat}
    (r : ∀ t, Gate x y N t → ∃ j, j≤t ∧ t<j+G ∧ East w (x+j) B)
    (u : x<y) (s : Same x y)
    (p : 0<N) (b : B≤N) (c : N≤n) (z : TwoSided x y 0 n d) :
    ∃ j n' d' k, j≤d ∧ East w (x+j) B ∧ East w (y+j) B ∧ East (x+j) (y+j) N ∧
      N≤n' ∧ n'<N+G ∧ j+d'=d ∧ TwoSided (x+j) (y+j) 0 n' d' ∧
      k<G ∧ Gate (x+j) (y+j) N k ∧ First (x+j) (y+j) N (k+1) := by
  obtain ⟨f,h,a,e⟩ := z.2.2.2.2.2.2
  have v := (a N c).2.1
  have g := (a N c).2.2
  have first := (e (N-1) (by omega)).2
  rw [Nat.sub_add_cancel p] at first
  obtain ⟨j,jl,ju,jm⟩ := r (f N) g
  have agree : East (x+j) (y+j) N := fun i t => g.1 (i+1) (by omega) j jl
  have sm : Same (x+j) (y+j) := fun i => by rw [Nat.add_assoc,Nat.add_assoc,s]
  obtain ⟨n',d',low,Z⟩ := Short.collision (by omega) sm agree
  let k := f N-j
  have jk : j+k=f N := by unfold k;omega
  have gate : Gate (x+j) (y+j) N k := by
    refine ⟨fun i u r l => ?_,?_⟩
    · unfold E;rw [Nat.add_assoc,Nat.add_assoc]; exact g.1 _ u _ (by omega)
    unfold E;rw [Nat.add_assoc,Nat.add_assoc,jk]; exact g.2
  have hit : First (x+j) (y+j) N (k+1) := by
    refine ⟨fun i t => gate.1 N (by omega) i (by omega),?_⟩
    unfold E;rw [Nat.add_assoc,Nat.add_assoc,←Nat.add_assoc j k 1,jk]; exact first.2
  refine ⟨j,n',d',k,by omega,jm,fun i t => (jm i t).trans (agree i (by omega)),agree,
    low,?_,?_,Z,by omega,gate,hit⟩
  · obtain ⟨F,H,L,Q⟩ := Z.2.2.2.2.2.2
    have upper (i : Nat) (hi : N+i≤n') : i≤F N := by
      have go (r : Nat) (hr : N+r≤n') : F (N+r)+r≤F N := by
        induction r with
        | zero => simp
        | succ r ih =>
          have := (Q (N+r) (by omega)).1
          rw [←Nat.add_assoc N r 1];have := ih (by omega);omega
      have := go i hi;omega
    have lo := upper (n'-N) (by omega)
    have hi : F N≤k := by
      by_cases a : F N≤k
      · exact a
      exact False.elim (hit.2 ((L N low).2.2.1 N (by omega) (k+1) (by omega)))
    omega
  · rcases Nat.lt_trichotomy (j+d') d with w|w|w
    · have H := z.2.2.1.1 (j+d') w
      rw [←Nat.add_assoc,←Nat.add_assoc] at H
      exact False.elim (Z.2.2.1.2 H)
    · exact w
    have H := Z.2.2.1.1 (d-j) (by omega)
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_sub_cancel' (by omega : j≤d)] at H
    exact False.elim (z.2.2.1.2 H)


private theorem stabilize {Q : Nat → Nat → Prop} (k : Nat)
    (all : ∀ A, ∃ p x, p≤k ∧ A≤x ∧ Q p x) :
    ∃ p, p≤k ∧ ∀ A, ∃ x, A≤x ∧ Q p x := by
  induction k with
  | zero =>
    refine ⟨0,by omega,fun A => ?_⟩
    obtain ⟨p,x,e,l,z⟩ := all A
    exact ⟨x,l,show p=0 by omega ▸ z⟩
  | succ k ih =>
    by_cases b : ∀ A, ∃ x, A≤x ∧ Q (k+1) x
    · exact ⟨_,Nat.le_refl _,b⟩
    obtain ⟨B,z⟩ := Classical.not_forall.mp b
    obtain ⟨p,l,f⟩ := ih (fun A => by
      obtain ⟨p,x,g,v,s⟩ := all (A+B)
      by_cases u : p=k+1
      · subst p;exact False.elim (z ⟨x,by omega,s⟩)
      exact ⟨p,x,by omega,by omega,s⟩)
    exact ⟨p,by omega,f⟩

/-- Every bounded-gap prefix has recurrent right branches in every G consecutive
new sites, with fixed phase-aligned lag and bounded two-sided impact time. -/
theorem recurrent {w B G A h T N : Nat} (r : Returns w B G A)
    (hp : 0<h) (q : Regular h T) (p : 0<N) (fit : B≤N) :
    ∃ lag, lag≤2^(N-B)*G*h ∧ ∀ L, ∃ x, L≤x ∧ Branch w B G N h lag x := by
  apply stabilize
  intro L
  have r' : Returns w B G (L+T+A) := fun t l => r t (by omega)
  obtain ⟨x,y,n,d,old,lt,dv,bd,m,lo,hi,z⟩ := near r' hp q (by omega : T≤L+T+A) (N-B)
  have same : Same x y := by
    obtain ⟨k,e⟩ := dv
    apply aligned q (by omega) (by omega) rfl
    rw [show y=x+k*h by rw [Nat.mul_comm k];omega,Nat.add_mul_mod_self_right]
  have mark (t : Nat) (_ : Gate x y N t) : ∃ j, j≤t ∧ t<j+G ∧ East w (x+j) B := by
    by_cases early : t<G
    · exact ⟨0,by omega,by omega,m⟩
    obtain ⟨i,a,o⟩ := r' (x+(t+1-G)) (by omega)
    rw [Nat.add_assoc] at o
    exact ⟨t+1-G+i,by omega,by omega,o⟩
  obtain ⟨j,n',d',k,_,b,c,e,l,u,v,Z,f,g,s⟩ :=
    localize mark lt same p fit (by omega : N≤n) z
  refine ⟨y-x,x+j,bd,by omega,by omega,dv,b,?_⟩
  rw [show x+j+(y-x)=y+j by omega]
  exact ⟨c,e,n',d',k,l,u,by omega,Z,f,g,s⟩


/-- An individual matched phase return already supplies a right branch in
the next lag cells of this very same prefix, without bounded return gaps. -/
theorem return_fork {N x p : Nat} (b : 0<N) (hp : 0<p) (same : Same x (x+p))
    (e : East x (x+p) N) :
    ∃ y n d k, x≤y ∧ y+d<2*x+p ∧ East x y N ∧ East x (y+p) N ∧
      N≤n ∧ n<N+p ∧ TwoSided y (y+p) 0 n d ∧
      k<p ∧ Gate y (y+p) N k ∧ First y (y+p) N (k+1) := by
  obtain ⟨n,d,l,z⟩ := Short.collision (by omega : x<x+p) same e
  have mark (t : Nat) (q : Gate x (x+p) N t) :
      ∃ j, j≤t ∧ t<j+p ∧ East x (x+j) N := by
    have go (i : Nat) (r : p*i≤t) : East x (x+p*i) N := by
      induction i with
      | zero => simp only [Nat.mul_zero,Nat.add_zero];exact fun j _ => rfl
      | succ i ih =>
        rw [Nat.mul_succ] at r ⊢
        intro j v
        have o := q.1 (j+1) (by omega) (p*i) (by omega)
        have a := (ih (by omega) j v).trans o
        change E x (j+1) 0=E (x+p+p*i) (j+1) 0 at a
        rwa [show x+p+p*i=x+(p*i+p) by omega] at a
    have r := Nat.mod_add_div t p
    have m := Nat.mod_lt t hp
    exact ⟨p*(t/p),by omega,by omega,go _ (by omega)⟩
  obtain ⟨j,n',d',k,i,a,c,_,u,v,dd,Q,F,G,H⟩ := localize mark (by omega) same b
    (Nat.le_refl _) l z
  have := z.1
  rw [show x+p+j=x+j+p by omega] at c Q G H
  exact ⟨x+j,n',d',k,by omega,by omega,a,c,u,v,Q,F,G,H⟩

/-- A prefix which eventually forces L more cells has no two sufficiently
late visits in the same center phase within L ticks of one another. -/
theorem sparse {T h w N A L : Nat} (q : Regular h T) (b : 0<N)
    (pin : ∀ u v, A≤u → A≤v → East w u N → East w v N → East u v (N+L))
    {x y : Nat} (old : A≤x) (age : T≤x) (lt : x<y)
    (align : x%h=y%h) (a : East w x N) (c : East w y N) :
    x+L<y := by
  have v := aligned q age (by omega : T≤y) align rfl
  have e : East x y N := fun i l => (a i l).symm.trans (c i l)
  have s : Same x (x+(y-x)) := by rwa [Nat.add_sub_cancel' (by omega : x≤y)]
  obtain ⟨r,n,d,k,z,_,i,j,_,l,f,_⟩ := return_fork b (by omega : 0<y-x) s
    (by rwa [Nat.add_sub_cancel' (by omega : x≤y)])
  have g := pin r (r+(y-x)) (by omega) (by omega) (fun u h => (a u h).trans (i u h))
    (fun u h => (a u h).trans (j u h))
  exact Nat.lt_of_not_ge (fun no => f.2.2.2.2.2.1 (g n (by omega)))

end Ruliology.CellularAutomata.Rule30Orbit.MarkedFork

namespace Ruliology.CellularAutomata.Rule30Orbit.DeepReturns
open Black Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin
open Rule30TwoSidedInverse Rule30AgeEightInverse
open Rule30Realization (evol)
set_option maxHeartbeats 3500000

/-- A height function on ages, divergent along a subsequence,
and varying by at most one per time step. For instance, distance to the
complement of a thick set of times, capped by age. -/
structure Gauge where
  d : Nat → Nat
  high : ∀ A, ∃ t, A ≤ min t (d t)
  down : ∀ t k, d t ≤ d (t-k) + k
  up : ∀ t k, d t ≤ d (t+k) + k

def Reach (D : Gauge) (p : Nat → Prop) := ∀ A, ∃ t, A ≤ min t (D.d t) ∧ p t
def Repeats (D : Gauge) (x k : Nat) := Reach D (fun t => East x t k)
variable {D : Gauge}

/- Localized adaptation of previous Basin, ConePin, Island, Packing, Rebuild,
and PairFreedom proofs. The original combinatorial steps are inherited.
All temporal recurrences here are relative to depth, including intermediate
choices and retreats. -/
private theorem bit {S : Nat → Prop} (freq : Reach D S) (b : Nat → Bool) :
    ∃ v, Reach D (fun t => S t ∧ b t=v) := by
  by_cases h : Reach D (fun t => S t ∧ b t=true)
  · exact ⟨true,h⟩
  obtain ⟨a,q⟩ := Classical.not_forall.mp h
  refine ⟨false,fun A => ?_⟩
  obtain ⟨y,u,g⟩ := freq (a+A)
  exact ⟨y,by omega,g,Bool.eq_false_iff.mpr (fun z => q ⟨y,by omega,g,z⟩)⟩

private theorem refine_box {S : Nat → Prop} (freq : Reach D S) (r : Nat) :
    ∃ c, S c ∧ Reach D (fun y => S y ∧ Box c r y) := by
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



def Variants (D : Gauge) (x n s L : Nat) :=
  ∃ g : Nat → Nat, (∀ i, i<L → Repeats D (g i) (n+s) ∧ Outer (g i) x n s) ∧
    ∀ i j, i<L → j<L → East (g i) (g j) n → i=j


private theorem tail (n : Nat) {x y L s : Nat} (a : Outer x y L (s+2*n)) :
    Outer (x+n) (y+n) (n+L) s := by
  rw [Nat.add_comm n L]
  exact ForkSuffix.suffix a

private theorem recover {x y n L : Nat}
    (a : Outer x y L (2*n)) (b : Outer (x+n) (y+n) n L) :
    East x y L := by
  induction n generalizing x y with
  | zero => exact fun j l => b _ (by omega) (by omega)
  | succ n ih =>
    have z : Outer x y L (2+2*n) := by rw [show 2+2*n=2*(n+1) by omega]; exact a
    have t := tail n z
    have e : Outer (x+n) (y+n) n L := by
      have walk (v : Nat) : ∀ i, n≤i → i+v=n+L+1 →
          actual (x+n) (i+1)=actual (y+n) (i+1) := by
        induction v using Nat.strongRecOn with
        | ind v h =>
          intro i p q
          by_cases endpt : n+L≤i
          · exact t i endpt (by omega)
          have m := b (i+1) (by omega) (by omega)
          rw [←Nat.add_assoc x,←Nat.add_assoc y,actual_law,actual_law,
            h (v-1) (by omega) (i+1) (by omega) (by omega),
            h (v-2) (by omega) (i+2) (by omega) (by omega)] at m
          exact (show ∀ a b c d, rule a b c=rule d b c → a=d by decide) _ _ _ _ m
      exact fun i g u => walk (n+L+1-i) i g (by omega)
    exact ih (fun i l u => a i l (by omega)) e


private theorem displaced_at {L B x n s : Nat} (a₀ : ∀ c, Reach D (fun y => Outer y c L (s+2*n)) → Variants D c L (s+2*n) B) (o : Reach D (fun t => Outer t x (n+L) s)) :
    ∃ g : Nat → Nat, (∀ i, i<B → Reach D (fun t =>
      Outer t x (n+L) s ∧ Outer t (g i) n (L))) ∧
      ∀ i j, i<B → j<B → Outer (g i) (g j) n (L) → i=j := by
  have v : Reach D (fun t => Outer (t+n) x (n+L) s) := by
    intro A
    obtain ⟨u,m,a⟩ := o (A+n)
    exact ⟨u-n,by have := D.down u n; omega,by dsimp only; rwa [show u-n+n=u by omega]⟩
  obtain ⟨c,b,r⟩ := refine_box v (L+(s+2*n))
  have t : Reach D (fun y => Outer y c (L) (s+2*n)) := by
    intro A
    obtain ⟨u,m,_,e,_⟩ := r A
    exact ⟨u,m,fun i l g => (e i g).symm⟩
  obtain ⟨g,a,u⟩ := a₀ _ t
  have long (i j : Nat) (l : i<B) (z : j<B) : Outer (g i) (g j) (L) (2*n) :=
    fun k e w => ((a i l).2 k e (by omega)).trans ((a j z).2 k e (by omega)).symm
  refine ⟨fun i => g i+n,?_,fun i j l z e => u _ _ l z (recover (long i j l z) e)⟩
  intro i l A
  obtain ⟨y,m,e⟩ := (a i l).1 (A+n)
  have z : Outer y (g i) 0 (L+s+2*n) := by
    intro k j w
    exact (e k (by omega)).symm
  have w := tail n (s:=L+s) (L:=0) (x:=y) (y:=g i)
    (fun k j v => z k j (by omega))
  have b' := tail n (s:=s) (a i l).2
  exact ⟨y+n,by have := D.up y n; omega,fun k j v => (w k (by omega) (by omega)).trans
      ((b' k j v).trans (b k j v)),fun k j v => w k (by omega) (by omega)⟩



def Free (D : Gauge) (N : Nat) := ∀ x s, s≤N → Reach D (fun t => Outer t x 2 s) → Variants D x 2 s 2
private theorem restrict {k l : Nat} (f : Free D l) (b : k≤l) : Free D k :=
  fun x s p => f x s (Nat.le_trans p b)

def Prepared (D : Gauge) (x n w s : Nat) := ∃ y, Repeats D y (n+w+s) ∧ Outer y x (n+w) s ∧
    ∃ k m, n≤k ∧ k+3*m+3≤n+w ∧ Mark y k m

/-- A repeated suffix admits a recurrent completion avoiding any single
specified preceding pair. This works for both alignments of the pair. -/
private theorem avoid {x p s : Nat} (a : Free D (2*(p+2+s)))
    (o : Reach D (fun t => Outer t x (p+2) s)) (u v : Bool) :
    ∃ y, Repeats D y (p+2+s) ∧ Outer y x (p+2) s ∧
      (actual y (p+1)≠u ∨ actual y (p+2)≠v) := by
  obtain ⟨g,h,b⟩ := displaced_at (n:=p) (B:=2) (fun c => a c _ (by omega)) o
  have other : ∃ i, i<2 ∧ (actual (g i) (p+1)≠u ∨ actual (g i) (p+2)≠v) := by
    apply Classical.byContradiction
    intro no
    have eq (i : Nat) (l : i<2) : actual (g i) (p+1)=u ∧ actual (g i) (p+2)=v :=
      ⟨Classical.byContradiction (fun z => no ⟨i,l,Or.inl z⟩),
       Classical.byContradiction (fun z => no ⟨i,l,Or.inr z⟩)⟩
    have z : 0=1 := b 0 1 (by decide) (by decide) (by
      intro j l m
      rcases (show j=p ∨ j=p+1 by omega) with rfl|rfl
      · exact (eq _ (by decide)).1.trans (eq _ (by decide)).1.symm
      exact (eq _ (by decide)).2.trans (eq _ (by decide)).2.symm)
    omega
  obtain ⟨i,l,d⟩ := other
  obtain ⟨y,⟨w,e⟩,r⟩ := refine_box (h i l) (p+2+s)
  refine ⟨y,?_,w,?_⟩
  · intro A
    obtain ⟨z,m,_,q,_⟩ := r A
    exact ⟨z,m,q⟩
  rw [e p (by omega) (by omega),e (p+1) (by omega) (by omega)]
  exact d

private theorem pick {x p R : Nat} (a : Free D (2*R))
    (o : Repeats D x R) (b : p+2≤R) (u v : Bool) :
    ∃ y, Repeats D y R ∧ (∀ i, p+2<i → i≤R → actual y i=actual x i) ∧
      (actual y (p+1)≠u ∨ actual y (p+2)≠v) := by
  have h : Reach D (fun t => Outer t x (p+2) (R-(p+2))) := by
    intro A
    obtain ⟨z,m,q⟩ := o A
    exact ⟨z,m,fun i l g => (q i (by omega)).symm⟩
  obtain ⟨y,r,e,z⟩ := avoid (restrict a (by omega)) h u v
  rw [show p+2+(R-(p+2))=R by omega] at r
  refine ⟨y,r,fun i l g => ?_,z⟩
  have d := e (i-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤i)] at d

private theorem entrance {x n w s : Nat} (a : Free D (2*(n+w+s)))
    (o : Reach D (fun t => Outer t x (n+w) s)) (c : 4≤w) :
    ∃ y b, Repeats D y (n+w+s) ∧ Outer y x (n+w) s ∧ n+w≤b+2 ∧ b≤n+w ∧
      actual y (b-1)=false ∧ actual y b=true := by
  let p := n+w-4
  have p4 : p+4=n+w := by unfold p;omega
  rw [←p4] at o ⊢
  obtain ⟨y,r,e,z⟩ := avoid (p:=p+2) (restrict a (by omega)) o false false
  obtain ⟨t,u,g,f⟩ := pick (p:=p) (restrict a (by omega)) r (by omega) true true
  have outer : Outer t x (p+4) s := fun i l h => (g (i+1) (by omega) (by omega)).trans (e i l h)
  have right : actual t (p+3)≠false ∨ actual t (p+4)≠false := by
    rw [g _ (by omega) (by omega),g _ (by omega) (by omega)]
    exact z
  by_cases b : actual t (p+2)=true
  · exact ⟨t,p+2,u,outer,by omega,by omega,Bool.eq_false_iff.mpr (f.resolve_right (fun q => q b)),b⟩
  by_cases d : actual t (p+3)=true
  · exact ⟨t,p+3,u,outer,by omega,by omega,Bool.eq_false_iff.mpr b,d⟩
  have m := Bool.eq_false_iff.mpr d
  exact ⟨t,p+4,u,outer,by omega,by omega,m,
    by cases e : actual t (p+4) <;> simp_all⟩

private theorem prolong {x n w s b : Nat} (a : Free D (2*(n+w+s))) (f : ¬Prepared D x n w s)
    (hb : b≤n+w) (r : Nat) (u : n+2≤r) (l : r<b)
    (y : Nat) (v : Repeats D y (n+w+s)) (e : Outer y x (n+w) s)
    (z : ∀ i, r≤i → i≤b → actual y i=decide (i=b)) :
    ∃ t, Repeats D t (n+w+s) ∧ Outer t x (n+w) s ∧
      ∀ i, n+2≤i → i≤b → actual t i=decide (i=b) := by
  induction r using Nat.strongRecOn generalizing y with
  | ind r ih =>
    by_cases m : r=n+2
    · exact ⟨y,v,e,by rwa [←m]⟩
    obtain ⟨t,c,d,h⟩ := pick (p:=r-3) a v (by omega) true true
    have right : Outer t x (n+w) s :=
      fun i j k => (d (i+1) (by omega) (by omega)).trans (e i j k)
    rw [show r-3+1=r-2 by omega, show r-3+2=r-1 by omega] at h
    have prev : actual t (r-1)=false := by
      apply Bool.eq_false_iff.mpr
      intro black
      have white := Bool.eq_false_iff.mpr (h.resolve_right (fun q => q black))
      have last : actual t r=false := by
        rw [d r (by omega) (by omega),z _ (by omega) (by omega),decide_eq_false (by omega)]
      apply f
      refine ⟨t,c,right,r-3,0,by omega,by omega,?_,?_,?_⟩
      · rwa [show r-3+1=r-2 by omega]
      · intro j hj
        rwa [show r-3+2+j=r-1 by omega]
      rwa [show r-3+3*0+3=r by omega]
    refine ih (r-1) (by omega) (by omega) (by omega) t c right (fun i j k => ?_)
    by_cases eq : i=r-1
    · rw [eq,prev,decide_eq_false (by omega)]
    exact (d i (by omega) (by omega)).trans (z i (by omega) k)

/-- In a patch without a possible reset, any requested eastern suffix
can instead be realized after a long white run ending on black. -/
private theorem corridor {x n w s : Nat} (a : Free D (2*(n+w+s)))
    (o : Reach D (fun t => Outer t x (n+w) s)) (c : 5≤w) (f : ¬Prepared D x n w s) :
    ∃ y b, Repeats D y (n+w+s) ∧ Outer y x (n+w) s ∧ n+w≤b+2 ∧ b≤n+w ∧
      ∀ i, n+2≤i → i≤b → actual y i=decide (i=b) := by
  obtain ⟨y,b,v,e,h,i,z,u⟩ := entrance a o (by omega)
  obtain ⟨t,m,d,r⟩ := prolong a f i (b-1) (by omega) (by omega) y v e (by
    intro j g k
    by_cases j' : j=b
    · rw [j',u,decide_eq_true rfl]
    rw [show j=b-1 by omega,z,decide_eq_false (by omega)])
  exact ⟨t,b,m,d,h,i,r⟩

private theorem edge {y n b r : Nat} (age : 8≤r) (space : n+2+2*r≤b)
    (z : ∀ i, n+2≤i → i≤b → actual y i=decide (i=b)) :
    ∃ k m, b-r≤k ∧ k+3*m+3+r≤b+7 ∧ Mark (y+r) k m := by
  let x := fun i : Int => if i<(b:Int) then false else cell y i
  have black : x b=true := by
    simp only [x,Int.lt_irrefl,ite_false]
    exact (z b (by omega) (by omega)).trans (decide_eq_true rfl)
  have white : ∀ i : Int, i<b → x i=false := fun i l => ite_eq_left l
  have cone (t : Nat) : ∀ p : Int, n+2+(t:Int)≤p → evol x t p=cell (y+t) p := by
    induction t with
    | zero =>
      intro p l
      change x p=cell y p
      unfold x
      split
      next h =>
        have e := z p.toNat (by omega) (by omega)
        rw [decide_eq_false (by omega)] at e
        unfold actual at e
        rw [show (p.toNat:Int)=p by omega] at e; exact e.symm
      rfl
    | succ t ih =>
      intro p l
      rw [evol,←Nat.add_assoc y t,cell,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  let v := band (evol x r) ((b:Int)-r) 8
  have good : EdgeGood8 v=true := good8_of_age black white r age
  have bits (j : Nat) (l : j≤7) :
      actual (y+r) (b-r+j)=v.testBit (7-j) := by
    unfold v actual
    rw [testBit_band_lt _ _ _ _ (by omega),cone _ _ (by omega)]
    congr 1
    omega
  simp only [EdgeGood8,Bool.or_eq_true,beq_iff_eq] at good
  rcases good with h|h
  · refine ⟨b-r+2,0,by omega,by omega,?_,?_,?_⟩
    · rw [show b-r+2+1=b-r+3 by omega,bits 3 (by decide),h];decide
    · intro j l
      rw [show b-r+2+2+j=b-r+4 by omega,bits 4 (by decide),h];decide
    rw [show b-r+2+3*0+3=b-r+5 by omega,bits 5 (by decide),h];decide
  · refine ⟨b-r+1,1,by omega,by omega,?_,?_,?_⟩
    · rw [show b-r+1+1=b-r+2 by omega,bits 2 (by decide),h];decide
    · intro j l
      rw [show b-r+1+2+j=b-r+(3+j) by omega,bits _ (by omega)]
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with e|e|e|e <;> rw [e,h] <;> decide
    rw [show b-r+1+3*1+3=b-r+7 by omega,bits 7 (by decide),h];decide


/-- If one layer admits no reset anywhere in the available area, then
each layer at delay at least eight admits one inside its shrinking cone. -/
private theorem island {x n w s r : Nat} (a : Free D (2*(n+w+s)))
    (o : Reach D (fun t => Outer t x (n+w) s)) (b : 8≤r) (c : 2*r+16≤w)
    (f : ¬Prepared D x n w s) :
    ∃ y, Repeats D y (n+w+s) ∧ Outer y x (n+w) s ∧
      ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m := by
  obtain ⟨z,h,g⟩ := refine_box o (n+w+s)
  have o' : Reach D (fun t => Outer t z (n+(w-7)) (7+s)) := by
    intro A
    obtain ⟨t,p,_,e,_⟩ := g A
    exact ⟨t,p,fun i l u => (e i (by omega)).symm⟩
  have pass (y : Nat) (e : Outer y z (n+(w-7)) (7+s)) : Outer y x (n+w) s :=
    fun i l u => (e i (by omega) (by omega)).trans (h i l u)
  have f' : ¬Prepared D z n (w-7) (7+s) := by
    rintro ⟨y,v,e,k,m,t,u,d⟩
    rw [show n+(w-7)+(7+s)=n+w+s by omega] at v
    exact f ⟨y,v,pass y e,k,m,t,by omega,d⟩
  obtain ⟨y,j,v,e,d,l,t⟩ := corridor (restrict a (by omega)) o' (by omega) f'
  rw [show n+(w-7)+(7+s)=n+w+s by omega] at v
  obtain ⟨k,m,l',u,d'⟩ := edge b (by omega : n+2+2*r≤j) t
  exact ⟨y,v,pass y e,k,m,by omega,by omega,d'⟩


def Visits (D : Gauge) (x n s : Nat) := Reach D (fun t => Outer t x n s)

def Possible (D : Gauge) (x n w s : Nat) := ∃ y, Repeats D y (n+w+s) ∧ Outer y x (n+w) s ∧
  ∃ k m, n≤k ∧ k+3*m+3≤n+w ∧ Mark y k m

/-- In a block without an available present marker, place a marker
on a chosen later layer. The same exterior must be maintained. -/
def Rescue (D : Gauge) (M : Nat) := ∀ x n w s r, n+w+s≤M → Visits D x (n+w) s → 8≤r → 2*r+16≤w → ¬Possible D x n w s →
  ∃ y, Repeats D y (n+w+s) ∧ Outer y x (n+w) s ∧
    ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m



private theorem carry {x y k m n r : Nat} (a : Outer y x n r)
    (p : n≤k) (l : k+3*m+3≤n+r) (b : Mark x k m) : Mark y k m := by
  refine ⟨(a _ p (by omega)).trans b.1,fun j h => ?_,
    (a (k+3*m+2) (by omega) (by omega)).trans b.2.2⟩
  rw [show k+2+j=k+1+j+1 by omega]
  rw [a (k+1+j) (by omega) (by omega),show k+1+j+1=k+2+j by omega];exact b.2.1 j h

private theorem leftOcc {y r n s : Nat} (f : Repeats D y r) (z : n+s≤r) : Visits D y n s := by
  intro A
  obtain ⟨t,l,e⟩ := f A
  exact ⟨t,l,fun i _ j => (e _ (by omega)).symm⟩

/-- From the outermost subinterval towards the inside, appoint the
target layers in decreasing order. The delays leave a full light cone
inside each subinterval. -/
private theorem occupy {x n h w s : Nat} (law : Rescue D (n+h*w+s)) (size : 2*(8+h)+16≤w)
    (o : Visits D x (n+h*w) s) (f : ¬Possible D x n (h*w) s) : Reach D (fun t => Ladder t (n+h*w) h) := by
  let R := n+h*w
  let B := fun i => n+i*w
  have go (i : Nat) (l : i≤h) (v : Nat)
      (p : Visits D v (B i) (R+s-B i))
      (z : Outer v x R s) :
      Reach D (fun t => Outer t v (B i) (R+s-B i) ∧ Ladder (t+7+i) (B i) i) := by
    induction i generalizing v with
    | zero => intro A;obtain ⟨t,b,r⟩ := p A;exact ⟨t,b,r,trivial⟩
    | succ i ih =>
      have hi : B (i+1)≤R := Nat.add_le_add_left (Nat.mul_le_mul_right w l) n
      have eq : B (i+1)=B i+w := by unfold B;rw [Nat.succ_mul];omega
      let b := R+s-B (i+1)
      have bl : B i+w+b=R+s := by unfold b;omega
      have sub : ¬Possible D v (B i) w b := by
        rintro ⟨y,r,e,k,m,m1,m2,m3⟩
        rw [bl] at r
        exact f ⟨y,r,fun j a c => (e j (by omega) (by omega)).trans (z j a c),
          k,m,by unfold B at *;omega,by omega,m3⟩
      have ov : Visits D v (B i+w) b := by rw [←eq]; exact p
      obtain ⟨y,ry,u,k,m,d,j,e⟩ := law _ _ _ _ (8+i) (by omega) ov (by omega) (by omega) sub
      rw [bl] at ry
      have zy : Outer y x R s := fun j a c =>
        (u j (by omega) (by omega)).trans (z j a c)
      intro A
      obtain ⟨t,a,g,r⟩ := ih (by omega) y (leftOcc ry (by omega)) zy A
      have q := suffix (x:=t) (y:=y) (h:=8+i) (n:=B i) (s:=w-2*(8+i))
        (fun j p c => g j p (by omega))
      have mark := carry q d (by omega) e
      rw [show t+(8+i)=t+7+(i+1) by omega] at mark
      refine ⟨t,a,fun j l h => (g j (by omega) (by omega)).trans
        (u j (by omega) (by omega)), by omega,k,m,by omega,mark,?_⟩
      rw [show t+7+(i+1)-1=t+7+i by omega]
      exact wider r (by omega)
  have po : Visits D x (B h) (R+s-B h) := by
    rw [show R+s-B h=s by unfold R B;omega];exact o
  intro A
  obtain ⟨t,l,_,r⟩ := go h (by omega) x po (fun _ _ _ => rfl) (A+7+h)
  exact ⟨t+7+h,by rw [Nat.add_assoc];have := D.up t (7+h); omega,r⟩


private theorem assemble {W M : Nat} (all : ∀ x n s, n+W+s≤M → Visits D x (n+W) s → Possible D x n W s) (h : Nat) :
    ∃ R, R=h*(W+1) ∧ ∀ x s, R+s+h≤M → Visits D x R s → Reach D (fun t => Outer t x R s ∧ Ladder t R h) := by
  induction h with
  | zero =>
    refine ⟨0,by simp,fun x s _ a A => ?_⟩
    obtain ⟨t,l,z⟩ := a A
    exact ⟨t,l,z,trivial⟩
  | succ h ih =>
    obtain ⟨R,eq,supply⟩ := ih
    refine ⟨R+1+W,by rw [Nat.succ_mul];omega,fun x s cap a => ?_⟩
    obtain ⟨y,recY,e,k,m,b,r,mark⟩ := all _ _ _ (by omega) a
    have z : Reach D (fun t => Outer (t+1) y (R+1) (W+s)) := by
      intro A
      obtain ⟨t,l,o⟩ := recY (A+1)
      refine ⟨t-1,by have := D.down t 1; omega,?_⟩
      dsimp only;rw [Nat.sub_add_cancel (by omega : 1≤t)]
      exact fun i j k => (o i (by omega)).symm
    obtain ⟨v,p,o⟩ := refine_box z (R+(W+s+2))
    have t : Visits D v R (W+s+2) := by
      intro A
      obtain ⟨u,l,_,g,_⟩ := o A
      exact ⟨u,l,fun i j k => (g i k).symm⟩
    intro A
    obtain ⟨u,l,g,d⟩ := supply _ _ (by omega) t (A+1)
    have f : Outer (u+1) y (R+1) (W+s) :=
      fun i j k => (suffix (n:=R) (s:=W+s) (h:=1) g i j k).trans (p i j k)
    exact ⟨u+1,by have := D.up u 1; omega,fun i j k => (f i (by omega) (by omega)).trans (e i j k),
      by omega,k,m,r,carry f b (by omega) mark,wider d (by omega)⟩

def width (h : Nat) := h*(h*(2*(8+h)+16)+2)

/-- The width bound is independent of the visiting ages. -/
private theorem recurrent {h : Nat} (a : Rescue D (width h)) :
    ∃ R, R≤width h ∧ Reach D (fun t => Ladder t R h) := by
  apply Classical.byContradiction
  intro no
  let W := h*(2*(8+h)+16)
  have all (x n s : Nat) (l : n+W+s≤width h) (o : Visits D x (n+W) s) : Possible D x n W s := by
    have b : Rescue D (n+W+s) := fun i j k u t m => a i j k u t (Nat.le_trans m l)
    exact Classical.byContradiction (fun f => no ⟨n+W,by omega,occupy b (Nat.le_refl _) o f⟩)
  obtain ⟨r,eq,f⟩ := assemble all h
  have z : Visits D 0 r 0 := fun A => by obtain ⟨t,l⟩ := D.high A; exact ⟨t,l,fun i j k => by omega⟩
  have bound : width h=r+h := by
    change h*(W+1+1)=r+h
    rw [Nat.mul_succ,eq]
  refine no ⟨r,by omega,fun A => ?_⟩
  obtain ⟨t,l,_,u⟩ := f _ _ (by omega) z A
  exact ⟨t,l,u⟩

/-- The height n+2 is needed at only one recurrent width. The second
occurrence needs a different initial pair, no particular center. -/
private theorem conflict {n R : Nat} (A : Nat) (o : Reach D (fun t => Ladder t R (n+2)))
    (f : ∀ x, Visits D x 2 (R-2) → Variants D x 2 (R-2) 2) :
    ∃ x y, A≤x ∧ A≤y ∧ Ladder x R (n+2) ∧ Annulus.Rim x y 2 R ∧ ¬Read x y 2 := by
  have late : Reach D (fun t => A≤t ∧ Ladder t R (n+2)) := by
    intro B
    obtain ⟨t,l,r⟩ := o (A+B)
    exact ⟨t,by omega,by omega,r⟩
  obtain ⟨x,⟨old,lad⟩,v⟩ := refine_box late R
  have s : Visits D x 2 (R-2) := by
    intro B
    obtain ⟨t,l,_,e,_⟩ := v B
    exact ⟨t,l,fun i j k => (e i (by omega)).symm⟩
  obtain ⟨g,w,u⟩ := f _ s
  have bad : ∃ i, i<2 ∧ ¬Read x (g i) 2 := by
    by_cases c : Read x (g 0) 2
    · refine ⟨1,by decide,fun e => ?_⟩
      have := u 0 1 (by decide) (by decide) (fun i l => (c i l).symm.trans (e i l))
      omega
    exact ⟨0,by decide,c⟩
  obtain ⟨i,b,z⟩ := bad
  obtain ⟨y,q,a⟩ := (w i b).1 A
  refine ⟨x,y,old,by omega,lad,?_,fun c => z (fun j p => (c j p).trans (a j (by omega)).symm)⟩
  intro t l h
  have r := (w i b).2 (t-1) (by omega) (by omega)
  have m := a (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at r m
  exact r.symm.trans m


def Divides (D : Gauge) (x s : Nat) := ∀ A, ∃ y z, A≤min y (D.d y) ∧ A≤min z (D.d z) ∧
    Outer y x 2 s ∧ Outer z x 2 s ∧ ¬Read y z 2

private theorem two_at {x s : Nat} (o : Visits D x 2 s) (p : Divides D x s) : Variants D x 2 s 2 := by
  obtain ⟨y,ey,oy⟩ := refine_box o (2+s)
  have ry : Repeats D y (2+s) := by
    intro A
    obtain ⟨t,u,_,a,_⟩ := oy A
    exact ⟨t,u,a⟩
  have other : Reach D (fun t => Outer t x 2 s ∧ ¬Read y t 2) := by
    intro A
    obtain ⟨a,b,u,v,e,f,z⟩ := p A
    by_cases l : Read y a 2
    · exact ⟨b,v,f,fun r => z (fun i h => (l i h).symm.trans (r i h))⟩
    exact ⟨a,u,e,l⟩
  obtain ⟨z,⟨ez,n⟩,oz⟩ := refine_box other (2+s)
  have rz : Repeats D z (2+s) := by
    intro A
    obtain ⟨t,u,_,a,_⟩ := oz A
    exact ⟨t,u,a⟩
  refine ⟨fun i => if i=0 then y else z,fun i _ => ?_,fun i j l u e => ?_⟩
  · dsimp only; split
    · exact ⟨ry,ey⟩
    exact ⟨rz,ez⟩
  dsimp only at e;split at e <;> split at e <;> try omega
  · exact False.elim (n e)
  exact False.elim (n (fun k h => (e k h).symm))


private theorem enough {M : Nat} (a : Free D (2*M)) : Rescue D M :=
  fun _ _ _ _ _ l o b c f => island (restrict a (by omega)) o b c f


private theorem aligned_past {T h x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h≤x) (r : T+h≤y) (a : Word (x-h) (y-h) h) : Same x y := by
  intro t
  have eq (z : Nat) (u : T+h≤z) : center (z+t)=center (z-h+t%h) := by
    rw [←show z-h+h=z by omega]
    have hh : z-h+h-h=z-h := by omega
    rw [hh, Nat.add_right_comm _ h t, q _ (by omega)]
    exact aligned q (x:=z-h+t) (y:=z-h+t%h) (by omega) (by omega)
      (Nat.add_mod_mod (z-h) t h).symm rfl 0
  exact (eq x l).trans ((a _ (Nat.mod_lt t p)).trans (eq y r).symm)


/-- One length suffices. Take a recurrent extension of a shorter
suffix, then apply the two-choice premise to the longer word. -/
private theorem shorter {N : Nat} (f : ∀ x, Visits D x 2 N → Divides D x N) : Free D N := by
  intro x s l o
  obtain ⟨y,e,r⟩ := refine_box o (2+N)
  have a := f y (fun A => by
    obtain ⟨t,b,_,w,_⟩ := r A
    exact ⟨t,b,fun i j k => (w i k).symm⟩)
  apply two_at o
  intro A
  obtain ⟨u,v,b,c,p,q,z⟩ := a A
  exact ⟨u,v,b,c,fun i j k => (p i j (by omega)).trans (e i j k),
    fun i j k => (q i j (by omega)).trans (e i j k),z⟩


theorem fixed_pair (D : Gauge) {T h N : Nat} (p : 0<h) (q : Regular h T) (b : PairFreedom.limit h≤N) :
    ∃ x A, Visits D x 2 N ∧ ∀ y z, A≤min y (D.d y) → A≤min z (D.d z) → Outer y x 2 N → Outer z x 2 N → Read y z 2 := by
  apply Classical.byContradiction
  intro no
  have f : Free D N := by
    apply shorter
    intro x o A
    apply Classical.byContradiction
    intro z
    exact no ⟨x,A,o,fun y u l r a c => Classical.byContradiction (fun m => z ⟨y,u,l,r,a,c,m⟩)⟩
  unfold PairFreedom.limit Packing.width at b
  obtain ⟨R,w,o⟩ := recurrent (h:=h+2) (enough (restrict f b))
  unfold width at w
  obtain ⟨x,y,l,r,m,e,d⟩ := conflict (T+h+2) o (fun i => f i _ (by omega))
  obtain ⟨_,_,u,v⟩ := Annulus.retreat p m e
  have z : Same (x-2) (y-2) := by
    apply aligned_past p q (by omega) (by omega)
    rw [show x-2-h=x-(h+2) by omega,show y-2-h=y-(h+2) by omega]
    exact u
  have len := Tight.minimum m
  exact d (fun i l => v (fun j _ => z j) i (by omega))



end Ruliology.CellularAutomata.Rule30Orbit.DeepReturns

namespace Ruliology.CellularAutomata.Rule30Orbit.TwoLayers
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 2400000

def Delayed (x n w s r : Nat) := ∃ y, Rec y (n+w+s) ∧ Outer y x (n+w) s ∧
    ∃ k m, n+r≤k ∧ k+3*m+3+r≤n+w ∧ Mark (y+r) k m

def Fail (h w : Nat) := ∃ x n s r, n+w+s≤h*(h*w+2) ∧ Occ x (n+w) s ∧
    8≤r ∧ r<8+h ∧ ¬Can x n w s ∧ ¬Delayed x n w s r

/-- Restrict the inherited Packing.occupy argument to one window size and h delays. -/
private theorem fill {x n h w s : Nat} (law : ¬Fail h w) (bound : n+h*w+s≤h*(h*w+2))
    (o : Occ x (n+h*w) s) (f : ¬Can x n (h*w) s) : Often (fun t => Ladder t (n+h*w) h) := by
  let R := n+h*w
  let B := fun i => n+i*w
  have go (i : Nat) (l : i≤h) (v : Nat)
      (p : Occ v (B i) (R+s-B i))
      (z : Outer v x R s) :
      Often (fun t => Outer t v (B i) (R+s-B i) ∧ Ladder (t+7+i) (B i) i) := by
    induction i generalizing v with
    | zero => intro A;obtain ⟨t,b,r⟩ := p A;exact ⟨t,b,r,trivial⟩
    | succ i ih =>
      have hi : B (i+1)≤R := Nat.add_le_add_left (Nat.mul_le_mul_right w l) n
      have eq : B (i+1)=B i+w := by unfold B;rw [Nat.succ_mul];omega
      let b := R+s-B (i+1)
      have bl : B i+w+b=R+s := by unfold b;omega
      have sub : ¬Can v (B i) w b := by
        rintro ⟨y,r,e,k,m,m1,m2,m3⟩
        rw [bl] at r
        exact f ⟨y,r,fun j a c => (e j (by omega) (by omega)).trans (z j a c),
          k,m,by unfold B at *;omega,by omega,m3⟩
      have ov : Occ v (B i+w) b := by rw [←eq]; exact p
      obtain ⟨y,ry,u,k,m,d,j,e⟩ := show Delayed v (B i) w b (8+i) from
        Classical.byContradiction (fun no => law ⟨v,B i,b,8+i,by unfold R at *;omega,ov,by omega,by omega,sub,no⟩)
      rw [bl] at ry
      have zy : Outer y x R s := fun j a c =>
        (u j (by omega) (by omega)).trans (z j a c)
      intro A
      obtain ⟨t,a,g,r⟩ := ih (by omega) y (leftOcc ry (by omega)) zy A
      have q := suffix (x:=t) (y:=y) (h:=8+i) (n:=B i) (s:=w-2*(8+i))
        (fun j p c => g j p (by omega))
      have mark := carry q d (by omega) e
      rw [show t+(8+i)=t+7+(i+1) by omega] at mark
      refine ⟨t,a,fun j l h => (g j (by omega) (by omega)).trans
        (u j (by omega) (by omega)), by omega,k,m,by omega,mark,?_⟩
      rw [show t+7+(i+1)-1=t+7+i by omega]
      exact wider r (by omega)
  have po : Occ x (B h) (R+s-B h) := by
    rw [show R+s-B h=s by unfold R B;omega];exact o
  intro A
  obtain ⟨t,l,_,r⟩ := go h (by omega) x po (fun _ _ _ => rfl) A
  exact ⟨t+7+h,by omega,r⟩


theorem ladder {h w : Nat} (a : ¬Fail h w) :
    ∃ R, R≤h*(h*w+2) ∧ Often (fun t => Ladder t R h) := by
  apply Classical.byContradiction
  intro no
  let W := h*w
  have all (x n s : Nat) (l : n+W+s≤h*(h*w+2)) (o : Occ x (n+W) s) : Can x n W s := by
    exact Classical.byContradiction (fun f => no ⟨n+W,by omega,fill a l o f⟩)
  obtain ⟨r,eq,f⟩ := assemble all h
  have z : Occ 0 r 0 := fun A => ⟨A,by omega,fun i j k => by omega⟩
  have bound : h*(h*w+2)=r+h := by
    change h*(W+1+1)=r+h
    rw [Nat.mul_succ,eq]
  refine no ⟨r,by omega,fun A => ?_⟩
  obtain ⟨t,l,_,u⟩ := f _ _ (by omega) z A
  exact ⟨t,l,u⟩

private theorem aligned_past {T h x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T+h≤x) (r : T+h≤y) (a : Word (x-h) (y-h) h) : Same x y := by
  intro t
  have eq (z : Nat) (u : T+h≤z) : center (z+t)=center (z-h+t%h) := by
    rw [←show z-h+h=z by omega]
    have hh : z-h+h-h=z-h := by omega
    rw [hh, Nat.add_right_comm _ h t, q _ (by omega)]
    exact aligned q (x:=z-h+t) (y:=z-h+t%h) (by omega) (by omega)
      (Nat.add_mod_mod (z-h) t h).symm rfl 0
  exact (eq x l).trans ((a _ (Nat.mod_lt t p)).trans (eq y r).symm)



def Pinned (h w : Nat) := ∃ x R A, R≤h*(h*w+2) ∧
    Often (fun t => Ladder t R h ∧ East x t R) ∧
    ∀ y z, A≤y → A≤z → Outer y x 2 (R-2) → Outer z x 2 (R-2) → Read y z 2

theorem dichotomy {h T : Nat} (p : 0<h) (q : Regular h T) (w : Nat) :
    Fail (h+2) w ∨ Pinned (h+2) w := by
  by_cases bad : Fail (h+2) w
  · exact Or.inl bad
  obtain ⟨R,b,o⟩ := ladder bad
  obtain ⟨x,_,r⟩ := refine_box o R
  let A := T+h+2
  obtain ⟨z,l,m,e,_⟩ := r A
  refine Or.inr ⟨x,R,A,b,fun a => ?_,?_⟩
  · obtain ⟨t,u,v,d,_⟩ := r a
    exact ⟨t,u,v,d⟩
  have link (y : Nat) (u : A≤y) (f : Outer y x 2 (R-2)) : Read z y 2 := by
    have rim : Annulus.Rim z y 2 R := by
      intro i a c
      have v := (e (i-1) (by omega)).symm.trans (f (i-1) (by omega) (by omega)).symm
      rwa [Nat.sub_add_cancel (by omega : 1≤i)] at v
    obtain ⟨_,_,past,restore⟩ := Annulus.retreat p m rim
    have same : Same (z-2) (y-2) := by
      unfold A at *
      apply aligned_past p q (by omega) (by omega)
      rw [show z-2-h=z-(h+2) by omega,show y-2-h=y-(h+2) by omega]
      exact past
    have := Tight.minimum m
    exact fun i c => restore (fun j _ => same j) i (by omega)
  exact fun y t a c f g i j => (link y a f i j).symm.trans (link t c g i j)

end Ruliology.CellularAutomata.Rule30Orbit.TwoLayers

namespace Ruliology.CellularAutomata.Rule30Orbit.Interior
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin DeepReturns
set_option maxHeartbeats 3000000

/-- Every eastern word seen in the time interval [a,b] can be seen with
two different preceding pairs at times lying at least r ticks from both ends.
No word from outside this interval needs to occur here. -/
def RichInterval (N a b r : Nat) :=
  a+2*r ≤ b ∧ ∀ t, a≤t → t≤b → ∃ y z, a+r≤y ∧ y+r≤b ∧ a+r≤z ∧ z+r≤b ∧
     Outer y t 2 N ∧ Outer z t 2 N ∧ ¬Read y z 2

private def Room (N t d : Nat) := d=0 ∨ ∃ a b r, RichInterval N a b r ∧ d≤r ∧ a+d≤t ∧ t+d≤b

private theorem largest (p : Nat → Prop) (z : p 0) (t : Nat) :
    ∃ k, k≤t ∧ p k ∧ ∀ m, m≤t → p m → m≤k := by
  induction t with
  | zero => exact ⟨0,by omega,z,fun _ l _ => l⟩
  | succ t ih =>
    by_cases e : p (t+1)
    · exact ⟨t+1,by omega,e,fun _ l _ => l⟩
    obtain ⟨k,b,g,q⟩ := ih
    refine ⟨k,by omega,g,fun m l s => q m ?_ s⟩
    by_cases h : m=t+1
    · exact False.elim (e (h ▸ s))
    omega

private theorem roomGauge {N : Nat} (many : ∀ K, ∃ a b r, K≤r ∧ RichInterval N a b r) :
    ∃ D : Gauge, (∀ t, Room N t (D.d t)) ∧ ∀ t d, Room N t d → d≤D.d t := by
  have ok (t : Nat) := largest (Room N t) (Or.inl rfl) t
  let f (t : Nat) := Classical.choose (ok t)
  have spec (t : Nat) : f t≤t ∧ Room N t (f t) ∧ ∀ m, m≤t → Room N t m → m≤f t :=
    Classical.choose_spec (ok t)
  have cap (t d : Nat) (q : Room N t d) : d ≤ f t := by
    apply (spec t).2.2 d _ q
    rcases q with h|⟨a,b,r,_,_,_,_⟩ <;> omega
  have slope (t u k : Nat) (l : t≤u+k) (v : u≤t+k) : f t ≤ f u + k := by
    have g : Room N u (f t-k) := by
      rcases (spec t).2.1 with h|⟨a,b,r,w,m,y,z⟩
      · exact Or.inl (by omega)
      by_cases j : f t≤k
      · exact Or.inl (by omega)
      exact Or.inr ⟨a,b,r,w,by omega,by omega,by omega⟩
    have := cap _ _ g
    omega
  have hi (A : Nat) : ∃ t, A≤min t (f t) := by
    obtain ⟨a,b,r,l,v⟩ := many A
    have e := v.1
    have := cap (a+r) r (Or.inr ⟨a,b,r,v,by omega,by omega,by omega⟩)
    exact ⟨a+r,by omega⟩
  exact ⟨⟨f,hi,fun t k => slope t (t-k) k (by omega) (by omega),
    fun t k => slope t (t+k) k (by omega) (by omega)⟩,fun t => (spec t).2.1,cap⟩

/-- The excluded margin K is independent of the location and duration
of a test interval. Occurrences of the word may all be in the margin. -/
theorem bound {T h N : Nat} (p : 0<h) (q : Regular h T) (b : PairFreedom.limit h≤N) :
    ∃ K, ∀ a b r, K≤r → ¬RichInterval N a b r := by
  apply Classical.byContradiction
  intro no
  have many (K : Nat) : ∃ a b r, K≤r ∧ RichInterval N a b r := by
    apply Classical.byContradiction
    intro z
    exact no ⟨K,fun a b r l u => z ⟨a,b,r,l,u⟩⟩
  obtain ⟨D,ok,cap⟩ := roomGauge many
  obtain ⟨x,A,v,m⟩ := fixed_pair D p q b
  obtain ⟨t,l,o⟩ := v (A+1)
  rcases ok t with z|⟨a,b,r,e,w,g,j⟩
  · omega
  obtain ⟨y,z,i,k,n,u,f,c,d⟩ := e.2 t (by omega) (by omega)
  have := cap y r (Or.inr ⟨a,b,r,e,by omega,i,k⟩)
  have := cap z r (Or.inr ⟨a,b,r,e,by omega,n,u⟩)
  exact d (m y z (by omega) (by omega) (fun i j k => (f i j k).trans (o i j k))
    (fun i j k => (c i j k).trans (o i j k)))

theorem sufficient (f : ∀ M, ∃ N, M≤N ∧ ∀ K, ∃ a b r, K≤r ∧ RichInterval N a b r) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨N,l,m⟩ := f (PairFreedom.limit h)
  obtain ⟨K,z⟩ := bound p q l
  obtain ⟨a,b,r,x,y⟩ := m K
  exact z a b r x y

end Ruliology.CellularAutomata.Rule30Orbit.Interior
