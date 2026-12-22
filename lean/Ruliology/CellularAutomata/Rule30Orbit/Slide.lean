module

public import Ruliology.CellularAutomata.Rule30Orbit.Phases

/-!
# Rule 30 orbit comparisons — Slide

Read eastern suffixes from right to left with a finite register for two
inverse steps. Count the surviving scans and turn equal codes into a
common reading under periodicity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Slide
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open Annulus DigitPack RungBound
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

/- A suffix is read right to left. At each cut retain a subset of a pair of
   three-valued states on the two preceding rows. A singleton on the first
   component allows one move to the preceding row with no output bit. -/
abbrev State := Fin 44
abbrev Q := Fin 3

structure Row where
  mask : Nat
  skip : Bool
  lo : State
  hi : State
  wt : Nat

def row (s : State) : Row := match s.val with
  | 0 => ⟨511, false, 1, 2, 10000⟩
  | 1 => ⟨453, false, 1, 3, 8759⟩
  | 2 => ⟨493, false, 1, 4, 9992⟩
  | 3 => ⟨424, false, 5, 6, 7665⟩
  | 4 => ⟨429, false, 1, 7, 9976⟩
  | 5 => ⟨448, true, 0, 0, 5333⟩
  | 6 => ⟨37, false, 8, 9, 9039⟩
  | 7 => ⟨421, false, 10, 11, 9947⟩
  | 8 => ⟨133, false, 12, 13, 8381⟩
  | 9 => ⟨388, false, 14, 15, 8567⟩
  | 10 => ⟨197, false, 16, 3, 8704⟩
  | 11 => ⟨420, false, 14, 17, 9947⟩
  | 12 => ⟨69, false, 18, 19, 8356⟩
  | 13 => ⟨416, false, 20, 21, 7359⟩
  | 14 => ⟨196, false, 22, 23, 8704⟩
  | 15 => ⟨160, false, 20, 21, 7359⟩
  | 16 => ⟨325, false, 24, 3, 8657⟩
  | 17 => ⟨164, false, 14, 17, 9947⟩
  | 18 => ⟨261, false, 8, 13, 8395⟩
  | 19 => ⟨392, false, 5, 25, 7274⟩
  | 20 => ⟨192, true, 26, 26, 4983⟩
  | 21 => ⟨36, false, 27, 27, 8816⟩
  | 22 => ⟨324, false, 9, 23, 8657⟩
  | 23 => ⟨168, false, 5, 6, 7665⟩
  | 24 => ⟨389, false, 10, 13, 8567⟩
  | 25 => ⟨33, false, 28, 29, 8307⟩
  | 26 => ⟨63, false, 1, 1, 9343⟩
  | 27 => ⟨132, false, 30, 15, 8266⟩
  | 28 => ⟨129, false, 31, 32, 7243⟩
  | 29 => ⟨260, false, 27, 15, 8333⟩
  | 30 => ⟨68, false, 29, 33, 8140⟩
  | 31 => ⟨65, false, 34, 35, 7362⟩
  | 32 => ⟨288, false, 36, 21, 6219⟩
  | 33 => ⟨136, false, 37, 25, 6929⟩
  | 34 => ⟨257, false, 28, 32, 7179⟩
  | 35 => ⟨264, false, 38, 25, 6625⟩
  | 36 => ⟨128, true, 39, 39, 2844⟩
  | 37 => ⟨320, true, 40, 40, 4686⟩
  | 38 => ⟨384, true, 41, 41, 4116⟩
  | 39 => ⟨56, true, 0, 0, 5333⟩
  | 40 => ⟨455, false, 1, 42, 8787⟩
  | 41 => ⟨504, false, 5, 43, 7717⟩
  | 42 => ⟨488, false, 5, 43, 7717⟩
  | _ => ⟨45, false, 24, 24, 9138⟩

def valid (s : State) (i j : Q) : Bool :=
  (row s).mask.testBit (3*i.val + j.val)
def bit (i : Q) (b : Bool) := b ^^ (i.val != 0)
def turn (i : Q) (b : Bool) : Q :=
  if bit i b then 2 else if i.val == 2 then 1 else 0
def go (s : State) (b : Bool) := if b then (row s).hi else (row s).lo

private theorem initial : ∀ i j : Q, valid 0 i j = true := by decide +kernel

private theorem moves : ∀ (s : State) (i j : Q) (b : Bool),
    valid s i j = true → (row s).skip = false →
    valid (go s b) (turn i b) (turn j (bit i b)) = true := by decide +kernel

private theorem drops : ∀ (s : State) (i j : Q),
    valid s i j = true → (row s).skip = true →
    i = (if s.val = 39 then 1 else 2) ∧ ∀ k : Q, valid (row s).lo j k = true := by decide +kernel

private theorem weights : ∀ s : State,
    2844 ≤ (row s).wt ∧
    ((row (row s).lo).wt + (if (row s).skip then 0 else (row (row s).hi).wt)) * 250 ≤
      (row s).wt * 469 := by decide +kernel

private def pair (a b : Bool) : Q := if a then 2 else if b then 1 else 0

private theorem pair_rules : ∀ a b c : Bool,
    bit (pair b c) (rule a b c) = a ∧
    turn (pair b c) (rule a b c) = pair a b := by decide

private theorem pair_eq : ∀ a b c d : Bool, pair a b = pair c d →
    a=c ∧ ∀ x y : Bool, (rule x a b = rule y c d ↔ x=y) := by decide

private def atom (x n : Nat) := pair (actual x n) (actual x (n+1))

private def seen (x n : Nat) (s : State) := n=0 ∨
  valid s (atom (x-1) n) (atom (x-2) (n-1)) = true

private theorem first {x n : Nat} {s : State}
    (u : seen x (n+1) s) (k : (row s).skip = true) :
    atom (x-1) (n+1) = if s.val = 39 then 1 else 2 :=
  (drops _ _ _ (u.resolve_left (by omega)) k).1

private theorem retreat {x n : Nat} {s : State} (u : seen x (n+1) s)
    (k : (row s).skip = true) : seen (x-1) n (row s).lo := by
  right
  exact (drops _ _ _ (u.resolve_left (by omega)) k).2 _

private theorem travel {x n : Nat} {s : State} (u : seen x (n+1) s)
    (l : 2≤x) (k : (row s).skip = false) :
    seen x n (go s (actual x (n+1))) := by
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    right
    obtain ⟨x,rfl⟩ : ∃ t, x=t+2 := ⟨x-2,by omega⟩
    have h := moves _ _ _ (actual (x+2) (n+2)) (u.resolve_left (by omega)) k
    change valid _ (turn (atom (x+1) (n+2)) (actual (x+2) (n+2)))
      (turn (atom x (n+1)) (bit (atom (x+1) (n+2)) (actual (x+2) (n+2)))) = true at h
    have p := pair_rules (actual (x+1) (n+1)) (actual (x+1) (n+2)) (actual (x+1) (n+3))
    rw [←actual_law] at p
    have q := (pair_rules (actual x n) (actual x (n+1)) (actual x (n+2))).2
    rw [←actual_law] at q
    unfold atom at h
    rw [p.1,p.2,q] at h
    exact h

private theorem shift {x y n j : Nat} (a : 0<x) (b : 0<y)
    (e : atom (x-1) (n+1)=atom (y-1) (n+1)) :
    Rim x y j (n+1) ↔ ∀ i : Nat, j≤i → i≤n → actual (x-1) i=actual (y-1) i := by
  obtain ⟨x,rfl⟩ : ∃ t, x=t+1 := ⟨x-1,by omega⟩
  obtain ⟨y,rfl⟩ : ∃ t, y=t+1 := ⟨y-1,by omega⟩
  simp only [Nat.add_sub_cancel] at e ⊢
  constructor
  · intro r
    have back (d : Nat) (i : Nat) (l : j≤i) (v : i+d=n+1) : atom x i=atom y i := by
      induction d generalizing i with
      | zero => rw [show i=n+1 by omega]; exact e
      | succ d ih =>
        have z := ih (i+1) (by omega) (by omega)
        have w := r (i+1) (by omega) (by omega)
        rw [actual_law,actual_law] at w
        have m := pair_eq _ _ _ _ z
        unfold atom
        rw [m.1,(m.2 _ _).mp w]
    intro i l v
    exact (pair_eq _ _ _ _ (back (n+1-i) i l (by omega))).1
  · intro r i lo hi
    obtain ⟨i,rfl⟩ : ∃ u, i=u+1 := ⟨i-1,by omega⟩
    rw [actual_law,actual_law,r i (by omega) (by omega)]
    obtain ⟨l,v⟩ := pair_eq _ _ _ _ e
    by_cases p : i=n
    · subst i; exact (v _ _).mpr rfl
    rw [r (i+1) (by omega) (by omega)]
    by_cases p : i+2=n+1
    · rw [p,l]
    rw [r (i+2) (by omega) (by omega)]

def size : Nat → State → Nat
  | 0,_ => 1
  | n+1,s => size n (row s).lo + (if (row s).skip then 0 else size n (row s).hi)

def scan : Nat → State → Nat → Nat × Nat
  | 0,_,_ => (0,0)
  | n+1,s,x =>
    if (row s).skip then
      let r := scan n (row s).lo (x-1)
      (r.1,r.2+1)
    else if actual x (n+1) then
      let r := scan n (row s).hi x
      (size n (row s).lo + r.1,r.2)
    else scan n (row s).lo x

theorem fit (n : Nat) (s : State) (x : Nat) :
    (scan n s x).1 < size n s ∧ (scan n s x).2 ≤ n := by
  induction n generalizing s x with
  | zero => exact ⟨Nat.zero_lt_one,Nat.le_refl _⟩
  | succ n ih =>
    rw [scan,size]
    have := ih (row s).lo x
    have := ih (row s).hi x
    have := ih (row s).lo (x-1)
    split <;> simp only [*] <;> try split
    all_goals omega

private def Trace (x y n d : Nat) :=
  ∀ j, j≤d → (Rim x y j n ↔ Word (x-d) (y-d) (d-j))

private theorem extend {x y n d : Nat} (e : actual x (n+1)=actual y (n+1))
    (a : Trace x y n d) : Trace x y (n+1) d := by
  intro j l
  rw [←a j l]
  constructor
  · exact fun r i b v => r _ b (by omega)
  intro r i b v
  by_cases h : i=n+1
  · rwa [h]
  exact r _ b (by omega)

private theorem push {x y n d : Nat} (a : d<x) (b : d<y)
    (e : atom (x-1) (n+1)=atom (y-1) (n+1))
    (t : Trace (x-1) (y-1) n d) : Trace x y (n+1) (d+1) := by
  intro j l
  rw [shift (by omega) (by omega) e]
  rw [show x-(d+1)=x-1-d by omega,show y-(d+1)=y-1-d by omega]
  cases j with
  | succ j =>
    rw [show d+1-(j+1)=d-j by omega,←t j (by omega)]
    exact Iff.rfl
  | zero =>
    have h : actual (x-1) 0 = actual (y-1) 0 ↔
        center (x-1-d+d)=center (y-1-d+d) := by
      rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
      simp [actual,center]
    constructor
    · intro r i u
      by_cases m : i=d
      · subst i;exact h.mp (r _ (by omega) (by omega))
      exact (t 0 (by omega)).mp (fun k _ z => r k (by omega) z) i (by omega)
    intro z i _ v
    by_cases m : i=0
    · subst i;exact h.mpr (z _ (by omega))
    exact (t 0 (by omega)).mpr (fun k u => z k (by omega)) i (by omega) v

private theorem path {x y n : Nat} {s : State}
    (a : n+2≤x) (b : n+2≤y) (u : seen x n s) (v : seen y n s)
    (e : (scan n s x).1=(scan n s y).1) :
    (scan n s x).2=(scan n s y).2 ∧ Trace x y n (scan n s x).2 := by
  induction n generalizing x y s with
  | zero =>
    refine ⟨rfl,?_⟩
    change Trace x y 0 0
    intro j l
    exact ⟨fun _ i z => by omega, fun _ i z w => by omega⟩
  | succ n ih =>
    rw [scan,scan] at e ⊢
    cases h : (row s).skip with
    | true =>
      simp only [h,ite_true] at e ⊢
      obtain ⟨r,t⟩ := ih (by omega) (by omega) (retreat u h) (retreat v h) e
      have := (fit n (row s).lo (x-1)).2
      exact ⟨congrArg Nat.succ r,push (by omega) (by omega) ((first u h).trans (first v h).symm) t⟩
    | false =>
      have g := travel u (by omega) h
      have f := travel v (by omega) h
      cases l : actual x (n+1) <;> cases m : actual y (n+1) <;>
        simp only [go,h,l,m,Bool.false_eq_true,ite_false,ite_true] at e g f ⊢
      · obtain ⟨r,t⟩ := ih (by omega) (by omega) g f e
        exact ⟨r,extend (l.trans m.symm) t⟩
      · have := (fit n (row s).lo x).1;omega
      · have := (fit n (row s).lo y).1;omega
      obtain ⟨r,t⟩ := ih (by omega) (by omega) g f (Nat.add_left_cancel e)
      exact ⟨r,extend (l.trans m.symm) t⟩

def slots (w : Nat) := size w 0
def rank (w x : Nat) := (scan w 0 x).1
def depth (w x : Nat) := (scan w 0 x).2

theorem collision {x y w : Nat} (a : w+2≤x) (b : w+2≤y) (r : rank w x=rank w y) :
    depth w x=depth w y ∧ ∀ j, j≤depth w x →
     (Rim x y j w ↔ Word (x-depth w x) (y-depth w x) (depth w x-j)) :=
  path (n:=w) (s:=0) a b (.inr (initial _ _)) (.inr (initial _ _)) r

theorem fibres {x y w : Nat} (a : w+2≤x) (b : w+2≤y) (r : rank w x=rank w y) :
    Read x y w ↔ Word (x-depth w x) (y-depth w y) (depth w x) := by
  obtain ⟨q,v⟩ := collision a b r
  rw [←q,←Annulus.zero]
  exact v 0 (Nat.zero_le _)

private theorem via (n : Nat) (s : State) :
    size n s * 250^n * 2844 ≤ (row s).wt * 469^n := by
  induction n generalizing s with
  | zero => simpa [size] using (weights s).1
  | succ n ih =>
    have l := ih (row s).lo
    have u := ih (row s).hi
    have g := Nat.mul_le_mul_right (469^n) (weights s).2
    rw [size,Nat.pow_succ,Nat.pow_succ,
      show ∀ a b c : Nat, (a+b)*(c*250)*2844=(a*c*2844+b*c*2844)*250 by
        intro a b c;rw [Nat.add_mul,Nat.add_mul,Nat.add_mul];ac_rfl]
    rw [show ∀ a b c : Nat, (a+b)*250*c=(a*c+b*c)*250 by
      intro a b c;rw [Nat.add_mul,Nat.add_mul,Nat.add_mul];ac_rfl,
      show (row s).wt*469*469^n = (row s).wt*(469^n*469) by ac_rfl] at g
    cases e : (row s).skip <;>
      simp only [e,Bool.false_eq_true,ite_false,ite_true,Nat.zero_mul,Nat.add_zero] at g ⊢ <;> omega

theorem growth (w : Nat) : slots w * 250^w * 2844 ≤ 10000 * 469^w :=
  via w 0

/-- For all observations including transients, charge the first T+w+2 ages
    individually. Later observations use the phase at the scan's anchor. -/
theorem limit {T h w L : Nat} (p : 0<h) (q : Regular h T) (s : EastRate.Sample w L) :
    L ≤ T+w+2+h*slots w := by
  obtain ⟨f,d⟩ := s
  let B := T+w+2
  let book := fun x => if x<B then x else B+(h*rank w x+(x-depth w x)%h)
  have lab (x : Nat) : book x < B+h*slots w := by
    have z := mul_lt (Nat.mod_lt (x-depth w x) p) (show rank w x<slots w from (fit w 0 x).1)
    unfold book;split <;> omega
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => book (f i)) (fun i _ => lab _)
  intro i j a b e
  apply d i j a b
  change book (f i)=book (f j) at e
  unfold book at e
  split at e <;> split at e
  · rw [e];exact fun _ _ => rfl
  · omega
  · omega
  obtain ⟨r,z⟩ := separate (Nat.mod_lt _ p) (Nat.mod_lt _ p) (Nat.add_left_cancel e)
  have l : depth w (f i) ≤ w := (fit w 0 _).2
  have v : depth w (f j) ≤ w := (fit w 0 _).2
  unfold B at *
  exact (fibres (by omega) (by omega) r).mpr
    (fun n _ => aligned q (by omega) (by omega) z rfl n)

theorem problem1_of_rate (a : ∀ C, ∃ w L, C+w+2+C*slots w<L ∧ EastRate.Sample w L) :
    Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨w,L,b,s⟩ := a (T+h)
  have := limit p q s
  rw [Nat.add_mul] at b
  omega

/-- A new first-site test involving just the two-layer ranks and rows. -/
theorem first_test {T h w x y k : Nat} (p : 0<h) (q : Regular h T)
    (a : w+2≤x) (b : w+2≤y) (r : rank w x=rank w y)
    (l : k<depth w x) (e : Rim x y 1 w) (u : actual x 1 ≠ actual y 1) :
    2+k≤T+h := by
  obtain ⟨g,v⟩ := collision a b r
  let f := fun i : Nat => if i=0 then x-depth w x else y-depth w x
  have c : Common f 2 k := by
    intro i _ j z
    simp only [f,ite_true]
    split
    · rfl
    exact ((v 1 (by omega)).mp e j (by omega)).symm
  apply Grow.bound p q (by decide : 2≤2) c
  intro i j l' r' eq
  rw [show i=0 by omega, show j=1 by omega] at eq
  have s : Read x y w := (fibres a b r).mpr (by rw [←g]; exact fun j _ => eq j)
  have d : depth w x ≤ w := (fit w 0 _).2
  exact u (s 0 (by omega))

theorem solution_if (z : ∀ k : Nat, ∃ w x y : Nat,
    w+2≤x ∧ w+2≤y ∧ rank w x=rank w y ∧ k<depth w x ∧
    Rim x y 1 w ∧ actual x 1 ≠ actual y 1) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,a,b,r,l,e,u⟩ := z (T+h)
  have := first_test p q a b r l e u
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Slide

namespace Ruliology.CellularAutomata.Rule30Orbit.Slide
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open Annulus DigitPack RungBound
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

private theorem right {x y n j : Nat} {s : State}
    (a : n+2≤x) (b : n+2≤y) (u : seen x n s) (v : seen y n s)
    (l : j=0 ∨ j<(scan n s x).2) (e : Rim x y j n) :
    (scan n s x).1=(scan n s y).1 := by
  induction n generalizing x y s j with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan]
    rw [scan] at l
    cases h : (row s).skip with
    | true =>
      simp only [h,ite_true] at l ⊢
      have z := (shift (by omega : 0<x) (by omega : 0<y) ((first u h).trans (first v h).symm)).mp e
      exact ih (j:=j-1) (by omega) (by omega) (retreat u h) (retreat v h)
        (by omega) (fun i i₁ i₂ => z i (by omega) i₂)
    | false =>
      have g := travel u (by omega) h
      have f := travel v (by omega) h
      have bound : j<n+1 := by
        have r := (fit n (row s).lo x).2
        have t := (fit n (row s).hi x).2
        simp only [h,Bool.false_eq_true,ite_false] at l
        split at l <;> omega
      have z := e (n+1) bound (Nat.le_refl _)
      rw [←z] at f ⊢
      have r : Rim x y j n := fun i i₁ i₂ => e i i₁ (by omega)
      cases m : actual x (n+1) <;>
        simp only [go,h,m,Bool.false_eq_true,ite_false,ite_true] at l g f ⊢
      · exact ih (by omega) (by omega) g f l r
      rw [ih (by omega) (by omega) g f l r]

theorem shared {x y w j : Nat} (a : w+2≤x) (b : w+2≤y) (l : j<depth w x) (e : Rim x y j w) :
    rank w x=rank w y :=
  right (s:=0) a b (.inr (initial _ _)) (.inr (initial _ _)) (.inr l) e

theorem shifted {T h w x y k j : Nat} (p : 0<h) (q : Regular h T)
    (a : w+2≤x) (b : w+2≤y) (l : 0<k) (z : k+j≤depth w x)
    (e : Rim x y j w) (u : ¬Read x y w) :
    2+k≤T+h := by
  have r := shared a b (by omega : j<depth w x) e
  obtain ⟨g,v⟩ := collision a b r
  let f := fun i : Nat => if i=0 then x-depth w x else y-depth w x
  have c : Common f 2 k := by
    intro i _ i' z'
    simp only [f,ite_true]
    split
    · rfl
    exact ((v j (by omega)).mp e i' (by omega)).symm
  apply Grow.bound p q (by decide : 2≤2) c
  intro i j l' r' eq
  rw [show i=0 by omega, show j=1 by omega] at eq
  exact u ((fibres a b r).mpr (by rw [←g]; exact fun j _ => eq j))

theorem shifted_problem1 (z : ∀ k : Nat, 0<k → ∃ w x y j : Nat,
    w+2≤x ∧ w+2≤y ∧ k+j≤depth w x ∧ Rim x y j w ∧ ¬Read x y w) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,_,a,b,d,e,u⟩ := z (T+h) (by omega)
  have := shifted p q a b (by omega : 0<T+h) d e u
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Slide
