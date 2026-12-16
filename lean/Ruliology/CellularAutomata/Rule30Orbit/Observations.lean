module

public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Extension
public import Ruliology.CellularAutomata.Rule30Orbit.Game

/-!
# Rule 30 orbit comparisons — Observations

Translate two compatible observations into an exclusion at a fixed
onset and period. Use return chains and split spacing to track the required
depth and timing.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.GreedyRung
open Rule30Jen Rule30Prize EastCode Stock
set_option maxHeartbeats 1800000

abbrev RowBits := Nat → Bool

def Hit (w : RowBits) (r k : Nat) :=
  ∃ m, k+3*m+3≤r ∧ w (k+1)=false ∧
    (∀ j, j<3*m+1 → w (k+2+j)=true) ∧ w (k+3*m+3)=false

/-- The pair after d inverse steps. The second initial bit may be arbitrary. -/
def walk (w : RowBits) (k : Nat) : Nat → Bool × Bool
  | 0 => (true,false)
  | d+1 => let p := walk w k d
           (rule (w (k-d)) p.1 p.2,p.1)

def predRow (w : RowBits) (k i : Nat) := (walk w k (k-i)).1

/-- At each step choose the rightmost available start and retain only
the prefix whose predecessor is forced by that start. -/
def Greedy (w : RowBits) (r : Nat) : Nat → Prop
  | 0 => True
  | n+1 => ∃ k, Hit w r k ∧ (∀ j, Hit w r j → j≤k) ∧ Greedy (predRow w k) k n

private theorem hit_iff {w : RowBits} {r t : Nat}
    (a : ∀ i, 1≤i → i≤r → w i=actual t i) (k : Nat) :
    Hit w r k ↔ ∃ m, k+3*m+3≤r ∧ Mark t k m := by
  constructor
  · rintro ⟨m,b,c,d,e⟩
    refine ⟨m,b,?_,fun j hj => ?_,?_⟩
    · rwa [←a _ (by omega) (by omega)]
    · rw [←a _ (by omega) (by omega)];exact d j hj
    · rwa [←a _ (by omega) (by omega)]
  · rintro ⟨m,b,c,d,e⟩
    refine ⟨m,b,?_,fun j hj => ?_,?_⟩
    · rwa [a _ (by omega) (by omega)]
    · rw [a _ (by omega) (by omega)];exact d j hj
    · rwa [a _ (by omega) (by omega)]

theorem forced {w : RowBits} {r t k : Nat}
    (a : ∀ i, 1≤i → i≤r → w i=actual (t+1) i) (v : Hit w r k) :
    ∀ i, i≤k → predRow w k i = actual t i := by
  obtain ⟨m,b,h⟩ := (hit_iff a k).mp v
  have black := Stock.black h
  have go (d : Nat) (u : d≤k) :
      (walk w k d).1=actual t (k-d) ∧
      (0<d → (walk w k d).2=actual t (k-d+1)) := by
    induction d with
    | zero => exact ⟨black.symm,fun l => by omega⟩
    | succ d ih =>
      obtain ⟨f,g⟩ := ih (by omega)
      simp only [walk,f]
      constructor
      · rw [a _ (by omega) (by omega)]
        have y := actual_law t (k-(d+1))
        rw [show k-(d+1)+1=k-d by omega, show k-(d+1)+2=k-d+1 by omega] at y
        rw [y]
        by_cases z : 0<d
        · rw [g z]
          exact (show ∀ a b c, rule (rule a b c) b c=a by decide) _ _ _
        · rw [show d=0 by omega,Nat.sub_zero,black]
          exact (show ∀ a b c, rule (rule a true b) true c=a by decide) _ _ _
      · intro _;rw [show k-(d+1)+1=k-d by omega]
  intro i l
  unfold predRow
  rw [(go _ (by omega)).1,show k-(k-i)=i by omega]

private theorem maximum {f : Nat → Prop} {k r : Nat} (v : f k)
    (b : ∀ i, f i → i≤r) : ∃ j, f j ∧ ∀ i, f i → i≤j := by
  induction r with
  | zero => exact ⟨k,v,fun i h => Nat.le_trans (b i h) (Nat.zero_le _)⟩
  | succ r ih =>
    by_cases e : f (r+1)
    · exact ⟨_,e,b⟩
    · apply ih
      intro i l
      have := b i l
      have : i≠r+1 := fun h => e (h ▸ l)
      omega

theorem exact_test {t r n : Nat} {w : RowBits}
    (a : ∀ i, 1≤i → i≤r → w i=actual t i) :
    Greedy w r n ↔ Ladder t r n := by
  induction n generalizing t r w with
  | zero => exact Iff.rfl
  | succ n ih =>
    cases t with
    | zero =>
      constructor
      · rintro ⟨k,b,_⟩
        obtain ⟨m,_,_,d,_⟩ := (hit_iff a k).mp b
        have g := d 0 (by omega)
        simp [actual,cell] at g;omega
      · rintro ⟨z,_⟩;omega
    | succ t =>
      constructor
      · rintro ⟨k,b,_,q⟩
        obtain ⟨m,c,d⟩ := (hit_iff a k).mp b
        exact ⟨by omega,k,m,c,d,(ih (t:=t) (fun i _ h => forced a b i h)).mp q⟩
      · rintro ⟨_,i,m,c,d,q⟩
        have e := (hit_iff a i).mpr ⟨m,c,d⟩
        obtain ⟨k,u,v⟩ := maximum (r:=r) e (fun j h => by obtain ⟨_,l,_⟩:=h;omega)
        refine ⟨k,u,v,(ih (t:=t) (fun j _ h => forced a u j h)).mpr ?_⟩
        have le := v i e
        cases n with
        | zero => trivial
        | succ n =>
          obtain ⟨p,k,m,l,j,z⟩ := q
          exact ⟨p,k,m,by omega,j,z⟩

end Ruliology.CellularAutomata.Rule30Orbit.GreedyRung

namespace Ruliology.CellularAutomata.Rule30Orbit.ShortMark
open Rule30Jen EastCode Stock
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000

private def B (n : Nat) : Prop := (0xfbcbf0cbfb00f0cbfbcb0000fb00f0cb : Nat).testBit n = true
private def L1 (n : Nat) : Prop := (0xcbf0cb3b00f0cb0b0b00003b00f0cb : Nat).testBit n = true
private def L2 (n : Nat) : Prop := (0xcbf0cb3b00f0cb0b0b00003b00f00b : Nat).testBit n = true
private def R1 (n : Nat) : Prop := (0xd30b00c3d300d003d30b0000d3000003 : Nat).testBit n = true
private def R2 (n : Nat) : Prop := (0x800900838300c0018309000090000001 : Nat).testBit n = true
private def R3 (n : Nat) : Prop := (0x800800838200c0018209000090000001 : Nat).testBit n = true
private def R4 (n : Nat) : Prop := (0x80080083820040018209000090000001 : Nat).testBit n = true
private def C (n : Nat) : Prop := (0x80083020040010209000010000001 : Nat).testBit n = true
private def P1 (n : Nat) : Prop := (0x80083020040000209000010000000 : Nat).testBit n = true
private def P2 (n : Nat) : Prop := (0x80080020040000209000010000000 : Nat).testBit n = true
private def P3 (n : Nat) : Prop := (0x80080020040000200000010000000 : Nat).testBit n = true
private def P4 (n : Nat) : Prop := (0x80080000040000200000010000000 : Nat).testBit n = true
private def next (n : Nat) : Nat := if n=28 then 103 else if n=57 then 78 else if n=78 then 115 else if n=103 then 57 else if n=115 then 28 else 0
private def code (a b c d e f g : Bool) : Nat := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat
private def safe (a b c : Bool) := ¬(a=false ∧ b=true ∧ c=false)
private theorem init : ∀ a b c d e f g : Bool, safe a b c → safe b c d → safe c d e → safe d e f → safe e f g → B (code a b c d e f g) := by unfold safe B;decide
private theorem bits : ∀ a b c d e f g : Bool, let n := code a b c d e f g; a=n.testBit 0 ∧ b=n.testBit 1 ∧ (P4 n → next (next (next (next (next n))))=n) := by unfold P4;decide
private theorem localstep : ∀ z a b c d e f g h : Bool,
    let x := code a b c d e f g
    let y := code (rule z a b) (rule a b c) (rule b c d) (rule c d e) (rule d e f) (rule e f g) (rule f g h)
    B x → B y →
    L1 y ∧
    (L1 x → L2 y) ∧
    R1 x ∧
    (R1 y → R2 x) ∧
    (R2 y → R3 x) ∧
    (R3 y → R4 x) ∧
    (L2 x → R4 x → C x) ∧
    (C x → C y → x ≠ 0 → P1 y) ∧
    (P1 x → C y → P2 y) ∧
    (P2 x → C y → P3 y) ∧
    (P3 x → C y → P4 y) ∧
    (P4 x → C y → P4 y ∧ y = next x) := by unfold B L1 L2 R1 R2 R3 R4 C P1 P2 P3 P4;decide

private def w (k t : Nat) :=
  code (actual t (k+1)) (actual t (k+2)) (actual t (k+3)) (actual t (k+4))
    (actual t (k+5)) (actual t (k+6)) (actual t (k+7))

private theorem tick {k t : Nat} (a : B (w k t)) (b : B (w k (t+1))) :
    let x := w k t
    let y := w k (t+1)
    L1 y ∧ (L1 x → L2 y) ∧ R1 x ∧ (R1 y → R2 x) ∧ (R2 y → R3 x) ∧
    (R3 y → R4 x) ∧ (L2 x → R4 x → C x) ∧ (C x → C y → x ≠ 0 → P1 y) ∧
    (P1 x → C y → P2 y) ∧ (P2 x → C y → P3 y) ∧ (P3 x → C y → P4 y) ∧
    (P4 x → C y → P4 y ∧ y = next x) := by
  unfold w at b ⊢
  rw [actual_law t k,actual_law t (k+1),actual_law t (k+2),actual_law t (k+3),
      actual_law t (k+4),actual_law t (k+5),actual_law t (k+6)] at b ⊢
  exact localstep _ _ _ _ _ _ _ _ _ a b

private theorem deadline (k s p : Nat) (pos : 0<p)
    (e : ∀ t, s≤t → t≤2*s+k+p+1 → w k (t+p)=w k t) : False := by
  let i : Int := ↑(k+1:Nat)
  have bin (t : Nat) : cell t i=(w k t).testBit 0 ∧ cell t (i+1)=(w k t).testBit 1 := by
    rw [show i+1=↑(k+2:Nat) by unfold i;omega]
    exact ⟨(bits _ _ _ _ _ _ _).1,(bits _ _ _ _ _ _ _).2.1⟩
  have walk (d t : Nat) (l : s≤t) (u : t+d≤2*s+k+p+1) :
      cell (t+p) (i-d) = cell t (i-d) ∧ cell (t+p) (i-d+1) = cell t (i-d+1) := by
    induction d generalizing t with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      rw [(bin (t+p)).1,(bin (t+p)).2,e t l u,(bin t).1,(bin t).2]
      exact ⟨rfl,rfl⟩
    | succ d ih =>
      have a := ih t l (by omega)
      have b := ih (t+1) (by omega) (by omega)
      rw [show i-↑(d+1:Nat)+1=i-d by omega, show i-↑(d+1:Nat)=i-d-1 by omega]
      refine ⟨?_,a.1⟩
      rw [cell_left,cell_left t,show t+p+1=t+1+p by omega,b.1,a.1,a.2]
  have h := (walk (k+1+s+p) s (by omega) (by omega)).1
  rw [show i-↑(k+1+s+p:Nat) = -↑(s+p:Nat) by unfold i;omega,
      cell_left_edge,cell_eq_false_of_lt s _ (by omega)] at h
  contradiction

/-- Every prescribed seven-site strict eastern window of the singleton
has an isolated black cell (both flanking white sites inside the window)
after any given floor, with an explicit age bound. -/
theorem timed (k A : Nat) :
    ∃ t i, A≤t ∧ t≤4*A+3*k+37 ∧ k≤i ∧ i≤k+4 ∧ Mark t i 0 := by
  let U := 4*A+3*k+37
  apply Classical.byContradiction
  intro bad
  have good (t : Nat) (l : A≤t) (u : t≤U) : B (w k t) := by
    have h (i : Nat) (a : k≤i) (b : i≤k+4) :
        safe (actual t (i+1)) (actual t (i+2)) (actual t (i+3)) := by
      rintro ⟨d,e,f⟩
      exact bad ⟨t,i,l,u,a,b,d,fun j hj => by rw [show j=0 by omega];exact e,f⟩
    exact init _ _ _ _ _ _ _ (h k (by omega) (by omega)) (h (k+1) (by omega) (by omega))
      (h (k+2) (by omega) (by omega)) (h (k+3) (by omega) (by omega))
      (h (k+4) (by omega) (by omega))
  have step := fun (t : Nat) (l : A≤t) (u : t<U) => tick (good t l (by omega)) (good (t+1) (by omega) u)
  have core (t : Nat) (l : A+2≤t) (u : t+4≤U) : C (w k t) := by
    have a := step (t-2) (by omega) (by omega)
    have b := step (t-1) (by omega) (by omega)
    rw [show t-2+1=t-1 by omega] at a
    rw [show t-1+1=t by omega] at b
    have c := step t (by omega) (by omega)
    have d := step (t+1) (by omega) (by omega)
    have e := step (t+2) (by omega) (by omega)
    have f := step (t+3) (by omega) (by omega)
    exact c.2.2.2.2.2.2.1 (b.2.1 a.1)
      (c.2.2.2.2.2.1 (d.2.2.2.2.1 (e.2.2.2.1 f.2.2.1)))
  obtain ⟨t,l,u,m⟩ : ∃ t, A+2≤t ∧ t≤2*A+k+7 ∧ w k t ≠ 0 := by
    apply Classical.byContradiction
    intro no
    have z (x : Nat) (b : A+2≤x) (c : x≤2*A+k+7) : w k x=0 :=
      Classical.byContradiction (fun r => no ⟨x,b,c,r⟩)
    apply deadline k (A+2) 1 (by decide)
    intro x b c
    rw [z _ (by omega) (by omega), z x b (by omega)]
  unfold U at *
  have t1 := (step t (by omega) (by omega)).2.2.2.2.2.2.2.1
    (core t l (by omega)) (core (t+1) (by omega) (by omega)) m
  have t2 := (step (t+1) (by omega) (by omega)).2.2.2.2.2.2.2.2.1 t1 (core (t+2) (by omega) (by omega))
  have t3 := (step (t+2) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.1 t2 (core (t+3) (by omega) (by omega))
  have t4 := (step (t+3) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.1 t3 (core (t+4) (by omega) (by omega))
  have stable (x : Nat) (a : t+4≤x) (b : x+4≤4*A+3*k+37) : P4 (w k x) := by
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases r : x+1=t+4
      · rw [r];exact t4
      exact ((step x (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2
        (ih (by omega) (by omega)) (core _ (by omega) b)).1
  have mov (x : Nat) (a : t+4≤x) (b : x+5≤4*A+3*k+37) : w k (x+1) = next (w k x) :=
    ((step x (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2
      (stable x a (by omega)) (core _ (by omega) b)).2
  apply deadline k (t+4) 5 (by decide)
  intro x a b
  rw [mov (x+4) (by omega) (by omega),mov (x+3) (by omega) (by omega),
      mov (x+2) (by omega) (by omega),mov (x+1) (by omega) (by omega),mov x a (by omega)]
  exact (bits _ _ _ _ _ _ _).2.2 (stable x a (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.ShortMark

/-! A finite-check interface for finding two consecutive rungs at any eastern
offset. Words are observed on indices 1 through n. Indices 0 and n+1 on the
input word give free boundary bits. The application below does not assume a
corresponding pair of recurrent extensions. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.TwoRung
open Rule30Jen EastCode Stock
set_option maxHeartbeats 3000000

abbrev Row := Nat → Bool

def mark (x : Row) (i m : Nat) :=
  x (i+1)=false ∧ (∀ j, j<3*m+1 → x (i+2+j)=true) ∧ x (i+3*m+3)=false

def hit (n : Nat) (x y : Row) :=
  ∃ i a j b, i+3*a+3≤j ∧ j+3*b+3≤n ∧ mark x i a ∧ mark y j b

def free (n : Nat) (x y : Row) :=
  (∀ i, i<n → y (i+1)=rule (x i) (x (i+1)) (x (i+2))) ∧ ¬hit n x y

def rot (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (rot f x n)

/-- Rounds of simultaneous source/sink pruning per width, followed by
a finite periodic prediction on any surviving strip. -/
structure Cert (N P : Nat) where
  rounds : Nat → Nat
  keep : Nat → Nat → Row → Prop
  tag : Row → Nat
  next : Nat → Nat
  start : ∀ x, keep 0 (rounds 0) x
  grow : ∀ n, n<N → ∀ x, keep n (rounds n) x →
      keep n (rounds n) (fun i => x (i+1)) → keep (n+1) 0 x
  peel : ∀ n, 0<n → n≤N → ∀ j, j<rounds n → ∀ x y z,
      keep n j x → keep n j y → keep n j z → free n x y → free n y z → keep n (j+1) y
  move : ∀ x y, keep N (rounds N) x → keep N (rounds N) y → free N x y → tag y = next (tag x)
  period : ∀ x, keep N (rounds N) x → rot next (tag x) P = tag x
  read : ∀ x y, keep N (rounds N) x → keep N (rounds N) y → tag x = tag y →
      x 1=y 1 ∧ x 2=y 2

def cost (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost r n + r (n+1)

def row (d t : Nat) : Row := fun i => actual t (d+i)

private theorem sub {n N k d t : Nat} (a : k≤d) (b : d+n≤k+N)
    (m : hit n (row d t) (row d (t+1))) : hit N (row k t) (row k (t+1)) := by
  obtain ⟨i,c,j,e,p,q,u,v⟩ := m
  have lift (t i c : Nat) (m : mark (row d t) i c) : mark (row k t) (d-k+i) c := by
    unfold mark row at *
    simpa only [← Nat.add_assoc, Nat.add_sub_cancel' a] using m
  exact ⟨d-k+i,c,d-k+j,e,by omega,by omega,lift _ _ _ u,lift _ _ _ v⟩

private theorem survives {N P A B k : Nat} (c : Cert N P)
    (none : ∀ t, A≤t → t<B → ¬hit N (row k t) (row k (t+1))) :
    ∀ n, n≤N → ∀ d, k≤d → d+n≤k+N → ∀ t, A+cost c.rounds n≤t → t+cost c.rounds n≤B →
      c.keep n (c.rounds n) (row d t) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ => c.start _
  | succ n ih =>
    intro l d a b
    have f (t : Nat) (u : A≤t) (v : t<B) : free (n+1) (row d t) (row d (t+1)) := by
      refine ⟨fun i _ => ?_,fun m => none t u v (sub a b m)⟩
      unfold row
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact actual_law t (d+i)
    have run (j : Nat) (q : j≤c.rounds (n+1)) :
        ∀ t, A+cost c.rounds n+j≤t → t+cost c.rounds n+j≤B → c.keep (n+1) j (row d t) := by
      induction j with
      | zero =>
        intro t u v
        refine c.grow n l _ (ih (by omega) d a (by omega) t (by omega) (by omega)) ?_
        have e : (fun i => row d t (i+1)) = row (d+1) t := by
          funext i
          unfold row
          rw [show d+(i+1)=d+1+i by omega]
        rw [e]
        exact ih (by omega) _ (by omega) (by omega) t (by omega) (by omega)
      | succ j prev =>
        intro t u v
        have s := prev (by omega)
        have g := f (t-1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1≤t)] at g
        exact c.peel _ (by omega) l j q _ _ _ (s (t-1) (by omega) (by omega))
          (s t (by omega) (by omega)) (s (t+1) (by omega) (by omega)) g (f t (by omega) (by omega))
    intro t u v
    rw [cost] at u v
    exact run _ (Nat.le_refl _) t (by omega) (by omega)

private theorem deadline (k s p : Nat) (pos : 0<p)
    (e : ∀ t, s≤t → t≤2*s+k+p+1 →
      row k (t+p) 1=row k t 1 ∧ row k (t+p) 2=row k t 2) : False := by
  let i : Int := ↑(k+1:Nat)
  have walk (d t : Nat) (l : s≤t) (u : t+d≤2*s+k+p+1) :
      cell (t+p) (i-d) = cell t (i-d) ∧ cell (t+p) (i-d+1) = cell t (i-d+1) := by
    induction d generalizing t with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      rw [show i+1=↑(k+2:Nat) by unfold i;omega]
      exact e t l u
    | succ d ih =>
      have a := ih t l (by omega)
      have b := ih (t+1) (by omega) (by omega)
      rw [show i-↑(d+1:Nat)+1=i-d by omega, show i-↑(d+1:Nat)=i-d-1 by omega]
      refine ⟨?_,a.1⟩
      rw [cell_left,cell_left t,show t+p+1=t+1+p by omega,b.1,a.1,a.2]
  have h := (walk (k+1+s+p) s (by omega) (by omega)).1
  rw [show i-↑(k+1+s+p:Nat) = -↑(s+p:Nat) by unfold i;omega,
      cell_left_edge,cell_eq_false_of_lt s _ (by omega)] at h
  contradiction

/-- The time bound pays three times the total number of deletion rounds.
The returned pair is a pair of markers on consecutive actual singleton rows. -/
theorem sound {N P : Nat} (c : Cert N P) (pos : 0<P) (k A : Nat) :
    ∃ t, A≤t ∧ t<2*A+3*cost c.rounds N+k+2*P+1 ∧ hit N (row k t) (row k (t+1)) := by
  let r := cost c.rounds N
  let B := 2*A+3*r+k+2*P+1
  apply Classical.byContradiction
  intro no
  have none (t : Nat) (l : A≤t) (u : t<B) := fun m => no ⟨t,l,u,m⟩
  have keep := survives (k:=k) (A:=A) (B:=B) c none N (Nat.le_refl _) k (by omega) (by omega)
  apply deadline k (A+r) P pos
  intro t a b
  have saved (j : Nat) (l : j≤P) : c.keep N (c.rounds N) (row k (t+j)) := by
    apply keep <;> unfold B r at * <;> omega
  have go (j : Nat) (l : j≤P) : c.tag (row k (t+j)) = rot c.next (c.tag (row k t)) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [rot,← ih (by omega),← Nat.add_assoc]
      refine c.move _ _ (saved j (by omega)) (saved (j+1) l) ⟨fun i _ => ?_,none _ (by omega) ?_⟩
      · unfold row
        rw [← Nat.add_assoc,← Nat.add_assoc]
        exact actual_law _ _
      unfold B
      omega
  exact c.read _ _ (saved P (Nat.le_refl _)) (saved 0 (by omega))
    ((go P (Nat.le_refl _)).trans (c.period _ (saved 0 (by omega))))

theorem timed {N P : Nat} (c : Cert N P) (pos : 0<P) (k A : Nat) :
    ∃ t, A≤t ∧ t≤2*A+3*cost c.rounds N+k+2*P+3 ∧ Ladder t (k+N) 2 := by
  obtain ⟨t,l,u,i,a,j,b,p,q,h,g⟩ := sound c pos k (A+1)
  have lift (t i a : Nat) (v : mark (row k t) i a) : Mark t (k+i) a := by
    unfold mark row at v
    unfold Mark
    simpa only [Nat.add_assoc] using v
  exact ⟨t+1,by omega,by omega,by omega,k+j,b,by omega,lift _ _ _ g,
    by omega,k+i,a,by omega,lift _ _ _ h,trivial⟩

end Ruliology.CellularAutomata.Rule30Orbit.TwoRung

/-! A finite-check interface for finding consecutive rungs at any eastern
offset. Words are observed on indices 1 through n. Indices 0 and n+1 on the
input word give free boundary bits. The application below does not assume a
corresponding pair of recurrent extensions. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.Rotor
open Rule30Jen EastCode Stock GreedyRung
set_option maxHeartbeats 3000000

abbrev Row := Nat → Bool

def hit (h n : Nat) (x y : Row) :=
  ∃ j, Hit y n j ∧ Greedy x j h

def free (h n : Nat) (x y : Row) :=
  (∀ i, i<n → y (i+1)=rule (x i) (x (i+1)) (x (i+2))) ∧ ¬hit h n x y

def rot (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (rot f x n)

/-- Rounds of simultaneous source/sink pruning per width, followed by
a finite periodic prediction on any surviving strip. -/
structure Cert (h N P : Nat) where
  rounds : Nat → Nat
  keep : Nat → Nat → Row → Prop
  tag : Row → Nat
  next : Nat → Nat
  start : ∀ x, keep 0 (rounds 0) x
  grow : ∀ n, n<N → ∀ x, keep n (rounds n) x →
      keep n (rounds n) (fun i => x (i+1)) → keep (n+1) 0 x
  peel : ∀ n, 0<n → n≤N → ∀ j, j<rounds n → ∀ x y z,
      keep n j x → keep n j y → keep n j z → free h n x y → free h n y z → keep n (j+1) y
  move : ∀ x y, keep N (rounds N) x → keep N (rounds N) y → free h N x y → tag y = next (tag x)
  period : ∀ x, keep N (rounds N) x → rot next (tag x) P = tag x
  read : ∀ x y, keep N (rounds N) x → keep N (rounds N) y → tag x = tag y →
      x 1=y 1 ∧ x 2=y 2

def cost (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost r n + r (n+1)

def row (d t : Nat) : Row := fun i => actual t (d+i)

private theorem widen {t n N h : Nat} (l : n≤N) (q : Ladder t n h) : Ladder t N h := by
  cases h with
  | zero => trivial
  | succ h =>
    obtain ⟨p,i,m,b,w,t⟩ := q
    exact ⟨p,i,m,by omega,w,t⟩

private theorem liftHit {t d n j : Nat} {x : Row}
    (a : ∀ i, 1≤i → i≤n → x i=row d t i) (q : Hit x n j) :
    Hit (actual t) (d+n) (d+j) := by
  obtain ⟨m,b,c,e,f⟩ := q
  rw [a _ (by omega) (by omega)] at c f
  refine ⟨m,by omega,?_,fun i u => ?_,?_⟩
  · simpa only [row,Nat.add_assoc] using c
  · have g := e i u
    rw [a _ (by omega) (by omega)] at g
    simpa only [row,Nat.add_assoc] using g
  simpa only [row,Nat.add_assoc] using f

private theorem liftGreedy {h t d n : Nat} {x : Row}
    (a : ∀ i, 1≤i → i≤n → x i=row d t i) (q : Greedy x n h) : Ladder t (d+n) h := by
  induction h generalizing n t x with
  | zero => trivial
  | succ h ih =>
    obtain ⟨j,g,_,z⟩ := q
    have v := liftHit a g
    have le : j≤n := by obtain ⟨_,b,_⟩ := g;omega
    have mark : ∃ m, d+j+3*m+3≤d+n ∧ Mark t (d+j) m := by
      obtain ⟨m,b,c,e,f⟩ := v
      exact ⟨m,b,c,e,f⟩
    cases t with
    | zero =>
      obtain ⟨_,_,_,e,_⟩ := mark
      have := e 0 (by omega)
      simp [actual,cell] at this;omega
    | succ t =>
      obtain ⟨m,b,u⟩ := mark
      refine ⟨by omega,d+j,m,b,u,ih (t:=t) ?_ z⟩
      intro i l r
      have eq (k : Nat) (s : k≤j) : walk x j k = walk (actual (t+1)) (d+j) k := by
        induction k with
        | zero => rfl
        | succ k prev =>
          rw [walk,walk,prev (by omega),a _ (by omega) (by omega)]
          unfold row
          rw [show d+(j-k)=d+j-k by omega]
      have f := forced (t:=t) (fun _ _ _ => rfl) v (d+i) (by omega)
      unfold predRow at f ⊢
      rw [eq _ (by omega),←show d+j-(d+i)=j-i by omega]
      exact f

theorem success {h n t d : Nat} (m : hit h n (row d t) (row d (t+1))) :
    Ladder (t+1) (d+n) (h+1) := by
  obtain ⟨j,b,q⟩ := m
  obtain ⟨m,l,p,s,z⟩ := liftHit (t:=t+1) (d:=d) (fun _ _ _ => rfl) b
  exact ⟨by omega,d+j,m,l,⟨p,s,z⟩, liftGreedy (d:=d) (t:=t) (fun _ _ _ => rfl) q⟩

private theorem survives {h N P A B k : Nat} (c : Cert h N P)
    (none : ∀ t, A≤t → t<B → ¬Ladder (t+1) (k+N) (h+1)) :
    ∀ n, n≤N → ∀ d, k≤d → d+n≤k+N → ∀ t, A+cost c.rounds n≤t → t+cost c.rounds n≤B →
      c.keep n (c.rounds n) (row d t) := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ => c.start _
  | succ n ih =>
    intro l d a b
    have f (t : Nat) (u : A≤t) (v : t<B) : free h (n+1) (row d t) (row d (t+1)) := by
      refine ⟨fun i _ => ?_,fun m => none t u v (widen b (success m))⟩
      unfold row
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact actual_law t (d+i)
    have run (j : Nat) (q : j≤c.rounds (n+1)) :
        ∀ t, A+cost c.rounds n+j≤t → t+cost c.rounds n+j≤B → c.keep (n+1) j (row d t) := by
      induction j with
      | zero =>
        intro t u v
        refine c.grow n l _ (ih (by omega) d a (by omega) t (by omega) (by omega)) ?_
        have e : (fun i => row d t (i+1)) = row (d+1) t := by
          funext i
          unfold row
          rw [show d+(i+1)=d+1+i by omega]
        rw [e]
        exact ih (by omega) _ (by omega) (by omega) t (by omega) (by omega)
      | succ j prev =>
        intro t u v
        have s := prev (by omega)
        have g := f (t-1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1≤t)] at g
        exact c.peel _ (by omega) l j q _ _ _ (s (t-1) (by omega) (by omega))
          (s t (by omega) (by omega)) (s (t+1) (by omega) (by omega)) g (f t (by omega) (by omega))
    intro t u v
    rw [cost] at u v
    exact run _ (Nat.le_refl _) t (by omega) (by omega)

private theorem deadline (k s p : Nat) (pos : 0<p)
    (e : ∀ t, s≤t → t≤2*s+k+p+1 →
      row k (t+p) 1=row k t 1 ∧ row k (t+p) 2=row k t 2) : False := by
  let i : Int := ↑(k+1:Nat)
  have walk (d t : Nat) (l : s≤t) (u : t+d≤2*s+k+p+1) :
      cell (t+p) (i-d) = cell t (i-d) ∧ cell (t+p) (i-d+1) = cell t (i-d+1) := by
    induction d generalizing t with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      rw [show i+1=↑(k+2:Nat) by unfold i;omega]
      exact e t l u
    | succ d ih =>
      have a := ih t l (by omega)
      have b := ih (t+1) (by omega) (by omega)
      rw [show i-↑(d+1:Nat)+1=i-d by omega, show i-↑(d+1:Nat)=i-d-1 by omega]
      refine ⟨?_,a.1⟩
      rw [cell_left,cell_left t,show t+p+1=t+1+p by omega,b.1,a.1,a.2]
  have h := (walk (k+1+s+p) s (by omega) (by omega)).1
  rw [show i-↑(k+1+s+p:Nat) = -↑(s+p:Nat) by unfold i;omega,
      cell_left_edge,cell_eq_false_of_lt s _ (by omega)] at h
  contradiction

/-- Any finite pruning certificate produces fixed-width ladders for the
singleton, with a deadline that depends explicitly on the starting age. -/
theorem timed {h N P : Nat} (c : Cert h N P) (pos : 0<P) (k A : Nat) :
    ∃ t, A≤t ∧ t≤2*A+3*cost c.rounds N+k+2*P+1 ∧ Ladder t (k+N) (h+1) := by
  let r := cost c.rounds N
  let B := 2*A+3*r+k+2*P+1
  apply Classical.byContradiction
  intro no
  have none (t : Nat) (l : A≤t) (u : t<B) : ¬Ladder (t+1) (k+N) (h+1) := fun m => no ⟨t+1,by omega,u,m⟩
  have keep := survives (k:=k) (A:=A) (B:=B) c none N (Nat.le_refl _) k (by omega) (by omega)
  apply deadline k (A+r) P pos
  intro t a b
  have saved (j : Nat) (l : j≤P) : c.keep N (c.rounds N) (row k (t+j)) := by
    apply keep <;> unfold B r at * <;> omega
  have go (j : Nat) (l : j≤P) : c.tag (row k (t+j)) = rot c.next (c.tag (row k t)) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [rot,← ih (by omega),← Nat.add_assoc]
      refine c.move _ _ (saved j (by omega)) (saved (j+1) l) ⟨fun i _ => ?_,fun m => none _ (by omega) ?_ (success m)⟩
      · unfold row
        rw [← Nat.add_assoc,← Nat.add_assoc]
        exact actual_law _ _
      unfold B
      omega
  exact c.read _ _ (saved P (Nat.le_refl _)) (saved 0 (by omega))
    ((go P (Nat.le_refl _)).trans (c.period _ (saved 0 (by omega))))

end Ruliology.CellularAutomata.Rule30Orbit.Rotor

namespace Ruliology.CellularAutomata.Rule30Orbit.ReturnGraph
open Rule30Jen Rule30Prize Coupling Stock EastCode WestTree
set_option maxHeartbeats 2000000

/-- The floor applies to the decoded ages.  The height, width, number of
omitted cells, and both ages are allowed to vary separately at every edge. -/
def Edge (h A a b : Nat) : Prop :=
  ∃ x y n j r i : Nat, A+n+j≤x ∧ A+n+j≤y ∧ i<n ∧
    Ladder x r (n+j) ∧ Annulus.Rim x y j r ∧
    (x-(n+j)+i)%h=a ∧ (y-(n+j)+i)%h=b

/-- No nonzero rotational symmetry on residues. -/
def Primitive (h : Nat) (f : Nat → Bool) : Prop :=
  ∀ d, 0<d → d<h → ∃ a, a<h ∧ f a≠f ((a+d)%h)

def Sound (h A : Nat) (f : Nat → Bool) : Prop :=
  ∀ a b, Edge h A a b → f a=f b

/-- A formulation of undirected graph connectivity using binary cuts. -/
def Joined (h A a b : Nat) : Prop :=
  ∀ f, Sound h A f → f a=f b

theorem edge {h A a b : Nat} (e : Edge h A a b) : Joined h A a b :=
  fun _ s => s a b e

theorem join {h A a b c : Nat} (e : Joined h A a b) (d : Joined h A b c) :
    Joined h A a c := fun f s => (e f s).trans (d f s)

/-- The phases inherit a binary coloring from an actual periodic tail.
The coloring respects all edges even if they used unrelated ladders. -/
theorem respects {h T A : Nat} (p : 0<h) (q : Regular h T) (l : T≤A) :
    ∃ f, Sound h A f ∧ ∀ t, T≤t → f (t%h)=center t := by
  let f := fun i => center (T*h+i)
  have eq (t : Nat) (z : T≤t) : f (t%h)=center t := by
    have b := Nat.le_mul_of_pos_right T p
    exact aligned q (x:=T*h+t%h) (y:=t) (by omega) z (by
      rw [Nat.mul_comm T, Nat.mul_add_mod, Nat.mod_mod]) rfl 0
  refine ⟨f,?_,eq⟩
  rintro a b ⟨x,y,n,j,r,i,lx,ly,li,u,v,rfl,rfl⟩
  rw [eq _ (by omega),eq _ (by omega)]
  exact (Annulus.retreat (by omega : 0<n) u v).2.2.1 i li

/-- If Problem 1 fails then a single least period and a single primitive
coloring survive every sufficiently late floor. -/
theorem obstruction (bad : ¬Problem1) :
    ∃ h T f, 1<h ∧ Primitive h f ∧
      (∀ t, T≤t → f (t%h)=center t) ∧ ∀ A, T≤A → Sound h A f := by
  obtain ⟨T,h,p,q⟩ := show
      ∃ T h, 0<h ∧ Regular h T from Classical.byContradiction (fun no => bad no)
  suffices ∀ k, 0<k → Regular k T → ∃ h f, 1<h ∧ Primitive h f ∧
      (∀ t, T≤t → f (t%h)=center t) ∧ ∀ A, T≤A → Sound h A f by
    obtain ⟨v,f,b,e,u,w⟩ := this h p q
    exact ⟨v,T,f,b,e,u,w⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro pos reg
    obtain ⟨f,s,z⟩ := respects pos reg (Nat.le_refl T)
    have big : 1<k := by
      apply Classical.byContradiction
      intro small
      have m : k=1 := by omega
      subst k
      exact center_not_eventually_constant ⟨T,f 0,fun t l => by simpa only [Nat.mod_one] using (z t l).symm⟩
    by_cases prim : Primitive k f
    · refine ⟨k,f,big,prim,z,?_⟩
      rintro A b a c ⟨x,y,n,j,r,i,lx,ly,li,u,v,d,e⟩
      exact s a c ⟨x,y,n,j,r,i,by omega,by omega,li,u,v,d,e⟩
    unfold Primitive at prim
    obtain ⟨d,b⟩ := Classical.not_forall.mp prim
    have lo : 0<d := Classical.byContradiction (fun z => b (fun w => False.elim (z w)))
    have hi : d<k := Classical.byContradiction (fun z => b (fun _ w => False.elim (z w)))
    apply ih d hi lo
    intro t l
    rw [←z _ (by omega),←z _ l,←Nat.mod_add_mod t k d]
    exact (Classical.byContradiction (fun z => b (fun _ _ =>
      ⟨t%k,Nat.mod_lt t pos,z⟩))).symm

theorem of_cuts (c : ∀ h, 1<h → ∀ f, Primitive h f → ∀ A,
    ∃ a b, Edge h A a b ∧ f a≠f b) : Problem1 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨h,T,f,p,b,_,g⟩ := obstruction bad
  obtain ⟨i,j,u,v⟩ := c h p f b T
  exact v (g T (Nat.le_refl _) i j u)

/-- The graph need not be connected. Components invariant under any one
nonzero rotation suffice. This does not demand a repeated pair conflict. -/
theorem of_rotation (c : ∀ h, 1<h → ∀ A, ∃ d, 0<d ∧ d<h ∧
    ∀ a, a<h → Joined h A a ((a+d)%h)) : Problem1 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨h,T,f,p,b,_,g⟩ := obstruction bad
  obtain ⟨d,l,r,j⟩ := c h p T
  obtain ⟨a,u,v⟩ := b d l r
  exact v (j a u f (g T (Nat.le_refl _)))


/-- For a proper divisor d one may omit the final edge of each d-chain.
The remaining h-d connections may be provided by many short returns. -/
theorem wrap {h A d : Nat} (p : 0<d) (div : d ∣ h)
    (u : ∀ i, i+d<h → Joined h A i (i+d)) :
    ∀ i, i<h → Joined h A i ((i+d)%h) := by
  intro i l f s
  have red (x : Nat) (b : x<h) : f x=f (x%d) := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases small : x<d
      · rw [Nat.mod_eq_of_lt small]
      have q := u (x-d) (by omega) f s
      rw [Nat.sub_add_cancel (by omega : d≤x)] at q
      rw [←q, ih (x-d) (by omega) (by omega)]
      have m := Nat.add_mod_right (x-d) d
      rw [Nat.sub_add_cancel (by omega : d≤x)] at m
      rw [m]
  rw [red i l,red _ (Nat.mod_lt _ (by omega : 0<h)),Nat.mod_mod_of_dvd _ div,
      Nat.add_mod_right]

theorem of_chains (c : ∀ h, 1<h → ∀ A, ∃ d, 0<d ∧ d<h ∧ d ∣ h ∧
    ∀ i, i+d<h → Joined h A i (i+d)) : Problem1 := by
  apply of_rotation
  intro h big A
  obtain ⟨d,l,b,v,g⟩ := c h big A
  exact ⟨d,l,b,wrap l v g⟩

end Ruliology.CellularAutomata.Rule30Orbit.ReturnGraph

namespace Ruliology.CellularAutomata.Rule30Orbit.SplitSpacing
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix ConePin Packing
set_option maxHeartbeats 2500000

/-- Retreat a shared exterior k steps, discarding the restored innermost
bit each time.  The residual ladder reserves at least 4n−1 sites. -/
theorem reverse {x y r n k : Nat} (hn : 0<n)
    (a : Ladder (x+k) r (n+k)) (e : Annulus.Rim (x+k) (y+k) 2 r) :
    Annulus.Rim x y 2 (4*n-1) := by
  induction k generalizing r with
  | zero =>
    have := Tight.minimum a
    exact fun i l u => e i l (by omega)
  | succ k ih =>
    change Ladder (x+k+1) r (n+k+1) at a
    obtain ⟨_,j,m,b,z,g⟩ := a
    change Ladder (x+k+1-1) j (n+k) at g
    rw [Nat.add_sub_cancel] at g
    have := Tight.minimum g
    have q := Annulus.back (x:=x+k) (y:=y+k) (j:=1) (by omega) z b e
    exact ih g (fun i l u => q i (by omega) u)

/-- After an exterior match with a leading pair split, the same lag
cannot yield a second exterior match with enough rungs to meet the split
inside the common forward cone. The second visit needs no pair split. -/
theorem bridge {x y r s p k n : Nat} (hp : 2≤p) (u : 2*p+2≤r)
    (v : p+3≤4*n) (e : Annulus.Rim x y 2 r) (d : ¬Read x y 2)
    (a : Ladder (x+(p+k)) s (n+k)) (b : Annulus.Rim (x+(p+k)) (y+(p+k)) 2 s) :
    False := by
  rw [←Nat.add_assoc] at a
  rw [←Nat.add_assoc,←Nat.add_assoc] at b
  have q := reverse (by omega) a b
  have f : Outer y x 2 (r-2) := fun i l h => (e _ (by omega) (by omega)).symm
  rcases Play.different (p:=p) f d (by omega) with g | g
  · exact g (q _ (by omega) (by omega)).symm
  exact g (q _ (by omega) (by omega)).symm

/-- For height H the excluded positive shifts are 2 through
2H−2+floor((2H−1)/4).  The lag, widths, and both words are unrestricted. -/
theorem forbidden {x y r s t H : Nat} (lo : 2≤t) (hi : t≤2*H-2+(2*H-1)/4)
    (w : Ladder x r H) (e : Annulus.Rim x y 2 r) (d : ¬Read x y 2)
    (a : Ladder (x+t) s H) (b : Annulus.Rim (x+t) (y+t) 2 s) : False := by
  have := Tight.minimum w
  let k := t-(2*H-2)
  let p := t-k
  let n := H-k
  have eq : t=p+k := by unfold p k; omega
  have nk : H=n+k := by unfold n k; omega
  rw [eq,nk] at a
  rw [eq] at b
  apply bridge _ _ _ e d a b <;> unfold p n k at * <;> omega


/-- Arbitrary lag library, no upper bound on values of lags. Separate the
starting ages by at least two to avoid the consecutive-split exception. -/
theorem capacity {N K H : Nat} {x r code lag : Nat → Nat}
    (lim : ∀ i, i<N → code i<K)
    (span : ∀ i j, i<j → j<N → x i+2≤x j ∧ x j≤x i+(2*H-2+(2*H-1)/4))
    (hit : ∀ i, i<N → Ladder (x i) (r i) H ∧
      Annulus.Rim (x i) (x i+lag (code i)) 2 (r i) ∧
      ¬Read (x i) (x i+lag (code i)) 2) : N≤K := by
  have sep (i j : Nat) (ij : i<j) (l : j<N) (eq : code i=code j) : False := by
    obtain ⟨lo,hi⟩ := span i j ij l
    obtain ⟨a,e,d⟩ := hit i (by omega)
    obtain ⟨b,u,_⟩ := hit j l
    apply forbidden (t:=x j-x i) (s:=r j) (by omega) (by omega) a e d
    · rwa [show x i+(x j-x i)=x j by omega]
    rw [show x i+(x j-x i)=x j by omega,eq,show x i+lag (code j)+(x j-x i)=x j+lag (code j) by omega]
    exact u
  apply Rule30LeftUnbounded.pigeonhole _ _ code lim
  intro i j v w eq
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (sep i j h w eq)
  · exact h
  exact False.elim (sep j i h v eq.symm)

end Ruliology.CellularAutomata.Rule30Orbit.SplitSpacing
