module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30Orbit.Rays
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Mirrors

Synchronize mirror observations with the center. Classify small mirror
constraints and study the special case of a repeating 011 center.
-/

@[expose] public section

/-! On the singleton, a second periodic observable that is invertible at
the eastern endpoint of [-d,d] requires a full-speed common white path
over d successive ticks. This is a finite-window statement. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.Synchronous
open Rule30Jen Rule30Prize
set_option maxHeartbeats 1600000

/-- When the observation agrees and all other inputs agree, the eastern
endpoint agrees. Only the implication on the actual orbit is needed. -/
def Reveals (n : Nat) (f : Nat → Bool) : Prop :=
  ∀ x y, f x = f y →
    (∀ i : Int, -(n:Int)-1 ≤ i → i ≤ n → cell x i = cell y i) →
    cell x ((n:Int)+1) = cell y ((n:Int)+1)

def mirror (n t : Nat) : Bool := xor (cell t (-(n:Int)-1)) (cell t ((n:Int)+1))

theorem mirror_reveals (n : Nat) : Reveals n (mirror n) := by
  intro x y e b
  unfold mirror at e
  rw [b _ (by omega) (by omega)] at e
  exact (by decide : ∀ a b c : Bool, xor a b=xor a c → b=c) _ _ _ e

def Right (n x y : Nat) : Prop :=
  ∀ i : Int, 0 ≤ i → i ≤ n → cell x i = cell y i

def Inner (n x y : Nat) : Prop :=
  ∀ i : Int, -(n:Int) ≤ i → i ≤ n → cell x i = cell y i

/-- Both copies have a white diagonal and the bit immediately east
differs at every one of its ticks. -/
def Gates (n x y : Nat) : Prop :=
  ∀ j k : Nat, j+k=n →
    cell (x+k) j=false ∧ cell (y+k) j=false ∧
    cell (x+k) ((j:Int)+1) ≠ cell (y+k) ((j:Int)+1)

private theorem enter {n x y : Nat} (agree : Inner n x y)
    (split : cell x (-(n:Int)-1) ≠ cell y (-(n:Int)-1))
    (wall : ∀ k, k ≤ n+1 → cell (x+k) 0 = cell (y+k) 0) : Gates n x y := by
  induction n generalizing x y with
  | zero =>
    intro j k h
    rw [show k=0 by omega,show j=0 by omega]
    have center := wall 0 (by omega)
    have next := wall 1 (by omega)
    change cell x 0=cell y 0 at center
    change rule (cell x (-1)) (cell x 0) (cell x 1)=
      rule (cell y (-1)) (cell y 0) (cell y 1) at next
    exact (by decide : ∀ a b c u v w : Bool, a≠u → b=v → rule a b c=rule u v w →
      b=false ∧ v=false ∧ c≠w) _ _ _ _ _ _ split center next
  | succ n ih =>
    have narrow : Inner n (x+1) (y+1) := by
      intro i lo hi
      rw [cell,cell,agree _ (by omega) (by omega),agree _ (by omega) (by omega),
        agree _ (by omega) (by omega)]
    have moved : cell (x+1) (-(n:Int)-1) ≠ cell (y+1) (-(n:Int)-1) := by
      intro e
      apply split
      rw [show -(↑(n+1:Nat):Int)-1 = -(n:Int)-1-1 by omega,cell_left,cell_left y,e,
        agree _ (by omega) (by omega),agree _ (by omega) (by omega)]
    have h := ih narrow moved (by
      intro k hk
      rw [Nat.add_assoc,Nat.add_assoc]
      exact wall _ (by omega))
    intro j k hk
    cases k with
    | succ k =>
      rw [show x+(k+1)=x+1+k by omega,show y+(k+1)=y+1+k by omega]
      exact h j k (by omega)
    | zero =>
      rw [show j=n+1 by omega]
      have d : cell (x+1) (↑(n+1:Nat)) ≠ cell (y+1) (↑(n+1:Nat)) := by
        rw [show (↑(n+1:Nat):Int)=(n:Int)+1 by omega]
        exact (h n 0 (by omega)).2.2
      rw [cell,cell] at d
      exact (by decide : ∀ a b c u v w : Bool, a=u → b=v → rule a b c≠rule u v w →
        b=false ∧ v=false ∧ c≠w) _ _ _ _ _ _
        (agree _ (by omega) (by omega)) (agree _ (by omega) (by omega)) d

/-- Prefix equality and a common center force the opposite inner prefix too. -/
private theorem fill {n x y : Nat} (e : Right n x y)
    (wall : ∀ k, k ≤ n → cell (x+k) 0=cell (y+k) 0) : Inner n x y := by
  induction n generalizing x y with
  | zero =>
    intro i l r
    exact e i (by omega) r
  | succ n ih =>
    have now := ih (x:=x) (y:=y) (fun i l r => e i l (by omega))
      (fun k h => wall k (by omega))
    have more : Right n (x+1) (y+1) := by
      intro i l r
      by_cases h : i=0
      · subst i; exact wall 1 (by omega)
      rw [cell,cell,e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]
    have later := ih more (by
      intro k hk
      rw [Nat.add_assoc,Nat.add_assoc]
      exact wall _ (by omega))
    intro i l r
    by_cases h : 0 ≤ i
    · exact e i h r
    have c : cell x (i+1+1) = cell y (i+1+1) := by
      by_cases q : 0 ≤ i+1+1
      · exact e _ q (by omega)
      exact now _ (by omega) (by omega)
    rw [show i=i+1-1 by omega,cell_left,cell_left y,later _ (by omega) (by omega),
      now _ (by omega) (by omega),c]

/-- Two ages cannot agree at 0 and 1 up to the moving-edge deadline. -/
private theorem edge {x y : Nat} (lt : x < y)
    (wall : ∀ k, k ≤ y → cell (x+k) 0 = cell (y+k) 0)
    (head : ∀ k, k < y → cell (x+k) 1 = cell (y+k) 1) : False := by
  have left (d k : Nat) (h : d+k ≤ y) :
      cell (x+k) (-(d:Int)) = cell (y+k) (-(d:Int)) := by
    induction d using Nat.strongRecOn generalizing k with
    | ind d ih =>
      cases d with
      | zero => exact wall k (by omega)
      | succ d =>
        have other : cell (x+k) (-(d:Int)+1) = cell (y+k) (-(d:Int)+1) := by
          by_cases h : d=0
          · subst d; exact head k (by omega)
          rw [show -(d:Int)+1= -(↑(d-1:Nat):Int) by omega]
          exact ih _ (by omega) _ (by omega)
        rw [show -(↑(d+1:Nat):Int)= -(d:Int)-1 by omega,cell_left,cell_left (y+k),
          Nat.add_assoc,Nat.add_assoc,ih d (by omega) (k+1) (by omega),
          ih d (by omega) k (by omega),other]
  have q := left y 0 (by omega)
  rw [Nat.add_zero,Nat.add_zero,cell_left_edge,cell_eq_false_of_lt _ _ (by omega)] at q
  contradiction

/-- This implication needs agreement of only y+1 center bits and y
observations. At the split the two innermost prefixes still agree. -/
theorem finite {x y n : Nat} (lt : x < y) (e : Right n x y)
    {f : Nat → Bool} (hf : Reveals n f)
    (wall : ∀ k, k ≤ y → cell (x+k) 0 = cell (y+k) 0)
    (obs : ∀ k, k < y → f (x+k) = f (y+k)) :
    ∃ k, k+n < y ∧ Inner n (x+k) (y+k) ∧
      cell (x+k) (-(n:Int)-1) ≠ cell (y+k) (-(n:Int)-1) ∧
      Gates n (x+k) (y+k) := by
  apply Classical.byContradiction
  intro no
  have tail (k : Nat) (hk : k+n < y) (q : Right n (x+k) (y+k)) :
      cell (x+k) ((n:Int)+1)=cell (y+k) ((n:Int)+1) := by
    have w (j : Nat) (hj : j ≤ n+1) : cell (x+k+j) 0=cell (y+k+j) 0 := by
      rw [Nat.add_assoc,Nat.add_assoc]
      exact wall _ (by omega)
    have a := fill q (fun j h => w j (by omega))
    apply hf _ _ (obs k (by omega))
    intro i lo hi
    by_cases l : -(n:Int) ≤ i
    · exact a i l hi
    rw [show i= -(n:Int)-1 by omega]
    exact Classical.byContradiction (fun ne => no ⟨k,hk,a,ne,enter a ne w⟩)
  have valid (k : Nat) (i : Int) (lo : 0 ≤ i) (hi : i ≤ n) (lim : k+i ≤ (y:Int)) :
      cell (x+k) i=cell (y+k) i := by
    induction k generalizing i with
    | zero => exact e i lo hi
    | succ k ih =>
      by_cases l : i=0
      · subst i; exact wall (k+1) (by omega)
      have next : cell (x+k) (i+1)=cell (y+k) (i+1) := by
        by_cases h : i+1 ≤ n
        · exact ih _ (by omega) h (by omega)
        rw [show i=(n:Int) by omega]
        exact tail k (by omega) (fun j a b => ih _ a b (by omega))
      rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell,ih _ (by omega) (by omega) (by omega),
        ih _ (by omega) (by omega) (by omega),next]
  apply edge lt wall
  intro k h
  by_cases b : n=0
  · subst n
    exact tail k (by omega) (fun i a r => valid k i a r (by omega))
  exact valid k _ (by omega) (by omega) (by omega)

/-- Pigeonholing 2^n+1 aligned starts and applying the finite implication.
The last gate in the later copy lies strictly before age 2*(A+2^n*P). -/
theorem deadline {A n P : Nat} {f : Nat → Bool} (hf : Reveals n f) (pos : 0 < P)
    (wall : ∀ t, A ≤ t → t+P < 2*(A+2^n*P)+1 → cell (t+P) 0=cell t 0)
    (obs : ∀ t, A ≤ t → t+P < 2*(A+2^n*P) → f (t+P) = f t) :
    ∃ x y, A ≤ x ∧ x < y ∧ y ≤ x+2^n*P ∧ y+n < 2*(A+2^n*P) ∧
      P ∣ (y-x) ∧ Inner n x y ∧
      cell x (-(n:Int)-1) ≠ cell y (-(n:Int)-1) ∧ Gates n x y := by
  obtain ⟨a,b,lt,ub,same⟩ :=
    pigeonhole n (fun k => strip 0 ((n:Int)+1) (A+k*P))
      (fun k => by simp [strip])
  let u := A+a*P
  let v := A+b*P
  have old : A ≤ u := by unfold u;omega
  have before : u<v := by
    have := Nat.mul_lt_mul_of_pos_right lt pos
    unfold u v;omega
  have late : v ≤ A+2^n*P := by
    have := Nat.mul_le_mul_right P ub
    unfold v;omega
  have prefixEq : Right n u v := by
    intro i l r
    by_cases z : i=0
    · subst i
      have transfer (k : Nat) (hk : k ≤ b) : cell (A+k*P) 0=cell A 0 := by
        induction k with
        | zero => simp
        | succ k ih =>
          have h := Nat.mul_le_mul_right P hk
          rw [Nat.succ_mul] at h
          rw [Nat.succ_mul,←Nat.add_assoc,wall _ (by omega) (by unfold v at late;omega)]
          exact ih (by omega)
      exact (transfer a (by omega)).trans (transfer b (by omega)).symm
    have h := congrArg (fun l => l.getD (i-1).toNat false) same
    simp only [strip,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range
      (show (i-1).toNat < ((n:Int)+1-0-1).toNat by omega),Option.map_some,
      Option.getD_some] at h
    rw [show (0:Int)+1+↑(i-1).toNat=i by omega] at h
    exact h
  have add : v = u+(b-a)*P := by
    have h := Nat.mul_le_mul_right P (Nat.le_of_lt lt)
    unfold u v
    rw [Nat.sub_mul];omega
  have transfer (g : Nat → Bool) (L : Nat)
      (rep : ∀ t, A ≤ t → t+P < L → g (t+P)=g t)
      (k : Nat) (bound : v+k<L) : g (u+k) = g (v+k) := by
    have aux (r : Nat) (hr : r ≤ b-a) : g (u+k+r*P)=g (u+k) := by
      induction r with
      | zero => simp
      | succ r ih =>
        have h := Nat.mul_le_mul_right P hr
        rw [Nat.succ_mul] at h
        rw [Nat.succ_mul,←Nat.add_assoc,rep _ (by omega) (by omega),ih (by omega)]
    rw [show v+k=u+k+(b-a)*P by omega]
    exact (aux _ (by omega)).symm
  obtain ⟨k,l,inside,w,gate⟩ := finite before prefixEq hf
    (fun k h => transfer (fun t => cell t 0) _ wall k (by omega))
    (fun k h => transfer f _ obs k (by omega))
  exact ⟨u+k,v+k,by omega,by omega,by omega,by omega,
    ⟨b-a,by rw [Nat.mul_comm P];omega⟩,inside,w,gate⟩

/-- The four white cells ending at the center would need an impossible
predecessor row when the preceding center bits start 101. -/
private theorem four (t : Nat) (u : cell t 0=true) (v : cell (t+1) 0=false)
    (w : cell (t+2) 0=true) (a : cell (t+1) 3=false) (b : cell (t+2) 2=false)
    (c : cell (t+3) 1=false) : False := by
  have localLaw : ∀ A B C D E F G : Bool,
      let L := rule E A B
      let M := rule A B C
      let R := rule B C D
      let S := rule F L M
      let U := rule L M R
      E=true → F=false → G=true → R=false → U=false → rule G S U=false → False := by decide
  exact localLaw (cell t 1) (cell t 2) (cell t 3) (cell t 4)
    (cell t 0) (cell (t+1) 0) (cell (t+2) 0) u v w a b c

/-- Every white center tick is preceded by 101? in this test. -/
def History (A : Nat) : Prop :=
  ∀ t, A ≤ t → cell (t+4) 0 = false →
    cell t 0=true ∧ cell (t+1) 0=false ∧ cell (t+2) 0=true

theorem history_excludes {A n : Nat} (h : History A) (n3 : 3 ≤ n)
    (per : EventuallyPeriodic (fun t => cell t 0)) {f : Nat → Bool}
    (hf : Reveals n f) : ¬ EventuallyPeriodic f := by
  intro q
  obtain ⟨T,P,p,wall,obs⟩ := common_period per q
  obtain ⟨x,y,old,_,_,_,_,_,_,g⟩ := deadline (A:=A+T+1) hf p
    (fun t a _ => wall t (by omega)) (fun t a _ => obs t (by omega))
  let t := x+n-4
  have white (j : Nat) (valid : j≤3) : cell (t+(4-j)) j=false := by
    rw [show t+(4-j)=x+(n-j) by unfold t;omega]
    exact (g j _ (by omega)).1
  obtain ⟨u,v,w⟩ := h t (by unfold t;omega) (white 0 (by decide))
  exact four t u v w (white 3 (by decide)) (white 2 (by decide)) (white 1 (by decide))

/-- In the hypothetical repeating 011 case, every east-revealing readout
on [-d,d] with d ≥ 4 is aperiodic, even for nonlinear readouts. -/
theorem clock011 {T n : Nat}
    (clock : ∀ t, T ≤ t → cell t 0 = decide ((t-T)%3 ≠ 0))
    (n3 : 3 ≤ n) {f : Nat → Bool} (hf : Reveals n f) : ¬ EventuallyPeriodic f := by
  apply history_excludes (A:=T) _ n3 _ hf
  · intro t ht h
    rw [clock _ (by omega),decide_eq_false_iff_not] at h
    rw [clock _ ht,clock _ (by omega),clock _ (by omega)]
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  · refine ⟨T,3,by decide,fun t ht => ?_⟩
    change cell (t+3) 0 = cell t 0
    rw [clock _ (by omega),clock _ ht,show (t+3-T)%3=(t-T)%3 by omega]

theorem mirrors011 {T d : Nat}
    (clock : ∀ t, T ≤ t → cell t 0 = decide ((t-T)%3 ≠ 0)) (d4 : 4 ≤ d) :
    ¬ EventuallyPeriodic (fun t => xor (cell t (-(d:Int))) (cell t d)) := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+1 := ⟨d-1,by omega⟩
  rw [show -(↑(n+1:Nat):Int)= -(n:Int)-1 by omega]
  exact clock011 clock (by omega) (mirror_reveals n)

end Ruliology.CellularAutomata.Rule30Orbit.Synchronous

/-! A family of genuine Rule 30 trajectories with the same prescribed center.
Their fourth mirror discrepancies stay zero for an arbitrarily long initial
interval and then turn on. The seed varies. No claim of nonperiodicity on
a single trajectory is made. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.MirrorDelay
open Rule30Realization Rule30FiniteConfigs Rule30LightCone Diamond
open Rule30ZeroBoundaryBarriers (evol_restart)
set_option maxHeartbeats 1600000

def fourth (x : Int → Bool) (t : Nat) : Bool :=
  xor (evol x t (-4)) (evol x t 4)

/-- A prescribed center through M and initial east through M force the entire
closed diamond, independently of both far tails. -/
theorem locality {x y : Int → Bool} {M : Nat}
    (center : ∀ t, t ≤ M → evol x t 0 = evol y t 0)
    (east : ∀ i : Int, 0 < i → i ≤ M → x i = y i)
    {t : Nat} {i : Int} (l : (t:Int)-M ≤ i) (r : i+t ≤ M) :
    evol x t i = evol y t i := by
  have right (s : Nat) (p : Int) (lo : 0 ≤ p) (hi : p+s ≤ M) :
      evol x s p = evol y s p := by
    induction s generalizing p with
    | zero =>
      by_cases h : p = 0
      · subst p; exact center 0 (by omega)
      exact east p (by omega) (by omega)
    | succ s ih =>
      by_cases h : p = 0
      · subst p; exact center _ (by omega)
      rw [evol, evol, ih _ (by omega) (by omega),
          ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
  have all (k : Nat) (s : Nat) (p : Int) (lo : -(k:Int) ≤ p)
      (a : (s:Int)-M ≤ p) (b : p+s ≤ M) : evol x s p = evol y s p := by
    induction k generalizing p s with
    | zero => exact right s p (by omega) b
    | succ k ih =>
      by_cases h : 0 ≤ p
      · exact right s p h b
      rw [show p=p+1-1 by omega, evol_left, evol_left,
          ih _ _ (by omega) (by omega) (by omega),
          ih _ _ (by omega) (by omega) (by omega),
          ih _ _ (by omega) (by omega) (by omega)]
  exact all M t i (by omega) l r

private def hot (l r : Bool) (i : Int) : Bool :=
  if i = -5 then l else if i = 5 then r else decide (i ≠ 3)

/-- Only four possibilities for the two outer bits of the eleven-cell word. -/
private theorem hot_check : ∀ l r : Bool,
    evol (hot l r) 5 0 = true → fourth (hot l r) 1 = true := by decide +kernel

theorem impact (x : Int → Bool) (t : Nat)
    (block : ∀ i : Int, -4 ≤ i → i ≤ 4 → evol x t i = decide (i ≠ 3))
    (later : evol x (t+5) 0 = true) : fourth x (t+1) = true := by
  let y := hot (evol x t (-5)) (evol x t 5)
  have matchRow (i : Int) (lo : -5 ≤ i) (hi : i ≤ 5) : evol x t i = y i := by
    unfold y hot
    split
    · congr 1
    split
    · congr 1
    exact block i (by omega) (by omega)
  have here (s : Nat) (i : Int) (lo : -5 ≤ i-s) (hi : i+s ≤ 5) :
      evol x (t+s) i = evol y s i := by
    rw [← evol_restart]
    exact evol_window fun j a b => matchRow j (by omega) (by omega)
  rw [here 5 0 (by decide) (by decide)] at later
  unfold fourth
  rw [here 1 (-4) (by decide) (by decide), here 1 4 (by decide) (by decide)]
  exact hot_check _ _ later

private theorem bg4 (t : Nat) : B t (-4) = B t 4 := by
  unfold B
  congr 1
  apply Fin.ext
  dsimp
  omega

private theorem shift (t k : Nat) (i : Int) : B (40*k+t) i = B t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 40*(k+1)+t=40*k+t+40 by omega,clock,ih]

private theorem row4 (k : Nat) (i : Int) (l : -4 ≤ i) (r : i ≤ 4) :
    F (40*k+8) (40*k+4) i = decide (i ≠ 3) := by
  by_cases e : i = -4
  · subst i
    have u := outgoing (M:=40*k+8) (t:=40*k+4) (r:=3) (by omega) (by omega)
    change F (40*k+8) (40*k+4) (-4) ≠ B (40*k+4) (-4) at u
    rw [shift] at u
    exact (by decide : ∀ b : Bool, b ≠ B 4 (-4) → b = decide ((-4:Int) ≠ 3)) _ u
  by_cases f : i = 4
  · subst i
    have u := incoming (M:=40*k+8) (t:=40*k+4) (i:=4) (by omega) (by omega) (by omega)
    rw [shift] at u
    exact (by decide : ∀ b : Bool, b ≠ B 4 4 → b = decide ((4:Int) ≠ 3)) _ u
  have same : F (40*k+8) (40*k+4) i = B (40*k+4) i := by
    by_cases g : i ≤ 0
    · exact within (r:=3) (by omega) (by omega) g
    exact inside (by omega) (by omega)
  rw [same,shift]
  rcases (show i = -3 ∨ i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with
    h|h|h|h|h|h|h <;> subst i <;> decide

/-- The fixed 40-clock through time 40k+9 plus one finite eastern prefix
force the first disagreement of the mirror at radius 4 to be at time 40k+5. -/
theorem first (k : Nat) (x : Int → Bool)
    (center : ∀ t, t ≤ 40*k+9 → evol x t 0 = B t 0)
    (east : ∀ i : Int, 0 < i → i ≤ (40*k+8:Nat) → x i = seedAt (40*k+8) i) :
    (∀ t, t < 40*k+5 → fourth x t = false) ∧ fourth x (40*k+5) = true := by
  have agree {t : Nat} {i : Int} (l : (t:Int)-(40*k+8:Nat) ≤ i) (r : i+t ≤ (40*k+8:Nat)) :
      evol x t i = F (40*k+8) t i :=
    locality (fun s u => (center s (by omega)).trans (wall _ _).symm) east l r
  have shape (i : Int) (l : -4 ≤ i) (r : i ≤ 4) : evol x (40*k+4) i = decide (i ≠ 3) :=
    (agree (by omega) (by omega)).trans (row4 k i l r)
  constructor
  · intro t ht
    by_cases endTime : t = 40*k+4
    · subst t
      unfold fourth
      rw [shape (-4) (by decide) (by decide), shape 4 (by decide) (by decide)]
      decide
    unfold fourth
    rw [agree (by omega) (by omega),agree (by omega) (by omega),
        within (r:=4) (by omega) (by omega) (by omega),inside (by omega) (by omega),bg4]
    exact Bool.xor_self _
  · refine impact x (40*k+4) shape ?_
    rw [center _ (by omega), show 40*k+4+5=40*k+9 by omega, shift]
    decide

/-- For each k one genuine orbit has finite initial east and the exact same
nonconstant periodic center forever. Every lag up to its first fourth-mirror
difference fails at a single endpoint common to all those lags. -/
theorem simultaneous (k : Nat) :
    ∃ x : Int → Bool,
      (∀ i : Int, ↑(40*k+8 : Nat) < i → x i = false) ∧
      (∀ t, evol x t 0 = B t 0) ∧
      (∀ t, evol x (t+40) 0 = evol x t 0) ∧ evol x 0 0 ≠ evol x 2 0 ∧
      (∀ p : Nat, 0 < p → p ≤ 40*k+5 →
        fourth x (40*k+5-p) = false ∧ fourth x (40*k+5) = true) := by
  let x := seedAt (40*k+8)
  have h := first k x (fun _ _ => wall _ _) (fun _ _ _ => rfl)
  refine ⟨x,?_,wall _,?_,?_,fun p lp hp => ⟨h.1 _ (by omega),h.2⟩⟩
  · intro i hi
    exact cutoff hi
  · intro t
    exact (wall _ _).trans ((clock t 0).trans (wall _ _).symm)
  · rw [show evol x 0 0=B 0 0 from wall _ _,show evol x 2 0=B 2 0 from wall _ _]
    decide

/-- Given independently chosen minimum onset and maximum lag, a single
finite seed can preserve this effect and the center up to any additional
finite horizon. The seed depends on all three parameters. -/
theorem bounded (A P H : Nat) :
    ∃ (x : Int → Bool) (T : Nat),
      A+P ≤ T ∧ T ≤ A+P+39 ∧
      (∀ i : Int, i < -↑(T+H+4:Nat) ∨ ↑(T+3:Nat) < i → x i = false) ∧
      (∀ t, t ≤ T+H+4 → evol x t 0 = B t 0) ∧
      (∀ p : Nat, 0 < p → p ≤ P → A ≤ T-p ∧ fourth x (T-p) ≠ fourth x T) := by
  let k := (A+P+34)/40
  let T := 40*k+5
  have bound : A+P ≤ T ∧ T ≤ A+P+39 := by unfold T k;omega
  obtain ⟨x,e,c,_,_,gap⟩ := simultaneous k
  let w := T+H+4
  have same (t : Nat) (ht : t ≤ T) : fourth (truncate x w) t = fourth x t := by
    unfold fourth
    rw [keep _ _ _ _ (by unfold w;omega), keep _ _ _ _ (by unfold w;omega)]
  refine ⟨truncate x w,T,bound.1,bound.2,?_,?_,?_⟩
  · intro i h
    unfold truncate
    split
    · rfl
    exact e i (by unfold w T at *;omega)
  · intro t h
    rw [keep _ _ _ _ (by unfold w;omega),c]
  intro p lo hi
  obtain ⟨a,b⟩ := gap p lo (by unfold T at *;omega)
  refine ⟨by omega,?_⟩
  rw [same _ (by omega),same _ (by omega)]
  unfold T
  rw [a,b]
  decide

end Ruliology.CellularAutomata.Rule30Orbit.MirrorDelay

namespace Ruliology.CellularAutomata.Rule30Orbit.SmallMirrors
open Rule30Jen
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def M (d t : Nat) := xor (cell t (-(d:Int))) (cell t d)
def Clock (T : Nat) := ∀ t, T≤t → cell t 0 = decide ((t-T)%3 ≠ 0)
def Good (t : Nat) := (cell t 1 || cell t 2)=true

/-- On white ticks of the 011 clock, once Good it stays Good.
An entire bad-to-bad transition has fixed head values. -/
theorem advance (t : Nat) (h0 : cell (t+0) 0=false) (h1 : cell (t+1) 0=true) (h2 : cell (t+2) 0=true) :
    (Good t → Good (t+3)) ∧
    (¬Good t → ¬Good (t+3) →
      cell t 1=false ∧ cell (t+1) 1=false ∧ cell (t+2) 1=true) := by
  have z : ∀ e01 e02 e03 e04 e05 c0 c1 c2 : Bool, c0=false → c1=true → c2=true →
    let e11 := rule c0 e01 e02
    let e12 := rule e01 e02 e03
    let e13 := rule e02 e03 e04
    let e14 := rule e03 e04 e05
    let e21 := rule c1 e11 e12
    let e22 := rule e11 e12 e13
    let e23 := rule e12 e13 e14
    let e31 := rule c2 e21 e22
    let e32 := rule e21 e22 e23
    (((e01 || e02)=true → (e31 || e32)=true) ∧
     (¬(e01 || e02)=true → ¬(e31 || e32)=true →
      e01=false ∧ e11=false ∧ e21=true)) := by
    intro a b c d e c0 c1 c2
    rintro rfl rfl rfl
    revert a b c d e
    decide +kernel
  exact z (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell (t+0) 0) (cell (t+1) 0) (cell (t+2) 0) h0 h1 h2

private theorem west1 (t : Nat) :
    cell t (-1) = rule (cell (t+1) 0) (cell t 0) (cell t 1) := cell_left t 0
private theorem west2 (t : Nat) :
    cell t (-2) = rule (cell (t+1) (-1)) (cell t (-1)) (cell t 0) := by
  have z := cell_left t (-1)
  rw [show (-1:Int)-1= -2 by decide,show (-1:Int)+1=0 by decide] at z
  exact z
private theorem west3 (t : Nat) :
    cell t (-3) = rule (cell (t+1) (-2)) (cell t (-2)) (cell t (-1)) := by
  have z := cell_left t (-2)
  rw [show (-2:Int)-1= -3 by decide,show (-2:Int)+1= -1 by decide] at z
  exact z

def read3 (a b c d : Bool) :=
  let m := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
  decide (m=2 ∨ m=3 ∨ m=5 ∨ m=9 ∨ m=10 ∨ m=13)

/-- M2 needs only two readings, M3 only four. -/
theorem decode (t : Nat) (h0 : cell (t+0) 0=false) (h1 : cell (t+1) 0=true) (h2 : cell (t+2) 0=true) (h3 : cell (t+3) 0=false) (h4 : cell (t+4) 0=true) (h5 : cell (t+5) 0=true) (h6 : cell (t+6) 0=false) (h7 : cell (t+7) 0=true) (h8 : cell (t+8) 0=true) (g : Good t) :
    (cell (t+3) 1 = (!M 2 t || M 2 (t+3))) ∧
    (cell (t+3) 1 = read3 (M 3 (t+2)) (M 3 (t+3)) (M 3 (t+4)) (M 3 (t+5))) := by
  have z : ∀ e01 e02 e03 e04 e05 e06 e07 e08 e71 c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool,
    c0=false → c1=true → c2=true → c3=false → c4=true → c5=true → c6=false → c7=true → c8=true →
    let e11 := rule c0 e01 e02
    let e12 := rule e01 e02 e03
    let e13 := rule e02 e03 e04
    let e14 := rule e03 e04 e05
    let e15 := rule e04 e05 e06
    let e16 := rule e05 e06 e07
    let e17 := rule e06 e07 e08
    let e21 := rule c1 e11 e12
    let e22 := rule e11 e12 e13
    let e23 := rule e12 e13 e14
    let e24 := rule e13 e14 e15
    let e25 := rule e14 e15 e16
    let e26 := rule e15 e16 e17
    let e31 := rule c2 e21 e22
    let e32 := rule e21 e22 e23
    let e33 := rule e22 e23 e24
    let e34 := rule e23 e24 e25
    let e35 := rule e24 e25 e26
    let e41 := rule c3 e31 e32
    let e42 := rule e31 e32 e33
    let e43 := rule e32 e33 e34
    let e44 := rule e33 e34 e35
    let e51 := rule c4 e41 e42
    let e52 := rule e41 e42 e43
    let e53 := rule e42 e43 e44
    let e61 := rule c5 e51 e52
    let e62 := rule e51 e52 e53
    let w01 := rule c1 c0 e01
    let w11 := rule c2 c1 e11
    let w21 := rule c3 c2 e21
    let w31 := rule c4 c3 e31
    let w41 := rule c5 c4 e41
    let w51 := rule c6 c5 e51
    let w61 := rule c7 c6 e61
    let w71 := rule c8 c7 e71
    let w02 := rule w11 w01 c0
    let w12 := rule w21 w11 c1
    let w22 := rule w31 w21 c2
    let w32 := rule w41 w31 c3
    let w42 := rule w51 w41 c4
    let w52 := rule w61 w51 c5
    let w62 := rule w71 w61 c6
    let w03 := rule w12 w02 w01
    let w13 := rule w22 w12 w11
    let w23 := rule w32 w22 w21
    let w33 := rule w42 w32 w31
    let w43 := rule w52 w42 w41
    let w53 := rule w62 w52 w51
    (e01 || e02)=true →
      (e31 = (!(xor w02 e02) || xor w32 e32)) ∧
      (e31 = read3 (xor w23 e23) (xor w33 e33) (xor w43 e43) (xor w53 e53)) := by
    intro a b c d e f g h i c0 c1 c2 c3 c4 c5 c6 c7 c8
    rintro rfl rfl rfl rfl rfl rfl rfl rfl rfl
    revert a b c d e f g h i
    decide +kernel
  change (cell (t+3) 1 = (!(xor (cell t (-2)) (cell t 2)) || xor (cell (t+3) (-2)) (cell (t+3) 2))) ∧
    (cell (t+3) 1 = read3 (xor (cell (t+2) (-3)) (cell (t+2) 3)) (xor (cell (t+3) (-3)) (cell (t+3) 3)) (xor (cell (t+4) (-3)) (cell (t+4) 3)) (xor (cell (t+5) (-3)) (cell (t+5) 3)))
  simp only [west3,west2,west1]
  exact z (cell t 1) (cell t 2) (cell t 3) (cell t 4) (cell t 5) (cell t 6) (cell t 7) (cell t 8) (cell (t+7) 1) (cell (t+0) 0) (cell (t+1) 0) (cell (t+2) 0) (cell (t+3) 0) (cell (t+4) 0) (cell (t+5) 0) (cell (t+6) 0) (cell (t+7) 0) (cell (t+8) 0) h0 h1 h2 h3 h4 h5 h6 h7 h8 g



theorem periodic {T : Nat} (q : Clock T) : EventuallyPeriodic (fun t => cell t 0) := by
  refine ⟨T,3,by decide,fun t h => ?_⟩
  change cell (t+3) 0 = cell t 0
  rw [q _ (by omega),q _ h,show (t+3-T)%3=(t-T)%3 by omega]

theorem stable {T : Nat} (q : Clock T) :
    ∃ A, T≤A ∧ ∀ t, A≤t → (t-T)%3=0 → Good t := by
  have step (t : Nat) (l : T≤t) (a : (t-T)%3=0) :=
    advance t (by rw [q _ (by omega)];simp;omega)
      (by rw [q _ (by omega)];simp;omega) (by rw [q _ (by omega)];simp;omega)
  by_cases f : ∃ t, T≤t ∧ (t-T)%3=0 ∧ Good t
  · obtain ⟨w,l,b,g⟩ := f
    refine ⟨w,l,?_⟩
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro u v
      by_cases l0 : t=w
      · rwa [l0]
      have a := (step (t-3) (by omega) (by omega)).1 (ih _ (by omega) (by omega) (by omega))
      rwa [show t-3+3=t by omega] at a
  have bad (t : Nat) (l : T≤t) (a : (t-T)%3=0) : ¬Good t :=
    fun z => f ⟨t,l,a,z⟩
  have loop (t : Nat) (l : T≤t) : cell t 1 = decide ((t-T)%3=2) := by
    let s := t-(t-T)%3
    obtain ⟨u,v,w⟩ := (step s (by unfold s;omega) (by unfold s;omega)).2
      (bad _ (by unfold s;omega) (by unfold s;omega))
      (bad _ (by unfold s;omega) (by unfold s;omega))
    have z : t=s ∨ t=s+1 ∨ t=s+2 := by unfold s;omega
    rcases z with z|z|z
    · rw [z,u];simp;unfold s;omega
    · rw [z,v];simp;unfold s;omega
    rw [z,w];simp;unfold s;omega
  apply False.elim
  apply not_adjacent 0 (periodic q)
  refine ⟨T,3,by decide,fun t l => ?_⟩
  change cell (t+3) 1=cell t 1
  rw [loop _ (by omega),loop _ l,show (t+3-T)%3=(t-T)%3 by omega]

theorem black {T t : Nat} (q : Clock T) (l : T≤t) (a : (t-T)%3=0)
    (g : Good t) : cell (t+1) 1=true ∧ cell (t+2) 1=false := by
  have h₁ : cell (t+1) 1=true := by
    change rule (cell t 0) (cell t 1) (cell t 2)=true
    unfold Good at g
    simp [rule,q t l,a,g]
  refine ⟨h₁,?_⟩
  change rule (cell (t+1) 0) (cell (t+1) 1) (cell (t+1) 2)=false
  have h : cell (t+1) 0=true := by rw [q _ (by omega)];simp;omega
  simp [rule,h,h₁]

theorem first {T : Nat} (q : Clock T) : ∃ A, ∀ t, A≤t → M 1 t=true := by
  obtain ⟨A,b,z⟩ := stable q
  refine ⟨A+3,fun t l => ?_⟩
  change xor (cell t (-1)) (cell t 1)=true
  rw [west1,q _ (by omega),q _ (by omega)]
  have H (i : Nat) (v : i≤2) (a : (t-T)%3=i) :=
    black (t:=t-i) q (by omega) (by omega) (z _ (by omega) (by omega))
  have dis : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
  rcases dis with e|e|e
  · rw [e,show (t+1-T)%3=1 by omega];cases cell t 1 <;> decide
  · have g := (H _ (by decide : 1≤2) e).1
    rw [show t-1+1=t by omega] at g
    rw [e,show (t+1-T)%3=2 by omega,g];decide
  have g := (H _ (by decide : 2≤2) e).2
  rw [show t-2+2=t by omega] at g
  rw [e,show (t+1-T)%3=0 by omega,g];decide

theorem read_at {T t : Nat} (q : Clock T) (l : T≤t) (a : (t-T)%3=0)
    (g : Good t) :
    (cell (t+3) 1 = (!M 2 t || M 2 (t+3))) ∧
    (cell (t+3) 1 = read3 (M 3 (t+2)) (M 3 (t+3)) (M 3 (t+4)) (M 3 (t+5))) :=
  decode t (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega)
    (by rw [q _ (by omega)]; simp; omega) g

/-- The two short decoders upgrade the result for all larger radii. -/
theorem all {T : Nat} (q : Clock T) (d : Nat) (d2 : 2≤d) :
    ¬EventuallyPeriodic (M d) := by
  by_cases far : 4≤d
  · exact Synchronous.mirrors011 q far
  intro h
  obtain ⟨B,p,u,m⟩ := h
  obtain ⟨A,b,z⟩ := stable q
  have rep (t : Nat) (l : B≤t) : M d (t+3*p)=M d t := by
    rw [show t+3*p=t+p+p+p by omega,m _ (by omega),m _ (by omega),m _ l]
  have white (t : Nat) (l : A+3≤t) (n : B+3≤t) (a : (t-T)%3=0) :
      cell (t+3*p) 1=cell t 1 := by
    have now := read_at (t:=t-3) q (by omega) (by omega) (z _ (by omega) (by omega))
    have later := read_at (t:=t-3+3*p) q (by omega) (by omega) (z _ (by omega) (by omega))
    have at_i (j : Nat) : M d (t-3+3*p+j)=M d (t-3+j) := by
      rw [show t-3+3*p+j=t-3+j+3*p by omega,rep _ (by omega)]
    rw [show t+3*p=t-3+3*p+3 by omega]
    have f : cell (t-3+3*p+3) 1=cell (t-3+3) 1 := by
      rcases (show d=2 ∨ d=3 by omega) with eq|eq
      · subst d
        rw [later.1,now.1,rep _ (by omega),at_i 3]
      subst d
      rw [later.2,now.2,at_i 2,at_i 3,at_i 4,at_i 5]
    rw [f,show t-3+3=t by omega]
  apply not_adjacent 0 (periodic q)
  refine ⟨A+B+3,3*p,by omega,fun t l => ?_⟩
  change cell (t+3*p) 1 = cell t 1
  have dis : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
  have H (t : Nat) (w : A≤t) (a : (t-T)%3=0) :=
    black (t:=t) q (by omega) a (z t w a)
  rcases dis with e|e|e
  · exact white t (by omega) (by omega) e
  · have r := (H (t+3*p-1) (by omega) (by omega)).1
    have s := (H (t-1) (by omega) (by omega)).1
    rw [show t+3*p-1+1=t+3*p by omega] at r
    rw [show t-1+1=t by omega] at s
    exact r.trans s.symm
  have r := (H (t+3*p-2) (by omega) (by omega)).2
  have s := (H (t-2) (by omega) (by omega)).2
  rw [show t+3*p-2+2=t+3*p by omega] at r
  rw [show t-2+2=t by omega] at s
  exact r.trans s.symm

theorem classification {T : Nat} (q : Clock T) (d : Nat) (p : 0<d) :
    EventuallyPeriodic (M d) ↔ d=1 := by
  constructor
  · intro g
    exact Classical.byContradiction (fun ne => all q d (by omega) g)
  rintro rfl
  obtain ⟨A,f⟩ := first q
  exact ⟨A,1,by decide,fun t l => (f _ (by omega)).trans (f t l).symm⟩
end Ruliology.CellularAutomata.Rule30Orbit.SmallMirrors

namespace Ruliology.CellularAutomata.Rule30Orbit.Mix
open Rule30Jen SmallMirrors
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 200000

/- A truth table has one bit for each assignment to the initial 17 sites. -/
def col : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,j =>
    let m := 2^n
    if j=n then (2^m-1) <<< m
    else col n j % 2^m ||| (col n j <<< m)

theorem index (b : Nat → Bool) (n : Nat) :
    ∃ i, i<2^n ∧ ∀ j, j<n → (col n j).testBit i=b j := by
  induction n with
  | zero => exact ⟨0,by decide,by intros;omega⟩
  | succ n ih =>
    obtain ⟨i,l,f⟩ := ih
    cases e : b n with
    | false =>
      refine ⟨i,by rw [Nat.pow_succ];omega,fun j a => ?_⟩
      rw [col]
      split
      · subst j;rw [Nat.testBit_shiftLeft,decide_eq_false (by omega),e]; rfl
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega),
        Nat.testBit_mod_two_pow,decide_eq_true l,f _ (by omega)]
      simp
    | true =>
      refine ⟨i+2^n,by rw [Nat.pow_succ];omega,fun j a => ?_⟩
      rw [col]
      split
      · subst j;rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Nat.add_sub_cancel,
          Nat.testBit_two_pow_sub_one,decide_eq_true l,e];rfl
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
        Nat.add_sub_cancel,Nat.testBit_mod_two_pow,decide_eq_false (by omega),f _ (by omega)]
      simp

def flat (t : Nat) := if t%3=0 then 0 else 2^(2^17)-1
def east : Nat → Nat → Nat
  | 0,0 => flat 0
  | 0,j+1 => col 17 j
  | t+1,0 => flat (t+1)
  | t+1,j+1 => east t j ^^^ (east t (j+1) ||| east t (j+2))

def obs (t : Nat) :=
  east t 2 ^^^ east t 3 ^^^ (if t%3=1 then east (t+2) 1 else 0)

def sum (m : Nat → Nat) :=
  m 2 ^^^ m 4 ^^^ m 5 ^^^ m 7 ^^^ m 8 ^^^ m 9 ^^^
  (m 1 &&& m 5) ^^^ (m 1 &&& m 7) ^^^ (m 1 &&& m 9) ^^^
  (m 2 &&& m 9) ^^^ (m 2 &&& m 11) ^^^ (m 2 &&& m 12) ^^^
  (m 2 &&& m 13) ^^^ (m 5 &&& m 10)

/-- On all good inputs, the recovered white-phase head is exact. -/
theorem table : (col 17 0 ||| col 17 1) &&& (sum obs ^^^ east 3 1) = 0 := by
  decide +kernel



theorem physical {T s : Nat} (q : Clock T) (l : T≤s) (a : (s-T)%3=0)
    {i : Nat} (b : i<2^17) (v : ∀ j, j<17 → (col 17 j).testBit i=cell s ((j:Int)+1))
    (t j : Nat) (u : t+j≤17) :
    (east t j).testBit i = cell (s+t) j := by
  have c (t : Nat) : (flat t).testBit i=cell (s+t) 0 := by
    rw [q _ (by omega),show (s+t-T)%3=t%3 by omega,flat]
    split
    · simp_all only [ne_eq, not_true_eq_false,decide_false,Nat.zero_testBit]
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true b,decide_eq_true (by omega)]
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => exact c 0
    | succ j => simpa [east] using v j (by omega)
  | succ t ih =>
    cases j with
    | zero => exact c _
    | succ j =>
      rw [east,Nat.testBit_xor,Nat.testBit_or,ih j (by omega),ih (j+1) (by omega),
        ih (j+2) (by omega),←Nat.add_assoc,cell,
        show ((↑(j+1:Nat):Int)-1)=(j:Int) by omega,
        show ((↑(j+1:Nat):Int)+1)=↑(j+2:Nat) by omega]
      rfl

def D (t : Nat) := xor (M 2 t) (M 3 t)

private theorem L1 (t : Nat) :
    cell t (-1) = rule (cell (t+1) 0) (cell t 0) (cell t 1) := cell_left t 0
private theorem L2 (t : Nat) :
    cell t (-2) = rule (cell (t+1) (-1)) (cell t (-1)) (cell t 0) := by
  have z := cell_left t (-1)
  rw [show (-1:Int)-1= -2 by decide,show (-1:Int)+1=0 by decide] at z
  exact z
private theorem L3 (t : Nat) :
    cell t (-3) = rule (cell (t+1) (-2)) (cell t (-2)) (cell t (-1)) := by
  have z := cell_left t (-2)
  rw [show (-2:Int)-1= -3 by decide,show (-2:Int)+1= -1 by decide] at z
  exact z

theorem identity {T s : Nat} (q : Clock T) (l : T≤s) :
    D s = xor (xor (cell s 2) (cell s 3))
      (if (s-T)%3=1 then cell (s+2) 1 else false) := by
  change xor (xor (cell s (-2)) (cell s 2)) (xor (cell s (-3)) (cell s 3))=_
  simp only [L3,L2,L1,Nat.add_assoc]
  rw [q s l,q (s+1) (by omega),q (s+2) (by omega),q (s+3) (by omega)]
  have p : (s-T)%3=0 ∨ (s-T)%3=1 ∨ (s-T)%3=2 := by omega
  rcases p with e|e|e
  · rw [e,show (s+1-T)%3=1 by omega,show (s+2-T)%3=2 by omega,show (s+3-T)%3=0 by omega]
    cases cell s 1 <;> cases cell s 2 <;> cases cell s 3 <;> rfl
  · rw [e,show (s+1-T)%3=2 by omega,show (s+2-T)%3=0 by omega,show (s+3-T)%3=1 by omega]
    cases cell s 2 <;> cases cell s 3 <;> cases cell (s+2) 1 <;> rfl
  rw [e,show (s+1-T)%3=0 by omega,show (s+2-T)%3=1 by omega,show (s+3-T)%3=2 by omega]
  cases cell s 2 <;> cases cell s 3 <;> cases cell (s+1) 1 <;> rfl

def formula (m : Nat → Bool) :=
  m 2 ^^ m 4 ^^ m 5 ^^ m 7 ^^ m 8 ^^ m 9 ^^
  (m 1 && m 5) ^^ (m 1 && m 7) ^^ (m 1 && m 9) ^^
  (m 2 && m 9) ^^ (m 2 && m 11) ^^ (m 2 && m 12) ^^
  (m 2 && m 13) ^^ (m 5 && m 10)


theorem decode {T s : Nat} (q : Clock T) (l : T≤s) (a : (s-T)%3=0)
    (g : Good s) : cell (s+3) 1=formula (fun t => D (s+t)) := by
  obtain ⟨i,b,v⟩ := index (fun j => cell s ((j:Int)+1)) 17
  have proj := physical q l a b v
  have eq (t : Nat) (u : t≤13) : (obs t).testBit i=D (s+t) := by
    rw [obs, Nat.testBit_xor,Nat.testBit_xor,proj _ _ (by omega),proj _ _ (by omega),
      identity q (by omega),show (s+t-T)%3=t%3 by omega]
    split
    · rw [proj _ _ (by omega),Nat.add_assoc];rfl
    simp
  have res := congrArg (fun k : Nat => k.testBit i) table
  rw [Nat.testBit_and,Nat.testBit_or,v 0 (by decide),v 1 (by decide),
    show ((↑(0:Nat):Int)+1)=1 by decide,show ((↑(1:Nat):Int)+1)=2 by decide] at res
  unfold Good at g
  rw [g,Nat.testBit_xor,proj _ _ (by decide)] at res
  have flat : (sum obs).testBit i=cell (s+3) 1 := by
    simpa using res
  rw [←flat]
  simp only [sum,formula,Nat.testBit_xor,Nat.testBit_and]
  simp only [eq _ (by decide : 1≤13),eq _ (by decide : 2≤13),
    eq _ (by decide : 4≤13),eq _ (by decide : 5≤13),
    eq _ (by decide : 7≤13),eq _ (by decide : 8≤13),
    eq _ (by decide : 9≤13),eq _ (by decide : 10≤13),
    eq _ (by decide : 11≤13),eq _ (by decide : 12≤13),eq _ (by decide : 13≤13)]

theorem aperiodic {T : Nat} (q : Clock T) : ¬EventuallyPeriodic D := by
  intro h
  obtain ⟨B,p,u,m⟩ := h
  obtain ⟨A,b,z⟩ := stable q
  have rep (t : Nat) (l : B≤t) : D (t+3*p)=D t := by
    rw [show t+3*p=t+p+p+p by omega,m _ (by omega),m _ (by omega),m _ l]
  have white (t : Nat) (l : A+3≤t) (n : B+3≤t) (a : (t-T)%3=0) :
      cell (t+3*p) 1=cell t 1 := by
    have now := decode (s:=t-3) q (by omega) (by omega) (z _ (by omega) (by omega))
    have later := decode (s:=t-3+3*p) q (by omega) (by omega) (z _ (by omega) (by omega))
    have at_i (j : Nat) : D (t-3+3*p+j)=D (t-3+j) := by
      rw [show t-3+3*p+j=t-3+j+3*p by omega,rep _ (by omega)]
    rw [←show t-3+3*p+3=t+3*p by omega,later,funext at_i,←now,show t-3+3=t by omega]


  apply not_adjacent 0 (periodic q)
  refine ⟨A+B+3,3*p,by omega,fun t l => ?_⟩
  change cell (t+3*p) 1 = cell t 1
  have dis : (t-T)%3=0 ∨ (t-T)%3=1 ∨ (t-T)%3=2 := by omega
  have H (t : Nat) (w : A≤t) (a : (t-T)%3=0) :=
    black (t:=t) q (by omega) a (z t w a)
  rcases dis with e|e|e
  · exact white t (by omega) (by omega) e
  · have r := (H (t+3*p-1) (by omega) (by omega)).1
    have s := (H (t-1) (by omega) (by omega)).1
    rw [show t+3*p-1+1=t+3*p by omega] at r
    rw [show t-1+1=t by omega] at s
    exact r.trans s.symm
  have r := (H (t+3*p-2) (by omega) (by omega)).2
  have s := (H (t-2) (by omega) (by omega)).2
  rw [show t+3*p-2+2=t+3*p by omega] at r
  rw [show t-2+2=t by omega] at s
  exact r.trans s.symm


/-- A finite symmetric XOR. Radius zero contributes nothing. -/
def mix (take : Nat → Bool) : Nat → Nat → Bool
  | 0,_ => false
  | n+1,t => xor (take (n+1) && M (n+1) t) (mix take n t)

theorem local_mix {x y : Nat} (take : Nat → Bool) (n : Nat)
    (e : ∀ i : Int, -(n:Int)-1 ≤ i → i ≤ n → cell x i=cell y i) :
    mix take n x=mix take n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mix,mix,ih (fun i l u => e _ (by omega) (by omega))]
    unfold M
    rw [e _ (by omega) (by omega),e (↑(n+1:Nat)) (by omega) (by omega)]

theorem top {n : Nat} {take : Nat → Bool} (h : take (n+1)=true) :
    Synchronous.Reveals n (mix take (n+1)) := by
  intro x y z eq
  rw [mix,mix,h,local_mix take n eq] at z
  simp only [Bool.true_and] at z
  have m : M (n+1) x=M (n+1) y :=
    (by decide : ∀ a b c : Bool, xor a c=xor b c → a=b) _ _ _ z
  unfold M at m
  rw [eq _ (by omega) (by omega)] at m
  simpa using (by decide : ∀ a b c : Bool, xor a b=xor a c → b=c) _ _ _ m

private theorem cancel {f g : Nat → Bool} (e : EventuallyPeriodic f)
    (v : EventuallyPeriodic g) : EventuallyPeriodic (fun t => xor (f t) (g t)) := by
  obtain ⟨T,p,l,a,b⟩ := common_period e v
  exact ⟨T,p,l,fun t h => by dsimp; rw [a t h,b t h]⟩

private theorem firstEP {T : Nat} (q : Clock T) (take : Nat → Bool) :
    EventuallyPeriodic (mix take 1) := by
  obtain ⟨A,u⟩ := first q
  exact ⟨A,1,by decide,fun t h => by simp [mix,u _ (show A≤t+1 by omega),u _ h]⟩

theorem fails {T : Nat} (q : Clock T) (take : Nat → Bool) (n : Nat)
    (a : take (n+1)=true) (p : 1≤n) : ¬EventuallyPeriodic (mix take (n+1)) := by
  by_cases l : 3≤n
  · exact Synchronous.clock011 q l (top a)
  intro per
  have z := cancel per (firstEP q take)
  rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
  · apply SmallMirrors.all q 2 (by decide)
    have eq : (fun t => xor (mix take 2 t) (mix take 1 t))=M 2 := by
      funext t
      rw [mix,show take 2=true from a]
      simp
    rwa [eq] at z
  have pr : take 3=true := a
  cases b : take 2 with
  | false =>
    apply SmallMirrors.all q 3 (by decide)
    have eq : (fun t => xor (mix take 3 t) (mix take 1 t))=M 3 := by
      funext t
      simp [mix,b,pr]
    rwa [eq] at z
  | true =>
    apply aperiodic q
    have eq : (fun t => xor (mix take 3 t) (mix take 1 t))=D := by
      funext t
      rw [mix,mix,pr,b]
      exact (by decide : ∀ x y z : Bool,
        xor (xor (true && y) (xor (true && x) z)) z=xor x y) _ _ _
    rwa [eq] at z

/-- For the hypothetical 011 tail, the mirror traces at distances
2 and above are linearly independent modulo eventual periodicity. -/
theorem classification {T : Nat} (q : Clock T) (take : Nat → Bool) (n : Nat) :
    EventuallyPeriodic (mix take n) ↔ ∀ j, 2≤j → j≤n → take j=false := by
  induction n with
  | zero =>
    exact ⟨fun _ j a b => by omega,fun _ => ⟨0,1,by decide,fun _ _ => rfl⟩⟩
  | succ n ih =>
    by_cases u : n=0
    · subst n;exact ⟨fun _ j a b => by omega,fun _ => firstEP q take⟩
    cases a : take (n+1) with
    | true =>
      exact ⟨fun v => False.elim (fails q take n a (by omega) v),
        fun w => False.elim (Bool.false_ne_true ((w (n+1) (by omega) (by omega)).symm.trans a))⟩
    | false =>
      have e : mix take (n+1)=mix take n := by funext t;simp [mix,a]
      rw [e,ih]
      constructor
      · intro v j b c
        by_cases z : j=n+1
        · rwa [z]
        exact v j b (by omega)
      exact fun v j b c => v j b (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Mix
