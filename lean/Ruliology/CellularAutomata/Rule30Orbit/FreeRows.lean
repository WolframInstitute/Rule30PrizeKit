module

public import Ruliology.CellularAutomata.Rule30Orbit.Landings

/-!
# Rule 30 orbit comparisons — FreeRows

Construct free initial rows by encoding a prescribed bit sequence and
truncating outside the light cone. This tests which assertions require a
fixed initial configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Free
open Black Rule30Jen Rule30DrivenLeftComplexity
set_option maxHeartbeats 2400000
abbrev Word := Nat → Bool

/-- At odd times the center is white. At even times use a pulse if
the first eastern neighbor is white, or if it is a requested data tick. -/
def select (u : Word) (t : Nat) (e : Bool) : Bool :=
  if t%2=0 then (!e || ((t%6==0) && u (t/6))) else false

def east (u : Word) : Nat → Word
  | 0 => fun i => decide (i=0)
  | t+1 => fun i => rule (if i=0 then select u t (east u t 0) else east u t (i-1))
      (east u t i) (east u t (i+1))

def c (u : Word) (t : Nat) := select u t (east u t 0)
def a (u : Word) (t : Nat) := rule (c u (t+1)) (c u t) (east u t 0)

def column (u : Word) : Nat → Word
  | 0 => c u
  | 1 => a u
  | k+2 => fun t => rule (column u (k+1) (t+1)) (column u (k+1) t) (column u k t)

def left (u : Word) : Half := fun t k => column u k t
def row (u : Word) (t : Nat) (p : Int) : Bool :=
  if p≤0 then left u t (-p).toNat else east u t (p.toNat-1)

theorem inverse (x y z : Bool) : rule (rule x y z) y z=x := by
  cases x <;> cases y <;> cases z <;> decide

theorem law (u : Word) : Law (left u) := by
  intro t k
  unfold left
  rw [column,inverse]

theorem west (u : Word) (t k : Nat) : row u t (-(k:Int))=left u t k := by
  simp [row,show -(k:Int)≤0 by omega]

theorem right (u : Word) (t k : Nat) : row u t ((k:Int)+1)=east u t k := by
  unfold row
  rw [ite_eq_right (by omega),show ((k:Int)+1).toNat-1=k by omega]

theorem initial (u : Word) (p : Int) (h : 0<p) :
    row u 0 p=decide (p=1) := by
  simp [row,show ¬p≤0 by omega,east]
  omega

/-- A full Rule 30 spacetime with no external forcing after time zero. -/
theorem full (u : Word) (t : Nat) (p : Int) : row u (t+1) p =
    rule (row u t (p-1)) (row u t p) (row u t (p+1)) := by
  have cen (v : Nat) : row u v 0=c u v := west u v 0
  rcases Int.lt_trichotomy p 0 with neg|rfl|pos
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, p= -((k+1:Nat):Int) := ⟨(-p).toNat-1,by omega⟩
    rw [show -((k+1:Nat):Int)-1= -((k+2:Nat):Int) by omega,
      show -((k+1:Nat):Int)+1= -(k:Int) by omega,west,west,west,west]
    exact law u t k
  · change c u (t+1)=rule (row u t (-1)) (row u t 0) (row u t 1)
    have l : row u t (-1)=a u t := west u t 1
    have r : row u t 1=east u t 0 := right u t 0
    rw [cen,l,r,a,inverse]
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, p=(k:Int)+1 := ⟨p.toNat-1,by omega⟩
    rw [show (k:Int)+1-1=k by omega,show (k:Int)+1+1=((k+1:Nat):Int)+1 by omega,
      right,right,right,east]
    cases k with
    | zero =>
      change rule _ _ _=rule (row u t 0) _ _
      rw [cen];rfl
    | succ k =>
      rw [show ((k+1:Nat):Int)=(k:Int)+1 by omega,right];rfl

theorem odd (u : Word) {t : Nat} (h : t%2=1) : c u t=false := by
  simp [c,select,h]

theorem isolated (u : Word) (t : Nat) : (c u t && c u (t+1))=false := by
  by_cases h : t%2=1
  · rw [odd u h];rfl
  · rw [odd u (by omega : (t+1)%2=1),Bool.and_false]

theorem head (u : Word) {t : Nat} (h : t%2=0) : a u t=true := by
  rw [a,odd u (by omega : (t+1)%2=1)]
  unfold rule c select
  cases e : east u t 0 <;> simp [h]

theorem legal (u : Word) : Legal (left u) := by
  intro t e
  change c u t=true at e
  change c u (t+1)= !(a u t)
  have h : t%2=0 := by
    apply Classical.byContradiction;intro n
    rw [odd u (by omega : t%2=1)] at e
    contradiction
  rw [head u h,odd u (by omega : (t+1)%2=1)]
  rfl

/-- All first differences landing on black are forbidden at every
even lag. This covers unbounded depths. -/
theorem avoids (u : Word) {i j : Nat} (same : i%2=j%2) (w : Nat) :
    ¬hit (left u) i j w := by
  apply ((iff_guard (law u) (legal u) i j).mpr ?_) 0 w
  intro k
  constructor
  · exact (isolated u (i+k)).trans (isolated u (j+k)).symm
  · rintro ⟨f,e⟩
    have ne : a u (i+k)≠a u (j+k) := split_zero.mp f
    by_cases h : (i+k)%2=0
    · exact ne ((head u h).trans (head u (by omega : (j+k)%2=0)).symm)
    · change c u (i+k)=true ∨ c u (j+k)=true at e
      rw [odd u (by omega : (i+k)%2=1),odd u (by omega : (j+k)%2=1)] at e
      simp at e

theorem step (u : Word) (t : Nat) :
    east u (t+1) 0=rule (c u t) (east u t 0) (east u t 1) := by rw [east];rfl

/-- With no data bit at this even time, two ticks suffice to restore
a black first eastern cell regardless of the deeper cells. -/
theorem restore (u : Word) {t : Nat} (even : t%2=0) (plain : t%6≠0) :
    east u (t+2) 0=true := by
  have act : c u t= !(east u t 0) := by simp [c,select,even,plain]
  have s : east u (t+1) 1 = rule (east u t 0) (east u t 1) (east u t 2) := by
    rw [east];rfl
  rw [step u (t+1),odd u (by omega : (t+1)%2=1),step u t,act,s]
  exact (show ∀ x y z : Bool, rule false (rule (!x) x y) (rule x y z)=true by decide) _ _ _

theorem prior (u : Word) (k : Nat) : east u (6*k+5) 0=true := by
  have e : east u (6*k+4) 0=true := restore u (t:=6*k+2) (by omega) (by omega)
  rw [step u (6*k+4),show c u (6*k+4)=false by simp [c,select,e,show (6*k+4)%6=4 by omega],e]
  rfl

theorem read (u : Word) (k : Nat) : c u (6*k)=u k := by
  have ok : east u (6*k) 0=true := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [show 6*(k+1)=6*k+4+2 by omega]
      exact restore u (t:=6*k+4) (by omega) (by omega)
  simp [c,select,ok,show 6*k%2=0 by omega,show 6*k%6=0 by omega,show 6*k/6=k by omega]

theorem complement (u : Word) (k : Nat) : a u (6*k+5)= !(u (k+1)) := by
  rw [a,show 6*k+5+1=6*(k+1) by omega,read,prior]
  simp [rule]


end Ruliology.CellularAutomata.Rule30Orbit.Free

namespace Ruliology.CellularAutomata.Rule30Orbit.Encode
open Black Rule30Jen Free
set_option maxHeartbeats 2500000

/-- Head agreement up to the preceding tick transports the next difference
bijectively to a bit of the initial western row. -/
theorem triangular (u v : Word) (d t : Nat)
    (pre : ∀ k<d, a u (t+k)=a v (t+k)) :
    left u t (d+1)=left v t (d+1) ↔ a u (t+d)=a v (t+d) := by
  have can : ∀ x y z : Bool, xor x z=xor y z ↔ x=y := by decide
  match d with
  | 0 => rfl
  | d+1 =>
    have ih := triangular u v d
    have f := ih (t+1) (fun k hk => by
      simpa only [Nat.add_assoc] using pre (1+k) (by omega))
    rw [show t+1+d=t+(d+1) by omega] at f
    have low := (ih t (fun k h => pre k (by omega))).mpr (pre d (by omega))
    refine Iff.trans ?_ f
    cases d with
    | zero =>
      have no (s : Word) : injection (left s) t=false := isolated s t
      rw [at_one (law u) (Free.legal u),at_one (law v) (Free.legal v),no,no,can,low,can]
    | succ n =>
      have less : left u t (n+1)=left v t (n+1) := by
        exact (triangular u v n t (fun k h => pre k (by omega))).mpr (pre n (by omega))
      rw [law u,law v,low,less]
      exact (can _ _ _).symm
termination_by d

theorem east_before {u v : Word} {n : Nat} (same : ∀ j<n, u j=v j)
    {t : Nat} (ht : t≤6*n) : east u t=east v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [east,east,ih (by omega)]
    simp only [select,same (t/6) (by omega)]

theorem clock_before {u v : Word} {n : Nat} (same : ∀ j<n, u j=v j)
    {t : Nat} (ht : t<6*n) : c u t=c v t := by
  unfold c select
  rw [east_before same (by omega : t≤6*n),same (t/6) (by omega)]

/-- Once the first k+1 requested values are fixed, western bit 6k+5
is a bijection in the next request, independent of later requests. -/
theorem toggle {u v : Word} (k : Nat) (same : ∀ j<k+1, u j=v j) :
    left u 0 (6*k+6)=left v 0 (6*k+6) ↔ u (k+1)=v (k+1) := by
  have e := triangular u v (6*k+5) 0 (by
    intro t ht
    rw [Nat.zero_add,a,a,clock_before same (by omega : t+1<6*(k+1)),
      clock_before same (by omega : t<6*(k+1)),east_before same (by omega : t≤6*(k+1))])
  rw [Nat.zero_add,complement,complement] at e
  exact e.trans ((show ∀ x y : Bool, (!x)=(!y) ↔ x=y by decide) _ _)

def program (want : Nat → Option Bool) (data : Word) : Nat → Bool
  | 0 => data 0
  | k+1 =>
    let approx := fun j => if _h : j<k+1 then program want data j else false
    match want k with
    | none => data (k+1)
    | some b => decide (left approx 0 (6*k+6) ≠ b)
termination_by t => t

theorem chosen (want : Nat → Option Bool) (data : Word) (k : Nat)
    {b : Bool} (req : want k=some b) : left (program want data) 0 (6*k+6)=b := by
  let u := program want data
  let v := fun j => if j<k+1 then u j else false
  have same : ∀ j<k+1, u j=v j := by intro j h;simp [v,h]
  have e := toggle k same
  have act : u (k+1) = decide (left v 0 (6*k+6) ≠ b) := by
    unfold u
    rw [program,req]
    simp [v,u]
  rw [act,show v (k+1)=false by simp [v]] at e
  exact (show ∀ x y b : Bool, (x=y ↔ decide (y≠b)=false) → x=b by decide) _ _ _ e

theorem unmarked (want : Nat → Option Bool) (data : Word) (k : Nat)
    (req : want k=none) : program want data (k+1)=data (k+1) := by
  rw [program,req]

theorem arbitrary (b : Word) :
    ∃ u, (∀ k, left u 0 (6*k+6)=b k) ∧
      ∀ i j, i%2=j%2 → ∀ w, ¬hit (left u) i j w := by
  refine ⟨program (fun k => some (b k)) (fun _ => true),fun k => ?_,fun _ _ e => avoids _ e⟩
  exact chosen _ _ k rfl


theorem embed (x : Word) :
    ∃ u, (∀ k, c u (12*k)=x k) ∧ (∀ k, a u (12*k+11)= !(x (k+1))) ∧
      (∀ k, left u 0 (12*k+6)=true) := by
  let want := fun k : Nat => if k%2=0 then some true else none
  let data := fun k : Nat => x (k/2)
  let u := program want data
  have free (k : Nat) : u (2*k)=x k := by
    cases k with
    | zero => unfold u;rw [program]
    | succ k =>
      have e : want (2*k+1)=none := by simp [want,show (2*k+1)%2=1 by omega]
      unfold u
      rw [show 2*(k+1)=2*k+1+1 by omega,unmarked want data _ e]
      unfold data
      rw [show (2*k+1+1)/2=k+1 by omega]
  refine ⟨u,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · rw [show 12*k=6*(2*k) by omega,Free.read,free]
  · rw [show 12*k+11=6*(2*k+1)+5 by omega,complement,show 2*k+1+1=2*(k+1) by omega,free]
  · rw [show 12*k+6=6*(2*k)+6 by omega]
    exact chosen want data _ (by simp [want,show 2*k%2=0 by omega])

/-- The observed columns need not be eventually periodic even with a
finite east side and no black first-difference landings for any even lag. -/
theorem counterexample :
    ∃ u, (∀ t p, row u (t+1) p=rule (row u t (p-1)) (row u t p) (row u t (p+1))) ∧
      (∀ p : Int, 0<p → row u 0 p=decide (p=1)) ∧
      (∀ k, row u 0 (-((12*k+6:Nat):Int))=true) ∧
      ¬EventuallyPeriodic (c u) ∧ ¬EventuallyPeriodic (a u) ∧
      (∀ i j, i%2=j%2 → ∀ w, ¬hit (left u) i j w) := by
  let x := Rule30DrivenLeftComplexity.drivenParity 1 (fun _ => false)
  have ap : ¬EventuallyPeriodic x := Rule30DrivenLeftComplexity.drivenL_parity_not_eventually_periodic
      (by decide : 0<1) (by decide : 0<1) (fun _ => false) (fun _ => rfl)
  obtain ⟨u,r,s,d⟩ := embed x
  refine ⟨u,full u,initial u,fun k => (west u 0 _).trans (d k),?_,?_,fun _ _ e => avoids u e⟩
  · rintro ⟨T,P,hp,p⟩
    apply ap
    refine ⟨T,P,hp,fun t ht => ?_⟩
    rw [←r,←r t,Nat.mul_add]
    exact periodic_mul p 12 _ (by omega)
  · rintro ⟨T,P,hp,p⟩
    apply ap
    refine ⟨T+1,P,hp,fun t ht => ?_⟩
    have h := periodic_mul p 12 (12*(t-1)+11) (by omega)
    rw [show 12*(t-1)+11+12*P=12*(t-1+P)+11 by omega,s,s,
      show t-1+P+1=t+P by omega,show t-1+1=t by omega] at h
    exact (show ∀ x y : Bool, (!x)=(!y) → x=y by decide) _ _ h

end Ruliology.CellularAutomata.Rule30Orbit.Encode

namespace Ruliology.CellularAutomata.Rule30Orbit.FreeWindow
open Black Rule30Jen Free Encode
set_option maxHeartbeats 1800000

def evolve (seed : Int → Bool) : Nat → Int → Bool
  | 0 => seed
  | t+1 => fun p => rule (evolve seed t (p-1)) (evolve seed t p) (evolve seed t (p+1))

def view (seed : Int → Bool) : Half := fun t k => evolve seed t (-(k:Int))
def crop (u : Word) (W : Nat) (p : Int) := if -(W:Int)≤p then row u 0 p else false

theorem cone (u : Word) (W t : Nat) (p : Int) (inside : -(W:Int)+t≤p) :
    evolve (crop u W) t p=row u t p := by
  induction t generalizing p with
  | zero => simp [evolve,crop,show -(W:Int)≤p by omega]
  | succ t ih =>
    simp only [evolve]
    rw [full,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem agrees (u : Word) {W t d : Nat} (h : t+d≤W) :
    view (crop u W) t d=left u t d := by
  unfold view
  rw [cone _ _ _ _ (by omega),west]

theorem avoids_prefix (u : Word) {W i j w : Nat} (hi : i+w<W) (hj : j+w<W)
    (s : i%2=j%2) : ¬hit (view (crop u W)) i j w := by
  rintro ⟨⟨eq,ne⟩,black⟩
  apply avoids u s w
  refine ⟨⟨fun d h => ?_,?_⟩,?_⟩
  · have e := eq d h
    rw [agrees _ (by omega),agrees _ (by omega)] at e
    exact e
  · rw [agrees _ (by omega),agrees _ (by omega)] at ne
    exact ne
  · rw [agrees _ (by omega),agrees _ (by omega)] at black
    exact black

def Valid (seed : Int → Bool) (W : Nat) :=
  (∀ p : Int, p< -(W:Int) → seed p=false) ∧ seed (-(W:Int))=true ∧
  (∀ p : Int, 0<p → seed p=decide (p=1)) ∧
  (∀ i j w, i+w<W → j+w<W → i%2=j%2 → ¬hit (view seed) i j w)

/-- 2^n prescribed signatures at width exactly 6n+6. The cone reaches
through the earlier of the two edges. Both landing times must be < W. -/
theorem many (n : Nat) (b : Fin n → Bool) :
    ∃ seed : Int → Bool, Valid seed (6*n+6) ∧
      ∀ k : Fin n, seed (-((6*k.val+6:Nat):Int))=b k := by
  let W := 6*n+6
  let v := fun k => if h : k<n then b ⟨k,h⟩ else true
  obtain ⟨u,d,_⟩ := arbitrary v
  have mark (k : Nat) (e : k≤n) : crop u W (-((6*k+6:Nat):Int))=v k := by
    unfold crop
    rw [ite_eq_left (by dsimp [W];omega),west,d]
  refine ⟨crop u W,⟨?_,?_,?_,fun i j w hi hj s => avoids_prefix _ hi hj s⟩,?_⟩
  · intro p h; simp [crop,show ¬-(W:Int)≤p by dsimp [W];omega]
  · exact (mark n (Nat.le_refl n)).trans (by simp [v])
  · intro p h
    unfold crop
    rw [ite_eq_left (by omega),initial u p h]
  · intro k
    rw [mark k.val (by omega)]
    simp [v,k.isLt]

end Ruliology.CellularAutomata.Rule30Orbit.FreeWindow
