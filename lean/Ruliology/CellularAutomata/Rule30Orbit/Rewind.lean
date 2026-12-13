module

public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30Orbit.FarSide
public import Ruliology.CellularAutomata.Rule30Orbit.Phases
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Rewind

Undo successive local transitions to recover part of a row. Analyze
how much of a crossing survives, when it first appears, and the cost of
extending a fixed prefix.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.StallPrefix
open Rule30Jen
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

abbrev Bits := Nat → Bool
def state : Fin 17 → Nat
  | 0 => 43691
  | 1 => 43683
  | 2 => 27299
  | 3 => 60067
  | 4 => 6819
  | 5 => 45795
  | 6 => 29411
  | 7 => 62179
  | 8 => 43747
  | 9 => 27363
  | 10 => 60131
  | 11 => 6883
  | 12 => 2531
  | 13 => 43491
  | 14 => 27107
  | 15 => 59875
  | _ => 6627

def step : Fin 17 → Bool → Bool → Fin 17
  | 0, a, b => if a then (if b then 3 else 2) else (if b then 1 else 4)
  | 1, a, b => if a then (if b then 10 else 9) else (if b then 8 else 11)
  | 2, a, b => if a then (if b then 10 else 9) else (if b then 8 else 11)
  | 3, a, b => if a then (if b then 10 else 9) else (if b then 8 else 11)
  | 4, a, b => if a then (if b then 10 else 9) else (if b then 8 else 11)
  | 5, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 6, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 7, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 8, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 9, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 10, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 11, a, b => if a then (if b then 15 else 14) else (if b then 13 else 16)
  | 12, a, b => if a then (if b then 7 else 6) else (if b then 5 else 12)
  | 13, a, b => if a then (if b then 7 else 6) else (if b then 5 else 12)
  | 14, a, b => if a then (if b then 7 else 6) else (if b then 5 else 12)
  | 15, a, b => if a then (if b then 7 else 6) else (if b then 5 else 12)
  | _, a, b => if a then (if b then 7 else 6) else (if b then 5 else 12)

def raw (n : Fin 17) : Bits := (state n).testBit

def insert (a : Bits) (i : Nat) := if i<3 then decide (i=1) else a (i-3)

def node (a : Bits) := ∃ n : Fin 17, ∀ i, i<16 → a i=raw n i

def arc (a b : Bits) :=
  ∀ i, i<14 → rule (b i) (b (i+1)) (b (i+2))=insert a i

private theorem table : ∀ (n : Fin 17) (a b : Bool), let u := raw (step n a b)
    u 14=a ∧ u 15=b ∧ ∀ i : Fin 14,
    rule (u i.val) (u (i.val+1)) (u (i.val+2))=insert (raw n) i.val := by
  decide

theorem closed {x y : Bits} (p : node x) (q : arc x y) : node y := by
  obtain ⟨n,m⟩ := p
  let v := step n (y 14) (y 15)
  have c : raw v 14=y 14 ∧ raw v 15=y 15 ∧ ∀ i : Fin 14,
      rule (raw v i.val) (raw v (i.val+1)) (raw v (i.val+2))=insert (raw n) i.val :=
    table n (y 14) (y 15)
  refine ⟨v,?_⟩
  have go (d : Nat) : ∀ i, i+d=15 → y i=raw v i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i l
      by_cases t : i=15
      · subst i;exact c.2.1.symm
      by_cases t' : i=14
      · subst i;exact c.1.symm
      have h := q i (by omega)
      have a : insert x i=insert (raw n) i := by
        unfold insert;split
        · rfl
        exact m _ (by omega)
      rw [a,ih (d-1) (by omega) (i+1) (by omega),ih (d-2) (by omega) (i+2) (by omega)] at h
      have z := c.2.2 ⟨i,by omega⟩
      exact (show ∀ a b c d, rule a b c=rule d b c → a=d by decide) _ _ _ _ (h.trans z.symm)
  exact fun i h => go (15-i) i (by omega)

theorem obstruction {f : Nat → Bits} {N : Nat}
    (initial : ∀ i, i<16 → f 0 i=(if i=0 then true else decide (i%2=1)))
    (path : ∀ t, t<N → arc (f t) (f (t+1))) : f N 1=true := by
  have all (t : Nat) (b : t≤N) : node (f t) := by
    induction t with
    | zero =>
      have a : ∀ i : Fin 16, (if i.val=0 then true else decide (i.val%2=1))=raw 0 i.val := by decide
      exact ⟨0,fun i l => (initial i l).trans (a ⟨i,l⟩)⟩
    | succ t ih => exact closed (ih (by omega)) (path _ b)
  obtain ⟨n,m⟩ := all N (by omega)
  exact (m 1 (by decide)).trans ((by decide : ∀ a : Fin 17, raw a 1=true) n)

end Ruliology.CellularAutomata.Rule30Orbit.StallPrefix

namespace Ruliology.CellularAutomata.Rule30Orbit.OriginBand
open Rule30Jen Rule30Diagonals Stock EastCode Placement RungScan Annulus
set_option maxHeartbeats 3000000

/-- Mismatch at a fixed physical site in a band counted from the right
edge of the first observation. -/
def Miss (B C x y : Nat) :=
  ∃ i, B≤i ∧ i≤C ∧ actual x (x-i) ≠ actual y (x-i)

private theorem ray {e d : Nat} (m : d≤e) (t L : Nat) :
    R d (t+2^e*L)=R d t := by
  have e' : (t+2^e*L)%2^d=t%2^d := by
    have z := Nat.pow_dvd_pow 2 m
    rw [←Nat.mod_mod_of_dvd _ z,←Nat.mod_mod_of_dvd t z,Nat.add_mul_mod_self_left]
  exact Residues.same (u:=R d) (T:=0) (P:=2^d) (fun a _ => R_periodic d a) ⟨by omega,by omega,e'⟩

private theorem left (t : Nat) : R (2*t) t=true := by
  unfold R; rw [show ((t:Int)-↑(2*t:Nat))= -↑t by omega,cell_left_edge]

private theorem outside {d t : Nat} (h : 2*t<d) : R d t=false :=
  cell_eq_false_of_lt t _ (by omega)

private theorem sample {x i t d : Nat} (g : i≤x) (h : x+d=t+i) :
    actual t (x-i)=R d t := by
  unfold actual R;congr 1;omega

/-- With a black cell at right depth r in a short template, copy that
template and all its small time shifts together near the moving edge.
Every older age and all of the next P ages miss this narrow strip. -/
theorem repel {B r u P x L : Nat} (lo : B≤r) (hi : r≤u) (bit : R r u=true)
    (copy : x=u+2^(2*u+2*P)*L) (old : 2*u+P≤x) :
    ∀ y, y≠x → y≤x+P → Miss B (2*u+P) x y := by
  intro y ne last
  by_cases far : y+r<x
  · refine ⟨r,lo,by omega,?_⟩
    rw [sample (d:=r) (by omega) rfl,copy,ray (by omega),bit]
    unfold actual
    rw [cell_eq_false_of_gt y _ (by omega)]
    decide
  by_cases prev : y<x
  · let p := x-y
    have s : 0<p ∧ p≤r := by unfold p;omega
    have a : y=u-p+2^(2*u+2*P)*L := by unfold p;omega
    refine ⟨2*u,by omega,by omega,?_⟩
    rw [sample (d:=2*u) (by omega) rfl,sample (d:=2*u-p) (by omega) (by omega),
      copy,ray (by omega),left,a,ray (by omega),outside (by omega)]
    decide
  let p := y-x
  have s : 0<p ∧ p≤P := by unfold p;omega
  have a : y=u+p+2^(2*u+2*P)*L := by unfold p;omega
  refine ⟨2*u+p,by omega,by omega,?_⟩
  rw [sample (d:=2*u+p) (by omega) rfl,sample (d:=2*(u+p)) (by omega) (by unfold p; omega),
    copy,ray (by omega),outside (by omega),a,ray (by omega),left]
  decide

/-- Refine any arithmetic progression to get an age-independent constant
outer band missing all earlier observations and a given future horizon. -/
theorem refineBand (B P r p : Nat) (pos : 0<p) :
    ∃ a b C, 0<b ∧ B≤C ∧ ∀ j : Nat, let x := r+(a+j*b)*p
      3*C+1≤x ∧ ∀ y, y≠x → y≤x+P → Miss B C x y := by
  let t := r+(B+1)*p
  let s := 2*t
  let u := t+2^s*p
  let C := 2*u+P
  let q := 2^(2*u+2*P)
  have pq : 0<q := Nat.two_pow_pos _
  have lb : B≤s := by
    have := Nat.le_mul_of_pos_right (B+1) pos
    unfold s t;omega
  have ub : s≤u := by
    have := Nat.le_mul_of_pos_right (2^s) pos
    have h : s<2^s := Nat.lt_two_pow_self
    unfold u;omega
  have blk : R s u=true := by
    unfold u; rw [ray (Nat.le_refl s)];exact left t
  refine ⟨B+1+2^s+(3*C+1)*q,q,C,pq,by unfold C;omega,?_⟩
  intro j x
  let L := (3*C+1+j)*p
  have eq : x=u+q*L := by
    unfold x u t L
    rw [Nat.add_assoc (B+1+2^s),Nat.add_mul (B+1+2^s),Nat.add_mul (B+1),
      ←Nat.add_mul (3*C+1) j,Nat.mul_comm (3*C+1+j),Nat.mul_assoc q,←Nat.add_assoc,←Nat.add_assoc]
  have big : 3*C+1≤x := by
    have h := Nat.le_mul_of_pos_right (3*C+1+j) pos
    have l := Nat.le_mul_of_pos_left L pq
    rw [eq];unfold L at *;omega
  exact ⟨big,repel lb ub blk eq (by unfold C at big;omega)⟩

/-- A high width cannot turn the entire moving edge into omitted sites. -/
theorem support {x w h : Nat} (g : Ladder x w h) : 4*h≤x+2 := by
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨age,k,m,_,mr,l⟩ := g
    have v := mr.2.1 (3*m) (by omega)
    have f := Tight.minimum (show Ladder x (k+3*m+3) (h+1) from ⟨age,k,m,Nat.le_refl _,mr,l⟩)
    by_cases u : k+2+3*m≤x
    · omega
    unfold actual at v
    rw [cell_eq_false_of_gt _ _ (by omega)] at v
    contradiction

theorem excludes {B C x y w : Nat} (old : 3*C+1≤x) (far : x≤w+B)
    (d : Miss B C x y) : rank w x ≠ rank w y := by
  intro s
  obtain ⟨_,a,e⟩ := collision s
  have l := support a
  obtain ⟨i,g,u,f⟩ := d
  exact f (e (x-i) (by omega) (by omega))

def Distinguish (B C n P x : Nat) :=
  3*C+1≤x ∧ ∀ y, y≠x → y≤x+P → ∃ a : Nat → Nat,
    (∀ i, i<n → B≤a i ∧ a i≤C ∧ actual x (x-a i)≠actual y (x-a i)) ∧
    ∀ i j, i<j → j<n → a i<a j

/-- Arbitrary many distinct sites in the same bounded strip. -/
theorem repeated (B n P r p : Nat) (pos : 0<p) :
    ∃ a b C, 0<b ∧ B≤C ∧ ∀ j : Nat, Distinguish B C n P (r+(a+j*b)*p) := by
  induction n with
  | zero =>
    obtain ⟨a,b,C,pb,l,h⟩ := refineBand B P r p pos
    exact ⟨a,b,C,pb,l,fun j => ⟨(h j).1,fun _ _ _ =>
      ⟨fun _ => 0,by intros;omega,by intros;omega⟩⟩⟩
  | succ n ih =>
    obtain ⟨a,b,C,pb,low,h⟩ := ih
    obtain ⟨d,e,D,pe,high,v⟩ := refineBand (C+1) P (r+a*p) (b*p) (Nat.mul_pos pb pos)
    refine ⟨a+d*b,e*b,D,Nat.mul_pos pe pb,by omega,?_⟩
    intro j
    have g := h (d+j*e)
    have z := v j
    rw [show a+d*b+j*(e*b)=a+(d+j*e)*b by rw [Nat.add_mul,Nat.mul_assoc j,Nat.add_assoc]]
    let x := r+(a+(d+j*e)*b)*p
    have same : r+a*p+(d+j*e)*(b*p)=x := by
      unfold x; rw [Nat.add_mul a,Nat.mul_assoc (d+j*e),←Nat.add_assoc]
    dsimp only at z;rw [same] at z
    refine ⟨z.1,fun y ne le => ?_⟩
    obtain ⟨f,sites,mono⟩ := g.2 y ne le
    obtain ⟨u,l,k,s⟩ := z.2 y ne le
    refine ⟨fun i => if i=n then u else f i,?_,?_⟩
    · intro i lt
      dsimp only;split
      · exact ⟨by omega,k,s⟩
      · obtain ⟨g,h,v⟩ := sites i (by omega);exact ⟨g,by omega,v⟩
    intro i j ij lt
    dsimp only;rw [ite_eq_right (by omega)]
    split
    · have := (sites i (by omega)).2.1;omega
    · exact mono i j ij (by omega)

/-- Simultaneous large depth and lack of any competing code up to P ticks
after the visit. All widths reaching the specified margin are covered. -/
def Guard (B n P H x : Nat) :=
  Ladder x (x-B) H ∧
  (∃ C, Distinguish B C (n+1) P x) ∧
  ∀ w y, x≤w+B → y≤x+P → rank w x=rank w y → x=y

theorem deep (B n P H r p : Nat) (pos : 0<p) :
    ∃ a b, 0<b ∧ ∀ j : Nat, Guard B n P H (r+(a+j*b)*p) := by
  obtain ⟨a,b,C,pb,_,f⟩ := repeated B (n+1) P r p pos
  obtain ⟨v,w,l,h⟩ := Placement.stack H B (r+a*p) (b*p) (Nat.mul_pos pb pos)
  refine ⟨a+v*b,w*b,Nat.mul_pos l pb,fun j => ?_⟩
  rw [show a+v*b+j*(w*b)=a+(v+j*w)*b by rw [Nat.add_mul,Nat.mul_assoc j,Nat.add_assoc]]
  have g := f (v+j*w)
  have s := (h j).2
  rw [←Nat.mul_assoc (v+j*w),Nat.add_assoc r,←Nat.add_mul] at s
  refine ⟨s,⟨C,g⟩,?_⟩
  intro W y width bound eq
  by_cases z : y=r+(a+(v+j*w)*b)*p
  · exact z.symm
  obtain ⟨u,d,_⟩ := g.2 _ z bound
  exact False.elim (excludes g.1 width ⟨_,d 0 (by omega)⟩ eq)

theorem parallel (B n P H N : Nat) (r p : Nat → Nat) (pos : ∀ i, 0<p i) :
    ∃ a b, 0<b ∧ ∀ j i : Nat, i<N → Guard B n P H (r i+(a+j*b)*p i) := by
  induction N with
  | zero => exact ⟨0,1,by decide,by intros;omega⟩
  | succ N ih =>
    obtain ⟨a,b,v,h⟩ := ih
    obtain ⟨d,e,u,g⟩ := deep B n P H (r N+a*p N) (b*p N) (Nat.mul_pos v (pos N))
    refine ⟨a+d*b,e*b,Nat.mul_pos u v,fun j i l => ?_⟩
    rw [show a+d*b+j*(e*b)=a+(d+j*e)*b by rw [Nat.add_mul,Nat.mul_assoc j,Nat.add_assoc]]
    by_cases eq : i=N
    · subst i
      rw [Nat.add_mul,Nat.mul_assoc (d+j*e),←Nat.add_assoc]
      exact g j
    exact h (d+j*e) i (by omega)

theorem consecutive (B n P H N r p : Nat) (pos : 0<p) :
    ∃ a b, 0<b ∧ ∀ j i : Nat, i<N → Guard B n P H (r+(a+j*b)*p+i) := by
  obtain ⟨a,b,v,h⟩ := parallel B n P H N (fun i => r+i) (fun _ => p) (fun _ => pos)
  exact ⟨a,b,v,fun j i l => by rw [show r+(a+j*b)*p+i=r+i+(a+j*b)*p by omega];exact h j i l⟩
end Ruliology.CellularAutomata.Rule30Orbit.OriginBand

namespace Ruliology.CellularAutomata.Rule30Orbit.Rewind
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open RungScan State
set_option maxHeartbeats 3600000
set_option maxRecDepth 4500

def num (t r : Nat) (s : State) := (scan r s t).2

theorem short (t n : Nat) (s : State) : num t n s ≤ n := by
  induction n generalizing t s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold num
    rw [scan]
    cases g : actual t (n+1)
    · by_cases b : s=a <;> simp [b] <;> exact (by
        first | exact ih _ _ | exact Nat.le_succ_of_le (ih _ _))
    exact Nat.le_succ_of_le (ih t (nextOne s))

private def rep : Nat → State → State
  | 0, s => s
  | n+1, s => rep n (nextOne s)

private theorem runaround (m : Nat) : rep (3*m+1) z=a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3*(m+1)+1=3*m+1+1+1+1 by omega]
    exact ih

private theorem walk {x p : Nat} (h : actual x (p+1)=false) (n : Nat)
    (b : ∀ j, j<n → actual x (p+2+j)=true) (s : State) (end₁ : rep n s=a) :
    num x (p+1+n) s = num (x-1) p forced + 1 := by
  induction n generalizing s with
  | zero =>
    change s=a at end₁
    subst s
    simp [num,scan,h,nextZero]
  | succ n ih =>
    have q := b n (by omega)
    rw [show p+2+n=p+1+n+1 by omega] at q
    unfold num
    rw [show p+1+(n+1)=p+1+n+1 by omega, scan, q]
    exact ih (fun j h => b j (by omega)) (nextOne s) end₁

/-- A horizontal marker in the unread part must earn a rewind,
even with any state inherited from further to the right. -/
private theorem cover {x p m l : Nat} (b : Mark x p m)
    (ih : ∀ i, p≤i → l≤num (x-1) i forced)
    {n : Nat} (h : p+3*m+3≤n) (s : State) : l+1≤num x n s := by
  induction n generalizing s with
  | zero => omega
  | succ n step =>
    by_cases g : actual x (n+1)=true
    · have prev : p+3*m+3≤n := by
        apply Classical.byContradiction; intro e
        rw [show n+1=p+3*m+3 by omega,b.2.2] at g
        contradiction
      unfold num
      rw [scan,g]
      exact step prev (nextOne s)
    have v := Bool.eq_false_iff.mpr g
    by_cases q : s=a
    · subst s
      simpa [num,scan,v,nextZero] using Nat.succ_le_succ (ih n (by omega))
    have left : l+1≤num x n z := by
      by_cases e : p+3*m+3≤n
      · exact step e z
      rw [show n=p+1+(3*m+1) by omega,walk b.1 _ b.2.1 z (runaround m)]
      exact Nat.succ_le_succ (ih _ (by omega))
    simpa [num,scan,v,q,nextZero] using left

theorem enough {x w h : Nat} (v : Ladder x w h) (s : State) : h≤num x w s := by
  induction h generalizing w x s with
  | zero => omega
  | succ h ih =>
    obtain ⟨_,p,m,b,f,t⟩ := v
    exact cover f (fun _ l => ih (wider t l) forced) b s

theorem exact_depth {x w h : Nat} : Ladder x w h ↔ h≤depth w x := by
  refine ⟨fun v => enough v start,fun v => ?_⟩
  have down {t r H : Nat} (u : Ladder t r H) (k : Nat) (l : k≤H) : Ladder t r k := by
    induction k generalizing t r H with
    | zero => trivial
    | succ k ih =>
      cases H with
      | zero => omega
      | succ H =>
        obtain ⟨o,i,m,q,f,w⟩ := u
        exact ⟨o,i,m,q,f,ih w (by omega)⟩
  exact down (collision (x:=x) (w:=w) rfl).2.1 h v

/-- Complete local test for a strict depth increase. -/
theorem gain {x w : Nat} :
    depth w (x+1)<depth (w+1) (x+1) ↔
    ∃ p m, p+3*m+3=w+1 ∧ Mark (x+1) p m ∧ depth w (x+1)≤depth p x := by
  change depth w (x+1)+1≤_ ↔ _
  rw [←exact_depth]
  constructor
  · rintro ⟨o,p,m,b,f,t⟩
    refine ⟨p,m,?_,f,exact_depth.mp t⟩
    by_cases v : p+3*m+3≤w
    · have d : Ladder (x+1) w (depth w (x+1)+1) := ⟨o,p,m,v,f,t⟩
      have := exact_depth.mp d;omega
    omega
  rintro ⟨p,m,b,f,t⟩
  exact ⟨by omega,p,m,by omega,f,exact_depth.mpr t⟩

end Ruliology.CellularAutomata.Rule30Orbit.Rewind

namespace Ruliology.CellularAutomata.Rule30Orbit.WidthBarrier
open Rule30Jen Rule30Prize EastCode Stock Placement Coupling WestTree LocalEvent Grow Basin ForkSuffix Packing
open Annulus DigitPack RungBound RungScan RungSplit Ceiling Bridge
set_option maxHeartbeats 2500000

theorem demand {k w x y j : Nat} (s : Split w k x y)
    (u : j≤w) (d : actual x j ≠ actual y j) : j+k≤depth w x ∧ 4*(j+k)≤w+1 := by
  obtain ⟨b,g⟩ := delay s
  have := Tight.minimum (collision s.1).2.1
  have h : j≤depth w x-k := by
    apply Classical.byContradiction
    intro no
    exact d (g _ (by omega) u)
  omega

theorem cutoff {k w x y : Nat} (s : Split w k x y) : w<max x y := by
  obtain ⟨e,_,_⟩ := collision s.1
  have a := age w x
  have b := age w y
  apply Classical.byContradiction
  intro no
  rcases Nat.lt_trichotomy x y with l|l|l
  · have d : actual x y ≠ actual y y := by
      unfold actual
      rw [Rule30Diagonals.cell_eq_false_of_gt x (y:Int) (by omega),Rule30BlackRuns.cell_right_edge]
      decide
    have := (demand s (by omega) d).1
    omega
  · subst y;exact s.2.2 (fun _ _ => rfl)
  have d : actual x x ≠ actual y x := by
    unfold actual
    rw [Rule30Diagonals.cell_eq_false_of_gt y (x:Int) (by omega),Rule30BlackRuns.cell_right_edge]
    decide
  have := (demand s (by omega) d).1
  omega

/-- A finite computation can exclude *every* width at a fixed age pair. -/
theorem reject {k x y : Nat} (v : ∀ w, w<max x y →
    depth w x≤k ∨ ∃ j, j≤w ∧ actual x j ≠ actual y j ∧ w+1<4*(j+k)) :
    ∀ w, ¬Split w k x y := by
  intro w s
  rcases v _ (cutoff s) with low|⟨j,p,q,r⟩
  · exact Nat.not_lt_of_ge low (delay s).1
  exact Nat.not_lt_of_ge (demand s p q).2 r

/-- Among all successful widths at one pair, remember only where the
rightmost disagreement lies. Heights and exact widths may vary. -/
def Record (k x y j : Nat) := ∃ w, Split w k x y ∧ 0<j ∧ j≤w ∧
    actual x j ≠ actual y j ∧ Rim x y j w

theorem jump {k x y i j : Nat} (p : Record k x y i)
    (q : Record k x y j) (l : i<j) : 4*(i+k)≤j := by
  obtain ⟨w,s,_,u,d,r⟩ := p
  obtain ⟨_,_,_,_,z,_⟩ := q
  have b : w<j := by
    apply Classical.byContradiction
    intro a
    exact z (r j l (by omega))
  exact Nat.le_trans (demand s u d).2 b

/-- Count distinct disagreement positions, not the number of widths. -/
theorem geometric {k x y n : Nat} {f : Nat → Nat}
    (valid : ∀ i, i≤n → Record k x y (f i))
    (inc : ∀ i, i<n → f i<f (i+1)) :
    4^(n+1)*(3*f 0+4*k) ≤ 3*max x y+4*k := by
  have h (i : Nat) (g : i≤n) : 4^i*(3*f 0+4*k) ≤ 3*f i+4*k := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := jump (valid i (by omega)) (valid (i+1) g) (inc i (by omega))
      have v := ih (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (4^i) 4,Nat.mul_assoc]
      omega
  have u := h n (Nat.le_refl _)
  obtain ⟨w,s,_,l,d,_⟩ := valid _ (Nat.le_refl n)
  have a := cutoff s
  have b := (demand s l d).2
  rw [Nat.pow_succ,Nat.mul_comm (4^n) 4,Nat.mul_assoc]
  omega
end Ruliology.CellularAutomata.Rule30Orbit.WidthBarrier

namespace Ruliology.CellularAutomata.Rule30Orbit.Spatial
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open RungScan State
set_option maxHeartbeats 3600000
set_option maxRecDepth 4500
-- State transitions from Scan, local copies of its private lemmas.
private theorem one {t r W : Nat} {s : State}
    (v : seen t (r+1) W s) (g : actual t (r+1)=true) : seen t r W (nextOne s) := by
  have add (l : Nat) (u : run t (r+1) W l) : run t r W (l+1) := by
    obtain ⟨h,c,d⟩ := u
    refine ⟨by omega,?_,by rwa [show r+(l+1)=r+1+l by omega]⟩
    intro i hi
    cases i with
    | zero => exact g
    | succ i =>
      rw [show r+1+(i+1)=r+1+1+i by omega]
      exact c i (by omega)
  cases s with
  | start | forced => trivial
  | z | a => obtain ⟨m,h⟩ := v;exact ⟨m,add _ h⟩
  | b =>
    obtain ⟨m,h⟩ := v
    exact ⟨m+1,by rw [show 3*(m+1)=3*m+2+1 by omega];exact add _ h⟩

private theorem hit {t r W : Nat} (v : seen t (r+1) W a)
    (g : actual t (r+1)=false) : ∃ m, r+3*m+3≤W ∧ Mark t r m := by
  obtain ⟨m,h,c,d⟩ := v
  exact ⟨m,by omega,g,c,by rwa [show r+3*m+3=r+1+(3*m+1)+1 by omega]⟩


open Rewind Bridge Ceiling

private theorem motion {n W x y j : Nat} {s : State}
    (L : n≤W) (v : seen x n W s) (e : Rim x y j W)
    (b : j=0 ∨ j<num x n s) : scan n s x=scan n s y := by
  induction n generalizing W x y j s with
  | zero => rfl
  | succ n ih =>
    have g := short x (n+1) s
    have c := e (n+1) (by omega) L
    rw [scan,scan,←c]
    unfold num at b
    rw [scan] at b
    cases z₁ : actual x (n+1) with
    | true =>
      rw [z₁] at b
      exact ih (by omega : n≤W) (one v z₁) e b
    | false =>
      rw [z₁] at b
      by_cases h : s=a
      · subst s
        obtain ⟨m,len,q⟩ := hit v z₁
        simp only [Bool.false_eq_true,ite_false,ite_true,nextZero] at b ⊢
        have bound := short (x-1) n forced
        unfold num at bound
        have l : j≤n := by omega
        have z₂ : Mark y n m :=
          ⟨(e _ (by omega) (by omega)).symm.trans q.1,
           fun i z => (e _ (by omega) (by omega)).symm.trans (q.2.1 i z),
           (e _ (by omega) (by omega)).symm.trans q.2.2⟩
        cases x with
        | zero => have a₀ := q.2.1 0 (by omega);simp [actual,cell] at a₀;omega
        | succ x =>
          cases y with
          | zero => have a₀ := z₂.2.1 0 (by omega);simp [actual,cell] at a₀;omega
          | succ y =>
            have r : Rim x y (j-1) n := by
              cases j with
              | zero => exact fun i _ hi => (Stock.back q len (Annulus.zero.mp e)).2 i hi
              | succ j => exact Annulus.back l q len e
            rw [Nat.add_sub_cancel] at b
            have k := ih (x:=x) (y:=y) (s:=forced) (Nat.le_refl n)
              (Stock.black q) r (by unfold num;omega)
            simp only [Nat.add_sub_cancel,k]
      simp only [Bool.false_eq_true,ite_false,ite_eq_right h,nextZero] at b ⊢
      have z₂ : seen x n W z := ⟨0,by simpa [run] using And.intro L z₁⟩
      rw [ih (by omega : n≤W) z₂ e b]

theorem same_scan {w x y j : Nat} (v : Ladder x w (j+1)) (e : Rim x y j w) :
    rank w x=rank w y ∧ depth w x=depth w y := by
  have a : j<num x w start := exact_depth.mp v
  have r := motion (s:=start) (Nat.le_refl w) (by trivial) e (.inr a)
  exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩

theorem read_scan {w x y : Nat} (e : Read x y w) :
    rank w x=rank w y ∧ depth w x=depth w y := by
  have r := motion (s:=start) (Nat.le_refl w) (by trivial) (Annulus.zero.mpr e) (.inl rfl)
  exact ⟨congrArg Prod.fst r,congrArg Prod.snd r⟩

/-- The test only needs two spatial observations. No previously computed
center history, common clock, age cut or inner choice of partners. -/
theorem spatial {w k x y : Nat} (p : 0<k) :
    Split w k x y ↔ ∃ j, Ladder x w (k+j) ∧ Rim x y j w ∧ ¬Read x y w := by
  constructor
  · intro f
    obtain ⟨l,r⟩ := delay f
    exact ⟨_,exact_depth.mpr (by omega : k+(depth w x-k)≤depth w x),r,f.2.2⟩
  rintro ⟨j,g,r,d⟩
  have l := exact_depth.mp g
  obtain ⟨u,b⟩ := same_scan (exact_depth.mpr (by omega : j+1≤depth w x)) r
  refine ⟨u,?_,d⟩
  unfold startAge;rw [←b]
  have a := (collision u).2
  have z := (PhaseSuffix.address (show depth w x≤y by rw [b];exact age _ _)
    a.1 a.2 j (by omega)).mp r
  exact fun i v => z i (by omega)

theorem promote {w W k x y : Nat} (p : 0<k) (v : Split w k x y) (l : w≤W)
    (e : ∀ i, w<i → i≤W → actual x i=actual y i) :
    Split W (k+(depth W x-depth w x)) x y := by
  obtain ⟨u,r⟩ := delay v
  have big := exact_depth.mp (wider (collision v.1).2.1 l)
  apply (spatial (by omega)).mpr
  refine ⟨depth w x-k,exact_depth.mpr (by omega),?_,fun q => v.2.2 (fun i hi => q i (by omega))⟩
  intro i b c
  by_cases a : w<i
  · exact e i a c
  exact r i b (by omega)
end Ruliology.CellularAutomata.Rule30Orbit.Spatial

namespace Ruliology.CellularAutomata.Rule30Orbit.Crossing
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open Bridge RungScan Rewind Spatial
set_option maxHeartbeats 3600000

def First (k r x : Nat) := k<depth r x ∧ depth (r-1) x≤k
def Pair (k r x y : Nat) :=
  First k r x ∧ Rim x y 1 r ∧ actual x 1≠actual y 1

theorem mono {w v : Nat} (x : Nat) (l : w≤v) : depth w x≤depth v x :=
  exact_depth.mp (wider (collision (w:=w) (x:=x) rfl).2.1 l)

theorem first {k w x : Nat} (u : k<depth w x) :
    ∃ r, r≤w ∧ First k r x := by
  induction w with
  | zero => have := short x 0 State.start;exact False.elim (Nat.not_lt_of_ge (Nat.le_trans this (Nat.zero_le k)) u)
  | succ w ih =>
    by_cases z : k<depth w x
    · obtain ⟨r,a,b⟩ := ih z
      exact ⟨r,by omega,b⟩
    exact ⟨w+1,by omega,u,by rw [Nat.add_sub_cancel];omega⟩

theorem shared {k r x y : Nat} (p : 0<k) (h : First k r x) (e : Rim x y 1 r) :
    First k r y := by
  have a := (same_scan (exact_depth.mpr (by have := h.1;omega : 1+1≤depth r x)) e).2
  refine ⟨by rw [←a];exact h.1,?_⟩
  by_cases b : k<depth (r-1) y
  · have d := (same_scan (y:=x) (j:=1) (exact_depth.mpr (by omega : 1+1≤depth (r-1) y))
      (fun i u v => (e i u (by omega)).symm)).2
    have := h.2;omega
  omega

theorem split {k r x y : Nat} (p : 0<k) (a : Pair k r x y) : Split r k x y := by
  have z : Ladder x r (k+1) := exact_depth.mpr a.1.1
  have := Tight.minimum z
  exact (spatial p).mpr ⟨1,z,a.2.1,fun g => a.2.2 (g 0 (by omega))⟩

private theorem narrow {k j w x y : Nat} (p : 0<k)
    (a : Ladder x w (k+j)) (b : Rim x y j w) (v : ¬Read x y w) :
    ∃ n r, n<j ∧ n≤x ∧ n≤y ∧ r+3*n≤w ∧ Pair k r (x-n) (y-n) := by
  induction j generalizing w x y with
  | zero => exact False.elim (v (Annulus.zero.mp b))
  | succ j ih =>
    by_cases z : actual x (j+1)=actual y (j+1)
    · have lo := exact_depth.mp a
      have e : Rim x y j w := by
        intro i h l
        by_cases m : i=j+1
        · rwa [m]
        exact b _ (by omega) l
      obtain ⟨n,r,u,t⟩ := ih (exact_depth.mpr (by omega)) e v
      exact ⟨n,r,by omega,t⟩
    by_cases t : j=0
    · subst j
      obtain ⟨r,l,h⟩ := first (show k<depth w x from exact_depth.mp a)
      exact ⟨0,r,by omega,by omega,by omega,by omega,h,fun i h' u => b i h' (by omega),z⟩
    change Ladder x w (k+j+1) at a
    obtain ⟨o,c,m,d,f,h⟩ := a
    have g := Tight.minimum h
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero =>
        have e := (b (c+2) (by omega) (by omega)).symm.trans (f.2.1 0 (by omega))
        simp [actual,cell] at e;omega
      | succ y =>
        have e := Annulus.back (by omega) f d b
        have u : ¬Read x y c := by
          intro r
          apply z
          rw [actual_law,actual_law]
          have e₀ := r (j-1) (by omega)
          rw [show j-1+1=j by omega] at e₀
          rw [e₀,r j (by omega),r (j+1) (by omega)]
        obtain ⟨n,r,n₁,n₂,n₃,l,s⟩ := ih h e u
        exact ⟨n+1,r,by omega,by omega,by omega,by omega,
          by rwa [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega]⟩

/-- The reduction retreats synchronously, retaining even the original
lag. It fixes both the discrepancy position and the stopping rule. -/
theorem normalize {k w x y : Nat} (p : 0<k) (s : Split w k x y) :
    ∃ n r, n+k<depth w x ∧ n≤x ∧ n≤y ∧ r+3*n≤w ∧ Pair k r (x-n) (y-n) := by
  obtain ⟨l,e⟩ := delay s
  obtain ⟨n,r,m,q⟩ := narrow p (exact_depth.mpr (by omega : k+(depth w x-k)≤depth w x)) e s.2.2
  exact ⟨n,r,by omega,q⟩

theorem criterion {k : Nat} (p : 0<k) :
    (∃ w x y, Split w k x y) ↔ ∃ r x y, Pair k r x y := by
  constructor
  · rintro ⟨w,x,y,s⟩
    obtain ⟨n,r,_,_,_,_,q⟩ := normalize p s
    exact ⟨r,_,_,q⟩
  rintro ⟨r,x,y,s⟩
  exact ⟨r,x,y,split p s⟩

theorem solution (g : ∀ k, 0<k → ∃ r x y, Pair k r x y) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,s⟩ := (criterion (by omega : 0<T+h)).mpr (g _ (by omega))
  have := Bridge.finite p q s
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Crossing

namespace Ruliology.CellularAutomata.Rule30Orbit.EastSurplus
open Rule30Jen Rule30Prize Rule30Diagonals Stock EastCode RungScan OriginBand EastRate
open Coupling WestTree ForkSuffix
set_option maxHeartbeats 4200000

/-- A black site appears in each fixed pair by the left edge deadline. -/
theorem nearby (k a : Nat) :
    ∃ t i : Nat, a≤t ∧ t≤2*a+k ∧ k≤i ∧ i≤k+1 ∧ cell t i=true := by
  apply Classical.byContradiction
  intro bad
  have walk (d : Nat) : ∀ t : Nat, a≤t → t+d≤2*a+k →
      cell t ((k:Int)-d)=false ∧ cell t ((k:Int)-d+1)=false := by
    induction d with
    | zero =>
      intro t l r
      have g (i : Nat) (h : k≤i) (u : i≤k+1) : cell t i=false :=
        Bool.eq_false_iff.mpr (fun q => bad ⟨_,_,l,by omega,h,u,q⟩)
      simpa using And.intro (g k (by omega) (by omega)) (g (k+1) (by omega) (by omega))
    | succ d ih =>
      intro t l r
      have b := ih t l (by omega)
      have c := ih (t+1) (by omega) (by omega)
      rw [show (k:Int)-↑(d+1:Nat)=(k:Int)-d-1 by omega,Int.sub_add_cancel,
        cell_left,b.1,b.2,c.1]
      exact ⟨rfl,rfl⟩
  have f := (walk (k+a) a (by omega) (by omega)).1
  rw [show (k:Int)-↑(k+a:Nat)= -(a:Int) by omega,cell_left_edge] at f
  contradiction

private theorem ancestor {t : Nat} {i : Int} (d : Nat) (p : cell (t+d) i=true) :
    ∃ j : Int, i-d≤j ∧ j≤i+d ∧ cell t j=true := by
  induction d generalizing i with
  | zero => exact ⟨i,by omega,by omega,p⟩
  | succ d ih =>
    have parent : ∃ j : Int, i-1≤j ∧ j≤i+1 ∧ cell (t+d) j=true := by
      apply Classical.byContradiction
      intro b
      have g (l : Int) (a : i-1≤l) (q : l≤i+1) : cell (t+d) l=false :=
        Bool.eq_false_iff.mpr (fun u => b ⟨l,a,q,u⟩)
      rw [←Nat.add_assoc,cell,g _ (by omega) (by omega),g _ (by omega) (by omega),
        g _ (by omega) (by omega)] at p
      contradiction
    obtain ⟨u,a,b,c⟩ := parent
    obtain ⟨j,l,f,h⟩ := ih c
    exact ⟨j,by omega,by omega,h⟩

theorem templates (k : Nat) :
    ∃ u : Nat, 2*k+1≤u ∧ u≤6*k+2 ∧
    ∀ j, j≤k → ∃ r, j≤r ∧ r≤u+j ∧ R r (u+j)=true := by
  obtain ⟨t,i,l,b,z,m,h⟩ := nearby k (3*k+1)
  refine ⟨t-k,by omega,by omega,?_⟩
  intro j u
  obtain ⟨q,r,f,y⟩ := ancestor (t:=t-k+j) (i:=i) (k-j)
    (by rwa [show t-k+j+(k-j)=t by omega])
  refine ⟨t-k+j-q.toNat,by omega,by omega,?_⟩
  unfold R
  rwa [show (↑(t-k+j:Nat):Int)-↑(t-k+j-q.toNat:Nat)=q by omega]

private theorem fresh {w x y : Nat} (a : x≤w) (b : y<x) : rank w x≠rank w y := by
  intro e
  obtain ⟨_,v,r⟩ := collision e
  have := support v
  have f := r x (by omega) a
  unfold actual at f
  have g := R_zero x
  unfold R at g
  simp at g
  rw [g,cell_eq_false_of_gt _ _ (by omega)] at f
  contradiction


def Segment (w k : Nat) :=
  ∀ x y, x≤w+k → y<x → rank w x≠rank w y

/-- Explicit dyadic progression of widths whose first w+k+1 ages
all have different scan ranks, hence different spatial words. -/
theorem progressions (k : Nat) :
    ∃ u, 2*k+1≤u ∧ u≤6*k+2 ∧ ∀ m L : Nat,
      14*k+4≤m → 0<L → Segment (u+2^m*L) k := by
  obtain ⟨u,a,b,t⟩ := templates k
  refine ⟨u,a,b,?_⟩
  intro m L v n x y l h
  by_cases s : x≤u+2^m*L
  · exact fresh s h
  let j := x-(u+2^m*L)
  have small : j≤k := by unfold j;omega
  obtain ⟨r,z,d,e⟩ := t j small
  have low : 2*(u+j)+2*0≤m := by omega
  have eq : x=u+j+2^(2*(u+j)+2*0)*(2^(m-(2*(u+j)+2*0))*L) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le low]
    unfold j;omega
  have := Nat.le_mul_of_pos_right (2^m) n
  have : m<2^m := Nat.lt_two_pow_self
  have dm : m-2<2^(m-2) := Nat.lt_two_pow_self
  have pm : 2^m=2^(m-2)*4 := by rw [←show 2^2=4 by decide, ←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have c : 3*(2*(u+j)+0)+1≤x := by unfold j at *;omega
  exact excludes c (by unfold j;omega) (repel z d e eq (by omega) y (by omega) (by omega))

theorem sample {w k : Nat} (u : Segment w k) : Sample w (w+k+1) := by
  refine ⟨fun x => x,fun x y a b h => ?_⟩
  have g : rank w x=rank w y := (Spatial.read_scan h).1
  rcases Nat.lt_trichotomy x y with s|s|s
  · exact False.elim (u y x (by omega) s g.symm)
  · exact s
  exact False.elim (u x y (by omega) s g)

theorem advance {T h w N : Nat} (p : 0<h) (q : Regular h T)
    (s : Sample w N) : Sample (w+1) (N+1) := by
  obtain ⟨x,y,_,_,v,f⟩ := FarRight.branch p q 0 w
  obtain ⟨t,g⟩ := s
  have add : ∃ u, ∀ i, i<N → ¬Read (t i) u (w+1) := by
    by_cases a : ∃ i, i<N ∧ Read (t i) x (w+1)
    · obtain ⟨i,l,e⟩ := a
      refine ⟨y,fun j b r => ?_⟩
      have id : i=j := by
        apply g _ _ l b
        intro k hi
        exact (e _ (by omega : k<w+1)).trans
          ((v k (by omega) (by omega)).trans (r _ (by omega : k<w+1)).symm)
      subst j
      apply f
      rw [Nat.zero_add]
      exact (e w (by omega)).symm.trans (r w (by omega))
    exact ⟨x,fun i l b => a ⟨i,l,b⟩⟩
  obtain ⟨u,z⟩ := add
  refine ⟨fun i => if i<N then t i else u,fun i j l b r => ?_⟩
  dsimp only at r
  split at r <;> split at r
  · exact g _ _ (by assumption) (by assumption) (fun k m => r k (by omega))
  · exact False.elim (z i (by assumption) r)
  · exact False.elim (z j (by assumption) (fun k m => (r k m).symm))
  omega

theorem logarithmic {T h : Nat} (p : 0<h) (q : Regular h T)
    {w k : Nat} (l : 2^(14*k+5)≤w) : Sample w (w+k+1) := by
  obtain ⟨u,_,b,s⟩ := progressions k
  have v := sample (s (14*k+4) 1 (by omega) (by omega))
  rw [Nat.mul_one] at v
  rw [show 14*k+5=14*k+4+1 by omega,Nat.pow_succ] at l
  have : 14*k+4<2^(14*k+4) := Nat.lt_two_pow_self
  obtain ⟨n,rfl⟩ : ∃ n, w=u+2^(14*k+4)+n := ⟨w-(u+2^(14*k+4)),by omega⟩
  clear l
  induction n with
  | zero => exact v
  | succ n ih =>
    rw [show u+2^(14*k+4)+(n+1)+k+1=u+2^(14*k+4)+n+k+1+1 by omega]
    exact advance p q ih
end Ruliology.CellularAutomata.Rule30Orbit.EastSurplus

namespace Ruliology.CellularAutomata.Rule30Orbit.Probes
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open Bridge RungScan Rewind Spatial
set_option maxHeartbeats 4500000
set_option maxRecDepth 4500

def Trio (t p : Nat) (a b c : Bool) :=
  actual t (p+1)=a ∧ actual t (p+2)=b ∧ actual t (p+3)=c

/-- At each node the positions further right are constant. The triple
is fully selectable. Its descendants can put their probes at unrelated
positions. No requirement on gaps between triples. -/
def Tree (m : Nat) : Nat → Nat → (Nat → Prop) → Prop
  | _, 0, P => ∃ x, P x
  | w, d+1, P => ∃ p, ∃ Q : Nat → Prop, m≤p ∧ p+3≤w ∧
    (∀ x, Q x → P x) ∧ (∀ x y, Q x → Q y → Rim x y (p+3) w) ∧
    ∀ a b c, Tree m p d (fun x => Q x ∧ Trio x p a b c)

theorem member {m w d : Nat} {P : Nat → Prop} (tr : Tree m w d P) : ∃ x, P x := by
  induction d generalizing w P with
  | zero => exact tr
  | succ d ih =>
    obtain ⟨p,Q,_,_,sub,_,br⟩ := tr
    obtain ⟨x,h,_⟩ := ih (br false true false)
    exact ⟨x,sub _ h⟩

theorem restrictTo {m w d : Nat} {P Q : Nat → Prop} (tr : Tree m w d Q)
    (sub : ∀ t, Q t → P t) : Tree m w d P := by
  cases d with
  | zero => obtain ⟨x,h⟩ := tr;exact ⟨x,sub _ h⟩
  | succ d =>
    obtain ⟨p,R,l,v,s,r,b⟩ := tr
    exact ⟨p,R,l,v,fun t a => sub _ (s _ a),r,b⟩

def Tie (x y i : Nat) :=
  actual x i=actual y i ∧ (actual x i || actual x (i+1))=(actual y i || actual y (i+1))

private theorem lower {x y i : Nat} (t : Tie x y (i+1))
    (c : actual (x+1) (i+1)=actual (y+1) (i+1)) : Tie x y i := by
  rw [actual_law,actual_law] at c
  have a : actual x i=actual y i := by
    apply (show ∀ a b c v z f : Bool, rule a b c=rule v z f →
      (b || c)=(z || f) → a=v by decide) _ _ _ _ _ _ c t.2
  exact ⟨a,by rw [a,t.1]⟩

private theorem pull {x y w i : Nat} (e : Tie x y w) (_b : i≤w)
    (v : Rim (x+1) (y+1) i w) :
    ∀ l, i≤l → l≤w → Tie x y l := by
  have walk (n : Nat) (l : Nat) (a : i≤l) (z : l+n=w) : Tie x y l := by
    induction n generalizing l with
    | zero => exact (by rw [show l=w by omega];exact e)
    | succ n ih => exact lower (ih (l+1) (by omega) (by omega)) (v _ (by omega) (by omega))
  exact fun l a z => walk (w-l) l a (by omega)

private theorem select {p x y : Nat} {a b c : Bool}
    (t : Tie x y (p+3))
    (v : Trio (x+1) p (rule a b c) (rule b c (actual y (p+3)))
      (rule c (actual y (p+3)) (actual y (p+4)))) :
    Trio x (p-1) a b c ∨ p=0 := by
  by_cases h : p=0
  · exact .inr h
  obtain ⟨u,b₁,c₁⟩ := v
  rw [actual_law] at u
  rw [actual_law x (p+1)] at b₁
  rw [actual_law x (p+2)] at c₁
  have f : ∀ a b c v z f : Bool, rule a b c=rule v z f →
      (b || c)=(z || f) → a=v := by decide
  have cc : actual x (p+2)=c := f _ _ _ _ _ _ c₁ t.2
  have bb : actual x (p+1)=b := f _ _ _ _ _ _ b₁ (by rw [cc,t.1])
  have aa : actual x p=a := f _ _ _ _ _ _ u (by rw [bb,cc])
  exact .inl ⟨by rwa [show p-1+1=p by omega],by rwa [show p-1+2=p+1 by omega],
    by rwa [show p-1+3=p+2 by omega]⟩

/-- A common predecessor state at the right edge transports the entire
adaptive tree exactly one place to the west in the preceding row. -/
theorem shift {m w d : Nat} {P : Nat → Prop} (tr : Tree (m+1) w d P)
    (pos : ∀ t, P t → 0<t)
    (tie : ∀ x y, P (x+1) → P (y+1) → Tie x y w) :
    Tree m (w-1) d (fun t => P (t+1)) := by
  induction d generalizing w P with
  | zero =>
    obtain ⟨t,z⟩ := tr
    exact ⟨t-1,by change P (t-1+1); rw [show t-1+1=t by have := pos t z; omega];exact z⟩
  | succ d ih =>
    obtain ⟨p,Q,l,u,s,r,br⟩ := tr
    have old (x) (b : Q x) := pos x (s x b)
    have link (x y : Nat) (v : Q (x+1)) (e : Q (y+1)) :=
      pull (tie x y (s _ v) (s _ e)) u (r _ _ v e)
    obtain ⟨z,v,_⟩ := member (br false true false)
    cases z with
    | zero => have := old 0 v;omega
    | succ z =>
      refine ⟨p-1,fun t => Q (t+1),by omega,by omega,fun t e => s _ e,?_,?_⟩
      · intro x y b c i a h
        exact (link x y b c i (by omega) (by omega)).1
      intro a b c
      let A := rule a b c
      let B := rule b c (actual z (p+3))
      let C := rule c (actual z (p+3)) (actual z (p+4))
      have sub (x y : Nat) (v₁ : Q (x+1) ∧ Trio (x+1) p A B C)
          (v₂ : Q (y+1) ∧ Trio (y+1) p A B C) : Tie x y p := by
        have e := link x y v₁.1 v₂.1 (p+3) (by omega) u
        exact lower (lower (lower e (v₁.2.2.2.trans v₂.2.2.2.symm))
          (v₁.2.2.1.trans v₂.2.2.1.symm)) (v₁.2.1.trans v₂.2.1.symm)
      apply restrictTo (ih (br A B C) (fun _ t => old _ t.1) sub)
      intro x t
      exact ⟨t.1,(select (link x z t.1 v _ (by omega) u) t.2).resolve_right (by omega)⟩
end Ruliology.CellularAutomata.Rule30Orbit.Probes

namespace Ruliology.CellularAutomata.Rule30Orbit.ZeroDelay
open Rule30Jen Rule30Prize Stock EastCode Annulus RungScan Rewind Bridge
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

/-- At zero delay the first ladder need not be shared. Sites 1 through 3
read 010 and 110 on these two singleton rows. -/
theorem boundary :
    (∃ j, Ladder 2 3 (0+j) ∧ Rim 2 8 j 3 ∧ ¬ Read 2 8 3) ∧
    depth 3 2=1 ∧ depth 3 8=0 ∧ ¬ Split 3 0 2 8 := by
  have u : depth 3 2=1 := by decide
  have v : depth 3 8=0 := by decide
  refine ⟨⟨1,exact_depth.mpr (by omega),?_,?_⟩,u,v,?_⟩
  · intro i lo hi
    rcases (show i=2 ∨ i=3 by omega) with b|b <;> subst i <;> decide
  · intro e
    exact (by decide : actual 2 1≠actual 8 1) (e 0 (by decide))
  intro s
  have := (collision s.1).1
  omega

/-- No shorter width even supplies the putative right-hand side. -/
theorem minimum {w x y j : Nat} (a : Ladder x w (0+j))
    (e : Rim x y j w) (z : ¬ Read x y w) : 3≤w := by
  have := Tight.minimum a
  have u : j≠0 := fun h => z (Annulus.zero.mp (h ▸ e))
  omega
end Ruliology.CellularAutomata.Rule30Orbit.ZeroDelay

namespace Ruliology.CellularAutomata.Rule30Orbit.Debut
open Rule30Jen Rule30Prize EastCode Stock Annulus RungScan Bridge Crossing
set_option maxHeartbeats 3400000

def Hit (k t : Nat) := ∃ w x y, max x y=t ∧ Split w k x y
def Event (k r x t : Nat) :=
  x<t ∧ r<t ∧ Pair k r x t ∧ First k r t ∧
    ∀ u, u<t → Rim x u 1 r → actual x 1=actual u 1

theorem first_time {k t : Nat} (p : 0<k) (v : Hit k t)
    (none : ∀ z, z<t → ¬Hit k z) : ∃ r x, Event k r x t := by
  obtain ⟨w,x,y,l,s⟩ := v
  obtain ⟨n,r,_,a,b,_,q⟩ := normalize p s
  have zero : n=0 := by
    apply Classical.byContradiction
    intro c
    exact none (max (x-n) (y-n)) (by omega) ⟨r,_,_,rfl,Crossing.split p q⟩
  subst n
  simp only [Nat.sub_zero] at q
  have sy : Pair k r y x :=
    ⟨shared p q.1 q.2.1,fun i a b => (q.2.1 _ a b).symm,Ne.symm q.2.2⟩
  have g {u : Nat} (e : u<t) (z : Pair k r u t) : ∃ r x, Event k r x t := by
    have := WidthBarrier.cutoff (Crossing.split p z)
    refine ⟨r,u,e,by omega,z,shared p z.1 z.2.1,?_⟩
    intro j o m
    exact Classical.byContradiction (fun d => none (max u j) (by omega)
      ⟨r,u,j,rfl,Crossing.split p ⟨z.1,m,d⟩⟩)
  rcases Nat.lt_trichotomy x y with u|u|u
  · exact g (u:=x) (by omega) (by rwa [show t=y by omega])
  · exact False.elim (q.2.2 (congrArg (fun z => actual z 1) u))
  exact g (u:=y) (by omega) (by rwa [show t=x by omega])

theorem bounded {k B : Nat} (p : 0<k) :
    (∃ t, t≤B ∧ Hit k t) ↔ ∃ t r x, t≤B ∧ Event k r x t := by
  constructor
  · rintro ⟨t,b,h⟩
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases u : ∃ z, z<t ∧ Hit k z
      · obtain ⟨z,l,v⟩ := u
        exact ih z l (by omega) v
      obtain ⟨r,x,a⟩ := first_time p h (fun z l v => u ⟨z,l,v⟩)
      exact ⟨t,r,x,b,a⟩
  rintro ⟨t,r,x,l,e⟩
  exact ⟨t,l,r,x,t,by have := e.1;omega,Crossing.split p e.2.2.1⟩
end Ruliology.CellularAutomata.Rule30Orbit.Debut

namespace Ruliology.CellularAutomata.Rule30Orbit.Transfer
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
open Bridge RungScan Rewind Spatial Probes

set_option maxHeartbeats 3800000

private theorem makeMark {x p : Nat} (s : Trio x p false true false) : Mark x p 0 := by
  refine ⟨s.1,fun i h => ?_,s.2.2⟩
  rw [show i=0 by omega];exact s.2.1

/-- The right-to-left tree can be consumed one level at a time. Only
actual visits at its leaves are used. All inter-probe gaps are free. -/
theorem force {m w d : Nat} {P : Nat → Prop}
    (tr : Tree m w d P) (l : d≤m+1) : ∃ x, P x ∧ Ladder x w d := by
  induction d generalizing m w P with
  | zero => obtain ⟨x,h⟩ := member tr;exact ⟨x,h,trivial⟩
  | succ d ih =>
    obtain ⟨p,Q,a,u,s,_,br⟩ := tr
    let U := fun x => Q x ∧ Trio x p false true false
    have hit (x : Nat) (b : U x) := makeMark b.2
    have pos (x : Nat) (b : U x) : 0<x := by
      cases x with
      | zero => have v := b.2.2.1;simp [actual,cell] at v;omega
      | succ x => omega
    have tied (x y : Nat) (b : U (x+1)) (c : U (y+1)) : Tie x y p := by
      have b₁ := Stock.black (hit _ b)
      have b₂ := Stock.black (hit _ c)
      exact ⟨b₁.trans b₂.symm,by rw [b₁,b₂];rfl⟩
    have older : ∃ t, U (t+1) ∧ Ladder t p d := by
      cases m with
      | zero =>
        obtain ⟨x,b⟩ := member (br false true false)
        have := pos x b
        refine ⟨x-1,by rw [show x-1+1=x by omega];exact b,?_⟩
        rw [show d=0 by omega];trivial
      | succ m =>
        obtain ⟨t,h,g⟩ := ih (shift (br false true false) pos tied) (by omega)
        exact ⟨t,h,wider g (by omega)⟩
    obtain ⟨t,v,f⟩ := older
    exact ⟨t+1,s _ v.1,by omega,p,0,by omega,hit _ v,f⟩

/-- An exterior admitted with conflicting interiors. The partner is
allowed to depend on the entire observed width. -/
def ambiguous (w j x : Nat) := ∃ y, Rim x y j w ∧ ¬Read x y w

theorem split {w j k : Nat} (p : 0<k)
    (tr : Tree (k+j-1) w (k+j) (ambiguous w j)) : ∃ x y, Split w k x y := by
  obtain ⟨x,⟨y,v,e⟩,g⟩ := force tr (by omega)
  exact ⟨x,y,(spatial p).mpr ⟨_,g,v,e⟩⟩

/-- A uniform bound on adaptive complete probes in the ambiguous
language, independently of the total spatial width. -/
theorem ceiling {T h w j k : Nat} (p : 0<h) (q : Regular h T) (v : 0<k)
    (tr : Tree (k+j-1) w (k+j) (ambiguous w j)) : 2+k≤T+h := by
  obtain ⟨_,_,u⟩ := split v tr
  exact Bridge.finite p q u

theorem problem1_of_trees
    (s : ∀ k, 0<k → ∃ w j, Tree (k+j-1) w (k+j) (ambiguous w j)) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,b⟩ := s (T+h) (by omega)
  have := ceiling p q (by omega) b
  omega

/-- Actual singleton obstruction combining exact scan depth with
OriginBand. Arbitrarily many consecutive high-depth visits have no
partner, throughout all widths that reach the specified edge band. -/
theorem isolated (B P H N r p : Nat) (pos : 0<p) :
    ∃ a b, 0<b ∧ ∀ j i : Nat, i<N →
      let x := r+(a+j*b)*p+i
      ∀ w, x≤w+B → H≤depth w x ∧ ∀ k y, y≤x+P → ¬Split w k x y := by
  obtain ⟨a,b,l,v⟩ := OriginBand.consecutive B 0 P H N r p pos
  refine ⟨a,b,l,fun j i z => ?_⟩
  obtain ⟨h,_,c⟩ := v j i z
  intro x w n
  refine ⟨exact_depth.mp (wider h (by unfold x at n; omega)),fun k y d f => ?_⟩
  have eq : x=y := c w y n d f.1
  exact f.2.2 (by rw [eq];intro i _;rfl)
end Ruliology.CellularAutomata.Rule30Orbit.Transfer
