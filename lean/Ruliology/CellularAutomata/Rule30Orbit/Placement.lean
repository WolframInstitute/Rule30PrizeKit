module

public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Orbit.Bands
public import Ruliology.CellularAutomata.Rule30Orbit.Discrepancy
public import Ruliology.CellularAutomata.Rule30Orbit.Eastern
public import Ruliology.CellularAutomata.Rule30Orbit.Extension
public import Ruliology.CellularAutomata.Rule30Orbit.Forecast

/-!
# Rule 30 orbit comparisons — Placement

Decode prior observations from shared eastern words. Use recurrence to
place a ladder of predictions or obtain conflicting extensions.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Rear
open Rule30Jen Rule30Prize EastCode EastScan EastScan.Mode
set_option maxHeartbeats 2400000

abbrev EqE (n t s : Nat) := Canonical.Agree actual actual t s n
def Diverge (k t s : Nat) := ∃ i, i<k ∧ center (t-(i+1)) ≠ center (s-(i+1))
def V (n : Nat) (q : Mode) (t : Nat) :=
    valid q (actual (t-1) n) (actual (t-1) (n+1))

structure Bad (n : Nat) (q : Mode) (k t s : Nat) : Prop where
  ht : k≤t
  hs : k≤s
  vt : V n q t
  vs : V n q s
  word : EqE n t s
  past : Diverge k t s

theorem pos {n q k t s} (a : Bad n q k t s) : 0<k := by
  obtain ⟨i,h,_⟩ := a.past
  omega

theorem step {t : Nat} (old : 0<t) (j : Nat) :
    actual t (j+1)=rule (actual (t-1) j) (actual (t-1) (j+1)) (actual (t-1) (j+2)) :=
  (congrArg (fun u => actual u (j+1)) (show t=t-1+1 by omega)).trans (actual_law _ _)

theorem transitionV {n t : Nat} {q : Mode} (old : 0<t) (a : V (n+2) q t) :
    V (n+1) (nextMode q (actual t (n+2))) t ∧
    (jump q (actual t (n+2))=true → actual (t-1) (n+1)=true) := by
  rw [step old (n+1)]
  exact transition a

theorem peel {n q k t s} (a : Bad (n+2) q k t s) :
    Bad (n+1) (nextMode q (actual t (n+2))) k t s := by
  have := pos a
  have e := a.word (n+1) (by omega)
  refine ⟨a.ht,a.hs,(transitionV (Nat.lt_of_lt_of_le this a.ht) a.vt).1,?_,
    fun i h => a.word i (by omega),a.past⟩
  rw [e]
  exact (transitionV (Nat.lt_of_lt_of_le this a.hs) a.vs).1

theorem turn {n k t s} (a : Bad (n+2) C k t s) (z : actual t (n+2)=false) :
    actual (t-1) (n+1)=true ∧ Bad n A (k-1) (t-1) (s-1) := by
  have ht := a.ht
  have hs := a.hs
  have pk := pos a
  have l := (transitionV (by omega : 0<t) a.vt).2 (by rw [z];rfl)
  have r := (transitionV (by omega : 0<s) a.vs).2 (by rw [←a.word (n+1) (by omega),z];rfl)
  have prev := Canonical.backward actual_law actual_law (by omega : 0<t) (by omega : 0<s)
      (m:=n+1) (fun i h => a.word i (by omega)) l r
  refine ⟨l,by omega,by omega,trivial,trivial,fun i h => prev _ (by omega),?_⟩
  obtain ⟨i,hi,f⟩ := a.past
  cases i with
  | zero => exact False.elim (f (prev 0 (by omega)))
  | succ i =>
    refine ⟨i,by omega,?_⟩
    rwa [show t-1-(i+1)=t-(i+1+1) by omega,show s-1-(i+1)=s-(i+1+1) by omega]

/-- A reset uses two sites, consumes one tick of the possible
past disagreement and needs one bit for the common old center. -/
def budget : Nat → Mode → Nat → Nat
  | 0, _, k => if k=0 then 0 else 1
  | 1, _, k => if k=0 then 0 else 2
  | n+2, q, k => if k=0 then 0 else
      (if q=C then 2*budget n A (k-1) else budget (n+1) (nextMode q false) k) +
       budget (n+1) (nextMode q true) k

def rank : Nat → Mode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | 1, _, _, t => (actual t 1).toNat
  | n+2, q, k, t =>
    if actual t (n+2) then
      (if q=C then 2*budget n A (k-1) else budget (n+1) (nextMode q false) k) +
        rank (n+1) (nextMode q true) k t
    else if q=C then 2*rank n A (k-1) (t-1)+(actual (t-1) 0).toNat
    else rank (n+1) (nextMode q false) k t

theorem small {n q k t s} (a : Bad n q k t s) : rank n q k t < budget n q k := by
  induction n using Nat.strongRecOn generalizing q k t s with
  | ind n ih =>
    have nz := (Nat.ne_of_gt (pos a))
    match n with
    | 0 => simp [rank,budget,nz]
    | 1 => cases e : actual t 1 <;> simp [rank,budget,nz,e]
    | n+2 =>
      have b := peel a
      rw [rank,budget,ite_eq_right nz]
      cases e : actual t (n+2) with
      | true =>
        rw [e] at b
        exact Nat.add_lt_add_left (ih _ (by omega) b) _
      | false =>
        rw [e] at b
        by_cases h : q=C
        · subst q
          have r := ih _ (by omega) (turn a e).2
          cases actual (t-1) 0 <;> simp only [Bool.false_eq_true,ite_true,ite_false,
            Bool.toNat_false,Bool.toNat_true] <;> omega
        have r := ih _ (by omega) b
        simp only [Bool.false_eq_true,ite_false,h]
        omega

end Ruliology.CellularAutomata.Rule30Orbit.Rear

namespace Ruliology.CellularAutomata.Rule30Orbit.Rear
open Rule30Jen Rule30Prize EastCode EastScan EastScan.Mode
set_option maxHeartbeats 3000000

private theorem part {n q k t s} (a : Bad (n+2) q k t s) :
    actual t (n+2) = true ↔
      (if q=C then 2*budget n A (k-1) else budget (n+1) (nextMode q false) k)
          ≤ rank (n+2) q k t := by
  rw [rank]
  cases e : actual t (n+2) with
  | true => simp
  | false =>
    by_cases h : q=C
    · subst q
      have r := small (turn a e).2
      cases actual (t-1) 0 <;> simp <;> omega
    have b := peel a
    rw [e] at b
    have r := small b
    simp [h,r]

theorem decode {n q k t s u v} (a : Bad n q k t s) (b : Bad n q k u v)
    (eq : rank n q k t=rank n q k u) : EqE n t u := by
  induction n using Nat.strongRecOn generalizing q k t s u v with
  | ind n ih =>
    match n with
    | 0 => intro i h;omega
    | 1 =>
      intro i h
      rw [show i=0 by omega]
      rw [rank,rank] at eq
      exact (show ∀ a b : Bool,a.toNat=b.toNat → a=b by decide) _ _ eq
    | n+2 =>
      have z : actual t (n+2)=actual u (n+2) := by
        have H : actual t (n+2)=true ↔ actual u (n+2)=true := by
          rw [part a,part b,eq]
        exact Bool.eq_iff_iff.mpr H
      intro j hj
      by_cases last : j=n+1
      · rw [last];exact z
      have p := peel a
      have r := peel b
      rw [rank,rank,←z] at eq
      rw [←z] at r
      cases e : actual t (n+2) with
      | true =>
        rw [e] at p r
        simp only [e,ite_true,Nat.add_left_cancel_iff] at eq
        exact ih _ (by omega) p r eq j (by omega)
      | false =>
        rw [e] at p r
        simp only [e,Bool.false_eq_true,ite_false] at eq
        by_cases h : q=C
        case neg =>
          rw [ite_eq_right h,ite_eq_right h] at eq
          exact ih _ (by omega) p r eq j (by omega)
        subst q
        rw [ite_eq_left rfl,ite_eq_left rfl] at eq
        obtain ⟨x,y⟩ := turn a e
        obtain ⟨w,l⟩ := turn b (z.symm.trans e)
        have both : rank n A (k-1) (t-1)=rank n A (k-1) (u-1) ∧
            actual (t-1) 0=actual (u-1) 0 := by
          have split (i j : Nat) (g h : Bool) :
              2*i+g.toNat=2*j+h.toNat → i=j ∧ g=h := by
            cases g <;> cases h <;> simp <;> omega
          exact split _ _ _ _ eq
        have prev := ih _ (by omega) y l both.1
        have core (i : Nat) (hi : i≤n+1) : actual (t-1) i=actual (u-1) i := by
          by_cases g : i=n+1
          · rw [g,x,w]
          cases i with
          | zero => exact both.2
          | succ i => exact prev i (by omega)
        rw [step (Nat.lt_of_lt_of_le (pos a) a.ht),step (Nat.lt_of_lt_of_le (pos b) b.ht),
          core j (by omega),core (j+1) (by omega)]
        by_cases g : j=n
        · rw [g,w];simp [rule]
        rw [core (j+2) (by omega)]

/-- Cost of all possible words which allow a discrepancy in
the preceding k center ticks, without any periodicity assumption. -/
theorem limit {n k L : Nat} {t s : Nat → Nat}
    (a : ∀ i, i<L → Bad n A k (t i) (s i))
    (diff : ∀ i j, i<L → j<L → EqE n (t i) (t j) → i=j) :
    L≤budget n A k := by
  apply Rule30LeftUnbounded.pigeonhole (budget n A k) L (fun i => rank n A k (t i))
    (fun i h => small (a i h))
  exact fun i j u v e => diff i j u v (decode (a i u) (a j v) e)

end Ruliology.CellularAutomata.Rule30Orbit.Rear

namespace Ruliology.CellularAutomata.Rule30Orbit.Rear
open Rule30Jen Rule30Prize EastCode EastScan EastScan.Mode Coupling WestTree
set_option maxHeartbeats 3000000

def weight : Mode → Nat
  | A => 10000
  | B => 6960
  | C => 4844
  | D => 8208

def pay (n k : Nat) := 212^n * 2048^k
theorem longer (n k : Nat) : pay (n+1) k=212*pay n k := by
  simp [pay,Nat.pow_succ,Nat.mul_comm,Nat.mul_assoc]
theorem deeper (n k : Nat) : pay n (k+1)=2048*pay n k := by
  simp [pay,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm]

theorem zero (n : Nat) (q : Mode) : budget n q 0=0 := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _+2 => rw [budget];exact ite_eq_left rfl

theorem rate (n : Nat) (q : Mode) (k : Nat) :
    10000 * budget n q k * 125^n ≤ weight q * pay n k := by
  induction n using Nat.strongRecOn generalizing q k with
  | ind n ih =>
    cases k with
    | zero => rw [zero];simp
    | succ k =>
      match n with
      | 0 =>
        have h := (Nat.pow_pos (by decide : 0<2048) (n:=k))
        cases q <;> simp [weight,pay,Nat.pow_succ,budget] <;> omega
      | 1 =>
        have h := (Nat.pow_pos (by decide : 0<2048) (n:=k))
        cases q <;> simp [weight,pay,Nat.pow_succ,budget] <;> omega
      | n+2 =>
        have l := ih n (by omega) A k
        have r := ih (n+1) (by omega) (nextMode q true) (k+1)
        have u := ih (n+1) (by omega) (nextMode q false) (k+1)
        rw [budget,ite_eq_right (by omega : ¬k+1=0),show k+1-1=k by omega]
        cases q <;> simp only [nextMode,weight,ite_true,ite_false,reduceCtorEq,
            Bool.false_eq_true,longer,deeper,Nat.pow_succ,Nat.mul_add,Nat.mul_comm,
            Nat.mul_left_comm,Nat.mul_assoc] at l r u ⊢ <;> omega

theorem history {T h t s : Nat} (hp : 0<h) (ep : Regular h T)
    (x : T+h≤t) (y : T+h≤s) (e : ¬ Same t s) : Diverge h t s := by
  apply Classical.byContradiction
  intro no
  apply e
  intro i
  let j := h-(i%h+1)
  have m := Nat.mod_lt i hp
  have el : center (t-(j+1))=center (s-(j+1)) := by
    exact Classical.byContradiction (fun u => no ⟨j,by unfold j;omega,u⟩)
  have lift (a : Nat) (l : T+h≤a) : center (a+i) = center (a-(j+1)) := by
    have eq : (a+i)%h=(a-(j+1))%h := by
      calc
        _ = (a+i%h)%h := by rw [Nat.add_mod a i,Nat.add_mod a (i%h),Nat.mod_mod]
        _ = (a-(j+1)+h)%h := by rw [show a-(j+1)+h=a+i%h by unfold j;omega]
        _ = _ := Nat.add_mod_right _ _
    exact aligned ep (by omega : T≤a+i) (by unfold j;omega : T≤a-(j+1)) eq rfl 0
  exact (lift _ x).trans (el.trans (lift _ y).symm)

/-- Each pair represents one distinct eastern word. The pair need only
have two different center futures. No condition on the lag. -/
theorem scarcity {T h n L : Nat} {t s : Nat → Nat} (hp : 0<h) (ep : Regular h T)
    (a : ∀ i, i<L → T+h≤t i ∧ T+h≤s i ∧ EqE n (t i) (s i) ∧ ¬Same (t i) (s i))
    (diff : ∀ i j, i<L → j<L → EqE n (t i) (t j) → i=j) :
    L≤budget n A h ∧ L*125^n ≤ 212^n*2048^h := by
  have l : L≤budget n A h := by
    apply limit (t:=t) (s:=s) _ diff
    intro i g
    obtain ⟨x,y,w,e⟩ := a i g
    exact ⟨by omega,by omega,trivial,trivial,w,history hp ep x y e⟩
  refine ⟨l,?_⟩
  have b := rate n A h
  simp only [weight,pay] at b
  rw [Nat.mul_assoc] at b
  have z := Nat.mul_le_mul_right (125^n) l
  omega

/-- An arbitrary number of past ticks k must be allowed, but a separate
finite size n and a finite set of visits for each k suffice. -/
theorem problem1_of_ambiguity
    (w : ∀ k, ∃ (n L : Nat) (t s : Nat → Nat), budget n A k<L ∧
       (∀ i, i<L → k≤t i ∧ k≤s i ∧ EqE n (t i) (s i) ∧ center (t i)≠center (s i)) ∧
       (∀ i j, i<L → j<L → EqE n (t i) (t j) → i=j)) : Problem1 := by
  rintro ⟨T,h,p,e⟩
  obtain ⟨n,L,t,s,u,a,b⟩ := w (T+h)
  have l : L≤budget n A (T+h) := by
    apply limit (t:=t) (s:=s) _ b
    intro i g
    obtain ⟨x,y,f,d⟩ := a i g
    obtain ⟨j,v,z⟩ := history p e x y (fun q => d (q 0))
    exact ⟨x,y,trivial,trivial,f,j,by omega,z⟩
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Rear

namespace Ruliology.CellularAutomata.Rule30Orbit.Placement
open Rule30Jen Rule30Prize Rule30Diagonals Rule30AgeEightInverse Rule30TwoSidedInverse
open Rule30Realization (seed evol evol_seed)
open EastCode Stock Coupling
set_option maxHeartbeats 2500000

/-- All sufficiently old singleton rows contain one of two short
synchronizers at their left edge, with the initial zero at offset 2 or 3. -/
theorem seed_mark {t : Nat} (ht : 8≤t) :
    ∃ i m : Nat, 1≤i ∧ i+3*m+3≤7 ∧
      cell t (-(t:Int)+i+1)=false ∧
      (∀ j : Nat, j<3*m+1 → cell t (-(t:Int)+i+2+j)=true) ∧
      cell t (-(t:Int)+i+3*m+3)=false := by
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
  rcases good with h|h
  · refine ⟨2,0,by decide,by decide,?_,?_,?_⟩
    · rw [show -(t:Int)+↑(2:Nat)+1= -↑t+↑(3:Nat) by omega,bits 3 (by decide),h];decide
    · intro j a
      rw [show -(t:Int)+↑(2:Nat)+2+j= -↑t+↑(4:Nat) by omega,bits 4 (by decide),h];decide
    · rw [show -(t:Int)+↑(2:Nat)+3*↑(0:Nat)+3= -↑t+↑(5:Nat) by omega,bits 5 (by decide),h];decide
  · refine ⟨1,1,by decide,by decide,?_,?_,?_⟩
    · rw [show -(t:Int)+↑(1:Nat)+1= -↑t+↑(2:Nat) by omega,bits 2 (by decide),h];decide
    · intro j a
      rw [show -(t:Int)+↑(1:Nat)+2+j= -↑t+↑(3+j:Nat) by omega,bits (3+j) (by omega),h]
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with g|g|g|g <;> rw [g] <;> decide
    · rw [show -(t:Int)+↑(1:Nat)+3*↑(1:Nat)+3= -↑t+↑(7:Nat) by omega,bits 7 (by decide),h];decide

/-- Translate a finite singleton cone to the right edge of a later row. -/
theorem copy {q t : Nat} (l : q%2^(2*t)=t%2^(2*t)) (j : Nat) (b : j≤2*t) :
    cell q ((q:Int)-2*t+j)=cell t (-(t:Int)+j) := by
  let d := 2*t-j
  have e : q%2^d=t%2^d := by
    have z := Nat.pow_dvd_pow 2 (by unfold d;omega : d≤2*t)
    rw [←Nat.mod_mod_of_dvd q z,←Nat.mod_mod_of_dvd t z,l]
  have h : R d q=R d t :=
    Residues.same (T:=0) (P:=2^d) (fun u _ => R_periodic d u) ⟨by omega,by omega,e⟩
  unfold R at h
  rw [show (q:Int)-d=q-2*(t:Int)+j by unfold d;omega,
      show (t:Int)-d= -(t:Int)+j by unfold d;omega] at h
  exact h

/-- At any specified inward margin, put the same reset on an entire
subprogression. C is its distance measured from the moving edge. -/
theorem place (B r p : Nat) (hp : 0<p) :
    ∃ a b C m : Nat, 0<b ∧ ∀ j : Nat,
      let q := r+(a+j*b)*p
      0<q ∧ C≤q ∧ q-C+3*m+3+B≤q ∧ Mark q (q-C) m := by
  let u := B+8
  let t := r+u*p
  have low : B+8≤t := by
    have := Nat.le_mul_of_pos_right u hp
    unfold t u at *
    omega
  obtain ⟨i,m,lo,hi,x,y,z⟩ := seed_mark (t:=t) (by omega)
  let b := 2^(2*t)
  have v : 0<b := Nat.two_pow_pos _
  refine ⟨u+(t+1)*b,b,2*t-i,m,v,?_⟩
  intro j q
  have eq : q=t+b*((t+1+j)*p) := by
    unfold q t
    rw [Nat.mul_left_comm b,←Nat.mul_assoc _ b p,Nat.add_mul _ j b,
        Nat.add_mul _ (j*b) p,Nat.add_mul u,Nat.add_mul _ (j*b) p]
    omega
  have far : 2*t≤q := by
    have q1 := Nat.le_mul_of_pos_right (t+1+j) hp
    have q2 := Nat.le_mul_of_pos_left ((t+1+j)*p) v
    omega
  have c := copy (q:=q) (t:=t) (by rw [eq];exact Nat.add_mul_mod_self_left _ _ _)
  have same (w : Nat) (hw : i+w≤7) :
      actual q (q-(2*t-i)+w)=cell t (-(t:Int)+i+w) := by
    unfold actual
    rw [show (↑(q-(2*t-i)+w:Nat):Int)=q-2*(t:Int)+↑(i+w:Nat) by omega,
      c (i+w) (by omega)]
    congr 1
    omega
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · exact (same 1 (by omega)).trans x
  · intro j a
    rw [Nat.add_assoc _ 2 j,same (2+j) (by omega),show -(t:Int)+i+↑(2+j:Nat)= -↑t+i+2+j by omega]
    exact y _ a
  · rw [Nat.add_assoc _ (3*m) 3,same (3*m+3) (by omega),
       show -(t:Int)+i+↑(3*m+3:Nat)= -↑t+i+3*m+3 by omega]
    exact z

end Ruliology.CellularAutomata.Rule30Orbit.Placement

namespace Ruliology.CellularAutomata.Rule30Orbit.Placement
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree Basin Erase Black
set_option maxHeartbeats 3000000

theorem wider {x r s n : Nat} (a : Ladder x r n) (l : r≤s) : Ladder x s n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨b,k,m,d,f,h⟩ := a
    exact ⟨b,k,m,by omega,f,h⟩

/-- Each rung is placed on a refinement of the same progression of
terminal ages. The next marker is strictly west of the one just placed. -/
theorem stack (n B r p : Nat) (hp : 0<p) :
    ∃ a b : Nat, 0<b ∧ ∀ j : Nat, let q := r+(a+j*b)*p
      B≤q ∧ Ladder q (q-B) n := by
  induction n generalizing B r p with
  | zero =>
    refine ⟨B,1,by decide,fun j => ?_⟩
    have := Nat.le_mul_of_pos_right (B+j*1) hp
    exact ⟨by omega,trivial⟩
  | succ n ih =>
    obtain ⟨a,b,C,m,z,u⟩ := place B r p hp
    obtain ⟨v,w,l,h⟩ := ih C (r+a*p-1) (b*p) (Nat.mul_pos z hp)
    refine ⟨a+v*b,w*b,Nat.mul_pos l z,fun j => ?_⟩
    rw [show a+v*b+j*(w*b)=a+(v+j*w)*b by rw [Nat.add_mul,Nat.mul_assoc j w,Nat.add_assoc]]
    let q := r+(a+(v+j*w)*b)*p
    obtain ⟨pos,big,fits,here⟩ := u (v+j*w)
    have nonzero : 0<r+a*p := by simpa using (u 0).1
    have shift : r+a*p-1+(v+j*w)*(b*p)=q-1 := by
      unfold q
      rw [Nat.add_mul a,Nat.mul_assoc (v+j*w)]
      omega
    have down := (h j).2
    rw [shift] at down
    change B≤q ∧ Ladder q (q-B) (n+1)
    change q-C+3*m+3+B≤q at fits
    exact ⟨by omega,pos,q-C,m,by omega,here,wider down (by omega)⟩

/-- There are no phantom early competitors. The zero eastern row at age
zero has no marker, so a matching word always has enough ancestry. -/
theorem old {x y r n : Nat} (a : Ladder x r n) (v : Read x y r) : n≤y := by
  induction n generalizing x y r with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,k,m,w,h,l⟩ := a
    cases x with
    | zero => omega
    | succ x =>
      cases y with
      | zero =>
        have b : actual 0 (k+2)=true :=
          (v (k+1) (by omega)).symm.trans (h.2.1 0 (by omega))
        simp [actual,cell] at b
        omega
      | succ y =>
        have e := (Stock.back h w v).2
        exact Nat.succ_le_succ (ih (x:=x) (y:=y) l (fun j f => e _ f))

/-- If the center has a period, a suitable strictly eastern word alone
determines all future centers, on every visit, even near age zero. -/
theorem read_future {x y r T h : Nat} (p : 0<h) (e : Regular h T)
    (a : Ladder x r (T+h)) (v : Read x y r) : Same x y := by
  have ly := old a v
  obtain ⟨lx,c⟩ := Stock.history ly a v
  apply Classical.byContradiction
  intro g
  obtain ⟨i,b,d⟩ := Rear.history p e lx ly g
  have f := c (T+h-(i+1)) (by omega)
  rw [show x-(T+h)+(T+h-(i+1))=x-(i+1) by omega,
      show y-(T+h)+(T+h-(i+1))=y-(i+1) by omega] at f
  exact d f

/-- Both backward recoverability and forward protection on one common
subprogression, with every parameter chosen before the starts. -/
theorem coupled (n B K r p : Nat) (hp : 0<p) :
    ∃ a b : Nat, 0<b ∧ ∀ j : Nat, let q := r+(a+j*b)*p
      Ladder q (q-B) n ∧ Exact B K q := by
  obtain ⟨a,b,v,u⟩ := stack n B r p hp
  obtain ⟨m,l,d,z⟩ := exact_progression B K (r+a*p) (b*p) (Nat.mul_pos v hp)
  refine ⟨a+m*b,l*b,Nat.mul_pos d v,fun j => ?_⟩
  rw [show a+m*b+j*(l*b)=a+(m+j*l)*b by rw [Nat.add_mul,Nat.mul_assoc j l,Nat.add_assoc]]
  refine ⟨(u _).2,?_⟩
  rw [Nat.add_mul a,Nat.mul_assoc (m+j*l),←Nat.add_assoc]
  exact z _

def Certificate (n B K q : Nat) := Ladder q (q-B) n ∧ Exact B K q

/-- No phase alignment, upper age limit or onset condition on y.
One fixed eastern cylinder determines the west of every visiting row. -/
theorem predict_all {T h B K q y : Nat} (p : 0<h) (e : Regular h T)
    (a : Certificate (T+h) B K q) (s : Read q y (q-B)) :
    Same q y ∧ (∀ j, j≤q+K → orbit q j=orbit y j) ∧ (y=q ∨ q+K<y) := by
  have same := read_future p e a.1 s
  have east (i : Int) (l : 1≤i) (u : i≤(q:Int)-B) : cell y i=cell q i := by
    have f := s (i.toNat-1) (by omega)
    unfold actual at f
    rw [show (↑(i.toNat-1+1:Nat):Int)=i by omega] at f
    exact f.symm
  have g := (a.2.2 (cell y) east (q+K) (by omega)).mp
    (fun t _ => by rw [later];exact (same t).symm)
  refine ⟨same,fun j b => (g (-(j:Int)) (by omega) (by omega)).symm,?_⟩
  by_cases d : y=q
  · exact Or.inl d
  apply Or.inr
  apply Nat.lt_of_not_ge
  intro b
  obtain ⟨i,l,u,z⟩ := novelty a.2 d b (fun t _ => (same t).symm)
  exact z (east i l u)

end Ruliology.CellularAutomata.Rule30Orbit.Placement

namespace Ruliology.CellularAutomata.Rule30Orbit.Placement
open Rule30Jen Rule30Prize EastCode Stock Coupling WestTree Basin Erase Black
set_option maxHeartbeats 2500000

/-- The second visit y need not be earlier, recur, have its own
certificate, or have any prescribed residue. The split may be at 0. -/
def Rival (B K q : Nat) :=
  ∃ y, Read q y (q-B) ∧ ∃ i, i≤q+K ∧ orbit q i≠orbit y i

def Clear (B K q : Nat) :=
  ∀ y, Read q y (q-B) → Same q y ∧
    (∀ j, j≤q+K → orbit q j=orbit y j) ∧ (y=q ∨ q+K<y)

/-- On a common progression of inputs, an arbitrary finite list
of increasing affine ages admits the simultaneous construction. -/
theorem parallel (n B K N : Nat) (r p : Nat → Nat) (pos : ∀ i, 0<p i) :
    ∃ a b : Nat, 0<b ∧ ∀ j i : Nat, i<N →
      Certificate n B K (r i+(a+j*b)*p i) := by
  induction N with
  | zero => exact ⟨0,1,by decide,fun _ _ h => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨a,b,v,h⟩ := ih
    obtain ⟨u,t,w,g⟩ := coupled n B K (r N+a*p N) (b*p N)
      (Nat.mul_pos v (pos N))
    refine ⟨a+u*b,t*b,Nat.mul_pos w v,?_⟩
    intro j i l
    rw [show a+u*b+j*(t*b)=a+(u+j*t)*b by
      rw [Nat.add_mul, Nat.mul_assoc j t, Nat.add_assoc]]
    by_cases eq : i=N
    · subst i
      rw [Nat.add_mul, Nat.mul_assoc (u+j*t), ← Nat.add_assoc]
      exact g j
    exact h (u+j*t) i (by omega)

/-- The cleared blocks have bounded gaps. The gap bound can depend
on the requested block length and on the hypothetical period. -/
theorem blocks {h T : Nat} (p : 0<h) (q : Regular h T)
    (B K L r P : Nat) (v : 0<P) :
    ∃ a b : Nat, 0<b ∧ ∀ j i : Nat, i<L → Clear B K (r+(a+j*b)*P+i) := by
  obtain ⟨a,b,s,x⟩ := parallel (T+h) B K L (fun i => r+i) (fun _ => P) (fun _ => v)
  refine ⟨a,b,s,fun j i l => ?_⟩
  have f := x j i l
  rw [show r+(a+j*b)*P+i = r+i+(a+j*b)*P by omega]
  exact fun _ u => predict_all p q f u

/-- A spatial test only. A bounded gap to a rival at every position
in arbitrarily long intervals would suffice. -/
def Frequent (B K L : Nat) := ∀ N, ∃ A, ∀ j, j<N → ∃ i, i<L ∧ Rival B K (A+j+i)

theorem problem1_of_rivals {B K L : Nat} (f : Frequent B K L) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨a,b,v,z⟩ := blocks p q B K L 0 1 (by decide)
  obtain ⟨A,c⟩ := f (a+b+1)
  let j := A/b+1
  have q1 := Nat.mod_add_div A b
  have q2 := Nat.mod_lt A v
  rw [Nat.mul_comm b] at q1
  have eq : j*b=A/b*b+b := Nat.succ_mul _ _
  obtain ⟨i,l,y,e,d,m,u⟩ := c (a+j*b-A) (by omega)
  rw [show A+(a+j*b-A)+i=0+(a+j*b)*1+i by omega] at e m u
  exact u ((z j i l y e).2.1 d m)

/-- Alternatively, any progression for which every further progression
contains a rival suffices. Only one real pair per refinement is needed. -/
theorem problem1_of_dense {B K r P : Nat} (p : 0<P)
    (f : ∀ a b, 0<b → ∃ j, Rival B K (r+(a+j*b)*P)) : Problem1 := by
  rintro ⟨T,h,hp,q⟩
  obtain ⟨a,b,v,z⟩ := blocks hp q B K 1 r P p
  obtain ⟨j,y,e,d,m,u⟩ := f a b v
  exact u ((z j 0 (by decide) y e).2.1 d m)

end Ruliology.CellularAutomata.Rule30Orbit.Placement
