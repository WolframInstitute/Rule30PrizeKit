module

public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry
public import Ruliology.CellularAutomata.Rule30Orbit.Resets

/-!
# Rule 30 orbit comparisons — Forcing

Test the strength of sampling criteria by constructing sparse and dense
binary sequences. Compare regularity, repetition and the restrictions
specific to the singleton orbit.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Decoy
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Balance
set_option maxHeartbeats 1800000

/-- Prefix repetitions in isolation. The depth d still comes from
the genuine single-seed evolution. The test word w need not. -/
def Pass (w : Nat → Bool) :=
    ∀ h d t, 0<h → 5 ∣ h → Gap h d → 2≤t → t≤d → w (t+h)=w t

noncomputable def exponent (n : Nat) :=
    Classical.choose (oddpart (n+1) (by omega))

noncomputable def word (t : Nat) :=
    decide (exponent (t/5)%2=1)

private theorem cannot {u v a b : Nat} (h : u<v) :
    (2*a+1)*2^u ≠ (2*b+1)*2^v := by
  intro bad
  obtain ⟨x,e⟩ := Nat.pow_dvd_pow 2 (show u+1≤v by omega)
  rw [e,Nat.pow_succ,show (2*b+1)*(2^u*2*x)=((2*b+1)*x*2)*2^u by ac_rfl] at bad
  have z := Nat.mul_right_cancel (Nat.pow_pos (by decide : 0<2)) bad
  omega

theorem extract {r a u : Nat} (e : r+1=(2*a+1)*2^u) : exponent r = u := by
  have g : ∃ b, r+1=(2*b+1)*2^(exponent r) :=
    Classical.choose_spec (oddpart (r+1) (by omega))
  obtain ⟨b,g⟩ := g
  rcases Nat.lt_trichotomy (exponent r) u with h|h|h
  · exact False.elim (cannot h (g.symm.trans e))
  · exact h
  · exact False.elim (cannot h (e.symm.trans g))

theorem keep {r n : Nat} (s : r+1<2^n) (w : Nat) :
    exponent (r+w*2^n)=exponent r := by
  obtain ⟨v,b,g⟩ := oddpart (r+1) (by omega)
  have u : v<n := by
    apply Nat.lt_of_not_ge
    intro z
    have dv : 2^n ∣ r+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 z) (by
      rw [g];exact Nat.dvd_mul_left _ _)
    have := Nat.le_of_dvd (by omega : 0<r+1) dv
    omega
  obtain ⟨x,e⟩ := Nat.pow_dvd_pow 2 (show v+1≤n by omega)
  rw [extract g]
  apply extract (a:=b+w*x)
  rw [show r+w*2^n+1=r+1+w*2^n by omega,g,e,Nat.pow_succ,
      show 2*(b+w*x)+1=(2*b+1)+2*(w*x) by omega,Nat.add_mul (2*b+1)]
  ac_rfl

/-- Only multiples of five are needed, so the obstruction also
covers every multiple of an arbitrary factorial from 5! onward. -/
theorem pass : Pass word := by
  rintro h d t pos ⟨p,rfl⟩ g late lim
  obtain ⟨n,k,w⟩ := oddpart p (by omega)
  have b : 0<2^n := Nat.pow_pos (by decide)
  obtain ⟨D,_,u,f,mov,_⟩ := transfer (n:=n) b (Nat.dvd_refl _)
  have z : Gap (5*p) D := by
    rw [w,←Nat.mul_assoc,show 5*(2*k+1)=2*(5*k+2)+1 by omega]
    refine ⟨f.1,?_,fun j a c => ?_⟩
    · have aa := toggle b f (5*k+2) 0
      rwa [Nat.zero_add,R_init f.1] at aa
    · have mm := (mov j c).mul (2*(5*k+2)+1) 0
      rw [Nat.zero_add] at mm
      rw [mm]
      exact R_init a
  have e := Clocks.unique g z
  unfold word
  rw [Nat.add_mul_div_left _ _ (by decide : 0<5),w,keep (by omega : t/5+1<2^n)]

theorem not_ep : ¬ EventuallyPeriodic word := by
  rintro ⟨T,P,h,per⟩
  obtain ⟨v,k,e⟩ := oddpart P h
  let n := v+1+2*T
  let t := 5*(2^n-1)
  have low : n<2^n := Nat.lt_pow_self (by decide)
  have big : T≤t := by unfold t n at *;omega
  have u := periodic_mul per 5 t big
  have a : t/5+1=(2*0+1)*2^n := by
    unfold t
    rw [Nat.mul_div_cancel_left _ (by decide)]
    omega
  have f : (t+5*P)/5+1=(2*(k+2^(2*T))+1)*2^v := by
    rw [Nat.add_mul_div_left _ _ (by decide),show t/5+P+1=t/5+1+P by omega,a,e]
    unfold n
    rw [Nat.pow_add,Nat.pow_succ,show 2*(k+2^(2*T))+1=2*2^(2*T)+(2*k+1) by omega,
      Nat.add_mul (2*2^(2*T)),show 2*0+1=1 by decide,Nat.one_mul]
    ac_rfl
  unfold word at u
  rw [extract a,extract f] at u
  unfold n at u
  simp only [decide_eq_decide] at u
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Decoy

namespace Ruliology.CellularAutomata.Rule30Orbit.Forcing
open Rule30Jen Rule30Prize Rule30Diagonals Clocks Balance
set_option maxHeartbeats 2000000

def read (w : Nat → Bool) (h d u i : Nat) : Int :=
  sign (R d (u+i*h)) (w (u+i*h))

/-- An AP agrees with its first reading from some index onward. -/
def Stable (w : Nat → Bool) (h t : Nat) :=
  ∃ K, ∀ i, K≤i → w (t+i*h)=w t

/-- A fixed lag, start and orientation suffice for arbitrarily large
absolute discrepancy, even restricting to even-length prefixes. -/
def Diverges (w : Nat → Bool) (h d u : Nat) :=
  ∃ positive : Bool, ∀ B : Nat, ∃ n,
    (B:Int) ≤ (if positive then tally (read w h d u) 0 (2*n)
              else -tally (read w h d u) 0 (2*n))

def Pressure (w : Nat → Bool) :=
  ∀ M, ∃ h d u, 0<h ∧ 2^M ∣ h ∧ Gap h d ∧ d≤u ∧ Diverges w h d u

def Echoes (w : Nat → Bool) (P T : Nat) :=
  ∀ h d t, 0<h → P ∣ h → Gap h d → T≤t → t≤d → w (t+h)=w t

def Ladder (w : Nat → Bool) (P T : Nat) :=
  ∀ t, T≤t → ∃ k, Stable w (P*2^k) t

private theorem rise {s : Nat → Int} (weak : ∀ i, s i≤s (i+1))
    (strict : ∀ n, ∃ i, n≤i ∧ s i<s (i+1)) (z : 0≤s 0) :
    ∀ B : Nat, ∃ n, (B:Int)≤s n := by
  have mono (i j : Nat) (p : i≤j) : s i≤s j := by
    induction j with
    | zero => rw [show i=0 by omega];omega
    | succ j ih =>
      by_cases l : i≤j
      · exact Int.le_trans (ih l) (weak j)
      rw [show i=j+1 by omega];omega
  intro B
  induction B with
  | zero => exact ⟨0,z⟩
  | succ B ih =>
    obtain ⟨n,b⟩ := ih
    obtain ⟨j,l,x⟩ := strict n
    have := mono n j l
    exact ⟨j+1,by omega⟩

private theorem paired {w : Nat → Bool} {h d u : Nat}
    (p : 0<h) (g : Gap h d)
    (e : ∀ i, w (u+2*i*h)=w u)
    (z : ∀ n, ∃ i, n≤i ∧ w (u+(2*i+1)*h)≠w u) :
    Diverges w h d u := by
  have flip (i : Nat) : R d (u+(2*i+1)*h)= !R d u := toggle p g i u
  have same (i : Nat) : R d (u+2*i*h)=R d u := by
    have f := toggle p g 0 (u+2*i*h)
    rw [show 2*0+1=1 by decide,Nat.one_mul,show u+2*i*h+h=u+(2*i+1)*h by rw [Nat.succ_mul (2*i)];omega,
      flip] at f
    cases r : R d (u+2*i*h) <;> cases q : R d u <;> simp_all
  let b := R d u == w u
  let s := fun n => if b then tally (read w h d u) 0 (2*n) else -tally (read w h d u) 0 (2*n)
  have step (i : Nat) : s (i+1) = s i + (if w (u+(2*i+1)*h)=w u then 0 else 2) := by
    have k : read w h d u (2*i) = sign (R d u) (w u) := by unfold read;rw [same,e]
    have j : read w h d u (2*i+1) = sign (!R d u) (w (u+(2*i+1)*h)) := by unfold read;rw [flip]
    unfold s b
    rw [show 2*(i+1)=2*i+1+1 by omega,tally,tally,Nat.zero_add,Nat.zero_add,k,j]
    cases R d u <;> cases w u <;> cases w (u+(2*i+1)*h) <;> simp [sign] <;> omega
  refine ⟨b,rise (s:=s) (fun i => ?_) (fun n => ?_) (by simp [s,tally])⟩
  · rw [step];split <;> omega
  · obtain ⟨i,l,r⟩ := z n
    exact ⟨i,l,by rw [step,ite_eq_right r];omega⟩

/-- Descend one rung. A constant even subsequence leaves all odd
defects with exactly the same orientation. -/
theorem descend {w : Nat → Bool} {h d t : Nat}
    (p : 0<h) (g : Gap h d) (e : Stable w (h*2) t) :
    Stable w h t ∨ ∃ u, d≤u ∧ Diverges w h d u := by
  by_cases a : Stable w h t
  · exact .inl a
  obtain ⟨K,b⟩ := e
  let j := K+d
  let u := t+2*j*h
  have high : d≤u := by
    have q := Nat.mul_le_mul_left (2*j) p
    rw [Nat.mul_one] at q
    unfold u j at *
    omega
  have eq (i : Nat) : w (u+2*i*h)=w t := by
    rw [show u+2*i*h=t+(j+i)*(h*2) by
      unfold u;rw [Nat.add_mul,←Nat.add_assoc,show j*(h*2)=2*j*h by ac_rfl,
        show i*(h*2)=2*i*h by ac_rfl]]
    exact b _ (by unfold j;omega)
  have base : w u=w t := by simpa using eq 0
  refine .inr ⟨u,high,paired p g (fun i => (eq i).trans base.symm) ?_⟩
  intro n
  apply Classical.byContradiction
  intro no
  apply a
  refine ⟨2*j+2*n,fun k l => ?_⟩
  let i := (k-2*j)/2
  by_cases f : k=2*j+2*i
  · rw [f,Nat.add_mul,←Nat.add_assoc]
    exact eq i
  have o : k=2*j+(2*i+1) := by unfold i at *;omega
  have b' : w (u+(2*i+1)*h)=w u := by
    apply Classical.byContradiction
    exact fun neq => no ⟨i,by unfold i;omega,neq⟩
  rw [o,Nat.add_mul,←Nat.add_assoc]
  exact b'.trans base

end Ruliology.CellularAutomata.Rule30Orbit.Forcing

namespace Ruliology.CellularAutomata.Rule30Orbit.Forcing
open Rule30Jen Rule30Prize Rule30Diagonals Clocks Balance
set_option maxHeartbeats 2000000

theorem eventually {w : Nat → Bool} {T P : Nat} (_p : 0<P)
    (per : ∀ t, T≤t → w (t+P)=w t) : Echoes w P T := by
  intro h d t _ v _ a _
  obtain ⟨k,b⟩ := v
  rw [b,Nat.mul_comm]
  exact periodic_mul per _ _ a

theorem ladders {w : Nat → Bool} {T P : Nat} (p : 0<P)
    (e : Echoes w P T) : Ladder w P T := by
  intro t a
  refine ⟨t,1,fun i b => ?_⟩
  have f := Nat.mul_pos b (Nat.mul_pos p (Nat.pow_pos (by decide : 0<2) (n:=t)))
  have g : 2^t ∣ i*(P*2^t) := by rw [←Nat.mul_assoc];exact Nat.dvd_mul_left _ _
  obtain ⟨d,l,_,v,_⟩ := transfer f g
  exact e _ _ t f (by rw [Nat.mul_comm i, Nat.mul_assoc];exact Nat.dvd_mul_right _ _) v a (by omega)

/-- Each high scale contains some fixed dyadic multiple of the
chosen odd-or-even base period with unbounded prefix imbalance. -/
theorem force {w : Nat → Bool} {T P : Nat} (p : 0<P)
    (c : Ladder w P T) (ne : ¬EventuallyPeriodic w) (M : Nat) :
    ∃ k d u, M≤k ∧ Gap (P*2^k) d ∧ d≤u ∧ Diverges w (P*2^k) d u := by
  apply Classical.byContradiction
  intro none
  have pos (k : Nat) := Nat.mul_pos p (Nat.pow_pos (by decide : 0<2) (n:=k))
  have s (t : Nat) (b : T≤t) : Stable w (P*2^M) t := by
    obtain ⟨k,e⟩ := c t b
    suffices f : ∀ j, Stable w (P*2^(M+j)) t → Stable w (P*2^M) t by
      apply f k
      obtain ⟨K,u⟩ := e
      refine ⟨K,fun i l => ?_⟩
      rw [show i*(P*2^(M+k))=(i*2^M)*(P*2^k) by rw [Nat.pow_add];ac_rfl]
      exact u _ (Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    intro j
    induction j with
    | zero => exact id
    | succ j ih =>
      intro q
      obtain ⟨d,_,_,g,_⟩ := transfer (n:=0) (pos (M+j)) (by simp)
      rw [←Nat.add_assoc,Nat.pow_succ,←Nat.mul_assoc] at q
      rcases descend (pos _) g q with locked|⟨u,l,r⟩
      · exact ih locked
      · exact False.elim (none ⟨M+j,d,u,by omega,g,l,r⟩)
  apply ne
  let h := P*2^M
  refine ⟨T,h,pos _,fun t a => ?_⟩
  obtain ⟨i,x⟩ := s t a
  obtain ⟨j,y⟩ := s (t+h) (by omega)
  have eq := x (i+j+1) (by omega)
  rw [Nat.succ_mul,show t+((i+j)*(P*2^M)+P*2^M)=t+h+(i+j)*(P*2^M) by unfold h;omega,
    y _ (by omega)] at eq
  exact eq

theorem pressure {w : Nat → Bool} {T P : Nat} (p : 0<P)
    (c : Ladder w P T) (ne : ¬EventuallyPeriodic w) : Pressure w := by
  intro M
  obtain ⟨k,d,u,l,g,x,b⟩ := force p c ne M
  exact ⟨_,d,u,Nat.mul_pos p (Nat.pow_pos (by decide)),
    Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Nat.dvd_mul_left _ _),g,x,b⟩

theorem singleton (b : Pressure center) : Problem1 := by
  apply problem1_of_bias
  intro M
  obtain ⟨h,d,u,p,v,g,l,y,k⟩ := b M
  obtain ⟨n,e⟩ := k (M+1)
  refine ⟨h,d,u,0,2*n,p,v,g,l,?_⟩
  change (↑(M+1:Nat):Int)≤if y then tally (observe h d u) 0 (2*n)
      else -tally (observe h d u) 0 (2*n) at e
  split at e <;> omega

theorem equivalence : Problem1 ↔
    (¬∃ P T : Nat, 0<P ∧ Echoes center P T) ∨ Pressure center := by
  constructor
  · intro n
    by_cases a : ∃ P T : Nat, 0<P ∧ Echoes center P T
    · obtain ⟨P,T,p,e⟩ := a
      exact .inr (pressure p (ladders p e) n)
    · exact .inl a
  · rintro (a|b)
    · rintro ⟨T,P,p,e⟩
      exact a ⟨P,T,p,eventually p e⟩
    · exact singleton b

end Ruliology.CellularAutomata.Rule30Orbit.Forcing

namespace Ruliology.CellularAutomata.Rule30Orbit.Sparse
open Rule30Jen Rule30Diagonals Clocks Balance
set_option maxHeartbeats 2500000

/-- The index is added after factorialization to preserve its phase. -/
def slot : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + Factor.fac (2*slot n+2)

theorem grows (n : Nat) : 2*slot n+n+2 < slot (n+1) := by
  have q := Nat.le_of_dvd (Factor.positive (2*slot n+2))
    (Factor.divisible (p:=2*slot n+2) (by omega) (Nat.le_refl _))
  rw [slot]
  omega

theorem mono {i j : Nat} (h : i≤j) : slot i≤slot j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases c : i=j+1
    · rw [c];exact Nat.le_refl _
    · have := ih (by omega)
      have := grows j
      omega

theorem strict {i j : Nat} (h : i<j) : slot i<slot j :=
  Nat.lt_of_lt_of_le (by have := grows i;omega) (mono (show i+1≤j from h))

noncomputable def mark (u : Nat) : Bool := by
  classical
  exact decide (∃ i, slot i=u)

theorem marked (u : Nat) : mark u=true ↔ ∃ i, slot i=u := by
  classical
  simp [mark]

theorem aperiodic : ¬EventuallyPeriodic mark := by
  rintro ⟨T,P,p,per⟩
  let i := T+P+1
  have g : T≤slot i := by unfold i;have := grows (T+P);omega
  have l : slot i+P < slot (i+1) := by have := grows i;unfold i at *;omega
  obtain ⟨j,e⟩ := (marked (slot i+P)).mp ((per _ g).trans ((marked _).mpr ⟨i,rfl⟩))
  by_cases b : j≤i
  · have := mono b;omega
  · have := mono (show i+1≤j by omega);omega

def Good (h j : Nat) := ∃ b, slot j=j+b*(2*h)

theorem ready {i j h : Nat} (p : 0<h) (l : h≤slot i) (u : i<j) : Good h j := by
  cases j with
  | zero => omega
  | succ j =>
    have b := mono (show i≤j by omega)
    obtain ⟨m,r⟩ := Factor.divisible (p:=2*h) (n:=2*slot j+2) (by omega) (by omega)
    exact ⟨m,by rw [slot,r,Nat.mul_comm m]⟩

private theorem phase {h j : Nat} (e : Good h j) : slot j%h=j%h := by
  obtain ⟨m,k⟩ := e
  rw [k,←Nat.mul_assoc,Nat.add_mul_mod_self_right]

private theorem rank {h i j : Nat} (_p : 0<h) (l : i<j) (eq : i%h=j%h) : i+h≤j := by
  have a := Nat.mod_add_div i h
  have b := Nat.mod_add_div j h
  have z := Nat.lt_of_mul_lt_mul_left (show h*(i/h)<h*(j/h) by omega)
  have u := Nat.mul_le_mul_left h (show i/h+1≤j/h by omega)
  rw [Nat.mul_succ] at u
  omega

private theorem odd_step {h i : Nat} (p : 0<h) (hi : h≤slot i)
    (g : Good h i) : ∃ b, slot (i+h)=slot i+(2*b+1)*h := by
  obtain ⟨c,x⟩ := g
  obtain ⟨d,y⟩ := ready p hi (show i<i+h by omega)
  have l := strict (show i<i+h by omega)
  have e : c≤d := by
    by_cases t : c≤d
    · exact t
    have b := Nat.mul_le_mul_right (2*h) (show d+1≤c by omega)
    rw [Nat.succ_mul] at b
    omega
  refine ⟨d-c,?_⟩
  rw [x,y,Nat.succ_mul (2*(d-c)) h,Nat.mul_comm 2 (d-c),Nat.mul_assoc (d-c) 2 h,Nat.sub_mul]
  have := Nat.mul_le_mul_right (2*h) e
  omega

noncomputable def hit (h t i : Nat) := mark (t+i*h)

def Clean (h t a : Nat) :=
    ∀ i j, a≤i → slot j=t+i*h → h≤slot j ∧ Good h j

theorem clean_after {h t i : Nat} (p : 0<h) (z : 1≤i) (u : hit h t i=true) :
    Clean h t (i+1) := by
  obtain ⟨j,f⟩ := (marked _).mp u
  have b := Nat.mul_le_mul_right h z
  rw [Nat.one_mul] at b
  intro k m l e
  have c := Nat.mul_lt_mul_of_pos_right (show i<k from l) p
  have lt : j<m := by
    apply Nat.lt_of_not_ge
    intro d
    have := mono d
    omega
  exact ⟨by omega, ready p (by omega : h≤slot j) lt⟩

theorem alternating {h t a i k : Nat} (p : 0<h)
    (cl : Clean h t a) (u : a≤i) (l : i<k)
    (x : hit h t i=true) (y : hit h t k=true)
    (v : ∀ j, i<j → j<k → hit h t j=false) :
    ∃ b, k=i+(2*b+1) := by
  obtain ⟨j,e⟩ := (marked _).mp x
  obtain ⟨m,f⟩ := (marked _).mp y
  have c := Nat.mul_lt_mul_of_pos_right l p
  have lt : j<m := by
    apply Nat.lt_of_not_ge
    intro d
    have := mono d
    omega
  obtain ⟨z,q⟩ := cl _ _ u e
  have r := (cl _ _ (by omega : a≤k) f).2
  have b : j+h≤m := rank p lt (by
    rw [←phase q,←phase r,e,f,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right])
  obtain ⟨d,g⟩ := odd_step p z q
  have w : slot (j+h)=t+(i+(2*d+1))*h := by rw [g,e,Nat.add_mul i,Nat.add_assoc]
  have s := mono b
  have small : i+(2*d+1)≤k := by
    apply Nat.le_of_not_gt
    intro d'
    have := Nat.mul_lt_mul_of_pos_right d' p
    omega
  refine ⟨d,?_⟩
  by_cases a' : i+(2*d+1)<k
  · have no := v _ (by omega) a'
    have yes : hit h t (i+(2*d+1))=true := (marked _).mpr ⟨_,w⟩
    rw [yes] at no
    contradiction
  · omega


noncomputable def weight (h t : Nat) (f : Nat → Int) (i : Nat) : Int :=
    if hit h t i then f i else 0

private theorem front (f : Nat → Int) (a n : Nat) :
    tally f a (n+1)=f a + tally f (a+1) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,tally,show a+1+n=a+(n+1) by omega,Int.add_assoc]

private theorem first (h t : Nat) (f : Nat → Int) (a n : Nat) :
    tally (weight h t f) a n=0 ∨
    ∃ i, a≤i ∧ i<a+n ∧ hit h t i=true ∧
      (∀ j, a≤j → j<i → hit h t j=false) ∧
      tally (weight h t f) a n=tally (weight h t f) i (a+n-i) := by
  induction n generalizing a with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases h0 : hit h t a with
    | true =>
      exact Or.inr ⟨a,by omega,by omega,h0,by intros;omega,by rw [Nat.add_sub_cancel_left]⟩
    | false =>
      rw [front,show weight h t f a=0 from by simp [weight,h0],Int.zero_add]
      rcases ih (a+1) with e|⟨i,l,u,g,b,q⟩
      · exact Or.inl e
      refine Or.inr ⟨i,by omega,by omega,g,?_,?_⟩
      · intro j b' k
        by_cases p : j=a
        · rwa [p]
        exact b _ (by omega) k
      · rw [show a+(n+1)=a+1+n by omega];exact q

private theorem flips {f : Nat → Int} (z : ∀ i, f (i+1)= -f i) (i k : Nat) :
    f (i+(2*k+1))= -f i := by
  induction k with
  | zero => simpa using z i
  | succ k ih =>
    rw [show i+(2*(k+1)+1)=i+(2*k+1)+1+1 by omega,z,z,ih]
    omega

theorem cancel {h t a : Nat} {f : Nat → Int}
    (p : 0<h) (cl : Clean h t a) (z : ∀ i, f (i+1)= -f i)
    (n i : Nat) (u : a≤i) (g : hit h t i=true) :
    tally (weight h t f) i n=0 ∨ tally (weight h t f) i n=f i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      rw [front,show weight h t f i=f i from by simp [weight,g]]
      rcases first h t f (i+1) n with e|⟨k,l,b,v,m,q⟩
      · exact Or.inr (by rw [e,Int.add_zero])
      rw [q]
      obtain ⟨d,j⟩ := alternating p cl u l g v m
      have step : f k= -f i := by rw [j,flips z]
      rcases ih (i+1+n-k) (by omega) k (by omega) v with e|e
      · exact Or.inr (by rw [e,Int.add_zero])
      · exact Or.inl (by rw [e,step];omega)

private theorem clean_sum {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n : Nat) (cl : Clean h t a) :
    -1≤tally (weight h t f) a n ∧ tally (weight h t f) a n≤1 := by
  rcases first h t f a n with e|⟨i,l,b,g,_,q⟩
  · omega
  have := cancel p cl z (a+n-i) i l g
  have := unit i
  omega

private theorem one_sum {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n : Nat) (pos : 1≤a) :
    -2≤tally (weight h t f) a n ∧ tally (weight h t f) a n≤2 := by
  rcases first h t f a n with e|⟨i,l,b,g,_,q⟩
  · omega
  have cl := clean_after p (by omega) g
  have w := clean_sum p z unit (i+1) (a+n-i-1) cl
  rw [q,show a+n-i=(a+n-i-1)+1 by omega,front,
    show weight h t f i=f i from by simp [weight,g]]
  have := unit i
  omega

theorem perturbation {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n : Nat) :
    -3≤tally (weight h t f) a n ∧ tally (weight h t f) a n≤3 := by
  cases n with
  | zero => simp [tally]
  | succ n =>
    have := one_sum (t:=t) p z unit (a+1) n (by omega)
    have := unit a
    rw [front]
    unfold weight at *
    split <;> omega

noncomputable def score (h d t i : Nat) : Int :=
  sign (R d (t+i*h)) (mark (t+i*h))

theorem discrepancy {h d : Nat} (p : 0<h) (g : Gap h d) (t a n : Nat) :
    -7≤tally (score h d t) a n ∧ tally (score h d t) a n≤7 := by
  let f := fun i => sign (R d (t+i*h)) false
  have z (i : Nat) : f (i+1)= -f i := by
    have k : R d (t+i*h+h)= !R d (t+i*h) := by simpa using toggle p g 0 (t+i*h)
    unfold f
    rw [Nat.succ_mul,←Nat.add_assoc,k]
    cases R d (t+i*h) <;> decide
  have unit (i : Nat) : -1≤f i ∧ f i≤1 := by unfold f sign;split <;> omega
  have eq (i : Nat) : score h d t i=f i-2*weight h t f i := by
    unfold score weight hit f
    cases mark (t+i*h) <;> cases R d (t+i*h) <;> decide
  have E : tally (score h d t) a n=tally f a n-2*tally (weight h t f) a n := by
    induction n with
    | zero => simp [tally]
    | succ n ih => rw [tally,tally,tally,eq];omega
  have a1 := bounded (q:=1) unit z a n
  have a2 := perturbation (t:=t) p z unit a n
  omega

/-- Keeps the *actual singleton reference diagonals*. Only the compared
stream is replaced. There is no claim that it is itself a Rule 30 center. -/
theorem counterexample : ¬EventuallyPeriodic mark ∧
    ∀ h d t, 0<h → Gap h d → ∀ a n,
      -7≤tally (score h d t) a n ∧ tally (score h d t) a n≤7 :=
  ⟨aperiodic,fun _ _ _ p g a n => discrepancy p g _ a n⟩

end Ruliology.CellularAutomata.Rule30Orbit.Sparse

namespace Ruliology.CellularAutomata.Rule30Orbit.DecoyBias
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Balance Decoy
set_option maxHeartbeats 2000000

def read (w : Nat → Bool) (h d t i : Nat) : Int :=
  sign (R d (t+i*h)) (w (t+i*h))

def Escapes (w : Nat → Bool) :=
  ∀ M : Nat, ∃ h d t a n, 0<h ∧ 2^M ∣ h ∧ Gap h d ∧ d≤t ∧
    ((M:Int)<tally (read w h d t) a n ∨ tally (read w h d t) a n< -(M:Int))

theorem singleton (b : Escapes center) : Problem1 := problem1_of_bias b

def lag (n : Nat) := 5*2^n
def base (n : Nat) := 5*(5*2^n-1)

theorem index (n i : Nat) : (base n+i*lag n)/5+1=(i+5)*2^n := by
  unfold base lag
  have b : 0<2^n := Nat.pow_pos (by decide)
  rw [show i*(5*2^n)=5*(i*2^n) by ac_rfl,←Nat.mul_add,
      Nat.mul_div_cancel_left _ (by decide),Nat.add_mul]
  omega

theorem samples (n j : Nat) :
    word (base n+(2*j)*lag n)=decide (n%2=1) ∧
    word (base n+(4*j+1)*lag n)= !decide (n%2=1) := by
  constructor
  · have u := index n (2*j)
    rw [show 2*j+5=2*(j+2)+1 by omega] at u
    unfold word
    rw [extract u]
  · have u := index n (4*j+1)
    rw [show 4*j+1+5=(2*(j+1)+1)*2 by omega,Nat.mul_assoc,
        ←Nat.pow_succ'] at u
    unfold word
    rw [extract u]
    by_cases e : n%2=1
    · simp [e,show ¬(n+1)%2=1 by omega]
    · simp [e,show (n+1)%2=1 by omega]

theorem even {h d : Nat} (p : 0<h) (g : Gap h d) (t i : Nat) :
    R d (t+(2*i)*h)=R d t := by
  cases i with
  | zero => simp
  | succ i =>
    rw [show 2*(i+1)=2*i+1+1 by omega,Nat.succ_mul,←Nat.add_assoc,
        show R d (t+(2*i+1)*h+h)= !R d (t+(2*i+1)*h) by
          simpa using toggle p g 0 (t+(2*i+1)*h),
        toggle p g i t]
    simp

theorem triple {n d : Nat} (g : Gap (lag n) d) (j : Nat) :
    let f := read word (lag n) d (base n)
    let s := sign (R d (base n)) (decide (n%2=1))
    f (4*j)=s ∧ f (4*j+1)=s ∧ f (4*j+2)=s := by
  have p : 0<lag n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  dsimp only [read]
  refine ⟨?_,?_,?_⟩
  · rw [show 4*j=2*(2*j) by omega,even p g,(samples n _).1]
  · rw [show 4*j+1=2*(2*j)+1 by omega,toggle p g,
        show 2*(2*j)+1=4*j+1 by omega,(samples n j).2]
    exact (show ∀ a b : Bool, sign (!a) (!b)=sign a b by decide) _ _
  · rw [show 4*j+2=2*(2*j+1) by omega,even p g,(samples n _).1]

theorem growth {n d : Nat} (g : Gap (lag n) d) (m : Nat) :
    let f := read word (lag n) d (base n)
    let s := sign (R d (base n)) (decide (n%2=1))
    (s=1 ∧ 2*(m:Int)≤tally f 0 (4*m)) ∨ (s= -1 ∧ tally f 0 (4*m)≤ -2*(m:Int)) := by
  let f := read word (lag n) d (base n)
  have bound (i : Nat) : -1≤f i ∧ f i≤1 := by
    unfold f read sign
    split <;> omega
  induction m with
  | zero =>
    simp [tally]
    unfold sign
    split <;> simp
  | succ m ih =>
    dsimp only
    obtain ⟨a,b,c⟩ := triple g m
    have u := bound (4*m+3)
    unfold f at u
    rw [Nat.mul_succ,tally,tally,tally,tally,Nat.zero_add,Nat.zero_add,Nat.zero_add,
        Nat.zero_add,a,b,c]
    omega

theorem escapes : Escapes word := by
  intro M
  have low : 0<2^M := Nat.pow_pos (by decide)
  have p : 0<lag M := Nat.mul_pos (by decide) low
  have a : 2^M ∣ lag M := Nat.dvd_mul_left _ _
  obtain ⟨d,_,b,g,_⟩ := transfer p a
  refine ⟨lag M,d,base M,0,4*(M+1),p,a,g,?_,?_⟩
  · unfold lag at b
    unfold base
    omega
  · have e := growth g (M+1)
    omega

theorem separation : Pass word ∧ Escapes word := ⟨pass,escapes⟩

end Ruliology.CellularAutomata.Rule30Orbit.DecoyBias

namespace Ruliology.CellularAutomata.Rule30Orbit.Regular
open Rule30Jen Rule30Prize Rule30Diagonals Clocks Balance Forcing
set_option maxHeartbeats 2500000

/-- All even samples are b. Every B-th odd sample is its complement. -/
def Split (w : Nat → Bool) (h u B : Nat) (b : Bool) :=
  (∀ i, w (u+2*i*h)=b) ∧ ∀ i, w (u+(2*(i*B)+1)*h)= !b

def Pattern (w : Nat → Bool) :=
  ∀ M, ∃ h d u B b, 0<h ∧ 2^M ∣ h ∧ Gap h d ∧ d≤u ∧ 0<B ∧ Split w h u B b

private theorem odd {w : Nat → Bool} {h t : Nat} (a : ¬Stable w h t)
    (e : Stable w (h*2) t) (d : Nat) :
    ∃ j, d≤j ∧ (∀ i, w (t+2*(j+i)*h)=w t) ∧ w (t+(2*j+1)*h)≠w t := by
  obtain ⟨K,b⟩ := e
  apply Classical.byContradiction
  intro no
  apply a
  refine ⟨2*(K+d),fun k l => ?_⟩
  let j := k/2
  have lock (i : Nat) : w (t+2*(j+i)*h)=w t := by
    rw [show 2*(j+i)*h=(j+i)*(h*2) by ac_rfl]
    exact b _ (by unfold j;omega)
  by_cases f : k=2*j
  · rw [f]
    exact lock 0
  rw [show k=2*j+1 by unfold j at *;omega]
  exact Classical.byContradiction (fun z => no ⟨j,by unfold j;omega,lock,z⟩)

theorem lock {w : Nat → Bool} {P T h t : Nat} (p : 0<P)
    (c : Ladder w P T) (v : 0<h) (l : T≤t)
    (a : ¬Stable w h t) (e : Stable w (h*2) t) (d : Nat) :
    ∃ u B b, d≤u ∧ 0<B ∧ Split w h u B b := by
  obtain ⟨j,dj,f,z⟩ := odd a e d
  obtain ⟨q,L,b⟩ := c (t+(2*j+1)*h) (by omega)
  let B := P*2^q
  have bp : 0<B := Nat.mul_pos p (Nat.pow_pos (by decide))
  let u := t+2*(j+L*B)*h
  have high : d≤u := by
    have g := Nat.mul_le_mul_left (2*(j+L*B)) v
    rw [Nat.mul_one] at g
    unfold u
    omega
  refine ⟨u,B,w t,high,bp,fun i => ?_,fun i => ?_⟩
  · rw [show u+2*i*h=t+2*(j+(L*B+i))*h by
      unfold u;rw [←Nat.add_assoc j,Nat.mul_add 2 (j+L*B),Nat.add_mul,←Nat.add_assoc]]
    exact f _
  have inc : L≤2*(L+i)*h := by
    have g := Nat.mul_le_mul_left (2*(L+i)) v
    rw [Nat.mul_one] at g
    omega
  have val := b _ inc
  have eq : u+(2*(i*B)+1)*h=t+(2*j+1)*h+2*(L+i)*h*B := by
    unfold u
    rw [show 2*(L+i)*h*B=2*((L+i)*B)*h by ac_rfl,Nat.add_mul L,
      Nat.mul_add 2 j,Nat.add_mul (2*j),Nat.succ_mul (2*(i*B)),Nat.succ_mul (2*j),
      Nat.mul_add 2 (L*B),Nat.add_mul (2*(L*B))]
    omega
  rw [eq]
  exact val.trans (by cases x : w (t+(2*j+1)*h) <;> cases y : w t <;> simp_all)

theorem fixed {w : Nat → Bool} {T P : Nat} (p : 0<P)
    (c : Ladder w P T) (ne : ¬EventuallyPeriodic w) (M : Nat) :
    ∃ k d u B b, M≤k ∧ Gap (P*2^k) d ∧ d≤u ∧ 0<B ∧ Split w (P*2^k) u B b := by
  apply Classical.byContradiction
  intro none
  have pos (k : Nat) := Nat.mul_pos p (Nat.pow_pos (by decide : 0<2) (n:=k))
  have s (t : Nat) (b : T≤t) : Stable w (P*2^M) t := by
    obtain ⟨k,e⟩ := c t b
    suffices f : ∀ j, Stable w (P*2^(M+j)) t → Stable w (P*2^M) t by
      apply f k
      obtain ⟨K,u⟩ := e
      refine ⟨K,fun i l => ?_⟩
      rw [show i*(P*2^(M+k))=(i*2^M)*(P*2^k) by rw [Nat.pow_add];ac_rfl]
      exact u _ (Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    intro j
    induction j with
    | zero => exact id
    | succ j ih =>
      intro q
      obtain ⟨d,_,_,g,_⟩ := transfer (n:=0) (pos (M+j)) (by simp)
      rw [←Nat.add_assoc,Nat.pow_succ,←Nat.mul_assoc] at q
      apply ih
      apply Classical.byContradiction
      intro bad
      obtain ⟨u,B,bit,l,r,v⟩ := lock p c (pos _) b bad q d
      exact none ⟨M+j,d,u,B,bit,by omega,g,l,r,v⟩
  apply ne
  let h := P*2^M
  refine ⟨T,h,pos _,fun t a => ?_⟩
  obtain ⟨i,x⟩ := s t a
  obtain ⟨j,y⟩ := s (t+h) (by omega)
  have eq := x (i+j+1) (by omega)
  rw [Nat.succ_mul,show t+((i+j)*(P*2^M)+P*2^M)=t+h+(i+j)*(P*2^M) by unfold h;omega,
    y _ (by omega)] at eq
  exact eq

theorem pattern {w : Nat → Bool} {T P : Nat} (p : 0<P)
    (c : Ladder w P T) (ne : ¬EventuallyPeriodic w) : Pattern w := by
  intro M
  obtain ⟨k,d,u,B,b,l,g,x,r,y⟩ := fixed p c ne M
  exact ⟨_,d,u,B,b,Nat.mul_pos p (Nat.pow_pos (by decide)),
    Nat.dvd_trans (Nat.pow_dvd_pow 2 l) (Nat.dvd_mul_left _ _),g,x,r,y⟩

end Ruliology.CellularAutomata.Rule30Orbit.Regular

namespace Ruliology.CellularAutomata.Rule30Orbit.Regular
open Rule30Jen Rule30Prize Rule30Diagonals Clocks Balance Forcing
set_option maxHeartbeats 2500000

theorem excludes {w : Nat → Bool} (f : Pattern w) : ¬EventuallyPeriodic w := by
  rintro ⟨T,P,p,per⟩
  obtain ⟨v,k,e⟩ := oddpart P p
  obtain ⟨h,d,u,B,b,l,div,_,_,g,lock,op⟩ := f v
  obtain ⟨m,y⟩ := div
  let a := u+(2*(T*B)+1)*h
  have late : T≤a := by
    have f1 := Nat.mul_le_mul_left T g
    have f2 := Nat.mul_le_mul_left (2*(T*B)+1) l
    rw [Nat.mul_one] at f1 f2
    unfold a
    omega
  have z := periodic_mul per m a late
  rw [show m*P=(2*k+1)*h by rw [e,y];ac_rfl] at z
  have q : a+(2*k+1)*h=u+2*(T*B+k+1)*h := by
    unfold a
    rw [Nat.add_assoc,←Nat.add_mul,show 2*(T*B)+1+(2*k+1)=2*(T*B+k+1) by omega]
  rw [q,lock] at z
  have bad := z.trans (op T)
  cases b <;> contradiction

theorem equivalence (w : Nat → Bool) : ¬EventuallyPeriodic w ↔
    (¬∃ P T : Nat, 0<P ∧ Echoes w P T) ∨ Pattern w := by
  constructor
  · intro n
    by_cases a : ∃ P T : Nat, 0<P ∧ Echoes w P T
    · obtain ⟨P,T,p,e⟩ := a
      exact .inr (pattern p (ladders p e) n)
    · exact .inl a
  · rintro (a|b)
    · rintro ⟨T,P,p,e⟩
      exact a ⟨P,T,p,eventually p e⟩
    · exact excludes b

def signed (w : Nat → Bool) (h d u : Nat) (s : Bool) (i : Nat) :=
    if s then read w h d u i else -read w h d u i

private theorem pulse {w : Nat → Bool} {h d u B : Nat} {b : Bool}
    (p : 0<h) (g : Gap h d) (z : Split w h u B b) :
    ∃ s, (∀ i, 0≤signed w h d u s (2*i)+signed w h d u s (2*i+1)) ∧
      ∀ i, signed w h d u s (2*(i*B))+signed w h d u s (2*(i*B)+1)=2 := by
  have flip (i : Nat) : R d (u+(2*i+1)*h)= !R d u := toggle p g i u
  have same (i : Nat) : R d (u+2*i*h)=R d u := by
    have f := toggle p g 0 (u+2*i*h)
    rw [show 2*0+1=1 by decide,Nat.one_mul,show u+2*i*h+h=u+(2*i+1)*h by rw [Nat.succ_mul (2*i)];omega,
      flip] at f
    cases r : R d (u+2*i*h) <;> cases q : R d u <;> simp_all
  refine ⟨R d u == b,fun i => ?_,fun i => ?_⟩
  · unfold signed Forcing.read
    rw [same,z.1,flip]
    cases R d u <;> cases b <;> cases w (u+(2*i+1)*h) <;> decide
  · unfold signed Forcing.read
    rw [same,z.1,flip,z.2]
    cases R d u <;> cases b <;> decide

private theorem rate {f : Nat → Int} {B : Nat} (p : 0<B)
    (a : ∀ i, 0≤f (2*i)+f (2*i+1)) (e : ∀ i, f (2*(i*B))+f (2*(i*B)+1)=2)
    (j n : Nat) : 2*(n:Int)≤tally f (2*j) (2*(n*B)) := by
  let s := fun m => tally f (2*j) (2*m)
  have step (m : Nat) : s (m+1)=s m+(f (2*(j+m))+f (2*(j+m)+1)) := by
    unfold s
    rw [show 2*(m+1)=2*m+1+1 by omega,tally,tally,Nat.mul_add]
    rw [show 2*j+(2*m+1)=2*j+2*m+1 by omega,Int.add_assoc]
  have inc (m : Nat) : s m≤s (m+1) := by rw [step];have := a (j+m);omega
  have mono (i l : Nat) (b : i≤l) : s i≤s l := by
    induction l with
    | zero => rw [show i=0 by omega];omega
    | succ l ih =>
      by_cases v : i≤l
      · exact Int.le_trans (ih v) (inc l)
      rw [show i=l+1 by omega];omega
  change 2*(n:Int)≤s (n*B)
  induction n with
  | zero => simp [s,tally]
  | succ n ih =>
    let v := j+n*B
    let i := (v+B-1)/B
    let m := i*B-j
    have r := Nat.mod_add_div (v+B-1) B
    rw [Nat.mul_comm B] at r
    have u := Nat.mod_lt (v+B-1) p
    change (v+B-1)%B+i*B=v+B-1 at r
    have l : n*B≤m := by unfold m;unfold v at *;omega
    have k : m+1≤(n+1)*B := by rw [Nat.succ_mul];unfold m;unfold v at *;omega
    have s1 := mono (n*B) m l
    have s2 := mono (m+1) ((n+1)*B) k
    have s3 := step m
    rw [show j+m=i*B by unfold m;unfold v at *;omega,e] at s3
    omega

/-- In a single fixed orientation every pair is nonnegative and every
successive B pairs contribute at least two, starting at any pair j. -/
theorem linear {w : Nat → Bool} {h d u B : Nat} {b : Bool}
    (p : 0<h) (g : Gap h d) (v : 0<B) (z : Split w h u B b) :
    ∃ s, (∀ i, 0≤signed w h d u s (2*i)+signed w h d u s (2*i+1)) ∧
      ∀ j n : Nat, 2*(n:Int)≤tally (signed w h d u s) (2*j) (2*(n*B)) := by
  obtain ⟨s,l,e⟩ := pulse p g z
  exact ⟨s,l,rate v l e⟩

end Ruliology.CellularAutomata.Rule30Orbit.Regular

namespace Ruliology.CellularAutomata.Rule30Orbit.SparseX
open Rule30Jen Rule30Diagonals Clocks Balance Sparse
set_option maxHeartbeats 2300000

private theorem slot_lt {i j : Nat} (s : slot i < slot j) : i<j := by
  apply Nat.lt_of_not_ge
  intro z
  have := mono z
  omega

private theorem apart {i j : Nat} (s : slot i < slot j) : 2*slot i < slot j := by
  have := mono (show i+1≤j from slot_lt s)
  have := grows i
  omega

private theorem collision {u v j k : Nat} (l : j<k) (g : u<v)
    (a : mark (u+j)=true) (b : mark (u+k)=true)
    (c : mark (v+j)=true) (d : mark (v+k)=true) : False := by
  obtain ⟨i,x⟩ := (marked _).mp a
  obtain ⟨m,y⟩ := (marked _).mp b
  obtain ⟨n,z⟩ := (marked _).mp c
  obtain ⟨r,w⟩ := (marked _).mp d
  have := apart (show slot m<slot r by omega)
  have := apart (show slot n<slot r by omega)
  omega

/-- Any two distinct translates of the set of marks overlap at most once. -/
theorem single {u v j k : Nat} (e : j≠k)
    (a : mark (u+j)=true) (b : mark (u+k)=true)
    (c : mark (v+j)=true) (d : mark (v+k)=true) : u=v := by
  rcases Nat.lt_trichotomy u v with s|s|s
  · rcases Nat.lt_or_gt_of_ne e with l|l
    · exact False.elim (collision l s a b c d)
    · exact False.elim (collision l s b a d c)
  · exact s
  · rcases Nat.lt_or_gt_of_ne e with l|l
    · exact False.elim (collision l s c d a b)
    · exact False.elim (collision l s d c b a)

noncomputable def parity : List Nat → Nat → Bool
  | [], _ => false
  | j::js, u => xor (mark (u+j)) (parity js u)

noncomputable def mix (h t : Nat) (f : Nat → Int) (js : List Nat) (i : Nat) :=
  if parity js (t+i*h) then -f i else f i

private theorem same {f g : Nat → Int} (a n : Nat)
    (p : ∀ j, a≤j → j<a+n → f j=g j) : tally f a n=tally g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,p (a+n) (by omega) (by omega),ih (fun j l b => p j l (by omega))]

private theorem once {f g : Nat → Int}
    (p : ∀ i j, f i≠g i → f j≠g j → i=j)
    (z : ∀ i, -2≤f i-g i ∧ f i-g i≤2)
    (a n : Nat) : -2≤tally f a n-tally g a n ∧ tally f a n-tally g a n≤2 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally]
    by_cases e : f (a+n)=g (a+n)
    · omega
    have u := same (f:=f) (g:=g) a n (fun j _ b => by
      apply Classical.byContradiction
      intro w
      have := p j _ w e
      omega)
    have := z (a+n)
    omega

private theorem support {h t j k : Nat} {js : List Nat} {f : Nat → Int} {i : Nat}
    (v : weight h (t+j) (mix h t f (k::js)) i≠weight h (t+j) (mix h t f js) i) :
    mark ((t+i*h)+j)=true ∧ mark ((t+i*h)+k)=true := by
  unfold weight hit mix at v
  rw [show t+j+i*h=t+i*h+j by omega,parity] at v
  cases r : mark (t+i*h+j) <;> cases s : mark (t+i*h+k) <;> simp [r,s] at *

private theorem contact {h t j k : Nat} {js : List Nat} {f : Nat → Int}
    (p : 0<h) (z : j≠k) (unit : ∀ i, -1≤f i ∧ f i≤1) (a n : Nat) :
    let A := tally (weight h (t+j) (mix h t f (k::js))) a n
    let B := tally (weight h (t+j) (mix h t f js)) a n;
    -2≤A-B ∧ A-B≤2 := by
  dsimp only
  apply once
  · intro i m u v
    obtain ⟨x,y⟩ := support u
    obtain ⟨b,c⟩ := support v
    have := single z x y b c
    exact Nat.mul_right_cancel p (by omega)
  · intro i
    have := unit i
    unfold weight mix
    split <;> first | omega | (split <;> split <;> omega)

theorem correction {h t j : Nat} {f : Nat → Int} (js : List Nat)
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (e : j∉js) (a n : Nat) :
    let A := tally (weight h (t+j) (mix h t f js)) a n;
    -(3+2*(js.length:Int))≤A ∧ A≤3+2*(js.length:Int) := by
  dsimp only
  induction js with
  | nil =>
    have q : mix h t f []=f := by funext i;simp [mix,parity]
    rw [q]
    have := perturbation (t:=t+j) p z unit a n
    simp only [List.length_nil]
    omega
  | cons k js ih =>
    have u : j≠k := fun eq => e (by simp [eq])
    have := contact (t:=t) (js:=js) p u unit a n
    have := ih (fun g => e (by simp [g]))
    simp only [List.length_cons]
    omega


def allow : Nat → Int
  | 0 => 1
  | n+1 => allow n + 6 + 4*(n:Int)

theorem quadratic (n : Nat) : allow n=1+4*(n:Int)+2*((n:Int)*(n:Int)) := by
  induction n with
  | zero => simp [allow]
  | succ n ih =>
    rw [allow,ih,Int.natCast_succ,Int.add_mul (n:Int) 1 (n+1:Int),Int.mul_add (n:Int) n 1,Int.one_mul,Int.mul_one]
    omega

private theorem cancel_key {j : Nat} {js : List Nat} (e : j∈js) (v : Nat) :
    parity (j::js) v=parity (js.erase j) v := by
  induction js with
  | nil => simp at e
  | cons k ks ih =>
    by_cases s : k=j
    · subst k
      simp [parity]
    have u : j∈ks := by simp [Ne.symm s] at e;exact e
    have w := ih u
    rw [parity] at w
    rw [List.erase_cons_tail (by simp [s]),parity,parity,parity,←w]
    cases mark (v+j) <;> cases mark (v+k) <;> cases parity ks v <;> rfl

private theorem update (h t j : Nat) (f : Nat → Int) (js : List Nat) (a n : Nat) :
    tally (mix h t f (j::js)) a n =
    tally (mix h t f js) a n-2*tally (weight h (t+j) (mix h t f js)) a n := by
  have at_i (i : Nat) : mix h t f (j::js) i =
      mix h t f js i-2*weight h (t+j) (mix h t f js) i := by
    unfold weight hit mix
    rw [parity,show t+j+i*h=t+i*h+j by omega]
    cases mark (t+i*h+j) <;> cases parity js (t+i*h) <;> simp <;> omega
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,tally,tally,at_i];omega

/-- Uniform over all offsets up to arity N. Repeated offsets are allowed. -/
theorem bound {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n N : Nat) (js : List Nat) (L : js.length≤N) :
    -allow N ≤ tally (mix h t f js) a n ∧ tally (mix h t f js) a n≤allow N := by
  have b0 := bounded (q:=1) unit z a n
  induction N generalizing js with
  | zero =>
    have e : js=[] := List.eq_nil_of_length_eq_zero (by omega)
    have u : mix h t f js=f := by funext i;simp [e,mix,parity]
    rw [u,allow]
    omega
  | succ N ih =>
    rw [allow]
    cases js with
    | nil =>
      have := ih [] (by simp)
      omega
    | cons j ks =>
      rw [List.length_cons] at L
      by_cases e : j∈ks
      · have g : mix h t f (j::ks)=mix h t f (ks.erase j) := by
          funext i
          unfold mix
          rw [cancel_key e]
        rw [g]
        have := ih (ks.erase j) (Nat.le_trans List.length_erase_le (by omega))
        omega
      · have := ih ks (by omega)
        have := correction (t:=t) ks p z unit e a n
        rw [update]
        omega

noncomputable def score (h d t : Nat) (js : List Nat) (i : Nat) : Int :=
    sign (R d (t+i*h)) (parity js (t+i*h))

theorem discrepancy {h d : Nat} (p : 0<h) (g : Gap h d) (t a n N : Nat)
    (js : List Nat) (L : js.length≤N) :
    -allow N ≤ tally (score h d t js) a n ∧ tally (score h d t js) a n≤allow N := by
  let f := fun i => sign (R d (t+i*h)) false
  have z (i : Nat) : f (i+1)= -f i := by
    have k : R d (t+i*h+h)= !R d (t+i*h) := by simpa using toggle p g 0 (t+i*h)
    unfold f
    rw [Nat.succ_mul,←Nat.add_assoc,k]
    cases R d (t+i*h) <;> decide
  have unit (i : Nat) : -1≤f i ∧ f i≤1 := by unfold f sign;split <;> omega
  have e : score h d t js=mix h t f js := by
    funext i
    unfold score mix f
    cases R d (t+i*h) <;> cases parity js (t+i*h) <;> decide
  rw [e]
  exact bound p z unit a n N js L

theorem counterexample : ¬EventuallyPeriodic mark ∧
    ∀ N h d t, 0<h → Gap h d → ∀ a n js, js.length≤N →
      -allow N≤tally (score h d t js) a n ∧ tally (score h d t js) a n≤allow N :=
  ⟨aperiodic,fun N _ _ t p g a n js L => discrepancy p g t a n N js L⟩
end Ruliology.CellularAutomata.Rule30Orbit.SparseX

namespace Ruliology.CellularAutomata.Rule30Orbit.Returns
open Rule30Jen Rule30Prize Sight
set_option maxHeartbeats 1800000

abbrev Word := Nat → Bool
abbrev EP := EventuallyPeriodic

def sample (g : Word) (t h : Nat) : Word := fun i => g (t+i*h)
def dif (g : Word) (t h : Nat) : Word :=
  fun i => xor (g (t+i*(h*2))) (g (t+i*(h*2)+h))

private theorem shift {g : Word} (a : EP g) : EP (fun i => g (i+1)) := by
  obtain ⟨T,P,p,h⟩ := a
  exact ⟨T,P,p,fun t l => by dsimp; rw [show t+P+1=t+1+P by omega];exact h _ (by omega)⟩

private theorem xor_ep {f g : Word} (a : EP f) (b : EP g) :
    EP (fun i => xor (f i) (g i)) := by
  obtain ⟨T,P,p,h,k⟩ := common_period a b
  exact ⟨T,P,p,fun t l => by dsimp;rw [h _ l,k _ l]⟩

theorem integrate {g : Word} (a : EP (fun i => xor (g i) (g (i+1)))) : EP g := by
  obtain ⟨T,P,p,h⟩ := a
  have q (t : Nat) (l : T≤t) : xor (g (t+P)) (g t) = xor (g (T+P)) (g T) := by
    induction t with
    | zero => rw [show T=0 by omega]
    | succ t ih =>
      by_cases u : t<T
      · rw [show t+1=T by omega]
      have l : T≤t := by omega
      specialize ih l
      have e := h t l
      rw [show t+1+P=t+P+1 by omega, ← ih]
      exact (show ∀ a b c d : Bool, xor a b=xor c d → xor b d=xor a c by decide) _ _ _ _ e
  refine ⟨T,P+P,by omega,fun t l => ?_⟩
  rw [← Nat.add_assoc]
  have e := (q (t+P) (by omega)).trans (q t l).symm
  exact (show ∀ a b c : Bool, xor a b=xor b c → a=c by decide) _ _ _ e

private theorem chain {A B : Word} (n : ¬ EP A ∨ ¬ EP B) :
    (¬ EP A ∧ ¬ EP (fun i => xor (A i) (B i))) ∨
    (¬ EP B ∧ ¬ EP (fun i => xor (B i) (A (i+1)))) := by
  by_cases d : EP (fun i => xor (A i) (B i))
  · have bad : ¬EP B := by
      intro b
      have a := xor_ep d b
      simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at a
      exact n.elim (fun z => z a) (fun z => z b)
    refine .inr ⟨bad,fun e => ?_⟩
    have k := xor_ep e (shift d)
    simp only [←Bool.xor_assoc, Bool.xor_assoc (B _) (A _) (A _),
      Bool.xor_self, Bool.xor_false] at k
    exact bad (integrate k)
  by_cases a : EP A
  · refine .inr ⟨fun b => d (xor_ep a b),fun e => ?_⟩
    have b := xor_ep e (shift a)
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at b
    exact d (xor_ep a b)
  exact .inl ⟨a,d⟩

theorem root {g : Word} (ne : ¬ EP g) (T : Nat) {P : Nat} (p : 0<P) :
    ∃ r, r<P ∧ ¬ EP (sample g (T+r) P) := by
  apply Classical.byContradiction
  intro no
  have join (m : Nat) (l : m≤P) : ∃ K H : Nat, 0<H ∧
      ∀ r, r<m → ∀ i, K≤i → sample g (T+r) P (i+H)=sample g (T+r) P i := by
    induction m with
    | zero => exact ⟨0,1,by decide,by intros;omega⟩
    | succ m ih =>
      obtain ⟨K,H,h,q⟩ := ih (by omega)
      have b : EP (sample g (T+m) P) := Classical.byContradiction fun x => no ⟨m,l,x⟩
      obtain ⟨L,U,u,e⟩ := b
      refine ⟨K+L,U*H,Nat.mul_pos u h,fun r a i v => ?_⟩
      by_cases z : r<m
      · exact periodic_mul (q r z) U _ (by omega)
      rw [show r=m by omega,Nat.mul_comm U]
      exact periodic_mul e H _ (by omega)
  obtain ⟨K,H,h,q⟩ := join P (Nat.le_refl _)
  apply ne
  refine ⟨T+K*P,H*P,Nat.mul_pos h p,fun t l => ?_⟩
  let i := (t-T)/P
  let r := (t-T)%P
  have b : r<P := Nat.mod_lt _ p
  have z : K≤i := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have y : T+r+i*P=t := by
    have v := Nat.mod_add_div (t-T) P
    rw [Nat.mul_comm P] at v
    unfold i r
    omega
  have e := q r b i z
  unfold sample at e
  rw [Nat.add_mul,← Nat.add_assoc,y] at e
  exact e

theorem step {g : Word} {t h : Nat} (s : ¬ EP (sample g t h)) :
    ∃ u, (u=t ∨ u=t+h) ∧ ¬ EP (sample g u (h*2)) ∧ ¬ EP (dif g u h) := by
  let A := sample g t (h*2)
  let B := sample g (t+h) (h*2)
  have alt : ¬ EP A ∨ ¬ EP B := by
    obtain ⟨r,l,n⟩ := root s 0 (P:=2) (by decide)
    have eq : sample (sample g t h) (0+r) 2 = sample g (t+r*h) (h*2) := by
      funext i;unfold sample
      rw [Nat.zero_add,Nat.add_mul,←Nat.add_assoc,Nat.mul_assoc,Nat.mul_comm 2 h]
    rw [eq] at n
    rcases (show r=0 ∨ r=1 by omega) with x|x
    · exact .inl (by simpa [x,A] using n)
    exact .inr (by simpa [x,B] using n)
  rcases chain alt with ⟨a,d⟩|⟨b,d⟩
  · refine ⟨t,.inl rfl,a,?_⟩
    have z : dif g t h = (fun i => xor (A i) (B i)) := by
      funext i;unfold dif A B sample
      rw [show t+i*(h*2)+h=t+h+i*(h*2) by omega]
    rwa [z]
  refine ⟨t+h,.inr rfl,b,?_⟩
  have z : dif g (t+h) h = (fun i => xor (B i) (A (i+1))) := by
    funext i;unfold dif A B sample
    rw [Nat.succ_mul,show t+h+i*(h*2)+h=t+(i*(h*2)+h*2) by omega]
  rwa [z]


def Path (g : Word) (T P : Nat) (u : Nat → Nat) :=
   T ≤ u 0 ∧ u 0<T+P ∧ ∀ k : Nat,
   (u (k+1)=u k ∨ u (k+1)=u k+P*2^k) ∧
   ¬ EP (sample g (u k) (P*2^k)) ∧ ¬ EP (dif g (u (k+1)) (P*2^k))

theorem path {g : Word} (n : ¬ EP g) (T : Nat) {P : Nat} (p : 0<P) :
    ∃ u, Path g T P u := by
  obtain ⟨r,b,q⟩ := root n T p
  let A := fun k : Nat => {t : Nat // ¬ EP (sample g t (P*2^k))}
  let start : A 0 := ⟨T+r,by simpa using q⟩
  let next := fun (k : Nat) (v : A k) => Classical.choose (step v.property)
  have hx (k : Nat) (v : A k) : ¬ EP (sample g (next k v) (P*2^(k+1))) := by
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact (Classical.choose_spec (step v.property)).2.1
  let walk := fun k => Nat.rec (motive:=A) start (fun l v => ⟨next l v,hx l v⟩) k
  refine ⟨fun k => (walk k).val,show T≤T+r by omega,show T+r<T+P by omega,fun k => ?_⟩
  have h := Classical.choose_spec (step (walk k).property)
  exact ⟨h.1,(walk k).property,h.2.2⟩

private theorem mask {g : Word} {b : Bool} (n : ¬ EP g) :
    ¬ EP (fun i => xor (g i) b) := by
  rintro ⟨T,P,p,h⟩
  apply n
  refine ⟨T,P,p,fun t l => ?_⟩
  exact (show ∀ a c b : Bool, xor a b=xor c b → a=c by decide) _ _ _ (h _ l)

theorem joint {T P : Nat} (p : 0<P) (rep : ∀ t, T≤t → center (t+P)=center t) :
    ∃ u, Path a T P u ∧ Path e T P u ∧ ∀ k i : Nat,
      center (u k+i*(P*2^k))=false ∧
      dif a (u (k+1)) (P*2^k) i = dif e (u (k+1)) (P*2^k) i := by
  have n : ¬ EP a := fun h => jen (-1) 0 (by decide) ⟨h,⟨T,P,p,rep⟩⟩
  obtain ⟨u,f⟩ := path n T p
  have l (k : Nat) : T≤u k := by
    induction k with
    | zero => exact f.1
    | succ k ih => rcases (f.2.2 k).1 with z|z <;> omega
  have rel (k : Nat) : (∀ i, center (u k+i*(P*2^k))=false) ∧
      ∀ i, sample e (u k) (P*2^k) i = xor (sample a (u k) (P*2^k) i) (center (u k+1)) := by
    have c (i : Nat) : center (u k+i*(P*2^k))=center (u k) := by
      rw [show i*(P*2^k)=i*2^k*P by ac_rfl]; exact periodic_mul rep _ _ (l _)
    have r (i : Nat) :
        rule (sample a (u k) (P*2^k) i) (center (u k)) (sample e (u k) (P*2^k) i)=center (u k+1) := by
      unfold sample
      rw [←c i,←feed,show u k+i*(P*2^k)+1=u k+1+i*(P*2^k) by omega,
        show i*(P*2^k)=i*2^k*P by ac_rfl]
      exact periodic_mul rep _ _ (Nat.le_succ_of_le (l k))
    cases v : center (u k) with
    | false =>
      refine ⟨fun i => (c i).trans v,fun i => ?_⟩
      have z := r i
      rw [v] at z
      exact (show ∀ x y s : Bool, rule x false y=s → y=xor x s by decide) _ _ _ z
    | true =>
      exfalso
      apply (f.2.2 k).2.1
      refine ⟨0,1,by decide,fun i _ => ?_⟩
      have z := (r (i+1)).trans (r i).symm
      rw [v] at z
      exact (show ∀ x y w z : Bool, rule x true y=rule w true z → x=w by decide) _ _ _ _ z
  have eq (k : Nat) : dif a (u (k+1)) (P*2^k)=dif e (u (k+1)) (P*2^k) := by
    funext i
    rcases (f.2.2 k).1 with x|x
    · rw [x]
      have z := (rel k).2 (i*2)
      have y := (rel k).2 (i*2+1)
      unfold sample at z y
      rw [Nat.succ_mul,← Nat.add_assoc] at y
      unfold dif
      rw [show i*(P*2^k*2)=i*2*(P*2^k) by ac_rfl,z,y]
      exact (show ∀ x y s : Bool, xor x y=xor (xor x s) (xor y s) by decide) _ _ _
    rw [x]
    have z := (rel k).2 (i*2+1)
    have y := (rel k).2 (i*2+1+1)
    unfold sample at z y
    rw [Nat.succ_mul,←Nat.add_assoc] at y
    rw [Nat.succ_mul,←Nat.add_assoc] at z y
    unfold dif
    rw [show u k+P*2^k+i*(P*2^k*2)=u k+i*2*(P*2^k)+P*2^k by
      rw [show i*(P*2^k*2)=i*2*(P*2^k) by ac_rfl];omega,z,y]
    exact (show ∀ x y s : Bool, xor x y=xor (xor x s) (xor y s) by decide) _ _ _
  refine ⟨u,f,⟨f.1,f.2.1,fun k => ?_⟩,fun k i => ⟨(rel k).1 i,congrFun (eq k) i⟩⟩
  refine ⟨(f.2.2 k).1,?_,by rw [←eq];exact (f.2.2 k).2.2⟩
  rw [funext (rel k).2]
  exact mask (f.2.2 k).2.1


open Clocks Forcing

/-- Every dyadic refinement of one arithmetic ray has arbitrarily late
occurrences of both colors. No agreement between different rays is assumed. -/
def Full (g : Word) (P t : Nat) : Prop :=
  ∀ n r : Nat, ∀ b : Bool, ∀ L, ∃ i, L≤i ∧ g (t+r*P+i*(P*2^n))=b

private theorem lower {g : Word} {P M : Nat} (p : 0<P) (z : 2^M ∣ P)
    (absent : ¬∃ h d u, 0<h ∧ 2^M ∣ h ∧ Gap h d ∧ d≤u ∧ Diverges g h d u)
    (u n : Nat) (s : Stable g (P*2^n) u) : Stable g P u := by
  induction n with
  | zero => simpa using s
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at s
    have v := Nat.mul_pos p (Nat.pow_pos (by decide : 0<2) (n:=n))
    have e := Nat.dvd_trans z (Nat.dvd_mul_right P (2^n))
    obtain ⟨d,_,_,a,_⟩ := transfer v e
    rcases descend v a s with j|⟨t,l,w⟩
    · exact ih j
    exact False.elim (absent ⟨_,_,_,v,e,a,l,w⟩)

theorem cylinder {g : Word} (n : ¬ EP g) (b : ¬ Pressure g) :
    ∃ M, ∀ P, 0<P → 2^M ∣ P → ∀ T, ∃ r, r<P ∧ ¬ EP (sample g (T+r) P) ∧ Full g P (T+r) := by
  have miss : ∃ M, ¬∃ h d u, 0<h ∧ 2^M ∣ h ∧ Gap h d ∧ d≤u ∧ Diverges g h d u := by
    apply Classical.byContradiction
    intro a
    exact b (fun M => Classical.byContradiction fun x => a ⟨M,x⟩)
  obtain ⟨M,a⟩ := miss
  refine ⟨M,fun P p z T => ?_⟩
  obtain ⟨r,l,q⟩ := root n T p
  refine ⟨r,l,q,fun k m v L => ?_⟩
  apply Classical.byContradiction
  intro no
  let u := T+r+m*P+L*(P*2^k)
  have f (i : Nat) : g (T+r+m*P+(L+i)*(P*2^k))= !v := by
    have e : g (T+r+m*P+(L+i)*(P*2^k))≠v := fun y => no ⟨L+i,by omega,y⟩
    exact (show ∀ x y : Bool, x≠y → x= !y by decide) _ _ e
  have s : Stable g (P*2^k) u := by
    refine ⟨0,fun i _ => ?_⟩
    unfold u
    rw [Nat.add_assoc (T+r+m*P),← Nat.add_mul,f]
    exact (f 0).symm
  obtain ⟨H,e⟩ := lower p z a u k s
  let B := m+L*2^k
  have w : T+r+B*P=u := by
    unfold u B
    rw [Nat.add_mul,←Nat.add_assoc,show L*2^k*P=L*(P*2^k) by ac_rfl]
  have x (i : Nat) (d : B+H≤i) : sample g (T+r) P i=g u := by
    unfold sample
    rw [show i=B+(i-B) by omega,Nat.add_mul,←Nat.add_assoc,w]
    exact e _ (by omega)
  exact q ⟨B+H,1,by decide,fun i d => (x (i+1) (by omega)).trans (x i d).symm⟩


/-- Dyadic mixing on one cylinder for each odd or even clock. The
exponent may be chosen uniformly, before the clock is specified. -/
def Mixing (g : Word) := ∃ M : Nat, ∀ P : Nat, 0<P → ∃ t, Full g (P*2^M) t

theorem mixing_excludes {g : Word} (s : Mixing g) : ¬ EP g := by
  rintro ⟨T,P,p,h⟩
  obtain ⟨M,v⟩ := s
  obtain ⟨t,y⟩ := v P p
  let u := t+T*(P*2^M)
  have b : T≤u := by
    have w := Nat.mul_le_mul_left T (Nat.mul_pos p (Nat.pow_pos (by decide : 0<2) (n:=M)))
    rw [Nat.mul_one] at w
    unfold u
    omega
  obtain ⟨i,_,d⟩ := y 0 T (!g u) 0
  change g (u+i*(P*2^M*2^0))= !g u at d
  rw [Nat.pow_zero,Nat.mul_one,show i*(P*2^M)=i*2^M*P by ac_rfl,periodic_mul h _ _ b] at d
  cases e : g u <;> rw [e] at d <;> contradiction

theorem exact_center : Problem1 ↔ Pressure center ∨ Mixing center := by
  constructor
  · intro n
    by_cases b : Pressure center
    · exact .inl b
    obtain ⟨M,h⟩ := cylinder n b
    refine .inr ⟨M,fun P p => ?_⟩
    obtain ⟨r,_,_,f⟩ := h (P*2^M) (Nat.mul_pos p (Nat.pow_pos (by decide))) (Nat.dvd_mul_left _ _) 0
    exact ⟨_,f⟩
  · exact fun s => s.elim Forcing.singleton mixing_excludes

end Ruliology.CellularAutomata.Rule30Orbit.Returns

namespace Ruliology.CellularAutomata.Rule30Orbit.Dense
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals Clocks Balance Sparse SparseX
set_option maxHeartbeats 1600000

def checker (t : Nat) := decide (t%2=0)
noncomputable def word (t : Nat) := xor (checker t) (mark t)

theorem even {h : Nat} (e : 2 ∣ h) (t : Nat) : checker (t+h)=checker t := by
  unfold checker
  rw [show (t+h)%2=t%2 by omega]

theorem not_ep : ¬EventuallyPeriodic word := by
  rintro ⟨T,P,h,p⟩
  apply Sparse.aperiodic
  refine ⟨T,2*P,by omega,?_⟩
  intro t b
  have f := periodic_mul p 2 t b
  unfold word at f
  rw [even (Nat.dvd_mul_right 2 P)] at f
  cases checker t <;> simp_all

private theorem apart {u : Nat} (h : mark u=true) : mark (u+2)=false := by
  obtain ⟨i,rfl⟩ := (marked _).mp h
  cases m : mark (slot i+2) with
  | false => rfl
  | true =>
    obtain ⟨j,w⟩ := (marked _).mp m
    by_cases a : j≤i
    · have := Sparse.mono a
      omega
    have := Sparse.mono (show i+1≤j by omega)
    have := grows i
    omega

private theorem next (i : Nat) : checker (i+1)= !checker i := by
  unfold checker
  by_cases e : i%2=0
  · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
  · rw [decide_eq_false e,decide_eq_true (by omega)];rfl

theorem short (u : Nat) : ¬(word u=word (u+1) ∧ word u=word (u+2) ∧
    word u=word (u+3)) := by
  intro v
  have q := apart (u:=u)
  have s := apart (u:=u+1)
  rw [show u+1+2=u+3 by omega] at s
  have k : checker (u+1)= !checker u := next _
  unfold word at v
  rw [show u+3=u+1+2 by omega,even (by decide : 2 ∣ 2), even (by decide : 2 ∣ 2), k] at v
  cases a : mark u <;> cases b : mark (u+1) <;> cases c : checker u <;> simp_all

def mask (x : Nat → Bool) : List Nat → Nat → Bool
  | [],_ => false
  | j::js,u => xor (x (u+j)) (mask x js u)

theorem split_mask (js : List Nat) (u : Nat) :
    mask word js u=xor (mask checker js u) (parity js u) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [mask, mask, parity, ih, word]
    exact (show ∀ a b c d : Bool, xor (xor a b) (xor c d)=xor (xor a c) (xor b d) by decide) _ _ _ _

private theorem stay {h : Nat} (e : 2 ∣ h) (js : List Nat) (t : Nat) :
    mask checker js (t+h)=mask checker js t := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [mask,mask,show t+h+j=t+j+h by omega,even e,ih]

def compare (x : Nat → Bool) (h d t : Nat) (js : List Nat) (i : Nat) :=
    sign (R d (t+i*h)) (mask x js (t+i*h))

theorem bounded_masks {h d : Nat} (p : 0<h) (g : Gap h d) (e : 2 ∣ h)
    (t a n N : Nat) (js : List Nat) (L : js.length≤N) :
    -allow N≤tally (compare word h d t js) a n ∧ tally (compare word h d t js) a n≤allow N := by
  let f := compare checker h d t js
  have z (i : Nat) : f (i+1)= -f i := by
    have k : R d (t+i*h+h)= !R d (t+i*h) := by simpa using toggle p g 0 (t+i*h)
    unfold f compare
    rw [Nat.succ_mul,←Nat.add_assoc,k,stay e]
    exact (show ∀ a b : Bool, sign (!a) b= -sign a b by decide) _ _
  have unit (i : Nat) : -1≤f i ∧ f i≤1 := by unfold f compare sign;split <;> omega
  have u : compare word h d t js=mix h t f js := by
    funext i
    unfold mix f compare
    rw [split_mask]
    cases R d (t+i*h) <;> cases mask checker js (t+i*h) <;> cases parity js (t+i*h) <;> decide
  rw [u]
  exact SparseX.bound p z unit a n N js L

/-- The excess of black over white has absolute value at most seven
on every interval. In particular this stream has density one half. -/
theorem balanced (a n : Nat) :
    let s := tally (fun i => sign true (word i)) a n;
    -7≤s ∧ s≤7 := by
  let f := fun i => sign true (checker i)
  have z (i : Nat) : f (i+1)= -f i := by
    have k : checker (i+1)= !checker i := next _
    unfold f
    rw [k]
    cases checker i <;> decide
  have unit (i : Nat) : -1≤f i ∧ f i≤1 := by unfold f sign;split <;> omega
  have u : (fun i => sign true (word i))=mix 1 0 f [0] := by
    funext i
    unfold mix f word
    simp only [Nat.mul_one,Nat.zero_add,Nat.add_zero,parity]
    cases checker i <;> cases mark i <;> decide
  dsimp only
  rw [u]
  exact SparseX.bound (by decide) z unit a n 1 [0] (by decide)

end Ruliology.CellularAutomata.Rule30Orbit.Dense

namespace Ruliology.CellularAutomata.Rule30Orbit.Dense
open Rule30Jen Rule30Prize Rule30Realization Rule30Diagonals Clocks Balance Sparse SparseX
set_option maxHeartbeats 1600000

noncomputable def splice (U i : Nat) : Bool := if i≤U then center i else word i

theorem splice_not_ep (U : Nat) : ¬EventuallyPeriodic (splice U) := by
  rintro ⟨T,P,hp,e⟩
  apply not_ep
  refine ⟨T+U+1,P,hp,fun i b => ?_⟩
  have f := e i (by omega)
  unfold splice at f
  rwa [ite_eq_right (by omega),ite_eq_right (by omega)] at f

theorem splice_masks {h d U t : Nat} (p : 0<h) (g : Gap h d) (e : 2 ∣ h)
    (u : U<t) (a n N : Nat) (js : List Nat) (L : js.length≤N) :
    -allow N≤tally (compare (splice U) h d t js) a n ∧
    tally (compare (splice U) h d t js) a n≤allow N := by
  have m (i : Nat) : mask (splice U) js (t+i*h)=mask word js (t+i*h) := by
    clear L
    induction js with
    | nil => rfl
    | cons j js ih => rw [mask,mask,ih,splice,ite_eq_right (by omega)]
  have v : compare (splice U) h d t js=compare word h d t js := by
    funext i
    unfold compare
    rw [m]
  rw [v]
  exact bounded_masks p g e t a n N js L

/-- Each fixed prefix survives every sufficiently deep true-clock test,
still measured against the singleton reference diagonal. -/
theorem deep {h d U t : Nat} (p : 0<h) (g : Gap h d) (e : 2^(U+1) ∣ h)
    (u : d≤t) (a n N : Nat) (js : List Nat) (L : js.length≤N) :
    -allow N≤tally (compare (splice U) h d t js) a n ∧
    tally (compare (splice U) h d t js) a n≤allow N := by
  obtain ⟨j,c,_,w,_⟩ := transfer p e
  have eq := Clocks.unique g w
  exact splice_masks p g (Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) e)
    (by omega) a n N js L

private theorem cone {x y : Int → Bool} {p : Int}
    (e : ∀ z, p≤z → x z=y z) (t : Nat) :
    ∀ z, p+t≤z → evol x t z=evol y t z := by
  induction t with
  | zero => simpa [evol]
  | succ t ih =>
    intro z b
    rw [evol,evol,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]

/-- Finite seeds for any horizon. All modifications are strictly west
of -U. The singleton's first U+1 right diagonals survive forever. -/
theorem finite_copy (U W : Nat) :
    ∃ x : Int → Bool, (∀ z : Int, z< -(W:Int) ∨ -(U:Int)≤z → x z=cell 0 z) ∧
      (∀ j t : Nat, j≤U → evol x t ((t:Int)-j)=R j t) ∧
      ∀ t, t≤W → evol x t 0=splice U t := by
  let y := conf (cell 0) (splice U)
  have h := realize (cell 0) (splice U)
  have g : ∀ z : Int, 0≤z → y z=cell 0 z := by
    intro z p
    by_cases q : z=0
    · subst z
      have b : y 0=splice U 0 := h.2 0
      rw [b,splice,ite_eq_left (by omega)]
      rfl
    exact h.1 z (by omega)
  have pre : HalfAge.Before 0 (U+1) y := by
    intro t b
    rw [Nat.zero_add]
    exact (h.2 t).trans (ite_eq_left (by omega))
  have v := HalfAge.recover g pre
  let x := fun z : Int => if z< -(W:Int) then cell 0 z else y z
  have a (z : Int) (e : z< -(W:Int) ∨ -(U:Int)≤z) : x z=cell 0 z := by
    unfold x
    split
    · rfl
    exact v z (by omega)
  refine ⟨x,a,fun j t c => ?_,fun t b => ?_⟩
  · have k := (HalfAge.shadow (B:=0) (p:= -((U+1:Nat):Int)) (x:=x)
      (fun z f => a z (by omega)) t).1 ((t:Int)-j) (by omega)
    rw [Nat.zero_add] at k
    exact k
  · have z : ∀ p : Int, -(W:Int)≤p → x p=y p := by
      intro p f
      unfold x
      rw [ite_eq_right (by omega)]
    exact (cone z t 0 (by omega)).trans (h.2 t)

end Ruliology.CellularAutomata.Rule30Orbit.Dense

namespace Ruliology.CellularAutomata.Rule30Orbit.SparseLine
open Rule30Jen Rule30Diagonals Clocks Balance Sparse SparseX
set_option maxHeartbeats 2200000

private theorem front (f : Nat → Int) (a n : Nat) :
    tally f a (n+1)=f a + tally f (a+1) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,tally,show a+1+n=a+(n+1) by omega,Int.add_assoc]

private theorem first (h t : Nat) (f : Nat → Int) (a n : Nat) :
    tally (weight h t f) a n=0 ∨
    ∃ i, a≤i ∧ i<a+n ∧ hit h t i=true ∧
      (∀ j, a≤j → j<i → hit h t j=false) ∧
      tally (weight h t f) a n=tally (weight h t f) i (a+n-i) := by
  induction n generalizing a with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases h0 : hit h t a with
    | true =>
      exact Or.inr ⟨a,by omega,by omega,h0,by intros;omega,by rw [Nat.add_sub_cancel_left]⟩
    | false =>
      rw [front,show weight h t f a=0 from by simp [weight,h0],Int.zero_add]
      rcases ih (a+1) with e|⟨i,l,u,g,b,q⟩
      · exact Or.inl e
      refine Or.inr ⟨i,by omega,by omega,g,?_,?_⟩
      · intro j b' k
        by_cases p : j=a
        · rwa [p]
        exact b _ (by omega) k
      · rw [show a+(n+1)=a+1+n by omega];exact q

private theorem clean_sum {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n : Nat) (cl : Clean h t a) :
    -1≤tally (weight h t f) a n ∧ tally (weight h t f) a n≤1 := by
  rcases first h t f a n with e|⟨i,l,b,g,_,q⟩
  · omega
  have := cancel p cl z (a+n-i) i l g
  have := unit i
  omega

private theorem one_sum {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n : Nat) (pos : 1≤a) :
    -2≤tally (weight h t f) a n ∧ tally (weight h t f) a n≤2 := by
  rcases first h t f a n with e|⟨i,l,b,g,_,q⟩
  · omega
  have cl := clean_after p (by omega) g
  have w := clean_sum p z unit (i+1) (a+n-i-1) cl
  rw [q,show a+n-i=(a+n-i-1)+1 by omega,front,
    show weight h t f i=f i from by simp [weight,g]]
  have := unit i
  omega

private theorem same {f g : Nat → Int} (a n : Nat)
    (p : ∀ j, a≤j → j<a+n → f j=g j) : tally f a n=tally g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,p (a+n) (by omega) (by omega),ih (fun j l b => p j l (by omega))]

private theorem update (h t j : Nat) (f : Nat → Int) (js : List Nat) (a n : Nat) :
    tally (mix h t f (j::js)) a n =
    tally (mix h t f js) a n-2*tally (weight h (t+j) (mix h t f js)) a n := by
  have at_i (i : Nat) : mix h t f (j::js) i =
      mix h t f js i-2*weight h (t+j) (mix h t f js) i := by
    unfold weight hit mix
    rw [parity,show t+j+i*h=t+i*h+j by omega]
    cases mark (t+i*h+j) <;> cases parity js (t+i*h) <;> simp <;> omega
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,tally,tally,at_i];omega


theorem apart {i j : Nat} (s : slot i < slot j) : 2*slot i < slot j := by
  have l : i<j := by
    apply Nat.lt_of_not_ge
    intro n
    have := mono n
    omega
  have := mono (show i+1≤j from l)
  have := grows i
  omega

/-- Once offset j has hit a mark, future hits at j are isolated from
all smaller nonnegative offsets, jointly. -/
theorem alone {h t j i : Nat} (p : 0<h)
    (e : hit h (t+j) i=true) {r : Nat} (v : i<r)
    (w : hit h (t+j) r=true) (ks : List Nat) (bd : ∀ k∈ks, k<j) :
    parity ks (t+r*h)=false := by
  obtain ⟨b,f⟩ := (marked _).mp e
  obtain ⟨d,g⟩ := (marked _).mp w
  have u := Nat.mul_lt_mul_of_pos_right v p
  have u' := apart (show slot b<slot d by omega)
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have lb := bd k (by simp)
    have no : mark (t+r*h+k)=false := by
      cases h0 : mark (t+r*h+k) with
      | false => rfl
      | true =>
        obtain ⟨a,y⟩ := (marked _).mp h0
        have := apart (show slot a<slot d by omega)
        omega
    rw [parity,no,ih (fun z q => bd z (by simp [q]))]
    rfl

theorem correction {h t j : Nat} {f : Nat → Int} (ks : List Nat)
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (e : ∀ k∈ks, k<j) (a n : Nat) :
    let A := tally (weight h (t+j) (mix h t f ks)) a n;
    -3≤A ∧ A≤3 := by
  dsimp only
  rcases first h (t+j) (mix h t f ks) a n with q|⟨i,l,b,g,_,q⟩
  · omega
  rw [q,show a+n-i=(a+n-i-1)+1 by omega,front]
  have u : -1≤weight h (t+j) (mix h t f ks) i ∧
      weight h (t+j) (mix h t f ks) i≤1 := by
    have := unit i
    unfold weight mix
    rw [g,ite_eq_left rfl]
    split <;> omega
  have eq : ∀ r, i+1≤r → weight h (t+j) (mix h t f ks) r=weight h (t+j) f r := by
    intro r l'
    unfold weight mix
    cases v : hit h (t+j) r with
    | false => simp
    | true => simp [alone p g l' v ks e]
  rw [same (f:=weight h (t+j) (mix h t f ks)) (g:=weight h (t+j) f) (i+1)
    (a+n-i-1) (fun r s _ => eq r s)]
  have := one_sum (t:=t+j) p z unit (i+1) (a+n-i-1) (by omega)
  omega

private theorem peel {j : Nat} {js : List Nat} (e : j∈js) (v : Nat) :
    parity js v=xor (mark (v+j)) (parity (js.erase j) v) := by
  induction js with
  | nil => simp at e
  | cons k ks ih =>
    by_cases s : k=j
    · subst k
      simp [parity]
    have u : j∈ks := by simp [Ne.symm s] at e;exact e
    rw [List.erase_cons_tail (by simp [s]),parity,parity,ih u]
    cases mark (v+j) <;> cases mark (v+k) <;> cases parity (ks.erase j) v <;> rfl

theorem linear {h t : Nat} {f : Nat → Int}
    (p : 0<h) (z : ∀ i, f (i+1)= -f i) (unit : ∀ i, -1≤f i ∧ f i≤1)
    (a n N : Nat) (js : List Nat) (L : js.length≤N) :
    -(1+6*(N:Int)) ≤ tally (mix h t f js) a n ∧ tally (mix h t f js) a n≤1+6*(N:Int) := by
  have b0 := bounded (q:=1) unit z a n
  induction N generalizing js with
  | zero =>
    have e : js=[] := List.eq_nil_of_length_eq_zero (by omega)
    have u : mix h t f js=f := by funext i;simp [e,mix,parity]
    rw [u]
    omega
  | succ N ih =>
    by_cases w : js=[]
    · subst js
      have := ih [] (by simp)
      omega
    let j := js.max w
    have m : j∈js := List.max_mem w
    let ks := js.erase j
    have q : ks.length≤N := by
      unfold ks
      rw [List.length_erase_of_mem m]
      omega
    by_cases b : j∈ks
    · have g : mix h t f js=mix h t f (ks.erase j) := by
        funext i
        unfold mix
        have y := peel m (t+i*h)
        change parity js _=xor _ (parity ks _) at y
        rw [y,peel b]
        simp
      rw [g]
      have := ih (ks.erase j) (Nat.le_trans List.length_erase_le q)
      omega
    have low : ∀ k∈ks, k<j := by
      intro k l
      have upper : k≤j := List.le_max_of_mem (List.mem_of_mem_erase l)
      have ne : k≠j := fun v => b (v ▸ l)
      omega
    have g : mix h t f js=mix h t f (j::ks) := by
      funext i
      unfold mix
      rw [peel m,parity]
    rw [g,update]
    have := ih ks q
    have := correction (t:=t) ks p z unit low a n
    omega
theorem discrepancy {h d : Nat} (p : 0<h) (g : Gap h d) (t a n N : Nat)
    (js : List Nat) (L : js.length≤N) :
    -(1+6*(N:Int)) ≤ tally (SparseX.score h d t js) a n ∧ tally (SparseX.score h d t js) a n≤(1+6*(N:Int)) := by
  let f := fun i => sign (R d (t+i*h)) false
  have z (i : Nat) : f (i+1)= -f i := by
    have k : R d (t+i*h+h)= !R d (t+i*h) := by simpa using toggle p g 0 (t+i*h)
    unfold f
    rw [Nat.succ_mul,←Nat.add_assoc,k]
    cases R d (t+i*h) <;> decide
  have unit (i : Nat) : -1≤f i ∧ f i≤1 := by unfold f sign;split <;> omega
  have e : SparseX.score h d t js=mix h t f js := by
    funext i
    unfold SparseX.score mix f
    cases R d (t+i*h) <;> cases parity js (t+i*h) <;> decide
  rw [e]
  exact linear p z unit a n N js L

end Ruliology.CellularAutomata.Rule30Orbit.SparseLine

namespace Ruliology.CellularAutomata.Rule30Orbit.Independence
open Rule30Jen Rule30Prize Balance Clocks SparseX Forcing Regular

private theorem single (w : Nat → Bool) (h d u : Nat) :
    Dense.compare w h d u [0]=Forcing.read w h d u := by
  funext i
  simp [Dense.compare, Dense.mask, Forcing.read]

private theorem orient (w : Nat → Bool) (h d u : Nat) (s : Bool) (n : Nat) :
    tally (signed w h d u s) 0 n=
      if s then tally (Forcing.read w h d u) 0 n else -tally (Forcing.read w h d u) 0 n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,ih,tally]
    cases s <;> simp [signed] <;> omega

theorem dense (U : Nat) : ¬Pattern (Dense.splice U) := by
  intro e
  obtain ⟨h,d,u,B,b,p,v,g,l,r,z⟩ := e (U+1)
  obtain ⟨s,_,q⟩ := linear p g r z
  have pos := q 0 4
  have small := Dense.deep p g v l 0 (2*(4*B)) 1 [0] (by decide)
  rw [single] at small
  rw [Nat.mul_zero,orient] at pos
  have a : allow 1=7 := by decide
  rw [a] at small
  split at pos <;> omega

theorem left (U : Nat) : ¬EventuallyPeriodic (Dense.splice U) ∧
    (¬∃ P T : Nat, 0<P ∧ Echoes (Dense.splice U) P T) ∧ ¬Pattern (Dense.splice U) :=
  ⟨Dense.splice_not_ep U,
    Or.resolve_right ((equivalence _).mp (Dense.splice_not_ep U)) (dense U),dense U⟩

theorem right : ¬EventuallyPeriodic Decoy.word ∧ Echoes Decoy.word 5 2 ∧ Pattern Decoy.word :=
  ⟨Decoy.not_ep,Decoy.pass,
    pattern (by decide : 0<5) (ladders (T:=2) (by decide) Decoy.pass) Decoy.not_ep⟩

end Ruliology.CellularAutomata.Rule30Orbit.Independence

namespace Ruliology.CellularAutomata.Rule30Orbit.Paired
open Rule30Jen Rule30Prize Rule30Diagonals Clocks Balance
set_option maxHeartbeats 1600000

def Repeats (f : Nat → Bool) (h : Nat) := ∃ T, ∀ i, T≤i → f (i+h)=f i
def Recurrent (f : Nat → Bool) (h r : Nat) (b : Bool) :=
    ∀ T, ∃ i, T≤i ∧ i%(2*h)=r ∧ f i=b ∧ f (i+h)= !b

private theorem stamp {f : Nat → Bool} {h : Nat} (p : 0<h)
    (n : ¬Repeats f h) : ∃ r b, Recurrent f h r b := by
  apply Classical.byContradiction
  intro no
  have absent (r : Nat) (b : Bool) : ∃ T, ∀ i, T≤i → i%(2*h)=r → f i=b → f (i+h)=f i := by
    apply Classical.byContradiction
    intro un
    apply no
    refine ⟨r,b,fun T => ?_⟩
    apply Classical.byContradiction
    intro v
    apply un
    refine ⟨T,fun i l u e => ?_⟩
    have g : f (i+h)≠ !b := fun k => v ⟨_,l,u,e,k⟩
    rw [e]
    cases b <;> cases z : f (i+h) <;> simp_all
  have cap (k : Nat) : ∃ T, ∀ i, T≤i → i%(2*h)<k → f (i+h)=f i := by
    induction k with
    | zero => exact ⟨0,by intros;omega⟩
    | succ k ih =>
      obtain ⟨T,q⟩ := ih
      obtain ⟨U,a⟩ := absent k false
      obtain ⟨V,b⟩ := absent k true
      refine ⟨T+U+V,fun i u t => ?_⟩
      by_cases c : i%(2*h)<k
      · exact q _ (by omega) c
      cases z : f i
      · exact (a _ (by omega) (by omega) z).trans z
      · exact (b _ (by omega) (by omega) z).trans z
  obtain ⟨T,q⟩ := cap (2*h)
  exact n ⟨T,fun i l => q _ l (Nat.mod_lt _ (by omega))⟩

private theorem jump {h i j : Nat} (s : i<j) (m : i%(2*h)=j%(2*h)) :
    ∃ k, j=i+h+(2*k+1)*h := by
  have a := Nat.mod_add_div i (2*h)
  have b := Nat.mod_add_div j (2*h)
  have c := Nat.lt_of_mul_lt_mul_left (show 2*h*(i/(2*h))<2*h*(j/(2*h)) by omega)
  let k := j/(2*h)-i/(2*h)-1
  have u : j/(2*h)=i/(2*h)+(k+1) := by unfold k;omega
  rw [u,Nat.mul_add,Nat.mul_succ] at b
  refine ⟨k,?_⟩
  have e : 2*h*k=2*k*h := by rw [Nat.mul_right_comm]
  rw [Nat.succ_mul]
  omega

def Grid (h : Nat) (u : Nat → Nat) :=
    ∀ i, ∃ k, u (i+1)=u i+h+(2*k+1)*h

def Full (f : Nat → Bool) (h d : Nat) :=
    ∀ T, ∃ u : Nat → Nat, T≤u 0 ∧ Grid h u ∧
      ∃ z : Int, (z=1 ∨ z= -1) ∧ ∀ i,
        sign (R d (u i)) (f (u i))=z ∧ sign (R d (u i+h)) (f (u i+h))=z

/-- Every failure of a *fixed* lag to be a final period yields a
saturated infinite sequence of disjoint sample pairs. -/
theorem classify {f : Nat → Bool} {h d : Nat} (p : 0<h) (g : Gap h d) :
    ¬Repeats f h ↔ Full f h d := by
  have flip (t : Nat) : R d (t+h)= !R d t := by simpa using toggle p g 0 t
  constructor
  · intro n T
    obtain ⟨r,b,a⟩ := stamp p n
    let choose := fun k => Classical.choose (a k)
    have spec (k : Nat) : k≤choose k ∧ choose k%(2*h)=r ∧
        f (choose k)=b ∧ f (choose k+h)= !b := Classical.choose_spec (a k)
    let u : Nat → Nat := Nat.rec (choose T) (fun _ last => choose (last+1))
    have info (i : Nat) : u i%(2*h)=r ∧ f (u i)=b ∧ f (u i+h)= !b := by
      cases i with
      | zero => exact (spec T).2
      | succ i => exact (spec (u i+1)).2
    have w : Grid h u := fun i => jump (show u i<u (i+1) from (spec (u i+1)).1)
      ((info i).1.trans (info (i+1)).1.symm)
    have eq (i : Nat) : R d (u i)=R d (u 0) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        obtain ⟨k,e⟩ := w i
        rw [e,toggle p g,flip,ih]
        simp
    refine ⟨u,(spec T).1,w,sign (R d (u 0)) b,by unfold sign;split <;> simp,fun i => ?_⟩
    rw [(info i).2.1,(info i).2.2,flip,eq]
    exact ⟨rfl,(show ∀ a b : Bool, sign (!a) (!b)=sign a b by decide) _ _⟩
  · rintro full ⟨T,a⟩
    obtain ⟨u,l,_,z,_,w⟩ := full T
    have q := (w 0).1.trans (w 0).2.symm
    rw [a _ l,flip] at q
    exact (show ∀ a b : Bool, sign a b≠sign (!a) b by decide) _ _ q

theorem equivalence : Problem1 ↔ ∀ m, ∃ d, Gap (Factor.fac m) d ∧ Full center (Factor.fac m) d := by
  constructor
  · intro a m
    have p := Factor.positive m
    obtain ⟨d,_,_,g,_⟩ := transfer (n:=0) p (by simp)
    exact ⟨d,g,(classify p g).mp fun ⟨T,h⟩ => a ⟨T,_,p,h⟩⟩
  · rintro a ⟨T,P,p,b⟩
    obtain ⟨d,g,k⟩ := a P
    obtain ⟨m,r⟩ := Factor.divisible p (Nat.le_refl _)
    apply (classify (Factor.positive _) g).mpr k
    refine ⟨T,fun i l => ?_⟩
    rw [r,Nat.mul_comm P]
    exact periodic_mul b _ _ l

end Ruliology.CellularAutomata.Rule30Orbit.Paired

namespace Ruliology.CellularAutomata.Rule30Orbit.Paired
open Rule30Jen Rule30Prize Rule30Diagonals Clocks Balance Sight
set_option maxHeartbeats 1600000

def Joint (h d : Nat) := ∀ T, ∃ u : Nat → Nat, T≤u 0 ∧ Grid h u ∧
  ∃ z w : Int, ∀ i,
    center (u i)=false ∧ center (u i+h)=false ∧
    sign (R d (u i)) (a (u i))=z ∧ sign (R d (u i+h)) (a (u i+h))=z ∧
    sign (R d (u i)) (e (u i))=w ∧ sign (R d (u i+h)) (e (u i+h))=w

private theorem signs : ∀ x y j b c f : Bool,
    sign j x=sign (!j) y → rule x b c=rule y b f →
    b=false ∧ sign j c=(if rule x b c then -sign j x else sign j x) ∧
      sign (!j) f=(if rule x b c then -sign j x else sign j x) := by decide

theorem neighboring {h d : Nat} (p : 0<h) (g : Gap h d) (r : Repeats center h) :
    Joint h d := by
  obtain ⟨S,m⟩ := r
  have na : ¬ Repeats a h := by
    rintro ⟨T,u⟩
    exact jen (-1) 0 (by decide) ⟨⟨T,h,p,u⟩,⟨S,h,p,m⟩⟩
  intro T
  obtain ⟨u,v,k,z,_,b⟩ := (classify p g).mp na (S+T)
  have same (i : Nat) : S≤u i ∧ center (u i+1)=center (u 0+1) := by
    induction i with
    | zero => exact ⟨by omega,rfl⟩
    | succ i ih =>
      obtain ⟨j,l⟩ := k i
      constructor
      · omega
      rw [show u (i+1)+1=u i+1+(2*j+2)*h by rw [l,Nat.succ_mul (2*j+1)];omega,
        periodic_mul m _ _ (by omega),ih.2]
  refine ⟨u,by omega,k,z,if center (u 0+1) then -z else z,fun i => ?_⟩
  have sl := (same i).1
  have flip : R d (u i+h)= !R d (u i) := by simpa using toggle p g 0 (u i)
  have rel : rule (a (u i)) (center (u i)) (e (u i))=
      rule (a (u i+h)) (center (u i)) (e (u i+h)) := by
    have r := m (u i+1) (by omega)
    rw [show u i+1+h=u i+h+1 by omega,feed,feed,m _ sl] at r
    exact r.symm
  have s := (b i).1.trans (b i).2.symm
  rw [flip] at s
  have w := signs _ _ _ _ _ _ s rel
  rw [←feed,(same i).2,(b i).1] at w
  exact ⟨w.1,(m _ sl).trans w.1,(b i).1,(b i).2,w.2.1,by rw [flip];exact w.2.2⟩

/-- At every possible lag the singleton either exhibits unbounded
signed center doublets, or its neighbors exhibit them simultaneously
through white center phases. -/
theorem alternative {h d : Nat} (p : 0<h) (g : Gap h d) :
    Full center h d ∨ Joint h d := by
  by_cases r : Repeats center h
  · exact .inr (neighboring p g r)
  · exact .inl ((classify p g).mp r)

end Ruliology.CellularAutomata.Rule30Orbit.Paired
