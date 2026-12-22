module

public import Ruliology.CellularAutomata.Rule30Orbit.Landings

/-!
# Rule 30 orbit comparisons — Resets

Analyze short returns to western white residues. Propagate the forced
eastern values at multiples of a hypothetical period through the local rule.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Sight
open Rule30Jen Rule30Prize Black
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def a (t : Nat) := orbit t 1
def e (t : Nat) := cell t 1
def code (b c d f g : Bool) : Nat :=
  b.toNat + 2*c.toNat + 4*d.toNat + 8*f.toNat + 16*g.toNat
def mem (m : Nat) (b c d f g : Bool) : Prop :=
  m.testBit (code b c d f g) = true
instance (m : Nat) (b c d f g : Bool) : Decidable (mem m b c d f g) :=
  inferInstanceAs (Decidable (m.testBit (code b c d f g) = true))
def inside (m t : Nat) := mem m (center t) (e t) (cell t 2) (cell t 3) (cell t 4)

private theorem hop {u : Bool} {m n t : Nat} (s : inside m t) (i : a t=u)
    (check : ∀ b c d f g h : Bool, mem m b c d f g →
      mem n (rule u b c) (rule b c d) (rule c d f) (rule d f g) (rule f g h)) :
    inside n (t+1) := by
  subst u
  exact check _ _ _ _ _ (cell t 5) s

private theorem start (t : Nat) : inside 4294967295 t :=
  (show ∀ b c d f g : Bool, mem 4294967295 b c d f g by decide +kernel) _ _ _ _ _

private theorem edge1 {t : Nat} (s : inside 4294967295 t) (i : a t=true) :
    inside 4158125527 (t+1) := hop s i (by decide +kernel)
private theorem edge11 {t : Nat} (s : inside 4158125527 t) (i : a t=true) :
    inside 3889685975 (t+1) := hop s i (by decide +kernel)
private theorem edge111 {t : Nat} (s : inside 3889685975 t) (i : a t=true) :
    inside 3889685847 (t+1) := hop s i (by decide +kernel)
private theorem edge1111 {t : Nat} (s : inside 3889685847 t) (i : a t=true) :
    inside 3872908375 (t+1) := hop s i (by decide +kernel)
private theorem edge11110 {t : Nat} (s : inside 3872908375 t) (i : a t=false) :
    inside 3387672747 (t+1) := hop s i (by decide +kernel)
private theorem edge11111 {t : Nat} (s : inside 3872908375 t) (i : a t=true) :
    inside 3336029271 (t+1) := hop s i (by decide +kernel)
private theorem edge111101 {t : Nat} (s : inside 3387672747 t) (i : a t=true) :
    inside 387395863 (t+1) := hop s i (by decide +kernel)
private theorem edge111111 {t : Nat} (s : inside 3336029271 t) (i : a t=true) :
    inside 3334980679 (t+1) := hop s i (by decide +kernel)
private theorem edge1111011 {t : Nat} (s : inside 387395863 t) (i : a t=true) :
    inside 3872842966 (t+1) := hop s i (by decide +kernel)
private theorem edge1111111 {t : Nat} (s : inside 3334980679 t) (i : a t=true) :
    inside 1179075655 (t+1) := hop s i (by decide +kernel)
private theorem edge11110111 {t : Nat} (s : inside 3872842966 t) (i : a t=true) :
    inside 3319121237 (t+1) := hop s i (by decide +kernel)
private theorem edge11111111 {t : Nat} (s : inside 1179075655 t) (i : a t=true) :
    inside 1179010118 (t+1) := hop s i (by decide +kernel)
private theorem edge111101111 {t : Nat} (s : inside 3319121237 t) (i : a t=true) :
    inside 3871843399 (t+1) := hop s i (by decide +kernel)
private theorem edge1111011111 {t : Nat} (s : inside 3871843399 t) (i : a t=true) :
    inside 1180124247 (t+1) := hop s i (by decide +kernel)
private theorem edge11110111111 {t : Nat} (s : inside 1180124247 t) (i : a t=true) :
    inside 3334915142 (t+1) := hop s i (by decide +kernel)

private theorem reach11111111 (t : Nat) (w : ∀ k, k<8 → a (t+k)=true) :
    inside 1179010118 (t+8) := by
  have s0 := start t
  have s1 := edge1 s0 (w 0 (by decide))
  have s2 := edge11 s1 (w 1 (by decide))
  have s3 := edge111 s2 (w 2 (by decide))
  have s4 := edge1111 s3 (w 3 (by decide))
  have s5 := edge11111 s4 (w 4 (by decide))
  have s6 := edge111111 s5 (w 5 (by decide))
  have s7 := edge1111111 s6 (w 6 (by decide))
  have s8 := edge11111111 s7 (w 7 (by decide))
  exact s8

private theorem reach11110111111 (t : Nat) (w : ∀ k, k<11 → a (t+k)=decide (k≠4)) :
    inside 3334915142 (t+11) := by
  have s0 := start t
  have s1 := edge1 s0 (w 0 (by decide))
  have s2 := edge11 s1 (w 1 (by decide))
  have s3 := edge111 s2 (w 2 (by decide))
  have s4 := edge1111 s3 (w 3 (by decide))
  have s5 := edge11110 s4 (w 4 (by decide))
  have s6 := edge111101 s5 (w 5 (by decide))
  have s7 := edge1111011 s6 (w 6 (by decide))
  have s8 := edge11110111 s7 (w 7 (by decide))
  have s9 := edge111101111 s8 (w 8 (by decide))
  have s10 := edge1111011111 s9 (w 9 (by decide))
  have s11 := edge11110111111 s10 (w 10 (by decide))
  exact s11

private theorem reach11110111 (t : Nat) (w : ∀ k, k<8 → a (t+k)=decide (k≠4)) :
    inside 3319121237 (t+8) := by
  have s0 := start t
  have s1 := edge1 s0 (w 0 (by decide))
  have s2 := edge11 s1 (w 1 (by decide))
  have s3 := edge111 s2 (w 2 (by decide))
  have s4 := edge1111 s3 (w 3 (by decide))
  have s5 := edge11110 s4 (w 4 (by decide))
  have s6 := edge111101 s5 (w 5 (by decide))
  have s7 := edge1111011 s6 (w 6 (by decide))
  have s8 := edge11110111 s7 (w 7 (by decide))
  exact s8

private theorem reach1111111 (t : Nat) (w : ∀ k, k<7 → a (t+k)=true) :
    inside 1179075655 (t+7) := by
  have s0 := start t
  have s1 := edge1 s0 (w 0 (by decide))
  have s2 := edge11 s1 (w 1 (by decide))
  have s3 := edge111 s2 (w 2 (by decide))
  have s4 := edge1111 s3 (w 3 (by decide))
  have s5 := edge11111 s4 (w 4 (by decide))
  have s6 := edge111111 s5 (w 5 (by decide))
  have s7 := edge1111111 s6 (w 6 (by decide))
  exact s7

theorem read8 (t : Nat) (w : ∀ k, k<8 → a (t+k)=true) (c : center (t+8)=false) :
    e (t+8)=true := by
  have test : ∀ b x y z u : Bool, mem 1179010118 b x y z u → b=false → x=true := by decide +kernel
  exact test _ _ _ _ _ (reach11111111 t w) c

theorem read7 (t : Nat) (w : ∀ k, k<11 → a (t+k)=decide (k≠4))
    (c : center (t+11)=false) : e (t+11)=true := by
  have test : ∀ b x y z u : Bool, mem 3334915142 b x y z u → b=false → x=true := by decide +kernel
  exact test _ _ _ _ _ (reach11110111111 t w) c

theorem read5 (t : Nat) (w : ∀ k, k<9 → a (t+k)=decide (k≠4))
    (c : center (t+9)=false) : e (t+9)= !(center (t+8)) := by
  have test : ∀ b x y z u : Bool, mem 3319121237 b x y z u → rule true b x=false →
      rule b x y= !b := by decide +kernel
  have h := test _ _ _ _ _ (reach11110111 t fun k hk => w k (by omega))
  have r : a (t+8)=true := w 8 (by decide)
  rw [←r] at h
  exact h c


theorem feed (t : Nat) : center (t+1) = rule (a t) (center t) (e t) := rfl

def out (l m n x : Bool) : Bool × Bool × Bool :=
  let u := rule l false x
  let v := rule m u x
  (u,v,rule n v (xor u x))

theorem look (t : Nat) (w : ∀ k, k<7 → a (t+k)=true) (c : center (t+7)=false) :
    (center (t+8),center (t+9),center (t+10)) =
       out (a (t+7)) (a (t+8)) (a (t+9)) (e (t+7)) := by
  have tab : ∀ b x y z u : Bool, mem 1179075655 b x y z u → b=false →
    rule b x y=x ∧ (rule b x y || rule x y z) = x := by decide +kernel
  obtain ⟨p,q⟩ := tab _ _ _ _ _ (reach1111111 t w) c
  have e1 : e (t+8)=e (t+7) := p
  have e2 : e (t+9)=xor (center (t+8)) (e (t+7)) := congrArg (xor (center (t+8))) q
  rw [feed (t+9),e2,feed (t+8),e1,feed (t+7),c]
  rfl

theorem delay (i j : Nat)
    (wi : ∀ k, k<7 → a (i+k)=true) (wj : ∀ k, k<7 → a (j+k)=true)
    (ci : center (i+7)=false) (cj : center (j+7)=false)
    (ai : a (i+7)=false) (bi : a (i+8)=true) (di : a (i+9)=true) (aj : a (j+7)=true)
    (same : ∀ k, 8≤k → k≤10 → center (i+k)=center (j+k)) :
    (a (j+8)=false ∧ center (j+8)=false ∧ center (j+9)=true) ∨
    (a (j+8)=true ∧ a (j+9)=false ∧ center (j+8)=true ∧
     center (j+9)=false ∧ center (j+10)=true) := by
  have tab : ∀ x m n y : Bool, out false true true x=out true m n y →
      (m=false ∧ (out true m n y).1=false ∧ (out true m n y).2.1=true) ∨
      (m=true ∧ n=false ∧ (out true m n y).1=true ∧
       (out true m n y).2.1=false ∧ (out true m n y).2.2=true) := by decide
  have h := look i wi ci
  have g := look j wj cj
  rw [same 8 (by decide) (by decide),same 9 (by decide) (by decide),same 10 (by decide) (by decide),ai,bi,di] at h
  rw [aj] at g
  have r := tab _ _ _ _ (h.symm.trans g)
  rw [←g] at r
  exact r



theorem rest9 (t : Nat) (w : ∀ k, k<9 → a (t+k)=true) : center (t+9)=false := by
  have s := reach11111111 t (fun k h => w _ (by omega))
  have h : ∀ b x y z u : Bool, mem 1179010118 b x y z u → rule true b x=false := by decide +kernel
  rw [feed (t+8),w 8 (by decide)]
  exact h _ _ _ _ _ s

end Ruliology.CellularAutomata.Rule30Orbit.Sight

namespace Ruliology.CellularAutomata.Rule30Orbit.Escape
open Rule30Jen Rule30Prize Black Sight
set_option maxHeartbeats 2000000

def shortDist (d : Nat) := (1≤d ∧ d≤4) ∨ d=6

def Far (T : Nat) := ∀ i j, T≤i → i<j → a i=false → a j=false → ¬shortDist (j-i)
def Gap (i g : Nat) := a i=false ∧ (∀ k, 0<k → k<g → a (i+k)=true) ∧
  allWhite orbit (i+g)

def Double (i j : Nat) :=
  Gap i 8 ∧ ((Gap j 9 ∧ center (i+9)=false ∧ center (j+10)=true) ∨
    (Gap j 10 ∧ center (i+9)=true ∧ center (j+11)=true))

private theorem away {T i j : Nat} (f : Far T) (h : T≤i) (p : i<j)
    (d : shortDist (j-i)) (z : a j=false) : a i=true := by
  cases e : a i with
  | false => exact False.elim (f i j h p e z d)
  | true => rfl

private theorem after {T i j : Nat} (f : Far T) (h : T≤i) (p : i<j)
    (d : shortDist (j-i)) (z : a i=false) : a j=true := by
  cases e : a j with
  | false => exact False.elim (f i j h p z e d)
  | true => rfl

private theorem read {x y : Nat} (c : center x=center y) (next : center (x+1)=center (y+1))
    (p : a x=false) (q : a y=true) : center x=false ∧ center y=false ∧ e x≠e y := by
  rw [feed,feed,p,q,c] at next
  have u : ∀ b d f : Bool, rule false b d=rule true b f → b=false ∧ d≠f := by decide
  rw [c]
  have g := u _ _ _ next
  exact ⟨g.1,g⟩

theorem local_pair {T i j : Nat} (f : Far T) (hi : T≤i)
    (same : ∀ k, 10≤k → k≤14 → center (i+k)=center (j+k))
    (hist : ∀ k, k<11 → a (i+k)=a (j+k))
    (p : a (i+11)=false) (q : a (j+11)=true) : Double (i+3) (j+3) := by
  obtain ⟨ci,cj,ne⟩ := read (same 11 (by decide) (by decide)) (same 12 (by decide) (by decide)) p q
  have late (k : Nat) (h : k<11) (d : shortDist (11-k)) : a (i+k)=true :=
    away f (by omega) (by omega) (by unfold shortDist at *;omega) p
  have h6 : a (i+6)=true := by
    cases z : a (i+6) with
    | true => rfl
    | false =>
      exfalso
      have s (k : Nat) (h : k<9) : a (i+2+k)=decide (k≠4) := by
        rw [Nat.add_assoc]
        by_cases m : k=4
        · subst k;exact z
        · rw [decide_eq_true m]
          by_cases l : k<4
          · exact away f (by omega) (by omega) (by unfold shortDist;omega) z
          · exact late _ (by omega) (by unfold shortDist;omega)
      have r (k : Nat) (h : k<9) : a (j+2+k)=decide (k≠4) := by
        rw [Nat.add_assoc,←hist _ (by omega),←Nat.add_assoc]
        exact s k h
      apply ne
      exact (read5 (i+2) s ci).trans
        ((congrArg Bool.not (same 10 (by decide) (by decide))).trans (read5 (j+2) r cj).symm)
  have h4 : a (i+4)=true := by
    cases z : a (i+4) with
    | true => rfl
    | false =>
      exfalso
      have s (k : Nat) (h : k<11) : a (i+k)=decide (k≠4) := by
        by_cases m : k=4
        · subst k;exact z
        · rw [decide_eq_true m]
          by_cases l : k<4
          · exact away f (by omega) (by omega) (by unfold shortDist;omega) z
          by_cases b : k=6
          · subst k;exact h6
          · exact late _ h (by unfold shortDist;omega)
      have r (k : Nat) (h : k<11) : a (j+k)=decide (k≠4) :=
        (hist k h).symm.trans (s k h)
      exact ne ((read7 i s ci).trans (read7 j r cj).symm)
  have wi (k : Nat) (h : k<7) : a (i+4+k)=true := by
    rw [Nat.add_assoc]
    by_cases m : k=0
    · subst k;exact h4
    by_cases b : k=2
    · subst k;exact h6
    exact late _ (by omega) (by unfold shortDist;omega)
  have wj (k : Nat) (h : k<7) : a (j+4+k)=true := by
    rw [Nat.add_assoc,←hist _ (by omega),←Nat.add_assoc]
    exact wi k h
  have z : a (i+3)=false := by
    cases z : a (i+3) with
    | false => rfl
    | true =>
      exfalso
      have s (k : Nat) (h : k<8) : a (i+3+k)=true := by
        cases k with
        | zero => exact z
        | succ k => rw [show i+3+(k+1)=i+4+k by omega];exact wi _ (by omega)
      have r (k : Nat) (h : k<8) : a (j+3+k)=true := by
        rw [Nat.add_assoc,←hist _ (by omega),←Nat.add_assoc];exact s k h
      exact ne ((read8 (i+3) s ci).trans (read8 (j+3) r cj).symm)
  have zi : Gap (i+3) 8 := by
    refine ⟨z,fun k hk hl => ?_,p,ci⟩
    rw [show i+3+k=i+4+(k-1) by omega]
    exact wi _ (by omega)
  have zj : a (j+3)=false := (hist 3 (by decide)).symm.trans z
  have run (k : Nat) (hk : 0<k) (hl : k<9) : a (j+3+k)=true := by
    by_cases m : k=8
    · subst k;exact q
    rw [show j+3+k=j+4+(k-1) by omega]
    exact wj _ (by omega)
  have sync (k : Nat) (g : 8≤k) (h : k≤10) : center (i+4+k)=center (j+4+k) := by
    rw [Nat.add_assoc,Nat.add_assoc];exact same _ (by omega) (by omega)
  have b : a (i+12)=true := after f (by omega) (by omega) (by unfold shortDist;omega) p
  have d : a (i+13)=true := after f (by omega) (by omega) (by unfold shortDist;omega) p
  refine ⟨zi,?_⟩
  rcases delay _ _ wi wj ci cj p b d q sync with ⟨u,v,w⟩ | ⟨u,v,w,r,h⟩
  · exact .inl ⟨⟨zj,run,u,v⟩,(same 12 (by decide) (by decide)).trans v,w⟩
  · right
    refine ⟨⟨zj,?_,v,r⟩,(same 12 (by decide) (by decide)).trans w,h⟩
    intro k hk hl
    by_cases m : k=9
    · subst k;exact u
    exact run k hk (by omega)


private theorem reach {T P i j n : Nat}
    (drive : ∀ t, T≤t → Residues.b (t+P)=Residues.b t)
    (m : Match T P i j) (f : splitAt orbit i j n) :
    (∀ k, k<n → a (i+k)=a (j+k)) ∧ a (i+n)≠a (j+n) := by
  induction n generalizing i j with
  | zero => exact ⟨fun k hk => by omega,split_zero.mp f⟩
  | succ n ih =>
    have r := keep rule_law legal (Residues.same drive m) f
    obtain ⟨v,w⟩ := ih (shift m 1) r
    constructor
    · intro k hk
      cases k with
      | zero => exact f.1 0 (by omega)
      | succ k =>
        rw [show i+(k+1)=i+1+k by omega,show j+(k+1)=j+1+k by omega]
        exact v _ (by omega)
    · rw [show i+(n+1)=i+1+n by omega,show j+(n+1)=j+1+n by omega]
      exact w

/-- The periodicity assumption is on the injection alone. -/
theorem branch {T P : Nat} (hp : 0<P)
    (drive : ∀ t, T≤t → Residues.b (t+P)=Residues.b t) (n : Nat) :
    ∃ i j, Match T P i j ∧ i≠j ∧ max i j < 2*(T+2^n*P) ∧
      (∀ k, k<n → a (i+k)=a (j+k)) ∧ a (i+n)=false ∧ a (j+n)=true := by
  obtain ⟨u,v,d,g,h,r,x,y,l,z,f⟩ := Depth.deep T P n hp
  have m : Match T P u v := ⟨g,by omega,x.trans y.symm⟩
  obtain ⟨same,ne⟩ := reach drive m ((fork_iff _ _ _).mp f)
  let k := d-n
  have e : k+n=d := by dsimp [k];omega
  have base (s : Nat) (hs : s<n) : a (u+k+s)=a (v+k+s) := by
    rw [Nat.add_assoc,Nat.add_assoc]
    exact same _ (by omega)
  have b : a (u+k+n)≠a (v+k+n) := by
    rw [Nat.add_assoc,Nat.add_assoc,e];exact ne
  have p := shift m k
  cases t : a (u+k+n) <;> cases w : a (v+k+n)
  · exact False.elim (b (t.trans w.symm))
  · exact ⟨_,_,p,by omega,by omega,base,t,w⟩
  · exact ⟨v+k,u+k,⟨p.2.1,p.1,p.2.2.symm⟩,by omega,by omega,
      fun s hs => (base s hs).symm,w,t⟩
  · exact False.elim (b (t.trans w.symm))

/-- An exact consequence for every lag modulus on which the injection repeats.
Only five center samples need comparing, including the preceding sample. -/
theorem alternative {T P : Nat} (hp : 0<P)
    (drive : ∀ t, T≤t → Residues.b (t+P)=Residues.b t) (f : Far T) :
    ∃ i j, Match T P i j ∧ i≠j ∧ max i j < 2*(T+2048*P)+3 ∧
      (Double i j ∨ ∃ k, 7≤k ∧ k≤11 ∧ center (i+k)≠center (j+k)) := by
  obtain ⟨x,y,m,d,r,h,p,q⟩ := branch hp drive 11
  refine ⟨x+3,y+3,shift m 3,by omega,by change max x y < 2*(T+2048*P) at r;omega,?_⟩
  by_cases l : ∃ k, 7≤k ∧ k≤11 ∧ center (x+3+k)≠center (y+3+k)
  · exact .inr l
  left
  apply local_pair f m.1 _ h p q
  intro k k1 k2
  apply Classical.byContradiction
  intro ne
  apply l
  refine ⟨k-3,by omega,by omega,?_⟩
  rw [show x+3+(k-3)=x+k by omega,show y+3+(k-3)=y+k by omega]
  exact ne

end Ruliology.CellularAutomata.Rule30Orbit.Escape

namespace Ruliology.CellularAutomata.Rule30Orbit.Cyclic
open Rule30Jen Rule30Prize Black Sight Escape

/-- The extra hypothesis of a center period only enters here. -/
theorem forced {T P : Nat} (hp : 0<P)
    (per : ∀ t, T≤t → center (t+P)=center t) (f : Far T) :
    ∃ i j, Match T P i j ∧ i≠j ∧ max i j < 2*(T+2048*P)+3 ∧ Double i j := by
  have drive (t : Nat) (ht : T≤t) : Residues.b (t+P)=Residues.b t := by
    change (center (t+P) && center (t+P+1))=(center t && center (t+1))
    rw [per t ht,show t+P+1=t+1+P by omega,per _ (by omega)]
  obtain ⟨i,j,m,r,u,h⟩ := alternative hp drive f
  refine ⟨i,j,m,r,u,?_⟩
  rcases h with g|⟨k,_,_,n⟩
  · exact g
  · exact False.elim (n (Residues.same per (shift m k)))

theorem lift_mod {P Q i j : Nat} (d : Q ∣ P) (h : i%P=j%P) : i%Q=j%Q := by
  rw [←Nat.mod_mod_of_dvd i d,h,Nat.mod_mod_of_dvd _ d]

theorem cofinal (ep : EventuallyPeriodic center) {T : Nat} (f : Far T)
    (Q : Nat) (hq : 0<Q) (N : Nat) :
    ∃ i j, Match N Q i j ∧ i≠j ∧ Double i j := by
  obtain ⟨A,P,hp,per⟩ := ep
  let B := T+A+N
  have l : T≤B ∧ A≤B ∧ N≤B := by dsimp [B];omega
  have s (t : Nat) (ht : B≤t) : center (t+Q*P)=center t := by
    apply Residues.same per
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.add_mul_mod_self_right]
  have g : Far B := fun i j h => f i j (by omega)
  obtain ⟨i,j,⟨a,b,c⟩,r,_,v⟩ := forced (Nat.mul_pos hq hp) s g
  exact ⟨i,j,⟨by omega,by omega,lift_mod (Nat.dvd_mul_right Q P) c⟩,r,v⟩

def Near (T Q : Nat) (d : Nat) := ∃ x y, T≤x ∧ T≤y ∧
  allWhite orbit x ∧ allWhite orbit y ∧ (x+d)%Q=y%Q

theorem near {N Q i j : Nat} (m : Match N Q i j) (g : Double i j) :
    Near N Q 1 ∨ Near N Q 2 := by
  obtain ⟨h,b⟩ := g
  have r := m.1
  have s := m.2.1
  rcases b with ⟨u,_⟩|⟨u,_⟩
  · exact .inl ⟨i+8,j+9,by omega,by omega,h.2.2,u.2.2,(shift m 9).2.2⟩
  · exact .inr ⟨i+8,j+10,by omega,by omega,h.2.2,u.2.2,(shift m 10).2.2⟩

/-- One common offset must work at every modulus and threshold. -/
theorem uniform (ep : EventuallyPeriodic center) {T : Nat} (f : Far T) :
    ∃ d, (d=1 ∨ d=2) ∧ ∀ Q, 0<Q → ∀ N, Near N Q d := by
  have smaller {N Q d R L : Nat} (a : L≤N) (b : R ∣ Q) (g : Near N Q d) :
      Near L R d := by
    obtain ⟨x,y,u,v,r,s,z⟩ := g
    exact ⟨x,y,by omega,by omega,r,s,lift_mod b z⟩
  by_cases ok : ∀ Q, 0<Q → ∀ N, Near N Q 1
  · exact ⟨1,.inl rfl,ok⟩
  refine ⟨2,.inr rfl,?_⟩
  intro Q hq N
  apply Classical.byContradiction
  intro no
  apply ok
  intro R hr L
  obtain ⟨i,j,m,_,g⟩ := cofinal ep f (Q*R) (Nat.mul_pos hq hr) (N+L)
  rcases near m g with z|z
  · exact smaller (by omega) (Nat.dvd_mul_left R Q) z
  · exact False.elim (no (smaller (by omega) (Nat.dvd_mul_right Q R) z))

def Often (d : Nat) := ∀ T, ∃ t, T≤t ∧ a t=false ∧ a (t+d)=false

private theorem collect {L : List Nat} (h : ∀ d∈L, ¬Often d) :
    ∃ T, ∀ d∈L, ∀ t, T≤t → a t=false → a (t+d)≠false := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons d L ih =>
    obtain ⟨T,r⟩ := ih (fun k hk => h k (List.mem_cons_of_mem d hk))
    have u : ∃ S, ∀ t, S≤t → a t=false → a (t+d)≠false := by
      apply Classical.byContradiction
      intro n
      apply h d (by simp)
      intro S
      apply Classical.byContradiction
      intro e
      exact n ⟨S,fun t ht x y => e ⟨t,ht,x,y⟩⟩
    obtain ⟨S,v⟩ := u
    refine ⟨T+S,fun k hk t ht => ?_⟩
    rcases List.mem_cons.mp hk with rfl|l
    · exact v t (by omega)
    · exact r _ l t (by omega)

theorem dichotomy (ep : EventuallyPeriodic center) :
    (∃ d, shortDist d ∧ Often d) ∨
    (∃ d, (d=1 ∨ d=2) ∧ ∀ Q, 0<Q → ∀ N, Near N Q d) := by
  by_cases l : ∃ d, shortDist d ∧ Often d
  · exact .inl l
  right
  have h : ∀ d∈[1,2,3,4,6], ¬Often d := by
    intro d hd z
    apply l
    refine ⟨d,?_,z⟩
    simp at hd
    unfold shortDist
    omega
  obtain ⟨T,k⟩ := collect h
  apply uniform ep (T:=T)
  intro i j g lt u v p
  have r : j-i∈[1,2,3,4,6] := by
    simp
    unfold shortDist at p
    omega
  apply k _ r i g u
  rwa [show i+(j-i)=j by omega]

theorem sieve (ep : EventuallyPeriodic center) :
    ∃ d, shortDist d ∧ ∀ Q, 0<Q → ∀ N, ∃ x y, N≤x ∧ N≤y ∧
      a x=false ∧ a y=false ∧ (x+d)%Q=y%Q := by
  rcases dichotomy ep with ⟨d,h,f⟩|⟨d,h,f⟩
  · refine ⟨d,h,fun Q _ N => ?_⟩
    obtain ⟨t,r,s,u⟩ := f N
    exact ⟨t,t+d,r,by omega,s,u,rfl⟩
  · refine ⟨d,by unfold shortDist;omega,fun Q hq N => ?_⟩
    obtain ⟨x,y,r,s,u,v,m⟩ := f Q hq N
    exact ⟨x,y,r,s,u.1,v.1,m⟩

theorem lattice (ep : EventuallyPeriodic center) {q : Nat} (hq : 0<q) {T : Nat}
    (l : ∀ x y, T≤x → T≤y → a x=false → a y=false → x%q=y%q) : q ∣ 12 := by
  obtain ⟨d,h,f⟩ := sieve ep
  obtain ⟨x,y,r,s,u,v,m⟩ := f q hq T
  have g := l x y r s u v
  have p : d%q=0 := by
    have b : (x+d)%q=(x+0)%q := m.trans g.symm
    have c := congrArg (fun z => (q-x%q+z)%q) b
    have t (w : Nat) : (q-x%q+(x+w)%q)%q=w%q := by
      rw [←Nat.mod_add_mod x q w,Nat.add_mod_mod,←Nat.add_assoc,
        Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt x hq)),Nat.add_mod_left]
    exact (t d).symm.trans (c.trans ((t 0).trans (Nat.zero_mod _)))
  have z : d ∣ 12 := by
    unfold shortDist at h
    have : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero p) z

theorem problem1_of_sparse {T : Nat} (f : Far T)
    (no : ∀ d, d=1 ∨ d=2 → ∃ Q, 0<Q ∧ ∃ N, ¬Near N Q d) : Problem1 := by
  intro ep
  obtain ⟨d,h,v⟩ := uniform ep f
  obtain ⟨Q,k,N,e⟩ := no d h
  exact e (v Q k N)

end Ruliology.CellularAutomata.Rule30Orbit.Cyclic

namespace Ruliology.CellularAutomata.Rule30Orbit.Rise
open Rule30Jen Rule30Prize Black Sight Escape
set_option maxHeartbeats 2200000

def Isolated (T : Nat) := ∀ t, T≤t → Residues.b t=false
def Up (t : Nat) := allWhite orbit t ∧ center (t+1)=true
def Small (g : Nat) := g=2 ∨ g=4 ∨ g=6 ∨ g=8
def Burst (t g : Nat) := Up t ∧ Small g ∧ Gap t g

theorem white {T t : Nat} (b : Isolated T) (l : T≤t) (z : a t=false) :
    center t=false := by
  have p : (center t && center (t+1))=false := b t l
  cases x : center t with
  | false => rfl
  | true =>
    have q : center (t+1)= !(a t) := legal t x
    rw [x,q,z] at p
    contradiction

theorem up_iff {t : Nat} (z : a t=false) (w : center t=false) :
    Up t ↔ e t=true := by
  have j : center (t+1)=e t := by rw [feed,z,w];cases e t <;> rfl
  exact ⟨fun h => j.symm.trans h.2,fun v => ⟨⟨z,w⟩,j.trans v⟩⟩

theorem rest {t : Nat} (c : center t=false) (x : e t=true) (p : a t=true) :
    center (t+1)=false ∧ e (t+1)=true := by
  constructor
  · rw [feed,c,x,p];rfl
  · change rule (center t) (e t) (cell t 2)=true
    rw [c,x];rfl

/-- Without any future rises a black eastern neighbor at a white
center would force the center permanently white. -/
theorem decoder {T : Nat} (none : ∀ t, T≤t → ¬Up t) (s : Nat) (l : T≤s) :
    a s=xor (center (s+1)) (center s) := by
  have avoid (t : Nat) (h : T≤t) (w : center t=false) (r : e t=true) : a t=true := by
    cases z : a t with
    | true => rfl
    | false => exact False.elim (none _ h ((up_iff z w).mpr r))
  have zero (w : center s=false) : e s=false := by
    cases r : e s with
    | false => rfl
    | true =>
      exfalso
      have all (n : Nat) : center (s+n)=false ∧ e (s+n)=true := by
        induction n with
        | zero => exact ⟨w,r⟩
        | succ n ih => exact rest (t:=s+n) ih.1 ih.2 (avoid (s+n) (by omega) ih.1 ih.2)
      apply center_not_eventually_constant
      refine ⟨s,false,fun i hi => ?_⟩
      simpa only [show s+(i-s)=i by omega] using (all (i-s)).1
  rw [feed]
  exact (show ∀ l c x : Bool, (c=false → x=false) → l=xor (rule l c x) c by decide)
    _ _ _ zero

theorem up_late (ep : EventuallyPeriodic center) (T : Nat) : ∃ t, T≤t ∧ Up t := by
  apply Classical.byContradiction
  intro h
  have dec := decoder (T:=T) (fun t l z => h ⟨t,l,z⟩)
  obtain ⟨A,P,hp,per⟩ := ep
  have be : EventuallyPeriodic Residues.b := by
    refine ⟨A,P,hp,fun t ht => ?_⟩
    change (center (t+P) && center (t+P+1))=(center t && center (t+1))
    rw [per _ ht,show t+P+1=t+1+P by omega,per _ (by omega)]
  apply Residues.head_aperiodic be
  refine ⟨A+T,P,hp,fun t ht => ?_⟩
  change a (t+P)=a t
  rw [dec _ (by omega),dec _ (by omega),per t (by omega),show t+P+1=t+1+P by omega,
    per _ (by omega)]

private theorem odd_pair (s : Nat) (h : Up s) :
    center (s+1)=true ∧ e (s+1)=true := by
  have u : e s=true := (up_iff h.1.1 h.1.2).mp h
  have v : center s=false := h.1.2
  refine ⟨h.2,?_⟩
  change rule (center s) (e s) (cell s 2)=true
  rw [v,u];rfl

private theorem even_after {s : Nat} (h : center (s+1)=true) (n : Nat) (hn : 0<n)
    (r : ∀ k, 0<k → k<2*n → a (s+k)=true) : center (s+2*n)=false := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases l : n=0
    · subst n
      have y : a (s+1)=true := r _ (by decide) (by decide)
      change center (s+1+1)=false
      rw [feed,y,h]
      rfl
    have k := ih (by omega) (fun k p q => r k p (by omega))
    have y : a (s+2*n)=true := r _ (by omega) (by omega)
    have z : a (s+2*n+1)=true := by
      rw [Nat.add_assoc]
      exact r _ (by omega) (by omega)
    have m : e (s+2*n+1)=rule (center (s+2*n)) (e (s+2*n)) (cell (s+2*n) 2) := rfl
    rw [show s+2*(n+1)=s+2*n+1+1 by omega,feed,z,m,feed,y,k]
    exact (show ∀ x y : Bool, rule true (rule true false x) (rule false x y)=false by decide) _ _

theorem after_one {s g : Nat} (h : center (s+1)=true)
    (r : ∀ k, 0<k → k<g → a (s+k)=true)
    (c : center (s+g)=false) (odd : g%2=1) : e (s+g)=true := by
  have u : g≠1 := by intro k;subst g;rw [h] at c;contradiction
  let n := g/2
  have d : g=2*n+1 := by dsimp [n];omega
  have b : a (s+2*n)=true := r _ (by omega) (by omega)
  have k := even_after h n (by omega) (fun j hj hl => r _ hj (by omega))
  rw [d,←Nat.add_assoc,feed,k,b] at c
  rw [d,←Nat.add_assoc]
  change rule (center (s+2*n)) (e (s+2*n)) (cell (s+2*n) 2)=true
  rw [k]
  exact (show ∀ x y : Bool, rule true false x=false → rule false x y=true by decide) _ _ c

theorem odd_return {s g : Nat} (h : Up s)
    (r : ∀ k, 0<k → k<g → a (s+k)=true)
    (c : center (s+g)=false) (odd : g%2=1) :
    5≤g ∧ e (s+g)=true := by
  have u : g≠1 := by
    intro k;subst g;rw [h.2] at c;contradiction
  have v : g≠3 := by
    intro k;subst g
    obtain ⟨p,q⟩ := odd_pair s h
    have b : a (s+1)=true := r _ (by decide) (by decide)
    have d : a (s+2)=true := r _ (by decide) (by decide)
    have x : e (s+2)=rule (center (s+1)) (e (s+1)) (cell (s+1) 2) := rfl
    change center (s+1+1+1)=false at c
    rw [feed,d,x,feed,b,p,q] at c
    contradiction
  exact ⟨by omega,after_one h.2 r c odd⟩

theorem long_end {s g : Nat} (w : Gap s g) (lg : 9≤g) : Up (s+g) := by
  apply (up_iff w.2.2.1 w.2.2.2).mpr
  have v := read8 (s+g-8) (fun k hk => by
    rw [show s+g-8+k=s+(g-8+k) by omega]
    exact w.2.1 _ (by omega) (by omega))
  rw [show s+g-8+8=s+g by omega] at v
  exact v w.2.2.2


def Next (s g : Nat) := 0<g ∧ a (s+g)=false ∧
    ∀ k, 0<k → k<g → a (s+k)=true

def Event (s g : Nat) := Up s ∧ Next s g ∧
  ((Small g ∧ allWhite orbit (s+g)) ∨
   (g≤9 ∧ g%2=1 ∧ center (s+g)=true ∧ center (s+g+1)=true))

theorem jump {s g : Nat} (h : Up s) (r : Next s g) :
    Event s g ∨ (Up (s+g) ∧ 5≤g ∧ g≠6 ∧ g≠8) := by
  obtain ⟨p,z,w⟩ := r
  cases e : center (s+g) with
  | false =>
    have q : Gap s g := ⟨h.1.1,w,z,e⟩
    by_cases m : Small g
    · exact .inl ⟨h,⟨p,z,w⟩,.inl ⟨m,z,e⟩⟩
    right
    unfold Small at m
    by_cases l : 9≤g
    · exact ⟨long_end q l,by omega,by omega,by omega⟩
    obtain ⟨v,x⟩ := odd_return h w e (by omega)
    exact ⟨(up_iff z e).mpr x,v,by omega,by omega⟩
  | true =>
    left
    refine ⟨h,⟨p,z,w⟩,.inr ⟨?_,?_,e,?_⟩⟩
    · apply Classical.byContradiction
      intro le
      have u := rest9 (s+g-9) (fun k hk => by
        rw [show s+g-9+k=s+(g-9+k) by omega]
        exact w _ (by omega) (by omega))
      rw [show s+g-9+9=s+g by omega,e] at u
      contradiction
    · by_cases k : g=2*(g/2)
      · have u := even_after h.2 (g/2) (by omega) (fun i hi hl => w _ hi (by omega))
        rw [←k,e] at u
        contradiction
      · omega
    · have v : center (s+g+1)= !(a (s+g)) := legal _ e
      rw [v,z];rfl

private theorem prev {s : Nat} (x : a s=false) (j : Nat) (l : s<j) :
    ∃ i, s≤i ∧ i<j ∧ a i=false ∧ ∀ k, i<k → k<j → a k=true := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : a j=false
    · exact ⟨j,by omega,by omega,h,fun k a b => by omega⟩
    have le : s<j := by
      by_cases m : s=j
      · subst j;contradiction
      · omega
    obtain ⟨i,p,q,r,d⟩ := ih le
    refine ⟨i,p,by omega,r,fun k a b => ?_⟩
    by_cases m : k=j
    · subst k;cases v : Sight.a j <;> simp_all
    · exact d k a (by omega)

theorem chain {s : Nat} (h : Up s) (avoid : ∀ i, s≤i → ∀ g, ¬ Event i g) :
    ∀ j, s≤j → a j=false → Up j ∧
      ∀ t, s≤t → t<j → a t=false → 5≤j-t ∧ j-t≠6 ∧ j-t≠8 := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l z
    by_cases m : s=j
    · subst j;exact ⟨h,fun t a b => by omega⟩
    obtain ⟨i,p,q,x,w⟩ := prev h.1.1 j (by omega)
    have b : Next i (j-i) := by
      refine ⟨by omega,by rwa [show i+(j-i)=j by omega],fun k hk hl => w _ (by omega) (by omega)⟩
    obtain ⟨y,f⟩ := ih i q p x
    rcases jump y b with o|⟨u,v,r,d⟩
    · exact False.elim (avoid _ p _ o)
    rw [show i+(j-i)=j by omega] at u
    refine ⟨u,fun t ht lt g => ?_⟩
    by_cases qt : t<i
    · obtain ⟨a,_⟩ := f t ht qt g
      omega
    by_cases it : i<t
    · have l := w t it lt
      rw [g] at l;contradiction
    omega

/-- No center period is used in the propagation along successive returns. -/
theorem sparse {s : Nat} (h : Up s) (avoid : ∀ i, s≤i → ∀ g, ¬ Event i g) :
    Far s ∧ ∀ i, s≤i → ¬Gap i 8 := by
  have c := chain h avoid
  constructor
  · intro i j p q x y
    have r := (c j (by omega) y).2 i p q x
    unfold shortDist
    omega
  · intro i p z
    have r := (c (i+8) (by omega) z.2.2.1).2 i p (by omega) z.1
    omega

theorem event_late (ep : EventuallyPeriodic center) (T : Nat) :
    ∃ s g, T≤s ∧ Event s g := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,l,x⟩ := up_late ep T
  obtain ⟨f,n⟩ := sparse x (fun i p g v => no ⟨i,g,by omega,v⟩)
  obtain ⟨i,j,m,_,d⟩ := Cyclic.cofinal ep f 1 (by decide) t
  exact n i m.1 d.1

theorem burst_late (ep : EventuallyPeriodic center) {A : Nat} (b : Isolated A) (T : Nat) :
    ∃ s g, T≤s ∧ Burst s g := by
  obtain ⟨s,g,h,x,⟨_,z,r⟩,v⟩ := event_late ep (A+T)
  rcases v with ⟨p,q⟩|⟨_,_,l,_⟩
  · exact ⟨s,g,by omega,x,p,x.1.1,r,q⟩
  · have e := white b (by omega) z
    rw [e] at l;contradiction

theorem problem1_of_no_event {T : Nat} (h : ∀ s, T≤s → ∀ g, ¬Event s g) : Problem1 := by
  intro ep
  obtain ⟨s,g,l,x⟩ := event_late ep T
  exact h s l g x

end Ruliology.CellularAutomata.Rule30Orbit.Rise

namespace Ruliology.CellularAutomata.Rule30Orbit.Slots
open Rule30Jen Rule30Prize Black Rise Sight
set_option maxHeartbeats 2000000

/-- Only residues with arbitrarily late occurrences are marked. -/
def Rec (p : Nat → Prop) (P t : Nat) :=
  ∀ N, ∃ i, N≤i ∧ i%P=t%P ∧ p i
def S := Rec (allWhite orbit)
def B := Rec (allBlack orbit)
def Apart (P : Nat) := ∀ t, S P t → ¬B P t
def Arc (P t g : Nat) := S P t ∧ 0<g ∧ S P (t+g) ∧
    ∀ k, 0<k → k<g → ¬S P (t+k)
def Avoid (P : Nat) := ∀ t g, Arc P t g → ¬Small g

theorem stable (p : Nat → Prop) (P : Nat) (hp : 0<P) :
    ∃ T, ∀ t, T≤t → p t → Rec p P t := by
  have h (n : Nat) : ∃ T, ∀ t, t%P<n → T≤t → p t → Rec p P t := by
    induction n with
    | zero => exact ⟨0,fun t k => by omega⟩
    | succ n ih =>
      obtain ⟨A,r⟩ := ih
      by_cases pos : ∀ N, ∃ i, N≤i ∧ i%P=n ∧ p i
      · refine ⟨A,fun t k l x => ?_⟩
        by_cases b : t%P=n
        · unfold Rec;rw [b];exact pos
        · exact r t (by omega) l x
      · have none : ∃ N, ∀ i, N≤i → i%P=n → ¬p i := by
          apply Classical.byContradiction
          intro no
          apply pos
          intro N
          apply Classical.byContradiction
          intro ne
          exact no ⟨N,fun i a b x => ne ⟨i,a,b,x⟩⟩
        obtain ⟨N,q⟩ := none
        refine ⟨N+A,fun t k l x => r t ?_ (by omega) x⟩
        have v : t%P≠n := fun m => q t (by omega) m x
        omega
  obtain ⟨T,r⟩ := h P
  exact ⟨T,fun t => r t (Nat.mod_lt t hp)⟩

theorem co {P t i : Nat} (m : t%P=i%P) : S P t ↔ S P i := by
  unfold S Rec
  rw [m]

theorem move {P t g i : Nat} (m : t%P=i%P) (h : Arc P t g) : Arc P i g := by
  have eq (k : Nat) := (shift (T:=0) (P:=P) (i:=t) (j:=i)
    ⟨Nat.zero_le _,Nat.zero_le _,m⟩ k).2.2
  exact ⟨(co m).mp h.1,h.2.1,(co (eq g)).mp h.2.2.1,
    fun k r s w => h.2.2.2 k r s ((co (eq k)).mpr w)⟩

theorem following {P t : Nat} (hp : 0<P) (h : S P t) : ∃ g, Arc P t g := by
  have v (n : Nat) (hn : 0<n) (r : S P (t+n)) : ∃ g, Arc P t g := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases l : ∃ j, 0<j ∧ j<n ∧ S P (t+j)
      · obtain ⟨j,x,y,z⟩ := l
        exact ih j y x z
      · exact ⟨n,h,hn,r,fun k a b w => l ⟨k,a,b,w⟩⟩
  exact v P hp ((co (Nat.add_mod_right t P)).mpr h)

structure Cover (P T : Nat) : Prop where
  white : ∀ t, T≤t → S P t → center t=false
  black : ∀ t, T≤t → ¬S P t → a t=true

theorem cover {P A : Nat} (hp : 0<P) (b : Isolated A) (h : Apart P) :
    ∃ T, Cover P T := by
  obtain ⟨N,x⟩ := stable (allWhite orbit) P hp
  obtain ⟨M,y⟩ := stable (allBlack orbit) P hp
  refine ⟨A+N+M,?_,?_⟩
  · intro t l z
    cases w : center t with
    | false => rfl
    | true =>
      cases r : a t with
      | true => exact False.elim (h t z (y _ (by omega) ⟨r,w⟩))
      | false =>
        have m := Rise.white b (by omega) r
        rw [w] at m
        contradiction
  · intro t l z
    cases r : a t with
    | true => rfl
    | false => exact False.elim (z (x _ (by omega) ⟨r,Rise.white b (by omega) r⟩))

private theorem mid {P T t g : Nat} (c : Cover P T) (l : T≤t) (w : Arc P t g) :
    ∀ k, 0<k → k<g → a (t+k)=true :=
  fun k x y => c.black _ (by omega) (w.2.2.2 k x y)

private theorem big {P T t g : Nat} (c : Cover P T) (l : T≤t) (w : Arc P t g)
    (h : 9≤g) : e (t+g)=true := by
  have r := read8 (t+g-8) (fun k hk => by
    rw [show t+g-8+k=t+(g-8+k) by omega]
    exact mid c l w _ (by omega) (by omega))
  rw [show t+g-8+8=t+g by omega] at r
  exact r (c.white _ (by omega) w.2.2.1)

private theorem stay {P T t g : Nat} (c : Cover P T) (l : T≤t) (w : Arc P t g)
    (h : e t=true) (z : a t=true) : e (t+g)=true := by
  have r (k : Nat) (b : k≤g) : center (t+k)=false ∧ e (t+k)=true := by
    induction k with
    | zero => exact ⟨c.white _ l w.1,h⟩
    | succ k ih =>
      obtain ⟨x,y⟩ := ih (by omega)
      apply rest (t:=t+k) x y
      by_cases m : k=0
      · subst k;exact z
      · exact mid c l w _ (by omega) (by omega)
  exact (r g (Nat.le_refl _)).2

private theorem pulse {P T t g : Nat} (c : Cover P T) (l : T≤t) (w : Arc P t g)
    (av : Avoid P) (h : e t=true) (z : a t=false) : 5≤g ∧ e (t+g)=true := by
  have b := av _ _ w
  unfold Small at b
  have p := w.2.1
  by_cases v : 9≤g
  · exact ⟨by omega,big c l w v⟩
  have r : Up t := (up_iff z (c.white _ l w.1)).mpr h
  have q : center (t+g)=false := c.white _ (by omega) w.2.2.1
  exact odd_return r (mid c l w) q (by omega)

private theorem go {P T s : Nat} (hp : 0<P) (c : Cover P T) (av : Avoid P)
    (l : T≤s) (b : S P s) (x : e s=true) :
    ∀ n, S P (s+n) → e (s+n)=true := by
  intro n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro w
    by_cases m : n=0
    · subst n;exact x
    obtain ⟨g,r⟩ := following hp b
    have d := r.2.1
    have p : g≤n := by
      apply Classical.byContradiction
      intro no
      exact r.2.2.2 n (by omega) (by omega) w
    have y : e (s+g)=true := by
      cases a : Sight.a s with
      | true => exact stay c l r x a
      | false => exact (pulse c l r av x a).2
    rw [show s+n=s+g+(n-g) by omega] at w ⊢
    exact ih (n-g) (by omega) (by omega) r.2.2.1 y w

private theorem drive {A : Nat} (b : Isolated A) : EventuallyPeriodic Residues.b :=
  ⟨A,1,by decide,fun t h => (b _ (by omega)).trans (b _ h).symm⟩

/-- No center period is assumed. A single black at the eastern
neighbor of a slot persists at all subsequent slots. The alternative
would force a periodic reading of the finite west. -/
theorem lock {P A T : Nat} (hp : 0<P) (b : Isolated A) (c : Cover P T)
    (av : Avoid P) : ∃ M, T≤M ∧ ∀ t, M≤t → S P t → e t=true := by
  by_cases z : ∃ s, T≤s ∧ S P s ∧ e s=true
  · obtain ⟨s,l,u,x⟩ := z
    refine ⟨s,l,fun t ht y => ?_⟩
    rw [show t=s+(t-s) by omega] at y ⊢
    exact go hp c av l u x _ y
  exfalso
  have none (t : Nat) (l : T≤t) (r : Up t) : False := by
    have p : S P t := by
      apply Classical.byContradiction
      intro q
      have m : a t=false := r.1.1
      rw [c.black _ l q] at m
      contradiction
    exact z ⟨t,l,p,(up_iff r.1.1 r.1.2).mp r⟩
  have fixed (t : Nat) (l : T≤t) (u : S P t) : a t=false := by
    cases p : a t with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨g,w⟩ := following hp u
      have h := av _ _ w
      have k := w.2.1
      have q := w.2.2.1
      by_cases m : 9≤g
      · exact z ⟨_,by omega,q,big c l w m⟩
      unfold Small at h
      have odd : g%2=1 := by omega
      have alt (j : Nat) (hj : j≤g) : center (t+j)=decide (j%2=1) := by
        induction j with
        | zero => exact c.white t l u
        | succ j ih =>
          have a1 : a (t+j)=true := by
            by_cases eq : j=0
            · subst j;exact p
            · exact mid c l w _ (by omega) (by omega)
          have f := decoder none (t+j) (by omega)
          rw [a1,ih (by omega)] at f
          have v := (show ∀ x y : Bool, true=xor x y → x= !y by decide) _ _ f
          rw [show t+(j+1)=t+j+1 by omega,v]
          by_cases e : j%2=1
          · rw [decide_eq_true e,decide_eq_false (by omega : ¬ (j+1)%2=1)]
            rfl
          · rw [decide_eq_false e,decide_eq_true (by omega : (j+1)%2=1)]
            rfl
      have r := alt g (by omega)
      rw [c.white _ (by omega) q,decide_eq_true odd] at r
      contradiction
  apply Residues.head_aperiodic (drive b)
  refine ⟨T,P,hp,fun t ht => ?_⟩
  change a (t+P)=a t
  have eq := co (Nat.add_mod_right t P)
  by_cases y : S P t
  · exact (fixed _ (by omega) (eq.mpr y)).trans (fixed t ht y).symm
  · exact (c.black _ (by omega) (fun x => y (eq.mp x))).trans (c.black t ht y).symm

theorem long {P A : Nat} (hp : 0<P) (b : Isolated A) (h : Apart P) (av : Avoid P) :
    ∀ t g, Arc P t g → 5≤g := by
  obtain ⟨T,c⟩ := cover hp b h
  obtain ⟨M,l,k⟩ := lock hp b c av
  intro t g w
  obtain ⟨i,p,m,r⟩ := w.1 M
  have j := move m.symm w
  exact (pulse c (by omega) j av (k _ p j.1) r.1).1

theorem contact {P A : Nat} (hp : 0<P) (b : Isolated A) (av : Avoid P)
    {t g : Nat} (w : Arc P t g) (l : g<5) : ∃ r, S P r ∧ B P r := by
  apply Classical.byContradiction
  intro no
  have h : Apart P := fun r u x => no ⟨r,u,x⟩
  have := long hp b h av t g w
  omega

theorem exclusion {P A : Nat} (hp : 0<P) (b : Isolated A) (h : Apart P)
    (av : Avoid P) : Problem1 := by
  obtain ⟨T,c⟩ := cover hp b h
  obtain ⟨M,l,k⟩ := lock hp b c av
  have f (t : Nat) (ht : M≤t) (s : S P t) : a t= !(center (t+1)) := by
    rw [feed,k t ht s]
    exact (show ∀ v u : Bool, v= !(rule v u true) by decide) _ _
  rintro ⟨N,R,hr,per⟩
  apply Residues.head_aperiodic (drive b)
  refine ⟨N+M,P*R,Nat.mul_pos hp hr,fun t ht => ?_⟩
  change a (t+P*R)=a t
  have i : (t+P*R)%P=t%P := by rw [Nat.mul_comm,Nat.add_mul_mod_self_right]
  by_cases u : S P t
  · rw [f _ (by omega) ((co i).mpr u),f t (by omega) u]
    apply congrArg Bool.not
    refine Residues.same per (shift (i:=t+P*R) (j:=t) ?_ 1)
    exact ⟨by omega,by omega,Nat.add_mul_mod_self_right _ _ _⟩
  · exact (c.black _ (by omega) (fun z => u ((co i).mp z))).trans
      (c.black _ (by omega) u).symm

theorem recurrent {P : Nat} (hp : 0<P) : (∃ r, S P r ∧ B P r) ↔
    ∀ T, ∃ i j, Match T P i j ∧ allWhite orbit i ∧ allBlack orbit j := by
  constructor
  · rintro ⟨r,u,v⟩ T
    obtain ⟨i,x,m,y⟩ := u T
    obtain ⟨j,a,n,b⟩ := v T
    exact ⟨i,j,⟨x,a,m.trans n.symm⟩,y,b⟩
  · intro h
    obtain ⟨U,u⟩ := stable (allWhite orbit) P hp
    obtain ⟨V,v⟩ := stable (allBlack orbit) P hp
    obtain ⟨i,j,⟨x,y,m⟩,a,b⟩ := h (U+V)
    exact ⟨j,(co m).mp (u _ (by omega) a),v _ (by omega) b⟩

end Ruliology.CellularAutomata.Rule30Orbit.Slots

namespace Ruliology.CellularAutomata.Rule30Orbit.Mixed
open Rule30Jen Rule30Prize Black Sight Rise Slots
set_option maxHeartbeats 1800000

def J := Rec (fun t => Residues.b t=true)
def H (P t : Nat) := S P t ∨ J P t
def Edge (P t g : Nat) := H P t ∧ 0<g ∧ H P (t+g) ∧
    ∀ k, 0<k → k<g → ¬H P (t+k)
def AvoidEven (P : Nat) := ∀ t g, Edge P t g → S P (t+g) → ¬Small g
def Driver (P A : Nat) := ∀ t, A≤t → Residues.b (t+P)=Residues.b t
def Ready (t : Nat) := center t=true ∨ e t=true

theorem ident (t : Nat) : Residues.b t=true ↔ center t=true ∧ a t=false := by
  change (center t && center (t+1))=true ↔ _
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨x,y⟩
    refine ⟨x,?_⟩
    have h : center (t+1)= !(a t) := legal t x
    rw [h] at y
    cases q : a t <;> simp_all
  · rintro ⟨x,y⟩
    have h : center (t+1)= !(a t) := legal t x
    rw [h,y];exact ⟨x,rfl⟩

theorem periodic {P t i : Nat} (m : t%P=i%P) : H P t ↔ H P i := by
  unfold H J S Rec
  rw [m]

theorem next {P t : Nat} (hp : 0<P) (h : H P t) : ∃ g, Edge P t g := by
  have v (n : Nat) (hn : 0<n) (r : H P (t+n)) : ∃ g, Edge P t g := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases l : ∃ j, 0<j ∧ j<n ∧ H P (t+j)
      · obtain ⟨j,x,y,z⟩ := l
        exact ih j y x z
      · exact ⟨n,h,hn,r,fun k a b w => l ⟨k,a,b,w⟩⟩
  exact v P hp ((periodic (Nat.add_mod_right t P)).mpr h)

theorem move_edge {P t g i : Nat} (m : t%P=i%P) (h : Edge P t g) : Edge P i g := by
  have eq (k : Nat) := (shift (T:=0) (P:=P) (i:=t) (j:=i)
    ⟨Nat.zero_le _,Nat.zero_le _,m⟩ k).2.2
  exact ⟨(periodic m).mp h.1,h.2.1,(periodic (eq g)).mp h.2.2.1,
    fun k r s w => h.2.2.2 k r s ((periodic (eq k)).mpr w)⟩

structure Mask (P T : Nat) : Prop where
  zero : ∀ t, T≤t → S P t → center t=false
  one : ∀ t, T≤t → J P t → center t=true ∧ a t=false
  other : ∀ t, T≤t → ¬H P t → a t=true

theorem mask {P A : Nat} (hp : 0<P) (d : Driver P A) (sep : Apart P) :
    ∃ T, A≤T ∧ Mask P T := by
  obtain ⟨L,r⟩ := stable (allWhite orbit) P hp
  obtain ⟨M,v⟩ := stable (allBlack orbit) P hp
  obtain ⟨N,f⟩ := stable (fun t => Residues.b t=true) P hp
  refine ⟨A+L+M+N,by omega,?_,?_,?_⟩
  · intro t l h
    cases c : center t with
    | false => rfl
    | true =>
      exfalso
      cases w : a t with
      | true => exact sep t h (v _ (by omega) ⟨w,c⟩)
      | false =>
        obtain ⟨i,p,m,x⟩ := h A
        have eq : Residues.b i=true := (Residues.same d ⟨p,by omega,m⟩).trans
          ((ident _).mpr ⟨c,w⟩)
        have u : center i=false := x.2
        rw [((ident i).mp eq).1] at u;contradiction
  · intro t l h
    obtain ⟨i,p,m,x⟩ := h A
    exact (ident _).mp ((Residues.same d ⟨by omega,p,m.symm⟩).trans x)
  · intro t l h
    cases w : a t with
    | true => rfl
    | false =>
      exfalso
      cases c : center t with
      | false => exact h (.inl (r _ (by omega) ⟨w,c⟩))
      | true => exact h (.inr (f _ (by omega) ((ident _).mpr ⟨c,w⟩)))

private theorem interior {P T t g : Nat} (c : Mask P T) (l : T≤t) (w : Edge P t g) :
    ∀ k, 0<k → k<g → a (t+k)=true :=
  fun k x y => c.other _ (by omega) (w.2.2.2 k x y)

private theorem coast {P T t g : Nat} (c : Mask P T) (l : T≤t) (w : Edge P t g)
    (r : Ready t) (z : a t=true) : center (t+g)=false ∧ e (t+g)=true := by
  have b : center t=false := by
    rcases w.1 with p|p
    · exact c.zero t l p
    · have u := (c.one t l p).2
      rw [z] at u
      contradiction
  have x : e t=true := r.resolve_left (by rw [b];decide)
  have y (k : Nat) (h : k≤g) : center (t+k)=false ∧ e (t+k)=true := by
    induction k with
    | zero => exact ⟨b,x⟩
    | succ k ih =>
      obtain ⟨v,u⟩ := ih (by omega)
      apply rest (t:=t+k) v u
      by_cases m : k=0
      · subst k;exact z
      · exact interior c l w _ (by omega) (by omega)
  exact y g (Nat.le_refl _)

theorem transmit {P T t g : Nat} (c : Mask P T) (l : T≤t) (w : Edge P t g)
    (av : AvoidEven P) (r : Ready t) : Ready (t+g) := by
  cases z : a t with
  | true => exact .inr (coast c l w r z).2
  | false =>
    have b : center (t+1)=true := by
      rw [feed,z]
      rcases r with y|y
      · rw [y];rfl
      · rw [y];cases center t <;> rfl
    rcases w.2.2.1 with y|y
    · right
      have v := c.zero _ (by omega) y
      have q := av _ _ w y
      unfold Small at q
      have d := w.2.1
      by_cases h : 9≤g
      · have z := read8 (t+g-8) (fun k hk => by
          rw [show t+g-8+k=t+(g-8+k) by omega]
          exact interior c l w _ (by omega) (by omega))
        rw [show t+g-8+8=t+g by omega] at z
        exact z v
      · exact after_one b (interior c l w) v (by omega)
    · exact .inl (c.one _ (by omega) y).1

theorem forward {P T s : Nat} (hp : 0<P) (c : Mask P T) (av : AvoidEven P)
    (l : T≤s) (b : H P s) (x : Ready s) :
    ∀ n, H P (s+n) → Ready (s+n) := by
  intro n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro w
    by_cases m : n=0
    · subst n;exact x
    obtain ⟨g,r⟩ := next hp b
    have d := r.2.1
    have p : g≤n := by
      apply Classical.byContradiction
      intro no
      exact r.2.2.2 n (by omega) (by omega) w
    have y := transmit c l r av x
    rw [show s+n=s+g+(n-g) by omega] at w ⊢
    exact ih (n-g) (by omega) (by omega) r.2.2.1 y w

theorem lock {P A T : Nat} (hp : 0<P) (d : Driver P A)
    (c : Mask P T) (av : AvoidEven P) :
    ∃ M, T≤M ∧ ∀ t, M≤t → H P t → Ready t := by
  by_cases q : ∃ t, J P t
  · obtain ⟨t,p⟩ := q
    obtain ⟨s,l,m,v⟩ := p T
    have y : H P s := (periodic m).mpr (.inr p)
    have x : Ready s := .inl ((ident _).mp v).1
    refine ⟨s,l,fun i hi z => ?_⟩
    rw [show i=s+(i-s) by omega] at z ⊢
    exact forward hp c av l y x _ z
  · have b : Isolated A := by
      intro t ht
      cases v : Residues.b t with
      | false => rfl
      | true =>
        exfalso
        apply q
        refine ⟨t,fun N => ⟨t+N*P,?_,Nat.add_mul_mod_self_right _ _ _,?_⟩⟩
        · have y := Nat.mul_le_mul_left N hp
          rw [Nat.mul_one] at y;omega
        · exact (Residues.same d ⟨by omega,ht,Nat.add_mul_mod_self_right _ _ _⟩).trans v
    have u (t : Nat) (r : H P t) : S P t := r.resolve_right (fun j => q ⟨t,j⟩)
    have z : Slots.Avoid P := by
      intro t g w
      exact av t g ⟨.inl w.1,w.2.1,.inl w.2.2.1,
        fun k p r v => w.2.2.2 k p r (u _ v)⟩ w.2.2.1
    have y : Cover P T := ⟨c.zero,fun t l n => c.other t l (fun r => n (u _ r))⟩
    obtain ⟨M,l,k⟩ := Slots.lock hp b y z
    exact ⟨M,l,fun i p r => .inr (k _ p (u _ r))⟩


theorem read {t : Nat} (r : Ready t) :
    a t= !(center (t+1)) := by
  rw [feed]
  exact (show ∀ u v x : Bool, (v=true ∨ x=true) → u= !(rule u v x) by decide) _ _ _ r

theorem exclusion {P A : Nat} (hp : 0<P) (d : Driver P A) (h : Apart P)
    (av : AvoidEven P) : Problem1 := by
  obtain ⟨T,_,c⟩ := mask hp d h
  obtain ⟨M,l,k⟩ := lock hp d c av
  rintro ⟨N,R,hr,per⟩
  apply Residues.head_aperiodic ⟨A,P,hp,d⟩
  refine ⟨N+M,P*R,Nat.mul_pos hp hr,fun t ht => ?_⟩
  change a (t+P*R)=a t
  have i : (t+P*R)%P=t%P := by rw [Nat.mul_comm,Nat.add_mul_mod_self_right]
  by_cases u : H P t
  · rw [read (k _ (by omega) ((periodic i).mpr u)),read (k t (by omega) u)]
    apply congrArg Bool.not
    refine Residues.same per (shift (i:=t+P*R) (j:=t) ?_ 1)
    exact ⟨by omega,by omega,Nat.add_mul_mod_self_right _ _ _⟩
  · exact (c.other _ (by omega) (fun z => u ((periodic i).mp z))).trans
      (c.other _ (by omega) u).symm

theorem wide {P A : Nat} (hp : 0<P) (d : Driver P A) (h : Apart P)
    (av : AvoidEven P) {t g : Nat} (w : Edge P t g) (a0 : S P t) (a1 : S P (t+g)) :
    5≤g := by
  obtain ⟨T,_,c⟩ := mask hp d h
  obtain ⟨M,l,k⟩ := lock hp d c av
  obtain ⟨i,p,m,u⟩ := a0 M
  have y := move_edge m.symm w
  have z := (co (shift (T:=0) (P:=P) (i:=i) (j:=t)
    ⟨Nat.zero_le _,Nat.zero_le _,m⟩ g).2.2).mpr a1
  have q := av t g w a1
  have g1 := w.2.1
  unfold Small at q
  by_cases j : 9≤g
  · omega
  have b : center i=false := u.2
  have r := k i p y.1
  have x := r.resolve_left (by rw [b];decide)
  have v := (up_iff u.1 b).mpr x
  exact (odd_return v (interior c (by omega) y) (c.zero _ (by omega) z) (by omega)).1

/-- In the absence of a short even return into a recurrent 00 phase,
a separator must leave room for a long edge between two 00 phases. -/
theorem reserve {P A : Nat} (hp : 0<P) (d : Driver P A) (h : Apart P)
    (av : AvoidEven P) : ∃ t g, Edge P t g ∧ S P t ∧ S P (t+g) ∧ 5≤g := by
  obtain ⟨T,_,c⟩ := mask hp d h
  obtain ⟨M,l,k⟩ := lock hp d c av
  have ex : ∃ t, M≤t ∧ H P t ∧ a t=true := by
    apply Classical.byContradiction
    intro no
    have x (t : Nat) (r : M≤t) (s : H P t) : a t=false := by
      cases z : a t with
      | false => rfl
      | true => exact False.elim (no ⟨_,r,s,z⟩)
    apply Residues.head_aperiodic ⟨A,P,hp,d⟩
    refine ⟨M,P,hp,fun t ht => ?_⟩
    change a (t+P)=a t
    have eq := periodic (Nat.add_mod_right t P)
    by_cases y : H P t
    · exact (x _ (by omega) (eq.mpr y)).trans (x t ht y).symm
    · exact (c.other _ (by omega) (fun z => y (eq.mp z))).trans (c.other t (by omega) y).symm
  obtain ⟨t,r,p,z⟩ := ex
  obtain ⟨g,w⟩ := next hp p
  have b := (coast c (by omega) w (k _ r p) z).1
  have u : S P t := p.resolve_right (fun y => by
    have e := (c.one _ (by omega) y).2
    rw [z] at e;contradiction)
  have v : S P (t+g) := w.2.2.1.resolve_right (fun y => by
    have e := (c.one _ (by omega) y).1
    rw [b] at e;contradiction)
  exact ⟨t,g,w,u,v,wide hp d h av w u v⟩

/-- A contact test under periodicity of the adjacent-black indicator alone. -/
theorem contact {P A : Nat} (hp : 0<P) (d : Driver P A) (av : AvoidEven P)
    (none : ∀ t g, Edge P t g → S P t → S P (t+g) → g<5) :
    ∃ t, S P t ∧ B P t := by
  apply Classical.byContradiction
  intro no
  have h : Apart P := fun t p q => no ⟨t,p,q⟩
  obtain ⟨t,g,w,u,v,l⟩ := reserve hp d h av
  have := none t g w u v
  omega

theorem required {A P : Nat} (hp : 0<P) (per : ∀ t, A≤t → center (t+P)=center t)
    {Q : Nat} (hq : 0<Q) (div : P ∣ Q) :
    ∃ t g, Edge Q t g ∧ S Q (t+g) ∧ Small g := by
  apply Classical.byContradiction
  intro no
  have cp (t : Nat) (ht : A≤t) : center (t+Q)=center t := by
    apply Residues.same per
    refine ⟨by omega,ht,?_⟩
    exact Cyclic.lift_mod div (Nat.add_mod_right t Q)
  have d : Driver Q A := by
    intro t ht
    change (center (t+Q) && center (t+Q+1))=(center t && center (t+1))
    rw [cp t ht,show t+Q+1=t+1+Q by omega,cp _ (by omega)]
  have sep : Apart Q := by
    intro t x y
    obtain ⟨i,u,m,a⟩ := x A
    obtain ⟨j,v,n,b⟩ := y A
    have r : center i=false := a.2
    have s : center j=true := b.2
    have k := Residues.same cp ⟨u,v,m.trans n.symm⟩
    rw [r,s] at k;contradiction
  exact exclusion hq d sep (fun t g r h l => no ⟨t,g,r,h,l⟩) ⟨A,P,hp,per⟩

theorem problem1_of_avoid (test : EventuallyPeriodic Residues.b →
    ∀ n, ∃ m, n≤m ∧ AvoidEven (Factor.fac m)) : Problem1 := by
  rintro ⟨A,P,hp,per⟩
  have d : Driver P A := by
    intro t ht
    change (center (t+P) && center (t+P+1))=(center t && center (t+1))
    rw [per t ht,show t+P+1=t+1+P by omega,per _ (by omega)]
  obtain ⟨m,l,v⟩ := test ⟨A,P,hp,d⟩ P
  obtain ⟨t,g,r,h,e⟩ := required hp per (Factor.positive m) (Factor.divisible hp l)
  exact v _ _ r h e

end Ruliology.CellularAutomata.Rule30Orbit.Mixed

namespace Ruliology.CellularAutomata.Rule30Orbit.Reset
open Rule30Jen Rule30Prize Black Sight Rise Slots Mixed
set_option maxHeartbeats 1800000

/-- At the end of the gap, the center and the first cell to its east
are both white. Its phase has arbitrarily late western 00 readings.
Those need not occur on the very same visit. -/
def Loss (P t g : Nat) :=
  Edge P t g ∧ S P (t+g) ∧ Small g ∧
  a t=false ∧ center (t+1)=true ∧
  (∀ k, 0<k → k<g → a (t+k)=true) ∧
  center (t+g)=false ∧ e (t+g)=false

def Frequent (P : Nat) := ∀ N, ∃ t g, N≤t ∧ Loss P t g

private theorem step {P T t g : Nat} (c : Mask P T) (l : T≤t)
    (w : Edge P t g) (r : Ready t) (no : ¬Ready (t+g)) : Loss P t g := by
  have y : S P (t+g) := w.2.2.1.resolve_right
    (fun h => no (.inl (c.one _ (by omega) h).1))
  have m (k : Nat) (p : 0<k) (q : k<g) : a (t+k)=true :=
    c.other _ (by omega) (w.2.2.2 k p q)
  have z : a t=false := by
    cases u : a t with
    | false => rfl
    | true =>
      have b : center t=false := by
        rcases w.1 with h|h
        · exact c.zero _ l h
        · have s := (c.one _ l h).2
          rw [u] at s
          contradiction
      have f : e t=true := r.resolve_left (by rw [b];decide)
      have coast (k : Nat) (h : k≤g) : center (t+k)=false ∧ e (t+k)=true := by
        induction k with
        | zero => exact ⟨b,f⟩
        | succ k ih =>
          obtain ⟨p,q⟩ := ih (by omega)
          apply rest (t:=t+k) p q
          by_cases v : k=0
          · subst k;exact u
          · exact m _ (by omega) (by omega)
      exact False.elim (no (.inr (coast g (by omega)).2))
  have b : center (t+1)=true := by
    have u := Mixed.read r
    rw [z] at u
    exact (show ∀ x : Bool, false = !x → x=true by decide) _ u
  have v := c.zero _ (by omega) y
  have q : e (t+g)=false := by
    cases u : e (t+g) with
    | false => rfl
    | true => exact False.elim (no (.inr u))
  refine ⟨w,y,?_,z,b,m,v,q⟩
  apply Classical.byContradiction
  intro f
  apply no
  right
  by_cases h : 9≤g
  · have k := read8 (t+g-8) (fun j hj => by
      rw [show t+g-8+j=t+(g-8+j) by omega]
      exact m _ (by omega) (by omega))
    rw [show t+g-8+8=t+g by omega] at k
    exact k v
  · have p := w.2.1
    unfold Small at f
    exact after_one b m v (by omega)

private theorem close {P T s : Nat} (hp : 0<P) (c : Mask P T)
    (l : T≤s) (b : H P s) (x : Ready s)
    (no : ∀ t, s≤t → ∀ g, ¬ Loss P t g) :
    ∀ n, H P (s+n) → Ready (s+n) := by
  intro n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro w
    by_cases m : n=0
    · subst n;exact x
    obtain ⟨g,r⟩ := Mixed.next hp b
    have d := r.2.1
    have p : g≤n := by
      apply Classical.byContradiction
      intro notle
      exact r.2.2.2 n (by omega) (by omega) w
    have y : Ready (s+g) := Classical.byContradiction (fun f => no s (by omega) g (step c l r x f))
    rw [show s+n=s+g+(n-g) by omega] at w ⊢
    exact ih (n-g) (by omega) (by omega) r.2.2.1 y
      (fun t h => no t (by omega)) w

/-- A finite list of actual losses would make the western head a
periodic mask of the next center bit. The driver period need not
equal the putative center period. -/
theorem necessary {P A : Nat} (hp : 0<P) (d : Driver P A) (h : Apart P)
    (ep : EventuallyPeriodic center) : Frequent P := by
  obtain ⟨T,_,c⟩ := mask hp d h
  intro N
  apply Classical.byContradiction
  intro no
  obtain ⟨s,l,y⟩ := up_late ep (T+N)
  have x : H P s := by
    apply Classical.byContradiction
    intro q
    have v : a s=false := y.1.1
    rw [c.other _ (by omega) q] at v
    contradiction
  have r : Ready s := .inr ((up_iff y.1.1 y.1.2).mp y)
  have f (t : Nat) (ht : s≤t) (z : H P t) : a t= !(center (t+1)) := by
    apply Mixed.read
    rw [show t=s+(t-s) by omega] at z ⊢
    exact close hp c (by omega) x r (fun i p g u => no ⟨i,g,by omega,u⟩) _ z
  obtain ⟨B,R,hr,per⟩ := ep
  apply Residues.head_aperiodic ⟨A,P,hp,d⟩
  refine ⟨B+s,P*R,Nat.mul_pos hp hr,fun t ht => ?_⟩
  change a (t+P*R)=a t
  have i : (t+P*R)%P=t%P := by rw [Nat.mul_comm,Nat.add_mul_mod_self_right]
  by_cases u : H P t
  · rw [f _ (by omega) ((periodic i).mpr u),f t (by omega) u]
    apply congrArg Bool.not
    refine Residues.same per (shift (i:=t+P*R) (j:=t) ?_ 1)
    exact ⟨by omega,by omega,Nat.add_mul_mod_self_right _ _ _⟩
  · exact (c.other _ (by omega) (fun z => u ((periodic i).mp z))).trans
      (c.other _ (by omega) u).symm

theorem multiple {A P : Nat} (hp : 0<P) (per : ∀ t, A≤t → center (t+P)=center t)
    {Q : Nat} (hq : 0<Q) (div : P ∣ Q) : Apart Q ∧ Frequent Q := by
  have cp (t : Nat) (ht : A≤t) : center (t+Q)=center t := by
    apply Residues.same per
    refine ⟨by omega,ht,?_⟩
    exact Cyclic.lift_mod div (Nat.add_mod_right t Q)
  have d : Driver Q A := by
    intro t ht
    change (center (t+Q) && center (t+Q+1))=(center t && center (t+1))
    rw [cp t ht,show t+Q+1=t+1+Q by omega,cp _ (by omega)]
  have sep : Apart Q := by
    intro t x y
    obtain ⟨i,u,m,a⟩ := x A
    obtain ⟨j,v,n,b⟩ := y A
    have r : center i=false := a.2
    have s : center j=true := b.2
    have k := Residues.same cp ⟨u,v,m.trans n.symm⟩
    rw [r,s] at k;contradiction
  exact ⟨sep,necessary hq d sep ⟨A,P,hp,per⟩⟩

/-- It suffices to break the conjunction at cofinally many factorial
moduli. No assertion is made that this hypothesis holds. -/
theorem problem1_of_escape (test : EventuallyPeriodic Residues.b → ∀ n, ∃ m,
    n≤m ∧ ¬(Apart (Factor.fac m) ∧ Frequent (Factor.fac m))) : Problem1 := by
  rintro ⟨A,P,hp,per⟩
  have d : Driver P A := by
    intro t ht
    change (center (t+P) && center (t+P+1))=(center t && center (t+1))
    rw [per t ht,show t+P+1=t+1+P by omega,per _ (by omega)]
  obtain ⟨m,l,no⟩ := test ⟨A,P,hp,d⟩ P
  exact no (multiple hp per (Factor.positive m) (Factor.divisible hp l))

theorem weaker (h : EventuallyPeriodic Residues.b → Factor.Contacts)
    (b : EventuallyPeriodic Residues.b) (n : Nat) :
    ∃ m, n≤m ∧ ¬(Apart (Factor.fac m) ∧ Frequent (Factor.fac m)) := by
  refine ⟨n,by omega,?_⟩
  obtain ⟨r,u,v⟩ := (recurrent (Factor.positive n)).mpr
    (Factor.cofinal.mp (h b) _ (Factor.positive n))
  exact fun e => e.1 r u v

end Ruliology.CellularAutomata.Rule30Orbit.Reset

namespace Ruliology.CellularAutomata.Rule30Orbit.Ring
open Rule30Jen Slots Rise
set_option maxHeartbeats 2000000

def word : Nat → Nat
  | 0 => 1 | 1 => 11 | 2 => 8 | 3 => 13
  | 4 => 4 | 5 => 14 | 6 => 2 | _ => 7

def row (t : Nat) (x : Int) := (word (t%8)).testBit (((x+1)%4).toNat)
def a (t : Nat) := row t (-1)
def c (t : Nat) := row t 0
def e (t : Nat) := row t 1

theorem full (t : Nat) (x : Int) : row (t+1) x =
    rule (row t (x-1)) (row t x) (row t (x+1)) := by
  have tab : ∀ i : Fin 8, ∀ j : Fin 4, row (i.val+1) (j.val:Int) =
      rule (row i.val (j.val-1 : Int)) (row i.val (j.val:Int))
        (row i.val (j.val+1:Int)) := by decide +kernel
  have h := tab ⟨t%8,by omega⟩ ⟨(x%4).toNat,by omega⟩
  unfold row at *
  dsimp only at h
  rw [show (t%8+1)%8=(t+1)%8 by omega,show t%8%8=t%8 by omega,
      show (((x%4).toNat:Int)+1)%4=(x+1)%4 by omega,
      show (((x%4).toNat:Int)-1+1)%4=(x-1+1)%4 by omega,
      show (((x%4).toNat:Int)+1+1)%4=(x+1+1)%4 by omega] at h
  exact h

theorem infinite_west (k : Nat) : row 0 (-4*(k:Int)-1)=true := by
  unfold row
  rw [show (-4*(k:Int)-1+1)%4=0 by omega]
  decide

def W (t : Nat) := a t=false ∧ c t=false
def Black (t : Nat) := a t=true ∧ c t=true
def J (t : Nat) := (c t && c (t+1))=true
def H (Q t : Nat) := Rec W Q t ∨ Rec J Q t

private theorem same {p : Nat → Prop} {Q : Nat} (h : 0<Q) (d : 8 ∣ Q)
    (f : ∀ i j : Nat, i%8=j%8 → (p i ↔ p j)) (t : Nat) : Rec p Q t ↔ p t := by
  constructor
  · intro r
    obtain ⟨i,_,m,x⟩ := r 0
    exact (f i t (Cyclic.lift_mod d m)).mp x
  · intro r N
    have m := Nat.add_mul_mod_self_right t N Q
    have g := Nat.mul_le_mul_left N h
    rw [Nat.mul_one] at g
    exact ⟨t+N*Q,by omega,m,(f _ _ (Cyclic.lift_mod d m)).mpr r⟩

private theorem white {Q : Nat} (h : 0<Q) (d : 8 ∣ Q) (t : Nat) :
    Rec W Q t ↔ W t := same (p:=W) h d (fun i j m => by unfold W a c row;rw [m]) t

private theorem head {Q : Nat} (h : 0<Q) (d : 8 ∣ Q) (t : Nat) :
    H Q t ↔ W t ∨ J t := by
  have f (i j : Nat) (m : i%8=j%8) : J i ↔ J j := by
    unfold J c row
    rw [m,show (i+1)%8=(j+1)%8 by omega]
  rw [H,white h d,same h d f]

theorem separated {Q : Nat} (h : 0<Q) (d : 8 ∣ Q) (r : Nat) :
    Rec W Q r → ¬Rec Black Q r := by
  have f (i j : Nat) (m : i%8=j%8) : Black i ↔ Black j := by
    unfold Black a c row
    rw [m]
  rw [white h d,same h d f]
  intro u v
  have m := u.1.symm.trans v.1
  contradiction

/-- The exact four-tick analogue of Reset.Loss, with all recurrent
classes computed on this whole-line solution. -/
theorem repeats {Q : Nat} (h : 0<Q) (d : 8 ∣ Q) (N : Nat) :
    ∃ t, N≤t ∧ H Q t ∧ Rec W Q (t+4) ∧
      (∀ j, 0<j → j<4 → ¬H Q (t+j) ∧ a (t+j)=true) ∧
      a t=false ∧ c (t+1)=true ∧ c (t+4)=false ∧ e (t+4)=false := by
  let t := 8*N+6
  have k (j : Nat) (p : 0<j) (q : j<4) : ¬H Q (t+j) ∧ a (t+j)=true := by
    rw [head h d]
    unfold W J a c row
    rw [show (t+j)%8=(6+j)%8 by dsimp [t];omega,
        show (t+j+1)%8=(6+j+1)%8 by dsimp [t];omega]
    have s : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases s with rfl|rfl|rfl <;> decide
  refine ⟨t,by dsimp [t];omega,?_,?_,k,?_⟩
  · rw [head h d]
    unfold W J a c row
    rw [show t%8=6 by dsimp [t];omega,show (t+1)%8=7 by dsimp [t];omega]
    decide
  · rw [white h d]
    unfold W a c row
    rw [show (t+4)%8=2 by dsimp [t];omega]
    decide
  · unfold a c e row
    rw [show t%8=6 by dsimp [t];omega,show (t+1)%8=7 by dsimp [t];omega,
        show (t+4)%8=2 by dsimp [t];omega]
    decide

end Ruliology.CellularAutomata.Rule30Orbit.Ring
