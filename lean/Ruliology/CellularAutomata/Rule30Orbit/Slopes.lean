module

public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry
public import Ruliology.CellularAutomata.Rule30Orbit.Bands

/-!
# Rule 30 orbit comparisons — Slopes

Pull back oblique matches to a confined patch. Obtain displacement and
Hamming bounds, with a counterexample to uniformly varying the time lag.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Oblique
open Rule30Jen Rule30Diagonals EscapePatch
set_option maxHeartbeats 2500000

def Window (t j w : Nat) := (List.range w).map (fun i => D (j+i) t)

private theorem equal {t j j' w : Nat} (e : Window t j w=Window t j' w)
    (i : Nat) (b : i<w) : D (j+i) t=D (j'+i) t := by
  have g := congrArg (fun x => x[i]?) e
  simpa [Window,List.getElem?_map,b] using g

/-- The earliest bit of a p-tick cone is permutive. -/
private theorem fan (t p : Nat) (a b : Int)
    (eq : ∀ i : Int, 0<i → i≤2*p → cell t (a+i)=cell t (b+i)) :
    cell (t+p) (a+p)=cell (t+p) (b+p) ↔ cell t a=cell t b := by
  induction p generalizing a b with
  | zero => simp
  | succ p ih =>
    have h (i : Int) (l : 1≤i) (u : i≤2) :
        cell (t+p) (a+p+i)=cell (t+p) (b+p+i) := by
      rw [show a+p+i=a+i+p by omega,show b+p+i=b+i+p by omega]
      apply (ih _ _ (fun j v w => by rw [Int.add_assoc,Int.add_assoc];exact eq _ (by omega) (by omega))).mpr
      exact eq _ (by omega) (by omega)
    have ih' := ih a b (fun j v w => eq j v (by omega))
    rw [←Nat.add_assoc,cell,cell,
      show a+((p+1:Nat):Int)-1=a+p by omega,show b+((p+1:Nat):Int)-1=b+p by omega,
      show a+((p+1:Nat):Int)+1=a+p+2 by omega,show b+((p+1:Nat):Int)+1=b+p+2 by omega,
      show a+((p+1:Nat):Int)=a+p+1 by omega,show b+((p+1:Nat):Int)=b+p+1 by omega,
      h 1 (by omega) (by omega),h 2 (by omega) (by omega),←ih']
    exact (show ∀ a b c d : Bool, rule a c d=rule b c d ↔ a=b by decide) _ _ _ _

def width (p : Nat) (k : Int) := (p-k).toNat+(k-p).toNat+2*p
def Match (p : Nat) (k : Int) (t j : Nat) := cell (t+p) ((j:Int)-t+k)=D j t

/-- Distinct leading positions force the earliest from later bits. -/
private theorem back {p t x y : Nat} {k : Int} (a : k≠(p:Int))
    (u : Match p k t (x+(p-k).toNat)) (v : Match p k t (y+(p-k).toNat))
    (h : ∀ i : Nat, 0<i → i≤width p k → D (x+i) t=D (y+i) t) :
    D x t=D y t := by
  unfold Match D at *
  unfold width at h
  by_cases b : k<(p:Int)
  · have q := h (p-k).toNat (by omega) (by omega)
    rw [show (↑(x+(p-k).toNat):Int)-t+k=(x:Int)-t+p by omega] at u
    rw [show (↑(y+(p-k).toNat):Int)-t+k=(y:Int)-t+p by omega] at v
    refine (fan t p _ _ ?_).mp (u.trans (q.trans v.symm))
    intro i l w
    have h' := h i.toNat (by omega) (by omega)
    rwa [show (↑(x+i.toNat):Int)-t=(x:Int)-t+i by omega,
      show (↑(y+i.toNat):Int)-t=(y:Int)-t+i by omega] at h'
  · rw [show (p-k).toNat=0 by omega,Nat.add_zero] at u v
    rw [←u,←v,show (x:Int)-t+k=(x:Int)-t+(k-p)+p by omega,
      show (y:Int)-t+k=(y:Int)-t+(k-p)+p by omega]
    apply (fan t p _ _ ?_).mpr
    · have h' := h (k-p).toNat (by omega) (by omega)
      rwa [show (↑(x+(k-p).toNat):Int)-t=(x:Int)-t+(k-p) by omega,
           show (↑(y+(k-p).toNat):Int)-t=(y:Int)-t+(k-p) by omega] at h'
    · intro i l w
      have h' := h (k-p+i).toNat (by omega) (by omega)
      rwa [show (↑(x+(k-p+i).toNat):Int)-t=(x:Int)-t+(k-p)+i by omega,
           show (↑(y+(k-p+i).toNat):Int)-t=(y:Int)-t+(k-p)+i by omega] at h'

def priceAt (p : Nat) (k : Int) (m : Nat) :=
  m+1+(p-k).toNat+2^(width p k)+price m (2^(width p k))

theorem band (p m t : Nat) (k : Int) (a : k≠(p:Int)) (old : priceAt p k m≤t) :
    ∃ j, m≤j ∧ j≤priceAt p k m ∧ ¬Match p k t j := by
  apply Classical.byContradiction
  intro none
  let w := width p k
  let N := 2^w
  let r := m+1+price m N
  obtain ⟨i,j,l,b,e⟩ := pigeonhole w (fun i => Window t (r+i) w) (by simp [Window])
  let L := j-i
  have s : 0<L := by unfold L;omega
  have u : L≤N := by unfold L N;omega
  have f (x : Nat) (a : m≤x) (b : x<r+j) : Match p k t (x+(p-k).toNat) :=
    Classical.byContradiction (fun z => none ⟨_,by omega,by unfold priceAt;unfold r N w at *;omega,z⟩)
  have q : ∀ n x, x+n+1=r+i → m≤x → D x t=D (x+L) t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x eq low
      apply back a (f x low (by omega)) (f (x+L) (by omega) (by unfold L;omega))
      intro z g h
      rw [show x+L+z=x+z+L by omega]
      by_cases c : x+z<r+i
      · exact ih (n-z) (by omega) (x+z) (by omega) (by omega)
      · have g := equal e (x+z-(r+i)) (by unfold w; omega)
        rwa [show r+i+(x+z-(r+i))=x+z by omega,
          show r+j+(x+z-(r+i))=x+z+L by unfold L;omega] at g
  let C := t-r
  have v : r≤t := by unfold priceAt at old;unfold r N w at *;omega
  apply impossible (m:=m) (t:=t) (C:=C) s
  · apply Nat.le_trans (cost_mono u)
    unfold cost C r at *
    omega
  · intro z g h
    exact q (r+i-z-1) z (by unfold C at h;omega) g
end Ruliology.CellularAutomata.Rule30Orbit.Oblique

namespace Ruliology.CellularAutomata.Rule30Orbit.Characteristic
open Rule30Jen Rule30Diagonals Rule30LeftUnbounded Oblique
set_option maxHeartbeats 2400000

/-- The right-moving coordinate q=j-2t stays fixed under (p,+p). -/
def X (t : Nat) (q : Int) := cell t (q+t)
def Repeat (p t : Nat) (lo hi : Int) := ∀ q, lo≤q → q≤hi → X (t+p) q=X t q

private theorem step (t : Nat) (q : Int) :
    X (t+1) q = rule (X t q) (X t (q+1)) (X t (q+2)) := by
  unfold X
  rw [cell,show q+((t+1:Nat):Int)-1=q+t by omega,
    show q+((t+1:Nat):Int)+1=q+2+t by omega,
    show q+((t+1:Nat):Int)=q+1+t by omega]

/-- A lagged match moves forward with fixed left endpoint at cost 2 per step. -/
theorem propagate {p t : Nat} {a b : Int} (e : Repeat p t a b) (i : Nat) :
    Repeat p (t+i) a (b-2*i) := by
  induction i with
  | zero => simpa using e
  | succ i ih =>
    intro q l u
    rw [show t+(i+1)+p=t+i+p+1 by omega,←Nat.add_assoc,step,step,
      ih _ l (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

/-- Every positive multiple is available at the same left endpoint. -/
theorem copies {p t : Nat} {a b : Int} (e : Repeat p t a b) (i : Nat) :
    Repeat (i*p) t a (b-2*(↑(i*p):Int)) := by
  induction i with
  | zero => intro q _ _;simp
  | succ i ih =>
    intro q l u
    rw [Nat.succ_mul,←Nat.add_assoc]
    rw [Nat.succ_mul] at u
    exact (propagate e (i*p) _ l (by omega)).trans (ih _ l (by omega))

/-- A single common black cell selects the entire predecessor on its west. -/
theorem reverse {L t : Nat} {a b : Int} (out : Repeat L (t+1) a b)
    (u : X t b=true) (v : X (t+L) b=true) : Repeat L t a b := by
  intro q l h
  obtain ⟨i,z⟩ : ∃ i : Nat, q=b-i := ⟨(b-q).toNat,by omega⟩
  subst q
  clear h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simpa using v.trans u.symm
    | succ i =>
      let y := b-((i+1:Nat):Int)
      have o := out y l (by unfold y;omega)
      rw [show t+1+L=t+L+1 by omega,step,step,
        show y+1=b-i by unfold y;omega,ih i (by omega) (by omega)] at o
      have eq : (X t (b-i) || X (t+L) (y+2))=(X t (b-i) || X t (y+2)) := by
        cases i with
        | zero => simp [u]
        | succ i =>
          rw [show y+2=b-i by unfold y;omega,ih i (by omega) (by omega)]
      unfold rule at o
      rw [eq] at o
      exact (show ∀ a b c : Bool, xor a c=xor b c → a=b by decide) _ _ _ o

/-- Two permanent black diagonals in one class modulo 2p. -/
theorem anchors (p m : Nat) (hp : 0<p) :
    ∃ j n A, m≤j ∧ ∀ u, A≤u → D j u=true ∧ D (j+2*((n+1)*p)) u=true := by
  let black := fun j => ∃ T, ∀ t, T≤t → D j t=true
  let pick (N : Nat) := Classical.choose (D_infinitely_many_black N)
  have spec (N : Nat) : N<pick N ∧ black (pick N) :=
    Classical.choose_spec (D_infinitely_many_black N)
  let seq : Nat → Nat := Nat.rec (motive:=fun _ => Nat) (pick m) (fun _ b => pick b)
  have grow (i : Nat) : seq i < seq (i+1) := (spec (seq i)).1
  have mem (i : Nat) : m≤seq i ∧ black (seq i) := by
    induction i with
    | zero => exact ⟨Nat.le_of_lt (spec _).1,(spec _).2⟩
    | succ i ih => exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (grow i)),(spec _).2⟩
  have inc (i j : Nat) (l : i<j) : seq i<seq j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i=j
      · rw [e];exact grow j
      · exact Nat.lt_trans (ih (by omega)) (grow j)
  have pair : ∃ i j, i<j ∧ seq i%(2*p)=seq j%(2*p) := by
    apply Classical.byContradiction
    intro no
    have k := Rule30LeftUnbounded.pigeonhole (2*p) (2*p+1) (fun i => seq i%(2*p))
      (fun i _ => Nat.mod_lt _ (by omega))
      (fun i j _ _ e => by
        rcases Nat.lt_trichotomy i j with b|b|b
        · exact False.elim (no ⟨i,j,b,e⟩)
        · exact b
        · exact False.elim (no ⟨j,i,b,e.symm⟩))
    omega
  obtain ⟨i,j,l,e⟩ := pair
  obtain ⟨mi,A,f⟩ := mem i
  obtain ⟨_,B,g⟩ := mem j
  have a := Nat.mod_add_div (seq i) (2*p)
  have b := Nat.mod_add_div (seq j) (2*p)
  have lt := inc i j l
  have d : seq i/(2*p)<seq j/(2*p) :=
    Nat.lt_of_mul_lt_mul_left (by omega : 2*p*(seq i/(2*p))<2*p*(seq j/(2*p)))
  let n := seq j/(2*p)-seq i/(2*p)-1
  refine ⟨seq i,n,A+B,mi,fun u h => ⟨f _ (by omega),?_⟩⟩
  rw [show n+1=seq j/(2*p)-seq i/(2*p) by unfold n;omega,
    Nat.mul_comm (_-_) p,←Nat.mul_assoc,Nat.mul_sub,
    show seq i+(2*p*(seq j/(2*p))-2*p*(seq i/(2*p)))=seq j by omega]
  exact g _ (by omega)

/-- First recover a match against a positively shifted copy fixed by
the two anchors. Every positive copy has the same predecessor here,
because every such predecessor is formed after the original observation. -/
theorem backward {p n j t : Nat} {a b : Int} (hp : 0<p)
    (x : D j t=true) (y : D (j+2*((n+1)*p)) (t+(n+1)*p)=true)
    (room : (j:Int)+2*(↑((n+1)*p):Int)≤b+2*t)
    (h : Repeat p (t+1) a b) : Repeat p t a ((j:Int)-2*t) := by
  let L := (n+1)*p
  have e : X t ((j:Int)-2*t)=true := by
    unfold X;rw [show (j:Int)-2*t+t=j-t by omega];exact x
  have u : X (t+L) ((j:Int)-2*t)=true := by
    unfold X
    rw [show (j:Int)-2*t+↑(t+L : Nat)=↑(j+2*L:Nat)-↑(t+L:Nat) by omega];exact y
  have same : Repeat L t a ((j:Int)-2*t) := by
    apply reverse _ e u
    exact fun i l r => copies h (n+1) i l (by omega)
  have lift := copies (propagate h (p-1)) n
  intro i l r
  have z := lift i l (by rw [Nat.succ_mul] at room;omega)
  rw [show t+1+(p-1)=t+p by omega,
      show t+p+n*p=t+L by unfold L;rw [Nat.succ_mul];omega] at z
  exact z.symm.trans (same i l r)

/-- To recover a prescribed predecessor square one needs only a finite
output interval and a sufficiently late observation. -/
theorem pullback {p : Nat} (hp : 0<p) (m : Nat) (r : Nat) :
    ∃ B : Nat, ∀ t : Nat, B≤t → ∀ a b : Int, a+2*t≤m → B≤b+2*t →
      Repeat p t a b → Repeat p (t-r) a (-2*(↑(t-r:Nat):Int)) := by
  induction r with
  | zero =>
    exact ⟨0,fun t _ a b _ right e => fun i l u => e i l (by omega)⟩
  | succ r ih =>
    obtain ⟨V,k⟩ := ih
    obtain ⟨j,n,A,lo,g⟩ := anchors p V hp
    refine ⟨V+A+j+2*((n+1)*p)+2,?_⟩
    rintro (_|t) old a b l w e
    · omega
    have x := (g t (by omega)).1
    have y := (g (t+(n+1)*p) (by omega)).2
    have z := backward hp x y (by omega : (j:Int)+2*(↑((n+1)*p):Int)≤b+2*t) e
    rw [Nat.succ_sub_succ_eq_sub]
    exact k t (by omega) a _ (by omega) (by omega) z

/-- Even at velocity +1, arbitrary long matches starting at a fixed
moving-left depth cannot occur on sufficiently old singleton rows. -/
theorem band {p : Nat} (hp : 0<p) (m : Nat) :
    ∃ B : Nat, m<B ∧ ∀ t, B≤t → ∃ j, m≤j ∧ j≤B ∧ ¬Match p (p:Int) t j := by
  obtain ⟨C,g⟩ := pullback hp m (m+p)
  refine ⟨C+m+p,by omega,fun t v => ?_⟩
  apply Classical.byContradiction
  intro no
  let a := (m:Int)-2*t
  let b := (↑(C+m+p:Nat):Int)-2*t
  have h : Repeat p t a b := by
    intro i l u
    let j := (i+2*t).toNat
    have w : Match p (p:Int) t j :=
      Classical.byContradiction (fun bad => no ⟨j,by unfold j a at *;omega,
        by unfold j b at *;omega,bad⟩)
    unfold Match D at w
    unfold X
    rw [show i+↑(t+p:Nat)=↑j-t+p by unfold j a at *;omega,
      show i+t=↑j-t by unfold j a at *;omega]
    exact w
  let s := t-(m+p)
  have k := g t (by omega) _ _ (by unfold a;omega) (by unfold b;omega) h
      (-2*(↑(s+p:Nat):Int)) (by unfold a s;omega) (by unfold s;omega)
  change X (s+p) _=X s _ at k
  unfold X at k
  rw [show -2*(↑(s+p:Nat):Int)+↑(s+p:Nat)= -(↑(s+p:Nat):Int) by omega,cell_left_edge,
    cell_eq_false_of_lt s _ (by omega)] at k
  contradiction
end Ruliology.CellularAutomata.Rule30Orbit.Characteristic

namespace Ruliology.CellularAutomata.Rule30Orbit.AllSlopes
open Rule30Jen Rule30Diagonals Oblique
set_option maxHeartbeats 2000000

/-- Every non-identity displacement has a finite detecting band beyond
each chosen depth from the advancing left edge. -/
theorem band {p : Nat} {k : Int} (h : 0<p ∨ k≠0) (m : Nat) :
    ∃ B : Nat, m<B ∧ ∀ t, B≤t → ∃ j, m≤j ∧ j≤B ∧ ¬Match p k t j := by
  by_cases e : k=(p:Int)
  · subst k
    exact Characteristic.band (by omega) m
  · exact ⟨priceAt p k m,by have := Nat.two_pow_pos (width p k);unfold priceAt;omega,fun t => Oblique.band p m t k e⟩

/-- The witnesses can all be forced into a fixed band independent of age.
The order of quantifiers is important. The sites within the band may vary. -/
theorem inside {p : Nat} {k : Int} (h : 0<p ∨ k≠0) (m n : Nat) :
    ∃ B : Nat, m≤B ∧ ∀ t, B≤t → ∃ f : Nat → Nat,
      (∀ i, i<n → m≤f i ∧ f i≤B ∧ ¬Match p k t (f i)) ∧
      ∀ i j, i<j → j<n → f i<f j := by
  induction n with
  | zero => exact ⟨m,by omega,fun _ _ => ⟨fun _ => m,by intros;omega,by intros;omega⟩⟩
  | succ n ih =>
    obtain ⟨A,o,u⟩ := ih
    obtain ⟨B,b,v⟩ := band h (A+1)
    refine ⟨B,by omega,fun t z => ?_⟩
    obtain ⟨f,c,d⟩ := u t (by omega)
    obtain ⟨r,l,q,e⟩ := v t z
    let g (i : Nat) := if i=n then r else f i
    refine ⟨g,?_,?_⟩
    · intro i w
      unfold g
      split
      · exact ⟨by omega,q,e⟩
      · obtain ⟨a,a',p⟩ := c i (by omega)
        exact ⟨a,by omega,p⟩
    · intro i j x w
      unfold g
      rw [ite_eq_right (by omega)]
      split
      · have z := (c i (by omega)).2.1
        omega
      · exact d i j x (by omega)

/-- Even with arbitrary fixed edge and central margins removed in both rows,
the Hamming distance for any nontrivial space-time displacement tends to infinity. -/
theorem hamming {p : Nat} {k : Int} (h : 0<p ∨ k≠0) (m z n : Nat) :
    ∃ T : Nat, ∀ t, T≤t → ∃ f : Nat → Int,
      (∀ i, i<n → m-(t:Int)≤f i ∧ f i< -(z:Int) ∧
        m-(↑(t+p:Nat):Int)≤f i+k ∧ f i+k< -(z:Int) ∧
        cell (t+p) (f i+k)≠cell t (f i)) ∧
      ∀ i j, i<j → j<n → f i<f j := by
  obtain ⟨B,_,c⟩ := inside h (m+(-k).toNat) n
  refine ⟨B+z+k.toNat+1,fun t u => ?_⟩
  obtain ⟨g,b,r⟩ := c t (by omega)
  refine ⟨fun i => (g i:Int)-t,?_,fun i j x v => by have := r i j x v; dsimp only;omega⟩
  intro i v
  obtain ⟨a,d,w⟩ := b i v
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,w⟩

end Ruliology.CellularAutomata.Rule30Orbit.AllSlopes

namespace Ruliology.CellularAutomata.Rule30Orbit.Uniform
open Rule30Jen Rule30Diagonals AllAges
set_option maxHeartbeats 1800000

/-- Relative to the later left edge, age x+p, compare the bit at depth j
against the earlier bit at depth j−d. The physical displacement is d−p.
Negative depths of the earlier row are the known white exterior. -/
def Differ (x p d j : Nat) :=
    cell x ((j:Int)-d-x) ≠ D j (x+p)

def Detect (p d m B : Nat) :=
    ∀ x, B≤x+p → ∃ j, m≤j ∧ j≤B ∧ Differ x p d j

theorem one (p d m : Nat) (hp : 0<p) : ∃ B, Detect p d m B := by
  obtain ⟨A,_,u⟩ := AllSlopes.band (p:=p) (k:=(d:Int)-p) (.inl hp) m
  refine ⟨A+p+d,fun x old => ?_⟩
  obtain ⟨j,b,g,e⟩ := u x (by omega)
  refine ⟨j+d,by omega,by omega,?_⟩
  unfold Differ D
  unfold Oblique.Match D at e
  rw [show ((↑(j+d):Int)-d-x)=(j:Int)-x by omega,
      show ((↑(j+d):Int)-↑(x+p:Nat))=(j:Int)-x+(d-p) by omega]
  exact Ne.symm e

private theorem finite {q : Nat → Nat → Prop} (n : Nat)
    (e : ∀ i, i≤n → ∃ B, q i B)
    (mono : ∀ i a b, a≤b → q i a → q i b) :
    ∃ B, ∀ i, i≤n → q i B := by
  induction n with
  | zero =>
    obtain ⟨B,v⟩ := e 0 (by decide)
    exact ⟨B,fun i h => by rwa [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨A,u⟩ := ih (fun i h => e i (by omega))
    obtain ⟨B,v⟩ := e (n+1) (by omega)
    refine ⟨A+B,fun i h => ?_⟩
    by_cases hi : i=n+1
    · rw [hi]; exact mono _ _ _ (by omega) v
    · exact mono _ _ _ (by omega) (u _ (by omega))

theorem extend {p d m A B : Nat} (le : A≤B) (u : Detect p d m A) :
    Detect p d m B := by
  intro x b
  obtain ⟨j,g,e,z⟩ := u x (by omega)
  exact ⟨j,g,by omega,z⟩

/-- G can grow arbitrarily fast. Only finitely many permitted time
lags at each fixed relative displacement are needed. -/
theorem uniform (G : Nat → Nat) (m : Nat) :
    ∃ B, m≤B ∧ ∀ p d, 0<p → p≤G d → Detect p d m B := by
  have f (d : Nat) : ∃ A, ∀ p, p≤G d → 0<p → Detect p d m A := by
    apply finite (q:=fun p B => 0<p → Detect p d m B)
    · intro p _
      by_cases hp : 0<p
      · obtain ⟨b,u⟩ := one p d m hp
        exact ⟨b,fun _ => u⟩
      · exact ⟨0,fun e => False.elim (hp e)⟩
    · exact fun i a b l u g => extend l (u g)
  obtain ⟨A,u⟩ := finite (q:=fun d a => ∀ p, p≤G d → 0<p → Detect p d m a)
    (reach m) (fun d _ => f d) (fun d _ _ l v p w g => extend l (v p w g))
  refine ⟨A+reach m+m,by omega,fun p d hp q => ?_⟩
  by_cases near : d≤reach m
  · exact extend (by omega) (u d near p q hp)
  intro x old
  obtain ⟨j,l,b,v⟩ := nonzero (m:=m) (y:=x+p) (by omega)
  refine ⟨j,l,by omega,?_⟩
  unfold Differ
  rw [v,cell_eq_false_of_lt _ _ (by omega)]
  decide

theorem many (G : Nat → Nat) (m n : Nat) :
    ∃ B, m≤B ∧ ∀ x p d, 0<p → p≤G d → B≤x+p → ∃ a : Nat → Nat,
      (∀ i, i<n → m≤a i ∧ a i≤B ∧ Differ x p d (a i)) ∧
      ∀ i j, i<j → j<n → a i<a j := by
  induction n with
  | zero => exact ⟨m,by omega,fun _ _ _ _ _ _ => ⟨fun _ => 0,by intros;omega,by intros;omega⟩⟩
  | succ n ih =>
    obtain ⟨A,g,v⟩ := ih
    obtain ⟨B,q,w⟩ := uniform G (A+1)
    refine ⟨B,by omega,fun x p d f c old => ?_⟩
    obtain ⟨a,b,l⟩ := v x p d f c (by omega)
    obtain ⟨j,s,u,z⟩ := w p d f c x old
    refine ⟨fun i => if i=n then j else a i,?_,?_⟩
    · intro i h
      dsimp only
      split
      · exact ⟨by omega,u,z⟩
      · obtain ⟨r,t,y⟩ := b i (by omega)
        exact ⟨r,by omega,y⟩
    · intro i k e r
      dsimp only
      rw [ite_eq_right (by omega)]
      split
      · have := (b i (by omega)).2.1;omega
      · exact l _ _ e (by omega)

end Ruliology.CellularAutomata.Rule30Orbit.Uniform

namespace Ruliology.CellularAutomata.Rule30Orbit.Limit
open Rule30Jen Rule30Diagonals Uniform

/-- At fixed displacement d=0, allowing all time lags defeats
even one guaranteed discrepancy. The ages can be arbitrarily late. -/
theorem exact {B x : Nat} (late : 2^B ≤ x) :
    ∀ j, j≤B → ¬Differ x (2^B) 0 j := by
  have e := Clocks.edges (n:=B) (x:=x) (y:=x+2^B) late
      (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) (by rw [Nat.add_mod_right])
  intro j hj
  unfold Differ
  rw [show (j:Int)-↑(0:Nat)-x=(j:Int)-x by omega]
  exact fun g => g (e j hj 0).2

end Ruliology.CellularAutomata.Rule30Orbit.Limit
