module

public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry
public import Ruliology.CellularAutomata.Rule30Orbit.Discrepancy
public import Ruliology.CellularAutomata.Rule30Orbit.Eastern
public import Ruliology.CellularAutomata.Rule30Orbit.Forecast
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30StripCertificates

/-!
# Rule 30 orbit comparisons — Families

Use the moving boundary and phase classes to pin observations at
different ages. Give conditional criteria from families of separated visits.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.ReturnFour
open Rule30Jen Rule30Prize Rule30MaskedJen Rule30StripCertificates Rule30Realization
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def clock (t : Nat) := decide (3 ≤ t%8)
def head (t : Nat) := (130 : Nat).testBit (t%8)
def lane (t k : Nat) := (([1,67,38,125,1,67,38,125] : List Nat).getD (t%8) 0).testBit (k%7)
def west (t : Nat) : Nat → Bool
  | 0 => clock t
  | 1 => head t
  | k+2 => lane t k

def states (i : Nat) := ([
    [2,42,106,170,298,554,874,1066,1194,1514,1578,1642,1834,2090,2154,2346,2602,2922,3178,3242,3370,3562,3626,3882],
    [7,107,171,427,491,875,939,1003,1067,1323,1515,1643,1707,1899,1963,2055,2155,2219,2347,2475,2539,2923,2987,3051,3115,3179,3243,3371,3691,3947,4011,4075],
    [9,41,169,297,425,553,681,937,1065,1193,1321,1513,1641,1705,1961,2057,2089,2217,2345,2473,2601,2729,2985,3081,3113,3241,3369,3497,3561,3625,3689,3753,4073],
    [31,47,111,175,431,687,879,943,1007,1071,1199,1519,1567,1647,1711,1903,1967,2079,2159,2223,2479,2735,2927,2991,3055,3103,3119,3183,3247,3503,3567,3695,3759,3951,4015,4079],
    [32,96,160,288,416,672,800,928,1056,1184,1312,1568,1632,1696,1952,2080,2144,2208,2336,2464,2720,2848,2976,3104,3232,3360,3488,3680,3744,4000],
    [113,177,433,689,881,945,1009,1201,1521,1649,1713,1969,2161,2225,2481,2545,2737,2929,2993,3057,3185,3249,3505,3569,3697,3761,4017,4081],
    [26,154,410,666,922,1050,1178,1306,1690,1946,2074,2202,2330,2458,2714,2970,3098,3226,3354,3482,3610,3738,3994],
    [42,234,490,746,810,1258,1450,1578,1770,2026,2090,2282,2538,2794,3114,3306,3498,3562,3626,3818,4010,4074]] : List (List Nat)).getD (i%8) []

private def test (i x : Nat) : Bool :=
  (stripStep 12 (clock i) false x ∈ states (i+1)) &&
  (stripStep 12 (clock i) true x ∈ states (i+1)) &&
  (rule (head i) (clock i) (x.testBit 0) == clock (i+1))

private theorem table : ∀ i : Fin 8, (states i.val).all (test i.val)=true :=
  by decide +kernel

private theorem valid {t x : Nat} (mem : x ∈ states t) :
    rule (head t) (clock t) (x.testBit 0) = clock (t+1) ∧
    ∀ b, stripStep 12 (clock t) b x ∈ states (t+1) := by
  have z := table ⟨t%8,by omega⟩
  change (states (t%8)).all (test (t%8)) = true at z
  have eq : states (t%8) = states t := by simp [states]
  rw [eq] at z
  have h := List.all_eq_true.mp z x mem
  simp only [test,states,clock,head,Nat.mod_mod,
    show (t%8+1)%8=(t+1)%8 by omega, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.2,fun b => by cases b;exact h.1.1;exact h.1.2⟩

private theorem law (t d : Nat) :
    rule (west t (d+2)) (west t (d+1)) (west t d) = west (t+1) (d+1) := by
  match d with
  | 0 =>
    have l : ∀ i : Fin 8, rule (lane i.val 0) (head i.val) (clock i.val)
        = head (i.val+1) := by decide +kernel
    simpa only [west,lane,head,clock,Nat.mod_mod,show (t%8+1)%8=(t+1)%8 by omega] using
      l ⟨t%8,by omega⟩
  | 1 =>
    have l : ∀ i : Fin 8, rule (lane i.val 1) (lane i.val 0) (head i.val)
        = lane (i.val+1) 0 := by decide +kernel
    simpa only [west,lane,head,clock,Nat.mod_mod,show (t%8+1)%8=(t+1)%8 by omega] using
      l ⟨t%8,by omega⟩
  | k+2 =>
    have l : ∀ i : Fin 8, ∀ j : Fin 7, rule (lane i.val (j.val+2)) (lane i.val (j.val+1))
        (lane i.val j.val) = lane (i.val+1) (j.val+1) := by decide +kernel
    change rule (lane t (k+2)) (lane t (k+1)) (lane t k) = lane (t+1) (k+1)
    simpa only [lane,Nat.mod_mod,show (t%8+1)%8=(t+1)%8 by omega,
      show (k%7+1)%7=(k+1)%7 by omega,show (k%7+2)%7=(k+2)%7 by omega] using
      l ⟨t%8,by omega⟩ ⟨k%7,by omega⟩

/-- A generic history lets the same certificate cover the singleton and the obstruction. -/
def History (X : Nat → Int → Bool) :=
  ∀ t i, X (t+1) i = rule (X t (i-1)) (X t i) (X t (i+1))

def East (X : Nat → Int → Bool) (t x : Nat) :=
  x < 2^12 ∧ ∀ i, i<12 → x.testBit i = X t (1+i)

private theorem advance {X : Nat → Int → Bool} (h : History X) {t x : Nat}
    (e : East X t x) (c : X t 0=clock t) :
    East X (t+1) (stripStep 12 (clock t) (X t 13) x) := by
  refine ⟨stripStep_lt _ _ _ _,fun i l => ?_⟩
  rw [testBit_stripStep _ _ _ x e.1 i l,h]
  have left : (if i=0 then clock t else x.testBit (i-1)) = X t (1+(i:Int)-1) := by
    split
    · rw [← c]
      congr 1
      omega
    · rw [e.2 (i-1) (by omega)]
      congr 1
      omega
  have right : (if i+1=12 then X t 13 else x.testBit (i+1)) = X t (1+(i:Int)+1) := by
    split
    · congr 1
      omega
    · rw [e.2 (i+1) (by omega)]
      congr 1
  rw [left,e.2 i l,right]

theorem induced {X : Nat → Int → Bool} (h : History X) {x N : Nat}
    (e : East X 0 x) (mem : x∈states 0)
    (trace : ∀ t, t≤N → X t 0=clock t) :
    ∀ d t, d+t≤N → X t (-(d:Int))=west t d := by
  have run (t : Nat) (l : t≤N) : ∃ r, East X t r ∧ r∈states t := by
    induction t with
    | zero => exact ⟨x,e,mem⟩
    | succ t ih =>
      obtain ⟨r,q,z⟩ := ih (by omega)
      exact ⟨_,advance h q (trace t (by omega)),(valid z).2 _⟩
  have inject (a b c d : Bool) (eq : rule a c d=rule b c d) : a=b :=
    (show ∀ a b c d, rule a c d=rule b c d → a=b by decide) a b c d eq
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t l
    match d with
    | 0 => exact trace _ (by omega)
    | 1 =>
      obtain ⟨r,f,v⟩ := run t (by omega)
      have y : r.testBit 0=X t 1 := f.2 0 (by omega)
      have z := h t 0
      rw [trace (t+1) (by omega),trace t (by omega)] at z
      change clock (t+1)=rule (X t (-1)) (clock t) (X t 1) at z
      rw [← y] at z
      exact inject _ _ _ _ (z.symm.trans (valid v).1.symm)
    | k+2 =>
      have z := h t (-((k+1:Nat):Int))
      rw [show -((k+1:Nat):Int)-1=-((k+2:Nat):Int) by omega,
          show -((k+1:Nat):Int)+1=-(k:Int) by omega,
          ih (k+1) (by omega) (t+1) (by omega),ih (k+1) (by omega) t (by omega),
          ih k (by omega) t (by omega)] at z
      exact inject _ _ _ _ (z.symm.trans (law t k).symm)

private theorem birth (d : Nat) : west 0 d=decide (d%7=2) := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    have all : ∀ j : Fin 7, lane 0 j.val=decide ((j.val+2)%7=2) := by decide +kernel
    simpa only [west,lane,Nat.mod_mod,show (k%7+2)%7=(k+2)%7 by omega] using
      all ⟨k%7,by omega⟩

/-- A genuine obstruction with an infinite west and exactly one eastern black. -/
def exampleRow := conf (fun p => decide (p=2)) clock

theorem example_all (t d : Nat) : evol exampleRow t (-(d:Int))=west t d := by
  have e : East (evol exampleRow) 0 2 := by
    have a : ∀ i : Fin 12, (2:Nat).testBit i.val =
        evol exampleRow 0 (1+(i.val:Int)) := by decide +kernel
    exact ⟨by decide,fun i g => a ⟨i,g⟩⟩
  exact induced (fun _ _ => rfl) e (by decide) (N:=d+t)
    (fun i _ => (realize _ clock).2 i) d t (by omega)

theorem support :
    (∀ p, 1≤p → exampleRow p=decide (p=2)) ∧
    (∀ d : Nat, exampleRow (-(d:Int))=decide (d%7=2)) :=
  ⟨(realize _ clock).1,fun d => (example_all 0 d).trans (birth d)⟩

theorem separation : (∀ t, evol exampleRow t 0 = clock t) ∧
    (∀ j d : Nat, 0<d → evol exampleRow (8*j) (-(d:Int)) =
      evol exampleRow (8*j+4) (-(d:Int))) ∧
    (∀ j, (evol exampleRow (8*j) 0 && evol exampleRow (8*j+1) 0) ≠
      (evol exampleRow (8*j+4) 0 && evol exampleRow (8*j+5) 0)) := by
  have c (t : Nat) : evol exampleRow t 0=clock t := example_all t 0
  refine ⟨c,?_,?_⟩
  · intro j d pos
    rw [example_all,example_all]
    match d with
    | 0 => omega
    | 1 =>
      simp only [west,head,show 8*j%8=0 by omega,show (8*j+4)%8=4 by omega]
      rfl
    | k+2 =>
      simp only [west,lane,show 8*j%8=0 by omega,show (8*j+4)%8=4 by omega]
      rfl
  · intro j
    rw [c,c,c,c]
    unfold clock
    simp only [show 8*j%8=0 by omega,show (8*j+1)%8=1 by omega,
      show (8*j+4)%8=4 by omega,show (8*j+5)%8=5 by omega]
    decide

/-- The singleton, in contrast, cannot have even this finite stretch of
the clock from a trapped eastern prefix. -/
theorem deadline {T x : Nat} (e : Enc 12 T 0 x) (mem : x∈states 0) :
    ¬ (∀ t, t≤T → center (T+t)=clock t) := by
  intro trace
  let X := fun t => cell (T+t)
  have h : History X := by intro t i; unfold X; rw [← Nat.add_assoc,cell]
  have z : East X 0 x := e
  have w (k : Nat) (l : k≤T) : cell T (-(k:Int))=decide (k%7=2) :=
    (induced h z mem trace k 0 (by omega)).trans (birth k)
  have black := w T (by omega)
  rw [cell_left_edge] at black
  have mod : T%7=2 := of_decide_eq_true black.symm
  obtain ⟨u,eq⟩ : ∃ u, T=u+1 := ⟨T-1,by omega⟩
  have next := w u (by omega)
  rw [eq,cell,show -(u:Int)-1=-((u+1:Nat):Int) by omega,
    cell_eq_false_of_lt u _ (by omega),cell_left_edge] at next
  have k : u%7=2 := of_decide_eq_true (show true=decide (u%7=2) by
    simpa [rule] using next).symm
  omega

end Ruliology.CellularAutomata.Rule30Orbit.ReturnFour

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeGame
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 2000000

/-- The column k starts at its first black at age k. At delay d, supply the
past of this column and all sites strictly to its right through the present.
An unqueried slot returns false. -/
abbrev Tape := Nat → Nat → Bool
def val (k d : Nat) := cell (k+d) k
def tape (k d : Nat) : Tape := fun t j =>
    if t≤d ∧ (t<d ∨ 0<j) then cell (k+t) ((k:Int)+j) else false

theorem keep {d h : Nat} (b : ∀ j, j<d → Per j h)
    {m : Nat} (u : m≤d) (k : Nat) : tape (k+h) m = tape k m := by
  funext t j
  unfold tape
  split
  · next a =>
      by_cases w : t<j
      · rw [cell_eq_false_of_gt _ _ (by omega),cell_eq_false_of_gt _ _ (by omega)]
      have e := b (t-j) (by omega) (k+t)
      unfold R at e
      rwa [show k+t+h=k+h+t by omega,
           show (↑(k+h+t:Nat):Int)-↑(t-j:Nat)=↑(k+h:Nat)+j by omega,
           show (↑(k+t:Nat):Int)-↑(t-j:Nat)=↑k+j by omega] at e
  · rfl

theorem move (d h k : Nat) (f : ∀ t, R d (t+h)= !R d t) :
    val (k+h) d= !val k d := by
  have e := f (k+d)
  unfold R at e
  rwa [show k+d+h=k+h+d by omega,
       show (↑(k+h+d:Nat):Int)-d=↑(k+h:Nat) by omega,
       show (↑(k+d:Nat):Int)-d=↑k by omega] at e

/-- Obtain infinitely many usable times in one residue class. -/
private theorem color {P : Nat} (pos : 0<P) :
    ∃ r, r<P ∧ ∀ A, ∃ h d, P ∣ h ∧ 0<h ∧ A<d ∧ d%P=r ∧
      (∀ j, j<d → Per j h) ∧ (∀ t, R d (t+h)= !R d t) := by
  let can (r A : Nat) := ∃ h d, P ∣ h ∧ 0<h ∧ A<d ∧ d%P=r ∧
      (∀ j, j<d → Per j h) ∧ (∀ t, R d (t+h)= !R d t)
  change ∃ r, r<P ∧ ∀ A, can r A
  apply Classical.byContradiction
  intro no
  have bound (n : Nat) (small : n≤P) : ∃ U, ∀ r A, r<n → U≤A → ¬can r A := by
    induction n with
    | zero => exact ⟨0,by intros;omega⟩
    | succ n ih =>
      obtain ⟨U,w⟩ := ih (by omega)
      obtain ⟨V,x⟩ := Classical.not_forall.mp (show ¬∀ A, can n A from
        fun a => no ⟨n,by omega,a⟩)
      refine ⟨U+V,?_⟩
      intro r A le late a
      by_cases u : r=n
      · subst r
        obtain ⟨h,d,l,b,c,e,f,g⟩ := a
        exact x ⟨h,d,l,b,by omega,e,f,g⟩
      exact w r A (by omega) (by omega) a
  obtain ⟨U,e⟩ := bound P (by omega)
  have p := Nat.mul_pos pos (Nat.two_pow_pos U)
  obtain ⟨d,b,_,_,c,f⟩ := transfer (n:=U) p (Nat.dvd_mul_left _ _)
  exact e _ U (Nat.mod_lt d pos) (by omega)
    ⟨P*2^U,d,Nat.dvd_mul_right _ _,p,b,rfl,c,f⟩

def Guide := Nat → Tape → Bool
def Win (g : Nat → Guide) (d : Nat → Nat) (k n : Nat) : Prop :=
  ∀ i, i<n → val k (d i) = g i (d i) (tape k (d i))

/-- Choose the sample times before the feedback rules. Each successive
choice of column preserves every earlier observation and all earlier wins. -/
theorem program {P : Nat} (p : 0<P) (A : Nat) :
    ∃ r, r<P ∧ ∀ n, ∃ d : Nat → Nat,
      (∀ i, i<n → A<d i ∧ d i%P=r) ∧
      (∀ i j, i<j → j<n → d i<d j) ∧
      ∀ (g : Nat → Guide) (b : Nat), ∃ k, b≤k ∧ k%P=b%P ∧ Win g d k n := by
  obtain ⟨r,z,c⟩ := color p
  refine ⟨r,z,?_⟩
  intro n
  induction n with
  | zero => exact ⟨fun _=>0,by intros;omega,by intros;omega,
      fun _ b => ⟨b,by omega,rfl,by intro i l;omega⟩⟩
  | succ n ih =>
    obtain ⟨d,l,t,w⟩ := ih
    obtain ⟨h,u,dv,ph,big,res,prev,flip⟩ := c (A+d (n-1)+1)
    have above (i : Nat) (a : i<n) : d i < u := by
      by_cases b : i=n-1
      · rw [b];omega
      have := t i (n-1) (by omega) (by omega)
      omega
    let a : Nat → Nat := fun i => if i=n then u else d i
    refine ⟨a,?_,?_,?_⟩
    · intro i b;unfold a;split
      · exact ⟨by omega,res⟩
      exact l _ (by omega)
    · intro i j b v
      unfold a
      rw [ite_eq_right (show i≠n by omega)]
      split
      · exact above _ (by omega)
      exact t _ _ b (by omega)
    intro g b
    obtain ⟨k,low,modk,old⟩ := w g b
    by_cases fit : val k u=g n u (tape k u)
    · refine ⟨k,low,modk,?_⟩
      intro i m
      unfold a;split
      · next e => subst i; exact fit
      exact old _ (by omega)
    refine ⟨k+h,by omega,?_,?_⟩
    · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod,modk]
    intro i m
    unfold a;split
    · next e =>
        subst i
        rw [keep prev (Nat.le_refl _) k,move u h k flip]
        exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ fit
    next ne =>
      have small := above i (by omega)
      rw [keep prev (by omega : d i≤u) k,←old i (by omega)]
      have q := prev (d i) small (k+d i)
      unfold R at q
      rwa [show k+d i+h=k+h+d i by omega,
           show (↑(k+h+d i:Nat):Int)-d i=↑(k+h:Nat) by omega,
           show (↑(k+d i:Nat):Int)-d i=↑k by omega] at q

end Ruliology.CellularAutomata.Rule30Orbit.EdgeGame

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeGame
open Rule30Jen Rule30Prize
set_option maxHeartbeats 2200000

private def trim (d : Nat) (v : Tape) : Tape := fun t j =>
   if t≤d ∧ (t<d ∨ 0<j) then v t j else false

private theorem trim_tape {a b : Nat} (l : a<b) (k : Nat) :
    trim a (tape k b) = tape k a := by
  funext t j
  unfold trim tape
  split
  · rw [ite_eq_left (by omega)]
  · rfl

/-- In a single translated column defeat a finite summary of the
observable past and east, with both ages congruent modulo P. -/
theorem conflict {P : Nat} (p : 0<P) (A B N : Nat)
    (key : Nat → Tape → List Bool) (size : ∀ t x, (key t x).length=N) :
    ∃ k x y, B≤k ∧ k%P=B%P ∧ A<x ∧ x<y ∧ x%P=y%P ∧
       key x (tape k x)=key y (tape k y) ∧ val k x=false ∧ val k y=true := by
  classical
  obtain ⟨r,_,batch⟩ := program p A
  obtain ⟨d,l,ord,run⟩ := batch (2^N+1)
  let pred (i u : Nat) (v : Tape) := ∃ j, j<i ∧ v (d j) 0=false ∧
    key (d j) (trim (d j) v) = key u v
  obtain ⟨k,b,phase,w⟩ := run (fun i u v => decide (pred i u v)) B
  let labels := fun i => key (d i) (tape k (d i))
  have test (i : Nat) (u : i≤2^N) :
      val k (d i)=true ↔ ∃ j, j<i ∧ val k (d j)=false ∧ labels j=labels i := by
    rw [w i (by omega)]
    change decide (pred i (d i) (tape k (d i)))=true ↔ _
    rw [decide_eq_true_eq]
    have earlier (j : Nat) (e : j<i) :
        tape k (d i) (d j) 0=val k (d j) := by
      have := ord j i e (by omega)
      simp [tape,val,Nat.le_of_lt this,this]
    constructor
    · rintro ⟨j,e,a,f⟩
      rw [earlier j e] at a
      rw [trim_tape (ord j i e (by omega))] at f
      exact ⟨j,e,a,f⟩
    · rintro ⟨j,e,a,f⟩
      refine ⟨j,e,by rw [earlier j e];exact a,?_⟩
      rw [trim_tape (ord j i e (by omega))]
      exact f
  obtain ⟨i,j,h,u,z⟩ := Rule30Jen.pigeonhole N labels (fun _=>size _ _)
  have yes : val k (d j)=true := by
    apply (test j u).mpr
    cases e : val k (d i) with
    | false => exact ⟨i,h,e,z⟩
    | true =>
      obtain ⟨a,v,q,f⟩ := (test i (by omega)).mp e
      exact ⟨a,by omega,q,f.trans z⟩
  obtain ⟨a,v,q,f⟩ := (test _ u).mp yes
  obtain ⟨aa,ea⟩ := l a (by omega)
  exact ⟨k,d a,d j,b,phase,aa,ord a j v (by omega),ea.trans (l j (by omega)).2.symm,f,q,yes⟩

/-- At the translated observer k+1, x and y are actual ages.
Both center readings and the next N+1 eastern cells agree. The western
head goes from white to black, separating the very next readings. -/
theorem split {P : Nat} (p : 0<P) (A B N : Nat) :
    ∃ k x y, B≤k ∧ k%P=B%P ∧ k+A<x ∧ x<y ∧ x%P=y%P ∧
      (∀ j : Nat, j≤N+1 → cell x ((k:Int)+1+j)=cell y ((k:Int)+1+j)) ∧
      cell x k=false ∧ cell y k=true ∧ cell (x+1) ((k:Int)+1)≠cell (y+1) ((k:Int)+1) := by
  let key (u : Nat) (v : Tape) := (List.range (N+2)).map (fun j => v u (j+1))
  obtain ⟨k,x,y,b,c,late,lt,phase,q,f,t⟩ :=
    conflict p A B (N+2) key (by intros;simp [key])
  have eq (j : Nat) (l : j≤N+1) :
      cell (k+x) ((k:Int)+1+j)=cell (k+y) ((k:Int)+1+j) := by
    have e := congrArg (fun l => l.getD j false) q
    simp only [key,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (show j<N+2 by omega),Option.map_some,Option.getD_some] at e
    simpa [tape,show (↑k:Int)+(↑j+1)=↑k+1+j by omega] using e
  refine ⟨k,k+x,k+y,b,c,by omega,by omega,?_,eq,f,t,?_⟩
  · rw [Nat.add_mod,Nat.add_mod k y,phase]
  have c0 := eq 0 (by omega)
  have c1 := eq 1 (by omega)
  simp at c0 c1
  unfold val at f t
  rw [cell,cell,show (↑k:Int)+1-1=↑k by omega,c0,c1,f,t]
  exact (show ∀ a b : Bool, rule false a b≠rule true a b by decide) _ _

/-- An arbitrary prescribed predecessor-lag error word. Each one of a
single column's probes can independently miss or match the earlier bit. -/
theorem errors {P : Nat} (p : 0<P) (A : Nat) :
    ∃ r, r<P ∧ ∀ n, ∃ d : Nat → Nat,
      (∀ i, i<n → A+P<d i ∧ d i%P=r) ∧
      (∀ i j, i<j → j<n → d i<d j) ∧
      ∀ (w : Nat → Bool) (b : Nat), ∃ k, b≤k ∧ k%P=b%P ∧
        ∀ i, i<n → xor (cell (k+d i) k) (cell (k+(d i-P)) k)=w i := by
  obtain ⟨r,v,q⟩ := program p (A+P)
  refine ⟨r,v,?_⟩
  intro n
  obtain ⟨d,t,l,u⟩ := q n
  refine ⟨d,t,l,?_⟩
  intro w b
  obtain ⟨k,a,c,f⟩ := u (fun i s v => xor (w i) (v (s-P) 0)) b
  refine ⟨k,a,c,?_⟩
  intro i h
  have lt : d i-P<d i := by have := (t i h).1;omega
  have z := f i h
  simp [val,tape,lt,Nat.le_of_lt lt] at z
  rw [z]
  exact (by decide : ∀ a b : Bool, xor (xor a b) b=a) _ _

end Ruliology.CellularAutomata.Rule30Orbit.EdgeGame

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeGame
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods
set_option maxHeartbeats 2600000

def Hit (P A N k : Nat) :=
    ∃ x y, k+A<x ∧ x<y ∧ x%P=y%P ∧
      (∀ j : Nat, j≤N+1 → cell x ((k:Int)+1+j)=cell y ((k:Int)+1+j)) ∧
      cell x k=false ∧ cell y k=true ∧ cell (x+1) ((k:Int)+1)≠cell (y+1) ((k:Int)+1)

private theorem translate {x i h y : Nat} (l : x≤y) (dv : 2^y ∣ h) :
    cell (x+h) (↑(i+h:Nat)) = cell x i := by
  by_cases z : i≤x
  · obtain ⟨s,es⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : x-i≤y)) dv
    have e := (per_R_periodic (x-i)).mul s x
    rw [Nat.mul_comm s _,←es] at e
    unfold R at e
    rwa [show (↑(x+h:Nat):Int)-↑(x-i:Nat)=↑(i+h:Nat) by omega,
         show (↑x:Int)-↑(x-i:Nat)=↑i by omega] at e
  rw [cell_eq_false_of_gt _ _ (by omega),cell_eq_false_of_gt _ _ (by omega)]

theorem lift {P A N k : Nat} (b : Hit P A N k) :
    ∃ M : Nat, 0<M ∧ ∀ h, M ∣ h → Hit P A N (k+h) := by
  obtain ⟨x,y,v,l,w,e,u,t,d⟩ := b
  refine ⟨2^(y+1),Nat.two_pow_pos _,?_⟩
  intro h dv
  refine ⟨x+h,y+h,by omega,by omega,?_,?_,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.add_mod y,w]
  · intro j r
    rw [show (↑(k+h:Nat):Int)+1+j=↑(k+1+j+h:Nat) by omega,
        translate (by omega : x≤y+1) dv,translate (by omega : y≤y+1) dv,
        show (↑(k+1+j:Nat):Int)=↑k+1+j by omega]
    exact e j r
  · rw [translate (by omega : x≤y+1) dv,u]
  · rw [translate (by omega : y≤y+1) dv,t]
  rw [show x+h+1=x+1+h by omega,show y+h+1=y+1+h by omega,
      show (↑(k+h:Nat):Int)+1=↑(k+1+h:Nat) by omega,
      translate (by omega : x+1≤y+1) dv, translate (by omega : y+1≤y+1) dv,
      show (↑(k+1:Nat):Int)=↑k+1 by omega]
  exact d

/-- Every progression of columns contains a subprogression of starts of
arbitrarily long consecutive blocks of good observers. The two ages may
differ between observers. -/
theorem blocks {P : Nat} (p : 0<P) (A N L B S : Nat) (s : 0<S) :
    ∃ a b : Nat, 0<b ∧ ∀ j i, i<L → Hit P A N (B+(a+j*b)*S+i) := by
  induction L with
  | zero => exact ⟨0,1,by decide,by intros;omega⟩
  | succ L ih =>
    obtain ⟨a,b,pb,prev⟩ := ih
    let D := B+a*S+L
    let Q := P*(b*S)
    have ps : 0<b*S := Nat.mul_pos pb s
    have pq : 0<Q := Nat.mul_pos p ps
    obtain ⟨k,x,y,lower,res,v,t,z,e,f,u,d⟩ := split pq A D N
    have dz : P ∣ Q := Nat.dvd_mul_right _ _
    have good : Hit P A N k :=
      ⟨x,y,v,t,by rw [←Nat.mod_mod_of_dvd x dz,←Nat.mod_mod_of_dvd y dz,z],e,f,u,d⟩
    obtain ⟨M,pm,w⟩ := lift good
    have multiple : b*S ∣ k-D := by
      apply Nat.dvd_trans (show b*S ∣ Q from Nat.dvd_mul_left _ _)
      have f₁ := Nat.mod_add_div k Q
      have f₂ := Nat.mod_add_div D Q
      have e' : k-D=Q*(k/Q-D/Q) := by rw [Nat.mul_sub];omega
      exact ⟨_,e'⟩
    obtain ⟨m,mv⟩ := multiple
    have ik : k=B+(a+m*b)*S+L := by
      rw [Nat.add_mul,Nat.mul_assoc m b S,Nat.mul_comm m (b*S)]
      unfold D at *
      omega
    refine ⟨a+m*b,M*b,Nat.mul_pos pm pb,?_⟩
    intro j i small
    by_cases u : i=L
    · subst i
      rw [Nat.add_mul (a+m*b),Nat.mul_assoc j (M*b) S,
        Nat.mul_assoc M b S,
        show B+((a+m*b)*S+j*(M*(b*S)))+L=k+j*(M*(b*S)) by omega]
      exact w _ (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) j)
    rw [Nat.add_assoc a (m*b),←Nat.mul_assoc j M b,←Nat.add_mul m]
    exact prev _ _ (by omega)

/-- In this statement the western bit itself is the actual center.
The translated result above leaves this case unproved. -/
theorem problem1_of_anchor (a : ∀ P A : Nat, 0<P → Hit P A 0 0) : Problem1 := by
  rintro ⟨T,P,p,ep⟩
  obtain ⟨x,y,g,l,c,_,e,f,_⟩ := a P T p
  have j := Nat.mod_add_div x P
  have k := Nat.mod_add_div y P
  rw [Nat.mul_comm _ (x/P)] at j
  rw [Nat.mul_comm _ (y/P)] at k
  have ev : center x=center y := by
    rw [←periodic_mul ep (y/P) x (by omega),←periodic_mul ep (x/P) y (by omega),
        show x+(y/P)*P=y+(x/P)*P by omega]
  change cell x 0=cell y 0 at ev
  rw [show (↑(0:Nat):Int)=0 by rfl] at e f
  rw [e,f] at ev
  contradiction

end Ruliology.CellularAutomata.Rule30Orbit.EdgeGame

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeGame
open Rule30Jen Rule30Prize
set_option maxHeartbeats 2600000

/-- One translated observer z sees splits at *all* depths through L.
Ages and common eastern words can depend on the depth. -/
theorem layers {P : Nat} (p : 0<P) (A B N L : Nat) :
    ∃ z : Nat, B+L≤z ∧
      ∀ r : Nat, 1≤r → r≤L →
      ∃ x y : Nat, z+A<x ∧ x<y ∧ x%P=y%P ∧
        (∀ i : Int, (z:Int)-r<i → i≤(z:Int)+N → cell x i=cell y i) ∧
        cell x ((z:Int)-r)=false ∧ cell y ((z:Int)-r)=true := by
  obtain ⟨a,b,_,w⟩ := blocks p (A+L) (N+L) L B 1 (by decide)
  let z := B+a+L
  refine ⟨z,by unfold z;omega,?_⟩
  intro r l u
  let k := B+a+(L-r)
  have v := w 0 (L-r) (by omega)
  rw [Nat.zero_mul,Nat.add_zero,Nat.mul_one] at v
  change Hit P (A+L) (N+L) k at v
  obtain ⟨x,y,old,lt,e,c,d,f,_⟩ := v
  have h : (z:Int)-r=k := by unfold z k;omega
  refine ⟨x,y,by omega,lt,e,?_,by rw [h,d],by rw [h,f]⟩
  intro i lo hi
  have q := c (i-k-1).toNat (by omega)
  rwa [show (k:Int)+1+↑(i-k-1).toNat=i by omega] at q

/-- Earliest small test used in the accompanying executable. At k=2
delays 3 and 5 give a split. Bringing k back to zero while keeping the
delays loses it, even though 2 divides the shift. -/
theorem failed_translation :
    5%2=7%2 ∧ cell 5 3=cell 7 3 ∧ cell 5 4=cell 7 4 ∧
    cell 5 5=cell 7 5 ∧ cell 5 2=false ∧ cell 7 2=true ∧
    cell 6 3≠cell 8 3 ∧ center 3=true ∧ center 5=true := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30Orbit.EdgeGame

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeGame
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods
set_option maxHeartbeats 1600000

/-- For pickup from a translated column only the clock of the *later*
reading is needed. It can be smaller than the generic 2^b bound. -/
theorem pinned {k a b : Nat} (lt : a<b) (clock : Per b k)
    (split : val k a ≠ val k b) : center a ≠ center b := by
  have back (t : Nat) (l : t≤b) : val k t = center t := by
    have g := per_mono_le l clock t
    unfold R at g
    rw [Nat.add_comm t k,show (↑(k+t:Nat):Int)-t=↑k by omega,
        show (↑t:Int)-t=0 by omega] at g
    exact g
  rwa [←back a (by omega),←back b (by omega)]

/-- The shift k may be arbitrarily far east. It must be a period of
the right diagonal determined by the later delay b. -/
theorem problem1_of_pinned
    (w : ∀ P A : Nat, 0<P → ∃ k a b, A≤a ∧ a<b ∧ a%P=b%P ∧
      Per b k ∧ val k a ≠ val k b) : Problem1 := by
  rintro ⟨T,P,p,ep⟩
  obtain ⟨k,a,b,u,v,e,f,g⟩ := w P T p
  apply pinned v f g
  have j := Nat.mod_add_div a P
  have l := Nat.mod_add_div b P
  rw [Nat.mul_comm _ (a/P)] at j
  rw [Nat.mul_comm _ (b/P)] at l
  rw [←periodic_mul ep (b/P) a (by omega),←periodic_mul ep (a/P) b (by omega),
      show a+(b/P)*P=b+(a/P)*P by omega]

end Ruliology.CellularAutomata.Rule30Orbit.EdgeGame

namespace Ruliology.CellularAutomata.Rule30Orbit.Pocket
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 1700000

/-- u runs west from the moving site q-p-t. -/
def site (q p t u : Nat) : Int := (q:Int)-p-t-u

def Window (q p d : Nat) : Prop := ∀ (t u : Nat), 2*(p+t)+u ≤ d →
    cell (q+t) (site q p t u) = false ∧
    cell (q+p+t) (site q p t u) =
      xor (decide (u=0)) (decide (2*(p+t)+u=d))

/-- Inside the full triangle there is exact agreement on white,
except on the two moving fronts in the later row. -/
theorem triangle {q p d : Nat} (h : 0<q) (a : 0<p) (g : Gap q d) : Window q p d := by
  obtain ⟨w,_,_,gw,v,c⟩ := transfer (n:=0) h (by simp)
  rw [Clocks.unique gw g] at v c
  intro t u fit
  constructor
  · have j : cell (q+t) (site q p t u)=R (p+2*t+u) (t+q) := by
      unfold site R;rw [show (↑(t+q:Nat):Int)-↑(p+2*t+u:Nat)=(q:Int)-p-t-u by omega,Nat.add_comm t q]
    rw [j,v _ (by omega)]
    exact R_lt (by omega)
  have j : cell (q+p+t) (site q p t u)=R (2*(p+t)+u) (p+t+q) := by
    unfold site R
    rw [show (↑(p+t+q:Nat):Int)-↑(2*(p+t)+u:Nat)=(q:Int)-p-t-u by omega,show p+t+q=q+p+t by omega]
  have launch : R (2*(p+t)+u) (p+t)=decide (u=0) := by
    by_cases z : u=0
    · subst u;unfold R
      rw [show (↑(p+t:Nat):Int)-↑(2*(p+t)+0:Nat)= -(↑(p+t:Nat):Int) by omega,cell_left_edge];rfl
    rw [R_lt (by omega),decide_eq_false z]
  rw [j]
  rcases Nat.eq_or_lt_of_le fit with e|l
  · rw [←e] at c;rw [c,launch,decide_eq_true e]
    cases decide (u=0) <;> rfl
  rw [v _ l,launch,decide_eq_false (Nat.ne_of_lt l)]
  cases decide (u=0) <;> rfl

/-- Arbitrarily late pairs on every specified positive lag, both
ages multiples of that lag. M is a minimum distance to the center
for the requested part, W is an interior margin of common white. -/
theorem long {p : Nat} (a : 0<p) (T N M W : Nat) :
    ∃ q d, T≤q ∧ p ∣ q ∧ Gap q d ∧ d<2*q ∧ 2*(p+N)+W<d ∧ Window q p d ∧
      ∀ t u, t≤N → u≤W →
        (M:Int)<site q p t u ∧ cell (q+t) (site q p t u)=false ∧
        cell (q+p+t) (site q p t u)=decide (u=0) := by
  let k := 2*(p+N+M+W+T)
  let q := 2^k*p
  have h : 0<q := Nat.mul_pos (Nat.two_pow_pos k) a
  obtain ⟨d,z,b,g,_⟩ := transfer (n:=k) h (Nat.dvd_mul_right _ _)
  have win := triangle h a g
  unfold k at z
  refine ⟨q,d,by omega,Nat.dvd_mul_left _ _,g,b,by omega,win,?_⟩
  intro t u v l
  obtain ⟨j,s⟩ := win t u (by omega)
  rw [decide_eq_false (show ¬2*(p+t)+u=d by omega)] at s
  refine ⟨by unfold site;omega,j,?_⟩
  simpa using s

/-- The last pair is either two adjacent black sites or one white
site at which the two black fronts cancel. -/
theorem close {q p d : Nat} (a : 2*p≤d) (w : Window q p d) :
    ∃ t, (2*(p+t)=d ∧
           cell (q+t) (site q p t 0)=false ∧ cell (q+p+t) (site q p t 0)=false) ∨
         (2*(p+t)+1=d ∧
           ∀ u, u≤1 → cell (q+t) (site q p t u)=false ∧ cell (q+p+t) (site q p t u)=true) := by
  let t := d/2-p
  have b : 2*(p+t)=d ∨ 2*(p+t)+1=d := by unfold t;omega
  refine ⟨t,?_⟩
  rcases b with e|e
  · obtain ⟨x,y⟩ := w t 0 (by omega)
    rw [decide_eq_true (show 2*(p+t)+0=d by omega)] at y
    exact .inl ⟨e,x,y⟩
  right
  refine ⟨e,?_⟩
  intro u m
  obtain ⟨x,y⟩ := w t u (by omega)
  refine ⟨x,?_⟩
  rw [y]
  rcases (show u=0 ∨ u=1 by omega) with rfl|rfl
  · rw [decide_eq_false (show ¬2*(p+t)+0=d by omega)];rfl
  · rw [decide_eq_true e];rfl



/-- On the zero class of any modulus with odd factor at least three,
the whole copy triangle remains outside the middle third of the row. -/
theorem far {q d r j : Nat} (h : 0<q) (g : Gap q d)
    (factor : q=(2*j+1)*r) (l : 0<j) :
    d<2*r ∧ ∀ p t u, 2*(p+t)+u≤d → (q:Int) < 3*site q p t u := by
  have rp : 0<r := by
    by_cases z : r=0
    · rw [z,Nat.mul_zero] at factor;omega
    omega
  obtain ⟨w,_,e,a,v,_⟩ := transfer (n:=0) rp (by simp)
  have first : Gap q w := by
    rw [factor]
    refine ⟨a.1,?_,?_⟩
    · have b := Balance.toggle rp a j 0
      rw [Nat.zero_add,R_init a.1] at b
      exact b
    intro i u b
    have k := (v i b).mul (2*j+1) 0
    rwa [Nat.zero_add,R_init u] at k
  rw [←Clocks.unique g first] at e
  have big : 3*r≤q := by rw [factor];exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨e,?_⟩
  intro p t u v
  unfold site;omega

end Ruliology.CellularAutomata.Rule30Orbit.Pocket

namespace Ruliology.CellularAutomata.Rule30Orbit.Salvo
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Erase
set_option maxHeartbeats 2000000

/-- Parity b is represented by arbitrarily high first loss depths. -/
def Rich (b : Nat) := ∀ m, ∃ k d, m≤k ∧ Gap (2^k) d ∧ d%2=b

theorem choose_side : ∃ b, b≤1 ∧ Rich b := by
  by_cases h : Rich 0
  · exact ⟨0,by decide,h⟩
  unfold Rich at h
  obtain ⟨a,r⟩ := Classical.not_forall.mp h
  refine ⟨1,by decide,?_⟩
  intro m
  obtain ⟨d,_,_,g,_⟩ := transfer (n:=a+m) (Nat.two_pow_pos (a+m)) (Nat.dvd_refl _)
  have ne : d%2≠0 := fun z => r ⟨a+m,d,by omega,g,z⟩
  exact ⟨a+m,d,by omega,g,by omega⟩

def readAt (B f q : Nat) := cell (q+f) ((q:Int)-B-f)

/-- Any progression of starting ages admits a late read that flips at
a dyadic step of the progression index, as highly divisible as requested. -/
theorem one {B P : Nat} (b : Rich (B%2)) (p : 0<P) (m t : Nat) :
    ∃ k f, m≤k ∧ t≤f ∧ ∀ q, readAt B f (q+2^k*P)= !readAt B f q := by
  obtain ⟨v,j,h⟩ := Balance.oddpart P p
  obtain ⟨w,d,u,g,z⟩ := b (m+v+2*t+B)
  obtain ⟨d',l,_,g',_⟩ := transfer (n:=w) (Nat.two_pow_pos w) (Nat.dvd_refl _)
  rw [Clocks.unique g' g] at l
  let k := w-v
  let f := (d-B)/2
  have df : d=2*f+B := by unfold f;omega
  have mul : 2^k*P=(2*j+1)*2^w := by
    rw [h, Nat.mul_left_comm,←Nat.pow_add, show k+v=w by unfold k;omega]
  have read (q : Nat) : readAt B f q = R d (q+f) := by
    unfold readAt R; rw [show (↑q:Int)-B-f=↑(q+f:Nat)-d by omega]
  refine ⟨k,f,by unfold k;omega,by omega,?_⟩
  intro q
  rw [read, read, show q+2^k*P+f=q+f+(2*j+1)*2^w by rw [mul];omega]
  exact Balance.toggle (Nat.two_pow_pos w) g j _

/-- Read n specified bits. The offsets are stored in increasing order. -/
def word (B : Nat) (f : Nat → Nat) (w : Nat → Bool) (q : Nat) : Nat → Bool
  | 0 => true
  | n+1 => ((readAt B (f n) q == w n) && word B f w q n)

private theorem cnt_same {a b m : Nat → Bool} {k L : Nat}
    (e : ∀ i, m (i+L)=m i) (h : ∀ i, b (i+L)=(!b i))
    (r : ∀ i, a i = (b i && m i)) (s : Nat) :
    cnt a s k + cnt a (s+L) k = cnt m s k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [cnt,cnt,cnt,r,r,show s+L+k=s+k+L by omega,e,h]
    cases m (s+k) <;> cases b (s+k) <;> simp <;> omega

private theorem scale {m : Nat → Bool} {L n : Nat}
    (h : ∀ a, cnt m a (2^L) * 2^n = 2^L)
    (k : Nat) (b : L≤k) (a : Nat) : cnt m a (2^k) * 2^n = 2^k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  clear b
  induction r generalizing a with
  | zero => exact h a
  | succ r ih =>
    rw [show 2^(L+(r+1))=2^(L+r)+2^(L+r) by rw [←Nat.add_assoc,Nat.pow_succ];omega,
      cnt_add,Nat.add_mul,ih,ih]

private theorem multiple {a : Nat → Bool} {L k : Nat}
    (h : ∀ x, a (x+2^L)=a x) (l : L≤k) : ∀ x, a (x+2^k)=a x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r with
  | zero => exact h
  | succ r ih =>
    intro x
    rw [show 2^(L+(r+1))=2^(L+r)+2^(L+r) by rw [←Nat.add_assoc,Nat.pow_succ];omega, ←Nat.add_assoc, ih, ih]

/-- Exact frequency of every binary word on one moving lane, at a
common set of relative times, for every translated dyadic block. -/
theorem deck {B P : Nat} (b : Rich (B%2)) (p : 0<P) (n t : Nat) :
    ∃ (L : Nat) (f : Nat → Nat), (∀ i, i<n → t≤f i) ∧
      (∀ i, i+1<n → f i<f (i+1)) ∧
      ∀ (w : Nat → Bool) (r : Nat),
        let tape := fun s => word B f w (r+s*P) n
        (∀ s, tape (s+2^L)=tape s) ∧
        ∀ a, cnt tape a (2^L) * 2^n = 2^L := by
  induction n with
  | zero =>
    exact ⟨0,fun _=>t,fun _ _ => Nat.le_refl _,by intros;omega,
      fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨L,f,j,g,h⟩ := ih
    obtain ⟨k,x,u,v,z⟩ := one b p L (t+f (n-1)+1)
    let f' (i : Nat) := if i=n then x else f i
    refine ⟨k+1,f',?_,?_,?_⟩
    · intro i l;unfold f';split
      · omega
      exact j _ (by omega)
    · intro i l
      unfold f';rw [ite_eq_right (show i≠n by omega)]
      split
      · next e => rw [show i=n-1 by omega];omega
      exact g i (by omega)
    intro w r
    let m := fun s => word B f w (r+s*P) n
    let a := fun s => word B f' w (r+s*P) (n+1)
    let c := fun s => (readAt B x (r+s*P)==w n)
    have e : ∀ s, m (s+2^k)=m s := multiple (h w r).1 u
    have e' (s : Nat) : c (s+2^k)= !c s := by
      unfold c
      rw [Nat.add_mul,←Nat.add_assoc,z];cases readAt B x (r+s*P) <;> cases w n <;> decide
    have a' (s : Nat) : a s=(c s && m s) := by
      have same (i : Nat) (l : i≤n) :
          word B f' w (r+s*P) i = word B f w (r+s*P) i := by
        induction i with
        | zero => rfl
        | succ i hi => rw [word,word,hi (by omega),show f' i=f i from ite_eq_right (by omega)]
      unfold a c m; rw [word, same _ (by omega),show f' n=x from ite_eq_left rfl]
    change (∀ s, a (s+2^(k+1))=a s) ∧ ∀ i, cnt a i (2^(k+1)) * 2^(n+1)=2^(k+1)
    constructor
    · intro s
      rw [show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ];omega,←Nat.add_assoc,a',a',e,e,e',e']
      simp
    intro i
    rw [show 2^(k+1)=2^k+2^k by rw [Nat.pow_succ];omega,cnt_add,
      cnt_same e e' a',Nat.pow_succ,←Nat.mul_assoc,scale (h w r).2 k u i]
    omega

end Ruliology.CellularAutomata.Rule30Orbit.Salvo

namespace Ruliology.CellularAutomata.Rule30Orbit.FarFamily
open Rule30Jen Rule30Diagonals Rule30RightPeriods Clocks Pocket
set_option maxHeartbeats 1300000

/-- The first black west of the observer q-d+n appears at depth
n-s. At the observer itself that same depth is the first black delay. -/
theorem front {q d n s : Nat} (h : 0<q) (g : Gap q d)
    (v : 3*n<d) (l : s≤n) :
    let m := (q:Int)-d+n
    (∀ j : Int, -(↑(n-s:Nat):Int)≤j → j≤n →
      cell (q+s) (m+j) = decide (j = -(↑(n-s:Nat):Int))) ∧
    (∀ k, k≤n-s → cell (q+s+k) m = decide (k=n-s)) := by
  obtain ⟨w,_,_,a,b,c⟩ := transfer (n:=0) h (by simp)
  rw [Clocks.unique a g] at b c
  have row (t : Nat) (u : t≤n) (j : Int) (i : -(↑(n-t:Nat):Int)≤j) (e : j≤n) :
      cell (q+t) ((q:Int)-d+n+j) = decide (j= -(↑(n-t:Nat):Int)) := by
    let z := ((d:Int)+t-n-j).toNat
    have x : (z:Int)=(d:Int)+t-n-j := by unfold z;omega
    have eq : cell (q+t) ((q:Int)-d+n+j)=R z (t+q) := by
      unfold R
      rw [show (↑(t+q:Nat):Int)-↑z=(q:Int)-d+n+j by omega,Nat.add_comm t q]
    rw [eq]
    by_cases atEdge : j= -(↑(n-t:Nat):Int)
    · rw [show z=d by omega,c,R_lt (by omega),decide_eq_true atEdge];rfl
    rw [b z (by omega),R_lt (by omega),decide_eq_false atEdge]
  refine ⟨row s l,?_⟩
  intro k f
  have w := row (s+k) (by omega) 0 (by omega) (by omega)
  rw [Int.add_zero,←Nat.add_assoc] at w
  simpa only [show ((0:Int)= -(↑(n-(s+k):Nat):Int))=(k=n-s) from propext (by omega)] using w

/-- Arbitrarily large protected families in the actual singleton.
One observer is shared across each family, but it is strictly positive
and may depend on every parameter. -/
theorem translated {P : Nat} (hp : 0<P) (L r T margin : Nat) :
    ∃ q m, T≤q ∧ P ∣ q ∧ q<3*m ∧ m+L*P+margin<q ∧
      (∀ i, i<L →
        let x := q+(r+i*P)
        let w := L*P-i*P
        0<w ∧ w≤L*P ∧
        (∀ j : Int, -(w:Int)≤j → j≤↑(L*P:Nat) →
          cell x (m+j) = decide (j = -(w:Int))) ∧
        ∀ k, k≤w → cell (x+k) m=decide (k=w)) ∧
      (∀ i j, i<j → j<L →
        ∃ k, k≤L*P ∧ cell (q+(r+i*P)+k) m≠cell (q+(r+j*P)+k) m) := by
  let n := r+L*P
  let k := 3*n+margin+T+1
  let a := 2^k*P
  let q := 3*a
  have ha : 0<a := Nat.mul_pos (Nat.two_pow_pos k) hp
  have hq : 0<q := by unfold q;omega
  have mul : 2^k ∣ q := Nat.dvd_trans (Nat.dvd_mul_right _ P) (Nat.dvd_mul_left a 3)
  obtain ⟨d,l,_,g,_⟩ := transfer hq mul
  have bound := (far (r:=a) (j:=1) hq g rfl (by decide)).1
  have big : 3*n+margin+T+1<d := l
  let m := q-d+n
  have mq : q=3*a := rfl
  have cm : (↑m:Int)=(q:Int)-d+n := by unfold m;omega
  have pm : P ∣ q := Nat.dvd_trans (Nat.dvd_mul_left _ (2^k)) (Nat.dvd_mul_left a 3)
  have useIt (i : Nat) (u : i<L) := front (n:=n) (s:=r+i*P) hq g (by omega)
      (by have z := Nat.mul_lt_mul_of_pos_right u hp;unfold n;omega)
  refine ⟨q,m,by omega,pm,by omega,by unfold m n at *;omega,?_,?_⟩
  · intro i hi
    have u := Nat.mul_lt_mul_of_pos_right hi hp
    obtain ⟨space,time⟩ := useIt i hi
    rw [←cm,show n-(r+i*P)=L*P-i*P by unfold n;omega] at space time
    refine ⟨by omega,by omega,?_,time⟩
    intro j l b
    exact space j l (by unfold n;omega)
  intro i j u v
  have ij := Nat.mul_lt_mul_of_pos_right u hp
  have jl := Nat.mul_lt_mul_of_pos_right v hp
  let delay := L*P-j*P
  have l1 : delay<n-(r+i*P) := by unfold delay n;omega
  have l2 : delay=n-(r+j*P) := by unfold delay n;omega
  have a1 := (useIt i (by omega)).2 delay (by omega)
  have a2 := (useIt j v).2 delay (by omega)
  rw [←cm,decide_eq_false (Nat.ne_of_lt l1)] at a1
  rw [←cm,decide_eq_true l2] at a2
  refine ⟨delay,by unfold delay;omega,?_⟩
  rw [a1,a2];decide

end Ruliology.CellularAutomata.Rule30Orbit.FarFamily

namespace Ruliology.CellularAutomata.Rule30Orbit.Projection
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 1800000

/-- A complete restart through the terminal diagonal d lets us remove
the observer's displacement m. The original gap survives exactly. -/
theorem project {q m u d : Nat} (e : q=u+m) (g : Gap q d) (shift : Per d m) :
    Gap u d := by
  subst q
  refine ⟨g.1,(shift u).symm.trans g.2.1,?_⟩
  intro j h l
  exact (per_mono_le (Nat.le_of_lt l) shift u).symm.trans (g.2.2 j h l)

/-- The end of the incoming white interval can reach the center
only at a dyadic starting age. -/
theorem dyadic {u d : Nat} (p : 0<u) (g : Gap u d) (b : u≤d) :
    (∃ k : Nat, u=2^k) ∧ d<2*u ∧
    (∀ t, u≤t → t<d → center t=false) ∧ center d=true := by
  obtain ⟨k,j,h⟩ := Balance.oddpart u p
  have z : j=0 := by
    by_cases l : j=0
    · exact l
    have v := (Pocket.far p g h (by omega)).1
    have a : 3*2^k≤u := by rw [h];exact Nat.mul_le_mul_right _ (by omega)
    omega
  rw [z] at h
  obtain ⟨w,_,f,a,r,c⟩ := transfer (n:=0) p (by simp)
  rw [Clocks.unique a g] at f r c
  refine ⟨⟨k,by simpa using h⟩,f,?_,?_⟩
  · intro t lo hi
    rw [center,center_eq_R,show R t t=R t (t-u+u) by rw [Nat.sub_add_cancel lo],r _ hi]
    exact R_lt (by omega)
  rw [center,center_eq_R,show R d d=R d (d-u+u) by rw [Nat.sub_add_cancel b],c,R_lt (by omega)]
  rfl

def Lift (n : Nat) := ∃ q m u d, q=u+m ∧ 0<u ∧ u+n≤d ∧ Gap q d ∧ Per d m

/-- An exact obstruction to moving a pocket witness by a restart.
Every dyadic gap meeting the test also produces such a witness,
with a nonzero displacement. -/
theorem criterion (n : Nat) : Lift n ↔ ∃ k d, Gap (2^k) d ∧ 2^k+n≤d := by
  constructor
  · rintro ⟨q,m,u,d,e,p,l,g,h⟩
    have a := project e g h
    obtain ⟨k,v⟩ := (dyadic p a (by omega)).1
    exact ⟨k,d,by rwa [←v],by rwa [←v]⟩
  rintro ⟨k,d,g,h⟩
  have m := per_R_periodic d
  refine ⟨2^k+2^d,2^d,2^k,d,rfl,Nat.two_pow_pos _,h,?_,m⟩
  refine ⟨g.1,(m _).trans g.2.1,?_⟩
  intro j u v
  exact (per_mono_le (Nat.le_of_lt v) m _).trans (g.2.2 j u v)

theorem problem1_of_lifts (h : ∀ n, Lift n) : Problem1 := by
  rintro ⟨T,P,p,w⟩
  obtain ⟨k,d,g,hg⟩ := (criterion (T+P)).mp (h _)
  obtain ⟨_,f,v,c⟩ := dyadic (Nat.two_pow_pos _) g (by omega)
  have a := v (d-P) (by omega) (by omega)
  have b := w (d-P) (by omega)
  rw [Nat.sub_add_cancel (by omega : P≤d),c,a] at b
  contradiction

end Ruliology.CellularAutomata.Rule30Orbit.Projection

namespace Ruliology.CellularAutomata.Rule30Orbit.Shower
open Rule30Jen Rule30Prize Rule30RightPeriods Erase Salvo
set_option maxHeartbeats 2000000

/-- A single exceptional set works for all translations of a
progression. The length exponent may depend on the target error. -/
def Sparse (P L n : Nat) (bad : Nat → Bool) :=
  ∀ r, cnt (fun s => bad (r+s*P)) 0 (2^L)*2^n ≤ 2^L

private theorem lift {P L n : Nat} {bad : Nat → Bool}
    (s : Sparse P L n bad) (m : Nat) : Sparse P (L+m) n bad := by
  induction m with
  | zero => exact s
  | succ m ih =>
    intro r
    let k := 2^(L+m)
    rw [show 2^(L+(m+1))=k+k by unfold k;rw [←Nat.add_assoc,Nat.pow_succ];omega,cnt_add,Nat.add_mul]
    have eq (a : Nat) : cnt (fun s => bad (r+s*P)) (0+k) a =
        cnt (fun s => bad ((r+k*P)+s*P)) 0 a := by
      induction a with
      | zero => rfl
      | succ a hi => rw [cnt,cnt,hi];simp [Nat.add_mul,Nat.add_assoc]
    rw [eq]
    exact Nat.add_le_add (ih r) (ih (r+k*P))

private theorem merge {P L M n : Nat} {a b : Nat → Bool}
    (u : Sparse P L (n+1) a) (v : Sparse P M (n+1) b) :
    Sparse P (L+M) n (fun q => a q || b q) := by
  intro r
  have h := lift u M r
  have g := lift v L r
  rw [Nat.add_comm M L] at g
  have sum (k : Nat) :
      cnt (fun s => a (r+s*P) || b (r+s*P)) 0 k ≤
      cnt (fun s => a (r+s*P)) 0 k + cnt (fun s => b (r+s*P)) 0 k := by
    induction k with
    | zero => simp [cnt]
    | succ k ih =>
      rw [cnt,cnt,cnt,Nat.zero_add]
      cases a (r+k*P) <;> cases b (r+k*P) <;> simp <;> omega
  have w := Nat.mul_le_mul_right (2^n) (sum (2^(L+M)))
  rw [Nat.add_mul] at w
  rw [Nat.pow_succ,←Nat.mul_assoc] at g h
  exact Nat.le_trans w (by omega)

private theorem mark {B P : Nat} (b : Rich (B%2)) (p : 0<P) (n t : Nat) :
    ∃ L T bad, Sparse P L n bad ∧
      ∀ q, bad q=false → ∃ f, t≤f ∧ f<T ∧ readAt B f q=true := by
  obtain ⟨L,f,u,v,z⟩ := deck b p n t
  let bad := fun q => word B f (fun _=>false) q n
  refine ⟨L,f (n-1)+1,bad,fun r => Nat.le_of_eq ((z (fun _=>false) r).2 0),?_⟩
  intro q ok
  have index : ∃ i, i<n ∧ readAt B (f i) q=true := by
    apply Classical.byContradiction
    intro no
    have e (i : Nat) (l : i≤n) : word B f (fun _=>false) q i = true := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have h : readAt B (f i) q=false := Bool.eq_false_iff.mpr (fun x => no ⟨i,by omega,x⟩)
        rw [word,h,ih (by omega)];rfl
    exact Bool.noConfusion (ok.symm.trans (e n (Nat.le_refl _)))
  obtain ⟨i,l,g⟩ := index
  have mono (j : Nat) (a : i≤j) (w : j<n) : f i ≤ f j := by
    induction j with
    | zero => rw [show i=0 by omega];omega
    | succ j ih =>
      by_cases e : i=j+1
      · rw [e];omega
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (v j w))
  exact ⟨f i,u i l,Nat.lt_succ_of_le (mono _ (by omega) (by omega)),g⟩

/-- Uniform density statement for every number of advances
using only parities with unbounded clock births. -/
theorem batch {B i P : Nat} (b : ∀ j, j<i → Rich ((B+j)%2)) (p : 0<P) (n : Nat) :
    ∃ L T bad, Sparse P L n bad ∧ ∀ q, bad q=false → Gain B i T q := by
  induction i generalizing n with
  | zero =>
    refine ⟨0,0,fun _=>false,?_,?_⟩
    · intro r;simp [cnt]
    intro q _ x h y l; exact h y (by omega)
  | succ i ih =>
    obtain ⟨L,T,a,u,h⟩ := ih (fun j g => b j (by omega)) (n+1)
    obtain ⟨M,U,c,v,z⟩ := mark (b i (by omega)) p (n+1) T
    have shifted : Sparse P M (n+1) (fun q => c (q+i)) := by
      intro r
      simp only [show ∀ s, r+s*P+i=r+i+s*P by intro s;omega]
      exact v (r+i)
    refine ⟨L+M,U+i,fun q => a q || c (q+i),merge u shifted,?_⟩
    intro q e x hx
    obtain ⟨ea,ec⟩ := Bool.or_eq_false_iff.mp e
    obtain ⟨f,t,g,hit⟩ := z (q+i) ec
    have s := descend (z:=(q:Int)-B+i) (h q ea x hx) (show T≤f+i by omega)
    have eq : cell (q+(f+i)) ((q:Int)-B+i-(f+i:Nat)) = true := by
      unfold readAt at hit
      rwa [show q+(f+i)=q+i+f by omega,
        show (q:Int)-B+i-(f+i:Nat)=↑(q+i:Nat)-↑(B+i:Nat)-f by omega]
    have next := advance (z':=(q:Int)-B+i-(f+i:Nat)) s (.inr ⟨rfl,eq⟩)
    rw [show (q:Int)-B+i-(f+i:Nat)=(q:Int)-B+↑(i+1:Nat)-↑(f+i+1:Nat) by omega] at next
    exact descend (g:=U+i) (f:=f+i+1) (z:=(q:Int)-B+↑(i+1:Nat)) next (by omega)

/-- Almost all consecutive starts on every arithmetic progression
admit the full asymmetric prediction test for every covered lane. -/
theorem mostly {B K P : Nat} (b : ∀ j, j<B+K → Rich ((B+j)%2)) (p : 0<P) (n : Nat) :
    ∃ L A bad, Sparse P L n bad ∧ ∀ q, A≤q → bad q=false → Exact B K q := by
  obtain ⟨L,T,bad,u,g⟩ := batch b p n
  exact ⟨L,B+T,bad,u,fun q h e => exact_of_shield (by omega) (shield h (g q e))⟩

theorem unconditional :
    ∃ B, B≤1 ∧ ∀ P, 0<P → ∀ n, ∃ L A bad, Sparse P L n bad ∧
      ∀ q, A≤q → bad q=false → Exact B (1-B) q := by
  obtain ⟨B,g,h⟩ := choose_side
  refine ⟨B,g,fun P p n => mostly ?_ p n⟩
  intro j m
  rwa [show (B+j)%2=B by omega]

theorem both (a : Rich 0) (b : Rich 1) (B K P : Nat) (p : 0<P) (n : Nat) :
    ∃ L A bad, Sparse P L n bad ∧ ∀ q, A≤q → bad q=false → Exact B K q := by
  refine mostly (fun j _ => ?_) p n
  rcases Nat.mod_two_eq_zero_or_one (B+j) with h|h
  · rwa [h]
  · rwa [h]

end Ruliology.CellularAutomata.Rule30Orbit.Shower

/-!
Freedom of center input at recurrent eastern prefixes forces large
finite languages, by a triangular steering argument and a marker
which stores a prescribed past. Both directions use strict east words.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.Steering
open Rule30Jen Rule30Prize EastCode Coupling
set_option maxHeartbeats 1600000

abbrev Tape := Nat → Bool

/-- Index zero of a word means physical site +1. -/
def Hit (v : Tape) (k t : Nat) := ∀ i, i<k → actual t (i+1) = v i
def Often (S : Nat → Prop) := ∀ A, ∃ t, A≤t ∧ S t

/-- A recurrent eastern word of any width at most N can be visited
arbitrarily late with either value of the current center. -/
def Free (N : Nat) :=
  ∀ (v : Tape) (k : Nat), k≤N → Often (Hit v k) →
    ∀ b : Bool, Often (fun t => Hit v k t ∧ center t=b)

def shift (u : Tape) : Tape := fun j => u (j+1)
def step (u : Tape) (b : Bool) : Tape :=
  fun j => rule (if j=0 then b else u (j-1)) (u j) (u (j+1))

def run (u a : Tape) : Nat → Tape
  | 0 => u
  | n+1 => run (step u (a 0)) (shift a) n

private theorem apart {u v : Tape} {k : Nat} (f : u k≠v k) (g : ∀ j, k<j → u j=v j)
    (n : Nat) (a b : Tape) : run u a n (k+n) ≠ run v b n (k+n) := by
  induction n generalizing u v a b k with
  | zero => exact f
  | succ n ih =>
    rw [run,run,show k+(n+1)=k+1+n by omega]
    apply ih
    · simp only [step,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,g (k+1) (by omega),
        g (k+1+1) (by omega)]
      exact (show ∀ a b c d, a≠b → rule a c d≠rule b c d by decide) _ _ _ _ f
    intro j l
    simp only [step,ite_eq_right (show j≠0 by omega),g (j-1) (by omega),g j (by omega),g (j+1) (by omega)]

/-- The first n center inputs can steer the first n eastern sites to
an arbitrary target, from every initial eastern tape. -/
theorem steer (n : Nat) (u r : Tape) :
    ∃ a, ∀ i, i<n → run u a n i = r i := by
  induction n generalizing u with
  | zero => exact ⟨u,by intros; omega⟩
  | succ n ih =>
    have choose (b : Bool) : ∃ a, a 0=b ∧ ∀ j, j<n → run u a (n+1) j = r j := by
      obtain ⟨a,p⟩ := ih (step u b)
      let z : Tape := fun i => if i=0 then b else a (i-1)
      have q : z 0=b := rfl
      have s : shift z=a := by funext i; simp [shift,z]
      exact ⟨z,q,fun i l => by rw [run,q,s];exact p _ l⟩
    obtain ⟨a,ea,fa⟩ := choose false
    obtain ⟨b,eb,fb⟩ := choose true
    have ne : run u a (n+1) n ≠ run u b (n+1) n := by
      rw [run,run,ea,eb]
      have z : step u false 0≠step u true 0 :=
        (show ∀ i j, rule false i j≠rule true i j by decide) _ _
      have t : ∀ j, 0<j → step u false j = step u true j := by
        intro j l; simp [step,show j≠0 by omega]
      simpa using apart z t n (shift a) (shift b)
    have finish (z : Tape) (p : ∀ j, j<n → run u z (n+1) j=r j)
        (q : run u z (n+1) n=r n) :
        ∃ a, ∀ i, i<n+1 → run u a (n+1) i=r i := by
      refine ⟨z,fun i l => ?_⟩
      by_cases e : i=n
      · rw [e,q]
      exact p i (by omega)
    rcases (show ∀ a b c : Bool, a≠b → a=c ∨ b=c by decide) _ _ (r n) ne with h|h
    · exact finish a fa h
    exact finish b fb h

private theorem next {u : Tape} {t k : Nat} {b : Bool}
    (e : Hit u (k+1) t) (c : center t=b) :
    Hit (step u b) k (t+1) := by
  intro i l
  rw [actual_law,e i (by omega),e (i+1) (by omega)]
  unfold step
  cases i with
  | zero => rw [ite_eq_left rfl];exact congrArg (fun z => rule z _ _) c
  | succ i => simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,e i (by omega)]

private theorem reach {N : Nat} (a : Free N) (n m : Nat) (cap : m+n≤N)
    (u b : Tape) (o : Often (Hit u (m+n))) : Often (Hit (run u b n) m) := by
  induction n generalizing u b with
  | zero => exact o
  | succ n ih =>
    rw [run]
    apply ih (by omega)
    intro A
    obtain ⟨t,l,e,c⟩ := a u _ cap o (b 0) A
    exact ⟨t+1,by omega,next (k:=m+n) e c⟩

private theorem recurrent (k : Nat) : ∃ u, Often (Hit u k) := by
  induction k with
  | zero => exact ⟨fun _ => false,fun A => ⟨A,by omega,by unfold Hit;intros;omega⟩⟩
  | succ k ih =>
    obtain ⟨u,p⟩ := ih
    have q : ∃ b, Often (fun t => Hit u k t ∧ actual t (k+1)=b) := by
      by_cases h : Often (fun t => Hit u k t ∧ actual t (k+1)=true)
      · exact ⟨true,h⟩
      obtain ⟨A,z⟩ := Classical.not_forall.mp h
      refine ⟨false,fun B => ?_⟩
      obtain ⟨t,l,e⟩ := p (A+B)
      exact ⟨t,by omega,e,Bool.eq_false_iff.mpr (fun g => z ⟨t,by omega,e,g⟩)⟩
    obtain ⟨b,f⟩ := q
    refine ⟨fun i => if i=k then b else u i,fun A => ?_⟩
    obtain ⟨t,l,e,h⟩ := f A
    refine ⟨t,l,fun j g => ?_⟩
    by_cases eq : j=k
    · simpa [eq] using h
    simp [eq,e j (by omega)]

/-- Steering uses 2n initial eastern sites. The center may be reset at different
actual visits of the *same* prefix. No single path is assumed to realize all these resets. -/
theorem full {n : Nat} (a : Free (2*n)) (r : Tape) : Often (Hit r n) := by
  obtain ⟨u,o⟩ := recurrent (n+n)
  obtain ⟨b,f⟩ := steer n u r
  intro A
  obtain ⟨t,l,h⟩ := reach a n n (by omega) u b o A
  exact ⟨t,l,fun i v => (h i v).trans (f i v)⟩

/-- A predecessor through site k+1 with an explicit black sentinel at k+1. -/
def source (v : Tape) (b : Bool) (k : Nat) : Tape :=
  fun i => if i=0 then b else if i=k+1 then true else v (i-1)

/-- Store an old east word v and old center b. The suffix 010 forces
the sentinel, allowing exact left-permutive inversion. -/
def wrap (v : Tape) (b : Bool) (k : Nat) : Tape :=
  let x := source v b k
  fun i => if i≤k then rule (x i) (x (i+1)) (x (i+2)) else decide (i=k+2)

theorem unwrap {v : Tape} {b : Bool} {k t : Nat}
    (h : Hit (wrap v b k) (k+4) (t+1)) : center t=b ∧ Hit v k t := by
  let x := source v b k
  have black : actual t (k+1)=true := by
    apply reset (actual t (k+1)) (actual t (k+2)) (actual t (k+3)) (actual t (k+4))
      (actual t (k+5))
    · rw [←actual_law,h (k+1) (by omega)]
      simp [wrap] <;> omega
    · rw [←actual_law,h (k+2) (by omega)]
      simp [wrap] <;> omega
    · rw [←actual_law,h (k+3) (by omega)]
      simp [wrap] <;> omega
  have X : x (k+1)=true := by simp [x,source]
  have go (d : Nat) : ∀ i, i+d=k+1 → actual t i=x i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i l
      by_cases z : i=k+1
      · rw [z,black,X]
      have hi : i≤k := by omega
      have e := h i (by omega)
      rw [actual_law,show wrap v b k i=rule (x i) (x (i+1)) (x (i+2)) from ite_eq_left hi,
        ih (d-1) (by omega) (i+1) (by omega)] at e
      by_cases w : i=k
      · subst i
        rw [X] at e
        exact (show ∀ a b c d, rule a true b=rule c true d → a=c by decide) _ _ _ _ e
      rw [ih (d-2) (by omega) (i+2) (by omega)] at e
      exact (show ∀ a b c d, rule a b c=rule d b c → a=d by decide) _ _ _ _ e
  refine ⟨go (k+1) 0 (by omega),fun i l => ?_⟩
  have q := go (k-i) (i+1) (by omega)
  simpa [x,source,show i≠k by omega] using q

def encode (a : Tape) : Nat → Tape
  | 0 => fun _ => false
  | n+1 => wrap (encode a n) (a n) (4*n)

/-- A single 4n-site eastern word forces any prescribed preceding
n center readings, in chronological order, whenever it occurs. -/
theorem decode (a : Tape) (n t : Nat) (e : Hit (encode a n) (4*n) (t+n)) :
    ∀ i, i<n → center (t+i)=a i := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    rw [encode,show 4*(n+1)=4*n+4 by omega,←Nat.add_assoc] at e
    obtain ⟨c,v⟩ := unwrap e
    intro i l
    by_cases z : i=n
    · rw [z,c]
    exact ih v i (by omega)

theorem universal {n : Nat} (a : Free (8*n)) (w : Tape) :
    Often (fun t => ∀ i, i<n → center (t+i)=w i) := by
  have b : Free (2*(4*n)) := by rw [show 2*(4*n)=8*n by omega];exact a
  intro A
  obtain ⟨t,l,h⟩ := full b (encode w n) (A+n)
  refine ⟨t-n,by omega,decode w n (t-n) ?_⟩
  rwa [show t-n+n=t by omega]

/-- If every recurrent eastern prefix through width 8n has both centers,
every period of any tail must be at least 2^n. -/
theorem floor {T h n : Nat} (p : 0<h) (q : Regular h T) (f : Free (8*n)) :
    2^n≤h := by
  let good (i t : Nat) := T≤t ∧ ∀ j, j<n → center (t+j)=i.testBit j
  have visit (i : Nat) : ∃ t, good i t := universal f (Nat.testBit i) T
  let time := fun i => Classical.choose (visit i)
  have fit (i : Nat) : good i (time i) := Classical.choose_spec (visit i)
  apply Rule30LeftUnbounded.pigeonhole h (2^n) (fun i => time i%h)
    (fun _ _ => Nat.mod_lt _ p)
  intro i j l r e
  have s := aligned q (fit i).1 (fit j).1 e rfl
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases z : k<n
  · exact ((fit i).2 k z).symm.trans ((s k).trans ((fit j).2 k z))
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show n≤k by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l b),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r b)]

/-- Only the eastern word is fixed in this cylinder. -/
theorem pinned {T h n : Nat} (p : 0<h) (q : Regular h T) (small : h<2^n) :
    ∃ (v : Tape) (k A : Nat) (b : Bool), k≤8*n ∧ Often (Hit v k) ∧
      ∀ t, A≤t → Hit v k t → center t=b := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt small
  apply floor p q
  intro v k l o b
  intro A
  apply Classical.byContradiction
  intro none
  refine no ⟨v,k,A,!b,l,o,fun t u e => ?_⟩
  exact (show ∀ j b : Bool, j≠b → j= !b by decide) _ _ (fun g => none ⟨t,u,e,g⟩)

theorem problem1_of_free (f : ∀ N, Free N) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  have := floor (n:=h) p q (f _)
  exact Nat.not_le_of_lt Nat.lt_two_pow_self this

end Ruliology.CellularAutomata.Rule30Orbit.Steering

namespace Ruliology.CellularAutomata.Rule30Orbit.Pinning
open Rule30Jen Rule30Prize EastCode Coupling LocalEvent Black WestTree Basin
set_option maxHeartbeats 1800000

/-- Site zero is not read. The two sides need not have equal radii. -/
def Side (a k r t : Nat) := East a t k ∧ ∀ i, i<r → orbit a (i+1)=orbit t (i+1)

private theorem cone {x y h : Nat} (z : center x=center y)
    (e : East x y (h-1)) (w : ∀ i, i<h-1 → orbit x (i+1)=orbit y (i+1)) :
    ∀ t, t<h → center (x+t)=center (y+t) := by
  have q (t : Nat) : ∀ i : Int, (t:Int)-h<i → i+t<h → cell (x+t) i=cell (y+t) i := by
    induction t with
    | zero =>
      intro i l r
      rcases Int.lt_trichotomy i 0 with a|a|a
      · have b := w ((-i).toNat-1) (by omega)
        unfold orbit at b
        rwa [show -(((-i).toNat-1+1:Nat):Int)=i by omega] at b
      · subst i;exact z
      have b := e (i.toNat-1) (by omega)
      unfold Flux.E at b
      rwa [show ((i.toNat-1+1:Nat):Int)=i by omega] at b
    | succ t ih =>
      intro i l r
      rw [←Nat.add_assoc,←Nat.add_assoc,cell,cell,ih _ (by omega) (by omega),
        ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
  exact fun t b => q _ 0 (by omega) (by omega)

private theorem period {T h x y : Nat} (p : 0<h) (q : Regular h T)
    (l : T≤x) (r : T≤y) (c : ∀ t, t<h → center (x+t)=center (y+t)) : Same x y := by
  intro t
  have eq (a : Nat) (u : T≤a) : center (a+t)=center (a+t%h) :=
    aligned q (x:=a+t) (y:=a+t%h) (by omega) (by omega) (Nat.add_mod_mod a t h).symm rfl 0
  exact (eq x l).trans ((c _ (Nat.mod_lt t p)).trans (eq y r).symm)

/-- One strict eastern prefix with a late forced center, plus at most h−1
sites on each side, gives a recurrent cylinder with an exact common future.
The box omits the center. Every late pair inside it works. -/
theorem same_future {T h n : Nat} (p : 0<h) (q : Regular h T) (small : h<2^n) :
    ∃ a k A, k≤max (8*n) (h-1) ∧ Often (Side a k (h-1)) ∧
      ∀ x y, A≤x → A≤y → Side a k (h-1) x → Side a k (h-1) y → Same x y := by
  obtain ⟨v,d,M,b,le,o,f⟩ := Steering.pinned p q small
  let k := max d (h-1)
  obtain ⟨a,u,r⟩ := refine_box (S:=Steering.Hit v d) o k
  have occ : Often (Side a k (h-1)) := by
    intro N
    obtain ⟨t,l,_,e,w⟩ := r N
    exact ⟨t,l,e,fun j g => w j (by unfold k;omega)⟩
  refine ⟨a,k,T+M,by unfold k;omega,occ,?_⟩
  intro x y l m s t
  have seen (z : Nat) (sz : Side a k (h-1) z) : Steering.Hit v d z :=
    fun i h => (sz.1 i (by unfold k;omega)).symm.trans (u i h)
  have z := (f x (by omega) (seen x s)).trans (f y (by omega) (seen y t)).symm
  refine period p q (by omega) (by omega) (cone z ?_ ?_)
  · exact fun i b => (s.1 i (by unfold k;omega)).symm.trans (t.1 i (by unfold k;omega))
  exact fun i b => (s.2 i b).symm.trans (t.2 i b)

/-- No exceptional second visits remain once A is fixed. The prediction
width j and the protected depth d may depend on the pair. -/
theorem uniform {T h n : Nat} (p : 0<h) (q : Regular h T) (small : h<2^n) :
    ∃ a k A, k≤max (8*n) (h-1) ∧ Often (Side a k (h-1)) ∧
      ∀ x y, A≤x → A≤y → Side a k (h-1) x → Side a k (h-1) y →
        ∀ j d, Protect x j d → East x y j → ∀ i, i≤d → orbit x i=orbit y i := by
  obtain ⟨a,k,A,l,r,s⟩ := same_future p q small
  exact ⟨a,k,A,l,r,fun x y u v e w _ _ c f => predict c f (s x y u v e w)⟩

/-- A single pair, with one protected endpoint and no recurrence
requirement on either witness, suffices in each candidate cylinder. -/
theorem problem1_of_pairs
    (z : ∀ h, 0<h → ∃ n, h<2^n ∧
      ∀ a k, k≤max (8*n) (h-1) → Often (Side a k (h-1)) →
        ∀ A, ∃ x y j d, A≤x ∧ A≤y ∧ Side a k (h-1) x ∧ Side a k (h-1) y ∧
          Protect x j d ∧ East x y j ∧ orbit x d≠orbit y d) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨n,r,c⟩ := z h p
  obtain ⟨a,k,A,l,o,s⟩ := uniform p q r
  obtain ⟨x,y,j,d,u,v,e,w,g,f,b⟩ := c _ _ l o A
  exact b (s x y u v e w j d g f d (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.Pinning
