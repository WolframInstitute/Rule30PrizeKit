module

public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30FiniteDiagonals
public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Families
public import Ruliology.CellularAutomata.Rule30Orbit.Mirrors
public import Ruliology.CellularAutomata.Rule30Orbit.MovingMirror
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Repetition

Transport repeated windows through nested annuli. Bound fixed-lag
matches and test when an extension must involve the edge.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.RepeatedWindows
open Rule30Jen Rule30Realization Rule30FiniteDiagonals Rule30FiniteConfigs
open Rule30BlackRuns (stepRow runBlack nine_black_core)
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
-- Local copy of the Kit's arbitrary-row nine-black lemma and supporting
-- definitions, Rule30FiniteBlackRuns.lean lines 54-111, to avoid extra imports.
/-- The cells at columns `p, p + 1, …, p + n - 1` at time `t` of the evolution of `x`. -/
def rowAt (x : Int → Bool) (t : Nat) (p : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => evol x t p :: rowAt x t (p + 1) n

private theorem length_rowAt (x : Int → Bool) (t : Nat) :
    ∀ (n : Nat) (p : Int), (rowAt x t p n).length = n
  | 0, _ => rfl
  | n + 1, p => by simp [rowAt, length_rowAt x t n (p + 1)]

private theorem stepRow_rowAt (x : Int → Bool) (t : Nat) : ∀ (n : Nat) (p : Int),
    stepRow (evol x t (p - 1)) (rowAt x t p (n + 1)) = rowAt x (t + 1) p n
  | 0, _ => rfl
  | n + 1, p => by
    have ih := stepRow_rowAt x t n (p + 1)
    rw [show p + 1 - 1 = p by omega] at ih
    show rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) ::
        stepRow (evol x t p) (rowAt x t (p + 1) (n + 1)) =
      evol x (t + 1) p :: rowAt x (t + 1) (p + 1) n
    rw [ih]
    rfl

private theorem runBlack_rowAt (x : Int → Bool) (m : Int) : ∀ (k n t : Nat),
    (∀ s, s < k → evol x (t + s) m = true) →
      runBlack k (rowAt x t (m + 1) (n + k)) = rowAt x (t + k) (m + 1) n
  | 0, n, t, _ => by simp [runBlack]
  | k + 1, n, t, h => by
    have h0 : evol x t m = true := by simpa using h 0 (by omega)
    have hstep : stepRow true (rowAt x t (m + 1) (n + k + 1)) =
        rowAt x (t + 1) (m + 1) (n + k) := by
      have := stepRow_rowAt x t (n + k) (m + 1)
      rw [show m + 1 - 1 = m by omega, h0] at this
      exact this
    have ih := runBlack_rowAt x m k n (t + 1) (fun s hs => by
      have := h (s + 1) (by omega)
      rwa [show t + (s + 1) = t + 1 + s by omega] at this)
    show runBlack k (stepRow true (rowAt x t (m + 1) (n + (k + 1)))) =
      rowAt x (t + (k + 1)) (m + 1) n
    rw [show n + (k + 1) = n + k + 1 by omega, hstep, ih, show t + 1 + k = t + (k + 1) by omega]

/-! ### The nine-black shield, in any evolution -/

/-- **The nine-black shield.** In the evolution of any configuration, a column black for 9
consecutive steps forces white, black right after them in the next two columns. -/
private theorem nine_black (x : Int → Bool) (t : Nat) (m : Int)
    (h : ∀ s, s < 9 → evol x (t + s) m = true) :
    evol x (t + 9) (m + 1) = false ∧ evol x (t + 9) (m + 2) = true := by
  have h1 := runBlack_rowAt x m 9 2 t h
  have hmem : rowAt x t (m + 1) (2 + 9) ∈ allLists 11 := by
    have := mem_allLists (rowAt x t (m + 1) (2 + 9))
    rwa [length_rowAt] at this
  rw [nine_black_core _ hmem] at h1
  have h2 : rowAt x (t + 9) (m + 1) 2 = [evol x (t + 9) (m + 1), evol x (t + 9) (m + 1 + 1)] := rfl
  rw [h2] at h1
  simp only [List.cons.injEq] at h1
  refine ⟨h1.1.symm, ?_⟩
  rw [show m + 2 = m + 1 + 1 by omega]
  exact h1.2.1.symm

def clock (u : Nat) := decide (u%10 < 9)
def mimic (N : Nat) := conf seed (fun t => if t≤N then cell t 0 else clock (t-(N+1)))

theorem start (N : Nat) (p : Int) (a : -(N:Int) ≤ p) : mimic N p = seed p := by
  have h : seed = conf seed (fun t => cell t 0) := by
    refine Rule30Realization.unique (fun j e => ((realize seed _).1 j e).symm) (fun t => ?_)
    rw [(realize seed _).2 t, evol_seed]
  by_cases z : 1≤p
  · exact (realize seed _).1 p z
  conv => rhs; rw [h]
  unfold mimic conf
  rw [ite_eq_right z,ite_eq_right z]
  exact lc_congr seed _ _ (fun t l => ite_eq_left (by omega))

theorem trace (N u : Nat) : evol (mimic N) (N+1+u) 0 = clock u := by
  unfold mimic
  rw [(realize seed _).2,ite_eq_right (by omega),Nat.add_sub_cancel_left]

def mask (t : Nat) := ([
 36850573428735408328760266868697323893030634325,
 10141968060410715672008815084342962231476627029,
 40960563452720966947614278574612719475676642773,
 5254821791555662178640555831019259188533936405,
 31627323195057748324701290580413512497846674357,
 7747075706068746653553275680545402068580242981,
 41799805254649481261693844951748305328957142397,
 2136810719237858250916212479087123778901321025,
 27476900016819781606033167858747673427912883555,
 20521069802926260624188054172808821697590100310] : List Nat).getD (t%10) 0
def pattern (t d : Nat) := (mask t).testBit (d%155)

private theorem table : ∀ t : Fin 10, ∀ d : Fin 155,
    pattern t.val (d.val+2) =
      xor (pattern (t.val+1) (d.val+1)) (pattern t.val (d.val+1) || pattern t.val d.val) := by
  decide +kernel

theorem west (N d u : Nat) : evol (mimic N) (N+1+u) (-(d:Int)) = pattern u d := by
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih =>
    match d with
    | 0 =>
      have l : ∀ t : Fin 10, clock t.val=pattern t.val 0 := by decide
      rw [show -(↑(0:Nat):Int)=0 by rfl, trace]
      simpa only [mask,clock,pattern,Nat.mod_mod] using l ⟨u%10,by omega⟩
    | 1 =>
      have head : (clock u || evol (mimic N) (N+1+u) 1) = clock u := by
        by_cases h : u%10<9
        · simp [clock,h]
        have w := (nine_black (mimic N) (N+1+(u-9)) 0 (fun s hs => by
          rw [Nat.add_assoc,trace]
          exact decide_eq_true (by omega))).1
        rw [show N+1+(u-9)+9=N+1+u by omega] at w
        change evol (mimic N) (N+1+u) 1=false at w
        rw [w,Bool.or_false]
      have l : ∀ t : Fin 10, xor (clock (t.val+1)) (clock t.val) = pattern t.val 1 := by decide
      rw [show -(↑(1:Nat):Int)=0-1 by rfl, evol_left,Nat.add_assoc,trace,trace,
        show (0:Int)+1=1 by rfl,head]
      simpa only [mask,clock,pattern,Nat.mod_mod,show (u%10+1)%10=(u+1)%10 by omega] using
        l ⟨u%10,by omega⟩
    | k+2 =>
      rw [show -(↑(k+2:Nat):Int) = -↑(k+1:Nat)-1 by omega,evol_left,
        show -(↑(k+1:Nat):Int)+1= -↑k by omega,Nat.add_assoc,
        ih (k+1) (by omega),ih (k+1) (by omega),ih k (by omega)]
      symm
      simpa only [pattern,mask,Nat.mod_mod,show (u%10+1)%10=(u+1)%10 by omega,
        show (k%155+1)%155=(k+1)%155 by omega,show (k%155+2)%155=(k+2)%155 by omega] using
        table ⟨u%10,by omega⟩ ⟨k%155,by omega⟩

theorem unbounded (N D : Nat) : ∃ p : Int, p < -(D:Int) ∧ mimic N p=true := by
  apply Classical.byContradiction
  intro h
  have f (p : Int) (l : p < -(D:Int)) : mimic N p = false := by
    cases e : mimic N p with
    | true => exact False.elim (h ⟨p,l,e⟩)
    | false => rfl
  let d := 155*(D+N+2)
  have zero := Rule30FiniteConfigs.evol_eq_false_of_lt f (N+1) (-(d:Int)) (by unfold d; omega)
  have one := west N d 0
  have e : d%155=0 := by unfold d;omega
  rw [Nat.add_zero,zero,pattern,e] at one
  exact (by decide : false ≠ (mask 0).testBit 0) one


def Stack (x : Int → Bool) (q lo hi : Nat) : Nat → Prop
  | 0 => True
  | n+1 => 0<q ∧ ∃ k, lo ≤ k ∧ k+3≤hi ∧
       evol x q (↑(k+1:Nat))=false ∧ evol x q (↑(k+2:Nat))=true ∧
       evol x q (↑(k+3:Nat))=false ∧ Stack x (q-1) lo k n

def panel (N u H n D : Nat) := ∀ s d : Nat, s≤n → d≤D →
    evol (mimic N) (N+1+u+H-s) ((H:Int)-d) = pattern (u-s) d

theorem copy (N u H n D : Nat) (l : n≤u) (a : 2^(N+1+u+D) ∣ H) : panel N u H n D := by
  intro s d e g
  have white (p : Int) (h : 0<p) : mimic N p = false := by
    rw [start _ _ (by omega)]
    exact decide_eq_false (by omega : p≠0)
  obtain ⟨k,hk⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show N+1+(u-s)+d≤N+1+u+D by omega)) a
  have v := Rd_periodic_mul white (N+1+(u-s)+d) k (N+1+(u-s))
  rw [Nat.mul_comm k,← hk] at v
  unfold Rd at v
  rw [show N+1+(u-s)+H=N+1+u+H-s by omega,
      show (0:Int)+↑(N+1+u+H-s:Nat)-↑(N+1+(u-s)+d:Nat)=↑H-↑d by omega,
      show (0:Int)+↑(N+1+(u-s):Nat)-↑(N+1+(u-s)+d:Nat)= -↑d by omega] at v
  exact v.trans (west N d (u-s))

def idx (t : Nat) := ([1,1,1,1,1,1,7,5,7,3] : List Nat).getD (t%10) 0

private theorem marker (u j : Nat) : ∃ d, 155*j≤d ∧ d+3≤155*(j+1) ∧
    pattern u d=false ∧ pattern u (d+1)=true ∧ pattern u (d+2)=false := by
  have h : ∀ t : Fin 10, idx t.val≤7 ∧ pattern t.val (idx t.val)=false ∧
     pattern t.val (idx t.val+1)=true ∧ pattern t.val (idx t.val+2)=false := by decide
  have a : idx u≤7 ∧ pattern u (idx u)=false ∧ pattern u (idx u+1)=true ∧
      pattern u (idx u+2)=false := by
    simpa only [idx,pattern,mask,Nat.mod_mod] using h ⟨u%10,by omega⟩
  refine ⟨155*j+idx u,by omega,by omega,?_⟩
  simpa only [pattern,show (155*j+idx u)%155=idx u%155 by omega,
      show (155*j+idx u+1)%155=(idx u+1)%155 by omega,
      show (155*j+idx u+2)%155=(idx u+2)%155 by omega] using a.2

theorem overlap {N u H n D : Nat} (p : panel N u H n D) (l : n≤u) (b : D≤H)
    (j : Nat) (e : 155*(j+n)≤D) :
    Stack (mimic N) (N+1+u+H) (H-155*(j+n)) (H-155*j) n := by
  induction n generalizing u j with
  | zero => trivial
  | succ n ih =>
    obtain ⟨d,z,h,a,c,f⟩ := marker u j
    have q (v : Nat) (t : v≤D) :
        evol (mimic N) (N+1+u+H) ((H:Int)-v)=pattern u v := p 0 v (by omega) t
    refine ⟨by omega,H-(d+3),by omega,by omega,?_,?_,?_,?_⟩
    · rw [show (↑(H-(d+3)+1:Nat):Int)=↑H-↑(d+2:Nat) by omega,q _ (by omega),f]
    · rw [show (↑(H-(d+3)+2:Nat):Int)=↑H-↑(d+1:Nat) by omega,q _ (by omega),c]
    · rw [show (↑(H-(d+3)+3:Nat):Int)=↑H-↑d by omega,q _ (by omega),a]
    have down : panel N (u-1) H n D := by
      intro s w r t
      rw [show N+1+(u-1)+H-s=N+1+u+H-(s+1) by omega,show u-1-s=u-(s+1) by omega]
      exact p _ w (by omega) t
    have r := ih down (by omega) (j+1) (by omega)
    rw [show N+1+(u-1)+H=N+1+u+H-1 by omega,show j+1+n=j+(n+1) by omega] at r
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨x,k,y,i,rest⟩ := r
      exact ⟨x,k,y,by omega,rest⟩

/-- Simultaneously many overlapping ladders, on one progression of terminal
    ages, entirely within the prescribed inward margin. The whole panel,
    including columns at offsets differing by 155, has the same template. -/
theorem many (N n M B r P : Nat) (hp : 0<P) :
    ∃ u a b : Nat, n≤u ∧ 0<b ∧ ∀ v : Nat, ∃ H : Nat,
      N+1+u+H=r+(a+v*b)*P ∧ H+B≤N+1+u+H ∧ 155*(M+n)<H ∧
      panel N u H n (155*(M+n)) ∧
      ∀ j, j≤M → Stack (mimic N) (N+1+u+H) (H-155*(j+n)) (H-155*j) n := by
  let D := 155*(M+n)
  let A := N+1+n+B
  let u := r+A*P-(N+1)
  let b := 2^(N+1+u+D)
  have e := Nat.le_mul_of_pos_right A hp
  have p : 0<b := Nat.two_pow_pos _
  have l : n≤u := by unfold u;unfold A at *;omega
  refine ⟨u,A+(D+1)*b,b,l,p,fun v => ?_⟩
  let H := ((D+1+v)*b)*P
  have w : D<H := by
    have g := Nat.le_mul_of_pos_right (D+1+v) p
    have f := Nat.le_mul_of_pos_right ((D+1+v)*b) hp
    unfold H;omega
  have m := copy N u H n D l (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left b (D+1+v)) P)
  refine ⟨H,?_,?_,w,m,fun j z => overlap m l (by omega) j (by unfold D;omega)⟩
  · unfold H
    rw [Nat.add_mul (D+1) v, Nat.add_assoc A, Nat.add_mul A]
    unfold u;unfold A at *;omega
  · unfold u;unfold A at *;omega

theorem same {N u H n D : Nat} (p : panel N u H n D) (d e s : Nat)
    (l : d ≤ D) (g : e ≤ D) (t : s≤n) (z : d%155=e%155) :
    evol (mimic N) (N+1+u+H-s) ((H:Int)-d) =
      evol (mimic N) (N+1+u+H-s) ((H:Int)-e) := by
  rw [p s _ t l,p s _ t g,pattern,pattern,z]

end Ruliology.CellularAutomata.Rule30Orbit.RepeatedWindows

namespace Ruliology.CellularAutomata.Rule30Orbit.Annular
open Rule30Jen Rule30Prize Rule30MaskedJen MovingMirror
set_option maxHeartbeats 3000000

/-- An arbitrary Rule 30 film. Offsets in both time and space are allowed. -/
structure Film where
  atSite : Nat → Int → Bool
  legal : ∀ k i, atSite (k+1) i =
    rule (atSite k (i-1)) (atSite k i) (atSite k (i+1))

structure Pair where
  west : Film
  east : Film

def Pair.W (p : Pair) (t : Nat) (r : Int) := p.west.atSite t (-r)
def Pair.E (p : Pair) (t : Nat) (r : Int) := p.east.atSite t r
def Pair.obs (p : Pair) (t : Nat) (r : Int) := xor (p.W t r) (p.E t r)
def Pair.flip (p : Pair) : Pair := ⟨p.east,p.west⟩
def Agree (p q : Pair) (t : Nat) (r : Int) :=
  p.W t r = q.W t r ∧ p.E t r = q.E t r

private theorem wl (p : Pair) (k : Nat) (r : Int) :
    p.W (k+1) r = rule (p.W k (r+1)) (p.W k r) (p.W k (r-1)) := by
  unfold Pair.W
  rw [p.west.legal, show -(r+1) = -r-1 by omega, show -(r-1) = -r+1 by omega]

private theorem el (p : Pair) (k : Nat) (r : Int) :
    p.E (k+1) r = rule (p.E k (r-1)) (p.E k r) (p.E k (r+1)) := p.east.legal k _

def fan (p : Pair) (k : Nat) (r : Int) : Fan :=
  ⟨p.W k r,p.W k (r+1),p.W k (r+2),p.W k (r+3),p.W k (r+4),
   p.E k r,p.E k (r+1),p.E k (r+2),p.E k (r+3),p.E k (r+4)⟩

def inn (p : Pair) (k : Nat) (r : Int) : Input :=
  ⟨p.W k (r-1),p.W k (r-2),p.E k (r-2)⟩

private theorem go (p : Pair) (k : Nat) (r : Int) (g : p.E k (r-1)=false) :
    fan p (k+1) (r-1) = step (fan p k r) (inn p k r) := by
  simp only [fan,inn,step,wl,el,Fan.mk.injEq]
  repeat' apply And.intro
  all_goals try rw [← g]
  all_goals congr 1 <;> congr 1 <;> omega

private theorem narrow {p q : Pair} {s : Nat} {r : Int}
    (a : ∀ j, r-10≤j → j<r → Agree p q s j)
    (k : Nat) (j : Int) (l : r-10+k≤j) (u : j<r-k) : Agree p q (s+k) j := by
  induction k generalizing j with
  | zero => exact a j (by omega) (by omega)
  | succ k ih =>
    have a := ih (j-1) (by omega) (by omega)
    have b := ih j (by omega) (by omega)
    have c := ih (j+1) (by omega) (by omega)
    unfold Agree
    rw [←Nat.add_assoc,wl,wl,el,el,a.1,a.2,b.1,b.2,c.1,c.2]
    exact ⟨rfl,rfl⟩

private theorem chain (a b : Nat → Fan) (i : Nat → Input)
    (p : ∀ k, k<5 → a (k+1)=step (a k) (i k))
    (q : ∀ k, k<5 → b (k+1)=step (b k) (i k))
    (z : matchTwo (a 0) (b 0)) (o : matchThree (a 1) (b 1))
    (v : ∀ k, 2≤k → k≤5 → matchFan (a k) (b k)) : False := by
  have v2 := v 2 (by decide) (by decide)
  have v3 := v 3 (by decide) (by decide)
  have v4 := v 4 (by decide) (by decide)
  have v5 := v 5 (by decide) (by decide)
  have P (k : Nat) (l : k<5) : a (k+1)=step (a k) (i k) := p k l
  have Q (k : Nat) (l : k<5) : b (k+1)=step (b k) (i k) := q k l
  have p0 := P 0 (by decide); have p1 := P 1 (by decide); have p2 := P 2 (by decide)
  have p3 := P 3 (by decide); have p4 := P 4 (by decide)
  have q0 := Q 0 (by decide); have q1 := Q 1 (by decide); have q2 := Q 2 (by decide)
  have q3 := Q 3 (by decide); have q4 := Q 4 (by decide)
  simp only [Nat.reduceAdd] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q4
  simp only [p0,p1,p2,p3,p4,q0,q1,q2,q3,q4] at o v2 v3 v4 v5
  exact blocked _ _ _ _ _ _ _ z o v2 v3 v4 v5

/-- A local strengthening of the old moving frame test. The interior
past the ten sites need not agree, and the two films can be unrelated. -/
theorem edge {p q : Pair} {s : Nat} {r : Int}
    (a : ∀ j, r-10≤j → j<r → Agree p q s j)
    (b : ∀ k, k≤5 → ∀ j, r-5≤j → j≤r+2 → p.obs (s+k) j=q.obs (s+k) j) :
    Agree p q s r := by
  by_cases w : p.W s r=q.W s r
  · have e := b 0 (by decide) r (by omega) (by omega)
    unfold Pair.obs at e
    exact ⟨w,(by decide : ∀ a b c d : Bool, a=c → xor a b=xor c d → b=d) _ _ _ _ w e⟩
  let R (k : Nat) := r-(k:Int)
  have lft (k : Nat) (l : k≤5) : p.W (s+k) (R k) ≠ q.W (s+k) (R k) := by
    induction k with
    | zero => simpa [R] using w
    | succ k ih =>
      have h := narrow a k (R k-1) (by unfold R;omega) (by unfold R;omega)
      have j := narrow a k (R k-1-1) (by unfold R;omega) (by unfold R;omega)
      rw [←Nat.add_assoc, show R (k+1)=R k-1 by unfold R; omega,wl,wl,
        Int.sub_add_cancel,h.1,j.1]
      exact (by decide : ∀ a b c d : Bool, a≠b → rule a c d≠rule b c d) _ _ _ _ (ih (by omega))
  have rgt (k : Nat) (l : k≤5) : p.E (s+k) (R k) ≠ q.E (s+k) (R k) :=
    (by decide : ∀ a b c d : Bool, a≠c → xor a b=xor c d → b≠d) _ _ _ _ (lft k l)
      (b k l (R k) (by unfold R;omega) (by unfold R;omega))
  let u k := fan p (s+k) (R k)
  let v k := fan q (s+k) (R k)
  let z k := inn p (s+k) (R k)
  have next (k : Nat) (l : k<5) : u (k+1)=step (u k) (z k) ∧ v (k+1)=step (v k) (z k) := by
    have h := narrow a k (R k-1) (by unfold R;omega) (by unfold R;omega)
    have j := narrow a k (R k-2) (by unfold R;omega) (by unfold R;omega)
    have ne := rgt (k+1) (by omega)
    rw [←Nat.add_assoc,show R (k+1)=R k-1 by unfold R;omega,el,el,
      show R k-1-1=R k-2 by omega] at ne
    have white := (by decide : ∀ a b c d e f : Bool, a=d → b=e → rule a b c ≠ rule d e f →
      b=false ∧ e=false) _ _ _ _ _ _ j.2 h.2 ne
    have d : inn p (s+k) (R k)=inn q (s+k) (R k) := by
      unfold inn
      rw [h.1,j.1,j.2]
    unfold u v z
    rw [←Nat.add_assoc,show R (k+1)=R k-1 by unfold R;omega,go _ _ _ white.1,
       go _ _ _ white.2,d]
    exact ⟨rfl,rfl⟩
  have two (k : Nat) (l : k≤5) : matchTwo (u k) (v k) :=
    ⟨lft k l,rgt k l,b k l (R k+1) (by unfold R;omega) (by unfold R;omega),
       b k l (R k+2) (by unfold R;omega) (by unfold R;omega)⟩
  have three (k : Nat) (d : 1≤k) (l : k≤5) : matchThree (u k) (v k) :=
    ⟨two k l,b k l (R k+3) (by unfold R;omega) (by unfold R;omega)⟩
  exact False.elim (chain u v z (fun k h => (next k h).1) (fun k h => (next k h).2)
    (two 0 (by decide)) (three 1 (by decide) (by decide))
    (fun k h l => ⟨three k (by omega) l,b k l (R k+4) (by unfold R;omega)
      (by unfold R;omega)⟩))


def Core (p q : Pair) (s : Nat) (b : Int) :=
  ∀ j, b+3≤j → j≤b+12 → Agree p q s j

def Match (p q : Pair) (s : Nat) (b : Int) :=
  ∀ j, b≤j → j≤b+15 → p.obs s j=q.obs s j

/-- The moving frame can be entered from either side. Together the two
exclusions keep a strip of width ten fixed under the next update. -/
theorem advanceCore {p q : Pair} {s : Nat} {b : Int} (a : Core p q s b)
    (m : ∀ k, k≤5 → Match p q (s+k) b) : Core p q (s+1) b := by
  have hi := edge (r:=b+13) (p:=p) (q:=q) (s:=s)
    (fun j l u => a j (by omega) (by omega))
    (fun k z j l u => m k z j (by omega) (by omega))
  have lower : Agree p.flip q.flip s (-(b+2)) := by
    apply edge
    · intro j l u
      have v := a (-j) (by omega) (by omega)
      refine ⟨v.2,?_⟩
      simpa [Pair.flip,Pair.E,Pair.W] using v.1
    intro k z j l u
    have v := m k z (-j) (by omega) (by omega)
    simp only [Pair.obs,Pair.W,Pair.E,Pair.flip,Int.neg_neg] at v ⊢
    exact (by decide : ∀ a b c d : Bool, xor a b=xor c d → xor b a=xor d c) _ _ _ _ v
  have lo : Agree p q s (b+2) := by
    refine ⟨lower.2,?_⟩
    simpa [Pair.flip,Pair.W,Pair.E] using lower.1
  have wide (j : Int) (l : b+2≤j) (u : j≤b+13) : Agree p q s j := by
    by_cases x : j=b+2
    · rwa [x]
    by_cases y : j=b+13
    · rwa [y]
    exact a _ (by omega) (by omega)
  intro j l u
  have h := wide (j-1) (by omega) (by omega)
  have f := wide j (by omega) (by omega)
  have g := wide (j+1) (by omega) (by omega)
  unfold Agree
  rw [wl,wl,el,el,h.1,h.2,f.1,f.2,g.1,g.2]
  exact ⟨rfl,rfl⟩

/-- Ten bits on just one side and the observed XOR band suffice, with
lookahead five. No relationship between the underlying films is assumed. -/
theorem decoder {p q : Pair} {b : Int} {L : Nat}
    (h : ∀ j, b+3≤j → j≤b+12 → p.E 0 j=q.E 0 j)
    (m : ∀ k, k≤L+4 → Match p q k b) (i : Nat) (l : i≤L) : Core p q i b := by
  induction i with
  | zero =>
    intro j a u
    have e := h j a u
    have v := m 0 (by omega) j (by omega) (by omega)
    exact ⟨(by decide : ∀ a b c d : Bool, b=d → xor a b=xor c d → a=c) _ _ _ _ e v,e⟩
  | succ i ih =>
    exact advanceCore (ih (by omega)) (fun k z => m _ (by omega))

def single (x : Nat) : Film :=
  ⟨fun k i => cell (x+k) i,fun k i => by
    rw [←Nat.add_assoc,cell]⟩

/-- A second independent film may be added in reverse order to the western
side of the singleton. Its two starts need not come from the same film. -/
theorem deadline {B C : Film} {x y : Nat} {b : Int} (l : x<y)
    (a : b+12≤y)
    (e : ∀ j, b+3≤j → j≤b+12 → B.atSite 0 j=C.atSite 0 j) :
    ∃ k : Nat, (k:Int)+b+8≤y ∧ ¬ Match ⟨single x,B⟩ ⟨single y,C⟩ k b := by
  apply Classical.byContradiction
  intro no
  let L := ((y:Int)-b-12).toNat
  have eq := decoder (p:=⟨single x,B⟩) (q:=⟨single y,C⟩) (b:=b) (L:=L) e
    (fun k u => Classical.byContradiction fun bad => no ⟨k,by unfold L at u;omega,bad⟩)
  apply window_jen_col (i:=-(b+12)) L l (by unfold L;omega)
  · intro s h
    exact (eq s h _ (by omega) (by omega)).1
  intro s h
  have same (j : Int) (l : b+3≤j) (u : j≤b+12) :
      cell (x+s) (-j)=cell (y+s) (-j) := (eq s (by omega) j l u).1
  unfold orCol
  rw [same (b+12) (by omega) (by omega),show -(b+12)+1= -(b+11) by omega,
      same (b+11) (by omega) (by omega)]

def blend (B : Film) (d : Int) (t : Nat) :=
  xor (cell t (-d)) (B.atSite t d)

def later (B : Film) (x : Nat) : Film :=
  ⟨fun k j => B.atSite (x+k) j,fun k j => by rw [←Nat.add_assoc,B.legal]⟩

/-- The same bound works for every spacing of the strips. Each of the
1,025 distinct starts has length at most the displayed horizon. -/
theorem capacity (B : Film) (b : Int) (t : Nat → Nat)
    (inc : ∀ i j, i<j → j≤1024 → t i<t j)
    (late : ∀ i, i≤1024 → b+12≤t i) :
    ∃ i j k : Nat, i<j ∧ j≤1024 ∧ (k:Int)+b+8≤t j ∧
      ∃ d : Int, b≤d ∧ d≤b+15 ∧ blend B d (t i+k)≠blend B d (t j+k) := by
  obtain ⟨i,j,l,u,h⟩ := pigeonhole 10
    (fun z => (List.range 10).map (fun v : Nat => B.atSite (t z) (b+3+v))) (by simp)
  have ub : j≤1024 := u
  have e (d : Int) (a : b+3≤d) (c : d≤b+12) :
      (later B (t i)).atSite 0 d=(later B (t j)).atSite 0 d := by
    have v := congrArg (fun xs => xs.getD (d-(b+3)).toNat false) h
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range
      (show (d-(b+3)).toNat<10 by omega),Option.map_some,Option.getD_some] at v
    rwa [show b+3+↑(d-(b+3)).toNat=d by omega] at v
  obtain ⟨k,g,n⟩ := deadline (inc i j l ub) (late j ub) e
  refine ⟨i,j,k,l,ub,g,?_⟩
  apply Classical.byContradiction
  intro bad
  exact n (fun d a c => Classical.byContradiction fun ne => bad ⟨d,a,c,ne⟩)

/-- A discrepancy at a prescribed lag, not just an unknown multiple. -/
theorem fixed_lag (B : Film) (b : Int) (A P : Nat) (a : b+12≤A) (p : 0<P) :
    ∃ t : Nat, A≤t ∧ ((t+P:Int)+b+8≤2*A+2048*(P:Int)) ∧
      ∃ d : Int, b≤d ∧ d≤b+15 ∧ blend B d t≠blend B d (t+P) := by
  obtain ⟨i,j,k,l,u,g,d,e,f,v⟩ := capacity B b (fun i => A+i*P)
    (fun i j l _ => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right l p) _)
    (fun i _ => by omega)
  have z := Nat.mul_le_mul_right P u
  apply Classical.byContradiction
  intro no
  have all (m : Nat) (c : m≤j) : blend B d (A+m*P+k)=blend B d (A+k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have bnd := Nat.mul_le_mul_right P c
      rw [Nat.succ_mul] at bnd ⊢
      have x := ih (by omega)
      rw [show A+(m*P+P)+k=A+m*P+k+P by omega,←x]
      exact Eq.symm (Classical.byContradiction fun neq =>
        no ⟨A+m*P+k,by omega,by omega,d,e,f,neq⟩)
  exact v ((all i (by omega)).trans (all j (by omega)).symm)

end Ruliology.CellularAutomata.Rule30Orbit.Annular

namespace Ruliology.CellularAutomata.Rule30Orbit.AnnularStress
open Rule30Jen Rule30Realization Rule30FiniteConfigs Diamond Annular
set_option maxHeartbeats 2000000

def candidate (M : Nat) : Film := ⟨F M, fun _ _ => rfl⟩
def clock40 : Film := ⟨B, law⟩
def bit (x : Int → Bool) (t d : Nat) := xor (evol x t (-(d:Int))) (evol x t d)
def bg (t d : Nat) := xor (B t (-(d:Int))) (B t d)

private theorem interior {M t : Nat} {i : Int} (l : (t:Int)-M<i) (u : i+t<M) :
    F M t i=B t i := by
  by_cases v : 0≤i
  · exact inside v u
  exact within (r:=(-i).toNat) (by omega) (by omega) (by omega)

private theorem earlier {M t d : Nat} (l : d+t<M) :
    bit (seedAt M) t d=bg t d := by
  unfold bit bg
  change xor (F M t (-(d:Int))) (F M t d) = _
  rw [interior (by omega) (by omega),interior (by omega) (by omega)]

/-- A single incoming discrepancy, with its western mate, forces a
mirror discrepancy on each eligible radial interval of width eight. -/
theorem shell {M b : Nat} (eight : M%8=0) (lo : 1≤b) (hi : b+5≤M) :
    ∃ t d : Nat, M≤t+b+5 ∧ t+b≤M ∧ b≤d ∧ d≤b+7 ∧
      bit (seedAt M) t d≠bg t d := by
  let s := M-(b+5)
  let r : Int := (b:Int)+5
  let p : Pair := ⟨candidate M,candidate M⟩
  let q : Pair := ⟨clock40,clock40⟩
  have inner (j : Int) (l : r-10≤j) (u : j<r) : Agree p q s j := by
    unfold r at *
    unfold s
    exact ⟨interior (i:=-j) (by omega) (by omega),interior (i:=j) (by omega) (by omega)⟩
  apply Classical.byContradiction
  intro bad
  have same (k : Nat) (l : k≤5) (j : Int) (a : r-5≤j) (u : j≤r+2) :
      p.obs (s+k) j=q.obs (s+k) j := by
    unfold r at a u
    have eq : bit (seedAt M) (s+k) j.toNat=bg (s+k) j.toNat :=
      Classical.byContradiction fun ne => bad ⟨_,_,by unfold s;omega,by unfold s;omega,
        by omega,by omega,ne⟩
    unfold bit bg at eq
    rw [show (j.toNat:Int)=j by omega] at eq
    exact eq
  have e := (Annular.edge inner same).2
  exact incoming (i:=r) (t:=s) eight (by unfold r;omega) (by unfold r s;omega) e

def Failures (x : Int → Bool) (A P N M : Nat) :=
  ∀ b, 1≤b → b≤N → ∃ t d : Nat, M≤t+b+5 ∧ t+b≤M ∧ b≤d ∧ d≤b+7 ∧
    ∀ p : Nat, 0<p → p≤P →
      A≤t-40*p ∧ bit x (t-40*p) d≠bit x t d ∧
        ∃ u : Nat, t-40*p≤u ∧ u+p≤t ∧ bit x u d≠bit x (u+p) d

private theorem any_lag {x : Int → Bool} {d t p : Nat} (big : 40*p≤t)
    (e : bit x (t-40*p) d≠bit x t d) :
    ∃ u : Nat, t-40*p≤u ∧ u+p≤t ∧ bit x u d≠bit x (u+p) d := by
  apply Classical.byContradiction
  intro no
  have path (m : Nat) (h : m≤40) : bit x (t-40*p) d=bit x (t-40*p+m*p) d := by
    induction m with
    | zero => simp
    | succ m ih =>
      have v := Nat.mul_le_mul_right p h
      rw [Nat.succ_mul m p] at v ⊢
      rw [←Nat.add_assoc]
      exact (ih (by omega)).trans (Classical.byContradiction fun ne =>
        no ⟨_,by omega,by omega,ne⟩)
  exact e (by simpa only [Nat.sub_add_cancel big] using path 40 (by decide))

theorem forced {M A P N : Nat} (eight : M%8=0) (hi : A+40*P+N+5≤M) :
    Failures (seedAt M) A P N M := by
  intro b l u
  obtain ⟨t,d,v,w,c,g,n⟩ := shell (M:=M) eight l (by omega)
  refine ⟨t,d,v,w,c,g,?_⟩
  intro p pl pu
  have e : bit (seedAt M) (t-40*p) d≠bit (seedAt M) t d := by
    rw [earlier (by omega)]
    have s (j : Int) : B (t-40*p) j=B t j := by
      have h := periodic_mul (f:=fun z => B z j) (T:=0) (P:=40)
        (fun z _ => clock z j) p (t-40*p) (by omega)
      rw [show t-40*p+p*40=t by omega] at h
      exact h.symm
    unfold bg
    rw [s,s]
    exact Ne.symm n
  exact ⟨by omega,e,any_lag (by omega) e⟩

/-- One genuine all-time periodic center, finite initial east, arbitrarily
many prescribed bands simultaneously. The initial row depends on A,P,N. -/
theorem simultaneous (A P N : Nat) : ∃ (x : Int → Bool) (M : Nat),
    (∀ i : Int, M<i → x i=false) ∧ (∀ t, evol x t 0=B t 0) ∧
    (∀ t, evol x (t+40) 0=evol x t 0) ∧ evol x 0 0≠evol x 2 0 ∧
    Failures x A P N M := by
  let M := 8*(A+40*P+N+5)
  refine ⟨seedAt M,M,fun _ u => cutoff u,wall _,fun t =>
    (wall M _).trans ((clock t 0).trans (wall _ _).symm),?_,
    forced (by unfold M;omega) (by unfold M;omega)⟩
  rw [show evol (seedAt M) 0 0=B 0 0 from wall _ _,show evol (seedAt M) 2 0=B 2 0 from wall _ _]
  decide

/-- Finite support on both sides works if only a finite observation
horizon is requested. The width grows with that horizon. -/
theorem finite (A P N H : Nat) : ∃ (x : Int → Bool) (M : Nat),
    (∀ i : Int, i< -((M+7+H:Nat):Int) ∨ M<i → x i=false) ∧
    (∀ t, t≤M+7+H → evol x t 0=B t 0) ∧ Failures x A P N M := by
  obtain ⟨x,M,r,c,_,_,f⟩ := simultaneous A P N
  let y := truncate x (M+7+H)
  refine ⟨y,M,?_,fun t u => (keep _ _ _ _ (by omega)).trans (c t),?_⟩
  · intro i v
    unfold y truncate
    split
    · rfl
    exact r i (by omega)
  intro b l u
  obtain ⟨t,d,v,w,a,g,h⟩ := f b l u
  have eq (s : Nat) (hs : s≤t) : bit y s d = bit x s d := by
    unfold bit y
    rw [keep _ _ _ _ (by omega),keep _ _ _ _ (by omega)]
  refine ⟨t,d,v,w,a,g,?_⟩
  intro p pl pu
  obtain ⟨old,ne,k,i,j,z⟩ := h p pl pu
  refine ⟨old,?_,k,i,j,?_⟩
  · rw [eq _ (by omega),eq _ (by omega)]
    exact ne
  rw [eq _ (by omega),eq _ (by omega)]
  exact z

end Ruliology.CellularAutomata.Rule30Orbit.AnnularStress

namespace Ruliology.CellularAutomata.Rule30Orbit.Tower
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 1700000

/-- A dyadic gap survives translation in either direction by a later,
strictly deeper first gap. -/
theorem farther {a b d e : Nat} (p : 0<b) (f : Gap b e) (l : d<e) :
    Gap (a+b) d ↔ Gap a d := by
  obtain ⟨y,_,_,g,z,_⟩ := transfer (n:=0) p (by simp)
  rw [Clocks.unique g f] at z
  unfold Gap
  rw [z d l a]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun _ =>
      forall_congr' fun v => by rw [z _ (Nat.lt_trans v l) a]

/-- Any odd common factor multiplies the necessary separation. -/
theorem odd_space {a d k : Nat} (p : 0<a) (g : Gap a d)
    (div : 2*k+1 ∣ a) : (2*k+1)*d < 2*a := by
  obtain ⟨r,f⟩ := div
  by_cases h : k=0
  · obtain ⟨e,_,v,w,_⟩ := transfer (n:=0) p (by simp)
    rw [Clocks.unique w g] at v
    simpa [h]
  have lt := (Pocket.far p g f (by omega)).1
  rw [f,Nat.mul_left_comm 2]
  exact Nat.mul_lt_mul_of_pos_left lt (by omega)

/-- A pair of translated centers, in a single row age q.
If their first failures occur at delays D−x and E−y in that order,
with x<y, the difference y−x must itself carry the shallower gap. -/
theorem separation {q x y D E k : Nat} (a : x<y) (b : y<q)
    (g : Gap (q-x) D) (f : Gap (q-y) E) (later : D-x<E-y)
    (odd : 2*k+1 ∣ y-x) :
    Gap (y-x) D ∧ (2*k+1)*D < 2*(y-x) := by
  have v : Gap (y-x) D := by
    rw [←farther (by omega : 0<q-y) f (by omega : D<E)]
    rwa [show y-x+(q-y)=q-x by omega]
  exact ⟨v,odd_space (by omega) v odd⟩

/-- At age y the last 2*x+1 cells by the east edge reproduce the
complete earlier finite row x. Then there are D−2*x−1 whites and a
black, reading toward the west. -/
def Suffix (x y D : Nat) : Prop :=
  (∀ i, i≤2*x → R i y=R i x) ∧
  (∀ i, 2*x<i → i<D → R i y=false) ∧ R D y=true

theorem copy {x y D : Nat} (a : x<y) (l : 2*x<D)
    (g : Gap (y-x) D) : Suffix x y D := by
  obtain ⟨e,_,_,f,z,v⟩ := transfer (n:=0) (by omega : 0<y-x) (by simp)
  rw [Clocks.unique f g] at z v
  have w (i : Nat) (b : i<D) : R i y=R i x := by
    have u := z i b x
    rwa [show x+(y-x)=y by omega] at u
  have u := v x
  rw [show x+(y-x)=y by omega,R_lt l] at u
  exact ⟨fun i b => w _ (by omega),fun i r s => (w i s).trans (R_lt r),u⟩

/-- Constructive ages for any requested progression and lower bounds
on white margins after the copied rows. -/
def age (P A : Nat) (B : Nat → Nat) : Nat → Nat
  | 0 => A
  | i+1 => let x := age P A B i
           x+3*(P*2^(2*x+B i+1))

def Stack (P : Nat) (B t D : Nat → Nat) : Prop :=
  (∀ i, 2*t i+B i+1<D i ∧ D i<t (i+1)) ∧
  (∀ i j, i<j → t i<t j ∧ P ∣ t j-t i ∧ Gap (t j-t i) (D i))

theorem build {P : Nat} (p : 0<P) (A : Nat) (B : Nat → Nat) :
    ∃ D, Stack P B (age P A B) D := by
  let t := age P A B
  have one (i : Nat) : ∃ d, 2*t i+B i+1<d ∧ d<t (i+1) ∧
      t i<t (i+1) ∧ P ∣ t (i+1)-t i ∧ Gap (t (i+1)-t i) d := by
    let n := 2*t i+B i+1
    let r := P*2^n
    have h : 0<3*r := Nat.mul_pos (by decide) (Nat.mul_pos p (Nat.two_pow_pos _))
    obtain ⟨d,l,_,g,_⟩ := transfer (n:=n) h
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) 3)
    have s := (Pocket.far (r:=r) (j:=1) h g rfl (by decide)).1
    have nt : t (i+1)=t i+3*r := by rw [show t=age P A B by rfl, age]
    rw [nt, Nat.add_sub_cancel_left]
    exact ⟨d,l,by omega,by omega,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) 3,g⟩
  let D := fun i => Classical.choose (one i)
  have good (i : Nat) : 2*t i+B i+1<D i ∧ D i<t (i+1) ∧ t i<t (i+1) ∧
      P ∣ t (i+1)-t i ∧ Gap (t (i+1)-t i) (D i) := Classical.choose_spec (one i)
  have many (i j : Nat) (l : i<j) : t i<t j ∧ P ∣ t j-t i ∧
      Gap (t j-t i) (D i) ∧ D i<t j := by
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨z,b,a,m,v⟩ := good j
      by_cases e : i=j
      · subst j;exact ⟨a,m,v,b⟩
      obtain ⟨h,s,g,u⟩ := ih (by omega)
      rw [show t (j+1)-t i=t j-t i+(t (j+1)-t j) by omega]
      exact ⟨by omega,Nat.dvd_add s m,(farther (by omega) v (by omega : D i<D j)).mpr g,
        by omega⟩
  refine ⟨D,fun i => ⟨(good i).1,(good i).2.1⟩,fun i j l => ?_⟩
  obtain ⟨a,b,c,_⟩ := many i j l
  exact ⟨a,b,c⟩

theorem nested {P : Nat} {B t D : Nat → Nat} (s : Stack P B t D)
    {i j : Nat} (l : i<j) :
    Suffix (t i) (t j) (D i) ∧ D i-t i<t j ∧ t j<D j-t j ∧
    (∀ k, 2*k+1 ∣ P → (2*k+1)*D i<2*(t j-t i)) := by
  obtain ⟨x,m,g⟩ := s.2 i j l
  obtain ⟨a,b⟩ := s.1 i
  have c := (s.1 j).1
  have t' : t (i+1)≤t j := by
    by_cases y : i+1=j
    · exact Nat.le_of_eq (congrArg t y)
    exact Nat.le_of_lt (s.2 _ _ (by omega : i+1<j)).1
  exact ⟨copy x (by omega) g,by omega,by omega,
    fun _ z => odd_space (by omega) g (Nat.dvd_trans z m)⟩

/-- Under center periodicity, at the *one* age t j the sites
t j−t i for i<j agree with the actual center on any requested past
and through strictly staggered future deadlines. The exact failure
at deadline D i−t i occurs for every j>i. -/
theorem stagger {P T H : Nat} {B t D : Nat → Nat}
    (ep : ∀ u, T≤u → center (u+P)=center u)
    (s : Stack P B t D) {i j : Nat} (l : i<j) (old : T+H≤t i) :
    (∀ u, u≤H → cell (t j-u) (t j-t i : Nat)=center (t j-u)) ∧
    (∀ u, u<D i-t i → cell (t j+u) (t j-t i : Nat)=center (t j+u)) ∧
    cell (t j+(D i-t i)) (t j-t i : Nat)≠center (t j+(D i-t i)) := by
  obtain ⟨x,m,g⟩ := s.2 i j l
  have z := (s.1 i).1
  have per (u : Nat) (a : T≤u) : center (u+(t j-t i))=center u := by
    obtain ⟨v,e⟩ := m
    rw [e,Nat.mul_comm P]
    exact periodic_mul ep v u a
  obtain ⟨b,c⟩ := echo (by omega) per g (by omega)
  refine ⟨fun u h => ?_,fun u h => ?_,?_⟩
  · have r := b (t i-u) (by omega) (by omega)
    rwa [show t i-u+(t j-t i)=t j-u by omega] at r
  · have r := b (t i+u) (by omega) (by omega)
    rwa [show t i+u+(t j-t i)=t j+u by omega] at r
  rwa [show D i+(t j-t i)=t j+(D i-t i) by omega] at c

end Ruliology.CellularAutomata.Rule30Orbit.Tower

namespace Ruliology.CellularAutomata.Rule30Orbit.Tower
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks
set_option maxHeartbeats 2000000

/-- Match through the specified depth from the moving right edge. -/
def Match (x y r : Nat) := ∀ i, i≤r → R i y=R i x

theorem exact_gap {x y d r : Nat} (l : x<y) (g : Gap (y-x) d) :
    Match x y r ↔ r<d := by
  obtain ⟨z,_,_,u,p,v⟩ := transfer (n:=0) (by omega : 0<y-x) (by simp)
  rw [Clocks.unique u g] at p v
  constructor
  · intro a
    by_cases h : r<d
    · exact h
    have e := v x
    rw [show x+(y-x)=y by omega,a d (by omega)] at e
    exact False.elim ((show ∀ a : Bool, a≠(!a) by decide) _ e)
  intro h i b
  have e := p i (by omega) x
  rwa [show x+(y-x)=y by omega] at e

/-- A *single* physical match of these depths already requires exact
divisibility by the minimal dyadic clock. -/
theorem clock {x y r : Nat} (l : x<y) :
    Match x y r ↔ 2^(leastExp r) ∣ y-x := by
  constructor
  · intro a
    obtain ⟨v,k,e⟩ := Balance.oddpart (y-x) (by omega)
    obtain ⟨d,_,_,g,u,_⟩ := transfer (n:=v) (Nat.two_pow_pos v) (Nat.dvd_refl _)
    have b : r<d := by
      by_cases h : r<d
      · exact h
      have f := Balance.toggle (Nat.two_pow_pos v) g k x
      rw [←e,show x+(y-x)=y by omega,a d (by omega)] at f
      exact False.elim ((show ∀ a : Bool, a≠(!a) by decide) _ f)
    rw [e]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 ((leastExp_spec _).le (u r b)))
      (Nat.dvd_mul_left _ _)
  rintro ⟨u,e⟩ i small
  have z := (per_mono_le small (leastExp_spec _).1).mul u x
  rw [Nat.mul_comm _ (2^_),←e, show x+(y-x)=y by omega] at z
  exact z

/-- Two *complete* singleton copies in the same terminal row
necessarily inherit the earlier defect, independent of any center
hypothesis or how the copies were located. -/
theorem inherited {x y q d : Nat} (a : x<y) (b : y<q)
    (w : Match x q (2*x)) (v : Match y q (2*y)) (g : Gap (q-x) d) :
    2*x<d ∧ d<2*y ∧ Gap (y-x) d ∧ Suffix x y d ∧
    (∀ k, 2*k+1 ∣ y-x → (2*k+2)*x<y) := by
  have low := (exact_gap (by omega : x<q) g).mp w
  obtain ⟨r,_,_,f,_⟩ := transfer (n:=0) (by omega : 0<q-y) (by simp)
  have hi := (exact_gap b f).mp v
  obtain ⟨c,_,z,t,_⟩ := transfer (n:=0) (by omega : 0<y-x) (by simp)
  have gc : Gap (q-x) c := by
    rw [show q-x=y-x+(q-y) by omega]
    exact (farther (by omega) f (by omega : c<r)).mpr t
  rw [Clocks.unique gc g] at z t
  refine ⟨low,by omega,t,copy a low t,?_⟩
  intro k dv
  have bound := odd_space (by omega) t dv
  have e := Nat.mul_lt_mul_of_pos_left low (show 0<2*k+1 by omega)
  rw [Nat.mul_left_comm (2*k+1) 2] at e
  rw [show 2*k+2=2*k+1+1 by omega,Nat.succ_mul]
  omega

/-- The entirety of *any* complete-copy chain in one row is sparse. -/
theorem scale {q n k : Nat} (x : Nat → Nat)
    (ordered : ∀ i, i<n → x i<x (i+1) ∧ 2*k+1 ∣ x (i+1)-x i)
    (hit : ∀ i, i≤n → x i<q ∧ Match (x i) q (2*x i)) :
    (2*k+2)^n*x 0 ≤ x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,z⟩ := ordered n (by omega)
    obtain ⟨b,w⟩ := hit n (by omega)
    obtain ⟨e,v⟩ := hit (n+1) (by omega)
    obtain ⟨d,_,_,g,_⟩ := transfer (n:=0) (by omega : 0<q-x n) (by simp)
    have u := (inherited a e w v g).2.2.2.2 k z
    have h := ih (fun _ t => ordered _ (by omega)) (fun _ t => hit _ (by omega))
    rw [Nat.pow_succ,Nat.mul_comm ((2*k+2)^n),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_lt u)

end Ruliology.CellularAutomata.Rule30Orbit.Tower

namespace Ruliology.CellularAutomata.Rule30Orbit.Boundary
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Tower
open EastCode Stock Tight
set_option maxHeartbeats 2000000

/-- If a complete suffix reaches too far in, a nonconstant
periodic tail encounters a white run and its black terminator. -/
theorem inward {T h x q : Nat} (p : 0<h)
    (ep : ∀ t, T≤t → center (t+h)=center t)
    (l : x<q) (w : Match x q (2*x)) : 3*x+1<q+(T+h) := by
  obtain ⟨d,_,_,g,_⟩ := transfer (n:=0) (by omega : 0<q-x) (by simp)
  have b := (exact_gap l g).mp w
  by_cases a : 3*x+1<q+(T+h)
  · exact a
  obtain ⟨_,_,c,z⟩ := Projection.dyadic (by omega) g (by omega)
  have u := ep (d-h) (by omega)
  rw [Nat.sub_add_cancel (by omega : h≤d),z,c _ (by omega) (by omega)] at u
  contradiction

private theorem high {q n : Nat} (l : 0<n) (a : Band q n n) :
    4*n≤q+2 ∧ R (q-(4*n-2)) q=true := by
  have c := a (4*n-2) (by omega) (by omega)
  rw [show alt (4*n-2)=true from decide_eq_true (by omega)] at c
  have b : 4*n-2≤q := by
    by_cases b : 4*n-2≤q
    · exact b
    change cell q ((4*n-2 : Nat) : Int)=true at c
    rw [cell_eq_false_of_gt q _ (by omega)] at c
    contradiction
  refine ⟨by omega,?_⟩
  unfold R
  rw [show (q:Int)-↑(q-(4*n-2):Nat)=↑(4*n-2:Nat) by omega]
  exact c

/-- The geometry is unconditional. The leftmost black pair of a
complete earlier row cannot straddle a shortest alternating test. -/
theorem either_side {x q n : Nat} (_l : x<q) (w : Match x q (2*x)) (pos : 0<x)
    (b : 0<n) (s : Ladder q (4*n-1) n) :
    4*n+2*x≤q ∨ q<2*x+n := by
  have a := exact_shape.mp s
  have h := (high b a).1
  by_cases e : 4*n+2*x≤q
  · exact .inl e
  have z : q-2*x<n := by
    by_cases u : q-2*x<n
    · exact u
    have v : 2*x≤q := by omega
    have r : R (2*x) x=true := by
      unfold R
      rw [show (x:Int)-↑(2*x:Nat)= -(x:Int) by omega]
      exact cell_left_edge x
    have c := a (q-2*x) (by omega) (by omega)
    have black : actual q (q-2*x)=true := by
      have m := (w (2*x) (by omega)).trans r
      unfold R at m
      rw [show (q:Int)-↑(2*x:Nat)=↑(q-2*x:Nat) by omega] at m
      exact m
    rw [black] at c
    have par : (q-2*x)%2=0 := of_decide_eq_true c.symm
    have r' : R (2*x-1) x=true := by
      have m := R_half (by omega : 1≤2*x-1)
      rwa [show (2*x-1+1)/2=x by omega] at m
    have f := a (q-2*x+1) (by omega) (by omega)
    have black' : actual q (q-2*x+1)=true := by
      have m := (w (2*x-1) (by omega)).trans r'
      unfold R at m
      rw [show (q:Int)-↑(2*x-1:Nat)=↑(q-2*x+1:Nat) by omega] at m
      exact m
    rw [black',show alt (q-2*x+1)=false from decide_eq_false (by omega)] at f
    contradiction
  exact .inr (by omega)
end Ruliology.CellularAutomata.Rule30Orbit.Boundary

namespace Ruliology.CellularAutomata.Rule30Orbit.Boundary
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Tower
open EastCode Stock Tight
set_option maxHeartbeats 2000000

/-- A checkerboard stays put inside the shrinking light cone. -/
theorem persist {q n : Nat} (a : Band q n n) (s j : Nat)
    (l : n+s≤j) (u : j+s<4*n) : actual (q+s) j=alt j := by
  induction s generalizing j with
  | zero => exact a _ (by omega) (by omega)
  | succ s ih =>
    have h : j=j-1+1 := by omega
    rw [h,←Nat.add_assoc q s,actual_law,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega),
      show j-1+2=j-1+1+1 by omega,next,next,next]
    exact (by decide : ∀ c : Bool, rule c (!c) (!(!c))=(!c)) _

/-- If a shortest band starts at n, a reset of depth at least q−n
cannot be fewer than n ticks ahead, even for only a partial copy. -/
theorem no_reset {q n : Nat} (b : 0<n) (s : Ladder q (4*n-1) n)
    {v : Nat} (pos : 0<v) (small : v<n) : ¬ Per (q-n) (q+v) := by
  intro z
  have a := exact_shape.mp s
  have k := (high b a).1
  let j := n+v+(n+v)%2
  have l : n+v≤j := by unfold j;omega
  have u : j+v<4*n := by unfold j;omega
  have fit : j<q+v := by unfold j;omega
  have c := persist a v j l u
  rw [show alt j=true from decide_eq_true (by unfold j;omega)] at c
  have y := per_mono_le (by omega : q+v-j≤q-n) z 0
  rw [Nat.zero_add,R_init (by omega)] at y
  unfold R at y
  rw [show (↑(q+v:Nat):Int)-↑(q+v-j:Nat)=↑j by omega] at y
  change cell (q+v) (↑j)=true at c
  rw [c] at y
  contradiction

/-- Unconditional separation. Every positive-age complete suffix
copy is beyond a shortest ladder. The first exterior black before
the copy is no closer than the ladder's last black. -/
theorem excluded {q x n d : Nat}
    (l : x<q) (w : Match x q (2*x)) (pos : 0<x) (g : Gap (q-x) d)
    (b : 0<n) (s : Ladder q (4*n-1) n) :
    4*n+2*x≤q ∧ 4*n+d≤q+2 := by
  have k := either_side l w pos b s
  have h := (exact_gap l g).mp w
  obtain ⟨e,_,u,t,p,_⟩ := transfer (n:=0) (by omega : 0<q-x) (by simp)
  rw [Clocks.unique t g] at p u
  have big : 4*n+2*x≤q := by
    rcases k with k|k
    · exact k
    have z := (p (q-n) (by omega)).mul 2
    rw [show 2*(q-x)=q+(q-2*x) by omega] at z
    exact False.elim (no_reset b s (by omega) (by omega) z)
  have hi := (high b (exact_shape.mp s)).2
  have v := copy l h g
  by_cases c : 4*n+d≤q+2
  · exact ⟨big,c⟩
  have e := v.2.1 (q-(4*n-2)) (by omega) (by omega)
  rw [e] at hi
  contradiction

end Ruliology.CellularAutomata.Rule30Orbit.Boundary

namespace Ruliology.CellularAutomata.Rule30Orbit.Boundary
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Tower
open EastCode Stock Tight
set_option maxHeartbeats 2000000

/-- At age two, the terminal black in the shortest height-one band
is the age-zero singleton itself. The zero-delay version of no_reset
also fails here. -/
theorem edge_necessary :
    Ladder 2 (4*1-1) 1 ∧ Match 0 2 0 ∧ 2<4*1+2*0 ∧ Per (2-1) (2+0) := by
  refine ⟨exact_shape.mpr ?_,?_,by decide,per_one 0⟩
  · intro j l u
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with e|e|e <;> subst j <;> decide
  intro i v
  rw [show i=0 by omega,R_zero,R_zero]

end Ruliology.CellularAutomata.Rule30Orbit.Boundary

namespace Ruliology.CellularAutomata.Rule30Orbit.GapsAround
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Tower
open EastCode Stock Tight Boundary
set_option maxHeartbeats 2000000

private theorem large {q n : Nat} (b : 0<n) (s : Ladder q (4*n-1) n) : 4*n≤q+2 := by
  have t := exact_shape.mp s (4*n-2) (by omega) (by omega)
  rw [show alt (4*n-2)=true from decide_eq_true (by omega)] at t
  change cell q ((4*n-2 : Nat) : Int)=true at t
  by_cases u : 4*n≤q+2
  · exact u
  rw [cell_eq_false_of_gt q _ (by omega)] at t
  contradiction

private theorem bounds {q j d : Nat} (l : j<q) (g : Gap q d)
    (a : actual q j=true) : d+j≤q := by
  by_cases z : d+j≤q
  · exact z
  have v := g.2.2 (q-j) (by omega) (by omega)
  unfold R at v
  rw [show (q:Int)-↑(q-j:Nat)=↑j by omega] at v
  change cell q (↑j)=true at a
  rw [a] at v
  contradiction

private theorem back {q n : Nat} (s : Ladder q (4*n-1) n) (v : Nat)
    (p : 0<v) (h : v≤n) : actual (q-v) (4*(n-v))=true := by
  induction v generalizing n q with
  | zero => omega
  | succ v ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases q with
      | zero => have := large (by omega) s; omega
      | succ q =>
        have y := retreat (by omega : n+1≤n+1) (exact_shape.mp s)
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
        by_cases z : v=0
        · rw [z,Nat.sub_zero,Nat.sub_zero,y _ (by omega) (by omega)]
          exact decide_eq_true (by omega)
        apply ih _ (by omega) (by omega)
        exact exact_shape.mpr (fun j l u => y j (by omega) (by omega))

/-- First black after the eastern edge on *earlier* rows. -/
theorem past {q n v d : Nat} (s : Ladder q (4*n-1) n)
    (p : 0<v) (l : v≤n) (g : Gap (q-v) d) : d+4*n≤q+3*v := by
  have w := large (by omega) s
  have u := bounds (by omega) g (back s v p l)
  omega

/-- First black after the eastern edge on *later* rows. Pick the
rightmost even site whose dependency cone fits the alternating band. -/
theorem future {q n v d : Nat} (s : Ladder q (4*n-1) n)
    (p : 0<v) (l : 2*v+2≤3*n) (g : Gap (q+v) d) :
    d+4*n+v%2≤q+2*v+2 := by
  have w := large (by omega) s
  let j := 4*n-2-v+v%2
  have a := persist (exact_shape.mp s) v j (by unfold j;omega) (by unfold j;omega)
  rw [show alt j=true from decide_eq_true (by unfold j;omega)] at a
  have u := bounds (by unfold j;omega) g a
  unfold j at u
  omega

/-- A lag chosen without knowing q's suffix copies can already exclude
a candidate shortest ladder via one short divisibility test. -/
theorem miss {q n v a : Nat} (s : Ladder q (4*n-1) n)
    (p : 0<v) (l : v≤n) (small : q+3*v≤4*n+a) : ¬ 2^a ∣ q-v := by
  intro z
  have h := large (by omega) s
  obtain ⟨d,r,_,g,_⟩ := transfer (by omega : 0<q-v) z
  have b := past s p l g
  omega

end Ruliology.CellularAutomata.Rule30Orbit.GapsAround
