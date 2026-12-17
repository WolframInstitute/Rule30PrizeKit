module

public import Ruliology.CellularAutomata.Rule30MaskedJen
public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry
public import Ruliology.CellularAutomata.Rule30Orbit.Annulus
public import Ruliology.CellularAutomata.Rule30Orbit.Landings
public import Ruliology.CellularAutomata.Rule30Orbit.Leading
public import Ruliology.CellularAutomata.Rule30Orbit.Rewind
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Retreat

Use three successive inverse steps, edge hits and weighted waiting times
to bound how fast a compatible history can retreat. Derive rate tests
and obstructions to bounded jumps.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.WestRetreat
open Rule30Jen
set_option maxHeartbeats 2000000

/-- Western depth d, with the center at depth zero. -/
def west (t d : Nat) := cell t (-(d:Int))

theorem law (t d : Nat) :
    west t (d+2) = xor (west (t+1) (d+1)) (west t (d+1) || west t d) := by
  unfold west
  rw [show -((d+2:Nat):Int) = -((d+1:Nat):Int)-1 by omega, cell_left,
    show -((d+1:Nat):Int)+1= -(d:Int) by omega]

/-- Input v n d has backward time index n and western depth d ≥ A.
Agreement on W sites forces the previous bit one site past the last. -/
def Cover (v : Nat → Nat → Bool) (A W : Nat) :=
  ∀ n d, A ≤ d →
   (∃ i, i<W ∧ v n (d+i)=true) ∧
   ∀ u : Nat → Bool, (∀ i, i<W → u (i+2) = xor (v n (d+i)) (u (i+1) || u i)) →
      u (W+1)=v (n+1) (d+W)

/-- Every backward step shifts the near end of the patch W sites west,
whereas the far end moves west by one site. -/
theorem back {v : Nat → Nat → Bool} {A W t L : Nat}
    (pos : 0<A) (cover : Cover v A W)
    (orig : ∀ d, A≤d → d≤L → west t d = v 0 d)
    {n : Nat} (age : n≤t) :
    ∀ d, A+n*W≤d → d≤L+n → west (t-n) d = v n d := by
  induction n with
  | zero => simpa using orig
  | succ n ih =>
    intro d lo hi
    rw [Nat.succ_mul] at lo
    let p := d-W
    have lp : A+n*W≤p := by unfold p;omega
    have base : 0<p := by omega
    let s := t-(n+1)
    let u := fun j => west s (p-1+j)
    have fg (i : Nat) (r : i<W) :
        u (i+2) = xor (v n (p+i)) (u (i+1) || u i) := by
      unfold u
      rw [show p-1+(i+2)=p-1+i+2 by omega, law, show p-1+i+1=p+i by omega,
        show s+1=t-n by unfold s;omega,ih (by omega) _ (by omega) (by unfold p;omega)]
      rw [show p-1+(i+1)=p+i by omega]
    have e := (cover n p (by omega)).2 u fg
    unfold u s at e
    rwa [show p-1+(W+1)=d by unfold p;omega,show p+W=d by unfold p;omega] at e

/-- Either erosion exhausts the patch or it contradicts the moving edge.
The age in this statement belongs to the actual singleton. -/
theorem escape {v : Nat → Nat → Bool} {A W t L : Nat}
    (pos : 0<A) (cover : Cover v A W)
    (orig : ∀ d, A≤d → d≤L → west t d = v 0 d)
    {n : Nat} (age : n≤t) (room : A+n*W+W ≤ L+n+1) :
    L+2*n < t+W := by
  apply Classical.byContradiction
  intro fail
  let d := L+n+1-W
  obtain ⟨i,l,h⟩ := (cover n d (by unfold d;omega)).1
  have a := back pos cover orig age (d+i) (by unfold d;omega) (by unfold d;omega)
  unfold west at a
  rw [cell_eq_false_of_lt _ _ (by unfold d;omega),h] at a
  contradiction

/-- Reconstruct a template sideways from two temporal traces. -/
def profile (c a : Int → Bool) : Nat → Int → Bool
  | 0, i => c i
  | 1, i => a i
  | d+2, i => xor (profile c a (d+1) (i+1)) (profile c a (d+1) i || profile c a d i)

def Trace (c a : Int → Bool) (t L : Nat) :=
  ∀ i : Nat, i<L → west (t+i) 0 = c i ∧ west (t+i) 1 = a i

theorem triangle {c a : Int → Bool} {t L : Nat} (reads : Trace c a t L)
    (d i : Nat) (start : i<L) (endp : i+d≤L) :
    west (t+i) d = profile c a d i := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    match d with
    | 0 => exact (reads i start).1
    | 1 => exact (reads i start).2
    | d+2 =>
      rw [law,show t+i+1=t+(i+1) by omega,ih _ (by omega) _ (by omega) (by omega),
        ih _ (by omega) _ start (by omega), ih _ (by omega) _ start (by omega),
        profile,Int.natCast_add,Int.natCast_one]

theorem avoid {c a : Int → Bool} {A W t L : Nat} (pos : 0<A)
    (cover : Cover (fun n d => profile c a d (-(n:Int))) A W)
    (reads : Trace c a t L)
    {n : Nat} (age : n≤t) (room : A+n*W+W ≤ L+n+1) :
    L+2*n < t+W := by
  by_cases l : 0<L
  · apply escape pos cover _ age room
    intro d _ u
    simpa using triangle reads d 0 l (by omega)
  · exact False.elim ((show 0<L by
      by_cases p : W=0
      · obtain ⟨_,r,_⟩ := (cover 0 A (by omega)).1;omega
      have := Nat.mul_le_mul_left n (show 1≤W by omega)
      rw [Nat.mul_one] at this
      omega) |> l)

end Ruliology.CellularAutomata.Rule30Orbit.WestRetreat

namespace Ruliology.CellularAutomata.Rule30Orbit.TwoRetreat
open Rule30Jen WestRetreat
set_option maxHeartbeats 2000000

def stripe (b : Bool) (d : Nat) := if d%2=0 then b else !b

private theorem toggle (b : Bool) (d : Nat) :
    stripe b (d+1) = !stripe b d := by
  unfold stripe; split <;> split <;> simp_all <;> omega

private theorem resolve (b u v w x y z : Bool)
    (a : w = xor b (v || u)) (c : x = xor (!b) (w || v))
    (e : y = xor b (x || w)) (f : z = xor (!b) (y || x)) : z=b := by
  subst w x y z
  cases b <;> cases u <;> cases v <;> decide

theorem stripes (A : Nat) (b : Bool) :
    Cover (fun _ d => stripe b d) A 4 := by
  intro _ d _
  constructor
  · cases h : stripe b d
    · exact ⟨1,by decide,by change stripe b (d+1)=true; rw [toggle,h];rfl⟩
    · exact ⟨0,by decide,h⟩
  intro u recu
  have r (j : Nat) (hj : j<4) := recu j hj
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  have r3 := r 3 (by decide)
  simp only [show d+2=d+1+1 by omega,show d+3=d+1+1+1 by omega,
    show d+4=d+1+1+1+1 by omega,toggle,Bool.not_not] at r1 r2 r3 ⊢
  exact resolve _ _ _ _ _ _ _ (r 0 (by decide)) r1 r2 r3

private theorem double (t : Nat) (h : 0<t) : west t (t-1)=true := by
  cases t with
  | zero => omega
  | succ t =>
    show cell (t+1) (-(t:Int))=true
    rw [cell,cell_eq_false_of_lt _ _ (by omega),cell_left_edge]
    rfl

/-- A stripe beginning at any positive western depth A cannot reach both
leftmost sites when transported backward. -/
theorem edge {t L A : Nat} {b : Bool} (pos : 0<A)
    (pat : ∀ d, A≤d → d≤L → west t d = stripe b d)
    {n : Nat} (age : A+5*n < t) : L+2*n < t := by
  apply Classical.byContradiction;intro no
  have g := back pos (stripes A b) pat (n:=n) (by omega)
  have h := g (t-n) (by omega) (by omega)
  have j := g (t-n-1) (by omega) (by omega)
  change west (t-n) (t-n-1) = stripe b (t-n-1) at j
  change west (t-n) (t-n) = stripe b (t-n) at h
  rw [double _ (by omega)] at j
  rw [show west (t-n) (t-n) =true from cell_left_edge _] at h
  have k := toggle b (t-n-1)
  rw [show t-n-1+1=t-n by omega,←h,←j] at k
  contradiction

/-- Under an alternating center, when the center is black the west bit
is also black. -/
theorem west_black {x : Nat} (p : west x 0=true) (q : west (x+1) 0=false) :
    west x 1=true := by
  change cell x 0=true at p
  change cell (x+1) 0=false at q
  change cell x (0-1) = true
  rw [cell,p] at q
  cases h : cell x (0-1) <;> rw [h] at q <;> first | rfl | contradiction

def Alternating (t L : Nat) :=
  ∀ i, i<L → west (t+i+1) 0 = !west (t+i) 0

def Repeats (t L : Nat) :=
  ∀ i, i+2<L → west (t+i+2) 1 = west (t+i) 1

private theorem local_base (c a p q : Bool)
    (u : c=true → a=true) (v : c=false → p=true)
    (s : q = xor p (a || c)) :
    xor a (p || !c)=q := by
  subst q
  cases c <;> cases a <;> cases p <;> simp_all

theorem constant_two {t L : Nat} (h : Alternating t L) (p : Repeats t L)
    (i : Nat) (r : i+2<L) : west (t+i+1) 2=west (t+i) 2 := by
  have c := h i (by omega)
  have b := h (i+1) (by omega)
  rw [show t+(i+1)=t+i+1 by omega,c,Bool.not_not] at b
  have e := p i r
  rw [law,show t+i+1+1=t+i+2 by omega,e,c]
  apply local_base
  · intro u;apply west_black u;rw [c,u];rfl
  · intro u;apply west_black (by rw [c,u];rfl);rw [b,u]
  · exact law _ _

theorem match_stripe {t L : Nat} (h : Alternating t L) (p : Repeats t L)
    (d i : Nat) (lo : 2≤d) (hi : i+d≤L) :
    west (t+i) d = stripe (west t 2) d := by
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    by_cases fixed : d=2
    · subst d
      change west (t+i) 2 = west t 2
      induction i with
      | zero => rfl
      | succ i j =>
        rw [show t+(i+1)=t+i+1 by omega,constant_two h p i (by omega),j (by omega)]
    have prev := ih (d-1) (by omega) i (by omega) (by omega)
    have next := ih (d-1) (by omega) (i+1) (by omega) (by omega)
    rw [show t+(i+1)=t+i+1 by omega] at next
    have u : (west (t+i) (d-1) || west (t+i) (d-2)) = true := by
      by_cases first : d=3
      · subst d
        rw [show 3-1=2 by decide,show 3-2=1 by decide,law]
        have a := h i (by omega)
        cases w : west (t+i) 1
        · have e : west (t+i) 0=false := by
            cases z : west (t+i) 0
            · rfl
            · have := west_black z (by rw [a,z];rfl);rw [w] at this;contradiction
          have x := h (i+1) (by omega)
          rw [show t+(i+1)=t+i+1 by omega,a,Bool.not_not,e] at x
          rw [west_black (by rw [a,e];rfl) x,e];rfl
        · simp
      have k := ih (d-2) (by omega) i (by omega) (by omega)
      rw [prev,k,show d-1=d-2+1 by omega,toggle]
      cases stripe (west t 2) (d-2) <;> rfl
    have g := law (t+i) (d-2)
    rw [show d-2+2=d by omega,show d-2+1=d-1 by omega,u,next] at g
    rw [g,show d=d-1+1 by omega]
    simp only [toggle,show d-1+1-1=d-1 by omega]
    cases stripe (west t 2) (d-1) <;> rfl

/-- L consecutive observations of a possibly constant west head with
period two under an alternating center. -/
theorem rate {t L : Nat} (h : Alternating t L) (p : Repeats t L) :
    5*L≤3*t+9 := by
  have m := fun d (l : 2≤d) (r : d≤L) => match_stripe h p d 0 l (by omega)
  by_cases t0 : t≤2
  · apply Classical.byContradiction;intro z
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with a|a|a
    · subst t;exact (by decide : west 1 0 ≠ !west 0 0) (h 0 (by omega))
    · subst t;exact (by decide : west 4 0 ≠ !west 3 0) (h 2 (by omega))
    · subst t;exact (by decide : west 4 0 ≠ !west 3 0) (h 1 (by omega))
  have := edge (by decide : 0<2) m (n:=(t-3)/5) (by omega)
  omega

end Ruliology.CellularAutomata.Rule30Orbit.TwoRetreat

namespace Ruliology.CellularAutomata.Rule30Orbit.TwoImpact
open Rule30Jen WestRetreat TwoRetreat
set_option maxHeartbeats 600000

private theorem impact {u : Nat} (p : cell (u+2) 0=cell u 0)
    (q : cell (u+2+1) 0=cell (u+1) 0)
    (b : cell (u+2) (-1) ≠ cell u (-1)) :
    cell u 0=false ∧ cell (u+2) 1 ≠ cell u 1 := by
  change rule (cell (u+2) (-1)) (cell (u+2) 0) (cell (u+2) 1) =
    rule (cell u (-1)) (cell u 0) (cell u 1) at q
  rw [p] at q
  generalize cell (u+2) (-1)=x, cell u (-1)=y, cell u 0=z,
    cell (u+2) 1=v, cell u 1=w at *
  cases x <;> cases y <;> cases z <;> cases v <;> cases w <;> simp_all [rule]

/-- Every sufficiently long alternating block forces a two-sided
cancellation strictly before delay 3t/5 on the singleton. -/
theorem deadline {t L : Nat} (h : Alternating t L) (long : 3*t+9 < 5*L) :
    ∃ i, i+2<L ∧ 5*i < 3*t ∧ cell (t+i) 0=false ∧
      cell (t+i+2) (-1) ≠ cell (t+i) (-1) ∧ cell (t+i+2) 1 ≠ cell (t+i) 1 := by
  let N := (3*t+9)/5+1
  have part : Alternating t N := fun i hi => h i (by unfold N at *;omega)
  have a : ∃ i, i+2<N ∧ west (t+i+2) 1 ≠ west (t+i) 1 := by
    apply Classical.byContradiction;intro neg
    have rep : Repeats t N := fun i r =>
      Classical.byContradiction (fun b => neg ⟨i,r,b⟩)
    have := rate part rep
    unfold N at *;omega
  obtain ⟨i,r,b⟩ := a
  have p := part i (by omega)
  have q := part (i+1) (by omega)
  have s := part (i+2) (by omega)
  rw [show t+(i+1)=t+i+1 by omega,p,Bool.not_not] at q
  rw [show t+(i+2)=t+i+1+1 by omega,q,←p] at s
  have e := impact (u:=t+i) q s b
  exact ⟨i,by unfold N at *;omega,by unfold N at *;omega,e.1,b,e.2⟩
end Ruliology.CellularAutomata.Rule30Orbit.TwoImpact

namespace Ruliology.CellularAutomata.Rule30Orbit.Leap
open Rule30Jen Rule30Prize Stock EastCode Placement WestTree Coupling Grow Annulus
set_option maxHeartbeats 4000000
set_option maxRecDepth 3400

private abbrev Duo := Bool × Bool
private abbrev Register := Duo × Duo × Duo

private def undo (b : Bool) (p : Duo) : Duo := (rule b p.1 p.2,p.1)
private def shift (b : Bool) (s : Register) : Register :=
  let r := undo b s.1
  let q := undo r.1 s.2.1
  (r,q,undo q.1 s.2.2)

private def bits (x p : Nat) : Duo := (actual x p,actual x (p+1))
private def state (x p : Nat) : Register :=
  (bits (x+2) (p+2), bits (x+1) (p+1), bits x p)

private theorem recover (x p : Nat) :
    bits x p = undo (actual (x+1) (p+1)) (bits x (p+1)) := by
  unfold bits undo
  rw [actual_law]
  exact congrArg (fun z => (z,actual x (p+1)))
    ((by decide : ∀ a b c, a=rule (rule a b c) b c) _ _ _)

private theorem step (x p : Nat) :
    state x p = shift (actual (x+3) (p+3)) (state x (p+1)) := by
  unfold state shift
  dsimp only
  rw [←recover,show (bits (x+2) (p+2)).1=actual (x+2) (p+2) by rfl,
    ←recover,show (bits (x+1) (p+1)).1=actual (x+1) (p+1) by rfl,←recover]

def Ten (x p : Nat) :=
  actual x (p+3)=false ∧ actual x (p+4)=true ∧ actual x (p+5)=false ∧
  actual x (p+6)=true ∧ actual x (p+7)=true ∧ actual x (p+8)=false ∧
  actual x (p+9)=false ∧ actual x (p+10)=true ∧ actual x (p+11)=true ∧
  actual x (p+12)=false

private def tenfold (s : Register) :=
  shift false (shift true (shift false (shift true (shift true (shift false
  (shift false (shift true (shift true (shift false s)))))))))

private theorem invariant (s : Register) :
    (tenfold s).1.1=true ∧ (tenfold s).2.1.2=true ∧ (tenfold s).2.2.1=true := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := s
  revert a b c d e f
  decide

/-- Three simultaneous black anchors for every occurrence of the ten observed bits. -/
theorem anchors {x p : Nat} (h : Ten (x+3) p) :
    actual (x+2) (p+2)=true ∧ actual (x+1) (p+2)=true ∧ actual x p=true := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := h
  have eq : state x p = tenfold (state x (p+10)) := by
    rw [step x p,a,step x (p+1),b,step x (p+2),c,step x (p+3),d,
        step x (p+4),e,step x (p+5),f,step x (p+6),g,step x (p+7),i,
        step x (p+8),j,step x (p+9),k]
    rfl
  have r := invariant (state x (p+10))
  rw [←eq] at r
  exact r

private theorem marker {x p : Nat} (u : Ten x p) : Mark x (p+2) 0 :=
  ⟨u.1,fun i h => by rw [show i=0 by omega];exact u.2.1,u.2.2.1⟩

private theorem copy {x y p w : Nat} (u : Ten x p) (l : p+12≤w) (e : Rim x y 1 w) :
    Ten y p := by
  unfold Ten
  rw [←e (p+3) (by omega) (by omega),←e (p+4) (by omega) (by omega),
      ←e (p+5) (by omega) (by omega),←e (p+6) (by omega) (by omega),
      ←e (p+7) (by omega) (by omega),←e (p+8) (by omega) (by omega),
      ←e (p+9) (by omega) (by omega),←e (p+10) (by omega) (by omega),
      ←e (p+11) (by omega) (by omega),←e (p+12) (by omega) (by omega)]
  exact u

private theorem rewind {x y p : Nat} (a : Read (x+1) (y+1) p)
    (b : actual x p=true) (c : actual y p=true) :
    center x=center y ∧ Read x y p := by
  have q := Canonical.backward actual_law actual_law (by omega : 0<x+1)
    (by omega : 0<y+1) a b c
  exact ⟨q 0 (by omega), fun i h => q (i+1) (by omega)⟩

theorem triple {x y p w : Nat} (u : Ten (x+3) p) (l : p+12≤w)
    (e : Rim (x+3) (y+3) 1 w) :
    Read (x+2) (y+2) (p+2) ∧ center (x+1)=center (y+1) ∧ center x=center y ∧
    Read x y p := by
  have v := copy u l e
  have z := Annulus.zero.mp (Annulus.back (by omega) (marker u) (by omega) e)
  obtain ⟨f,g⟩ := rewind z (anchors u).2.1 (anchors v).2.1
  exact ⟨z,f,rewind (fun i h => g i (by omega)) (anchors u).2.2 (anchors v).2.2⟩

/-- The old marker may be mixed freely with triple steps. -/
inductive Tower : Nat → Nat → Nat → Prop
  | stop (x w : Nat) : Tower x w 0
  | single {x w n p m : Nat} : Mark (x+1) p m → p+3*m+3≤w →
      Tower x p n → Tower (x+1) w (n+1)
  | leap {x w n p : Nat} : Ten (x+3) p → p+12≤w →
      Tower x p n → Tower (x+3) w (n+3)

theorem of_ladder {x w n : Nat} (h : Ladder x w n) : Tower x w n := by
  induction n generalizing x w with
  | zero => exact .stop _ _
  | succ n ih =>
    obtain ⟨q,i,m,r,d,g⟩ := h
    cases x with
    | zero => omega
    | succ x => exact .single d r (ih g)

theorem cost {x w n : Nat} (h : Tower x w n) : n≤x ∧ 3*n≤w := by
  induction h <;> omega

private theorem append {x y n : Nat} (a : n≤x) (b : n≤y)
    (u : Word (x-n) (y-n) n) (c : center x=center y) :
    Word (x+1-(n+1)) (y+1-(n+1)) (n+1) := by
  intro i j
  by_cases t : i=n
  · rw [show x+1-(n+1)+i=x by omega,show y+1-(n+1)+i=y by omega]
    exact c
  rw [show x+1-(n+1)=x-n by omega,show y+1-(n+1)=y-n by omega]
  exact u i (by omega)

theorem history {x y w n : Nat} (u : Tower x w n) (l : n≤y) (s : Read x y w) :
    Word (x-n) (y-n) n := by
  induction u generalizing y with
  | stop => exact fun i h => by omega
  | @single x w n p m a b c ih =>
    cases y with
    | zero => omega
    | succ y =>
      have g := (Stock.back a b s).2
      exact append (cost c).1 (by omega) (ih (by omega) (fun i h => g _ h)) (g 0 (by omega))
  | @leap x w n p a b c ih =>
    obtain ⟨v,rfl⟩ : ∃ v, y=v+3 := ⟨y-3,by omega⟩
    have g := (Stock.back (marker a) (by omega) s).2
    obtain ⟨_,f,z,r⟩ := triple a b (y:=v) (fun i h d => Annulus.zero.mpr s _ (by omega) d)
    have w₀ := (cost c).1
    have d := ih (by omega) r
    have d₁ := append w₀ (by omega) d z
    have d₂ := append (by omega : n+1≤x+1) (by omega) d₁ f
    exact append (by omega : n+2≤x+2) (by omega) d₂ (show center (x+2)=center (v+2) from g 0 (by omega))

/-- Stop one tick early when the two observations omit the first bit. -/
theorem dispute {x y w n : Nat} (u : Tower x w (n+1)) (b : 0<n)
    (l : n+1≤y) (e : Rim x y 1 w) (v : actual x 1≠actual y 1) :
    Word (x-(n+1)) (y-(n+1)) n ∧ center (x-1)≠center (y-1) := by
  have atOne {r s : Nat} (m : actual (r+1) 1≠actual (s+1) 1)
      (q : Read r s 2) : center r≠center s := by
    intro h
    apply m
    rw [actual_law,actual_law,q 0 (by omega),q 1 (by omega),show actual r 0=actual s 0 from h]
  cases u with
  | @single x _ _ p m a f g =>
    obtain ⟨y,rfl⟩ : ∃ z, y=z+1 := ⟨y-1,by omega⟩
    have := (cost g).2
    have q := Annulus.zero.mp (Annulus.back (by omega) a f e)
    exact ⟨by simpa using history g (y:=y) (by omega) q,
      atOne v (fun i h => q i (by omega))⟩
  | @leap x _ i p a f g =>
    obtain ⟨y,rfl⟩ : ∃ z, y=z+3 := ⟨y-3,by omega⟩
    obtain ⟨q,r,s,t⟩ := triple a f e
    have d := history g (by omega) t
    have d₁ := append (cost g).1 (by omega) d s
    have d₂ := append (by have := (cost g).1;omega : i+1≤x+1) (by omega) d₁ r
    exact ⟨by simpa using d₂,atOne v (fun j h => q j (by omega))⟩

theorem limit {x y w n T h : Nat} (p : 0<h) (q : Regular h T)
    (u : Tower x w (n+1)) (b : 0<n) (l : n+1≤y)
    (e : Rim x y 1 w) (v : actual x 1≠actual y 1) : 2+n≤T+h := by
  obtain ⟨a,c⟩ := dispute u b l e v
  have z := (cost u).1
  let f := fun i : Nat => if i=0 then x-(n+1) else y-(n+1)
  apply Grow.bound (f:=f) p q (by decide : 2≤2)
  · intro i hi j hj
    by_cases i₀ : i=0
    · subst i;rfl
    simp only [f,ite_eq_right i₀,ite_true]
    exact (a j hj).symm
  intro i j hi hj x₀
  rw [show i=0 by omega,show j=1 by omega] at x₀
  have r : center (x-(n+1)+n)=center (y-(n+1)+n) := x₀ n
  rw [show x-(n+1)+n=x-1 by omega,show y-(n+1)+n=y-1 by omega] at r
  exact c r

theorem solution (g : ∀ n, 0<n → ∃ x y w, Tower x w (n+1) ∧ n+1≤y ∧
      Rim x y 1 w ∧ actual x 1≠actual y 1) : Problem1 := by
  rintro ⟨T,h,p,q⟩
  obtain ⟨_,_,_,u,l,e,v⟩ := g (T+h) (by omega)
  have := limit p q u (by omega) l e v
  omega
end Ruliology.CellularAutomata.Rule30Orbit.Leap

namespace Ruliology.CellularAutomata.Rule30Orbit.EdgeHits
open Rule30Jen Rule30Prize Rule30Diagonals Rule30RightPeriods Clocks Stock EastCode Annulus
set_option maxHeartbeats 3600000

/-- At age x the two visits, p ticks apart, differ on site +1.
They agree through a width within B cells of the *later* right edge.
We use the ladder-free relaxation, so k may change between hits. -/
def Hit (p B x : Nat) := ∃ w, x+p≤w+B ∧ Rim x (x+p) 1 w ∧
  actual x 1 ≠ actual (x+p) 1

theorem of_pair {p B x k w : Nat} (a : Crossing.Pair k w x (x+p))
    (b : x+p≤w+B) : Hit p B x := ⟨w,b,a.2⟩

private theorem stable {x s d i : Nat}
    (lo : x<d+i) (keep : ∀ j, j<d → Per j s) :
    actual x i=actual (x+s) (i+s) := by
  unfold actual
  by_cases a : i≤x
  · have v := keep (x-i) (by omega) x
    unfold R at v
    rw [show (↑(x+s:Nat):Int)-↑(x-i:Nat)=↑(i+s:Nat) by omega,
      show (↑x:Int)-↑(x-i:Nat)=↑i by omega] at v
    exact v.symm
  rw [cell_eq_false_of_gt x _ (by omega),cell_eq_false_of_gt (x+s) _ (by omega)]

/-- Once the shift's first turn reaches both observed strips, it occurs
at exactly the disputed bit of the earlier terminal row. -/
theorem exact_turn {x s p B d : Nat} (pos : 0<p) (ps : 0<s)
    (a : Hit p B x) (b : Hit p B (x+s)) (g : Gap s d) (deep : B≤d) (inside : B<x+p) :
    d+1=x+p := by
  obtain ⟨w,_,u,v⟩ := a
  obtain ⟨z,_,e,_⟩ := b
  obtain ⟨D,_,_,h,keep,flip⟩ := transfer (n:=0) ps (by simp)
  rw [Clocks.unique h g] at keep flip
  rcases Nat.lt_trichotomy (d+1) (x+p) with low|eq|high
  · let i := x+p-d
    have h₁ := u i (by unfold i;omega) (by unfold i;omega)
    have h₂ := e (i+s) (by unfold i;omega) (by unfold i;omega)
    have h₃ := stable (i:=i) (x:=x) (by unfold i;omega) keep
    have he := h₁.symm.trans (h₃.trans h₂)
    rw [show x+s+p=x+p+s by omega] at he
    have f := flip (x+p)
    unfold R at f
    rw [show (↑(x+p+s:Nat):Int)-↑d=↑(i+s:Nat) by unfold i;omega,
        show (↑(x+p:Nat):Int)-↑d=↑i by unfold i;omega] at f
    unfold actual at he
    rw [←he] at f
    exact False.elim ((by decide : ∀ a : Bool, a≠(!a)) _ f)
  · exact eq
  · have k := stable (x:=x) (i:=1) (by omega) keep
    have l := stable (x:=x+p) (i:=1) (by omega) keep
    have q := e (1+s) (by omega) (by omega)
    rw [show x+s+p=x+p+s by omega] at q
    exact False.elim (v (k.trans (q.trans l.symm)))

/-- The right-edge period preserving all diagonals shallower than B. -/
noncomputable def modulus (B : Nat) := 2^leastExp (B-1)

private theorem phase {x s B d : Nat} (same : x%modulus B=(x+s)%modulus B)
    (g : Gap s d) : B≤d := by
  by_cases a : d<B
  · have h := per_mono_le (by omega : d≤B-1) (leastExp_spec (B-1)).1
    have dvd : modulus B ∣ s := by
      apply Nat.dvd_of_mod_eq_zero
      have t := Nat.mod_add_div x (modulus B)
      have u := Nat.mod_add_div (x+s) (modulus B)
      rw [same] at t
      have r : s+modulus B*(x/modulus B)=modulus B*((x+s)/modulus B) := by omega
      rw [← Nat.add_mul_mod_self_left s (modulus B) (x/modulus B),r,Nat.mul_mod_right]
    obtain ⟨m,z⟩ := dvd
    have b := g.2.1
    rw [z,modulus,h.at_mul m,R_init g.1] at b
    contradiction
  omega

private theorem power {d s : Nat} (p : 0<s) (g : Gap s d) :
    ∃ a, s=(2*a+1)*2^leastExp (d-1) ∧ leastExp d=leastExp (d-1)+1 := by
  obtain ⟨v,k,z⟩ := Balance.oddpart s p
  obtain ⟨j,_,_,gj,low,high⟩ := transfer (n:=0) (Nat.two_pow_pos v) (by simp)
  have jg : Gap s j := by
    refine ⟨gj.1,?_,?_⟩
    · have t := Balance.toggle (Nat.two_pow_pos v) gj k 0
      rwa [Nat.zero_add,←z,R_init gj.1] at t
    intro i l m
    have u := (low i m).mul (2*k+1) 0
    rwa [Nat.zero_add,←z,R_init l] at u
  rw [Clocks.unique jg g] at low high
  have dp := g.1
  have e := (leastExp_spec (d-1)).le (low _ (by omega))
  have f : v<leastExp d := by
    by_cases y : v<leastExp d
    · exact y
    have t := (leastExp_spec d).1.pow_mono (by omega : leastExp d≤v) 0
    rw [high] at t
    exact False.elim ((by decide : ∀ a : Bool, (!a)≠a) _ t)
  have u := leastExp_succ_cases (d-1)
  rw [Nat.sub_add_cancel dp] at u
  refine ⟨k,?_,by omega⟩
  rwa [show leastExp (d-1)=v by omega]

/-- An exact phase test. A second hit in one residue class forces
both the time-spacing valuation and a clock jump at the earlier endpoint. -/
theorem locking {x y p B : Nat} (pos : 0<p) (lo : x<y)
    (a : Hit p B x) (b : Hit p B y) (inside : B<x+p)
    (same : x%modulus B=y%modulus B) :
    Gap (y-x) (x+p-1) ∧ x+p-1<2*(y-x) ∧
    (∃ m, y-x=(2*m+1)*2^leastExp (x+p-2)) ∧
    leastExp (x+p-1)=leastExp (x+p-2)+1 := by
  obtain ⟨d,_,v,g,_⟩ := transfer (n:=0) (by omega : 0<y-x) (by simp)
  have q := exact_turn pos (by omega : 0<y-x) a
    (by rwa [show x+(y-x)=y by omega]) g (phase (x:=x)
    (by rwa [show x+(y-x)=y by omega]) g) inside
  rw [show d=x+p-1 by omega] at v g
  obtain ⟨m,e,u⟩ := power (by omega) g
  exact ⟨g,v,⟨m,e⟩,u⟩

private theorem separate {x y p B L : Nat} (pos : 0<p) (lo : x<y)
    (a : Hit p B x) (b : Hit p B y) (inside : B<x+p) (small : y-x<2^L)
    (same : x%modulus B=y%modulus B) :
    min L (leastExp (x+p-2)) < min L (leastExp (y+p-2)) := by
  obtain ⟨_,_,⟨m,z⟩,u⟩ := locking pos lo a b inside same
  have v := leastExp_mono (by omega : x+p-1≤y+p-2)
  have j : leastExp (x+p-2)<L := by
    by_cases w : L≤leastExp (x+p-2)
    · have f := Nat.pow_le_pow_right (by decide : 0<2) w
      have t := Nat.le_mul_of_pos_left (2^leastExp (x+p-2)) (by omega : 0<2*m+1)
      omega
    omega
  omega

/-- In *any* interval of span less than 2^L the number of distinct
starting ages is at most (L+1) times the edge modulus. -/
theorem capacity {p B A L N : Nat} (pos : 0<p) (x : Nat → Nat)
    (inc : ∀ i j, i<j → j<N → x i<x j)
    (hit : ∀ i, i<N → Hit p B (x i) ∧ B<x i+p ∧ A≤x i ∧ x i<A+2^L) :
    N≤modulus B*(L+1) := by
  let M := modulus B
  have pm : 0<M := Nat.two_pow_pos _
  let r := fun i => x i%M
  let c := fun i => min L (leastExp (x i+p-2))
  let code := fun i => r i+M*c i
  have bd (i : Nat) : r i<M := Nat.mod_lt _ pm
  have high (i : Nat) : code i<M*(L+1) := by
    have t := Nat.mul_le_mul_left M (show c i≤L by unfold c;omega)
    rw [Nat.mul_succ]
    unfold code
    have := bd i
    omega
  have sep (i j : Nat) (lt : i<j) (last : j<N) (eq : code i=code j) : False := by
    have mod (k : Nat) : code k%M=r k := by
      unfold code
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bd k)]
    have m : r i=r j := by rw [←mod,←mod j,eq]
    have l : c i=c j := by
      unfold code at eq
      rw [m] at eq
      exact Nat.eq_of_mul_eq_mul_left pm (Nat.add_left_cancel eq)
    obtain ⟨a,d,e,_⟩ := hit i (by omega)
    obtain ⟨b,_,_,f⟩ := hit j last
    exact (Nat.ne_of_lt (separate pos (inc _ _ lt last) a b d (L:=L) (by omega) m)) l
  apply Rule30LeftUnbounded.pigeonhole _ _ code (fun i _ => high i)
  intro i j l u eq
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact False.elim (sep i j a u eq)
  · exact a
  exact False.elim (sep j i a l eq.symm)
end Ruliology.CellularAutomata.Rule30Orbit.EdgeHits

namespace Ruliology.CellularAutomata.Rule30Orbit.Waiting
open Rule30Jen Rule30Prize Stock EastCode Leading
set_option maxHeartbeats 3500000

def track (t : Nat) := (cell t 0,cell t 1)

theorem past {x y j : Nat} (u : Hit x y j) (i : Nat) (h : i<j) :
    track (x+i) = track (y+i) := by
  induction i generalizing x y j with
  | zero =>
    exact Prod.ext (u.1.1 0 (by omega)) (u.2 0 (by omega))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.add_comm i 1,←Nat.add_assoc x 1 i,←Nat.add_assoc y 1 i]
      exact ih (advance u) (by omega)

def Echo (t R b d : Nat) :=
  d≤t ∧ t+R<b ∧ center b≠center (b-d) ∧
  ∀ k, t≤k → k<b → track k=track (k-d)

theorem record {t R x y j : Nat} (g : x<y) (u : Hit x y j)
    (a : y≤t) (l : t+R<y+j) : Echo t R (y+j) (y-x) := by
  refine ⟨by omega, l, ?_,?_⟩
  · rw [show y+j-(y-x)=x+j by omega]
    exact Ne.symm (output u).2
  intro k h q
  have b := (past u (k-y) (by omega)).symm
  rwa [show y+(k-y)=k by omega,show x+(k-y)=k-(y-x) by omega] at b

theorem same_lag {t R b c d : Nat} (u : Echo t R b d) (v : Echo t R c d) : b=c := by
  rcases Nat.lt_trichotomy b c with lt|eq|gt
  · exact False.elim (u.2.2.1 (congrArg Prod.fst (v.2.2.2 b (by have := u.2.1;omega) lt)))
  · exact eq
  exact False.elim (v.2.2.1 (congrArg Prod.fst (u.2.2.2 c (by have := v.2.1;omega) gt)))

theorem overlap {t Q b c d e : Nat} (u : Echo t (Factor.fac Q) b d)
    (v : Echo t (Factor.fac Q) c e) (lt : d<e) (small : e≤d+Q) :
    track (t+Factor.fac Q) = track t := by
  let p := e-d
  have step (i : Nat) (h : i+p≤Factor.fac Q) : track (t+(i+p))=track (t+i) := by
    have a := v.2.2.2 (t+(i+p)) (by omega) (by have := v.2.1;omega)
    have b := u.2.2.2 (t+i) (by omega) (by have := u.2.1;omega)
    rw [show t+(i+p)-e=t+i-d by unfold p;omega] at a
    exact a.trans b.symm
  have walk (n : Nat) (l : p*n≤Factor.fac Q) : track (t+p*n)=track t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ] at l ⊢
      exact (step _ l).trans (ih (by omega))
  obtain ⟨n,hn⟩ := Factor.divisible (p:=p) (n:=Q) (by unfold p;omega) (by unfold p;omega)
  rw [hn]
  exact walk n (by omega)

theorem crowded {t Q m : Nat} (a : 0<Q) (b d : Nat → Nat)
    (u : ∀ i, i≤m → Echo t (Factor.fac Q) (b i) (d i) ∧ d i<Q*m)
    (inc : ∀ i j, i<j → j≤m → b i<b j) :
    track (t+Factor.fac Q)=track t := by
  apply Classical.byContradiction
  intro bad
  have f (i : Nat) (l : i<m+1) : d i/Q < m := by
    apply (Nat.div_lt_iff_lt_mul a).mpr
    rw [Nat.mul_comm]
    exact (u i (by omega)).2
  have inj (i j : Nat) (l : i<m+1) (r : j<m+1) (eq : d i/Q=d j/Q) : i=j := by
    have a₁ := (u i (by omega)).1
    have a₂ := (u j (by omega)).1
    have s := Nat.mod_add_div (d i) Q
    rw [eq] at s
    have := Nat.mod_add_div (d j) Q
    have m₁ := Nat.mod_lt (d i) a
    have m₂ := Nat.mod_lt (d j) a
    rcases Nat.lt_trichotomy (d i) (d j) with lt|e|gt
    · exact False.elim (bad (overlap a₁ a₂ lt (by omega)))
    · rw [e] at a₁
      have h := same_lag a₁ a₂
      rcases Nat.lt_trichotomy i j with x|x|x
      · exact False.elim (Nat.ne_of_lt (inc i j x (by omega)) h)
      · exact x
      exact False.elim (Nat.ne_of_lt (inc j i x (by omega)) h.symm)
    exact False.elim (bad (overlap a₂ a₁ gt (by omega)))
  have := Rule30LeftUnbounded.pigeonhole m (m+1) (fun i => d i/Q) f inj
  omega

/-- At arbitrarily large scales, one of the B-wide bins starting at
    C*n through C*n+n has no terminal endpoint for any hit at depth ≥ 2*n.
    Both visits, the lag and even the cylinder may be replaced freely. -/
theorem gap (A B C : Nat) (b : 0<B) (c : 0<C) :
    ∃ n s, A≤n ∧ C*n≤s ∧ s≤C*n+n ∧
      ∀ x y j, x<y → 2*n≤j → Hit x y j → ¬(s≤y+j ∧ y+j<s+B) := by
  let Q := (C+2)*B
  let D := C*B
  let R := Factor.fac Q
  let L := A+R+D+B
  have pq : 0<Q := Nat.mul_pos (by omega) b
  have pd : 0<D := Nat.mul_pos c b
  have ne : ∃ t, D*L ≤ t ∧ track (t+R) ≠ track t := by
    apply Classical.byContradiction
    intro no
    have h (t : Nat) (l : D*L≤t) : track (t+R)=track t :=
      Classical.byContradiction (fun e => no ⟨t,l,e⟩)
    exact not_adjacent 0
      ⟨D*L,R,Factor.positive Q,fun t l => congrArg Prod.fst (h t l)⟩
      ⟨D*L,R,Factor.positive Q,fun t l => congrArg Prod.snd (h t l)⟩
  obtain ⟨t,lo,fail⟩ := ne
  let m := (t+R)/D + 1
  let n := B*m
  have lm : L≤m := by
    unfold m
    have : L≤(t+R)/D := (Nat.le_div_iff_mul_le pd).mpr (by rw [Nat.mul_comm];omega)
    omega
  have ln : A+R+D+B≤n := Nat.le_trans lm (Nat.le_mul_of_pos_left m b)
  have lower : t+R<C*n := by
    unfold n
    rw [←Nat.mul_assoc,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self _)
  have upper : C*n≤t+R+D := by
    unfold n m
    rw [←Nat.mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let line := fun i => C*n+B*i
  apply Classical.byContradiction
  intro no
  have pick (i : Nat) : ∃ b' d, i≤m →
      line i≤b' ∧ b'<line i+B ∧ Echo t R b' d ∧ d<Q*m := by
    by_cases hi : i≤m
    case neg => exact ⟨0,0,fun l => False.elim (hi l)⟩
    have endi : B*i≤n := Nat.mul_le_mul_left B hi
    have avail : ∃ x y j, x<y ∧ 2*n≤j ∧ Hit x y j ∧ line i≤y+j ∧ y+j<line i+B := by
      apply Classical.byContradiction
      intro f
      exact no ⟨n,line i,by omega,by unfold line;omega,by unfold line;omega,
        fun x y j g z h r => f ⟨x,y,j,g,z,h,r⟩⟩
    obtain ⟨x,y,j,g,z,h,l,r⟩ := avail
    have e : Q*m=C*n+2*n := by
      unfold Q n
      rw [Nat.mul_assoc,Nat.add_mul]
    unfold line at l r
    exact ⟨y+j,y-x,fun _ => ⟨l,r,record g h (by omega) (by omega),by omega⟩⟩
  let f := fun i => Classical.choose (pick i)
  let g := fun i => Classical.choose (Classical.choose_spec (pick i))
  have hit (i : Nat) (hi : i≤m) : line i≤f i ∧ f i<line i+B ∧ Echo t R (f i) (g i) ∧ g i<Q*m :=
    Classical.choose_spec (Classical.choose_spec (pick i)) hi
  apply fail
  apply crowded (m:=m) pq f g (fun i hi => (hit i hi).2.2)
  intro i j lt hj
  have u := (hit i (by omega)).2.1
  have v := (hit j hj).1
  have w := Nat.mul_le_mul_left B lt
  change B*(i+1)≤B*j at w
  rw [Nat.mul_succ] at w
  unfold line at u v
  omega

/-- No all-depth choice of witnesses can keep the increase of the later
    age bounded, even if the witnesses are completely reselected at each step. -/
theorem jumps (x y : Nat → Nat) (u : ∀ j, x j<y j ∧ Hit (x j) (y j) j)
    (A B : Nat) : ∃ j, A≤j ∧ y j+B<y (j+1) := by
  apply Classical.byContradiction
  intro no
  let e := fun j => y j + j
  have step (j : Nat) (l : A≤j) : e (j+1) ≤ e j + (B+1) := by
    have h : ¬y j+B<y (j+1) := fun z => no ⟨j,l,z⟩
    unfold e
    omega
  have bound (j : Nat) (l : A≤j) : e j ≤ e A + (B+1)*j := by
    induction j with
    | zero => rw [show A=0 by omega];omega
    | succ j ih =>
      by_cases b : A≤j
      · rw [Nat.mul_succ]
        have := step j b
        have h := ih b
        omega
      rw [show j+1=A by omega];omega
  obtain ⟨n,s,g,a,_,f⟩ := gap (A+e A+1) (B+1) (2*(B+1)+1) (by omega) (by omega)
  have h : e (2*n) < s := by
    have w := bound (2*n) (by omega)
    rw [Nat.add_mul,Nat.one_mul, Nat.mul_comm 2 (B+1), Nat.mul_assoc] at a
    omega
  have all (j : Nat) (l : 2*n≤j) : e j<s := by
    induction j with
    | zero => rwa [show 0=2*n by omega]
    | succ j ih =>
      by_cases b : 2*n≤j
      · have k := ih b
        have v := step j (by omega)
        have g := f _ _ _ (u (j+1)).1 l (u (j+1)).2
        change ¬(s≤e (j+1) ∧ e (j+1)<s+(B+1)) at g
        omega
      rwa [show j+1=2*n by omega]
  have := all (2*n+s) (by omega)
  unfold e at this
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Waiting

namespace Ruliology.CellularAutomata.Rule30Orbit.WaitingRate
open Rule30Jen Rule30Prize Leading Waiting
set_option maxHeartbeats 5000000

def Short (t Q : Nat) :=
    ∃ p, 0<p ∧ p≤Q ∧ ∀ i, t+p≤i → i≤t+2*Q → track i=track (i-p)

private theorem near {t Q b c d e : Nat} (u : Echo t (2*Q) b d)
    (v : Echo t (2*Q) c e) (lt : d<e) (small : e≤d+Q) : Short t Q := by
  refine ⟨e-d,by omega,by omega,?_⟩
  intro i lo hi
  have a := v.2.2.2 i (by omega) (by have := v.2.1;omega)
  have b' := u.2.2.2 (i-(e-d)) (by omega) (by have := u.2.1;omega)
  rw [show i-(e-d)-d=i-e by omega] at b'
  exact a.trans b'.symm

private theorem crowded {t Q m : Nat} (a : 0<Q) (b d : Nat → Nat)
    (u : ∀ i, i≤m → Echo t (2*Q) (b i) (d i) ∧ d i<Q*m)
    (inc : ∀ i j, i<j → j≤m → b i<b j) :
    Short t Q := by
  apply Classical.byContradiction
  intro bad
  have f (i : Nat) (l : i<m+1) : d i/Q < m := by
    apply (Nat.div_lt_iff_lt_mul a).mpr
    rw [Nat.mul_comm]
    exact (u i (by omega)).2
  have inj (i j : Nat) (l : i<m+1) (r : j<m+1) (eq : d i/Q=d j/Q) : i=j := by
    have a₁ := (u i (by omega)).1
    have a₂ := (u j (by omega)).1
    have s := Nat.mod_add_div (d i) Q
    rw [eq] at s
    have := Nat.mod_add_div (d j) Q
    have m₁ := Nat.mod_lt (d i) a
    have m₂ := Nat.mod_lt (d j) a
    rcases Nat.lt_trichotomy (d i) (d j) with lt|e|gt
    · exact False.elim (bad (near a₁ a₂ lt (by omega)))
    · rw [e] at a₁
      have h := same_lag a₁ a₂
      rcases Nat.lt_trichotomy i j with x|x|x
      · exact False.elim (Nat.ne_of_lt (inc i j x (by omega)) h)
      · exact x
      exact False.elim (Nat.ne_of_lt (inc j i x (by omega)) h.symm)
    exact False.elim (bad (near a₂ a₁ gt (by omega)))
  have := Rule30LeftUnbounded.pigeonhole m (m+1) (fun i => d i/Q) f inj
  omega


/-- Some interval of length 2Q+1 has no period ≤Q simultaneously on the two columns. -/
theorem rare (T Q : Nat) :
    ∃ t, T≤t ∧ t≤2*T+Q ∧ ¬Short t Q := by
  apply Classical.byContradiction
  intro no
  have univ (t : Nat) (a : T≤t) (b : t≤2*T+Q) : Short t Q :=
    Classical.byContradiction (fun g => no ⟨t,a,b,g⟩)
  obtain ⟨p,l,h,beg⟩ := univ T (by omega) (by omega)
  have go (i : Nat) (a : T+p≤i) (b : i≤2*T+2*Q) : track i=track (i-p) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases r : i≤T+2*Q
      · exact beg i a r
      obtain ⟨q,u,v,k⟩ := univ (i-2*Q) (by omega) (by omega)
      rw [k i (by omega) (by omega), k (i-p) (by omega) (by omega),
        ih (i-q) (by omega) (by omega) (by omega), Nat.sub_right_comm]
  have eq (s : Nat) (m : s≤T+p) : track (T+s)=track (T+p+s) := by
    have z := go (T+p+s) (by omega) (by omega)
    rw [show T+p+s-p=T+s by omega] at z
    exact z.symm
  apply Rule30MaskedJen.window_jen (show T<T+p by omega)
  · exact fun i l => congrArg Prod.fst (eq i l)
  · exact fun i l => congrArg (fun z : Bool × Bool => z.1 || z.2) (eq i (by omega))

def budget (A B : Nat) := 2*A+12*(12*(B*B))*B

/-- Bound the total time that a sequence of hits can reach, if every jump is at most B. -/
theorem rate {N B : Nat} (b : 0<B) (x y : Nat → Nat)
    (u : ∀ j, j≤N → x j<y j ∧ Hit (x j) (y j) j)
    (jumps : ∀ j, j<N → y (j+1)+1≤y j+B) :
    y N+N ≤ 4*budget (y 0) B := by
  let D := 4*(B*B)
  let Q := 3*D
  let T := budget (y 0) B
  let e := fun i => y i+i
  have pd : 0<D := Nat.mul_pos (by decide) (Nat.mul_pos b b)
  have pq : 0<Q := by unfold Q;omega
  have te : T=2*y 0+12*Q*B := by
    unfold T budget Q D
    rw [←Nat.mul_assoc 3 4]
  have tQ := Nat.le_mul_of_pos_right (12*Q) b
  have tD : 4*(B*B)=D := rfl
  have step (j : Nat) (l : j<N) : e (j+1)≤e j+B := by
    have := jumps j l
    unfold e;omega
  have bd (j : Nat) (l : j≤N) : e j≤y 0+B*j := by
    induction j with
    | zero => simp [e]
    | succ j ih =>
      rw [Nat.mul_succ]
      have := ih (by omega)
      have h := step j (by omega)
      omega
  have cross (s : Nat) (a : y 0<s) (z : s≤e N) :
      ∃ j, j≤N ∧ s≤e j ∧ e j<s+B := by
    have up (r : Nat) (h : r≤N) (w : s≤e r) : ∃ j, j≤N ∧ s≤e j ∧ e j<s+B := by
      induction r with
      | zero => simp [e] at w; omega
      | succ r ih =>
        by_cases o : s≤e r
        · exact ih (by omega) o
        have := step r (by omega)
        exact ⟨_,h,w,by omega⟩
    exact up N (by omega) z
  apply Classical.byContradiction
  intro f
  have endpt : 4*T<e N := by unfold e T;omega
  obtain ⟨t,lo,hi,fail⟩ := rare T Q
  let m := t/D+1
  have mlo : t<D*m := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self _)
  have mhi : D*m≤t+D := by
    unfold m
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have nB : 4*(B*(B*m))=D*m := by unfold D;rw [Nat.mul_assoc, Nat.mul_assoc]
  have dB : 4*B≤D := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ b)
  have four : 4*(B*m)≤D*m := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ dB
  have qeq : Q*m=3*(D*m) := by unfold Q;rw [Nat.mul_assoc]
  have width : y 0+B*(2*Q+1+B*m+B)≤t := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm B (2*Q),
        Nat.mul_assoc 2]
    rw [Nat.mul_assoc 12] at te tQ
    omega
  let line := fun i => t+2*Q+1+B*i
  have pick (i : Nat) : ∃ a d, i≤m → line i≤a ∧ a<line i+B ∧ Echo t (2*Q) a d ∧ d<Q*m := by
    by_cases iv : i≤m
    case neg => exact ⟨0,0,fun l => False.elim (iv l)⟩
    have ed := Nat.mul_le_mul_left B iv
    obtain ⟨j,z,g,h⟩ := cross (line i) (by unfold line;omega) (by unfold line;omega)
    have w : 2*Q+1+B*m+B<j := by
      apply Nat.lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_left B bad
      have bb := bd j z
      unfold line at g
      omega
    have p := u j z
    refine ⟨e j,y j-x j,fun _ => ⟨g,h,?_,?_⟩⟩
    · unfold line e at h g
      exact record p.1 p.2 (by omega) (by omega)
    · unfold line e at h
      omega
  let a := fun i => Classical.choose (pick i)
  let d := fun i => Classical.choose (Classical.choose_spec (pick i))
  have hit (i : Nat) (l : i≤m) : line i≤a i ∧ a i<line i+B ∧ Echo t (2*Q) (a i) (d i) ∧ d i<Q*m :=
    Classical.choose_spec (Classical.choose_spec (pick i)) l
  apply fail
  apply crowded (m:=m) pq a d (fun i h => (hit i h).2.2)
  intro i j lt hj
  have f₁ := (hit i (by omega)).2.1
  have f₂ := (hit j hj).1
  have z := Nat.mul_le_mul_left B lt
  change B*(i+1)≤B*j at z
  rw [Nat.mul_succ] at z
  unfold line at f₁ f₂
  omega

end Ruliology.CellularAutomata.Rule30Orbit.WaitingRate
