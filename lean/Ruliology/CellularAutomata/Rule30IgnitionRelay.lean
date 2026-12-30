module

public import Ruliology.CellularAutomata.Rule30PulseRelay
public import Ruliology.CellularAutomata.Rule30BorderCertificates
public import Ruliology.CellularAutomata.Rule30WallPotential
public import Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
public import Ruliology.CellularAutomata.Rule30WordRotation

/-!
# Eastern agreement and comparisons of successive visits to 0110000

In a row with a leftmost black cell,
no column eventually repeats 0110000 followed by s extra zeros and f
arbitrary bits if s ≥ gap f. For f = 27 the sufficient s is 52.
There is no restriction on the onset, the column or the row to the east.
Equivalently, 56 leading zeros suffice before any 27 letters followed by 011.
The ordinary transfer lemma applies even without a periodic drive.

A moving comparison uses three sites just beyond the common interval.
The two rows are allowed to differ there. One implication and one conditional
equality survive each step back towards the observed column. This lets one
visit with an extra locked pair control later visits even when they lack it.
Either every sufficiently late visit gets the extra pair, or the five-bit
prefix 00010 fixes the seven readings at every return. Both cases give
agreement for a full period, and masked Jen finishes the proof.

A second estimate saves a pair for some lengths. If only the last reading
is missing, six common sites fix it except after 000110. That very prefix
locks a pair early enough to supply the missing reading.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30IgnitionRelay
open Rule30Jen Rule30Realization Rule30PulseRelay Rule30PulseRelay.EchoGeometry
open Rule30WallPotential (Lane Locked east single keep pulseLane)
open Rule30BorderCertificates (ignitionShieldWord)
open Rule30FiniteStrips (EventuallyWord)
open Rule30StratifiedStripCertificates (EncAt encAt_encRowAt encAt_fApplyWord
  encAt_fIterN fApplyWord fIterN testBit_bm testBit_fullSet evenMask)
open Rule30StripCertificates (fullSet)

private theorem first (f : Nat → Bool) (n : Nat) :
    (∀ i, i < n → f i = false) ∨
      ∃ k, k < n ∧ f k = true ∧ ∀ i, i < k → f i = false := by
  induction n with
  | zero => left; intro i h; omega
  | succ n ih =>
    rcases ih with h | ⟨k,hk,fk,h⟩
    · cases hn : f n with
      | true => exact .inr ⟨n,by omega,hn,h⟩
      | false =>
        left
        intro i hi
        by_cases he : i = n
        · rwa [he]
        · exact h i (by omega)
    · exact .inr ⟨k,by omega,fk,h⟩

private theorem high {x : Int → Bool} {m : Int} {a n : Nat} (h : evol x a (m+1) = true)
    (hw : ∀ i, i < n → evol x (a+i) m = false) :
    ∀ i, i ≤ n → evol x (a+i) (m+1) = true :=
  Rule30FiniteBlackRuns.black_stays x m a n hw h

/-- The eastern black run includes the next black input and ends one tick later. -/
theorem pulseAt {x : Int → Bool} {m : Int} {a k : Nat} (h : evol x a (m+1) = true)
    (hw : ∀ i, i < k → evol x (a+i) m = false) (hb : evol x (a+k) m = true) :
    Pulse x (a+k+1) (m+1) (k+1) := by
  have stays := high h hw
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [show a+k+1-(k+1) = a by omega]
    exact stays i (by omega)
  · rw [evol, show m+1-1=m by omega]
    rw [hb, stays k (by omega)]
    rfl

/-- Black ticks sufficient for j moving pairs, using the three estimates
from the pulse relay and the two wall potentials. -/
def cost (j : Nat) : Nat :=
  min (7*j+2) (min ((13*j+9)/2) ((82*j+87)/13))

private theorem sevenLane {x : Int → Bool} {m : Int} {t n j : Nat}
    (pulse : Pulse x t m n) (h : 7*j+2 ≤ n) : Lane x 2 j m t := by
  induction j generalizing m t n with
  | zero => exact True.intro
  | succ j ih =>
    obtain ⟨band,next⟩ := relay nineBuilds pulse (k:=1) (by decide) (by omega)
    simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one] at next
    refine ⟨?_, fun _ => pulse.2.2, ih next (by omega)⟩
    simpa only [Locked, east, Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
      Int.mul_one, show m+2-1=m+1 by omega, show m+1+1=m+2 by omega] using
      band 1 (by decide) (by decide)

/-- A black pulse of the stated cost builds a moving lane of j pairs. -/
theorem lane_of_cost {x : Int → Bool} {m : Int} {t n j : Nat}
    (pulse : Pulse x t m n) (h : cost j ≤ n) : Lane x 2 j m t := by
  unfold cost at h
  by_cases a : 7*j+2 ≤ n
  · exact sevenLane pulse a
  by_cases b : 13*j+8 ≤ 2*n
  · obtain ⟨v,sc⟩ := Rule30WallPotential.potential
    unfold Rule30WallPotential.Scores at sc
    exact pulseLane sc (by decide) pulse (by omega)
  · obtain ⟨v,sc⟩ := Rule30WallPotential.Refined.potential
    exact pulseLane sc (by decide) pulse (by omega)

/-- Two arbitrary configurations with the same drive. A black eastern
    neighbor and s white inputs give s + 4j + 2 matching readings. -/
theorem transfer {x y : Int → Bool} {m : Int} {a b s j : Nat}
    (drive : DriveEq x y a b m)
    (hx : evol x a (m+1) = true) (hy : evol y b (m+1) = true)
    (white : ∀ i, i < s → evol x (a+i) m = false)
    (budget : cost j ≤ s+1)
    (n : Nat) (hn : n < s+4*j+2) :
    evol x (a+n) (m+1) = evol y (b+n) (m+1) := by
  rcases first (fun i => evol x (a+i) m) n with all | ⟨k,hk,hb,hw⟩
  · have right : ∀ i, i < n → evol y (b+i) m = false :=
      fun i hi => (drive i).symm.trans (all i hi)
    exact (high hx all n (by omega)).trans (high hy right n (by omega)).symm
  · have sk : s ≤ k := by
      apply Classical.byContradiction
      intro bad
      exact Bool.noConfusion ((white k (by omega)).symm.trans hb)
    have px := pulseAt hx hw hb
    have py := pulseAt hy (k:=k) (fun i hi => (drive i).symm.trans (hw i hi))
      ((drive k).symm.trans hb)
    have next : DriveEq x y (a+k+1) (b+k+1) m := by
      intro i
      simpa only [Nat.add_assoc] using drive (k+1+i)
    have box : Box x y (a+k+1) (b+k+1) m 1 := by
      intro p lo hi
      have hp : p=m+1 := by omega
      subst p
      exact px.2.2.trans py.2.2.symm
    have lanes : Lane x 2 j (m+1) (a+k+1) ∧ Lane y 2 j (m+1) (b+k+1) := by
      exact ⟨lane_of_cost px (by omega), lane_of_cost py (by omega)⟩
    have step := Rule30WallPotential.agreement next box lanes.1 lanes.2 (n-(k+1)) (by omega)
    simpa only [show a+k+1+(n-(k+1))=a+n by omega,
      show b+k+1+(n-(k+1))=b+n by omega] using step

variable {x y : Int → Bool} {m : Int} {t u r w k : Nat}

/-- Three cells on the first side, two on the second. -/
def Guard (a b c d e : Bool) : Prop :=
  (a = true → d = true ∨ e = true) ∧
  (b = false → c = false → a = d ∧ b = e)

/-- Move the right end of a common interval left by one site.
The two innermost shared cells have values l and z. -/
theorem guard_step : ∀ l z a b c d e : Bool, Guard a b c d e →
    Guard (rule l z a) (rule z a b) (rule a b c) (rule l z d) (rule z d e) := by
  unfold Guard
  decide +kernel

def AtCut (x y : Int → Bool) (t u : Nat) (p : Int) : Prop :=
  Guard (evol x t (p+1)) (evol x t (p+2)) (evol x t (p+3))
    (evol y u (p+1)) (evol y u (p+2))

private theorem retreat (d : DriveEq x y t u m) (b : Box x y t u m (r+3))
    (g : AtCut x y t u (m+↑r+3)) :
    Box x y (t+r) (u+r) m 3 ∧ AtCut x y (t+r) (u+r) (m+3) := by
  induction r generalizing t u with
  | zero => simpa using And.intro b g
  | succ r ih =>
    have next : DriveEq x y (t+1) (u+1) m := by
      intro i
      simpa only [Nat.add_assoc] using d (1+i)
    have box : Box x y (t+1) (u+1) m (r+3) := by
      intro p lo hi
      exact cone_agree_gen t u m (r+1+3) d b 1 p lo (by omega)
    let p := m+(r:Int)+3
    have cut : AtCut x y (t+1) (u+1) p := by
      rw [show m+↑(r+1:Nat)+3=p+1 by dsimp [p]; omega] at g
      unfold AtCut
      simp only [evol, show p+1-1=p by omega, show p+2-1=p+1 by omega,
        show p+3-1=p+2 by omega, show p+1+1=p+2 by omega, show p+2+1=p+3 by omega,
        b p (by dsimp [p]; omega) (by dsimp [p]; omega),
        b (p+1) (by dsimp [p]; omega) (by dsimp [p]; omega)]
      simp only [AtCut, show p+1+1=p+2 by omega, show p+1+2=p+3 by omega,
        show p+1+3=p+3+1 by omega] at g
      exact guard_step _ _ _ _ _ _ _ g
    rw [show t+r.succ=t+1+r by omega, show u+r.succ=u+1+r by omega]
    exact ih next box cut

/-- The eastern prefix 00010, read from the observed column outwards. -/
def Short (x : Int → Bool) (t : Nat) (m : Int) : Prop :=
  evol x t (m+1) = false ∧ evol x t (m+2) = false ∧ evol x t (m+3) = false ∧
  evol x t (m+4) = true ∧ evol x t (m+5) = false

/-- Only the prefix 000100 can miss the extra pair. -/
def ExceptionAt (x : Int → Bool) (t : Nat) (m : Int) : Prop :=
  Short x t m ∧ evol x t (m+6) = false

private theorem narrow (d : DriveEq x y t u m) (b : Box x y t u m w)
    (l : Locked (east x (m+w) t)) (hr : r+3 ≤ w)
    (ex : ExceptionAt x (t+r) m) : Short y (u+r) m := by
  have g : AtCut x y t u (m+↑r+3) := by
    simp only [Locked, east, Int.ofNat_zero, Int.add_zero, Int.ofNat_one] at l
    unfold AtCut Guard
    by_cases eq : r+3=w
    · rw [show m+↑r+3=m+(w:Int) by omega, show m+↑w+2=m+↑w+1+1 by omega, l.1, l.2]
      simp
    rw [b (m+↑r+3+1) (by omega) (by omega)]
    by_cases eq' : r+4=w
    · rw [show m+↑r+3+3=m+↑w+1+1 by omega, l.2]
      simp
      exact fun a => .inl a
    rw [b (m+↑r+3+2) (by omega) (by omega)]
    simp
    exact fun a => .inl a
  obtain ⟨box,h⟩ := retreat d (fun p lo hi => b p lo (by omega)) g
  simp only [AtCut, Guard, show m+3+1=m+4 by omega, show m+3+2=m+5 by omega,
    show m+3+3=m+6 by omega] at h
  obtain ⟨⟨e1,e2,e3,e4,e5⟩,e6⟩ := ex
  obtain ⟨a,c⟩ := h.2 e5 e6
  unfold Short
  rw [← box (m+1) (by omega) (by omega), ← box (m+2) (by omega) (by omega),
    ← box (m+3) (by omega) (by omega), ← a, ← c]
  exact ⟨e1,e2,e3,e4,e5⟩

/-- The two lanes can have unequal lengths. Only the first row needs
the extra pair. This statement does not require a periodic drive. -/
theorem asymmetric {i : Nat} (d : DriveEq x y t u m) (b : Box x y t u m w)
    (hx : Lane x 2 (i+1) (m+w) t) (hy : Lane y 2 i (m+w) u)
    (odd : w%2=1) (hr : r+3 ≤ w+4*i)
    (ex : ExceptionAt x (t+r) m) : Short y (u+r) m := by
  induction i generalizing t u w r with
  | zero =>
    obtain ⟨l,_,_⟩ := hx
    exact narrow d b l (by omega) ex
  | succ i ih =>
    obtain ⟨lx,wx,px⟩ := hx
    obtain ⟨ly,wy,py⟩ := hy
    have stage := wall_stage d b (wx rfl) (wy rfl) (single lx) (single ly)
    simp only [Nat.mul_one] at stage
    by_cases early : r<2
    · have wide : 5 ≤ w+2 := by
        apply Classical.byContradiction
        intro bad
        have endBit := (wbAt_right_wall 1 _ _ (wx rfl) (single lx)).1 r (by omega)
        rw [show m+↑w+2*↑(1:Nat)=m+3 by omega] at endBit
        exact Bool.noConfusion (endBit.symm.trans ex.1.2.2.1)
      have box := stage r (by omega)
      unfold Short
      rw [← box (m+1) (by omega) (by omega), ← box (m+2) (by omega) (by omega),
        ← box (m+3) (by omega) (by omega), ← box (m+4) (by omega) (by omega),
        ← box (m+5) (by omega) (by omega)]
      exact ex.1
    · rw [show m+↑w+2=m+↑(w+2:Nat) by omega] at px py
      rw [show t+r=t+2+(r-2) by omega] at ex
      rw [show u+r=u+2+(r-2) by omega]
      exact ih (fun j => by simpa only [Nat.add_assoc] using d (2+j))
        (stage 2 (by omega)) px py (by omega) (by omega) ex

def Trigger (x : Int → Bool) (t : Nat) (m : Int) : Prop :=
  ∀ i, i < 7 → evol x (t+i) m = (ignitionShieldWord 0).getD i false

/-- Seven ticks in any column force its eastern neighbor black. -/
theorem ignition (h : Trigger x t m) : evol x (t+7) (m+1) = true := by
  let w := ignitionShieldWord 0
  have he := encAt_encRowAt x 8 t m
  obtain ⟨v,hv,bv⟩ := encAt_fApplyWord w t _ (fullSet 8) he
    ((testBit_fullSet _ _).trans (decide_eq_true he.1)) h
  let S := fApplyWord 8 w (fullSet 8)
  have check : ∀ z : Fin 256, S.testBit z.val = true → z.val.testBit 0 = true := by
    decide +kernel
  simpa only [Int.ofNat_zero, Int.add_zero, show w.length = 7 from rfl] using
    (hv.2 0 (by decide)).symm.trans (check ⟨v,hv.1⟩ bv)

private theorem firstFive {v : Nat} (e : EncAt x 6 t m v) :
    Short x t m ↔ v = 8 ∨ v = 40 := by
  have check : ∀ z : Fin 64,
      (z.val.testBit 0 = false ∧ z.val.testBit 1 = false ∧ z.val.testBit 2 = false ∧
       z.val.testBit 3 = true ∧ z.val.testBit 4 = false) ↔ z.val = 8 ∨ z.val = 40 := by
    decide +kernel
  have h := check ⟨v,e.1⟩
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ v = 8 ∨ v = 40 at h
  simp only [e.2 0 (by decide), e.2 1 (by decide), e.2 2 (by decide),
    e.2 3 (by decide), e.2 4 (by decide), Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
    show m+1+1=m+2 by omega, show m+1+↑(2:Nat)=m+3 by omega,
    show m+1+↑(3:Nat)=m+4 by omega, show m+1+↑(4:Nat)=m+5 by omega] at h
  exact h

-- Seven neighbor readings need a seventh site only after 000110.
private def readings (a b c d e f g : Bool) : List Bool :=
  [a, a || b, !(a || b || c),
   (a || b) && !(a && b && (c || d)),
   a || b || c || !(d || e), a || b || c || !d, a || b || c || !d || !e || !(f || g)]

private def run7 (a b c d e f g : Bool) : List Bool :=
  let a1 := rule false a b
  let b1 := rule a b c
  let c1 := rule b c d
  let d1 := rule c d e
  let e1 := rule d e f
  let f1 := rule e f g
  let a2 := rule true a1 b1
  let b2 := rule a1 b1 c1
  let c2 := rule b1 c1 d1
  let d2 := rule c1 d1 e1
  let e2 := rule d1 e1 f1
  let a3 := rule true a2 b2
  let b3 := rule a2 b2 c2
  let c3 := rule b2 c2 d2
  let d3 := rule c2 d2 e2
  let a4 := rule false a3 b3
  let b4 := rule a3 b3 c3
  let c4 := rule b3 c3 d3
  let a5 := rule false a4 b4
  let b5 := rule a4 b4 c4
  [a,a1,a2,a3,a4,a5,rule false a5 b5]

private theorem tab : ∀ a b c d e f g : Bool,
    run7 a b c d e f g = readings a b c d e f g := by decide +kernel

private theorem trace7 (tr : Trigger x t m) (j : Nat) (hj : j < 7) :
    evol x (t+j) (m+1) = (readings (evol x t (m+1)) (evol x t (m+2)) (evol x t (m+3))
      (evol x t (m+4)) (evol x t (m+5)) (evol x t (m+6)) (evol x t (m+7))).getD j false := by
  rw [← tab]
  have step (a : Nat) (b : Int) : evol x (a+1) (m+b) =
      rule (evol x a (m+(b-1))) (evol x a (m+b)) (evol x a (m+(b+1))) := by
    rw [evol, show m+b-1=m+(b-1) by omega, show m+b+1=m+(b+1) by omega]
  have z₀ : evol x t m = false := tr 0 (by decide)
  match j with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp only [Nat.add_succ, Nat.add_zero, step _ 1, step _ 2, step _ 3, step _ 4, step _ 5,
      step _ 6, show (1:Int)-1=0 by decide, show (1:Int)+1=2 by decide,
      show (2:Int)-1=1 by decide, show (2:Int)+1=3 by decide,
      show (3:Int)-1=2 by decide, show (3:Int)+1=4 by decide,
      show (4:Int)-1=3 by decide, show (4:Int)+1=5 by decide,
      show (5:Int)-1=4 by decide, show (5:Int)+1=6 by decide,
      show (6:Int)-1=5 by decide, show (6:Int)+1=7 by decide,
      Int.add_zero, z₀, tr 1 (by decide),
      tr 2 (by decide), tr 3 (by decide), tr 4 (by decide), tr 5 (by decide)]
    rfl
  | _+7 => omega

/-- The sixth eastern bit can be arbitrary. The five-bit prefix 00010
already specifies all seven readings of the eastern neighbor. -/
theorem short_read (tr : Trigger x t m) (s : Short x t m) (i : Nat) (hi : i < 7) :
    evol x (t+i) (m+1) = decide (i = 2 ∨ i = 6) := by
  obtain ⟨a,b,c,d,e⟩ := s
  rw [trace7 tr i hi,a,b,c,d,e]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | _+7 => omega

/-- Remove the single prefix 000100 before the first four inputs.
If the neighbor is white then, eight more white inputs lock the next pair. -/
private theorem lock_or_early (tr : Trigger x t m) (good : ¬ ExceptionAt x t m)
    (w : ∀ i, i < 5 → evol x (t+7+i) m = false) (low : evol x (t+4) (m+1) = false) :
    Locked (east x (m+1) (t+7+5)) := by
  let A : Nat := 2^64-1-2^8
  let z := [false,true,true,false]
  let S := fApplyWord 6 z A &&& evenMask 6
  have he := encAt_encRowAt x 6 t m
  have ne : Rule30StratifiedStripCertificates.encRowAt x t m 6 ≠ 8 := by
    intro h
    apply good
    refine ⟨(firstFive he).mpr (.inl h), ?_⟩
    have b := he.2 5 (by decide)
    rw [h, show m+1+↑(5:Nat)=m+6 by omega] at b
    exact b.symm
  have ok : ∀ v : Fin 64, v.val ≠ 8 → A.testBit v.val = true := by decide +kernel
  obtain ⟨r,hr,br⟩ := encAt_fApplyWord z t _ A he (ok ⟨_,he.1⟩ ne) (by
    intro i hi
    change i < 4 at hi
    rw [tr i (by omega)]
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega)
  have len : z.length = 4 := rfl
  rw [len] at hr
  have zero : r.testBit 0 = false :=
    (hr.2 0 (by decide)).trans (by rw [Int.ofNat_zero, Int.add_zero]; exact low)
  have mem : S.testBit r = true := by
    simp only [S, Nat.testBit_and, evenMask, Nat.testBit_xor, testBit_bm, testBit_fullSet,
      decide_eq_true hr.1, br, zero]
    rfl
  obtain ⟨q,hq,bq⟩ := encAt_fIterN false 8 (t+4) r S hr mem (by
    intro i hi
    match i with
    | 0 => exact tr 4 (by decide)
    | 1 => exact tr 5 (by decide)
    | 2 => exact tr 6 (by decide)
    | i+3 =>
      rw [show t+4+(i+3)=t+7+i by omega]
      exact w i (by omega))
  have check : ∀ v : Fin 64, (fIterN 6 false 8 S).testBit v.val = true →
      v.val.testBit 1 = false ∧ v.val.testBit 2 = true := by decide +kernel
  obtain ⟨one,two⟩ := check ⟨q,hq.1⟩ bq
  unfold Locked east
  rw [show t+7+5=t+4+8 by omega, Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
    show m+1+1+1=m+1+(↑(2:Nat):Int) by omega]
  exact ⟨(hq.2 1 (by decide)).symm.trans one, (hq.2 2 (by decide)).symm.trans two⟩

private structure Visit (x : Int → Bool) (t : Nat) (m : Int) (k : Nat) : Prop where
  tr : Trigger x t m
  white : ∀ i, i < k → evol x (t+7+i) m = false
  black : evol x (t+7+k) m = true

private theorem Visit.pulse (v : Visit x t m k) : Pulse x (t+7+k+1) (m+1) (k+1) :=
  pulseAt (ignition v.tr) v.white v.black

private theorem basic {i : Nat} (v : Visit x t m k) (en : cost (i+1) ≤ k+4) :
    Lane x 2 i (m+1) (t+7+k+1) := by
  apply lane_of_cost v.pulse
  unfold cost at en ⊢
  omega

private theorem strong {i : Nat} (v : Visit x t m k) (en : cost (i+1) ≤ k+4)
    (hk : 5 ≤ k) (good : ¬ ExceptionAt x t m) :
    Lane x 2 (i+1) (m+1) (t+7+k+1) := by
  cases e : evol x (t+4) (m+1) with
  | true =>
    rw [show t+7+k+1=t+4+(k+3)+1 by omega]
    apply lane_of_cost (n:=k+3+1) _ (by omega)
    apply pulseAt e
    · intro r hr
      match r with
      | 0 => exact v.tr 4 (by decide)
      | 1 => exact v.tr 5 (by decide)
      | 2 => exact v.tr 6 (by decide)
      | r+3 =>
        rw [show t+4+(r+3)=t+7+r by omega]
        exact v.white r (by omega)
    · rw [show t+4+(k+3)=t+7+k by omega]
      exact v.black
  | false =>
    have lock := lock_or_early v.tr good (fun r hr => v.white r (by omega)) e
    have pulse := v.pulse
    have black := pulse.2.1
    rw [show t+7+k+1-(k+1)=t+7 by omega] at black
    -- The first pair stays locked up to the outgoing white tick.
    -- Its black cell then carries the wall two more ticks, giving k-2 in all.
    have band := keep lock (n:=k-4)
      (fun u hu => by rw [Nat.add_assoc]; exact black _ (by omega))
    have last := band (k-4) (by omega)
    rw [show t+7+5+(k-4)=t+7+k+1 by omega] at last
    obtain ⟨tail,stop⟩ := wbAt_right_wall 1 _ _ pulse.2.2 (single last)
    simp only [Nat.mul_one, Int.ofNat_one, Int.mul_one] at tail stop
    refine ⟨last, fun _ => pulse.2.2, lane_of_cost (n:=k-2) ⟨by omega, ?_, stop⟩ ?_⟩
    · intro i hi
      by_cases before : i ≤ k-4
      · rw [show t+7+k+1+2-(k-2)+i=t+7+5+i by omega]
        simpa only [Int.ofNat_one, Int.mul_one] using
          (single (band i before) 1 (by decide) (by decide)).2
      · rw [show t+7+k+1+2-(k-2)+i=t+7+k+1+(i-(k-4)) by omega]
        exact tail _ (by omega)
    · unfold cost at en ⊢
      omega

variable {i p : Nat}

private theorem restart (v : Visit x t m k) (z : Visit y u m k)
    (d : DriveEq x y t u m) :
    DriveEq x y (t+7+k+1) (u+7+k+1) m ∧ Box x y (t+7+k+1) (u+7+k+1) m 1 := by
  constructor
  · intro n
    simpa only [Nat.add_assoc] using d (7+(k+(1+n)))
  · intro a lo hi
    rw [show a=m+1 by omega, v.pulse.2.2, z.pulse.2.2]

/-- The stronger visit can transmit a five-bit prefix to the next visit
of every comparison row, even a row without the extra pair. -/
private theorem propagate (v : Visit x t m k) (z : Visit y u m k)
    (d : DriveEq x y t u m) (hk : 5 ≤ k) (en : cost (i+1) ≤ k+4)
    (hp : 7 ≤ p) (span : p ≤ k+4*(i+1)+2)
    (good : ¬ ExceptionAt x t m) (bad : ExceptionAt x (t+p) m) :
    Short y (u+p) m := by
  have late : 7+k+1 ≤ p := by
    apply Classical.byContradiction
    intro h
    have b := high (ignition v.tr) v.white (p-7) (by omega)
    rw [show t+7+(p-7)=t+p by omega] at b
    exact Bool.noConfusion (b.symm.trans bad.1.1)
  obtain ⟨next,b⟩ := restart v z d
  rw [show t+p=t+7+k+1+(p-(7+k+1)) by omega] at bad
  rw [show u+p=u+7+k+1+(p-(7+k+1)) by omega]
  exact asymmetric next b (strong v en hk good) (basic z en) (by decide) (by omega) bad

private theorem agree (v : Visit x t m k) (z : Visit y u m k)
    (d : DriveEq x y t u m) (hk : 5 ≤ k) (en : cost (i+1) ≤ k+4)
    (span : p ≤ k+4*(i+1)+2)
    (tx : Trigger x (t+p) m) (ty : Trigger y (u+p) m)
    (mode : (¬ ExceptionAt x t m ∧ ¬ ExceptionAt y u m) ∨
      (Short x (t+p) m ∧ Short y (u+p) m)) (n : Nat) (hn : n < p) :
    evol x (t+7+n) (m+1) = evol y (u+7+n) (m+1) := by
  by_cases early : n ≤ k
  · exact (high (ignition v.tr) v.white n early).trans
      (high (ignition z.tr) z.white n early).symm
  obtain ⟨next,b⟩ := restart v z d
  have lane {j : Nat} (l : Lane x 2 j (m+1) (t+7+k+1))
      (r : Lane y 2 j (m+1) (u+7+k+1)) (le : n < k+4*j+2) :
      evol x (t+7+n) (m+1) = evol y (u+7+n) (m+1) := by
    rw [show t+7+n=t+7+k+1+(n-(k+1)) by omega, show u+7+n=u+7+k+1+(n-(k+1)) by omega]
    exact Rule30WallPotential.agreement next b l r _ (by omega)
  rcases mode with ⟨gx,gy⟩ | ⟨sx,sy⟩
  · exact lane (strong v en hk gx) (strong z en hk gy) (by omega)
  by_cases inside : n < k+4*i+2
  · exact lane (basic v en) (basic z en) inside
  rw [show t+7+n=t+p+(7+n-p) by omega, show u+7+n=u+p+(7+n-p) by omega,
    short_read tx sx _ (by omega), short_read ty sy _ (by omega)]

private theorem dichotomy (B S : Nat → Prop) (bs : ∀ n, B n → S n)
    (step : ∀ n, ¬ B n → B (n+1) → ∀ j, S (j+1)) :
    (∃ N, ∀ n, N ≤ n → ¬ B n) ∨ ∀ j, S (j+1) := by
  by_cases done : ∀ j, S (j+1)
  · exact .inr done
  have start : ∃ n, ¬ B n := by
    apply Classical.byContradiction
    intro h
    exact done fun j => bs _ (Classical.byContradiction fun b => h ⟨_,b⟩)
  obtain ⟨N,hN⟩ := start
  left
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction r with
  | zero => exact hN
  | succ r ih => exact fun b => done (step (N+r) ih b)

private def Pivot (x : Int → Bool) (t : Nat) (m : Int) : Prop :=
  evol x t (m+1) = false ∧ evol x t (m+2) = false ∧ evol x t (m+3) = false ∧
  evol x t (m+4) = true ∧ evol x t (m+5) = true ∧ evol x t (m+6) = false

private theorem pivot_lock (v : Visit x t m k) (hk : 5 ≤ k) (c : Pivot x t m) :
    Locked (east x (m+1) (t+8)) := by
  let S : Nat := 2^24 + 2^88
  let drive := ignitionShieldWord 0 ++ [false]
  have h := encAt_encRowAt x 7 t m
  have mem : S.testBit (Rule30StratifiedStripCertificates.encRowAt x t m 7) = true := by
    have check : ∀ z : Fin 128, z.val.testBit 0 = false → z.val.testBit 1 = false →
        z.val.testBit 2 = false → z.val.testBit 3 = true → z.val.testBit 4 = true →
        z.val.testBit 5 = false → S.testBit z.val = true := by decide +kernel
    obtain ⟨a,b,c,d,e,f⟩ := c
    apply check ⟨_,h.1⟩
    · exact (h.2 0 (by decide)).trans (by simpa only [Int.ofNat_zero,Int.add_zero] using a)
    · exact (h.2 1 (by decide)).trans (by rw [show m+1+↑(1:Nat)=m+2 by omega]; exact b)
    · exact (h.2 2 (by decide)).trans (by rw [show m+1+↑(2:Nat)=m+3 by omega]; exact c)
    · exact (h.2 3 (by decide)).trans (by rw [show m+1+↑(3:Nat)=m+4 by omega]; exact d)
    · exact (h.2 4 (by decide)).trans (by rw [show m+1+↑(4:Nat)=m+5 by omega]; exact e)
    · exact (h.2 5 (by decide)).trans (by rw [show m+1+↑(5:Nat)=m+6 by omega]; exact f)
  obtain ⟨z,hz,bz⟩ := encAt_fApplyWord drive t _ S h mem (by
    intro i hi
    change i < 8 at hi
    by_cases h7 : i < 7
    · rw [v.tr i h7, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by exact h7)]
    · rw [show i=7 by omega]
      exact v.white 0 (by omega))
  have check : ∀ z : Fin 128, (fApplyWord 7 drive S).testBit z.val = true →
      z.val.testBit 1 = false ∧ z.val.testBit 2 = true := by decide +kernel
  obtain ⟨b,c⟩ := check ⟨z,hz.1⟩ bz
  unfold Locked east
  rw [show t+8=t+drive.length by rfl, Int.ofNat_zero, Int.add_zero, Int.ofNat_one,
    show m+1+1+1=m+1+(↑(2:Nat):Int) by omega]
  exact ⟨(hz.2 1 (by decide)).symm.trans b,(hz.2 2 (by decide)).symm.trans c⟩

private theorem usual (v : Visit x t m k) (hk : 5 ≤ k) (en : cost i ≤ k+2) :
    Lane x 2 i (m+1) (t+7+k+1) := by
  by_cases h : ExceptionAt x t m
  · apply lane_of_cost (n:=k+2) _ en
    have p := v.pulse
    refine ⟨by omega,?_,p.2.2⟩
    rintro (_|j) hj
    · rw [show t+7+k+1-(k+2)+0=t+6 by omega,short_read v.tr h.1 6 (by decide)]
      decide
    · rw [show t+7+k+1-(k+2)+(j+1)=t+7+k+1-(k+1)+j by omega]
      exact p.2.1 _ (by omega)
  cases i with
  | zero => exact True.intro
  | succ i => exact strong v (by omega) hk h

private theorem more (v : Visit x t m k) (hk : 5 ≤ k) (en : cost i ≤ k+2)
    (c : Pivot x t m) : Lane x 2 (i+1) (m+1) (t+7+k+1) := by
  have lock := pivot_lock v hk c
  have pulse := v.pulse
  have band := keep lock (n:=k) (fun a ha => by
    rw [show t+8+a=t+7+k+1-(k+1)+(1+a) by omega]
    exact pulse.2.1 _ (by omega))
  have last := band k (by omega)
  rw [show t+8+k=t+7+k+1 by omega] at last
  obtain ⟨tail,stop⟩ := wbAt_right_wall 1 _ _ pulse.2.2 (single last)
  simp only [Nat.mul_one, Int.ofNat_one, Int.mul_one] at tail stop
  refine ⟨last,fun _ => pulse.2.2,lane_of_cost (n:=k+2) ⟨by omega,?_,stop⟩ en⟩
  intro j hj
  by_cases before : j ≤ k
  · rw [show t+7+k+1+2-(k+2)+j=t+8+j by omega]
    simpa only [Int.ofNat_one, Int.mul_one] using
      (single (band j before) 1 (by decide) (by decide)).2
  · rw [show t+7+k+1+2-(k+2)+j=t+7+k+1+(j-k) by omega]
    exact tail _ (by omega)

private theorem atReturn (d : DriveEq x y t u m) (b : Box x y t u m w)
    (hx : Lane x 2 i (m+w) t) (hy : Lane y 2 i (m+w) u)
    (h1 : 2*i ≤ r) (h2 : r+6 ≤ w+4*i) : Box x y (t+r) (u+r) m 6 := by
  induction i generalizing t u w r with
  | zero =>
    intro z lo hi
    exact cone_agree_gen t u m w d b r z lo (by omega)
  | succ i ih =>
    obtain ⟨lx,wx,px⟩ := hx
    obtain ⟨ly,wy,py⟩ := hy
    have stage := wall_stage d b (wx rfl) (wy rfl) (single lx) (single ly)
    simp only [Nat.mul_one] at stage
    rw [show m+↑w+2=m+↑(w+2:Nat) by omega] at px py
    rw [show t+r=t+2+(r-2) by omega, show u+r=u+2+(r-2) by omega]
    exact ih (fun j => by simpa only [Nat.add_assoc] using d (2+j))
      (stage 2 (by omega)) px py (by omega) (by omega)

private theorem last_read (tx : Trigger x t m) (ty : Trigger y u m)
    (b : Box x y t u m 6) (notPivot : ¬ Pivot x t m) :
    evol x (t+6) (m+1) = evol y (u+6) (m+1) := by
  have test : ∀ a b c d e f g h : Bool,
      ¬ (a = false ∧ b = false ∧ c = false ∧ d = true ∧ e = true ∧ f = false) →
      (readings a b c d e f g).getD 6 false = (readings a b c d e f h).getD 6 false := by
    decide +kernel
  rw [trace7 tx 6 (by decide), trace7 ty 6 (by decide),
    ← b (m+1) (by omega) (by omega), ← b (m+2) (by omega) (by omega),
    ← b (m+3) (by omega) (by omega), ← b (m+4) (by omega) (by omega),
    ← b (m+5) (by omega) (by omega), ← b (m+6) (by omega) (by omega)]
  exact test _ _ _ _ _ _ _ _ notPivot

-- When one reading is missing, the next trigger begins with six common sites.
-- Either they determine that reading, or the common prefix gives an early pair.
private theorem oneMore {date : Nat → Nat}
    (nxt : ∀ n, date (n+1) = date n + p)
    (pair : ∀ n l, DriveEq x x (date n) (date l) m)
    (vis : ∀ n, Visit x (date n) m k) (hk : 5 ≤ k)
    (hi : 3 ≤ i) (en : cost i ≤ k+2) (span : p ≤ k+4*i+3)
    (n : Nat) (hn : 1 ≤ n) (r : Nat) (hr : r < p) :
    evol x (date n+7+r) (m+1) = evol x (date (n+1)+7+r) (m+1) := by
  have v := vis n
  have z := vis (n+1)
  by_cases early : r ≤ k
  · exact (high (ignition v.tr) v.white r early).trans
      (high (ignition z.tr) z.white r early).symm
  obtain ⟨d,b⟩ := restart v z (pair n (n+1))
  have useLane {j : Nat} (l : Lane x 2 j (m+1) (date n+7+k+1))
      (l' : Lane x 2 j (m+1) (date (n+1)+7+k+1)) (le : r < k+4*j+2) :
      evol x (date n+7+r) (m+1) = evol x (date (n+1)+7+r) (m+1) := by
    rw [show date n+7+r=date n+7+k+1+(r-(k+1)) by omega,
      show date (n+1)+7+r=date (n+1)+7+k+1+(r-(k+1)) by omega]
    exact Rule30WallPotential.agreement d b l l' _ (by omega)
  by_cases room : r < k+4*i+2
  · exact useLane (usual v hk en) (usual z hk en) room
  have six (a l : Nat) (ha : 1 ≤ a) (hl : 1 ≤ l) :
      Box x x (date a) (date l) m 6 := by
    obtain ⟨d',b'⟩ := restart (vis (a-1)) (vis (l-1)) (pair _ _)
    have at' (j : Nat) (hj : 1 ≤ j) :
        date j = date (j-1)+7+k+1+(p-(7+k+1)) := by
      have e := nxt (j-1)
      rw [Nat.sub_add_cancel hj] at e
      omega
    rw [at' a ha, at' l hl]
    exact atReturn d' b' (usual (vis (a-1)) hk en) (usual (vis (l-1)) hk en) (by omega) (by omega)
  by_cases all : ∀ j, 1 ≤ j → Pivot x (date j) m
  · exact useLane (more v hk en (all n hn)) (more z hk en (all _ (by omega))) (by omega)
  have np (j : Nat) (hj : 1 ≤ j) : ¬ Pivot x (date j) m := by
    intro pivot
    apply all
    intro c hc
    have share := six c j hc hj
    unfold Pivot
    rw [share (m+1) (by omega) (by omega), share (m+2) (by omega) (by omega),
      share (m+3) (by omega) (by omega), share (m+4) (by omega) (by omega),
      share (m+5) (by omega) (by omega), share (m+6) (by omega) (by omega)]
    exact pivot
  rw [show date n+7+r=date (n+1)+6 by rw [nxt]; omega,
    show date (n+1)+7+r=date (n+1+1)+6 by rw [nxt (n+1)]; omega]
  exact last_read (vis _).tr (vis _).tr (six _ _ (by omega) (by omega)) (np _ (by omega))

private theorem collapse {lo : Int} {a : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (hp : 7 ≤ p) (per : ∀ t, a ≤ t → evol x (t+p) m = evol x t m)
    (v : Visit x a m k) (hk : 5 ≤ k) (budget :
      (cost (i+1) ≤ k+4 ∧ p ≤ k+4*(i+1)+2) ∨ (3 ≤ i ∧ cost i ≤ k+2 ∧ p ≤ k+4*i+3)) : False := by
  let date := fun n => a+n*p
  have nxt (n : Nat) : date (n+1) = date n + p := by
    dsimp [date]
    rw [Nat.succ_mul, Nat.add_assoc]
  have dr (n : Nat) : DriveEq x x (date n) a m := by
    intro l
    rw [show date n+l=a+l+n*p by dsimp [date]; omega]
    exact periodic_mul (f:=fun t => evol x t m) per n _ (by omega)
  have pair (n l : Nat) : DriveEq x x (date n) (date l) m :=
    fun j => (dr n j).trans (dr l j).symm
  have vis (n : Nat) : Visit x (date n) m k := by
    refine ⟨fun j hj => (dr n j).trans (v.tr j hj), ?_, ?_⟩
    · intro j hj
      rw [Nat.add_assoc, dr n, ← Nat.add_assoc]
      exact v.white j hj
    · rw [Nat.add_assoc, dr n, ← Nat.add_assoc]
      exact v.black
  obtain ⟨N,stable⟩ : ∃ N, ∀ n, N ≤ n → ∀ r, r < p →
      evol x (date n+7+r) (m+1) = evol x (date (n+1)+7+r) (m+1) := by
    rcases budget with ⟨en,span⟩ | ⟨hi,en,span⟩
    · let B := fun n => ExceptionAt x (date n) m
      let S := fun n => Short x (date n) m
      have step (n : Nat) (g : ¬ B n) (b : B (n+1)) (j : Nat) : S (j+1) := by
        unfold B at b
        unfold S
        rw [nxt] at b ⊢
        exact propagate (vis n) (vis j) (pair n j) hk en hp span g b
      obtain ⟨N,mode⟩ : ∃ N, ∀ n, N ≤ n →
          (¬ B n ∧ ¬ B (n+1)) ∨ (S (n+1) ∧ S (n+1+1)) := by
        rcases dichotomy B S (fun _ b => b.1) step with ⟨N,g⟩ | s
        · exact ⟨N,fun n hn => .inl ⟨g n hn, g _ (by omega)⟩⟩
        · exact ⟨0,fun n _ => .inr ⟨s n,s (n+1)⟩⟩
      refine ⟨N,?_⟩
      intro n hn r hr
      have cases' := mode n hn
      unfold B S at cases'
      have read (l : Nat) : Trigger x (date l+p) m := by
        rw [← nxt]
        exact (vis _).tr
      refine agree (vis n) (vis (n+1)) (pair n (n+1)) hk en span (read _) (read _) ?_ r hr
      rcases cases' with l | s
      · exact .inl l
      · right
        rw [← nxt n, ← nxt (n+1)]
        exact s
    · exact ⟨1,oneMore nxt pair vis hk hi en span⟩
  have pos : 0 < p := by omega
  have start : a ≤ date N := Nat.le_add_right _ _
  refine Rule30FiniteMaskedJen.masked_jen left below m (T:=date N+7)
    pos (fun _ h => per _ (by omega)) ?_
  intro t ht _
  let u := t-(date N+7)
  let n := N+u/p
  let r := u%p
  have hr : r < p := Nat.mod_lt u pos
  have de : t = date n+7+r := by
    have h := Nat.div_add_mod u p
    rw [Nat.mul_comm p] at h
    have total : u + (date N+7) = t := Nat.sub_add_cancel ht
    dsimp [date,n,r] at total ⊢
    rw [Nat.add_mul]
    omega
  rw [de, show date n+7+r+p=date (n+1)+7+r by rw [nxt]; omega]
  exact (stable n (Nat.le_add_right _ _) r hr).symm

/-- Sufficient extra zeros beyond the seven-letter trigger. The second
budget counts one fewer pair when the six-site comparison can finish. -/
def gap (f : Nat) : Nat :=
  min (cost ((f+8)/4) - 4) (cost (max 3 ((f+7)/4)) - 2)

theorem gap_27 : gap 27 = 52 := by decide

/-- A single occurrence anywhere in the periodic tail suffices. -/
theorem excludeClock {lo : Int} {a s T : Nat}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (hp : 7 ≤ p) (per : ∀ t, T ≤ t → evol x (t+p) m = evol x t m) (ha : T ≤ a)
    (tr : Trigger x a m) (white : ∀ i, i < s → evol x (a+7+i) m = false)
    (hs : 5 ≤ s) (budget :
      (cost (i+1) ≤ s+4 ∧ p ≤ s+4*(i+1)+2) ∨ (3 ≤ i ∧ cost i ≤ s+2 ∧ p ≤ s+4*i+3)) :
    False := by
  have black : evol x (a+7+(p-6)) m = true := by
    rw [show a+7+(p-6)=a+1+p by omega, per _ (by omega)]
    exact tr 1 (by decide)
  rcases first (fun r => evol x (a+7+r) m) (p-6+1) with all | ⟨k,_,endBlack,hw⟩
  · exact Bool.noConfusion (black.symm.trans (all (p-6) (by omega)))
  have width : s ≤ k := by
    apply Classical.byContradiction
    intro h
    exact Bool.noConfusion (endBlack.symm.trans (white k (by omega)))
  exact collapse (i:=i) (k:=k) (a:=a) left below hp (fun n hn => per n (by omega))
    ⟨tr,hw,endBlack⟩ (by omega) (by omega)

/-- For arbitrary free length, at every column of every configuration with
    a leftmost black cell, irrespective of the onset of the repeating word. -/
theorem no_eventual_word {x : Int → Bool} {lo : Int}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (m : Int) (u : List Bool) (s : Nat) (hs : gap u.length ≤ s) :
    ¬ EventuallyWord x m (ignitionShieldWord 0 ++ List.replicate s false ++ u) := by
  rintro ⟨a,h⟩
  let w := ignitionShieldWord 0 ++ List.replicate s false ++ u
  have h7 : (ignitionShieldWord 0).length = 7 := rfl
  have len : w.length = 7+s+u.length := by
    simp only [w, List.length_append, List.length_replicate, h7]
  have read (i : Nat) (hi : i < w.length) : evol x (a+i) m = w.getD i false := by
    rw [h _ (by omega), Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hi]
  have per (t : Nat) (ht : a ≤ t) : evol x (t+w.length) m = evol x t m := by
    rw [h _ (by omega), h t ht,
      show t+w.length-a = t-a+w.length by omega, Nat.add_mod_right]
  unfold gap at hs
  obtain ⟨i,bd⟩ : ∃ i, (cost (i+1) ≤ s+4 ∧ w.length ≤ s+4*(i+1)+2) ∨
      (3 ≤ i ∧ cost i ≤ s+2 ∧ w.length ≤ s+4*i+3) := by
    by_cases e : cost ((u.length+8)/4) - 4 ≤ s
    · refine ⟨(u.length+8)/4-1, .inl ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ (u.length+8)/4)]
      omega
    · exact ⟨max 3 ((u.length+7)/4), .inr (by omega)⟩
  refine excludeClock left below (a:=a) (s:=s) (i:=i)
    (by omega) per (Nat.le_refl _) ?_ ?_ (by unfold cost at hs; omega) bd
  · intro i hi
    rw [read i (by omega)]
    simp only [w, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (show i < (ignitionShieldWord 0 ++ List.replicate s false).length by
        rw [List.length_append, h7]; omega), List.getElem?_append_left (show i <
        (ignitionShieldWord 0).length by omega)]
  · intro i hi
    rw [Nat.add_assoc, read (7+i) (by omega)]
    unfold w
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [List.length_append, List.length_replicate, h7]; omega),
      List.getElem?_append_right (by omega), h7, List.getElem?_replicate_of_lt (by omega)]
    rfl

/-- Rotated form for direct comparison with the suffix 011 bound.
    Here r counts all leading zeros, including the four from the trigger. -/
theorem no_padding_suffix011 {x : Int → Bool} {lo : Int}
    (left : x lo = true) (below : ∀ i, i < lo → x i = false)
    (m : Int) (u : List Bool) (r : Nat) (hr : gap u.length + 4 ≤ r) :
    ¬ EventuallyWord x m (List.replicate r false ++ (u ++ [false,true,true])) := by
  intro h
  rw [← List.append_assoc] at h
  have rot := Rule30WordRotation.eventuallyWord_swap
    (by simp only [List.length_append, List.length_replicate]; omega) h
  have pad : List.replicate r false =
      [false,false,false,false] ++ List.replicate (r-4) false := by
    conv => lhs; arg 1; rw [show r = (r-4)+4 by omega]
    rfl
  rw [pad, ← List.append_assoc, ← List.append_assoc] at rot
  exact no_eventual_word left below m u (r-4) (by omega) rot

/-- The single-cell center as a special case. -/
theorem no_word (u : List Bool) (s : Nat) (hs : gap u.length ≤ s) :
    ¬ EventuallyWord seed 0 (ignitionShieldWord 0 ++ List.replicate s false ++ u) :=
  no_eventual_word (lo:=0) (by rfl) (fun i hi => by simp [seed, show i ≠ 0 by omega]) 0 u s hs
end Ruliology.CellularAutomata.Rule30IgnitionRelay
