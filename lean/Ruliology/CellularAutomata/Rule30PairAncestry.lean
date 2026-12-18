module

public import Ruliology.CellularAutomata.Rule30PairReadings

/-!
# Multiple time steps at unrestricted observation radius

Test a fixed update of a Boolean reading of adjacent sites on the late interior
of any nonempty finite-seed Rule 30 orbit, on any one odd-modulus progression.
For lags 1 through 7, only constants and signed coordinates are possible.
Several readings are also excluded at longer lags. There is no bound on
the size or displacement of the window.

We use Trevor Cappallo's negative-time construction via Rule30PairReadings.
The periodic tails can split at the eighth inverse layer. We check a complete
cover through layer sixteen, retaining a single consistent branch for each
seed. Equal periodic observations with unequal futures then work at any radius.
This is a restriction on recodings, not a proof of center nonperiodicity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairAncestry

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30PairReadings

/-! ## Two possible histories, up to rotation

Bit zero of a 12-bit word is at the west. One step in the right-moving
frame drops the layer number by one, stopping at the all-white word. -/

private def bits (f : Bool) (j : Nat) : Nat :=
  let ws := if f then
    [0, 4095, 2340, 1755, 1300, 2795, 3380, 455, 3705, 1430, 1560, 1504, 2655, 3492, 347, 3746, 861]
  else
    [0, 4095, 2340, 1755, 1300, 2795, 3380, 455, 260, 3835, 1314, 2781, 1297, 2798, 1331, 2754, 1283]
  ws[j]?.getD 0

private def phase (i : Int) : Fin 12 := ⟨(i%12).toNat, by omega⟩
private def pat (f : Bool) (j : Nat) (i : Int) := (bits f j).testBit (phase i).val
private theorem phase_eq {u v : Int} (h : u%12 = v%12) : phase u = phase v := by
  simp [phase,h]

private theorem pat_eq (f : Bool) (j : Nat) {u v : Int} (h : u%12 = v%12) :
    pat f j u = pat f j v := by unfold pat; rw [phase_eq h]

private theorem pat_step (f : Bool) {j : Nat} (hj : j < 16) : A (pat f (j+1)) = pat f j := by
  have small : ∀ f : Bool, ∀ l : Fin 16, ∀ u : Fin 12,
      A (pat f (l.val+1)) u.val = pat f l.val u.val := by decide +kernel
  funext i
  have e := small f ⟨j,hj⟩ (phase i)
  change A (pat f (j+1)) (↑(phase i).val) = pat f j (↑(phase i).val) at e
  unfold A at *
  have h : ((phase i).val : Int) = i%12 := by unfold phase; simp; omega
  rw [pat_eq f (j+1) (u:=i) (v:=↑(phase i).val) (by omega),
      pat_eq f (j+1) (u:=i+1) (v:=↑(phase i).val+1) (by omega),
      pat_eq f (j+1) (u:=i+2) (v:=↑(phase i).val+2) (by omega),
      pat_eq f j (u:=i) (v:=↑(phase i).val) (by omega)]
  exact e

private theorem pat_frame (f : Bool) {j : Nat} (hj : j ≤ 16) (k : Nat) :
    frame (pat f j) k = pat f (j-k) := by
  induction k with
  | zero => funext i; simp [frame, evol]
  | succ k ih =>
    rw [step, ih]
    by_cases h : k < j
    · rw [show j-k = j-(k+1)+1 by omega, pat_step f (by omega)]
    · rw [show j-k=0 by omega, show j-(k+1)=0 by omega]
      funext i
      cases f <;> simp [A,pat,bits,rule]

private def Tail (f : Bool) (y : Row) (j : Nat) :=
  ∃ o B : Int, ∀ i, i ≤ B → y (i+o) = pat f j i

private def scan (f : Bool) (j : Nat) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | n+1 =>
    let v := scan f j a b n
    (rule (pat f j (-(n : Int))) v.1 v.2, v.1)


/- Starting with any two eastern bits, after two laps the inverse scan
is on one of the listed cycles, in a phase aligned with the child. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem scan_table : ∀ j : Fin 15, ∀ f a b : Bool,
    ∃ e : Bool, ∃ u : Fin 12,
    scan f (j.val+1) a b 24 =
      (pat e (j.val+2) (1+(u.val : Int)), pat e (j.val+2) (2+(u.val : Int))) ∧
    ∀ i : Fin 12, pat e (j.val+1) (i.val+ (u.val : Int)) = pat f (j.val+1) i.val := by
  decide +kernel

private theorem inv (z : Row) (i : Int) :
    z i = rule (A z i) (z (i+1)) (z (i+2)) :=
  (show ∀ a b c : Bool, a = rule (rule a b c) b c by decide) _ _ _

private theorem parent {z : Row} {f : Bool} {j : Nat} (hj : j < 15) (ht : Tail f (A z) (j+1)) :
    ∃ e, Tail e z (j+2) := by
  obtain ⟨o,B,h⟩ := ht
  let p := 12*(B/12)
  have inp (n : Nat) : A z (p+o-n) = pat f (j+1) (-(n : Int)) := by
    rw [show p+o-n=p-n+o by omega, h _ (by unfold p; omega)]
    apply pat_eq; unfold p; omega
  let a := z (p+o+1)
  let b := z (p+o+2)
  have track (n : Nat) : scan f (j+1) a b n =
      (z (p+o-n+1),z (p+o-n+2)) := by
    induction n with
    | zero => simp [scan,a,b]
    | succ n ih =>
      rw [scan, ih, ← inp n, show p+o-↑(n+1)+1=p+o-n by omega,
        show p+o-↑(n+1)+2=p+o-n+1 by omega]
      exact Prod.ext (inv z _).symm rfl
  obtain ⟨e,u,hu,shift⟩ := scan_table ⟨j,hj⟩ f a b
  have align (i : Int) : pat e (j+1) (i+u.val) = pat f (j+1) i := by
    have hi : ((phase i).val : Int) = i%12 := by unfold phase; simp; omega
    exact (pat_eq _ _ (v:=(↑(phase i).val : Int)+u.val) (by omega)).trans
      ((shift (phase i)).trans (pat_eq _ _ (by omega)))
  let w : Row := fun i => pat e (j+2) (i-p-o+u.val)
  have agree (i : Int) (hi : i ≤ p+o) : A z i = A w i := by
    have hz := h (i-o) (by unfold p at hi; omega)
    rw [show i-o+o=i by omega] at hz
    have hw := congrFun (pat_step e (j:=j+1) (by omega)) (i-p-o+u.val)
    rw [hz, pat_eq f (j+1) (u:=i-o) (v:=i-p-o) (by unfold p; omega), ← align, ← hw]
    unfold A w
    rw [show i+1-p-o+u.val=i-p-o+u.val+1 by omega,show i+2-p-o+u.val=i-p-o+u.val+2 by omega]
  have start := (track 24).symm.trans hu
  change (z (p+o-↑(24:Nat)+1), z (p+o-↑(24:Nat)+2)) =
    (pat e (j+2) (1+(u.val : Int)),pat e (j+2) (2+(u.val : Int))) at start
  have ⟨s1,s2⟩ := Prod.mk.inj start
  let l := p+o-24
  have both (n : Nat) : z (l-n+1) = w (l-n+1) ∧ z (l-n+2) = w (l-n+2) := by
    induction n with
    | zero =>
      rw [show l-↑(0:Nat)=p+o-↑(24:Nat) by unfold l; omega]
      constructor
      · rw [s1]; unfold w; apply pat_eq; omega
      · rw [s2]; unfold w; apply pat_eq; omega
    | succ n ih =>
      rw [show l-↑(n+1)+1=l-n by omega,show l-↑(n+1)+2=l-n+1 by omega]
      refine ⟨?_,ih.1⟩
      rw [inv z (l-n), agree _ (by unfold l; omega), ih.1, ih.2, ← inv]
  refine ⟨e,p+o-u.val, l-(p+o-u.val),fun i hi => ?_⟩
  let v := i+(p+o-u.val)
  have he := (both (l+1-v).toNat).1
  rw [show l-↑(l+1-v).toNat+1=v by unfold v; omega] at he
  exact he.trans (pat_eq _ _ (by unfold v; omega))


private theorem climb {x : Row} {R : Int} {Y : Nat → Row} (h : Layers x R Y) :
    ∀ j, j < 16 → ∃ f, Tail f (Y j) (j+1) := by
  intro j hj
  induction j with
  | zero =>
    obtain ⟨l,hl⟩ := h.1
    refine ⟨false,0,l,fun i hi => ?_⟩
    rw [Int.add_zero, hl i hi]
    exact (show ∀ p : Fin 12, true = (bits false 1).testBit p.val by decide) (phase i)
  | succ j ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    apply parent (f:=f) (by omega)
    rw [h.2.1]; exact hf

/-- Read the branch from the deepest tail and propagate it forward.
Separate choices of branch at different depths would not suffice. -/
private theorem tails {x : Row} {R : Int} {Y : Nat → Row} (h : Layers x R Y) :
    ∃ f, ∀ j, j < 16 → Tail f (Y j) (j+1) := by
  obtain ⟨f,hf⟩ := climb h 15 (by decide)
  refine ⟨f,?_⟩
  have go (n j : Nat) (e : n+j=15) : Tail f (Y j) (j+1) := by
    induction n generalizing j with
    | zero => rw [show j=15 by omega]; exact hf
    | succ n ih =>
      obtain ⟨o,B,ht⟩ := ih (j+1) (by omega)
      refine ⟨o,B-2,fun i hi => ?_⟩
      rw [← h.2.1 j, ← pat_step f (j:=j+1) (by omega)]
      unfold A
      rw [show i+o+1=i+1+o by omega,show i+o+2=i+2+o by omega,
          ht i (by omega),ht (i+1) (by omega),ht (i+2) (by omega)]
  exact fun j hj => go (15-j) j (by omega)

private def Model (f : Bool) (C : Code) (k : Nat) (d : Int) (g : Row → Bool) :=
  ∀ j : Nat, 1 ≤ j → j ≤ 16 → ∀ i : Int,
    readAt C (pat f (j-k)) (i+d-k) = g (fun u => readAt C (pat f j) (i+u))

private theorem model {x : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hg : Local g r) (h : Works x L R a q T D r C k d g) :
    ∃ f, Model f C k d g := by
  obtain ⟨Y,hY⟩ := get_layers s
  obtain ⟨f,hf⟩ := tails hY
  refine ⟨f,?_⟩
  intro j h1 h16 i
  obtain ⟨o,B,ht⟩ := hf (j-1) (by omega)
  rw [show j-1+1=j by omega] at ht
  obtain ⟨b,hb⟩ := pull hg h (hY.2.2 (j-1)).1 (hY.2.2 (j-1)).2
  let m : Int := ↑(r+k+d.natAbs+2)
  let p := i - 12*((i + o - b).toNat + (i+m-B).toNat : Nat)
  have hp : p+o ≤ b := by unfold p; omega
  have hi : p+m ≤ B := by unfold p; omega
  have law : Law C k d g (pat f j) i := by
    apply move_law hg (hb _ hp)
    intro u _ hu
    rw [show p+o+u=p+u+o by omega,ht _ (by unfold m at hi; omega)]
    apply pat_eq; unfold p; omega
  have ev (u : Int) : evol (pat f j) k u = pat f (j-k) (u-k) := by
    rw [← pat_frame f h16]
    unfold frame
    rw [show u-k+(k:Int)=u by omega]
  unfold Law readAt at *
  rw [ev, ev, show i+d+1-(k:Int)=i+d-k+1 by omega] at law
  exact law

/-! ## Equal observations with different futures -/

private def tab (a b c d : Bool) : Code :=
  fun l r => if l then (if r then d else c) else (if r then b else a)

private theorem table (C : Code) :
    C = tab (C false false) (C false true) (C true false) (C true true) := by
  funext l r; cases l <;> cases r <;> rfl

private def Clash (f : Bool) (k : Nat) (C : Code) (j l : Nat) (s t : Int) :=
  (∀ u : Fin 12, readAt C (pat f j) (s+u.val) = readAt C (pat f l) (t+u.val)) ∧
    readAt C (pat f (j-k)) s ≠ readAt C (pat f (l-k)) t

private instance (f : Bool) (k : Nat) (C : Code) (j l : Nat) (s t : Int) : Decidable (Clash f k C j l s t) := by
  unfold Clash; infer_instance

private theorem read_eq (f : Bool) (C : Code) (j : Nat) {i u : Int} (e : i%12 = u%12) :
    readAt C (pat f j) i = readAt C (pat f j) u := by
  unfold readAt
  rw [pat_eq f j e, pat_eq f j (u:=i+1) (v:=u+1) (by omega)]

private theorem no_clash {f : Bool} {k : Nat} {C : Code} {g : Row → Bool} {d : Int} (m : Model f C k d g)
    {j l : Nat} (hj : 1 ≤ j) (hj' : j ≤ 16) (hl : 1 ≤ l) (hl' : l ≤ 16)
    (s t : Int) : ¬ Clash f k C j l s t := by
  rintro ⟨same,diff⟩
  have e : (fun u => readAt C (pat f j) (s-d+k+u)) =
      (fun u => readAt C (pat f l) (t-d+k+u)) := by
    funext u
    let v := phase (-d+k+u)
    have hv : (v.val : Int) = (-d+k+u)%12 := by unfold v phase; simp; omega
    rw [read_eq f C j (i:=s-d+k+u) (u:=s+v.val) (by omega),
        read_eq f C l (i:=t-d+k+u) (u:=t+v.val) (by omega)]
    exact same v
  have h := (m j hj hj' (s-d+k)).trans ((congrArg g e).trans (m l hl hl' (t-d+k)).symm)
  rw [show s-d+k+d-(↑k:Int)=s by omega,show t-d+k+d-(↑k:Int)=t by omega] at h
  exact diff h


/-- The cases still possible for a genuine reading under this test.
For k from 8 to 12 only XOR and its complement remain, plus directed
transitions at k = 8. At k = 13 we still exclude AND and NAND. -/
def Remaining (C : Code) (k : Nat) : Prop :=
  8 ≤ k ∧
  (13 ≤ k ∨ (C false false = C true true ∧ (k = 8 ∨ C false true = C true false))) ∧
  (14 ≤ k ∨ C false false ≠ C false true ∨ C false false ≠ C true false)

private instance (C : Code) (k : Nat) : Decidable (Remaining C k) := by
  unfold Remaining; infer_instance

/- Witnesses are (layer, layer, site, site). Select the exceptional input
pair up to color reversal, or use the last line for parity. Only a proof
of the clash below is used, so unused hints may be arbitrary. -/
private def hint (f : Bool) (C : Code) (k : Nat) : Nat × Nat × Nat × Nat :=
  let a := C false false
  let b := C false true
  let c := C true false
  let d := C true true
  let ws :=
    if a != b && a != c && a != d then
      if f then
        [(3,1,1,1), (3,1,0,0), (5,1,1,1), (5,1,0,0), (7,4,1,3), (7,4,0,2),
         (8,6,0,5), (9,6,0,1), (15,14,0,7), (15,14,4,11), (15,14,0,7), (15,14,2,9)]
      else
        [(3,1,1,1), (3,1,0,0), (5,1,1,1), (5,1,0,0), (7,4,1,3), (7,4,0,2),
         (9,1,1,1), (9,1,0,0), (11,1,1,1), (11,1,0,0), (13,1,1,1), (13,1,0,0)]
    else if d != a && d != b && d != c then
      if f then
        [(4,2,1,1), (7,5,0,5), (4,2,0,0), (7,5,1,6), (9,6,0,3), (7,5,0,5),
         (10,6,0,1), (9,6,0,3), (10,6,0,1), (14,13,2,9), (14,13,0,7), (14,13,0,7),
         (14,13,0,7)]
      else
        [(4,2,1,1), (7,5,0,5), (4,2,0,0), (7,5,1,6), (8,2,0,0), (7,5,0,5),
         (8,2,0,0), (16,15,0,6), (10,2,0,0), (16,15,0,6), (12,2,0,0), (16,15,0,6),
         (16,15,0,6)]
    else if b != a && b != c && b != d then
      if f then
        [(3,2,1,3), (6,4,3,3), (5,4,1,6), (6,4,1,1), (8,7,1,4), (8,7,1,4),
         (9,2,1,2), (0,0,0,0), (16,4,5,7), (16,4,1,3), (16,4,2,4), (16,4,1,3)]
      else
        [(3,2,1,3), (6,4,3,3), (5,4,1,6), (6,4,1,1), (8,7,0,4), (8,7,1,5),
         (9,7,1,4), (0,0,0,0), (11,10,1,0), (14,12,3,3), (13,12,1,0), (14,12,1,1)]
    else if c != a && c != b && c != d then
      if f then
        [(3,2,2,3), (6,2,2,2), (5,4,2,3), (6,2,2,2), (8,7,0,2), (8,7,2,4),
         (9,4,2,2), (0,0,0,0), (13,2,2,2), (13,2,1,1), (13,2,2,2), (15,4,1,4)]
      else
        [(3,2,2,3), (6,2,2,2), (5,4,2,3), (6,2,2,2), (8,7,1,1), (8,7,2,2),
         (9,7,2,3), (0,0,0,0), (11,10,2,3), (14,10,2,2), (13,12,2,3), (14,10,2,2)]
    else
      if f then
        [(3,2,1,1), (9,6,3,8), (5,4,1,1), (9,6,0,5), (9,6,1,6), (9,6,1,6),
         (9,6,1,6)]
      else
        [(3,2,1,1), (9,8,1,1), (5,4,1,1), (11,10,1,1), (9,8,3,3), (13,12,1,1),
         (9,8,1,1)]

  ws[k-1]?.getD (0,0,0,0)

private def Hit (f : Bool) (C : Code) (k : Nat) : Prop :=
  let w := hint f C k
  1 ≤ w.1 ∧ w.1 ≤ 16 ∧ 1 ≤ w.2.1 ∧ w.2.1 ≤ 16 ∧
    Clash f k C w.1 w.2.1 w.2.2.1 w.2.2.2

private instance (f : Bool) (C : Code) (k : Nat) : Decidable (Hit f C k) := by
  unfold Hit; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem check_hits : ∀ f a b c d : Bool, ∀ n : Fin 13,
    let P := tab a b c d
    (∃ z : Bool, ∀ u v : Bool, P u v = z) ∨
    (∃ e : Bool, (∀ u v : Bool, P u v = xor u e) ∨ (∀ u v : Bool, P u v = xor v e)) ∨
    Remaining P (n.val+1) ∨ Hit f P (n.val+1) := by
  decide +kernel

/-- Necessary conditions at every radius, with an arbitrary spatial drift.
In particular indicators of 00 fail through lag 12, indicators of 11 through
13, and indicators of 01 and 10 through 12 except possibly 8. -/
theorem lag_restriction {x : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hk : 0 < k) (hg : Local g r)
    (h : Works x L R a q T D r C k d g) :
    Constant C ∨ (∃ e, Pick C e) ∨ Remaining C k := by
  by_cases big : 14 ≤ k
  · exact .inr (.inr ⟨by omega,.inl (by omega),.inl big⟩)
  obtain ⟨f,m⟩ := model s hg h
  have he := check_hits f (C false false) (C false true) (C true false) (C true true)
    ⟨k-1,by omega⟩
  dsimp only at he
  rw [← table C,show k-1+1=k by omega] at he
  rcases he with hc|hp|hr|⟨hj,hj',hl,hl',cl⟩
  · exact .inl hc
  · exact .inr (.inl hp)
  · exact .inr (.inr hr)
  · exact absurd cl (no_clash m hj hj' hl hl' _ _)

/-- A Boolean reading depending on both adjacent bits cannot have any
finite-radius update at any of the first seven lags. -/
theorem through_seven {x : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hk : 0 < k) (hk' : k ≤ 7)
    (hg : Local g r) (h : Works x L R a q T D r C k d g) :
    Constant C ∨ ∃ e, Pick C e := by
  rcases lag_restriction s hk hg h with hc|hp|⟨h8,_⟩
  · exact .inl hc
  · exact .inr hp
  · omega

/-! ## A sufficient pattern for every lag

A local limit may use any ages, with no phase or margin test. Only the
distance west of the right tip must tend to infinity. -/

def Occurs (x : Row) (R : Int) (y : Row) :=
  ∀ n : Nat, ∃ (t : Nat) (p : Int), p+n < R ∧
    ∀ i : Int, -(n : Int) ≤ i → i ≤ n → frame x t (p+i) = y i

private theorem next_occurs {x y : Row} {R : Int} (h : Occurs x R y) :
    Occurs x R (A y) := by
  intro n
  obtain ⟨t,p,hp,hc⟩ := h (n+2)
  refine ⟨t+1,p,by omega,fun i lo hi => ?_⟩
  rw [step]
  simp only [A, Int.add_assoc, hc i (by omega) (by omega),
    hc (i+1) (by omega) (by omega), hc (i+2) (by omega) (by omega)]

private def Starts (y : Row) (e : Int) :=
  y e = true ∧ ∀ i, i < e → y i = false

private theorem front {y : Row} {e : Int} (h : Starts y e) (n : Nat) :
    Starts (frame y n) (e-2*n) := by
  induction n with
  | zero => simpa [show frame y 0 = y by funext i; simp [frame,evol]] using h
  | succ n ih =>
    rw [step]
    constructor
    · simp only [A,rule,show e-2*↑(n+1)+2=e-2*n by omega,ih.1,ih.2 (e-2*↑(n+1)) (by omega),
        Bool.or_true, Bool.false_xor]
    · intro i hi
      simp [A,rule,ih.2 i (by omega),ih.2 (i+1) (by omega),ih.2 (i+2) (by omega)]

private theorem east_cone {x y : Row} (t : Nat) (i j : Int)
    (h : ∀ u : Int, 0 ≤ u → u ≤ 2*t → x (i+u) = y (j+u)) :
    frame x t i = frame y t j := by
  induction t generalizing i j with
  | zero => simpa [frame,evol] using h 0 (by omega) (by omega)
  | succ t ih =>
    rw [step,step]
    unfold A
    congr 1
    · exact ih i j (fun u lo hi => h u lo (by omega))
    · apply ih; intro u lo hi
      rw [Int.add_assoc,Int.add_assoc j]
      exact h _ (by omega) (by omega)
    · apply ih; intro u lo hi
      rw [Int.add_assoc,Int.add_assoc j]
      exact h _ (by omega) (by omega)

private theorem last_black {y : Row} {i b : Int} (h : y i = true)
    (hw : ∀ j, b < j → y j = false) : ∃ j, EndAt y j := by
  have go (n : Nat) (hn : b ≤ i+n) : ∃ j, EndAt y j := by
    induction n generalizing b with
    | zero => exact ⟨i,h,fun j hj => hw _ (by omega)⟩
    | succ n ih =>
      cases hb : y b with
      | true => exact ⟨b,hb,hw⟩
      | false =>
        apply ih (b:=b-1) _ (by omega)
        intro j hj
        by_cases e : j = b
        · rwa [e]
        exact hw _ (by omega)
  exact go (b-i).toNat (by omega)

/-- Even a window that occurs in the white gap can be copied with an
intervening black site. Let the window return while the tip advances
into the gap. -/
private theorem anchored {x y : Row} {L R : Int} (s : Seed x L R)
    (h : Occurs x R y) (hy : ∃ j, y j = true) (l u : Int) :
    ∃ (t : Nat) (p b : Int), p+u < b ∧ b < R ∧ frame x t b = true ∧
      ∀ i : Int, l ≤ i → i ≤ u → frame x t (p+i) = y i := by
  by_cases e : ∃ j, u < j ∧ y j = true
  · obtain ⟨j,hj,hb⟩ := e
    obtain ⟨t,p,hp,hc⟩ := h (l.natAbs+j.natAbs)
    exact ⟨t,p,p+j,by omega,by omega,(hc j (by omega) (by omega)).trans hb,
      fun i lo hi => hc _ (by omega) (by omega)⟩
  obtain ⟨i,hi⟩ := hy
  obtain ⟨r,hr⟩ := last_black (b:=u) hi (fun j hj => by
    cases he : y j with
    | false => rfl
    | true => exact absurd ⟨j,hj,he⟩ e)
  obtain ⟨m,hm,_,ret⟩ := copy_prefix (x:=y) (R:=r)
    ⟨hr,0,by funext i; simp [frame,evol]⟩ 0 0 1 l
  obtain ⟨t,p,hp,hc⟩ := h (l.natAbs+u.natAbs+2*m)
  by_cases a : ∃ b, p+u < b ∧ b < R ∧ frame x t b = true
  · obtain ⟨b,lo,hi,hb⟩ := a
    exact ⟨t,p,b,lo,hi,hb,fun j jl ju => hc _ (by omega) (by omega)⟩
  refine ⟨t+m,p,R-2*m,by omega,by omega,?_,?_⟩
  · let tip : Row := fun j => decide (j=R)
    have ht : Starts tip R := ⟨by simp [tip],fun j hj => by simp [tip,show j ≠ R by omega]⟩
    rw [add_frame]
    refine (east_cone (y:=tip) m _ (R-2*m) ?_).trans (front ht m).1
    intro v lo hi'
    by_cases eq : R-2*m+v=R
    · rw [eq, (end_frame (x:=x) (R:=R) ⟨s.tip,s.east⟩ t).1,ht.1]
    rw [ht.2 _ (by omega)]
    cases he : frame x t (R-2*m+v) with
    | false => rfl
    | true => exact absurd ⟨_,by omega,by omega,he⟩ a
  · intro j jl ju
    rw [add_frame]
    refine (east_cone (y:=y) m _ j ?_).trans (ret j jl)
    intro v lo hi'
    rw [Int.add_assoc]
    exact hc _ (by omega) (by omega)


/-- Transfer from the actual test to every site of any nonzero local
limit. No odd phase, margin or interior marker is needed in Occurs. -/
theorem limit_law {x y : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hg : Local g r)
    (w : Works x L R a q T D r C k d g) (h : Occurs x R y)
    (hy : ∃ j, y j = true) (i : Int) : Law C k d g y i := by
  let m : Int := ↑(r+k+d.natAbs+2)
  obtain ⟨t,p,b,hb,hr,hc,copy⟩ := anchored s h hy (i-m) (i+m+D)
  obtain ⟨v,hv,⟨j,hj⟩,ret⟩ := copy_prefix (x:=x) (R:=R)
    ⟨⟨s.tip,s.east⟩,0,by funext z; simp [frame,evol]⟩
    (a+2*q*t) q (T+(L+D+r-p-i+1).toNat) (p+(i-m))
  have all (z : Int) (hz : p+(i-m) ≤ z) : frame x (v+t) z = frame x t z := by
    rw [add_frame]
    exact east_cone _ _ _ (fun u lo _ => ret _ (by omega))
  have ht : v+t = a+(2*q+1)*(t+j) := by
    rw [hj,Nat.mul_add (2*q+1),Nat.add_mul (2*q) 1 t, Nat.one_mul]
    omega
  have inside : Interior x L R D r (v+t) (p+i+((v+t : Nat) : Int)) :=
    ⟨by omega,b+((v+t : Nat) : Int),by unfold m at hb; omega,by omega,
      (all b (by unfold m at *; omega)).trans hc⟩
  apply move_law hg (w _ (by omega) ⟨_,ht⟩ _ inside)
  intro u lo hi
  rw [show p+i+((v+t : Nat) : Int)+u=p+(i+u)+((v+t : Nat) : Int) by omega]
  exact (all _ (by unfold m; omega)).trans (copy _ (by unfold m; omega) (by unfold m; omega))

private theorem compare_limits {x y z : Row} {L R d : Int} {a q T D r k : Nat}
    {C : Code} {g : Row → Bool} (s : Seed x L R) (hg : Local g r)
    (w : Works x L R a q T D r C k d g)
    (oy : Occurs x R y) (hy : ∃ j, y j = true)
    (oz : Occurs x R z) (hz : ∃ j, z j = true) (i j : Int)
    (eq : ∀ u : Int, readAt C y (i+u) = readAt C z (j+u)) :
    readAt C (frame y k) i = readAt C (frame z k) j := by
  have same : (fun u => readAt C y (i+k-d+u)) =
      (fun u => readAt C z (j+k-d+u)) := by
    funext u
    rw [show i+k-d+u=i+(k-d+u) by omega,show j+k-d+u=j+(k-d+u) by omega]
    exact eq _
  have e := (limit_law s hg w oy hy (i+k-d)).trans ((congrArg g same).trans
    (limit_law s hg w oz hz (j+k-d)).symm)
  rw [Int.sub_add_cancel, Int.sub_add_cancel] at e
  unfold readAt frame
  rw [show i+1+k=i+k+1 by omega, show j+1+k=j+k+1 by omega]
  exact e

private theorem second {y : Row} {i : Int} (h : Starts y i) (n : Nat) (hn : 1 ≤ n) :
    frame y n (i-2*n+1) = true := by
  cases n with
  | zero => omega
  | succ n =>
    have e := front h n
    rw [step,show i-2*↑(n+1)+1=i-2*n-1 by omega]
    simp [A, rule, e.2 (i-2*n-1) (by omega), e.1]

private theorem third {y : Row} {i : Int} (h : Starts y i) (n : Nat) (hn : 2 ≤ n) :
    frame y n (i-2*n+2) = false := by
  cases n with
  | zero => omega
  | succ n =>
    rw [step,show i-2*↑(n+1)+2=i-2*n by omega]
    simp [A, rule, (front h n).1, second h n (by omega)]


/- Write B for the complement of H. B has no consecutive black cells.
Each premise is equality of reports on B or H, possibly shifted by one.
Its conclusion tests the same reports at the advancing western edge. -/
private theorem five (C : Code)
    (h00 : (∀ a b : Bool, (a && b) = false → C (!a) (!b) = C true true) →
      C false false = C false true)
    (h11 : (∀ a b : Bool, (a && b) = false → C a b = C false false) →
      C true true = C false true)
    (h01 : (∀ a b c : Bool, (a && b) = false → (b && c) = false →
      C a b = C (!b) (!c)) → C false true = C false false)
    (h10 : (∀ a b c : Bool, (a && b) = false → (b && c) = false →
      C b c = C (!a) (!b)) → C true false = C false false)
    (hx : (∀ a b : Bool, (a && b) = false → C a b = C (!a) (!b)) →
      C false true = C false false) :
    Constant C ∨ ∃ f, Pick C f := by
  have cases16 : ∀ a b c d : Bool, let P := tab a b c d
      ((∀ l r : Bool, (l && r) = false → P (!l) (!r) = P true true) → a = b) →
      ((∀ l r : Bool, (l && r) = false → P l r = P false false) → d = b) →
      ((∀ l r s : Bool, (l && r) = false → (r && s) = false →
        P l r = P (!r) (!s)) → b = a) →
      ((∀ l r s : Bool, (l && r) = false → (r && s) = false →
        P r s = P (!l) (!r)) → c = a) →
      ((∀ l r : Bool, (l && r) = false → P l r = P (!l) (!r)) → b = a) →
      (∃ z : Bool, ∀ u v : Bool, P u v = z) ∨
      (∃ f : Bool, (∀ u v : Bool, P u v = xor u f) ∨ (∀ u v : Bool, P u v = xor v f)) :=
    by decide +kernel
  have e := cases16 (C false false) (C false true) (C true false) (C true true)
  dsimp only at e
  rw [← table C] at e
  exact e h00 h11 h01 h10 hx

/-- All lags at all radii follow if a local limit has a first white
cell and no adjacent whites. The entire eastern side may be irregular.
The existence of such a limit on the singleton is open. -/
theorem isolated_whites {x H : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hk : 0 < k) (hg : Local g r)
    (w : Works x L R a q T D r C k d g)
    (oh : Occurs x R H) (h0 : H 0 = false) (hw : ∀ i, i < 0 → H i = true)
    (he : ∀ i, (H i || H (i+1)) = true) :
    Constant C ∨ ∃ f, Pick C f := by
  by_cases small : k ≤ 7
  · exact through_seven s hk small hg w
  let B : Row := A H
  have neg (i : Int) : B i = !H i := by
    simp [B,A,rule,show i+2=i+1+1 by omega,he (i+1)]
  have flip (i : Int) : H i = !B i := by rw [neg, Bool.not_not]
  have iso (i : Int) : (B i && B (i+1)) = false := by
    rw [neg,neg]
    exact (show ∀ a b : Bool, (a || b) = true → (!a && !b) = false by decide) _ _ (he i)
  have start : Starts B 0 := by
    constructor
    · rw [neg,h0]; rfl
    · intro i hi; rw [neg,hw i hi]; rfl
  have ob : Occurs x R B := next_occurs oh
  have bh : ∃ j, H j = true := ⟨-1,hw _ (by decide)⟩
  have bb : ∃ j, B j = true := ⟨0,start.1⟩
  let e : Int := 0-2*k
  have eb : Starts (frame B k) e := front start _
  have eb1 : frame B k (e+1) = true := second start _ hk
  have eb2 : frame B k (e+2) = false := third start _ (by omega)
  have back : frame H k = frame B (k-1) := by
    have eq := add_frame H 1 (k-1)
    rw [show 1+(k-1)=k by omega,step,show frame H 0=H by funext i; simp [frame,evol]] at eq
    exact eq
  have eh : Starts (frame H k) (e+2) := by
    rw [back,show e+2=0-2*↑(k-1) by unfold e; omega]
    exact front start _
  have hm := eh.2 (e-1) (by omega)
  have hz := eh.2 e (by omega)
  have hp := eh.2 (e+1) (by omega)
  have bm := eb.2 (e-1) (by omega)
  apply five
  · intro eq
    have t := compare_limits s hg w oh bh oh bh e (e+1) (by
      intro u; unfold readAt
      simp only [flip]
      exact (eq _ _ (iso _)).trans (eq _ _ (iso _)).symm)
    simpa only [readAt,show e+1+1=e+2 by omega,hz,hp,eh.1] using t
  · intro eq
    have t := compare_limits s hg w ob bb ob bb e (e-1) (by
      intro u; exact (eq _ _ (iso _)).trans (eq _ _ (iso _)).symm)
    simpa only [readAt,Int.sub_add_cancel,bm,eb.1,eb1] using t
  · intro eq
    have t := compare_limits s hg w ob bb oh bh (e-1) e (by
      intro u; unfold readAt
      rw [show e+u=e-1+u+1 by omega,flip,flip]
      exact eq _ _ _ (iso _) (iso _))
    simpa only [readAt,Int.sub_add_cancel,bm,eb.1,hz,hp] using t
  · intro eq
    have t := compare_limits s hg w ob bb oh bh (e+1) e (by
      intro u; unfold readAt
      rw [show e+1+u=e+u+1 by omega,flip,flip]
      exact eq _ _ _ (iso _) (iso _))
    simpa only [readAt,show e+1+1=e+2 by omega,eb1,eb2,hz,hp] using t
  · intro eq
    have t := compare_limits s hg w ob bb oh bh (e-1) (e-1) (by
      intro u; unfold readAt; rw [flip,flip]; exact eq _ _ (iso _))
    simpa only [readAt,Int.sub_add_cancel,bm,eb.1,hm,hz] using t


/-- In particular it suffices that arbitrarily long solid black intervals
with just one central white occur anywhere in the ordinary diagram. -/
theorem one_hole {x : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hk : 0 < k) (hg : Local g r)
    (w : Works x L R a q T D r C k d g)
    (holes : ∀ n : Nat, ∃ (t : Nat) (i : Int), evol x t i = false ∧
      ∀ j : Int, -(n : Int) ≤ j → j ≤ n → j ≠ 0 → evol x t (i+j) = true) :
    Constant C ∨ ∃ f, Pick C f := by
  let H : Row := fun j => decide (j ≠ 0)
  apply isolated_whites (H:=H) s hk hg w _ (by decide)
  · intro i hi; simp [H,show i ≠ 0 by omega]
  · intro i
    by_cases e : i=0
    · subst i; decide
    · simp [H,e]
  · intro n
    obtain ⟨t,i,white,black⟩ := holes (n+1)
    refine ⟨t,i-t,?_,?_⟩
    · apply Classical.byContradiction
      intro hn
      have e := (end_frame (x:=x) (R:=R) ⟨s.tip,s.east⟩ t).2
        (i-t+(n+1:Nat)) (by omega)
      unfold frame at e
      rw [show i-t+↑(n+1)+t=i+↑(n+1) by omega,
        black _ (by omega) (by omega) (by omega)] at e
      contradiction
    · intro j lo hi
      unfold frame
      rw [show i-t+j+t=i+j by omega]
      by_cases e : j=0
      · simp [e,white,H]
      · simp [H,e,black _ (by omega) (by omega) e]


end Ruliology.CellularAutomata.Rule30PairAncestry
