module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Which adjacent-bit observations evolve locally on one finite-seed orbit?

Read a Boolean function of adjacent cells at every site. Test one fixed update only
on late rows in one prescribed odd-modulus progression, arbitrarily far inside the
cone and west of the white gap by the right edge. For every nonempty finite seed:

* `one_tick_iff`: at one tick, allowing any fixed radius, exactly the constants,
  coordinate projections and their complements have an update.
* `elementary_iff`: for a nonconstant reading, allowing any positive time step
  and drift, an elementary update forces a single tick, zero drift, and a projection
  (Rule 30) or flipped projection (Rule 135).

The negative-time right-edge construction is due to Trevor Cappallo. Tigran
Nersissian's deep pair collision concerns AND on the singleton and even permits
age-dependent updates. Dot suggested the one-tick classification. Here we pull
the test back to an infinite chain of ancestors, identify seven periodic tails,
then use their extinction times to treat unbounded time steps and displacements.
The odd modulus includes 1. Testing only a single phase modulo an even time step
is outside the result. No conclusion about periodicity at the fixed center.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PairReadings

open Rule30Jen (rule)
open Rule30Realization (evol)

abbrev Row := Int → Bool
abbrev Code := Bool → Bool → Bool
abbrev ECA := Bool → Bool → Bool → Bool

def readAt (C : Code) (x : Row) (i : Int) := C (x i) (x (i+1))

/-- A nonempty finite seed, with right end R and lower bound L. -/
structure Seed (x : Row) (L R : Int) : Prop where
  tip : x R = true
  east : ∀ i, R < i → x i = false
  west : ∀ i, i < L → x i = false

/-- Test the whole window west of a black cell strictly before the right tip.
This excludes the white gap. The left bound may be taken at the leftmost black. -/
def Interior (x : Row) (L R : Int) (D r t : Nat) (i : Int) :=
  L - t + D < i - r ∧
  ∃ b : Int, i + r + 1 + D < b ∧ b < R + t ∧ evol x t b = true

def Local (g : Row → Bool) (r : Nat) :=
  ∀ u v : Row, (∀ j : Int, -(r : Int) ≤ j → j ≤ r → u j = v j) → g u = g v

def Law (C : Code) (k : Nat) (d : Int) (g : Row → Bool) (z : Row) (i : Int) :=
  readAt C (evol z k) (i+d) = g (fun j => readAt C z (i+j))

/-- The start ages tested are a + (2q+1)n, with an arbitrary onset T. -/
def Works (x : Row) (L R : Int) (a q T D r : Nat) (C : Code) (k : Nat)
    (d : Int) (g : Row → Bool) :=
  ∀ t : Nat, T ≤ t → (∃ n : Nat, t = a + (2*q+1)*n) →
    ∀ i : Int, Interior x L R D r t i → Law C k d g (evol x t) i

def elementary (G : ECA) (z : Row) := G (z (-1)) (z 0) (z 1)

def Constant (C : Code) := ∃ b, ∀ l r, C l r = b
def Pick (C : Code) (flip : Bool) :=
  (∀ l r, C l r = xor l flip) ∨ (∀ l r, C l r = xor r flip)

def conjugate (f : Bool) : ECA := fun a b c =>
  xor (rule (xor a f) (xor b f) (xor c f)) f

/-! ## Local dependence and the frame travelling with the right edge -/

private theorem cone {x y : Row} (t : Nat) (i j : Int)
    (h : ∀ u : Int, -(t : Int) ≤ u → u ≤ t → x (i+u) = y (j+u)) :
    evol x t i = evol y t j := by
  induction t generalizing i j with
  | zero => simpa [evol] using h 0 (by omega) (by omega)
  | succ t ih =>
    rw [evol, evol]
    congr 1
    · apply ih; intro u lo hi
      rw [show i-1+u = i+(u-1) by omega, show j-1+u = j+(u-1) by omega]
      exact h _ (by omega) (by omega)
    · exact ih i j (fun u lo hi => h u (by omega) (by omega))
    · apply ih; intro u lo hi
      rw [show i+1+u = i+(u+1) by omega, show j+1+u = j+(u+1) by omega]
      exact h _ (by omega) (by omega)

private theorem move_law {x y : Row} {i j d : Int} {C : Code} {k r : Nat}
    {g : Row → Bool} (hg : Local g r) (hx : Law C k d g x i)
    (h : ∀ u : Int, -((r+k+d.natAbs+2 : Nat) : Int) ≤ u →
      u ≤ (r+k+d.natAbs+2 : Nat) → x (i+u) = y (j+u)) :
    Law C k d g y j := by
  have e (a b : Int) (ha : a = i+d ∨ a = i+d+1) (hb : b = j+(a-i)) :
      evol x k a = evol y k b := by
    apply cone; intro u lo hi
    rw [show a+u = i+(a-i+u) by omega, show b+u = j+(a-i+u) by omega]
    exact h _ (by omega) (by omega)
  have v := hg (fun u => readAt C x (i+u)) (fun u => readAt C y (j+u)) (by
    intro u lo hi
    simp only [readAt, Int.add_assoc]
    rw [h u (by omega) (by omega), h (u+1) (by omega) (by omega)])
  unfold Law readAt at *
  rw [e (i+d) (j+d) (.inl rfl) (by omega), e (i+d+1) (j+d+1) (.inr rfl) (by omega), v] at hx
  exact hx

private def A (x : Row) (i : Int) := rule (x i) (x (i+1)) (x (i+2))
private def frame (x : Row) (t : Nat) (i : Int) := evol x t (i+t)

private theorem step (x : Row) (t : Nat) : frame x (t+1) = A (frame x t) := by
  funext i
  simp only [frame, evol, A]
  congr 2 <;> omega

private theorem frame_zero (x : Row) : frame x 0 = x := by funext i; simp [frame,evol]

private theorem add_frame (x : Row) (s t : Nat) :
    frame x (s+t) = frame (frame x s) t := by
  induction t with
  | zero => rw [Nat.add_zero, frame_zero]
  | succ t ih => rw [Nat.add_succ, step, ih, step]

private def EndAt (x : Row) (R : Int) := x R = true ∧ ∀ i, R < i → x i = false

private theorem end_frame {x : Row} {R : Int} (h : EndAt x R) (t : Nat) :
    EndAt (frame x t) R := by
  induction t with
  | zero => rw [frame_zero]; exact h
  | succ t ih =>
    rw [step]
    constructor
    · simp [A, rule, ih.1, ih.2 (R+1) (by omega), ih.2 (R+2) (by omega)]
    · intro i hi
      simp [A, rule, ih.2 i hi, ih.2 (i+1) (by omega), ih.2 (i+2) (by omega)]

private theorem prefix_period {x : Row} {R : Int} (h : EndAt x R) (n : Nat) :
    ∃ m : Nat, ∀ t : Nat, ∀ i : Int, R - n ≤ i →
      frame x (t + 2^m) i = frame x t i := by
  induction n with
  | zero =>
    refine ⟨0, fun t i hi => ?_⟩
    by_cases e : i = R
    · subst i; exact (end_frame h _).1.trans (end_frame h _).1.symm
    · exact ((end_frame h _).2 i (by omega)).trans ((end_frame h _).2 i (by omega)).symm
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    let p := 2^m
    refine ⟨m+1, fun t i hi => ?_⟩
    have delta (s : Nat) :
        xor (frame x (s+p) i) (frame x s i) = xor (frame x p i) (frame x 0 i) := by
      induction s with
      | zero => simp
      | succ s hs =>
        rw [show s+1+p = s+p+1 by omega, step, step]
        unfold A rule
        rw [hm s (i+1) (by omega), hm s (i+2) (by omega)]
        rw [← hs]
        generalize (frame x s (i+1) || frame x s (i+2)) = b
        change xor (xor (frame x (s+p) i) b) (xor (frame x s i) b) = _
        cases b <;> cases frame x (s+p) i <;> cases frame x s i <;> rfl
    have e := (delta (t+p)).trans (delta t).symm
    rw [show t + 2^(m+1) = t+p+p by rw [Nat.pow_succ]; unfold p; omega]
    exact (show ∀ a b c : Bool, xor a b = xor b c → a = c by decide) _ _ _ e

private theorem progression (a q n T m : Nat) :
    ∃ t u : Nat, T ≤ t ∧ (∃ j : Nat, t = a+(2*q+1)*j) ∧ t+n = 2^m * u := by
  induction m with
  | zero =>
    have h := Nat.le_mul_of_pos_left T (show 0 < 2*q+1 by omega)
    exact ⟨a+(2*q+1)*T, a+(2*q+1)*T+n, by omega, ⟨T,rfl⟩, by simp⟩
  | succ m ih =>
    obtain ⟨t,u,ht,⟨j,hj⟩,e⟩ := ih
    by_cases h : u % 2 = 0
    · refine ⟨t,u/2,ht,⟨j,hj⟩,?_⟩
      rw [e, Nat.pow_succ, Nat.mul_assoc, show 2*(u/2)=u by omega]
    · refine ⟨t+(2*q+1)*2^m,(u+(2*q+1))/2,by omega,⟨j+2^m,?_⟩,?_⟩
      · rw [Nat.mul_add (2*q+1) j, ← Nat.add_assoc, hj]
      · rw [Nat.pow_succ, Nat.mul_assoc, show 2*((u+(2*q+1))/2)=u+(2*q+1) by omega,
          Nat.mul_add, ← e, Nat.mul_comm (2*q+1)]
        omega

/-! ## The past of a finite seed -/

private def Anc (x : Row) (R : Int) (y : Row) :=
  EndAt y R ∧ ∃ n, frame y n = x

private theorem copy_prefix {x y : Row} {R : Int} (hy : Anc x R y)
    (a q T : Nat) (b : Int) :
    ∃ t : Nat, T ≤ t ∧ (∃ j : Nat, t = a+(2*q+1)*j) ∧
      ∀ i, b ≤ i → frame x t i = y i := by
  obtain ⟨h,n,rfl⟩ := hy
  obtain ⟨m,hm⟩ := prefix_period h (R-b).toNat
  obtain ⟨t,u,ht,hj,hu⟩ := progression a q n T m
  refine ⟨t,ht,hj, fun i hi => ?_⟩
  rw [← add_frame, Nat.add_comm, hu]
  clear hu
  induction u with
  | zero => rw [Nat.mul_zero, frame_zero]
  | succ u ih => rw [Nat.mul_succ, hm _ i (by omega), ih]

private def undo (y : Row) (R : Int) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 =>
    let v := undo y R n
    (rule (y (R-n)) v.1 v.2, v.1)

private def before (y : Row) (R : Int) (i : Int) :=
  (undo y R (R+1-i).toNat).1

private theorem before_ok {y : Row} {R : Int} (h : EndAt y R) :
    EndAt (before y R) R ∧ A (before y R) = y := by
  have z (i : Int) (hi : R < i) : before y R i = false := by
    rw [before, show (R+1-i).toNat = 0 by omega]; rfl
  refine ⟨⟨?_,z⟩,?_⟩
  · rw [before, show (R+1-R).toNat = 0+1 by omega, undo, undo]
    simp [h.1, rule]
  · funext i
    by_cases e : R < i
    · simp [A, z i e, z (i+1) (by omega), z (i+2) (by omega), h.2 i e, rule]
    let n := (R-i).toNat
    have aux (m : Nat) : (undo y R m).2 = (undo y R (m-1)).1 := by
      cases m <;> rfl
    unfold A before
    rw [show (R+1-i).toNat=n+1 by omega, show (R+1-(i+1)).toNat=n by omega,
      show (R+1-(i+2)).toNat=n-1 by omega, undo, ← aux, show R-(n : Int) = i by omega]
    exact (show ∀ a b c : Bool, rule (rule a b c) b c = a by decide) _ _ _

private theorem earlier {x y : Row} {R : Int} (h : Anc x R y) :
    ∃ z, Anc x R z ∧ A z = y := by
  obtain ⟨he,n,hn⟩ := h
  obtain ⟨hb,ha⟩ := before_ok he
  refine ⟨_,⟨hb,1+n,?_⟩,ha⟩
  rw [add_frame, show frame (before y R) 1 = y by rw [step, frame_zero, ha], hn]

private def Solid (x : Row) (b : Bool) := ∃ l : Int, ∀ i, i ≤ l → x i = b
private def Live (x : Row) := ∀ l : Int, ∃ i, i ≤ l ∧ x i = true

private theorem black_or_shorter {y : Row} {l : Int} (h : ∀ i, i ≤ l → A y i = false) :
    Solid y true ∨ ∀ i, i ≤ l+2 → y i = false := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn i hi
  have back (j : Int) (hj : j ≤ l) (hb : y (j+1) = true ∨ y (j+2) = true) :
      y j = true := by
    have hh := h j hj
    unfold A rule at hh
    rcases hb with e | e <;> simp [e] at hh <;> exact hh
  cases he : y i with
  | false => rfl
  | true =>
    exfalso
    apply hn
    have all (n : Nat) : y (i-2-n) = true := by
      induction n with
      | zero => apply back _ (by omega); right; rwa [show i-2-(0:Nat)+2=i by omega]
      | succ n ih =>
        apply back _ (by omega); left; rwa [show i-2-(↑(n+1) : Int)+1=i-2-n by omega]
    refine ⟨i-2,fun j hj => ?_⟩
    simpa only [show i-2-((i-2-j).toNat : Int)=j by omega] using all (i-2-j).toNat

private theorem first_black {x : Row} {L R : Int} (s : Seed x L R) :
    ∃ y, Anc x R y ∧ Solid y true := by
  apply Classical.byContradiction
  intro no
  have shorter (n : Nat) : ∃ y, Anc x R y ∧ ∀ i : Int, i ≤ L-1+n → y i = false := by
    induction n with
    | zero => exact ⟨x,⟨⟨s.tip,s.east⟩,0,frame_zero x⟩,fun i hi => s.west i (by omega)⟩
    | succ n ih =>
      obtain ⟨y,hy,h⟩ := ih
      obtain ⟨z,hz,he⟩ := earlier hy
      rcases black_or_shorter (y:=z) (l:=L-1+n) (by rw [he]; exact h) with hb|hw
      · exact absurd ⟨z,hz,hb⟩ no
      · exact ⟨z,hz,fun i hi => hw i (by omega)⟩
  obtain ⟨y,hy,h⟩ := shorter (R-L+1).toNat
  have e := h R (by omega)
  rw [hy.1.1] at e
  contradiction

private theorem live_back {x : Row} (h : Live (A x)) : Live x := by
  intro l
  obtain ⟨i,hi,e⟩ := h (l-2)
  by_cases a : x i = true
  · exact ⟨i,by omega,a⟩
  by_cases b : x (i+1) = true
  · exact ⟨i+1,by omega,b⟩
  exact ⟨i+2,by omega,by simpa [A, rule, a, b] using e⟩

private def Layers (x : Row) (R : Int) (Y : Nat → Row) :=
  Solid (Y 0) true ∧ (∀ j, A (Y (j+1)) = Y j) ∧ ∀ j, Anc x R (Y j) ∧ Live (Y j)

private theorem get_layers {x : Row} {L R : Int} (s : Seed x L R) :
    ∃ Y, Layers x R Y := by
  obtain ⟨y,hy,l,hl⟩ := first_black s
  let Y : Nat → Row := Nat.rec y (fun _ z => before z R)
  have all (j : Nat) : Anc x R (Y j) ∧ Live (Y j) := by
    induction j with
    | zero => exact ⟨hy,fun b => ⟨min l b,by omega,hl _ (by omega)⟩⟩
    | succ j ih =>
      obtain ⟨he,n,hn⟩ := ih.1
      obtain ⟨hb,ha⟩ := before_ok he
      refine ⟨⟨hb,1+n,?_⟩,live_back (by change Live (A (before (Y j) R)); rw [ha]; exact ih.2)⟩
      rw [add_frame, show frame (Y (j+1)) 1 = Y j by rw [step, frame_zero]; exact ha, hn]
  exact ⟨Y,⟨l,hl⟩,fun j => (before_ok (all j).1.1).2,all⟩

/-- Pull the proposed update back to the western tail of every live ancestor. -/
private theorem pull {x y : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (hg : Local g r) (h : Works x L R a q T D r C k d g)
    (hy : Anc x R y) (hl : Live y) :
    ∃ b : Int, ∀ i, i ≤ b → Law C k d g y i := by
  obtain ⟨B,hB,eB⟩ := hl (R-1)
  refine ⟨B-r-2-D, fun i hi => ?_⟩
  let m := r+k+d.natAbs+2
  obtain ⟨t,ht,hj,copy⟩ := copy_prefix hy a q (T+(L+D-i+r+1).toNat) (i-m)
  have inside : Interior x L R D r t (i+t) :=
    ⟨by omega,B+t,by omega,by omega,(copy B (by omega)).trans eB⟩
  apply move_law hg (h t (by omega) hj _ inside)
  intro u lo _
  rw [show i+t+u=i+u+t by omega]
  exact copy (i+u) (by unfold m; omega)


/-! ## Seven periodic tails

The bit with index zero is the westernmost bit of a six-site word. Choose
rotations so that one moving-frame step drops the index by one. -/

private def phase (i : Int) : Fin 6 := ⟨(i%6).toNat, by omega⟩
private def bits (j : Nat) : Nat := [0,63,36,27,34,29,38,56][j]?.getD 0
private def pat (j : Nat) (i : Int) := (bits j).testBit (phase i).val
private theorem phase_eq {u v : Int} (h : u%6 = v%6) : phase u = phase v := by
  simp [phase,h]

private theorem pat_eq (j : Nat) {u v : Int} (h : u%6 = v%6) :
    pat j u = pat j v := by unfold pat; rw [phase_eq h]

private theorem pat_step {j : Nat} (hj : j < 7) : A (pat (j+1)) = pat j := by
  have small : ∀ l : Fin 7, ∀ u : Fin 6,
      A (pat (l.val+1)) u.val = pat l.val u.val := by decide +kernel
  funext i
  have e := small ⟨j,hj⟩ (phase i)
  change A (pat (j+1)) (↑(phase i).val) = pat j (↑(phase i).val) at e
  unfold A at *
  have h : ((phase i).val : Int) = i%6 := by unfold phase; simp; omega
  rw [pat_eq (j+1) (u:=i) (v:=↑(phase i).val) (by omega),
      pat_eq (j+1) (u:=i+1) (v:=↑(phase i).val+1) (by omega),
      pat_eq (j+1) (u:=i+2) (v:=↑(phase i).val+2) (by omega),
      pat_eq j (u:=i) (v:=↑(phase i).val) (by omega)]
  exact e

private theorem pat_frame {j : Nat} (hj : j ≤ 7) (k : Nat) :
    frame (pat j) k = pat (j-k) := by
  induction k with
  | zero => exact frame_zero _
  | succ k ih =>
    rw [step, ih]
    by_cases h : k < j
    · rw [show j-k = j-(k+1)+1 by omega, pat_step (by omega)]
    · rw [show j-k=0 by omega, show j-(k+1)=0 by omega]
      funext i
      simp [A,pat,bits,rule]

private def Tail (y : Row) (j : Nat) :=
  ∃ o B : Int, ∀ i, i ≤ B → y (i+o) = pat j i

private def scan (j : Nat) (a b : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | n+1 =>
    let v := scan j a b n
    (rule (pat j (-(n : Int))) v.1 v.2, v.1)

/-- For each input phase zero, all four possible incoming pairs reach
the aligned parent cycle after two laps, up to rotation of the parent. -/
private theorem scan_table : ∀ j : Fin 6, ∀ a b : Bool, ∃ u : Fin 6,
    scan (j.val+1) a b 12 =
      (pat (j.val+2) (1+(u.val : Int)), pat (j.val+2) (2+(u.val : Int))) ∧
    ∀ i : Fin 6, pat (j.val+1) (i.val+ (u.val : Int)) = pat (j.val+1) i.val := by
  decide +kernel

private theorem inv (z : Row) (i : Int) :
    z i = rule (A z i) (z (i+1)) (z (i+2)) :=
  (show ∀ a b c : Bool, a = rule (rule a b c) b c by decide) _ _ _

private theorem parent {z : Row} {j : Nat} (hj : j < 6) (ht : Tail (A z) (j+1)) :
    Tail z (j+2) := by
  obtain ⟨o,B,h⟩ := ht
  let p := 6*(B/6)
  have inp (n : Nat) : A z (p+o-n) = pat (j+1) (-(n : Int)) := by
    rw [show p+o-n=p-n+o by omega, h _ (by unfold p; omega)]
    apply pat_eq; unfold p; omega
  let a := z (p+o+1)
  let b := z (p+o+2)
  have track (n : Nat) : scan (j+1) a b n =
      (z (p+o-n+1),z (p+o-n+2)) := by
    induction n with
    | zero => simp [scan,a,b]
    | succ n ih =>
      rw [scan, ih, ← inp n, show p+o-↑(n+1)+1=p+o-n by omega,
        show p+o-↑(n+1)+2=p+o-n+1 by omega]
      exact Prod.ext (inv z _).symm rfl
  obtain ⟨u,hu,shift⟩ := scan_table ⟨j,hj⟩ a b
  have align (i : Int) : pat (j+1) (i+u.val) = pat (j+1) i := by
    have hi : ((phase i).val : Int) = i%6 := by unfold phase; simp; omega
    exact (pat_eq _ (v:=(↑(phase i).val : Int)+u.val) (by omega)).trans
      ((shift (phase i)).trans (pat_eq _ (by omega)))
  let w : Row := fun i => pat (j+2) (i-p-o+u.val)
  have agree (i : Int) (hi : i ≤ p+o) : A z i = A w i := by
    have hz := h (i-o) (by unfold p at hi; omega)
    rw [show i-o+o=i by omega] at hz
    have hw := congrFun (pat_step (j:=j+1) (by omega)) (i-p-o+u.val)
    rw [hz, pat_eq (j+1) (u:=i-o) (v:=i-p-o) (by unfold p; omega), ← align, ← hw]
    unfold A w
    rw [show i+1-p-o+u.val=i-p-o+u.val+1 by omega,show i+2-p-o+u.val=i-p-o+u.val+2 by omega]
  have start := (track 12).symm.trans hu
  change (z (p+o-↑(12:Nat)+1), z (p+o-↑(12:Nat)+2)) =
    (pat (j+2) (1+(u.val : Int)),pat (j+2) (2+(u.val : Int))) at start
  have ⟨s1,s2⟩ := Prod.mk.inj start
  let l := p+o-12
  have both (n : Nat) : z (l-n+1) = w (l-n+1) ∧ z (l-n+2) = w (l-n+2) := by
    induction n with
    | zero =>
      rw [show l-↑(0:Nat)=p+o-↑(12:Nat) by unfold l; omega]
      constructor
      · rw [s1]; unfold w; apply pat_eq; omega
      · rw [s2]; unfold w; apply pat_eq; omega
    | succ n ih =>
      rw [show l-↑(n+1)+1=l-n by omega,show l-↑(n+1)+2=l-n+1 by omega]
      refine ⟨?_,ih.1⟩
      rw [inv z (l-n), agree _ (by unfold l; omega), ih.1, ih.2, ← inv]
  refine ⟨p+o-u.val, l-(p+o-u.val),fun i hi => ?_⟩
  let v := i+(p+o-u.val)
  have he := (both (l+1-v).toNat).1
  rw [show l-↑(l+1-v).toNat+1=v by unfold v; omega] at he
  exact he.trans (pat_eq _ (by unfold v; omega))

private theorem tails {x : Row} {R : Int} {Y : Nat → Row} (h : Layers x R Y) :
    ∀ j, j < 7 → Tail (Y j) (j+1) := by
  intro j hj
  induction j with
  | zero =>
    obtain ⟨l,hl⟩ := h.1
    refine ⟨0,l,fun i hi => ?_⟩
    rw [Int.add_zero, hl i hi]
    exact (show ∀ p : Fin 6, true = (bits 1).testBit p.val by decide) (phase i)
  | succ j ih =>
    apply parent (by omega)
    rw [h.2.1]; exact ih (by omega)


private def Model (C : Code) (k : Nat) (d : Int) (g : Row → Bool) :=
  ∀ j : Nat, 1 ≤ j → j ≤ 7 → ∀ i : Int,
    readAt C (pat (j-k)) (i+d-k) = g (fun u => readAt C (pat j) (i+u))

private theorem model {x : Row} {L R d : Int} {a q T D r k : Nat} {C : Code}
    {g : Row → Bool} (s : Seed x L R) (hg : Local g r) (h : Works x L R a q T D r C k d g) :
    Model C k d g := by
  obtain ⟨Y,hY⟩ := get_layers s
  intro j h1 h7 i
  obtain ⟨o,B,ht⟩ := tails hY (j-1) (by omega)
  rw [show j-1+1=j by omega] at ht
  obtain ⟨b,hb⟩ := pull hg h (hY.2.2 (j-1)).1 (hY.2.2 (j-1)).2
  let m : Int := ↑(r+k+d.natAbs+2)
  let p := i - 6*((i + o - b).toNat + (i+m-B).toNat : Nat)
  have hp : p+o ≤ b := by unfold p; omega
  have hi : p+m ≤ B := by unfold p; omega
  have law : Law C k d g (pat j) i := by
    apply move_law hg (hb _ hp)
    intro u _ hu
    rw [show p+o+u=p+u+o by omega,ht _ (by unfold m at hi; omega)]
    apply pat_eq; unfold p; omega
  have ev (u : Int) : evol (pat j) k u = pat (j-k) (u-k) := by
    rw [← pat_frame h7]
    unfold frame
    rw [show u-k+(k:Int)=u by omega]
  unfold Law readAt at *
  rw [ev, ev, show i+d+1-(k:Int)=i+d-k+1 by omega] at law
  exact law

/-! ## Arbitrary fixed radius at one tick -/

private def tab (a b c d : Bool) : Code :=
  fun l r => if l then (if r then d else c) else (if r then b else a)

private theorem table (C : Code) :
    C = tab (C false false) (C false true) (C true false) (C true true) := by
  funext l r; cases l <;> cases r <;> rfl

private def Clash (C : Code) (j l : Nat) (s t : Int) :=
  (∀ u : Fin 6, readAt C (pat j) (s+u.val) = readAt C (pat l) (t+u.val)) ∧
    readAt C (pat (j-1)) s ≠ readAt C (pat (l-1)) t

private instance (C : Code) (j l : Nat) (s t : Int) : Decidable (Clash C j l s t) := by
  unfold Clash; infer_instance

private theorem read_eq (C : Code) (j : Nat) {i u : Int} (e : i%6 = u%6) :
    readAt C (pat j) i = readAt C (pat j) u := by
  unfold readAt
  rw [pat_eq j e, pat_eq j (u:=i+1) (v:=u+1) (by omega)]

private theorem no_clash {C : Code} {g : Row → Bool} {d : Int} (m : Model C 1 d g)
    {j l : Nat} (hj : 1 ≤ j) (hj' : j ≤ 7) (hl : 1 ≤ l) (hl' : l ≤ 7)
    (s t : Int) : ¬ Clash C j l s t := by
  rintro ⟨same,diff⟩
  have e : (fun u => readAt C (pat j) (s-d+1+u)) =
      (fun u => readAt C (pat l) (t-d+1+u)) := by
    funext u
    let v := phase (-d+1+u)
    have hv : (v.val : Int) = (-d+1+u)%6 := by unfold v phase; simp; omega
    rw [read_eq C j (i:=s-d+1+u) (u:=s+v.val) (by omega),
        read_eq C l (i:=t-d+1+u) (u:=t+v.val) (by omega)]
    exact same v
  have h := (m j hj hj' (s-d+1)).trans ((congrArg g e).trans (m l hl hl' (t-d+1)).symm)
  rw [show s-d+1+d-(↑(1:Nat):Int)=s by omega,show t-d+1+d-(↑(1:Nat):Int)=t by omega] at h
  exact diff h

private theorem classify_one {C : Code} {g : Row → Bool} {d : Int} (m : Model C 1 d g) :
    Constant C ∨ ∃ f, Pick C f := by
  have table_cases : ∀ a b c d : Bool,
      let P := tab a b c d
      (∃ z : Bool, ∀ u v : Bool, P u v = z) ∨
      (∃ f : Bool, (∀ u v : Bool, P u v = xor u f) ∨ (∀ u v : Bool, P u v = xor v f)) ∨
      Clash P 1 3 0 1 ∨ Clash P 2 4 0 1 ∨
      (∃ s t : Fin 3, Clash P 2 3 s.val t.val) := by decide +kernel
  have e := table_cases (C false false) (C false true) (C true false) (C true true)
  dsimp only at e
  rw [← table C] at e
  rcases e with c|p|a|b|⟨s,t,h⟩
  · exact .inl c
  · exact .inr p
  · exact absurd a (no_clash m (by decide) (by decide) (by decide) (by decide) _ _)
  · exact absurd b (no_clash m (by decide) (by decide) (by decide) (by decide) _ _)
  · exact absurd h (no_clash m (by decide) (by decide) (by decide) (by decide) _ _)

private theorem elem_local (G : ECA) : Local (elementary G) 1 := by
  intro u v h
  unfold elementary
  rw [h (-1) (by decide) (by decide), h 0 (by decide) (by decide), h 1 (by decide) (by decide)]

private theorem pick_step {C : Code} {f : Bool} (h : Pick C f) (z : Row) (i : Int) :
    Law C 1 0 (elementary (conjugate f)) z i := by
  have cancel (v : Bool) : xor (xor v f) f = v := by cases v <;> cases f <;> rfl
  rcases h with h|h <;>
    simp [Law, readAt, elementary, conjugate, evol, h, cancel, Int.sub_eq_add_neg, Int.add_assoc]

/-- On one finite-seed orbit the only adjacent readings with a fixed local
one-tick update are constants and the two coordinates up to color reversal. -/
theorem one_tick_iff {x : Row} {L R : Int} (s : Seed x L R) (a q T D : Nat)
    (C : Code) (d : Int) :
    (∃ r g, Local g r ∧ Works x L R a q T D r C 1 d g) ↔
      Constant C ∨ ∃ f, Pick C f := by
  constructor
  · rintro ⟨_,_,hg,h⟩
    exact classify_one (model s hg h)
  · rintro (⟨b,hb⟩|⟨f,hf⟩)
    · exact ⟨0,fun _ => b,fun _ _ _ => rfl,fun _ _ _ _ _ => hb _ _⟩
    · refine ⟨d.natAbs+1,fun u => elementary (conjugate f) (fun j => u (d+j)),?_,?_⟩
      · intro u v h
        apply elem_local
        intro j lo hi
        exact h (d+j) (by omega) (by omega)
      · intro t _ _ i _
        have e := pick_step hf (evol x t) (i+d)
        simpa only [Law,Int.add_zero,Int.add_assoc] using e


/-! ## Elementary updates. Short lags by conflicting triples -/

private def triple (C : Code) (j : Nat) (i : Int) :=
  (readAt C (pat j) (i-1),readAt C (pat j) i,readAt C (pat j) (i+1))

/-- A checkable pair of anchors, written as (layer, index) twice. Only the
residue of the drift minus the lag matters on the seven six-periodic tails. -/
private def Conflict (C : Code) (k : Nat) (v : Fin 6) (j i l u : Nat) : Prop :=
  triple C j i = triple C l u ∧
    readAt C (pat (j-k)) ((i : Int)+v.val) ≠ readAt C (pat (l-k)) ((u : Int)+v.val)

private instance (C : Code) (k : Nat) (v : Fin 6) (j i l u : Nat) :
    Decidable (Conflict C k v j i l u) := by unfold Conflict; infer_instance

private theorem prediction {C : Code} {G : ECA} {k : Nat} {d : Int}
    (m : Model C k d (elementary G)) (j : Nat) (hj : 1 ≤ j) (hj' : j ≤ 7) (i : Int) :
    readAt C (pat (j-k)) (i+((phase (d-k)).val : Int)) =
    G (triple C j i).1 (triple C j i).2.1 (triple C j i).2.2 := by
  have h : ((phase (d-k)).val : Int) = (d-k)%6 := by unfold phase; simp; omega
  rw [read_eq C (j-k) (u:=i+d-k) (by omega),m j hj hj' i]
  simp [elementary,triple,Int.sub_eq_add_neg]

private theorem consistent {C : Code} {G : ECA} {k : Nat} {d : Int}
    (m : Model C k d (elementary G)) (j i l u : Nat) (hj : 1 ≤ j) (hj' : j ≤ 7)
    (hl : 1 ≤ l) (hl' : l ≤ 7) : ¬ Conflict C k (phase (d-k)) j i l u := by
  rintro ⟨e,ne⟩
  apply ne
  rw [prediction m _ hj hj', prediction m _ hl hl',e]

private theorem nontriv {C : Code} (nc : ¬ Constant C) :
    ¬ (∀ l r : Bool, C l r = C false false) := fun h => nc ⟨_,h⟩


private theorem first_phase {C : Code} {G : ECA} {d : Int}
    (m : Model C 1 d (elementary G)) {f : Bool} (p : Pick C f) :
    phase (d-(↑(1:Nat) : Int)) = 5 := by
  have cert : ∀ f b : Bool, ∀ v : Fin 6,
      let P : Code := fun l r => xor (if b then l else r) f
      ¬ Conflict P 1 v 4 0 5 5 →
      ¬ Conflict P 1 v 1 0 5 2 →
      ¬ Conflict P 1 v 2 0 4 2 → v = 5 := by decide +kernel
  obtain ⟨b,hb⟩ : ∃ b : Bool, C = fun l r => xor (if b then l else r) f := by
    rcases p with h|h
    · exact ⟨true,funext fun l => funext (h l)⟩
    · exact ⟨false,funext fun l => funext (h l)⟩
  have e := cert f b (phase (d-(↑(1:Nat) : Int)))
  rw [← hb] at e
  exact e (consistent m 4 0 5 5 (by decide) (by decide) (by decide) (by decide))
    (consistent m 1 0 5 2 (by decide) (by decide) (by decide) (by decide))
    (consistent m 2 0 4 2 (by decide) (by decide) (by decide) (by decide))

private theorem exclude2 {C : Code} {G : ECA} {d : Int}
    (m : Model C 2 d (elementary G)) (nc : ¬ Constant C) :
    False := by
  have cert : ∀ a b c e : Bool, ∀ v : Fin 6,
      let P := tab a b c e
      (¬ ∀ l r : Bool, P l r = P false false) →
      ¬ Conflict P 2 v 3 0 6 1 →
      ¬ Conflict P 2 v 5 2 7 3 →
      ¬ Conflict P 2 v 1 0 7 4 →
      ¬ Conflict P 2 v 2 0 6 3 → False := by
    decide +kernel
  have f := cert (C false false) (C false true) (C true false) (C true true)
    (phase (d-(↑(2:Nat) : Int)))
  dsimp only at f
  rw [← table C] at f
  exact f (nontriv nc)
    (consistent m 3 0 6 1 (by decide) (by decide) (by decide) (by decide))
    (consistent m 5 2 7 3 (by decide) (by decide) (by decide) (by decide))
    (consistent m 1 0 7 4 (by decide) (by decide) (by decide) (by decide))
    (consistent m 2 0 6 3 (by decide) (by decide) (by decide) (by decide))

private theorem exclude3 {C : Code} {G : ECA} {d : Int}
    (m : Model C 3 d (elementary G)) (nc : ¬ Constant C) :
    False := by
  have cert : ∀ a b c e : Bool, ∀ v : Fin 6,
      let P := tab a b c e
      (¬ ∀ l r : Bool, P l r = P false false) →
      ¬ Conflict P 3 v 2 0 6 3 →
      ¬ Conflict P 3 v 2 1 6 4 →
      ¬ Conflict P 3 v 6 2 7 5 →
      ¬ Conflict P 3 v 1 0 7 3 → False := by
    decide +kernel
  have f := cert (C false false) (C false true) (C true false) (C true true)
    (phase (d-(↑(3:Nat) : Int)))
  dsimp only at f
  rw [← table C] at f
  exact f (nontriv nc)
    (consistent m 2 0 6 3 (by decide) (by decide) (by decide) (by decide))
    (consistent m 2 1 6 4 (by decide) (by decide) (by decide) (by decide))
    (consistent m 6 2 7 5 (by decide) (by decide) (by decide) (by decide))
    (consistent m 1 0 7 3 (by decide) (by decide) (by decide) (by decide))

private theorem exclude4 {C : Code} {G : ECA} {d : Int}
    (m : Model C 4 d (elementary G)) (nc : ¬ Constant C) :
    False := by
  have cert : ∀ a b c e : Bool, ∀ v : Fin 6,
      let P := tab a b c e
      (¬ ∀ l r : Bool, P l r = P false false) →
      ¬ Conflict P 4 v 3 1 5 4 →
      ¬ Conflict P 4 v 2 0 6 3 →
      ¬ Conflict P 4 v 2 1 6 4 →
      ¬ Conflict P 4 v 4 5 6 5 → False := by
    decide +kernel
  have f := cert (C false false) (C false true) (C true false) (C true true)
    (phase (d-(↑(4:Nat) : Int)))
  dsimp only at f
  rw [← table C] at f
  exact f (nontriv nc)
    (consistent m 3 1 5 4 (by decide) (by decide) (by decide) (by decide))
    (consistent m 2 0 6 3 (by decide) (by decide) (by decide) (by decide))
    (consistent m 2 1 6 4 (by decide) (by decide) (by decide) (by decide))
    (consistent m 4 5 6 5 (by decide) (by decide) (by decide) (by decide))

private theorem exclude5 {C : Code} {G : ECA} {d : Int}
    (m : Model C 5 d (elementary G)) (nc : ¬ Constant C) :
    False := by
  have cert : ∀ a b c e : Bool, ∀ v : Fin 6,
      let P := tab a b c e
      (¬ ∀ l r : Bool, P l r = P false false) →
      ¬ Conflict P 5 v 2 0 6 3 →
      ¬ Conflict P 5 v 4 2 7 0 →
      ¬ Conflict P 5 v 4 3 7 1 →
      ¬ Conflict P 5 v 6 2 7 5 → False := by
    decide +kernel
  have f := cert (C false false) (C false true) (C true false) (C true true)
    (phase (d-(↑(5:Nat) : Int)))
  dsimp only at f
  rw [← table C] at f
  exact f (nontriv nc)
    (consistent m 2 0 6 3 (by decide) (by decide) (by decide) (by decide))
    (consistent m 4 2 7 0 (by decide) (by decide) (by decide) (by decide))
    (consistent m 4 3 7 1 (by decide) (by decide) (by decide) (by decide))
    (consistent m 6 2 7 5 (by decide) (by decide) (by decide) (by decide))

private theorem exclude6 {C : Code} {G : ECA} {d : Int}
    (m : Model C 6 d (elementary G)) (nc : ¬ Constant C) (sep : C false false ≠ C true true) :
    False := by
  have cert : ∀ a b c e : Bool, ∀ v : Fin 6,
      let P := tab a b c e
      (¬ ∀ l r : Bool, P l r = P false false) → P false false ≠ P true true →
      ¬ Conflict P 6 v 4 2 7 0 → False := by
    decide +kernel
  have f := cert (C false false) (C false true) (C true false) (C true true)
    (phase (d-(↑(6:Nat) : Int)))
  dsimp only at f
  rw [← table C] at f
  exact f (nontriv nc) sep
    (consistent m 4 2 7 0 (by decide) (by decide) (by decide) (by decide))


/-! ## Long lags. The only missing four-bit word is 0000. -/

private theorem cover (a b c d : Bool) (h : (a || b || c || d) = true) :
    ∃ j : Fin 7, ∃ i : Fin 6,
      (pat (j.val+1) (↑i.val-1),pat (j.val+1) i.val,pat (j.val+1) (↑i.val+1),
       pat (j.val+1) (↑i.val+1+1)) = (a,b,c,d) := by
  revert h d c b a
  decide +kernel

private theorem saturated {C : Code} {G : ECA} {d : Int} {k : Nat}
    (m : Model C k d (elementary G)) (hk : 7 ≤ k ∨ (6 ≤ k ∧ C false false = C true true))
    (a b c e : Bool) (nz : (a || b || c || e) = true ∨ C false false = C true true) :
    G (C a b) (C b c) (C c e) = C false false := by
  have all (p q r s : Bool) (hp : (p || q || r || s) = true) :
      G (C p q) (C q r) (C r s) = C false false := by
    obtain ⟨j,i,he⟩ := cover p q r s hp
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (show _ ∧ _ ∧ _ ∧ _ by
      simpa only [Prod.mk.injEq] using he)
    have f := m (j.val+1) (by omega) (by omega) i.val
    simp only [elementary,readAt,Int.add_zero,← Int.sub_eq_add_neg,
      show (↑i.val : Int)-1+1=↑i.val by omega] at f
    rw [← f]
    by_cases hj : j.val+1 ≤ k
    · rw [Nat.sub_eq_zero_of_le hj]
      simp [pat,bits]
    · have h1 : ∀ i : Int, pat 1 i = true :=
        fun i => (show ∀ u : Fin 6, (bits 1).testBit u.val = true by decide) (phase i)
      rw [show j.val+1-k=1 by omega, h1, h1]
      rcases hk with hh|hh
      · omega
      · exact hh.2.symm
  by_cases ne : (a || b || c || e) = true
  · exact all _ _ _ _ ne
  have h := nz.resolve_left ne
  simp at ne
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ne
  rw [h]
  exact (all true true true true rfl).trans h

private theorem layer_frame {x : Row} {R : Int} {Y : Nat → Row} (h : Layers x R Y)
    (j k : Nat) : frame (Y (j+k)) k = Y j := by
  induction k with
  | zero => exact frame_zero _
  | succ k ih =>
    rw [Nat.add_succ, show k+1=1+k by omega, add_frame]
    rw [show frame (Y (j+k+1)) 1 = Y (j+k) by rw [step, frame_zero,h.2.1],ih]

private theorem output_layer {x : Row} {L R d : Int} {Y : Nat → Row} {a q T D k : Nat}
    {C : Code} {G : ECA} (hY : Layers x R Y)
    (h : Works x L R a q T D 1 C k d (elementary G)) (j : Nat) :
    ∃ b : Int, ∀ i, i ≤ b →
      readAt C (Y j) (i+d-k) = elementary G (fun u => readAt C (Y (j+k)) (i+u)) := by
  obtain ⟨b,hb⟩ := pull (elem_local G) h (hY.2.2 (j+k)).1 (hY.2.2 (j+k)).2
  have ev (u : Int) : evol (Y (j+k)) k u = Y j (u-k) := by
    have e := congrFun (layer_frame hY j k) (u-k)
    simpa only [frame,show u-(k:Int)+k=u by omega] using e
  refine ⟨b, fun i hi => ?_⟩
  have f := hb i hi
  unfold Law readAt at f
  rw [ev,ev,show i+d+1-(k:Int)=i+d-k+1 by omega] at f
  exact f

/-- Once all seven template outputs are the background, apply the forced
rule to arbitrarily early ancestors of the first two nonwhite layers. -/
private theorem bounded {x : Row} {L R d : Int} {a q T D k : Nat} {C : Code} {G : ECA}
    (s : Seed x L R) (nc : ¬ Constant C)
    (h : Works x L R a q T D 1 C k d (elementary G))
    (hk : 7 ≤ k ∨ (6 ≤ k ∧ C false false = C true true)) : False := by
  have sat := saturated (model s (elem_local G) h) hk
  have out (y : Row) (i : Int) (nz : y i = true ∨ C false false = C true true) :
      elementary G (fun u => readAt C y (i+u)) = C false false := by
    simp only [elementary,readAt,Int.add_zero,← Int.sub_eq_add_neg,
      show i-1+1=i by omega]
    apply sat
    rcases nz with e|e
    · left; simp [e]
    · exact .inr e
  obtain ⟨Y,hY⟩ := get_layers s
  obtain ⟨l,hl⟩ := hY.1
  obtain ⟨b,hb⟩ := output_layer hY h 0
  obtain ⟨i,hi,ei⟩ := (hY.2.2 (0+k)).2 (min b (l-d+k-1))
  have s1 := (hb i (by omega)).trans (out _ _ (.inl ei))
  unfold readAt at s1
  rw [hl _ (by omega),hl _ (by omega)] at s1
  obtain ⟨o,B,ht⟩ := tails hY 1 (by decide)
  obtain ⟨b',hb'⟩ := output_layer hY h 1
  have val (u : Int) : readAt C (pat 2) u = C false false := by
    let j := u-6*((u+1-B).toNat+(u+o-d+k-b').toNat : Nat)
    have hj : j+1 ≤ B := by unfold j; omega
    have z := (hb' (j+o-d+k) (by unfold j; omega)).trans (out _ _ (.inr s1.symm))
    rw [show j+o-d+(k:Int)+d-k=j+o by omega] at z
    rw [read_eq C 2 (u:=j) (by unfold j; omega)]
    unfold readAt at *
    rw [show j+o+1=j+1+o by omega, ht j (by omega), ht (j+1) hj] at z
    exact z
  have s2 : C false true = C false false := val 1
  have s3 : C true false = C false false := val 2
  apply nontriv nc
  intro p q
  cases p <;> cases q <;> first | rfl | assumption


/-- No nonconstant two-bit reading evolves by any elementary rule at
a time step greater than one, even with arbitrary fixed drift. -/
theorem time_step {x : Row} {L R d : Int} {a q T D k : Nat} {C : Code} {G : ECA}
    (s : Seed x L R) (nc : ¬ Constant C) (pos : 0 < k)
    (h : Works x L R a q T D 1 C k d (elementary G)) : k = 1 := by
  have m := model s (elem_local G) h
  by_cases big : 7 ≤ k
  · exact absurd (.inl big) (bounded s nc h)
  have f : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases f with e|e|e|e|e|e
  · exact e
  · subst k; exact False.elim (exclude2 m nc)
  · subst k; exact False.elim (exclude3 m nc)
  · subst k; exact False.elim (exclude4 m nc)
  · subst k; exact False.elim (exclude5 m nc)
  · subst k
    have sep : C false false ≠ C true true := fun eq => bounded s nc h (.inr ⟨by decide,eq⟩)
    exact False.elim (exclude6 m nc sep)

private theorem identify {C : Code} {G : ECA} {d : Int} {f : Bool}
    (m : Model C 1 d (elementary G)) (p : Pick C f) : G = conjugate f := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, C = fun l r => xor (if b then l else r) f := by
    rcases p with h|h
    · exact ⟨true,funext fun l => funext (h l)⟩
    · exact ⟨false,funext fun l => funext (h l)⟩
  have realizes : ∀ b f l c r : Bool, ∃ j : Fin 4, ∃ i : Fin 6,
      triple (fun u v => xor (if b then u else v) f) (j.val+1) i.val = (l,c,r) := by
    decide +kernel
  funext l c r
  have w := realizes b f l c r
  rw [← hb] at w
  obtain ⟨j,i,he⟩ := w
  have eq := prediction m (j.val+1) (by omega) (by omega) i.val
  rw [first_phase m p,he] at eq
  have answer := pick_step p (pat (j.val+1)) i.val
  have ev (u : Int) : evol (pat (j.val+1)) 1 u = pat j.val (u-1) := by
    have e := congrFun (pat_frame (j:=j.val+1) (by omega) 1) (u-1)
    simpa [frame] using e
  have can : readAt C (pat j.val) (↑i.val-1) =
      conjugate f (triple C (j.val+1) i.val).1 (triple C (j.val+1) i.val).2.1
        (triple C (j.val+1) i.val).2.2 := by
    unfold Law readAt elementary at answer
    rw [Int.add_zero,ev,ev,show (i.val:Int)+1-1=↑i.val-1+1 by omega] at answer
    simpa only [triple,readAt,Int.add_zero,Int.sub_eq_add_neg] using answer
  rw [he] at can
  exact eq.symm.trans ((read_eq C j.val (i:=↑i.val+(↑(5:Fin 6).val:Int)) (u:=↑i.val-1)
    (by change (↑i.val+(5:Int))%6=_; omega)).trans can)


/-! ## No drift survives the infinite past

A fixed nonzero period on every western tail would force two of the tails
to agree there. They cannot, since the number of steps to white differs. -/

private theorem repeat_tail (Y : Nat → Row) (p : Nat) (hp : 0 < p)
    (per : ∀ j, ∃ b : Int, ∀ i, i ≤ b → Y j (i+p) = Y j i) :
    ∃ m n : Nat, m < n ∧ ∃ b : Int, ∀ i, i ≤ b → Y m i = Y n i := by
  have uniform (N : Nat) : ∃ b : Int, ∀ j ≤ N, ∀ i, i ≤ b → Y j (i+p) = Y j i := by
    induction N with
    | zero =>
      obtain ⟨b,h⟩ := per 0
      exact ⟨b,fun j hj => by rw [show j=0 by omega]; exact h⟩
    | succ N ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hc⟩ := per (N+1)
      refine ⟨min b c,fun j hj i hi => ?_⟩
      by_cases he : j=N+1
      · subst j; exact hc i (by omega)
      · exact hb j (by omega) i (by omega)
  obtain ⟨b,hb⟩ := uniform (2^p)
  let block (j : Nat) := (List.range p).map (fun u : Nat => Y j (b-u))
  obtain ⟨m,n,hm,hn,e⟩ := Rule30Jen.pigeonhole p block (by intro j; simp [block])
  have same (u : Nat) : Y m (b-u) = Y n (b-u) := by
    induction u using Nat.strongRecOn with
    | ind u ih =>
      by_cases h : u < p
      · have hv := congrArg (fun xs : List Bool => xs[u]?) e
        simpa [block,List.getElem?_eq_getElem,h] using hv
      · rw [← hb m (by omega) (b-u) (by omega),← hb n hn (b-u) (by omega),
          show b-u+p=b-↑(u-p) by omega]
        exact ih (u-p) (by omega)
  refine ⟨m,n,hm,b,fun i hi => ?_⟩
  simpa only [show b-↑(b-i).toNat=i by omega] using same (b-i).toNat

private theorem distinct {x : Row} {R : Int} {Y : Nat → Row} (h : Layers x R Y)
    {m n : Nat} (hm : m < n) {b : Int} (he : ∀ i, i ≤ b → Y m i = Y n i) : False := by
  obtain ⟨l,hl⟩ := h.1
  obtain ⟨i,hi,ei⟩ := (h.2.2 (n-(m+1))).2 (min (b-2*(m+1:Nat)) (l-2))
  have same : frame (Y m) (m+1) i = frame (Y n) (m+1) i := by
    apply cone (i:=i+↑(m+1)) (j:=i+↑(m+1))
    exact fun u lo hu => he _ (by omega)
  have r := layer_frame h (n-(m+1)) (m+1)
  rw [show n-(m+1)+(m+1)=n by omega] at r
  have f := layer_frame h 0 m
  rw [Nat.zero_add] at f
  rw [r,ei,step,f] at same
  simp [A,rule,hl i (by omega),hl (i+1) (by omega),hl (i+2) (by omega)] at same

private theorem shift_row {C : Code} {f : Bool} {x : Row} {i d : Int}
    (p : Pick C f) (h : Law C 1 d (elementary (conjugate f)) x i) :
    readAt C (A x) (i+d-1) = readAt C (A x) (i-1) := by
  have e := h.trans (pick_step p x i).symm
  have v (j : Int) : evol x 1 j = A x (j-1) := by
    simp only [evol,A,show j-1+1=j by omega,show j-1+2=j+1 by omega]
  unfold readAt at *
  rw [Int.add_zero,v,v,v,v,show i+d+1-1=i+d-1+1 by omega,show i+1-1=i-1+1 by omega] at e
  exact e

/-- The six-site tests alone allow shifts by multiples of six. The full
chain rules out every nonzero displacement. -/
theorem zero_drift {x : Row} {L R d : Int} {a q T D : Nat} {C : Code} {f : Bool}
    (s : Seed x L R) (p : Pick C f)
    (h : Works x L R a q T D 1 C 1 d (elementary (conjugate f))) : d = 0 := by
  obtain ⟨Y,hY⟩ := get_layers s
  have per (j : Nat) : ∃ b : Int, ∀ i, i ≤ b → Y j (i+d) = Y j i := by
    obtain ⟨b,hb⟩ := pull (elem_local _) h (hY.2.2 (j+1)).1 (hY.2.2 (j+1)).2
    have eq (v : Int) (hv : v ≤ b) := shift_row p (hb v hv)
    simp only [hY.2.1,readAt] at eq
    have inj (u v : Bool) : xor u f = xor v f → u = v := by
      cases u <;> cases v <;> cases f <;> decide
    refine ⟨b-1,fun i hi => inj _ _ ?_⟩
    rcases p with pl|pr
    · have e := eq (i+1) (by omega)
      rwa [pl,pl,show i+1+d-1=i+d by omega,show i+1-1=i by omega] at e
    · have e := eq i (by omega)
      rwa [pr,pr,show i+d-1+1=i+d by omega,show i-1+1=i by omega] at e
  apply Classical.byContradiction
  intro ne
  have absper (j : Nat) : ∃ b : Int, ∀ i, i ≤ b → Y j (i+d.natAbs) = Y j i := by
    obtain ⟨b,hb⟩ := per j
    by_cases hp : 0 ≤ d
    · rw [show (d.natAbs : Int) = d by omega]; exact ⟨b,hb⟩
    · refine ⟨b+d,fun i hi => ?_⟩
      have e := hb (i+d.natAbs) (by omega)
      rw [show i+d.natAbs+d=i by omega] at e
      exact e.symm
  obtain ⟨m,n,hlt,b,e⟩ := repeat_tail Y d.natAbs (by omega) absper
  exact distinct hY hlt e

/-- Complete classification for a nonconstant table on a single nonempty
finite-seed orbit. With q = 0 this tests every late row. With k = 2q+1 it
also applies to observations sampled every k ticks in just one phase. -/
theorem elementary_iff {x : Row} {L R : Int} (s : Seed x L R) (a q T D : Nat)
    {C : Code} (nc : ¬ Constant C) {k : Nat} (pos : 0 < k) (d : Int) (G : ECA) :
    Works x L R a q T D 1 C k d (elementary G) ↔
      k = 1 ∧ d = 0 ∧ ∃ f, Pick C f ∧ G = conjugate f := by
  constructor
  · intro h
    obtain rfl := time_step s nc pos h
    have m := model s (elem_local G) h
    obtain ⟨f,p⟩ := (classify_one m).resolve_left nc
    obtain rfl := identify m p
    exact ⟨rfl,zero_drift s p h,f,p,rfl⟩
  · rintro ⟨rfl,rfl,f,p,rfl⟩ t _ _ i _
    exact pick_step p (evol x t) i

end Ruliology.CellularAutomata.Rule30PairReadings
