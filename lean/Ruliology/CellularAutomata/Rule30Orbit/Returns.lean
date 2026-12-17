module

public import Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Rule 30 orbit comparisons — Returns

Control the complexity of binary return sequences using factor covers and
finite-row edge repetition. Track marker counts and flat rank segments to
test proposed width bounds.
-/

@[expose] public section

/-! Growth cost in physical ticks for the two remaining gap lengths
with the separation restrictions found in the width-85 experiment.
The input to the theorem is a counting recurrence, not a graph file. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.MarkerBudget

def lag (a : Nat → Nat) (n d : Nat) := if d≤n then a (n-d) else 0

/-- a counts prefixes starting at a 15 marker. b is the tail sum
a(n)+a(n-24)+a(n-48)+... with negative arguments omitted. -/
structure Rec (a b : Nat → Nat) : Prop where
  mark : ∀ n, a n ≤ 1 + lag a n 429 + lag a n 453 + lag a n 501 +
    lag a n 573 + lag a n 597 + lag a n 621 + lag a n 645 + lag a n 669 + lag b n 717
  tail : ∀ n, b n ≤ a n + lag b n 24

private theorem shift {a : Nat → Nat} {n d M k : Nat} (pos : 0<d)
    (past : ∀ m<n, a m * 216^m ≤ M * 217^m)
    (cost : M * 216^d ≤ k * 217^d) :
    lag a n d * 216^n ≤ k * 217^n := by
  unfold lag
  split
  · rename_i h
    calc
      a (n-d) * 216^n = a (n-d) * 216^(n-d) * 216^d := by
        rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel h]
      _ ≤ M * 217^(n-d) * 216^d := Nat.mul_le_mul_right _ (past (n-d) (by omega))
      _ = M * 216^d * 217^(n-d) := by ac_rfl
      _ ≤ k * 217^d * 217^(n-d) := Nat.mul_le_mul_right _ cost
      _ = k * 217^n := by rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h]
  · simp

set_option maxHeartbeats 1200000 in
theorem growth {a b : Nat → Nat} (r : Rec a b) (n : Nat) :
    a n * 216^n ≤ 2000 * 217^n ∧ b n * 216^n ≤ 19070 * 217^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have A (m) (h : m<n) := (ih m h).1
    have B (m) (h : m<n) := (ih m h).2
    have main : a n * 216^n ≤ 2000 * 217^n := by
      have s1 := shift (d:=429) (k:=276) (by decide) A (by decide +kernel)
      have s2 := shift (d:=453) (k:=247) (by decide) A (by decide +kernel)
      have s3 := shift (d:=501) (k:=198) (by decide) A (by decide +kernel)
      have s4 := shift (d:=573) (k:=142) (by decide) A (by decide +kernel)
      have s5 := shift (d:=597) (k:=127) (by decide) A (by decide +kernel)
      have s6 := shift (d:=621) (k:=114) (by decide) A (by decide +kernel)
      have s7 := shift (d:=645) (k:=102) (by decide) A (by decide +kernel)
      have s8 := shift (d:=669) (k:=91) (by decide) A (by decide +kernel)
      have s9 := shift (d:=717) (k:=696) (by decide) B (by decide +kernel)
      have cap := Nat.mul_le_mul_right (216^n) (r.mark n)
      simp only [Nat.add_mul,Nat.one_mul] at cap
      have e := Nat.pow_le_pow_left (by decide : 216≤217) n
      omega
    refine ⟨main,?_⟩
    have cost := shift (d:=24) (k:=17069) (by decide) B (by decide +kernel)
    have cap := Nat.mul_le_mul_right (216^n) (r.tail n)
    rw [Nat.add_mul] at cap
    omega

theorem rate : 217^150 < 2*216^150 := by decide +kernel

/-- A function eventually doubling every 150 positions cannot obey
a fixed multiple of the envelope above. -/
theorem no_doubling {H : Nat → Nat} {C T : Nat} (positive : 0 < H T)
    (cap : ∀ n, H n * 216^n ≤ C * 217^n)
    (doubling : ∀ n≥T, 2*H n ≤ H (n+150)) : False := by
  let a := 2*216^150
  let b := 217^150
  have gain (m : Nat) : (m+b)*b^m ≤ b*a^m := by
    have h : b+1 ≤ a := rate
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
      calc
        (m+1+b)*b^m*b = ((m+b)*b + b)*b^m := by rw [←Nat.succ_mul, Nat.succ_eq_add_one]; ac_rfl
        _ ≤ (m+b)*(b+1)*b^m := Nat.mul_le_mul_right _ (by rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add_left (Nat.le_add_left b m) _)
        _ = (m+b)*b^m*(b+1) := by ac_rfl
        _ ≤ b*a^m*a := Nat.mul_le_mul ih h
  have floor (m : Nat) : a^m ≤ H (T+150*m) * 216^(T+150*m) := by
    induction m with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero]
      exact Nat.mul_pos positive (Nat.pow_pos (by decide))
    | succ m ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_succ,Nat.pow_add 216 (T+150*m)]
      refine Nat.le_trans (Nat.mul_le_mul_right a ih) ?_
      change _ * (2*216^150) ≤ _
      rw [show H (T+150*m)*216^(T+150*m)*(2*216^150) =
        2*H (T+150*m)*(216^(T+150*m)*216^150) by ac_rfl]
      apply Nat.mul_le_mul_right
      exact doubling _ (by omega)
  let m := b*(C*217^T)+1
  have upper := Nat.le_trans (floor m) (cap _)
  rw [ Nat.pow_add 217 T (150*m),Nat.pow_mul 217 150 m,←Nat.mul_assoc] at upper
  have contra := Nat.le_trans (gain m) (Nat.mul_le_mul_left b upper)
  rw [←Nat.mul_assoc b (C*217^T)] at contra
  have posb : 0<b := Nat.pow_pos (by decide : 0<217)
  have small := Nat.le_of_mul_le_mul_right contra (show 0<b^m from Nat.pow_pos posb)
  dsimp [m] at small
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_right m b) small)
end Ruliology.CellularAutomata.Rule30Orbit.MarkerBudget

/-! An additive bound on exceptional edges in every finite path.
A rank at depth k is only required to respect edges on which the
shallower ranks stayed equal. Charge an exception at its first drop.
The charge only has to identify that layer and the initial rank vector
through it. In particular a layer and its source vertex suffice. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.RankBudget

variable {Q : Type} {E Bad : Q → Q → Prop} {D B : Nat}

def Flat (r : Q → Nat → Nat) (d : Nat) (x y : Q) :=
  ∀ a < d, r x a = r y a

structure Certificate (E Bad : Q → Q → Prop) (D B : Nat) where
  r : Q → Nat → Nat
  tag : Q → Nat → Nat
  weak : ∀ x y, E x y → ∀ d<D, Flat r d x y → r y d ≤ r x d
  reject : ∀ x y, E x y → Bad x y → ¬Flat r D x y
  small : ∀ x y, E x y → Bad x y → ∀ d<D, Flat r d x y →
    r y d < r x d → tag x d < B
  separate : ∀ x y u v, E x y → E u v → Bad x y → Bad u v →
    ∀ d<D, ∀ e<D, Flat r d x y → Flat r e u v →
      r y d < r x d → r v e < r u e → tag x d=tag u e →
        d=e ∧ Flat r (d+1) x u

variable (C : Certificate E Bad D B)

theorem Certificate.first (x y : Q) (edge : E x y) (bad : Bad x y) :
    ∃ d<D, Flat C.r d x y ∧ C.r y d < C.r x d := by
  have seek (n : Nat) (hn : n≤D) : Flat C.r n x y ∨
      ∃ d<D, Flat C.r d x y ∧ C.r y d < C.r x d := by
    induction n with
    | zero => exact .inl (fun i hi => by omega)
    | succ n ih =>
      rcases ih (by omega) with a|b
      · have w := C.weak _ _ edge n (by omega) a
        by_cases h : C.r x n = C.r y n
        · left
          intro i hi
          rcases Nat.eq_or_lt_of_le (show i≤n by omega) with e|l
          · rwa [e]
          · exact a i l
        · exact .inr ⟨n,by omega,a,by omega⟩
      · exact .inr b
  exact (seek D (by omega)).resolve_left (C.reject x y edge bad)

/-- On a segment returning to its first k ranks, every intermediate
edge preserves all k ranks. This is independent of the lengths of the
constant runs on the path. -/
theorem Certificate.flat_segment {q : Nat → Q} {a b : Nat}
    (walk : ∀ t, a≤t → t<b → E (q t) (q (t+1))) (k : Nat) (bound : k≤D)
    (eq : Flat C.r k (q a) (q b)) :
    ∀ t, a≤t → t<b → Flat C.r k (q t) (q (t+1)) := by
  induction k with
  | zero => intro t _ _ j hj; omega
  | succ k ih =>
    have low := ih (by omega) (fun i hi => eq i (by omega))
    have down (i j : Nat) (l : a≤i) (m : i≤j) (h : j≤b) :
        C.r (q j) k ≤ C.r (q i) k := by
      induction j with
      | zero => have : i=0 := by omega
                subst i; exact Nat.le_refl _
      | succ j ih =>
        by_cases u : i=j+1
        · subst i;exact Nat.le_refl _
        · have v := C.weak _ _ (walk j (by omega) (by omega)) k (by omega)
            (low j (by omega) (by omega))
          exact Nat.le_trans v (ih (by omega) (by omega))
    intro t l h j hj
    rcases Nat.eq_or_lt_of_le (show j≤k by omega) with e|lt
    · subst j
      have := eq k (by omega)
      have := down a t (by omega) l (by omega)
      have := down (t+1) b (by omega) (by omega) (by omega)
      have := down t (t+1) l (by omega) (by omega)
      omega
    · exact low t l h j lt

include C in
/-- Every finite list of chronologically selected exceptional edges of
a legal path has cardinality at most B. No burn-in is needed. -/
theorem Certificate.budget {q : Nat → Q} {m n : Nat}
    (walk : ∀ t<m, E (q t) (q (t+1))) (time : Nat → Nat)
    (inside : ∀ i<n, time i<m)
    (order : ∀ i j, i<j → j<n → time i<time j)
    (bad : ∀ i<n, Bad (q (time i)) (q (time i+1))) :
    n≤B := by
  classical
  let x := fun i => q (time i)
  let y := fun i => q (time i+1)
  have edge (i) (hi : i<n) : E (x i) (y i) := walk _ (inside i hi)
  have choose (i) (hi : i<n) := C.first _ _ (edge i hi) (bad i hi)
  let d := fun i => if hi : i<n then Classical.choose (choose i hi) else 0
  have spec (i) (hi : i<n) :
      d i < D ∧ Flat C.r (d i) (x i) (y i) ∧ C.r (y i) (d i) < C.r (x i) (d i) := by
    simp only [d,dite_eq_left hi]
    exact Classical.choose_spec (choose i hi)
  let label := fun i => C.tag (x i) (d i)
  have inject (i j : Nat) (lt : i<j) (hj : j<n) (key : label i=label j) : False := by
    have hi : i<n := by omega
    obtain ⟨a,b,c⟩ := spec i hi
    obtain ⟨u,v,w⟩ := spec j hj
    have eq := (C.separate _ _ _ _ (edge i hi) (edge j hj) (bad i hi) (bad j hj)
      _ a _ u b v c w key).2
    have flat := C.flat_segment (q:=q) (a:=time i) (b:=time j)
      (fun t _ h => walk t (Nat.lt_trans h (inside j hj))) (d i+1) (by omega) eq
    have same : C.r (x i) (d i) = C.r (y i) (d i) :=
      flat _ (Nat.le_refl _) (order i j lt hj) _ (by omega)
    omega
  apply Rule30LeftUnbounded.pigeonhole B n label
  · intro i hi
    obtain ⟨a,b,c⟩ := spec i hi
    exact C.small _ _ (edge i hi) (bad i hi) _ a b c
  · intro i j hi hj e
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact False.elim (inject i j l hj e)
    · exact l
    · exact False.elim (inject j i l hi e.symm)
end Ruliology.CellularAutomata.Rule30Orbit.RankBudget

/-! Binary tiles of arbitrary positive lengths. A high first-repetition
threshold in physical time forces unbounded additive complexity in tile time.
No balance assumption is imposed on the two tile counts. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.RenewalExcess
open Rule30ZeroWallDiagonals

def Excess (s : Nat → Bool) : Prop :=
  ∀ K : Nat, ∃ N, ∀ n ≥ N, n+K < factorCount s n

/-- A position in the expansion is a tile index and an offset within it. -/
structure Tiling (s : Nat → Bool) where
  len : Bool → Nat
  pos : ∀ b, 0 < len b
  c : Nat → Nat
  zero : c 0 = 0
  step : ∀ i, c (i+1) = c i + len (s i)

variable {s : Nat → Bool} (T : Tiling s)

namespace Tiling
def maxLen := max (T.len false) (T.len true)
theorem cap (b : Bool) : T.len b ≤ T.maxLen := by
  cases b <;> simp [maxLen] <;> omega

theorem mono {i j} (h : i ≤ j) : T.c i + (j-i) ≤ T.c j := by
  induction j with
  | zero => have : i=0 := by omega
            subst i; simp
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; simp
    · have := ih (by omega)
      rw [T.step]
      have := T.pos (s j)
      omega

def span (i k : Nat) := T.c (i+k) - T.c i

theorem plus (i k : Nat) : T.c i + T.span i k = T.c (i+k) := by
  have := T.mono (i:=i) (j:=i+k) (by omega)
  unfold span
  omega

theorem bounds (i k : Nat) : k ≤ T.span i k ∧ T.span i k ≤ k*T.maxLen := by
  have := T.mono (i:=i) (j:=i+k) (by omega)
  constructor
  · unfold span; omega
  · induction k with
    | zero => simp [span]
    | succ k ih =>
      have cap := T.cap (s (i+k))
      have m := T.mono (i:=i) (j:=i+k) (by omega)
      rw [Nat.succ_mul]
      unfold span at *
      rw [← Nat.add_assoc, T.step]
      omega

theorem same_span {i j k} (eq : ∀ u<k, s (i+u)=s (j+u)) :
    T.span i k = T.span j k := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    have prev := ih (fun u hu => eq u (by omega))
    have a := T.plus i k
    have b := T.plus j k
    have e := T.plus i (k+1)
    have f := T.plus j (k+1)
    rw [← Nat.add_assoc, T.step, eq k (by omega)] at e
    rw [← Nat.add_assoc, T.step] at f
    omega

structure Start {s : Nat → Bool} (T : Tiling s) where
  i : Nat
  d : Nat
  valid : d < T.len (s i)

def time (x : T.Start) := T.c x.i + x.d

theorem locate (t : Nat) : ∃ x : T.Start, T.time x=t := by
  induction t with
  | zero => exact ⟨⟨0,0,T.pos _⟩,T.zero⟩
  | succ t ih =>
    obtain ⟨x,rfl⟩ := ih
    by_cases h : x.d+1 < T.len (s x.i)
    · exact ⟨⟨x.i,x.d+1,h⟩,by simp [time,Nat.add_assoc]⟩
    · refine ⟨⟨x.i+1,0,T.pos _⟩,?_⟩
      have := x.valid
      simp only [time, T.step]
      omega

/-- The first offset and all the tile names touching the window agree. -/
def Match (n : Nat) (x y : T.Start) : Prop :=
  x.d=y.d ∧ ∀ k, T.span x.i k < x.d+n → s (x.i+k)=s (y.i+k)

def Fork (n : Nat) (x : T.Start) : Prop :=
  ∃ k, T.span x.i k = x.d+n ∧ RightSpecial s k (blk s x.i k)

private theorem fork_le {n N : Nat} (big : N*T.maxLen < n)
    (one : ∀ k≥N, rightSpecialCount s k ≤ 1)
    (x y : T.Start) (k l : Nat) (kl : k ≤ l)
    (sx : T.span x.i k = x.d+n) (sy : T.span y.i l = y.d+n)
    (rx : RightSpecial s k (blk s x.i k)) (ry : RightSpecial s l (blk s y.i l)) :
    k=l ∧ x.d=y.d ∧ ∀ u<k, s (x.i+u)=s (y.i+u) := by
  have kn : N ≤ k := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_right T.maxLen (show k≤N by omega)
    have := (T.bounds x.i k).2
    omega
  let j := y.i + (l-k)
  have rs : RightSpecial s k (blk s j k) := by
    rcases ry with ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    have suffix (v : Nat) (hv : blk s v l = blk s y.i l) :
        blk s (v+(l-k)) k = blk s j k := by
      apply (blk_eq_iff ..).mpr
      intro t ht
      simpa only [j,Nat.add_assoc] using (blk_eq_iff ..).mp hv (l-k+t) (by omega)
    exact ⟨⟨a+(l-k),suffix a ha,by rwa [show a+(l-k)+k=a+l by omega]⟩,
      ⟨b+(l-k),suffix b hb,by rwa [show b+(l-k)+k=b+l by omega]⟩⟩
  have same : blk s x.i k=blk s j k := by
    apply Classical.byContradiction
    intro ne
    have := rightSpecialCount_two ne rx rs
    have := one k kn
    omega
  have eq := (blk_eq_iff ..).mp same
  have sp := T.same_span eq
  have jk : j+k=y.i+l := by dsimp [j]; omega
  have a := T.plus y.i l
  have b := T.plus j k
  rw [jk] at b
  have kl' : k=l := by
    apply Classical.byContradiction
    intro ne
    have := T.mono (i:=y.i+1) (j:=j) (by dsimp [j]; omega)
    rw [T.step] at this
    have := y.valid
    omega
  rw [show j=y.i by dsimp [j];omega] at eq sp
  subst l
  exact ⟨rfl,by omega,eq⟩


/-- After the directive has at most one right special at each length,
all long physical windows which can branch agree as marked windows. -/
theorem unique_fork {n N : Nat} (big : N*T.maxLen < n)
    (one : ∀ k≥N, rightSpecialCount s k ≤ 1)
    {x y : T.Start} (a : T.Fork n x) (b : T.Fork n y) : T.Match n x y := by
  obtain ⟨k,sx,rx⟩ := a
  obtain ⟨l,sy,ry⟩ := b
  have both : x.d=y.d ∧ ∀ u<k, s (x.i+u)=s (y.i+u) := by
    rcases Nat.le_total k l with h|h
    · exact (T.fork_le big one x y k l h sx sy rx ry).2
    · obtain ⟨e,d,q⟩ := T.fork_le big one y x l k h sy sx ry rx
      exact ⟨d.symm,fun u hu => (q u (by omega)).symm⟩
  refine ⟨both.1,fun u hu => both.2 u ?_⟩
  apply Classical.byContradiction
  intro large
  have := T.mono (i:=x.i+k) (j:=x.i+u) (by omega)
  have := T.plus x.i k
  have := T.plus x.i u
  omega

def Split (n : Nat) (x : T.Start) : Prop :=
  ∃ k, T.span x.i k = x.d+n ∧ RightSpecial s k (blk s x.i k) ∧ s (x.i+k)=true

private theorem split_of_diff {n : Nat} {x y : T.Start} (p : T.Match n x y)
    (k : Nat) (ex : T.span x.i k=x.d+n) (diff : s (x.i+k)≠s (y.i+k)) :
    (T.Split n x ∧ ¬T.Split n y) ∨ (¬T.Split n x ∧ T.Split n y) := by
  have eq : ∀ u<k, s (x.i+u)=s (y.i+u) := by
    intro u hu
    apply p.2
    have := T.mono (i:=x.i+u) (j:=x.i+k) (by omega)
    have := T.plus x.i k
    have := T.plus x.i u
    omega
  have ey : T.span y.i k = y.d+n := (T.same_span eq).symm.trans (by rw [ex,p.1])
  have blocks := (blk_eq_iff ..).mpr eq
  have rx := rightSpecial_of_two blocks diff
  have ry := rightSpecial_of_two blocks.symm (Ne.symm diff)
  have off (z : T.Start) (ez : T.span z.i k=z.d+n) (white : s (z.i+k)=false) :
      ¬T.Split n z := by
    rintro ⟨r,er,_,black⟩
    have := T.plus z.i k
    have := T.plus z.i r
    rcases Nat.lt_trichotomy r k with h|h|h
    · have := T.mono (i:=z.i+r) (j:=z.i+k) (by omega)
      omega
    · subst r; simp [white] at black
    · have := T.mono (i:=z.i+k) (j:=z.i+r) (by omega)
      omega
  cases a : s (x.i+k) <;> cases b : s (y.i+k)
  · exact False.elim (diff (a.trans b.symm))
  · exact .inr ⟨off x ex a, k,ey,ry,b⟩
  · exact .inl ⟨⟨k,ex,rx,a⟩,off y ey b⟩
  · exact False.elim (diff (a.trans b.symm))

def Cover (n M : Nat) : Prop :=
  ∃ r : T.Start → Nat, (∀ x, r x < M) ∧ ∀ x y, r x=r y → T.Match n x y

theorem cover_step {n N M : Nat} (big : N*T.maxLen < n)
    (one : ∀ k≥N, rightSpecialCount s k ≤ 1) (h : T.Cover n M) :
    T.Cover (n+1) (M+1) := by
  classical
  obtain ⟨r,lt,good⟩ := h
  refine ⟨fun x => if T.Split n x then M else r x, fun x => ?_, fun x y e => ?_⟩
  · have := lt x
    dsimp only
    split <;> omega
  have a := lt x
  have b := lt y
  have classEq : (T.Split n x ∧ T.Split n y) ∨
      (¬T.Split n x ∧ ¬T.Split n y ∧ r x=r y) := by
    dsimp only at e
    by_cases u : T.Split n x <;> by_cases v : T.Split n y <;> simp [u,v] at e ⊢ <;> omega
  have p : T.Match n x y := by
    rcases classEq with ⟨⟨k,ex,rx,_⟩,⟨l,ey,ry,_⟩⟩|⟨_,_,e⟩
    · exact T.unique_fork big one ⟨k,ex,rx⟩ ⟨l,ey,ry⟩
    · exact good x y e
  refine ⟨p.1,fun k hk => ?_⟩
  by_cases small : T.span x.i k < x.d+n
  · exact p.2 k small
  apply Classical.byContradiction
  intro diff
  rcases T.split_of_diff p k (by omega) diff with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
    rcases classEq with ⟨u,v⟩|⟨u,v,_⟩ <;> contradiction

theorem seed_cover (n : Nat) : ∃ M, T.Cover n M := by
  let L := n + T.maxLen
  let B := 2^L
  have bound (x : T.Start) : x.d < T.maxLen := Nat.lt_of_lt_of_le x.valid (T.cap _)
  refine ⟨T.maxLen * B, fun x => x.d*B+blk s x.i L, fun x => ?_, fun x y eq => ?_⟩
  · have := Nat.mul_le_mul_right B (bound x)
    rw [Nat.succ_mul] at this
    have : blk s x.i L < B := blk_lt ..
    dsimp only
    omega
  · dsimp only at eq
    have ax : blk s x.i L < B := blk_lt ..
    have ay : blk s y.i L < B := blk_lt ..
    have d : x.d=y.d := by
      rcases Nat.lt_trichotomy x.d y.d with h|h|h
      · have := Nat.mul_le_mul_right B h
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right B h
        rw [Nat.succ_mul] at this
        omega
    rw [d] at eq
    refine ⟨d,fun k hk => (blk_eq_iff ..).mp (Nat.add_left_cancel eq) k ?_⟩
    have := bound x
    have := (T.bounds x.i k).1
    dsimp [L]
    omega

/-- A match forces agreement at every offset of every tile that
the two windows visit, even with an incomplete first or last tile. -/
theorem read_match {α : Type} {f : Nat → α}
    (read : ∀ i j, s i=s j → ∀ d<T.len (s i), f (T.c i+d)=f (T.c j+d))
    {x y : T.Start} {n} (p : T.Match n x y) (u : Nat) (hu : u<n) :
    f (T.time x+u) = f (T.time y+u) := by
  obtain ⟨z,hz⟩ := T.locate (T.time x+u)
  unfold time at *
  have vt := z.valid
  have le : x.i≤z.i := by
    apply Classical.byContradiction
    intro bad
    have := T.mono (i:=z.i+1) (j:=x.i) (by omega)
    rw [T.step] at this
    omega
  let k := z.i-x.i
  have e : x.i+k=z.i := by dsimp [k];omega
  have a := T.plus x.i k
  rw [e] at a
  have letter := p.2 k (by omega)
  rw [e] at letter
  have b := T.plus y.i k
  have eq := T.same_span (i:=x.i) (j:=y.i) (k:=k) (by
    intro j hj
    apply p.2
    have := T.mono (i:=x.i+j) (j:=z.i) (by omega)
    have := T.plus x.i j
    omega)
  have := p.1
  rw [← hz, read z.i (y.i+k) letter z.d vt]
  congr 1
  omega


end Tiling

/-- The first n+K+1 starting positions all give distinct n-factors,
for each fixed K and all sufficiently large n. -/
def Early {α : Type} (f : Nat → α) : Prop :=
  ∀ K : Nat, ∃ N, ∀ n≥N, ∀ i j, i<j → j≤n+K →
    (∀ u<n, f (i+u)=f (j+u)) → False

private theorem one_of_not_excess (np : ¬Rule30Jen.EventuallyPeriodic s) (fail : ¬Excess s) :
    ∃ N, ∀ n≥N, rightSpecialCount s n ≤ 1 := by
  have growth (n d : Nat) : factorCount s n + d ≤ factorCount s (n+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc n d 1, factorCount_succ]
      have := rightSpecialCount_pos np (n+d)
      omega
  have small : ∃ K, ∀ n, factorCount s n ≤ n+K := by
    apply Classical.byContradiction
    intro h
    apply fail
    intro K
    have big : ∃ m, m+K < factorCount s m := by
      apply Classical.byContradiction
      intro bad
      exact h ⟨K,fun n => Nat.le_of_not_gt (fun e => bad ⟨n,e⟩)⟩
    obtain ⟨m,b⟩ := big
    refine ⟨m,fun n hn => ?_⟩
    have e := growth m (n-m)
    rw [show m+(n-m)=n by omega] at e
    omega
  obtain ⟨K,k⟩ := small
  obtain ⟨N,stable⟩ := eventually_const (g:=fun n => factorCount s n - n) (K:=K)
    (fun n => by
      have := growth n 1
      omega)
    (fun n => by have := k n; omega)
  refine ⟨N,fun n hn => ?_⟩
  have a := stable n hn
  have b := stable (n+1) (by omega)
  have c := growth 0 n
  rw [Nat.zero_add] at c
  have := factorCount_succ s n
  omega

/-- No binary parsing of this kind has bounded additive factor excess.
The output alphabet is unrestricted. The two words may overlap, have
unequal lengths, or even agree on their full common domain. -/
theorem binary_excess {α : Type} {f : Nat → α}
    (early : Early f)
    (read : ∀ i j, s i=s j → ∀ d<T.len (s i), f (T.c i+d)=f (T.c j+d)) :
    Excess s := by
  have np : ¬Rule30Jen.EventuallyPeriodic s := by
    rintro ⟨a,p,hp,rep⟩
    obtain ⟨n,late⟩ := early (T.c (a+p))
    have inc := T.mono (i:=a) (j:=a+p) (by omega)
    apply late n (by omega) (T.c a) (T.c (a+p)) (by omega) (by omega)
    apply T.read_match (x:=⟨a,0,T.pos _⟩) (y:=⟨a+p,0,T.pos _⟩) read
    refine ⟨rfl,fun k _ => ?_⟩
    change s (a+k)=s (a+p+k)
    rw [show a+p+k=a+k+p by omega,rep _ (by omega)]
  apply Classical.byContradiction
  intro fail
  obtain ⟨N,one⟩ := one_of_not_excess np fail
  let m := N*T.maxLen+1
  obtain ⟨M,base⟩ := T.seed_cover m
  have all (a : Nat) : T.Cover (m+a) (M+a) := by
    induction a with
    | zero => exact base
    | succ a ih =>
      exact T.cover_step (N:=N) (by dsimp [m];omega) one ih
  obtain ⟨a,late⟩ := early M
  obtain ⟨r,lt,sound⟩ := all a
  let x := fun i => Classical.choose (T.locate i)
  have time (i) : T.time (x i)=i := Classical.choose_spec (T.locate i)
  have sep (i j : Nat) (ij : i<j) (hj : j<M+a+1) (eq : r (x i)=r (x j)) : False := by
    apply late (m+a) (by omega) i j ij (by omega)
    simpa only [time] using T.read_match read (sound _ _ eq)
  have bound := Rule30LeftUnbounded.pigeonhole (M+a) (M+a+1) (fun i => r (x i))
    (fun i _ => lt _) (by
      intro i j hi hj e
      rcases Nat.lt_trichotomy i j with h|h|h
      · exact False.elim (sep i j h hj e)
      · exact h
      · exact False.elim (sep j i h hi e.symm))
  omega
end Ruliology.CellularAutomata.Rule30Orbit.RenewalExcess

/-! A backward strip bound using a synchronizing sequence of inverse rows.
Depth increases to the west. The two pieces of reference data are a
uniform bound on spatial white runs and an inverse synchronization path.
No such synchronization is asserted for general, nonperiodic traces. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.Retreat
open Rule30Jen

abbrev Row := Nat → Bool
def Link (out inp : Row) :=
  ∀ d, out (d+1) = rule (inp (d+2)) (inp (d+1)) (inp d)

def K (s : Bool) (z : Bool × Bool) : Bool × Bool := (z.2,xor s (z.1 || z.2))

def scan (out : Row) (i : Nat) (z : Bool × Bool) : Nat → Bool × Bool
  | 0 => z
  | k+1 => K (out (i+k)) (scan out i z k)

def Reset (out : Row) (i j : Nat) :=
  ∀ z z', scan out i z (j+1-i) = scan out i z' (j+1-i)

def Band (u v : Row) (l r : Nat) := ∀ a, l≤a → a≤r → u a=v a

theorem scan_link {o u : Row} (link : Link o u) (i : Nat) (hi : 1≤i) (k : Nat) :
    scan o i (u (i-1), u i) k=(u (i+k-1),u (i+k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan,ih,K]
    have step := link (i+k-1)
    rw [show i+k-1+1=i+k by omega, show i+k-1+2=i+k+1 by omega] at step
    rw [step,show i+(k+1)-1=i+k by omega,show i+(k+1)=i+k+1 by omega]
    simp only [rule]
    cases u (i+k+1) <;> cases u (i+k) <;> cases u (i+k-1) <;> rfl

theorem back {o p u v : Row} (a : Link o u) (b : Link p v) {i j n : Nat}
    (hi : 1≤i) (ij : i≤j) (jn : j≤n) (sync : Reset p i j)
    (same : Band o p i n) : Band u v j (n+1) := by
  let x := (u (i-1), u i)
  let y := (v (i-1), v i)
  have matchInput (k) (hk : i+k≤n+1) : scan o i x k=scan p i x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [scan,scan,ih (by omega),same _ (by omega) (by omega)]
  have joint (k) (l : j+1-i≤k) : scan p i x k=scan p i y k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k+1=j+1-i
      · rw [e]; exact sync x y
      rw [scan,scan,ih (by omega)]
  intro r low high
  let k := max j (r-1)+1-i
  have e := (matchInput k (by dsimp [k]; omega)).trans (joint k (by dsimp [k];omega))
  unfold x y at e
  rw [scan_link a i hi,scan_link b i hi] at e
  by_cases h : r=j
  · simpa only [show i+k-1=r by dsimp [k];omega] using congrArg Prod.fst e
  · simpa only [show i+k=r by dsimp [k];omega] using congrArg Prod.snd e

/-- A reference is indexed by backward physical time h and depth d. -/
structure Path (R : Nat → Row) (l : Nat → Nat) where
  init : l 0=1
  inc : ∀ h, l h < l (h+1)
  inv : ∀ h, Link (R h) (R (h+1))
  sync : ∀ h, Reset (R h) (l h) (l (h+1))
  black : ∀ h d, 1≤d → ∃ j, d≤j ∧ j≤d+16 ∧ R h j=true
  speed : ∀ h, 512*l h ≤ 512*254 + 4995*h

def actual (age : Nat) : Row := fun d => cell age (-(d : Int))

theorem actual_link (age : Nat) : Link (actual (age+1)) (actual age) := by
  intro d
  unfold actual
  rw [cell, show -((d+1 : Nat) : Int)-1= -((d+2 : Nat) : Int) by omega,
    show -((d+1 : Nat) : Int)+1= -(d : Int) by omega]

variable {R : Nat → Row} {l : Nat → Nat} (P : Path R l)
include P

private theorem pos (k) : 1≤l k := by
  induction k with
  | zero => rw [P.init];omega
  | succ k ih => have := P.inc k; omega

private theorem move {A N : Nat} (same : Band (actual A) (R 0) 1 N)
    (k : Nat) (old : k≤A) (wide : l k + 16 ≤ N+k) :
    Band (actual (A-k)) (R k) (l k) (N+k) := by
  induction k with
  | zero => simpa only [P.init,Nat.sub_zero,Nat.add_zero] using same
  | succ k ih =>
    have step := P.inc k
    have oldStep : Link (actual (A-k)) (actual (A-(k+1))) := by
      simpa only [show A-(k+1)+1=A-k by omega] using actual_link (A-(k+1))
    exact back (n:=N+k) oldStep (P.inv k) (pos P k) (by omega) (by omega)
      (P.sync k) (ih (by omega) (by omega))

theorem cost {A N : Nat} (same : Band (actual A) (R 0) 1 N)
    (k : Nat) (old : k≤A) (wide : l k + 16 ≤ N+k) :
    N+2*k ≤ A+16 := by
  have agree := move P same k old wide
  obtain ⟨j,lo,hi,bit⟩ := P.black k (N+k-16) (by have := pos P k;omega)
  have black := (agree j (by omega) (by omega)).trans bit
  unfold actual at black
  apply Classical.byContradiction
  intro h
  rw [cell_eq_false_of_lt _ _ (by omega)] at black
  contradiction

/-- Multiplicative improvement from a reset path with the indicated
slope. The offset is absolute, independent of onset and strip length. -/
theorem multiplicative {A N : Nat} (same : Band (actual A) (R 0) 1 N) :
    5507*N ≤ 4483*A + 357174 := by
  have trivial : N ≤ A+16 := by
    by_cases short : N≤16
    · omega
    · have := cost P same 0 (by omega) (by rw [P.init];omega)
      omega
  by_cases short : N<270
  · omega
  let k := (512*(N-270))/4483
  have sp := P.speed k
  have wide : l k +16 ≤ N+k := by dsimp [k] at *; omega
  have := cost P same k (by dsimp [k];omega) wide
  dsimp [k] at *
  omega

omit P in
theorem sideways {F : Nat → Row} (upd : ∀ t, Link (F (t+1)) (F t))
    {A N : Nat} (two : ∀ t<N, actual (A+t) 0=F t 0 ∧ actual (A+t) 1=F t 1) :
    Band (actual A) (F 0) 1 N := by
  have all (d t : Nat) (inside : d+t≤N) (time : t<N) : actual (A+t) d=F t d := by
    induction d using Nat.strongRecOn generalizing t with
    | ind d ih =>
      cases d with
      | zero => exact (two t time).1
      | succ d =>
        cases d with
        | zero => exact (two t time).2
        | succ d =>
          have same := ih (d+1) (by omega) (t+1) (by omega) (by omega)
          rw [← Nat.add_assoc, actual_link (A+t) d, upd t d,
            ih (d+1) (by omega) t (by omega) time, ih d (by omega) t (by omega) time] at same
          simp only [rule] at same
          exact Bool.xor_left_inj.mp same
  intro d _ hi
  exact all d 0 hi (by omega)

theorem window {F : Nat → Row} (upd : ∀ t, Link (F (t+1)) (F t)) (common : F 0=R 0)
    {A N : Nat} (two : ∀ t<N, actual (A+t) 0=F t 0 ∧ actual (A+t) 1=F t 1) :
    5507*N ≤ 4483*A + 357174 := by
  apply multiplicative P
  rw [←common]
  exact sideways upd two

/-- Application to r consecutive complete 8-gaps. A is the physical
age at their initial pulse. The path and the periodic template are
explicit hypotheses here, supplied by a separate finite calculation. -/
theorem eight_window {F : Nat → Row} (upd : ∀ t, Link (F (t+1)) (F t))
    (common : F 0=R 0)
    (clock : ∀ t, F t 0=decide (t%3≠0))
    (west : ∀ t, F t 1=decide (t%24=0 ∨ t%3=2))
    {A r : Nat} (wall : ∀ t, cell (A+t) 0=decide (t%3≠0))
    (pulse : ∀ k≤8*r, cell (A+3*k) 1=decide (k%8≠0)) :
    5507*(24*r+3) ≤ 4483*A + 357174 := by
  apply window P upd common
  intro t ht
  refine ⟨(wall t).trans (clock t).symm,?_⟩
  rw [west]
  change cell (A+t) (-1) = _
  have e : cell (A+t+1) 0 = rule (cell (A+t) (-1)) (cell (A+t) 0) (cell (A+t) 1) := rfl
  rw [Nat.add_assoc,wall,wall,rule] at e
  by_cases a : t%3=0
  · have east : cell (A+t) 1=decide (t/3%8≠0) := by
      simpa only [show 3*(t/3)=t by omega] using pulse (t/3) (by omega)
    rw [east] at e
    by_cases b : t%24=0
    · simp [a,show (t+1)%3≠0 by omega,show t/3%8=0 by omega,b] at e ⊢
      exact e
    · simp [a,show (t+1)%3≠0 by omega,show t/3%8≠0 by omega,b] at e ⊢
      exact e
  · by_cases b : t%3=2
    · simp [b,show (t+1)%3=0 by omega] at e ⊢
      exact e
    · simp [a,b,show (t+1)%3≠0 by omega,show t%24≠0 by omega] at e ⊢
      exact e

end Ruliology.CellularAutomata.Rule30Orbit.Retreat

/-! A binary return directive for the singleton has unbounded additive
complexity if each tile fixes the center and the eastern OR mask.
This includes arbitrary aligned returns of a hypothetical periodic center. -/
namespace Ruliology.CellularAutomata.Rule30Orbit.Rule30BinaryReturn
open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity
open Rule30DrivenEdgeRepetition RenewalExcess

/-- The masked three-symbol observation. -/
def joint (A t : Nat) := (center (A+t), orCol (A+t))

private theorem joint_west (A t : Nat) :
    drivenParity (leftInt A) (fun u => center (A+u) && center (A+u+1)) t =
      xor (center (A+t+1)) (orCol (A+t)) := by
  rw [drivenParity, ← singleton_leftInt_eq_drivenL, testBit_leftInt]
  change cell (A+t) (-1) =
    xor (rule (cell (A+t) (-1)) (cell (A+t) 0) (cell (A+t) 1))
      (cell (A+t) 0 || cell (A+t) 1)
  unfold rule
  cases cell (A+t) (-1) <;> cases (cell (A+t) 0 || cell (A+t) 1) <;> rfl

/-- An unconditional form of the repeated-window deficit for the joint
observation starting at any positive age. -/
theorem joint_early {A : Nat} (old : 1≤A) : Early (joint A) := by
  intro K
  obtain ⟨k,lo,hi⟩ := exists_dyadic_band (singleton_leftInt_pos old)
  let b := fun u => center (A+u) && center (A+u+1)
  obtain ⟨W,pay⟩ := driven_factor_repetition_deficit lo hi b 0 (K+2)
  refine ⟨W+1,fun n big i j ij bound same => ?_⟩
  have e (u : Nat) (h : u<n) : center (A+(i+u)) = center (A+(j+u)) :=
    congrArg Prod.fst (same u h)
  have d (u : Nat) (h : u<n) : orCol (A+(i+u)) = orCol (A+(j+u)) :=
    congrArg Prod.snd (same u h)
  have next (u : Nat) (h : u+1<n) :
      center (A+(i+u)+1) = center (A+(j+u)+1) := by
    simpa only [Nat.add_assoc] using e (u+1) h
  have align : ∀ u, u+1<n-1 → b (i+u)=b (j+u) := by
    intro u hu
    dsimp only [b]
    rw [e u (by omega),next u (by omega)]
  have equal : seg (drivenParity (leftInt A) b) i (n-1) =
      seg (drivenParity (leftInt A) b) j (n-1) := by
    apply (seg_eq_iff ..).mpr
    intro u hu
    dsimp only [b]
    rw [joint_west,joint_west,d u (by omega),next u (by omega)]
  have := pay (n-1) (by omega) i j (by omega) ij align equal
  omega

/-- Any two nonempty words coding a suffix of the joint observation,
with arbitrary positive lengths and no unique parsing requirement. -/
theorem joint_excess {A : Nat} (old : 1≤A) {s : Nat → Bool} (T : Tiling s)
    (read : ∀ i j, s i=s j → ∀ d<T.len (s i),
      joint A (T.c i+d)=joint A (T.c j+d)) : Excess s :=
  binary_excess T (joint_early old) read

private theorem same_phase {P A : Nat}
    (per : ∀ t, center (A+t+P)=center (A+t)) (i r : Nat) :
    center (A+(P*i+r)) = center (A+r) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,show A+(P*i+P+r)=A+(P*i+r)+P by omega,per,ih]

/-- For any proposed period P, measure time in complete periods.
A binary tiling of the eastern OR readings on these periods
must have p(n) - n tending to infinity, even with unequal tile lengths. -/
theorem periodic_mask_excess {A P : Nat} (old : 1≤A) (positive : 0<P)
    (per : ∀ t, center (A+t+P)=center (A+t))
    {s : Nat → Bool} (T : Tiling s)
    (read : ∀ i j, s i=s j → ∀ d<P*T.len (s i),
      orCol (A+(P*T.c i+d))=orCol (A+(P*T.c j+d))) : Excess s := by
  let S : Tiling s := {
    len := fun b => P*T.len b
    pos := fun b => Nat.mul_pos positive (T.pos b)
    c := fun i => P*T.c i
    zero := by rw [T.zero,Nat.mul_zero]
    step := fun i => by rw [T.step,Nat.mul_add] }
  apply joint_excess old S
  intro i j eq d hd
  exact Prod.ext ((same_phase per (T.c i) d).trans (same_phase per (T.c j) d).symm)
    (read i j eq d hd)

/-- In particular the order of 8 and 15 in the surviving candidate
cannot have bounded additive complexity. The statement also works for
any other pair of positive pulse spacings. -/
theorem gap_order_excess {A : Nat} (old : 1≤A)
    (wall : ∀ t, center (A+t)=decide (t%3≠0))
    {s : Nat → Bool} (T : Tiling s)
    (pulses : ∀ i u, u<T.len (s i) →
      cell (A+3*(T.c i+u)) 1 = decide (u≠0)) : Excess s := by
  apply periodic_mask_excess (P:=3) old (by decide) _ T
  · intro i j eq d hd
    have color (k : Nat) (h : d<3*T.len (s k)) :
        orCol (A+(3*T.c k+d)) =
        (decide (d%3≠0) || decide (d/3≠0)) := by
      change (center (A+(3*T.c k+d)) || cell (A+(3*T.c k+d)) 1)=_
      rw [wall,show (3*T.c k+d)%3=d%3 by omega]
      by_cases zero : d%3=0
      · rw [show 3*T.c k+d=3*(T.c k+d/3) by omega,pulses _ _ (by omega)]
      · simp [zero]
    rw [color i hd,color j (by rw [←eq];exact hd)]
  · intro u
    rw [Nat.add_assoc,wall,wall,show (u+3)%3=u%3 by omega]

end Ruliology.CellularAutomata.Rule30Orbit.Rule30BinaryReturn
