module

public import Ruliology.CellularAutomata.Rule30DrivenRightCode
public import Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics

/-!
# The degree needed to detect a black cell far from the right edge of Rule 30

Reading from the right tip, a test at L may signal 1 only when a black
cell occurs in one fixed finite window starting at depth 2*L. The test
is a binary sequence of ordinary ages. Its degree d means that its d-th
forward XOR difference is constantly true.

The least possible degree is at least L. Either degree L works for
every L, or for some B every sufficiently large dyadic clock supplies
an L at which even degree 2*L-B is insufficient. The first alternative
is equivalent to the finite-point form of Eric Rowland's Conjecture 1.

Counting r different ordinary-time classes sharpens the dyadic bound
to 2-1/(2^r-1) times the width parameter, less a fixed allowance.
In particular a divergent saving from 5/3 on the dyadic widths alone
suffices for the conjecture.

We use the moving-edge rule, power-of-two returns and the growth
theorem from Rule30DrivenRightCode. The degree convention and dyadic
identity agree with Rule30MahlerDegreeDynamics (PR 617). No bound on periods
as a function of depth is needed. The conjecture remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteDegree

open Ruliology.CellularAutomata.Rule30DrivenRightCode
set_option autoImplicit false

abbrev Ray := Nat → Bool

open Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics (difference)

private theorem der_add (n m : Nat) (a : Ray) :
    difference (n+m) a = difference n (difference m a) := by
  induction n with
  | zero => simp [difference]
  | succ n ih => rw [Nat.succ_add, difference, ih]; rfl

private theorem zero_der (n : Nat) : difference n (fun _ => false) = fun _ => false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [difference,ih]; rfl

abbrev Degree (d : Nat) (a : Ray) := Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.HasDegree a d

private theorem degree_zero {d : Nat} {a : Ray} (h : Degree d a) :
    difference (d+1) a = fun _ => false := by
  funext t
  simp only [difference,h t,h (t+1)]
  rfl

private theorem kill_more {n : Nat} {a : Ray} (h : difference n a = fun _ => false)
    (m : Nat) (hm : n ≤ m) : difference m a = fun _ => false := by
  rw [← Nat.sub_add_cancel hm, der_add,h,zero_der]

private theorem periodic {d k : Nat} {a : Ray} (h : Degree d a)
    (hd : d < 2^k) (t : Nat) : a (t+2^k) = a t := by
  exact (Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.period_iff_degree_lt (f := a) (d := d) h k).2 hd t

private theorem no_gap {d : Nat} {a : Ray} (h : Degree d a) (t : Nat)
    (z : ∀ i, i ≤ d → a (t+i) = false) : False := by
  suffices difference d a t = false by rw [h] at this; contradiction
  clear h
  induction d generalizing t with
  | zero => exact z 0 (by omega)
  | succ d ih =>
    simp only [difference]
    rw [ih (t+1) (fun i hi => by rw [show t+1+i = t+(i+1) by omega]; exact z _ (by omega)),
      ih t (fun i hi => z _ (by omega))]
    rfl

private theorem der_xor (f g : Ray) (d t : Nat) :
    difference d (fun i => f i ^^ g i) t = (difference d f t ^^ difference d g t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    simp only [difference,ih]
    generalize difference d f (t+1) = a, difference d f t = b, difference d g (t+1) = c, difference d g t = e
    cases a <;> cases b <;> cases c <;> cases e <;> rfl

/-- The j-th Pascal column, binomial(t,j) modulo two. -/
def pascal : Nat → Nat → Bool
  | 0, _ => true
  | _+1, 0 => false
  | j+1, t+1 => pascal (j+1) t ^^ pascal j t

theorem pascal_degree (j : Nat) : Degree j (pascal j) := by
  induction j with
  | zero => intro t; simp [difference,pascal]
  | succ j ih =>
    have eq : difference 1 (pascal (j+1)) = pascal j := by
      funext i
      simp only [difference, pascal]
      cases pascal (j+1) i <;> cases pascal j i <;> rfl
    intro i
    rw [der_add,eq]
    exact ih i

theorem pascal_before {j t : Nat} (h : t < j) : pascal j t = false := by
  induction t generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => simp [pascal]
  | succ t ih =>
    obtain ⟨q,rfl⟩ : ∃ q, j = q+1 := ⟨j-1,by omega⟩
    rw [pascal,ih (by omega),ih (by omega)]
    rfl

/-! ## What a white interval certifies -/

abbrev row (t : Nat) := Ui t delta

def EmptyFrom (m : Nat) (x : Ray) : Prop := ∀ i, m ≤ i → x i = false

def Blank (L n t : Nat) : Prop := ∀ i, 2*L ≤ i → i < n → row t i = false

/-- A positive reading certifies a black bit somewhere in [2L,n). -/
def Test (L n d : Nat) (a : Ray) : Prop :=
  Degree d a ∧ ∀ t, Blank L n t → a t = false

def Feasible (L d : Nat) : Prop := ∃ n a, Test L n d a

def Closure (x : Ray) : Prop := ∀ n, ∃ t, Agree n x (row t)

def Ordinary (x : Ray) : Prop := ∃ t, x = row t

def Rowland : Prop :=
  ∀ x, Closure x → (∃ m, EmptyFrom m x) → Ordinary x

private theorem height (t : Nat) :
    row t (2*t) = true ∧ ∀ d, 2*t < d → row t d = false := by
  simpa [row] using Ui_top delta 0 rfl (by intro d hd; simp [delta,show d ≠ 0 by omega]) t

private theorem before {L n t : Nat} (h : t < L) : Blank L n t :=
  fun i hi _ => (height t).2 i (by omega)

/-- Every window and every admissible test have this lower bound. -/
theorem cost_floor {L d : Nat} (h : Feasible L d) : L ≤ d := by
  obtain ⟨n,a,deg,hit⟩ := h
  exact Nat.le_of_not_gt fun lo =>
    no_gap deg 0 fun i hi => hit _ (before (by omega))

private theorem row_period {n k : Nat} (p : Agree n (row (2^k)) delta)
    (t : Nat) : Agree n (row (t+2^k)) (row t) := by
  unfold row
  rw [Ui_add]
  exact Ui_agree p t

/-- The single cell at the start of the window already has finite degree. -/
theorem test_exists (L : Nat) : ∃ d, d < 2^(2*L+1) ∧ Feasible L d := by
  let a : Ray := fun i => row i (2*L)
  have p (t : Nat) : a (t+2^(2*L+1)) = a t :=
    row_period (Ui_period (2*L+1) delta) t _ (by omega)
  obtain ⟨d,hd,ha⟩ := Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.degree_of_dyadic_period (f := a) (e := 2*L+1) p ⟨L,(height L).1⟩
  exact ⟨d,hd,2*L+1,a,ha,fun _ h => h _ (by omega) (by omega)⟩

private theorem expand {b : Nat} {x : Ray} (h : EmptyFrom b x) (t : Nat) :
    EmptyFrom (b+2*t) (Ui t x) := by
  induction t with
  | zero => simpa [Ui] using h
  | succ t ih =>
    intro j hj
    obtain ⟨j,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    simp [Ui,U,pre,ih _ (show b+2*t ≤ j+2 by omega),
      ih _ (show b+2*t ≤ j+1 by omega),ih _ (show b+2*t ≤ j by omega)]

private theorem advanced {B L n t : Nat} {x : Ray} (h : Agree n x (row t))
    (e : EmptyFrom (2*B) x) (i : Nat) (hi : B+i ≤ L) :
    Blank L n (t+i) := by
  intro j hj hj'
  unfold row
  rw [Nat.add_comm t,Ui_add]
  exact ((Ui_agree h i) j hj').symm.trans (expand e i _ (by omega))

private theorem shrink {m n : Nat} {x y : Ray} (h : Agree n x y) (mn : m ≤ n) :
    Agree m x y := fun j hj => h j (by omega)

private theorem mod_of_period {α : Type} {a : Nat → α} {p : Nat}
    (hp : ∀ i, a (i+p) = a i) (t : Nat) : a t = a (t%p) := by
  have e (k m : Nat) : a (m+p*k) = a m := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,hp,ih]
  exact (congrArg a (Nat.mod_add_div t p).symm).trans (e _ _)

private theorem row_reduce {n k : Nat} (p : Agree n (row (2^k)) delta) (t : Nat) :
    Agree n (row t) (row (t%2^k)) :=
  fun i hi => mod_of_period (a := fun j => row j i) (fun j => row_period p j i hi) t

/-! ## Two consecutive stretches on the same dyadic clock -/

/-- Given residue u on a p-clock, pick the smaller of the forward
distance to u and the reverse distance plus B-1. -/
def scale (B p u : Nat) := min u (p-u+B-1)

private theorem join_zero {B L k d u n : Nat} {a : Ray}
    (h : Test L n d a) (hu : u < 2^k) (_hb : B ≤ u)
    (eq : L = scale B (2^k) u)
    (second : ∀ i, B+i ≤ L → a (u+i) = false) :
    2*L < d+B := by
  apply Nat.lt_of_not_ge
  intro low
  unfold scale at eq
  by_cases small : u ≤ 2^k-u+B-1
  · have e : L = u := by omega
    apply no_gap h.1 0
    intro i hi
    by_cases first : i < L
    · exact h.2 _ (before (by omega))
    rw [show 0+i = u+(i-u) by omega]
    exact second _ (by omega)
  · have e : L = 2^k-u+B-1 := by omega
    apply no_gap h.1 u
    intro i hi
    by_cases first : u+i < 2^k
    · exact second i (by omega)
    rw [show u+i = (u+i-2^k)+2^k by omega,periodic h.1 (by omega)]
    exact h.2 _ (before (by omega))

/-- Finite obstruction. Even one age with this much white padding
forces a strict jump in the cost for all tests ending by n. -/
theorem clock_barrier {B n t k d m : Nat} {a : Ray}
    (blank : Blank B n t) (hb : B ≤ t%2^k) (hm : m ≤ n)
    (test : Test (scale B (2^k) (t%2^k)) m d a) :
    2*scale B (2^k) (t%2^k) < d+B := by
  let L := scale B (2^k) (t%2^k)
  let x := fun i => if i < 2*B then row t i else false
  have ax : Agree m x (row t) := by
    intro j hj
    unfold x
    split
    · rfl
    · exact (blank j (by omega) (by omega)).symm
  have e : EmptyFrom (2*B) x := by
    intro j hj
    simp [x,Nat.not_lt.mpr hj]
  have hu := Nat.mod_lt t (Nat.pow_pos (a := 2) (n := k) (by decide))
  by_cases hi : d < 2^k
  · apply join_zero test hu hb rfl
    intro i h
    have eq := mod_of_period (a := fun j => a (j+i))
      (p := 2^k) (fun j => by
        rw [show j+2^k+i = j+i+2^k by omega,periodic test.1 hi]) t
    exact eq.symm.trans (test.2 _ (advanced ax e i h))
  · unfold scale
    omega

/-- A test at the selected width excludes a whole residue class
from every all-white interval beginning at depth 2B. -/
theorem block_class {B k u d n : Nat} {a : Ray} (hu : B ≤ u)
    (test : Test (scale B (2^k) u) n d a) (low : d+B ≤ 2*scale B (2^k) u)
    (t : Nat) (ht : t%2^k = u) : ∃ j, 2*B ≤ j ∧ j < n ∧ row t j = true := by
  subst u
  apply Classical.byContradiction
  intro no
  have z : Blank B n t := by
    intro j hj hn
    cases h : row t j with
    | false => rfl
    | true => exact False.elim (no ⟨j,hj,hn,h⟩)
  exact Nat.not_lt.mpr low (clock_barrier z hu (Nat.le_refl _) test)

/-! ## A certificate for all finite candidates fitting in 2B sites -/

private theorem eq_short {x y : Ray} {n : Nat}
    (h : Agree n x y) (hx : EmptyFrom n x) (hy : EmptyFrom n y) : x = y := by
  funext j
  by_cases hj : j < n
  · exact h j hj
  · exact (hx j (by omega)).trans (hy j (by omega)).symm

private theorem highest (x : Ray) (b : Nat) (h : EmptyFrom b x) (tip : x 0 = true) :
    ∃ j, x j = true ∧ ∀ i, j < i → x i = false := by
  induction b with
  | zero => simp [h 0 (by omega)] at tip
  | succ b ih =>
    cases e : x b with
    | true => exact ⟨b,e,h⟩
    | false =>
      apply ih
      intro i hi
      by_cases he : b = i
      · exact he ▸ e
      · exact h i (by omega)

/-- The first and last short pieces of a clock cannot hide an extra
point. Here even the *single* residue u is enough. -/
private theorem middle {B M k u : Nat} {x : Ray} (hb : B ≤ M)
    (e : EmptyFrom (2*B) x) (bad : ¬ Ordinary x)
    (p : Agree (2*M+1) (row (2^k)) delta) (hu : u < 2^k)
    (h : Agree (2*M+1) x (row u)) : M ≤ scale B (2^k) u := by
  unfold scale
  have lo : M < u := by
    apply Nat.lt_of_not_ge
    intro le
    exact bad ⟨u,eq_short h (fun j hj => e j (by omega))
      (fun j hj => (height u).2 _ (by omega))⟩
  by_cases hi : M ≤ 2^k-u+B-1
  · omega
  have tip : x 0 = true := by
    rw [h 0 (by omega)]
    have same (a : Nat) : row a 0 = true := by
      induction a with
      | zero => rfl
      | succ a ih => simpa [row,Ui,U,pre] using ih
    exact same u
  obtain ⟨j,hj,z⟩ := highest x _ e tip
  have bound : j < 2*B := Nat.lt_of_not_ge fun le => by rw [e j le] at hj; contradiction
  let v := 2^k-u
  have back : Agree (2*M+1) (Ui v x) delta := by
    have f := Ui_agree h v
    unfold row at f p
    rw [← Ui_add,show v+u = 2^k by unfold v; omega] at f
    exact fun i hi => (f i hi).trans (p i hi)
  have jv : j+2*v < 2*M+1 := by unfold v; omega
  have top := (Ui_top x j hj z v).1
  rw [back _ jv] at top
  simp [delta] at top
  unfold v at top
  omega

/-- A putative extra finite point forces a bad scale on every large
dyadic return. The precision of the proposed test is unrestricted. -/
theorem obstruction {B M k : Nat} {x : Ray} (hb : B ≤ M)
    (cl : Closure x) (e : EmptyFrom (2*B) x) (bad : ¬ Ordinary x)
    (p : Agree (2*M+1) (row (2^k)) delta) :
    ∃ L, M ≤ L ∧ 2*L < 2^k+B ∧ ∀ d, Feasible L d → 2*L < d+B := by
  let N := 2*M+1
  -- Take one spatial cutoff sufficient for the finite list of tests.
  let lim := 2^k+B
  by_cases yes : ∃ L, M ≤ L ∧ 2*L < lim ∧ ∀ d, Feasible L d → 2*L < d+B
  · exact yes
  have get (L : Nat) (hL : M ≤ L) (hi : 2*L < lim) :
      ∃ d m a, Test L m d a ∧ d+B ≤ 2*L := by
    apply Classical.byContradiction
    intro none
    apply yes
    refine ⟨L,hL,hi,?_⟩
    rintro d ⟨m,a,w⟩
    exact Nat.lt_of_not_ge fun le => none ⟨d,m,a,w,le⟩
  have joint (l : Nat) : ∃ n, N ≤ n ∧
      ∀ L, L < l → M ≤ L → 2*L < lim →
        ∃ d m a, Test L m d a ∧ d+B ≤ 2*L ∧ m ≤ n := by
    induction l with
    | zero => exact ⟨N,Nat.le_refl _,fun _ h => by omega⟩
    | succ l ih =>
      obtain ⟨n,hn,w⟩ := ih
      by_cases a : M ≤ l ∧ 2*l < lim
      · obtain ⟨d,m,f,b,c⟩ := get l a.1 a.2
        refine ⟨n+m,by omega,?_⟩
        intro L hL ge hi
        by_cases eq : L = l
        · subst L; exact ⟨d,m,f,b,c,by omega⟩
        obtain ⟨i,j,g,u0,v0,z0⟩ := w L (by omega) ge hi
        exact ⟨i,j,g,u0,v0,by omega⟩
      · refine ⟨n,hn,fun L hL ge hi => w L ?_ ge hi⟩
        omega
  obtain ⟨n,hn,ws⟩ := joint lim
  obtain ⟨j,ag⟩ := cl n
  let v := j%2^k
  have hv : v < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have av : Agree N x (row v) := fun i hi =>
    (ag i (by omega)).trans (row_reduce p j i hi)
  have ge := middle hb e bad p hv av
  have lt : 2*scale B (2^k) v < lim := by unfold scale lim; omega
  obtain ⟨d,m,a,a0,a1,a2⟩ := ws _ (by omega) ge lt
  have blank : Blank B n j := fun i bi ni => (ag i ni).symm.trans (e i bi)
  exact False.elim (Nat.not_lt.mpr a1 (clock_barrier blank
    (show B ≤ v by unfold scale at ge; omega) a2 a0))

/-! ## The exact lower bound when all finite points are ordinary -/

/-- Every polynomial sequence of degree at most d agrees at two
phases where an exact degree d sequence agrees at all future dates. -/
private theorem compare {d : Nat} {f g : Ray} {i j : Nat}
    (hd : Degree d f) (same : ∀ t, f (i+t) = f (j+t))
    (hg : difference (d+1) g = fun _ => false) : g i = g j := by
  have s (r t : Nat) : difference r f (i+t) = difference r f (j+t) := by
    induction r generalizing t with
    | zero => exact same t
    | succ r ih => simp only [difference,Nat.add_assoc,ih]
  suffices ∀ b, b ≤ d+1 → ∀ a : Ray, difference b a = (fun _ => false) → a i = a j from
    this _ (Nat.le_refl _) _ hg
  intro b
  induction b with
  | zero =>
    intro _ a e
    change a = _ at e
    rw [e]
  | succ b ih =>
    intro hb a e
    have k : ∀ t, difference b a (t+1) = difference b a t := fun t =>
      (show ∀ x y : Bool, (x ^^ y) = false → x = y by
        intro x y; cases x <;> cases y <;> decide) _ _ (congrFun e t)
    have const (t : Nat) : difference b a t = difference b a 0 := by
      induction t with
      | zero => rfl
      | succ t h => rw [k,h]
    cases z : difference b a 0 with
    | false => exact ih (by omega) a (funext fun t => (const t).trans z)
    | true =>
      let q := difference (d-b) f
      have h : difference b (fun t => a t ^^ q t) = (fun _ => false) := by
        funext t
        unfold q
        rw [der_xor,const,z,← der_add,show b+(d-b) = d by omega,hd t]
        rfl
      have ss : q i = q j := s (d-b) 0
      have u := ih (by omega) _ h
      rw [ss] at u
      generalize a i = x, a j = y, q j = w at *
      cases x <;> cases y <;> cases w <;> simp_all

private theorem pascal_agree {i j L : Nat} (ag : Agree (2*L+1) (row i) (row j)) :
    pascal L i = pascal L j := by
  let f : Ray := fun t => row t (2*L)
  have p (t : Nat) : f (t+2^(2*L+1)) = f t :=
    row_period (Ui_period (2*L+1) delta) t _ (by omega)
  obtain ⟨d,hd,deg⟩ := Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.degree_of_dyadic_period (f := f) (e := 2*L+1) p ⟨L,(height L).1⟩
  have enough : L ≤ d := cost_floor ⟨2*L+1,f,deg,fun _ h => h _ (by omega) (by omega)⟩
  apply compare deg _ (kill_more (degree_zero (pascal_degree L)) _ (by omega))
  intro t
  unfold f row
  rw [Nat.add_comm i t,Nat.add_comm j t, Ui_add, Ui_add]
  exact Ui_agree ag t _ (by omega)

private def cut (L i : Nat) : Ray :=
  fun j => if j < 2*L then row i j else false

private theorem finite_cover {L : Nat} (truth : ∀ x, Closure x → EmptyFrom (2*L) x → Ordinary x)
    (i : Nat) : ∃ n, 2*L+1 ≤ n ∧ ∀ t, Agree n (cut L i) (row t) → pascal L t = false := by
  by_cases inside : Closure (cut L i)
  · have e : EmptyFrom (2*L) (cut L i) := by intro j hj; simp [cut,Nat.not_lt.mpr hj]
    obtain ⟨a,ha⟩ := truth _ inside e
    have lo : a < L := by
      apply Nat.lt_of_not_ge
      intro hi
      rw [ha] at e
      exact absurd (e (2*a) (by omega)) (by rw [(height a).1]; decide)
    refine ⟨2*L+1,by omega,?_⟩
    intro t ht
    rw [ha] at ht
    rw [← pascal_agree ht, pascal_before lo]
  · unfold Closure at inside
    obtain ⟨n,hn⟩ := Classical.not_forall.mp inside
    exact ⟨n+2*L+1,by omega,fun t ht => False.elim (hn ⟨t,shrink ht (by omega)⟩)⟩

/-- If all the finite points fitting in this box are ordinary, a
single fixed Pascal column works for the whole box. -/
theorem optimal {L : Nat} (truth : ∀ x, Closure x → EmptyFrom (2*L) x → Ordinary x) :
    ∃ n, Test L n L (pascal L) := by
  have cov (m : Nat) : ∃ n, 2*L+1 ≤ n ∧
      ∀ i, i < m → ∀ t, Agree n (cut L i) (row t) → pascal L t = false := by
    induction m with
    | zero => exact ⟨2*L+1,by omega,fun _ hi => by omega⟩
    | succ m ih =>
      obtain ⟨u,hu,cu⟩ := ih
      obtain ⟨v,hv,cv⟩ := finite_cover truth m
      refine ⟨u+v,by omega,?_⟩
      intro i hi t ht
      by_cases h : i = m
      · subst i
        exact cv t (shrink ht (by omega))
      exact cu i (by omega) t (shrink ht (by omega))
  obtain ⟨n,hn,b⟩ := cov (2^(2*L))
  refine ⟨n,pascal_degree L,?_⟩
  intro t z
  apply b (t%2^(2*L)) (Nat.mod_lt _ (Nat.pow_pos (by decide))) t
  intro j hj
  unfold cut
  split
  · exact (row_reduce (Ui_period (2*L) delta) t j (by omega)).symm
  · exact (z j (by omega) hj).symm

/-! ## Consequences for the integer-point question -/

/-- To exclude every extra point fitting in 2B sites, one finite
interval of test widths suffices. Any dyadic return through 2M+1
sites can be used, for example 2^(2*M+1). -/
theorem finite_range {B M k : Nat} (hb : B ≤ M)
    (p : Agree (2*M+1) (row (2^k)) delta)
    (tests : ∀ L, M ≤ L → 2*L < 2^k+B → ∃ d, Feasible L d ∧ d+B ≤ 2*L) :
    ∀ x, Closure x → EmptyFrom (2*B) x → Ordinary x := by
  intro x cl e
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,hL,lim,a⟩ := obstruction hb cl e bad p
  obtain ⟨d,f,g⟩ := tests L hL lim
  exact Nat.not_lt.mpr g (a d f)

/-- An arbitrarily slow divergent saving from 2L suffices. For
different savings the starting point and all the tests may change. -/
theorem white_degree_iff :
    Rowland ↔ ∀ B, ∃ M, ∀ L, M ≤ L → ∃ d, Feasible L d ∧ d+B ≤ 2*L := by
  constructor
  · intro H B
    refine ⟨B,fun L hl => ?_⟩
    obtain ⟨n,a⟩ := optimal (L := L) (fun x h e => H x h ⟨_,e⟩)
    exact ⟨L,⟨n,pascal L,a⟩,by omega⟩
  · rintro H x cl ⟨B,e⟩
    obtain ⟨b,hb⟩ := H B
    let M := b+B
    have tests (L : Nat) (hL : M ≤ L) (_ : 2*L < 2^(2*M+1)+B) :
        ∃ d, Feasible L d ∧ d+B ≤ 2*L := hb L (by unfold M at hL; omega)
    exact finite_range (B := B) (M := M) (by unfold M; omega)
      (Ui_period (2*M+1) delta) tests x cl (fun i hi => e i (by omega))

/-- Conversely the fixed Pascal tests of minimum degree already
characterize the same property. -/
theorem pascal_iff :
    Rowland ↔ ∀ L, ∃ n, Test L n L (pascal L) := by
  constructor
  · intro H L
    exact optimal (fun x h e => H x h ⟨_,e⟩)
  · intro H
    apply white_degree_iff.mpr
    intro B
    refine ⟨B,fun L hl => ?_⟩
    obtain ⟨n,a⟩ := H L
    exact ⟨L,⟨n,pascal L,a⟩,by omega⟩

/-! ## Packing several possible finite points on dyadic clocks -/

/-- There are arbitrarily accurate white completions at this time
residue. The endpoint can be chosen after the test is known. -/
def Target (B k u : Nat) : Prop :=
  u < 2^k ∧ ∀ m, ∃ t, t % 2^k = u ∧ Blank B m t

private theorem target_zero {B : Nat} (hb : 0 < B) (k : Nat) :
    Target B k 0 := by
  refine ⟨Nat.pow_pos (by decide),fun m => ⟨0,by simp,?_⟩⟩
  intro j hj _
  exact (height 0).2 j (by omega)

private theorem stretch {B p n d k u : Nat} {a : Ray}
    (ht : Test p n d a) (hd : d < 2^k) (hu : Target B k u)
    (i : Nat) (hi : B+i ≤ p) : a (u+i) = false := by
  obtain ⟨t,eq,b⟩ := hu.2 n
  let x := fun j => if j < 2*B then row t j else false
  have ax : Agree n x (row t) := by
    intro j hj
    unfold x
    split
    · rfl
    · exact (b j (by omega) hj).symm
  have e : EmptyFrom (2*B) x := by
    intro j hj
    simp [x,Nat.not_lt.mpr hj]
  have r := mod_of_period (a := fun j => a (j+i))
    (p := 2^k) (fun j => by
      rw [show j+2^k+i = j+i+2^k by omega,periodic ht.1 hd]) t
  rw [eq] at r
  exact r.symm.trans (ht.2 _ (advanced ax e i hi))

/-- A second forbidden interval starting in the second half must
reach the end of the clock. Otherwise the degree of the second half
would be too small to accommodate that many consecutive zeros. -/
private theorem reach_end {B p n d k v : Nat} {a : Ray}
    (hp : p = 2^k) (ht : Test p n d a) (hd : d+B < 2*p)
    (hv : Target B (k+1) v) (ge : p ≤ v) : B+2*p ≤ v+p+1 := by
  have f := cost_floor (show Feasible p d from ⟨n,a,ht⟩)
  have eq : 2^(k+1) = 2*p := by rw [Nat.pow_succ, hp, Nat.mul_comm]
  have h : Degree (d-p) (difference p a) := by
    intro i
    rw [← der_add,Nat.sub_add_cancel f]
    exact ht.1 i
  apply Nat.le_of_not_gt
  intro small
  apply no_gap h (v-p)
  intro i hi
  rw [hp,Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.dyadic_difference,← hp,show v-p+i+p = v+i by omega]
  rw [stretch ht (by omega) hv i (by omega), ht.2 _ (before (by omega))]
  rfl

private theorem combine {B p n d k u v : Nat} {a : Ray}
    (hp : p = 2^k) (ht : Test p n d a) (hd : d+B < 2*p)
    (hu : Target B (k+1) u) (lo : u < p)
    (hv : v = 2*p ∨ Target B (k+1) v) (ge : p ≤ v) :
    p+u+(2*p-v) ≤ d+B := by
  have eq : 2^(k+1) = 2*p := by rw [Nat.pow_succ,hp,Nat.mul_comm]
  have lim : v ≤ 2*p := by
    rcases hv with h|h
    · omega
    · have := h.1; omega
  apply Nat.le_of_not_gt
  intro sm
  apply no_gap ht.1 v
  intro i hi
  by_cases first : v+i < 2*p
  · rcases hv with h|h
    · omega
    have := reach_end hp ht hd h ge
    exact stretch ht (by omega) h i (by omega)
  rw [show v+i = (v+i-2*p)+2^(k+1) by omega,periodic ht.1 (by omega)]
  by_cases early : v+i-2*p < p
  · exact ht.2 _ (before early)
  rw [show v+i-2*p = u+(v+i-2*p-u) by omega]
  exact stretch ht (by omega) hu _ (by omega)

/-- Signed representative on the clock with 2p positions. -/
def signed (p u : Nat) : Int := if u < p then (u : Int) else (u : Int) - 2*p

/-- For a successful test at a dyadic width p, all the signed
residues fitting in 2B sites have span at most d+B-p. -/
theorem circular_span {B p k u v d : Nat} (hb : 0 < B) (hp : p = 2^k)
    (test : Feasible p d) (low : d+B < 2*p)
    (hu : Target B (k+1) u) (hv : Target B (k+1) v) :
    (p : Int) + signed p u - signed p v ≤ (d : Int) + B := by
  have f := cost_floor test
  obtain ⟨n,a,t⟩ := test
  have eq : 2^(k+1) = 2*p := by rw [Nat.pow_succ,hp,Nat.mul_comm]
  have := hu.1
  have := hv.1
  unfold signed
  split
  · rename_i up
    split
    · have := combine (v := 2*p) hp t low hu up (.inl rfl) (by omega)
      omega
    · have := combine hp t low hu up (.inr hv) (by omega)
      omega
  · split
    · omega
    · have := combine hp t low (target_zero hb _) (by omega) (.inr hv) (by omega)
      omega

/-- A compatible list of time residues, each admitting white padding
beyond the same 2B positions. -/
def Address (B : Nat) (a : Nat → Nat) : Prop :=
  (∀ k, Target B k (a k)) ∧ (∀ k, a (k+1) = a k ∨ a (k+1) = a k + 2^k)

/-- Clockwise distance on the clock of size 2^k. -/
def gap (a b : Nat → Nat) (k : Nat) : Nat :=
  if a k ≤ b k then b k - a k else 2^k + b k - a k

/-- A budget that is strictly better than the factor 2-1/q,
including the finite allowance B. -/
def Saves (B q k : Nat) : Prop :=
  ∃ d, Feasible (2^k) d ∧ q * (d+B) + 2^k < q * (2*2^k)

private theorem grow_edge {B q k : Nat} {a b : Nat → Nat}
    (hb : 0 < B) (ha : Address B a) (hc : Address B b)
    (h : Saves B q k) :
    ((gap a b (k+1) : Nat) : Int) + signed (2^k) (b (k+1)) =
      2 * (gap a b k : Int) + signed (2^k) (a (k+1)) ∧
    (gap a b (k+1) = gap a b k ∨
      (gap a b (k+1) = gap a b k + 2^k ∧ 2^k < q * gap a b k)) := by
  obtain ⟨d,f,low⟩ := h
  have small : d+B < 2*2^k := by
    apply Nat.lt_of_not_ge
    intro e
    have := Nat.mul_le_mul_left q e
    omega
  have uv := circular_span hb rfl f small (ha.1 (k+1)) (hc.1 (k+1))
  have vu := circular_span hb rfl f small (hc.1 (k+1)) (ha.1 (k+1))
  have h1 := (ha.1 k).1
  have h2 := (hc.1 k).1
  have p := ha.2 k
  have r := hc.2 k
  have u : ((gap a b (k+1) : Nat) : Int) + signed (2^k) (b (k+1)) =
      2 * (gap a b k : Int) + signed (2^k) (a (k+1)) ∧
      (gap a b (k+1) = gap a b k ∨ gap a b (k+1) = gap a b k + 2^k) := by
    by_cases c : a (k+1) < 2^k <;> by_cases e : b (k+1) < 2^k <;>
      simp only [signed,gap,Nat.pow_succ,c,e,ite_true,ite_false] at * <;>
      split <;> split <;> omega
  refine ⟨u.1,?_⟩
  rcases u.2 with same|big
  · exact .inl same
  refine .inr ⟨big,?_⟩
  have add : 2*2^k ≤ d+B + gap a b k := by omega
  have mul := Nat.mul_le_mul_left q add
  rw [Nat.mul_add] at mul
  omega

/-- Sum of the first m entries of a list at precision k. -/
def total (g : Nat → Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total g k i + g i k

def gaps (a : Nat → Nat → Nat) (i : Nat) := gap (a i) (a (i+1))

private theorem twice {B q k r : Nat} {a : Nat → Nat → Nat} (hb : 0 < B)
    (ha : ∀ i, i ≤ r → Address B (a i)) (h : Saves B q k) :
    ((total (gaps a) (k+1) r : Nat) : Int) + signed (2^k) (a r (k+1)) =
      2 * (total (gaps a) k r : Int) + signed (2^k) (a 0 (k+1)) := by
  induction r with
  | zero => simp [total]
  | succ i ih =>
    have := ih (fun j hj => ha j (by omega))
    have u := (grow_edge hb (ha i (by omega)) (ha (i+1) (by omega)) h).1
    change (gaps a i (k+1) : Int) + _ = 2 * (gaps a i k : Int) + _ at u
    simp only [total]
    omega

/-! ## Charging the gaps at their next increases -/

private def skipIndex (i j : Nat) := if j < i then j else j+1

private theorem without (g : Nat → Nat → Nat) (i k m : Nat) (hi : i < m+1) :
    total g k (m+1) = total (fun j => g (skipIndex i j)) k m + g i k := by
  induction m with
  | zero =>
    have : i = 0 := by omega
    simp [total,this]
  | succ m ih =>
    by_cases h : i = m+1
    · have eq (n : Nat) (hn : n ≤ i) :
          total (fun j => g (skipIndex i j)) k n = total g k n := by
        induction n with
        | zero => rfl
        | succ n aux =>
          have b : skipIndex i n = n := by unfold skipIndex; split <;> omega
          simp only [total,aux (by omega),b]
      rw [eq _ (by omega),h]
      rfl
    · have q := ih (by omega)
      have e : skipIndex i m = m+1 := by unfold skipIndex; split <;> omega
      rw [total,q]
      simp only [total,e]
      omega

private theorem sum_mono {g : Nat → Nat → Nat} {k m : Nat}
    (h : ∀ i, i < m → g i k ≤ g i (k+1)) :
    total g k m ≤ total g (k+1) m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

private theorem first_change {p : Nat → Prop} {start stop : Nat}
    (hs : start ≤ stop) (hp : p stop) :
    ∃ j, start ≤ j ∧ p j ∧ ∀ i, start ≤ i → i < j → ¬p i := by
  by_cases h : ∃ i, start ≤ i ∧ i < stop ∧ p i
  · obtain ⟨i,ge,lt,ok⟩ := h
    exact first_change ge ok
  exact ⟨stop,hs,hp,fun i a b c => h ⟨i,a,b,c⟩⟩
termination_by stop

/-- Suppose each selected gap will grow, and a jump at clock p
requires an old size strictly above p/q. A selection of m gaps
already costs strictly more than (2^m-1)p/q. -/
private theorem charge {m N q : Nat} {g : Nat → Nat → Nat}
    (pos : 0 < m)
    (later : ∀ i, i < m → ∀ b, ∃ k, b ≤ k ∧ g i k ≠ g i (k+1))
    (jump : ∀ i, i < m → ∀ k, N ≤ k →
      g i (k+1) = g i k ∨ (g i (k+1) = g i k + 2^k ∧ 2^k < q * g i k))
    (mass : ∀ k, N ≤ k → total g (k+1) m ≤ total g k m + 2^k) :
    (2^m-1) * 2^N < q * total g N m := by
  induction m generalizing g N with
  | zero => omega
  | succ m ih =>
    obtain ⟨stop,ge,h⟩ := later 0 (by omega) N
    obtain ⟨k,hk,⟨i,hi,change⟩,first⟩ :=
      first_change (p := fun j => ∃ l, l < m+1 ∧ g l j ≠ g l (j+1))
        ge ⟨0,by omega,h⟩
    have eq : g i (k+1) = g i k + 2^k ∧ 2^k < q * g i k :=
      (jump i hi k hk).resolve_left (Ne.symm change)
    have beforeChange (t : Nat) (ht : N ≤ t) (lt : t ≤ k) :
        total g N (m+1) = total g t (m+1) := by
      induction t with
      | zero => rw [show N = 0 by omega]
      | succ j aux =>
        by_cases eqN : N = j+1
        · rw [eqN]
        have hj : N ≤ j := by omega
        rw [aux hj (by omega)]
        have all (b : Nat) (hb : b ≤ m+1) : total g j b = total g (j+1) b := by
          induction b with
          | zero => rfl
          | succ b a =>
            simp only [total,a (by omega)]
            exact congrArg _ (Classical.byContradiction fun bad =>
              first j hj (by omega) ⟨b,by omega,bad⟩)
        exact all _ (Nat.le_refl _)
    let f := fun j => g (skipIndex i j)
    have ix (j : Nat) (hj : j < m) : skipIndex i j < m+1 := by unfold skipIndex; split <;> omega
    have del (j : Nat) : total g j (m+1) = total f j m + g i j :=
      without g i j m hi
    have rest : total f k m = total f (k+1) m := by
      have w := mass k hk
      rw [del,del] at w
      have a : total f k m ≤ total f (k+1) m :=
        sum_mono fun j hj => by
          change g (skipIndex i j) k ≤ g (skipIndex i j) (k+1)
          rcases jump _ (ix j hj) _ hk with b|⟨b,_⟩
          · exact Nat.le_of_eq b.symm
          · rw [b]; exact Nat.le_add_right _ _
      omega
    have tail : (2^m-1)*2^(k+1) ≤ q * total f (k+1) m := by
      by_cases zero : m = 0
      · simp [zero]
      apply Nat.le_of_lt
      apply ih (g := f) (N := k+1) (by omega)
      · exact fun j hj => later _ (ix j hj)
      · exact fun j hj t ht => jump _ (ix j hj) t (by omega)
      · intro j hj
        have b := mass j (by omega)
        rw [del,del] at b
        have positive : 0 < 2^j := Nat.pow_pos (by decide)
        rcases jump i hi j (by omega) with c|⟨c,_⟩ <;> rw [c] at b <;> omega
    have mul : (2^(m+1)-1)*2^N ≤ (2^(m+1)-1)*2^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    apply Nat.lt_of_le_of_lt mul
    rw [beforeChange k hk (Nat.le_refl _),del,rest,Nat.mul_add]
    have e : 2^(m+1)-1 = (2^m-1)*2+1 := by
      have := Nat.pow_pos (a := 2) (n := m) (by decide)
      rw [Nat.pow_succ]; omega
    rw [e,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
      show 2*2^k = 2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm]]
    omega

/-- At the starting clock list the r addresses in cyclic order and
repeat the first at the end. The sum of the gaps should be 2^N.
Consecutive addresses must be distinct modulo ordinary integer time.
Then, at some dyadic width p from 2^N on, even the best test degree d
satisfies (2^r-1)(d+B) ≥ (2(2^r-1)-1)p. -/
theorem many_points {B N r : Nat} (hb : 0 < B) (hr : 0 < r)
    (a : Nat → Nat → Nat) (ha : ∀ i, i ≤ r → Address B (a i))
    (loop : a r = a 0) (order : total (gaps a) N r = 2^N)
    (apart : ∀ i, i < r → ∀ b, ∃ k, b ≤ k ∧ gaps a i k ≠ gaps a i (k+1)) :
    ∃ k, N ≤ k ∧ ∀ d, Feasible (2^k) d →
      (2^r-1)*(2*2^k) ≤ (2^r-1)*(d+B)+2^k := by
  apply Classical.byContradiction
  intro none
  have all (k : Nat) (hk : N ≤ k) : Saves B (2^r-1) k := by
    apply Classical.byContradiction
    intro no
    apply none
    exact ⟨k,hk,fun d f => Nat.le_of_not_gt fun c => no ⟨d,f,c⟩⟩
  have sum (k : Nat) (hk : N ≤ k) : total (gaps a) k r = 2^k := by
    induction k with
    | zero => rw [show 0 = N by omega,order]
    | succ j ih =>
      by_cases h : N = j+1
      · rw [← h,order]
      have w := twice hb ha (all j (by omega))
      rw [loop,ih (by omega)] at w
      rw [Nat.pow_succ]
      omega
  have b := charge (N := N) (q := 2^r-1) hr apart
    (fun i hi k hk => (grow_edge hb (ha i (by omega)) (ha (i+1) hi) (all k hk)).2)
    (fun k hk => by rw [sum (k+1) (by omega),sum _ hk,Nat.pow_succ]; omega)
  rw [order] at b
  exact Nat.lt_irrefl _ b

/-! ## From closure points to compatible time residues -/

private theorem time_mod {i j k : Nat}
    (ag : Agree (2*2^k+1) (row i) (row j)) : i % 2^k = j % 2^k := by
  let f : Ray := fun t => row t (2*2^k)
  have p (t : Nat) : f (t+2^(2*2^k+1)) = f t :=
    row_period (Ui_period (2*2^k+1) delta) t _ (by omega)
  obtain ⟨d,_,deg⟩ := Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.degree_of_dyadic_period (f := f) (e := 2*2^k+1) p ⟨2^k,(height _).1⟩
  have enough : 2^k ≤ d :=
    cost_floor ⟨2*2^k+1,f,deg,fun _ h => h _ (by omega) (by omega)⟩
  let g : Ray := fun t => decide (i % 2^k = t % 2^k)
  have flat : difference (2^k) g = fun _ => false := by
    funext t
    rw [Ruliology.CellularAutomata.Rule30MahlerDegreeDynamics.dyadic_difference]
    simp [g]
  have test : g i = g j := by
    apply compare deg _ (kill_more flat _ (by omega))
    intro t
    unfold f row
    rw [Nat.add_comm i t,Nat.add_comm j t,Ui_add,Ui_add]
    exact Ui_agree ag t _ (by omega)
  simpa [g] using test

/-- Specifying the point as well as its time address. -/
def Reads (x : Ray) (a : Nat → Nat) : Prop :=
  ∀ k n, ∃ t, t % 2^k = a k ∧ Agree n x (row t)

theorem read_address {x : Ray} {B : Nat} (cl : Closure x) (e : EmptyFrom (2*B) x) :
    ∃ a, Reads x a ∧ Address B a := by
  let u := fun k => Classical.choose (cl (2*2^k+1))
  let a := fun k => u k % 2^k
  have read : Reads x a := by
    intro k n
    obtain ⟨t,w⟩ := cl (n+(2*2^k+1))
    have v : Agree (2*2^k+1) x (row (u k)) :=
      Classical.choose_spec (cl _)
    exact ⟨t,time_mod (fun i hi => (w i (by omega)).symm.trans (v i hi)),
      shrink w (by omega)⟩
  have bound (k : Nat) : a k < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  refine ⟨a,read,fun k => ⟨bound k,?_⟩,?_⟩
  · intro m
    obtain ⟨t,h,w⟩ := read k m
    exact ⟨t,h,fun i bi hi => (w i hi).symm.trans (e i bi)⟩
  · intro k
    have p (l : Nat) {t : Nat} (w : Agree (2*2^l+1) x (row t)) :
        t % 2^l = a l := by
      have v : Agree (2*2^l+1) x (row (u l)) := Classical.choose_spec (cl _)
      exact time_mod (fun i hi => (w i hi).symm.trans (v i hi))
    obtain ⟨t,v⟩ := cl (2*2^(k+1)+1)
    have b := p (k+1) v
    have w := p k (shrink v (by rw [Nat.pow_succ]; omega))
    have r : a (k+1) % 2^k = a k := by
      rw [← b, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (Nat.le_succ k)),w]
    have less := bound (k+1)
    rw [Nat.pow_succ] at less
    by_cases small : a (k+1) < 2^k
    · rw [Nat.mod_eq_of_lt small] at r
      exact .inl r
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at r
      exact .inr (by omega)

private theorem reduce_reads {a : Nat → Nat} {x : Ray} (r : Reads x a)
    (n k : Nat) (hk : n ≤ k) : Agree n x (row (a k)) := by
  obtain ⟨t,h,w⟩ := r k n
  rw [← h]
  exact fun i hi => (w i hi).trans (row_reduce (Ui_period k delta) t _ (by omega))

/-- A gap that stops changing puts the second point on the
ordinary forward orbit of the first. -/
theorem gap_changes {x y : Ray} {a b : Nat → Nat} {B : Nat}
    (r : Reads x a) (s : Reads y b) (ha : Address B a)
    (dist : ∀ t, Ui t x ≠ y) (N : Nat) :
    ∃ k, N ≤ k ∧ gap a b k ≠ gap a b (k+1) := by
  apply Classical.byContradiction
  intro none
  have e (k : Nat) (hk : N ≤ k) : gap a b k = gap a b N := by
    induction k with
    | zero => rw [show N = 0 by omega]
    | succ k ih =>
      by_cases h : N = k+1
      · rw [h]
      have eq : gap a b k = gap a b (k+1) := Classical.byContradiction fun bad =>
        none ⟨k,by omega,bad⟩
      exact eq.symm.trans (ih (by omega))
  apply dist (gap a b N)
  funext i
  let k := N+i+1
  have hi : i < k := by unfold k; omega
  have ag := Ui_agree (reduce_reads r k k (Nat.le_refl _)) (gap a b k)
  have w := ag i hi
  rw [e k (by unfold k; omega)] at w
  apply w.trans
  apply Eq.trans _ ((reduce_reads s k k (Nat.le_refl _)) i hi).symm
  rw [← e k (by unfold k; omega)]
  unfold row
  rw [← Ui_add]
  have := (ha.1 k).1
  unfold gap
  split
  · rw [show b k-a k+a k = b k by omega]
  · rw [show 2^k+b k-a k+a k = b k+2^k by omega]
    exact row_period (Ui_period k delta) (b k) i hi

/-- In the presence of one extra finite point fitting in 2B
sites, arbitrarily large dyadic widths p require 3(d+B) ≥ 5p. -/
theorem five_thirds {x : Ray} {B : Nat} (hb : 0 < B)
    (cl : Closure x) (e : EmptyFrom (2*B) x) (bad : ¬ Ordinary x)
    (M : Nat) : ∃ k, M ≤ k ∧ ∀ d, Feasible (2^k) d → 5*2^k ≤ 3*(d+B) := by
  obtain ⟨a,r,ha⟩ := read_address cl e
  let z := fun _ : Nat => 0
  have rz : Reads delta z := fun k n => ⟨0,by simp [z],fun _ _ => rfl⟩
  have hz : Address B z := ⟨target_zero hb,fun _ => .inl rfl⟩
  have f := gap_changes rz r hz (fun t h => bad ⟨t,h.symm⟩)
  have back : ∀ t, Ui t x ≠ delta := by
    intro t eq
    have tip := reduce_reads r 1 1 (by decide) 0 (by decide)
    have same (j : Nat) : row j 0 = true := by
      induction j with
      | zero => rfl
      | succ j ih => simpa [row,Ui,U,pre] using ih
    obtain ⟨j,h,z0⟩ := highest x _ e (tip.trans (same _))
    have w := (Ui_top x _ h z0 t).1
    rw [eq] at w
    by_cases ht : t = 0
    · subst t; exact bad ⟨0,eq⟩
    simp [delta] at w
    omega
  have g := gap_changes r rz ha back
  obtain ⟨i,hi,c⟩ := f M
  obtain ⟨N,hN,ne⟩ : ∃ N, M ≤ N ∧ a N ≠ 0 := by
    by_cases h : a i = 0
    · refine ⟨i+1,by omega,fun b => c ?_⟩
      simp [gap,z,h,b]
    · exact ⟨i,hi,h⟩
  let t := fun j : Nat => if j = 1 then a else z
  have ht (j : Nat) (_ : j ≤ 2) : Address B (t j) := by
    unfold t
    split
    · exact ha
    · exact hz
  have order : total (gaps t) N 2 = 2^N := by
    have := (ha.1 N).1
    simp [total,gaps,gap,t,z,Nat.not_le.mpr (show 0 < a N by omega)]
    omega
  have apart (j : Nat) (hj : j < 2) : ∀ b, ∃ k, b ≤ k ∧ gaps t j k ≠ gaps t j (k+1) := by
    rcases (show j = 0 ∨ j = 1 by omega) with h|h
    · subst j; exact f
    · subst j; exact g
  obtain ⟨k,hk,w⟩ := many_points hb (by decide : 0 < 2) t ht rfl order apart
  refine ⟨k,by omega,fun d ok => ?_⟩
  have a0 := w d ok
  omega

/-- It suffices to test dyadic widths alone. Saving an unbounded
additive amount from 5p/3 on that sequence means there are no
extra finite points in the singleton closure. -/
theorem dyadic_iff :
    Rowland ↔ ∀ c, ∃ M, ∀ k, M ≤ k → ∃ d, Feasible (2^k) d ∧ 3*d+c ≤ 5*2^k := by
  constructor
  · intro ok c
    refine ⟨c,fun k hi => ?_⟩
    obtain ⟨n,h⟩ := optimal (L := 2^k) fun x cl e => ok x cl ⟨_,e⟩
    have : k < 2^k := Nat.lt_two_pow_self
    exact ⟨2^k,⟨n,pascal _,h⟩,by omega⟩
  · rintro yes x cl ⟨b,e⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨M,hM⟩ := yes (3*(b+1)+1)
    obtain ⟨k,hk,u⟩ := five_thirds (by omega : 0 < b+1) cl
      (fun i hi => e i (by omega)) bad M
    obtain ⟨d,f,w⟩ := hM k hk
    have := u d f
    omega

end Ruliology.CellularAutomata.Rule30WhiteDegree
