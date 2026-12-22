module
public import Ruliology.CellularAutomata.Rule30AlternatingPreimageSync
public import Ruliology.CellularAutomata.Rule30FiniteConfigs
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing
public import Ruliology.CellularAutomata.Rule30VacuumGapAncestry
public import Ruliology.CellularAutomata.Rule30WhiteEnd

@[expose] public section

/-!
# Which initial rows admit a column that settles?

Fix the initial row through any site, and vary all sites to its east.
Either all completions settle at every site with the same checkerboard
phase, exactly one settles and dies on a finite ring, or no completion
has a column that settles. In the first case the deadline is per site.

Slide the cut along a single initial row. The only change possible is
from one success to none. This happens exactly on the rows which acquire
a leftmost black. The discarded completion predicts the exact date, and
the 2t+1 sites ending at the edit give every possible position
at each all-white date t. At a specified site the initial western
half-lines giving first appearance at t+1 number exactly 3 times 4^t.

We use the kit's alternating preimage synchronization, checkerboard
invasion, white pair expansion, periodic right preimages and depth cap.
-/

namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30AlternatingPreimageSync (alternate black_tail_sync white_tail_sync)
open Rule30FiniteConfigs (shiftConfig evol_shiftConfig)
open Rule30PeriodicPreimageDepth (modulo_read shift_int depth_cap_global black_then_white)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30InverseSpatialPeriod (Period)
open Rule30VacuumGapAncestry (Uniform white_pair_run_forces_gap white_pair_episode_has_black_slab)

abbrev Row := Rule30InverseSpatialPeriod.Row

def Settles (x : Row) (j : Int) (b : Bool) : Prop :=
  ∃ T, ∀ t, T ≤ t → evol x t j = b

def HasConstant (x : Row) : Prop := ∃ j b, Settles x j b

def Agrees (x y : Row) (r : Int) : Prop := ∀ i, i ≤ r → x i = y i

def Striped (x : Row) (k : Int) : Prop :=
  ∃ r, ∀ i, i ≤ r → x i = altZ (i+k)

def Dies (x : Row) : Prop := ∃ T, ∀ i, evol x T i = false

/-- One initial period and a bounded test of that ring. -/
def Ring (x : Row) (p : Nat) : Prop :=
  0 < p ∧ Period x p ∧
    ∀ i : Int, 0 ≤ i → i < p → evol x (2^p-1) i = false

variable {x y : Row} {k r : Int} {p : Nat}

theorem white_from {t : Nat} (a : ∀ i, evol x t i = false) {s : Nat}
    (l : t ≤ s) (j : Int) : evol x s j = false := by
  have g : evol x t = fun _ => false := funext a
  rw [show s=t+(s-t) by omega, ←evol_restart,g]
  exact Rule30PeriodicPreimageDepth.whites_forever _ _

/-- Before first extinction a nonwhite configuration has an all-black date. -/
theorem last_black (h : Dies x) (a : ¬∀ i, x i = false) :
    ∃ t, ∀ i, evol x t i = true := by
  obtain ⟨t,d⟩ := h
  induction t with
  | zero => exact (a d).elim
  | succ t ih =>
    by_cases b : ∀ i, evol x t i = false
    · exact ih b
    obtain ⟨i,e⟩ := Classical.not_forall.mp b
    refine ⟨t,fun j => ?_⟩
    have slab := white_pair_episode_has_black_slab x i t ((i-j).toNat+(j-i).toNat)
      (fun u => e (u i (by omega) (by omega)))
      (fun s _ l _ _ => white_from d (by omega : t+1 ≤ t+1+s) l)
    exact slab _ (by omega) (by omega)

theorem ring_iff (pos : 0<p) (per : Period x p) : Ring x p ↔ Dies x := by
  constructor
  · rintro ⟨_,_,w⟩
    refine ⟨2^p-1,fun i => ?_⟩
    have a : Period (evol x (2^p-1)) p := evol_shift_all per _
    rw [modulo_read a i]
    exact w _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
  intro d
  refine ⟨pos,per,?_⟩
  by_cases a : ∀ i, x i = false
  · exact fun i _ _ => white_from (x:=x) (t:=0) a (by omega) i
  obtain ⟨t,h⟩ := last_black d a
  have cap := depth_cap_global pos per h
  intro i _ _
  rw [show 2^p-1=t+(2^p-1-t) by omega]
  exact black_then_white h _ (by omega) _

/-- The only periods needed for nonconstant extinction are 3 times a power of two. -/
theorem dies_iff (x : Row) :
    Dies x ↔ Ring x 1 ∨ ∃ n, Ring x (3*2^n) := by
  constructor
  · intro d
    by_cases a : ∀ i, x i = false
    · exact Or.inl ((ring_iff (by decide : 0<1) (fun i => (a _).trans (a i).symm)).mpr d)
    obtain ⟨t,h⟩ := last_black d a
    cases t with
    | zero =>
      have b : ∀ i, x i = true := h
      exact Or.inl ((ring_iff (by decide : 0<1) (fun i => (b _).trans (b i).symm)).mpr d)
    | succ n =>
      have per : Period x (3*2^n) := fun i =>
        Rule30PeriodicRightPreimage.black_image_ancestry (x:=x) n i
          (fun j _ => h j) i (by omega)
      exact Or.inr ⟨n,(ring_iff (by have := Nat.two_pow_pos n;omega) per).mpr d⟩
  rintro (h|⟨_,h⟩) <;> exact (ring_iff h.1 h.2.1).mp h

/-- Two spatially periodic rows cannot first separate to the east of a cut. -/
theorem periodic_unique {q : Nat} (a : 0<p) (b : 0<q)
    (px : Period x p) (py : Period y q) (same : Agrees x y r) : x = y := by
  funext i
  let m := ((i-r).toNat : Int)
  have u : i + (-m*q)*p ≤ r := by
    have z : 0 ≤ m := by unfold m;omega
    have v := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (q:Int)) z
    have w := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (p:Int)) (show 0 ≤ m*q by omega)
    rw [Int.neg_mul,Int.neg_mul]
    simp only [Int.mul_one] at v w
    unfold m at *
    omega
  rw [←shift_int px (-m*q) i, same _ u, Int.mul_right_comm (-m), shift_int py]

theorem dies_unique (dx : Dies x) (dy : Dies y) (same : Agrees x y r) : x = y := by
  rcases (dies_iff x).mp dx with a|⟨_,a⟩ <;> rcases (dies_iff y).mp dy with b|⟨_,b⟩ <;>
    exact periodic_unique a.1 b.1 a.2.1 b.2.1 same

/-- A common deadline at each chosen site, uniform over changing the east. -/
theorem uniform_site (x : Row) (k a : Int) (h : ∀ i, i ≤ a → x i = altZ (i+k))
    (j : Int) :
    ∃ T, ∀ y, Agrees x y a → ∀ t, T ≤ t → evol y t j = altZ (j+k) := by
  let m := (a+k+1)/2
  let n := ((j+k)/2+1-m).toNat
  refine ⟨9*n,?_⟩
  intro y hy t lt
  have u (i : Int) (l : i<2*m) : shiftConfig y (-k) i = altZ i := by
    have b : i + -k ≤ a := by unfold m at l;omega
    rw [shiftConfig,←hy _ b,h _ b,show i + -k + k=i by omega]
  have g := evol_altZ_shield_and_two_ninths_invasion.2 m _ u n t lt (j+k)
    (by unfold n; omega)
  rwa [evol_shiftConfig,show j+k+ -k=j by omega] at g

theorem striped_site (h : Striped x k) (j : Int) : Settles x j (altZ (j+k)) := by
  obtain ⟨r,a⟩ := h
  obtain ⟨t,b⟩ := uniform_site x k r a j
  exact ⟨t,b x (fun _ _ => rfl)⟩

private theorem at_zero {b : Bool} (h : Settles x 0 b) :
    Striped x b.toNat ∨ (b = false ∧ Dies x) := by
  obtain ⟨t,a⟩ := h
  have tail (d : Nat) (g : ∀ m : Nat, d ≤ m → x (-(m:Int)) = alternate b m) :
      Striped x b.toNat := by
    refine ⟨-(d:Int),fun i l => ?_⟩
    have v := g (-i).toNat (by omega)
    rw [show -((-i).toNat:Int)=i by omega] at v
    rw [v]
    have o : (-i).toNat%2 = 0 ∨ (-i).toNat%2 = 1 := by omega
    rcases o with u|u <;> cases b <;> simp [alternate,u,altZ] <;> omega
  cases b with
  | true =>
    left
    exact tail (4*t) (fun m l => black_tail_sync x t (m+1) m
      (fun s b _ => a s b) l (by omega))
  | false =>
    by_cases latch : ∃ s, t ≤ s ∧ evol x s 1 = true
    · obtain ⟨s,l,e⟩ := latch
      left
      exact tail (4*s) (fun m b => white_tail_sync x s (m+1) m
        (fun i c _ => a i (by omega)) e b (by omega))
    right
    refine ⟨rfl,t,fun j => ?_⟩
    have gap := white_pair_run_forces_gap x 0 t (j.toNat+(-j).toNat)
    apply gap _ j (by omega) (by omega)
    intro s _ i l r
    rcases (show i=0 ∨ i=1 by omega) with u|u <;> subst i
    · exact a _ (by omega)
    exact Bool.eq_false_iff.mpr (fun z => latch ⟨_,by omega,z⟩)

/-- Eventual constancy from the initial checkerboard phase or a bounded ring test. -/
theorem initial_iff (x : Row) (j : Int) (b : Bool) :
    Settles x j b ↔ (∃ k : Int, Striped x k ∧ altZ (j+k) = b) ∨
      (b = false ∧ (Ring x 1 ∨ ∃ n, Ring x (3*2^n))) := by
  constructor
  · rintro ⟨t,h⟩
    have atj : Settles (shiftConfig x j) 0 b := by
      refine ⟨t,fun s l => ?_⟩
      rw [evol_shiftConfig,Int.zero_add,h s l]
    rcases at_zero atj with ⟨r,v⟩|⟨e,u,d⟩
    · left
      refine ⟨(b.toNat:Int)-j,⟨r+j,fun i l => ?_⟩,?_⟩
      · have f := v (i-j) (by omega)
        rwa [shiftConfig,Int.sub_add_cancel,show i-j+b.toNat=i+(b.toNat-j) by omega] at f
      rw [show j+((b.toNat:Int)-j)=b.toNat by omega]
      cases b <;> decide
    right
    refine ⟨e,(dies_iff x).mp ⟨u,fun i => ?_⟩⟩
    have f := d (i-j)
    rwa [evol_shiftConfig,Int.sub_add_cancel] at f
  rintro (⟨k,h,rfl⟩|⟨rfl,w⟩)
  · exact striped_site h j
  obtain ⟨t,z⟩ := (dies_iff x).mpr w
  exact ⟨t,fun _ l => white_from z l j⟩

theorem has_iff (x : Row) : HasConstant x ↔ (∃ k, Striped x k) ∨ Dies x := by
  constructor
  · rintro ⟨j,b,h⟩
    rcases (initial_iff x j b).mp h with ⟨k,a,_⟩|⟨_,v⟩
    · exact Or.inl ⟨k,a⟩
    exact Or.inr ((dies_iff x).mpr v)
  rintro (⟨k,a⟩|w)
  · exact ⟨0,_,striped_site a 0⟩
  exact ⟨0,false,(initial_iff x _ _).mpr (Or.inr ⟨rfl,(dies_iff x).mp w⟩)⟩

theorem Agrees.striped (a : Agrees x y r) (h : Striped x k) : Striped y k := by
  obtain ⟨s,b⟩ := h
  exact ⟨min r s, fun i l => (a _ (by omega)).symm.trans (b _ (by omega))⟩

theorem striped_not_dies (h : Striped x k) : ¬ Dies x := by
  rintro ⟨t,d⟩
  obtain ⟨s,c⟩ := striped_site h (1-k)
  have w := c (s+t) (by omega)
  rw [white_from d (by omega : t ≤ s+t),show 1-k+k=1 by omega] at w
  contradiction

/-- Any two different eastern continuations, possibly settling different sites
at different times, already certify the checkerboard alternative. -/
theorem two_easts_iff (x : Row) (r : Int) :
    (∃ y z, Agrees x y r ∧ Agrees x z r ∧ y ≠ z ∧ HasConstant y ∧ HasConstant z) ↔
    ∃ k, Striped x k := by
  constructor
  · rintro ⟨y,z,a,b,e,u,v⟩
    rcases (has_iff y).mp u with ⟨k,h⟩|dy
    · exact ⟨k,Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) h⟩
    rcases (has_iff z).mp v with ⟨k,h⟩|dz
    · exact ⟨k,Agrees.striped (x:=z) (r:=r) (fun i l => (b i l).symm) h⟩
    exact (e (dies_unique (r:=r) dy dz (fun i l => (a i l).symm.trans (b i l)))).elim
  rintro ⟨k,h⟩
  let z : Row := fun i => if i=r+1 then !x i else x i
  have b : Agrees x z r := fun i l => by simp [z,show i ≠ r+1 by omega]
  refine ⟨x,z,fun _ _ => rfl,b,?_,⟨0,_,striped_site h 0⟩,⟨0,_,striped_site (b.striped h) 0⟩⟩
  intro e
  have g := congrFun e (r+1)
  simp [z] at g

theorem unique_completion (d : Dies x) (a : Agrees x y r) :
    HasConstant y ↔ y = x := by
  constructor
  · intro h
    rcases (has_iff y).mp h with ⟨k,s⟩|b
    · have f : Striped x k := Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) s
      exact (striped_not_dies f d).elim
    exact (dies_unique d b a).symm
  rintro rfl
  exact (has_iff y).mpr (Or.inr d)

/-- Given the fixed sites through r, there are all, one or no eastern
completions with even one eventually constant column. In the first case
each site has a common deadline over all completions. -/
theorem completions (x : Row) (r : Int) :
    (∃ k, Striped x k ∧ ∀ j : Int, ∃ T, ∀ y, Agrees x y r →
        ∀ t, T ≤ t → evol y t j = altZ (j+k)) ∨
    (∃ y p, Agrees x y r ∧ Ring y p ∧ ∀ z, Agrees x z r → (HasConstant z ↔ z=y)) ∨
    (∀ y, Agrees x y r → ¬HasConstant y) := by
  by_cases s : ∃ k, Striped x k
  · obtain ⟨k,a,g⟩ := s
    left
    refine ⟨k,⟨a,g⟩,fun j => ?_⟩
    obtain ⟨T,l⟩ := uniform_site x k (min a r) (fun i e => g i (by omega)) j
    exact ⟨T,fun y b => l y (fun i e => b i (by omega))⟩
  right
  by_cases w : ∃ y, Agrees x y r ∧ Dies y
  · obtain ⟨y,b,d⟩ := w
    have rr : ∃ p, Ring y p := by
      rcases (dies_iff y).mp d with h|⟨_,h⟩ <;> exact ⟨_,h⟩
    obtain ⟨p,h⟩ := rr
    exact Or.inl ⟨y,p,b,h,fun z c =>
      unique_completion (r:=r) d (fun i l => (b i l).symm.trans (c i l))⟩
  right
  intro y a h
  rcases (has_iff y).mp h with ⟨k,v⟩|u
  · exact s ⟨k,Agrees.striped (x:=y) (r:=r) (fun i l => (a i l).symm) v⟩
  exact w ⟨y,a,u⟩

end Ruliology.CellularAutomata.Rule30Settling

/-!
# When does a row acquire a white western half-line?
Use the black slab ancestry bound on successively longer intervals. This
also extends Jen's leftmost-black conclusion to perturbations of any
spatially periodic row in the basin of the white row.
-/
namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30VacuumGapAncestry (white_predecessor black_slab_periodic_ancestry)
open Rule30InverseSpatialPeriod (Period)
open Rule30PeriodicPreimageDepth (wrap wrap_agrees wrap_period)
open Rule30ZeroBoundaryBarriers (evol_shift_all evol_restart)
open Rule30Jen (EventuallyPeriodic)

variable {x y : Row} {r : Int} {t p : Nat}

def Left (x : Row) (t : Nat) (b : Bool) := ∃ r : Int, ∀ i, i ≤ r → evol x t i = b

/-- Repeat the p-bit block ending at the cut. -/
def repeatWest (x : Row) (r : Int) (p : Nat) (i : Int) : Bool :=
  wrap (fun j => x (-j)) (-r) p (-i)

theorem repeat_period (x : Row) (r : Int) (p : Nat) : Period (repeatWest x r p) p := by
  intro i
  have g := wrap_period (fun j => x (-j)) (-r) p (-(i+p))
  rw [show -(i+(p:Int))+p= -i by omega] at g
  exact g.symm

theorem repeat_agrees (pos : 0<p) (h : ∀ i, i+(p:Int) ≤ r → x (i+p) = x i) :
    Agrees x (repeatWest x r p) r := by
  have per : ∀ q, -r≤q → x (-(q+p)) = x (-q) := by
    intro q l
    have v := h (-(q+p)) (by omega)
    rw [show -(q+(p:Int))+p= -q by omega] at v
    exact v.symm
  intro i l
  have f := wrap_agrees (x:=fun j => x (-j)) pos per (-i) (by omega)
  simp only [Int.neg_neg] at f
  exact f.symm

/-- A test using only the given half-row. The equality to the repeated
block is checked on that half-row, and the remaining test is finite. -/
theorem completion_iff (x : Row) (r : Int) :
    (∃ y, Agrees x y r ∧ Dies y) ↔
      ∃ p, Agrees x (repeatWest x r p) r ∧ Ring (repeatWest x r p) p := by
  constructor
  · rintro ⟨y,h,d⟩
    have g : ∃ p, Ring y p := by
      rcases (dies_iff y).mp d with v|⟨_,v⟩ <;> exact ⟨_,v⟩
    obtain ⟨p,ring⟩ := g
    have a : Agrees x (repeatWest x r p) r := by
      apply repeat_agrees ring.1
      intro i l
      rw [h _ l,h i (by omega),ring.2.1]
    have e := periodic_unique (r:=r) ring.1 ring.1 ring.2.1 (repeat_period x r p)
      (fun i l => (h i l).symm.trans (a i l))
    exact ⟨p,a,e ▸ ring⟩
  rintro ⟨p,h,a⟩
  exact ⟨_,h,(ring_iff a.1 a.2.1).mp a⟩

theorem same_left (h : Agrees x y r) (t : Nat) : Agrees (evol x t) (evol y t) (r-t) := by
  intro i l
  exact Rule30LightCone.evol_window (fun j _ u => h j (by omega))

/-- Extend an all-black left half-line backwards, keeping the same
depth, to a periodic whole-row ancestor of all black. -/
theorem black_extension (h : Left x t true) :
    ∃ y p r, Agrees x y r ∧ 0<p ∧ Period y p ∧ ∀ i, evol y t i = true := by
  obtain ⟨r,h⟩ := h
  cases t with
  | zero => exact ⟨fun _ => true,1,r,h,by decide,fun _ => rfl,fun _ => rfl⟩
  | succ n =>
    let p := 3*2^n
    let b := r-2*(p:Int)+6
    have pos : 0<p := by unfold p;have := Nat.two_pow_pos n;omega
    have a : ∀ i, i+(p:Int) ≤ b → x (i+p) = x i := by
      intro i l
      let L := i-((n+1:Nat):Int)
      have v := black_slab_periodic_ancestry x (n+1) L r (fun j _ u => h j u)
        n (by omega) (by unfold b p at l;unfold L;omega) i (by unfold L;omega) l
      rw [Nat.sub_self] at v
      exact v
    let y := repeatWest x b p
    have g : Agrees x y b := repeat_agrees pos a
    have u := repeat_period x b p
    refine ⟨y,p,b,g,pos,u,?_⟩
    have e : Agrees (evol y (n+1)) (fun _ => true) (min r (b-(n+1:Nat))) := by
      intro i l
      exact ((same_left g (n+1)) i (by omega)).symm.trans (h i (by omega))
    have w := periodic_unique pos (by decide : 0<1) (evol_shift_all u (n+1))
      (fun _ => rfl) e
    exact fun i => congrFun w i

theorem left_origin (h : Left x t false) :
    Left x 0 false ∨ ∃ d, d<t ∧ Left x d true := by
  induction t with
  | zero => exact Or.inl h
  | succ t ih =>
    obtain ⟨r,z⟩ := h
    have f (j : Int) (l : j ≤ r) := white_predecessor (evol x t) j r l (fun i _ a => z i a)
    by_cases b : (evol x t r || evol x t (r+1)) = true
    · right
      refine ⟨t,by omega,r-1,fun i l => ?_⟩
      have g := f i (by omega)
      rw [ite_eq_left b] at g
      exact g i (by omega) l
    have w : Left x t false := by
      refine ⟨r,fun i l => ?_⟩
      have g := f i l
      rw [ite_eq_right b] at g
      exact g i (by omega) (by omega)
    rcases ih w with e|⟨d,l,a⟩
    · exact Or.inl e
    exact Or.inr ⟨d,by omega,a⟩

/-- Entering the left-finite class is a property of the initial western
tail. A periodic representative exists exactly in the indicated case. -/
theorem enters_iff (x : Row) :
    (∃ t, Left x t false) ↔ ∃ y r, Agrees x y r ∧ Dies y := by
  constructor
  · rintro ⟨_,h⟩
    rcases left_origin h with ⟨r,g⟩|⟨t,_,b⟩
    · exact ⟨fun _ => false,r,g,0,fun _ => rfl⟩
    obtain ⟨y,_,r,u,_,_,d⟩ := black_extension b
    exact ⟨y,r,u,t+1,Rule30PeriodicPreimageDepth.black_then_white d 1 (by decide)⟩
  rintro ⟨y,r,a,t,w⟩
  exact ⟨t,r-t,fun i l => ((same_left a t) i l).trans (w i)⟩

/-- The same date works for the entire western tail class, and is
the earliest left-finite date for every member. -/
theorem same_date (d : Dies x) (a : Agrees x y r) (t : Nat) :
    Left y t false ↔ ∀ i, evol x t i=false := by
  constructor
  · rintro ⟨b,g⟩
    have per : ∃ p, Ring x p := by
      rcases (dies_iff x).mp d with h|⟨_,h⟩ <;> exact ⟨_,h⟩
    obtain ⟨p,w⟩ := per
    have c : Agrees (evol x t) (fun _ => false) (min b (r-t)) := by
      intro j l
      exact ((same_left a t) j (by omega)).trans (g j (by omega))
    have e := periodic_unique w.1 (by decide : 0<1) (evol_shift_all w.2.1 t)
      (fun _ => rfl) c
    exact fun i => congrFun e i
  intro z
  exact ⟨r-t,fun i l => ((same_left a t) i l).symm.trans (z i)⟩

/-- Changing any nonempty set of sites bounded on the left in a dying
row yields a leftmost black cell at the original extinction date. -/
theorem new_edge (z : ∀ i, evol x t i = false) (a : Agrees x y r) (ne : y ≠ x) :
    ∃ e, evol y t e = true ∧ ∀ i < e, evol y t i = false := by
  apply Rule30WhiteEnd.exists_leftmost_of_left_bound (r-t)
  · intro i l
    exact ((same_left a t) i (by omega)).symm.trans (z i)
  apply Classical.byContradiction
  intro n
  have dy : Dies y := ⟨t,fun i => Bool.eq_false_iff.mpr (fun w => n ⟨i,w⟩)⟩
  exact ne (dies_unique ⟨t,z⟩ dy a).symm

/-- At any specified tick a leftmost black cell is present exactly when
the initial row is a nonempty eastern edit of a row already extinct at
that tick. The latter is unique by dies_unique, even for different cuts. -/
theorem edge_iff (y : Row) (t : Nat) :
    (∃ e, evol y t e = true ∧ ∀ i < e, evol y t i = false) ↔
      ∃ x r, Agrees x y r ∧ y ≠ x ∧ ∀ i, evol x t i = false := by
  constructor
  · rintro ⟨e,b,w⟩
    have g : Left y t false := ⟨e-1,fun i a => w i (by omega)⟩
    obtain ⟨x,r,a,d⟩ := (enters_iff y).mp ⟨t,g⟩
    have c : Agrees x y r := fun i l => (a i l).symm
    have f := (same_date d c t).mp g
    refine ⟨x,r,c,?_,f⟩
    intro eq
    rw [eq,f] at b
    contradiction
  rintro ⟨x,r,a,u,z⟩
  exact new_edge z a u

theorem edit_jen (d : Dies x) (a : Agrees x y r) (ne : y ≠ x) (j k : Int)
    (c : EventuallyPeriodic (fun t => evol y t j))
    (e : EventuallyPeriodic (fun t => evol y t k)) : j=k := by
  obtain ⟨t,z⟩ := d
  obtain ⟨_,u,v⟩ := new_edge z a ne
  have transfer (i : Int) (h : EventuallyPeriodic (fun t => evol y t i)) :
      EventuallyPeriodic (fun n => evol (evol y t) n i) := by
    obtain ⟨T,P,pos,h⟩ := h
    refine ⟨T,P,pos,fun n l => ?_⟩
    dsimp only at h ⊢
    rw [evol_restart,evol_restart,←Nat.add_assoc,h (t+n) (by omega)]
  exact Rule30FiniteConfigs.periodic_column_unique u v j k (transfer j c) (transfer k e)

/-! ### One fixed cut, then all cuts on a single row -/

/-- Exactly one continuation of y through r has a constant column
eventually. Only the initial western half enters the test on the right. -/
theorem unique_iff (y : Row) (r : Int) :
    (∃ x, ∀ z, (Agrees y z r ∧ HasConstant z) ↔ z=x) ↔
      ∃ p, Agrees y (repeatWest y r p) r ∧ Ring (repeatWest y r p) p := by
  rw [←completion_iff]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,c⟩ := (h x).mpr rfl
    refine ⟨x,a,?_⟩
    rcases (has_iff x).mp c with ⟨k,s⟩|d
    · obtain ⟨u,v,b,g,ne,f,w⟩ := (two_easts_iff y r).mpr
        ⟨k,Agrees.striped (x:=x) (r:=r) (fun i l => (a i l).symm) s⟩
      exact (ne (((h u).mp ⟨b,f⟩).trans ((h v).mp ⟨g,w⟩).symm)).elim
    exact d
  rintro ⟨x,a,d⟩
  refine ⟨x,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨b,h⟩
    exact (unique_completion (r:=r) d (fun i l => (a i l).symm.trans (b i l))).mp h
  rintro rfl
  exact ⟨a,(has_iff _).mpr (Or.inr d)⟩

/-- Before d the only successful completion is x. At d and after
it no completion works, even with a different site or transient. -/
def Cutoff (y : Row) (d : Int) (x : Row) : Prop :=
  ∀ r z, (Agrees y z r ∧ HasConstant z) ↔ r < d ∧ z = x

variable {d : Int}

/-- d is exactly the first site where y differs from the dying row x. -/
theorem cutoff_iff (y : Row) (d : Int) (x : Row) :
    Cutoff y d x ↔ Dies x ∧ Agrees x y (d-1) ∧ y d ≠ x d := by
  constructor
  · intro h
    obtain ⟨a,c⟩ := (h (d-1) x).mpr ⟨by omega,rfl⟩
    have w : Agrees x y (d-1) := fun i l => (a i l).symm
    have fail (z : Row) (b : Agrees y z d) (f : HasConstant z) : False :=
      (Int.lt_irrefl d) ((h d z).mp ⟨b,f⟩).1
    refine ⟨?_,w,fun q => fail x ?_ c⟩
    · rcases (has_iff x).mp c with ⟨k,s⟩|u
      · exact (fail y (fun _ _ => rfl) ((has_iff y).mpr (Or.inl ⟨k,w.striped s⟩))).elim
      exact u
    intro i l
    rcases Int.lt_or_eq_of_le l with b|rfl
    · exact a _ (by omega)
    exact q
  rintro ⟨u,w,ne⟩ r z
  constructor
  · rintro ⟨a,c⟩
    have v : Agrees x z (min r (d-1)) :=
      fun i l => (w i (by omega)).trans (a i (by omega))
    have eq := (unique_completion u v).mp c
    subst z
    exact ⟨Int.lt_of_not_ge (fun l => ne (a d l)),rfl⟩
  rintro ⟨l,rfl⟩
  exact ⟨fun i b => (w i (by omega)).symm,(has_iff _).mpr (Or.inr u)⟩

private theorem first_edit (u : Dies x) (a : Agrees x y r) (ne : y ≠ x) :
    ∃ d, Cutoff y d x := by
  have diff : ∃ i, y i ≠ x i := by
    apply Classical.byContradiction
    intro n
    exact ne (funext fun i => Classical.byContradiction fun h => n ⟨i,h⟩)
  obtain ⟨i,b⟩ := diff
  obtain ⟨d,k,e⟩ := Rule30WhiteEnd.exists_leftmost_of_left_bound
    (x:=fun j => decide (y j ≠ x j)) (r+1)
    (fun j l => decide_eq_false (by rw [a j (by omega)];simp)) ⟨i,decide_eq_true b⟩
  refine ⟨d,(cutoff_iff _ _ _).mpr ⟨u,?_,of_decide_eq_true k⟩⟩
  intro j l
  exact (Classical.byContradiction (of_decide_eq_false (e j (by omega)))).symm

/-- The same discarded completion predicts all dates of the new left edge. -/
theorem edge_dates (h : Cutoff y d x) (t : Nat) :
    (∃ e, evol y t e=true ∧ ∀ i < e, evol y t i=false) ↔
      ∀ i, evol x t i=false := by
  obtain ⟨u,w,ne⟩ := (cutoff_iff _ _ _).mp h
  constructor
  · rintro ⟨e,_,a⟩
    exact (same_date u w t).mp ⟨e-1,fun i l => a i (by omega)⟩
  intro z
  exact new_edge z w (fun q => ne (congrFun q d))

/-- A loss of the last successful completion at some cut is equivalent to
the existence of a leftmost black cell on some row, including tick zero. -/
theorem moving_cut_iff (y : Row) :
    (∃ d x, Cutoff y d x) ↔ ∃ t e, evol y t e=true ∧ ∀ i < e, evol y t i=false := by
  constructor
  · rintro ⟨d,x,h⟩
    obtain ⟨t,z⟩ := ((cutoff_iff _ _ _).mp h).1
    exact ⟨t,(edge_dates h t).mpr z⟩
  rintro ⟨t,g⟩
  obtain ⟨x,_,a,ne,z⟩ := (edge_iff y t).mp g
  obtain ⟨d,h⟩ := first_edit ⟨t,z⟩ a ne
  exact ⟨d,x,h⟩

/-- All cuts, one and the same row. Only the third case has a change. -/
theorem cut_profiles (y : Row) :
    (∃ k, Striped y k ∧ ∀ r z, Agrees y z r → HasConstant z) ∨
    (Dies y ∧ ∀ r z, (Agrees y z r ∧ HasConstant z) ↔ z=y) ∨
    (∃ d x, Cutoff y d x) ∨
    (∀ r z, Agrees y z r → ¬ HasConstant z) := by
  by_cases s : ∃ k, Striped y k
  · obtain ⟨k,h⟩ := s
    exact Or.inl ⟨k,h,fun _ z a => (has_iff z).mpr (Or.inl ⟨k,a.striped h⟩)⟩
  right
  by_cases dy : Dies y
  · left
    refine ⟨dy,fun r z => ⟨fun h => (unique_completion dy h.1).mp h.2,?_⟩⟩
    rintro rfl
    exact ⟨fun _ _ => rfl,(has_iff _).mpr (Or.inr dy)⟩
  right
  by_cases c : ∃ d x, Cutoff y d x
  · exact Or.inl c
  right
  intro r z a h
  have w : Agrees z y r := fun i l => (a i l).symm
  rcases (has_iff z).mp h with ⟨k,b⟩|u
  · exact s ⟨k,w.striped b⟩
  obtain ⟨d,h⟩ := first_edit u w (fun eq => dy (eq.symm ▸ u))
  exact c ⟨d,z,h⟩

/-! ### Where the edge appears

The date of the new edge depends only on the background. Its position
also depends on the edit. If the background has spatial period p, one
tick moves the first difference at most 2p sites east, whatever lies
beyond it. So at each date the position lies in an explicit window. -/

/-- If x has period p and y first differs from it at d, their images
differ at some site at or west of d+2p. The proof applies
period_predecessor_finite and black_predecessor_period_three
at the first disagreement. -/
theorem hidden_change (pos : 0<p) (per : Period x p)
    (a : Agrees x y (d-1)) (ne : y d ≠ x d) :
    ∃ i, i ≤ d+2*(p:Int) ∧ evol y 1 i ≠ evol x 1 i := by
  apply Classical.byContradiction
  intro no
  have h (i : Int) (l : i ≤ d+2*(p:Int)) : evol y 1 i = evol x 1 i :=
    Classical.byContradiction fun g => no ⟨i,l,g⟩
  have ex : Period (evol x 1) p := evol_shift_all per 1
  by_cases q : ∃ j, d-2 ≤ j ∧ j ≤ d ∧ evol y 1 j = false
  · obtain ⟨j,l,u,b⟩ := q
    have pe : Rule30VacuumGapAncestry.PeriodOn (evol y 1) (d-2*p) (d+2*p) p := by
      intro i _ hi
      rw [h _ hi,h _ (by omega), ex]
    have v := Rule30VacuumGapAncestry.period_predecessor_finite y pos pe
      (by omega : d-2*(p:Int) ≤ j) (by omega) b (d-2*p) (by omega) (by omega)
    rw [show d-2*(p:Int)+((2*p:Nat):Int)=d by omega] at v
    have t := Rule30PeriodicPreimageDepth.shift_int per 2 (d-2*p)
    rw [show d-2*(p:Int)+2*p=d by omega] at t
    exact ne (v.trans ((a _ (by omega)).symm.trans t.symm))
  have bb : Rule30VacuumGapAncestry.Uniform (evol y 1) (d-2) d true :=
    fun i l u => Bool.of_not_eq_false (fun b => q ⟨i,l,u,b⟩)
  have blk : Rule30VacuumGapAncestry.Uniform (evol x 1) (d-2) d true :=
    fun i l u => (h i (by omega)).symm.trans (bb i l u)
  have u := Rule30VacuumGapAncestry.black_predecessor_period_three x blk (d-3) (by omega) (by omega)
  have v := Rule30VacuumGapAncestry.black_predecessor_period_three y bb (d-3) (by omega) (by omega)
  rw [show d-3+((3:Nat):Int)=d by omega] at u v
  exact ne (v.trans ((a _ (by omega)).symm.trans u.symm))


/-- At each tick a first difference from a row of period p exists. It is
at most t sites west and at most 2pt sites east of the original one. -/
theorem first_difference (pos : 0<p) (per : Period x p)
    (a : Agrees x y (d-1)) (ne : y d ≠ x d) (t : Nat) :
    ∃ e, d-t ≤ e ∧ e ≤ d+2*(p:Int)*t ∧ Agrees (evol x t) (evol y t) (e-1) ∧
      evol y t e ≠ evol x t e := by
  induction t with
  | zero => exact ⟨d,by omega,by simp,a,ne⟩
  | succ t ih =>
    obtain ⟨e,l,u,b,f⟩ := ih
    obtain ⟨i,v,g⟩ := hidden_change pos (evol_shift_all per t) b f
    have near (j : Int) (q : j ≤ e-2) : evol x (t+1) j = evol y (t+1) j := by
      have r := same_left b 1 j (by omega)
      rwa [evol_restart,evol_restart] at r
    rw [evol_restart,evol_restart] at g
    obtain ⟨m,k,w⟩ := Rule30WhiteEnd.exists_leftmost_of_left_bound
      (x:=fun j => decide (evol y (t+1) j ≠ evol x (t+1) j)) (e-1)
      (fun j l => decide_eq_false (by rw [near j (by omega)];simp)) ⟨i,decide_eq_true g⟩
    have k := of_decide_eq_true k
    refine ⟨m,?_,?_,?_,k⟩
    · exact Classical.byContradiction fun n => k (near m (by omega)).symm
    · have q : m ≤ i := Classical.byContradiction fun n =>
        of_decide_eq_false (w i (by omega)) g
      rw [show 2*(p:Int)*((t+1:Nat):Int)=2*(p:Int)*t+2*p by
        rw [Int.natCast_add,Int.mul_add];simp]
      omega
    exact fun j l => (Classical.byContradiction (of_decide_eq_false (w j (by omega)))).symm

/-- On a date when the discarded completion x is all white, the leftmost
black cell lies in a window fixed by the period of x and the first change. -/
theorem edge_window (h : Cutoff y d x) (pos : 0<p) (per : Period x p)
    (z : ∀ i, evol x t i=false) :
    ∃ e, evol y t e=true ∧ (∀ i < e, evol y t i=false) ∧
      d-t ≤ e ∧ e ≤ d+2*(p:Int)*t := by
  obtain ⟨_,w,ne⟩ := (cutoff_iff _ _ _).mp h
  obtain ⟨e,l,u,b,f⟩ := first_difference pos per w ne t
  refine ⟨e,?_,fun i a => (b i (by omega)).symm.trans (z i),l,u⟩
  rw [z e] at f
  exact Bool.of_not_eq_false f

end Ruliology.CellularAutomata.Rule30Settling

namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30VacuumGapAncestry (white_predecessor black_slab_periodic_ancestry
  white_pair_episode_has_black_slab)
open Rule30ZeroBoundaryBarriers (evol_restart)

variable {x y : Row} {d e : Int} {t : Nat}

/-- An eastern bound requiring only the observation tick. -/
def reach : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => 2*(3*2^n)-5

private theorem reach_mono (s : Nat) : reach s ≤ reach (s+1) := by
  match s with
  | 0 | 1 => decide
  | n+2 =>
    rw [reach, show n+2+1=n+1+2 by omega, reach, Nat.pow_succ]
    omega

/-- If x is black everywhere at t, the whole left half of y to e−2
is black one tick before its new edge e. -/
private theorem black_left (a : Agrees x y (d-1)) (b : ∀ i, evol x t i = true)
    (w : ∀ i < e, evol y (t+1) i=false) : ∀ i ≤ e-2, evol y t i=true := by
  intro i hi
  let l := min i (d-1-t)
  have q := white_predecessor (evol y t) l (e-1) (by unfold l; omega)
    (fun j _ u => by rw [evol_restart]; exact w _ (by omega))
  split at q
  · exact q i (by unfold l; omega) (by omega)
  have lo := same_left a t l (by unfold l; omega)
  rw [b, q l (by omega) (by omega)] at lo
  contradiction

private theorem both_black (a : Agrees x y (d-1)) (ne : y d ≠ x d)
    (b : ∀ i, evol x t i = true) (c : ∀ i ≤ e-2, evol y t i = true) :
    e ≤ d + (reach (t+1) : Int) := by
  cases t with
  | zero =>
    change e ≤ d + (1:Nat)
    apply Classical.byContradiction
    intro no
    exact ne ((c d (by omega)).trans (b d).symm)
  | succ n =>
    apply Classical.byContradiction
    intro no
    let p : Nat := 3*2^n
    have hp : 3 ≤ p := by unfold p; have := Nat.two_pow_pos n; omega
    have cap : d ≤ e-2-2*(p:Int)+6 := by
      change ¬ e ≤ d + ((2*p-5:Nat):Int) at no
      omega
    let l := d-(p:Int)-(n+1:Nat)
    have same (z : Row) (black : ∀ i ≤ e-2, evol z (n+1) i = true) :
        z d = z (d-p) := by
      have v := black_slab_periodic_ancestry z (n+1) l (e-2) (fun i _ h => black i h)
        n (by omega) (by unfold l; unfold p at *; omega)
        (d-p) (by unfold l; omega) (by unfold p at *; omega)
      rw [Nat.sub_self, show d-(p:Int)+((3*2^n:Nat):Int)=d by unfold p; omega] at v
      exact v
    exact ne ((same y c).trans ((a _ (by omega)).symm.trans (same x (fun i _ => b i)).symm))

/-- A bound for every edge date, with no supplied period or onset. -/
theorem edge_by_age (h : Cutoff y d x) (b : evol y t e=true)
    (w : ∀ i < e, evol y t i=false) : d-t ≤ e ∧ e ≤ d+(reach t : Int) := by
  obtain ⟨_,a,ne⟩ := (cutoff_iff _ _ _).mp h
  have z := (edge_dates h t).mp ⟨e,b,w⟩
  constructor
  · apply Classical.byContradiction
    intro no
    have eq := same_left a t e (by omega)
    rw [b,z] at eq
    contradiction
  induction t generalizing e with
  | zero =>
    apply Classical.byContradiction
    intro no
    exact ne ((w d (by omega)).trans (z d).symm)
  | succ t ih =>
    by_cases old : ∀ i, evol x t i = false
    · obtain ⟨j,k,q⟩ := (edge_dates h t).mpr old
      have u := ih k q old
      have v := (Rule30WhiteEnd.edge _ j k q 1).1
      rw [evol_restart] at v
      have := reach_mono t
      apply Classical.byContradiction
      intro no
      rw [w _ (by omega)] at v
      contradiction
    obtain ⟨i,f⟩ := Classical.not_forall.mp old
    have dark (j : Int) : evol x t j = true := by
      have slab := white_pair_episode_has_black_slab x i t ((i-j).toNat+(j-i).toNat)
        (fun u => f (u i (by omega) (by omega)))
        (fun s _ l _ _ => white_from z (by omega : t+1 ≤ t+1+s) l)
      exact slab _ (by omega) (by omega)
    exact both_black a ne dark (black_left a dark w)

end Ruliology.CellularAutomata.Rule30Settling

namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30FiniteConfigs (shiftConfig evol_shiftConfig)

/-! ### The exact set of edge positions

Read the initial row from west to east. At site d, remember the preceding
2t bits, nearest first. Reading the next bit b supplies the whole cone for
the output at d-t. On white we may keep going. On black we must stop. -/

abbrev State (t : Nat) := Fin (2*t) → Bool

def state (t : Nat) (x : Row) (d : Int) : State t :=
  fun i => x (d-1-i.val)

def push {t : Nat} (w : State t) (b : Bool) : State t :=
  fun i => if i.val = 0 then b else w ⟨i.val-1, by omega⟩

def fill {t : Nat} (w : State t) (b : Bool) (i : Int) : Bool :=
  if i = 0 then b else if h : (-1-i).toNat < 2*t then w ⟨(-1-i).toNat,h⟩ else false

def output {t : Nat} (w : State t) (b : Bool) : Bool :=
  evol (fill w b) t (-(t:Int))

/-- A white path of length h followed by a black edge. The first bit b is prescribed. -/
def accept {t : Nat} : Nat → State t → Bool → Bool
  | 0, w, b => output w b
  | h+1, w, b => !output w b &&
      (accept h (push w b) false || accept h (push w b) true)

theorem state_push (t : Nat) (x : Row) (d : Int) :
    push (state t x d) (x d) = state t x (d+1) := by
  funext i
  unfold state push
  split
  · congr 1; omega
  · dsimp only; congr 1; omega

theorem output_state (t : Nat) (x : Row) (d : Int) :
    output (state t x d) (x d) = evol x t (d-t) := by
  unfold output
  rw [show d-t = -(t:Int)+d by omega, ←evol_shiftConfig]
  apply Rule30LightCone.evol_window
  intro i l u
  unfold fill state shiftConfig
  split
  · congr 1; omega
  · rw [dite_eq_left (by omega)]
    congr 1
    dsimp only
    omega

private def put (x : Row) (d : Int) (b : Bool) : Row :=
  fun i => if i=d then b else x i

private theorem put_at (x : Row) (d : Int) (b : Bool) : put x d b d = b :=
  ite_eq_left rfl

private theorem state_put (t : Nat) (x : Row) (d : Int) (b : Bool) :
    state t (put x d b) d = state t x d := by
  funext i
  unfold put state
  exact ite_eq_right (by omega)

private theorem put_iff (x y : Row) (d : Int) (b : Bool) :
    Agrees (put x d b) y d ↔ Agrees x y (d-1) ∧ y d=b := by
  constructor
  · intro a
    refine ⟨fun i l => ?_,(a d (by omega)).symm.trans (put_at x d b)⟩
    rw [←a i (by omega),put,ite_eq_right (by omega)]
  rintro ⟨a,e⟩ i l
  unfold put
  split
  · subst i; exact e.symm
  · exact a i (by omega)

private def segment (y : Row) (t : Nat) (d : Int) (h : Nat) : Prop :=
  evol y t (d-t+h) = true ∧ ∀ i, d-t ≤ i → i < d-t+h → evol y t i = false

private theorem segment_next (y : Row) (t : Nat) (d : Int) (h : Nat) :
    segment y t d (h+1) ↔ evol y t (d-t) = false ∧ segment y t (d+1) h := by
  unfold segment
  rw [show d-t+((h+1:Nat):Int) = d+1-t+h by omega]
  constructor
  · rintro ⟨b,w⟩
    exact ⟨w _ (by omega) (by omega),b,fun i l u => w i (by omega) u⟩
  rintro ⟨f,b,w⟩
  refine ⟨b,fun i l u => ?_⟩
  by_cases e : i=d-t
  · rwa [e]
  exact w i (by omega) u

private theorem accept_correct (t h : Nat) (x : Row) (d : Int) :
    accept h (state t x d) (x d) = true ↔ ∃ y, Agrees x y d ∧ segment y t d h := by
  induction h generalizing x d with
  | zero =>
    rw [accept,output_state]
    constructor
    · intro e
      exact ⟨x,fun _ _ => rfl,by simpa using e,fun _ _ _ => by omega⟩
    rintro ⟨y,a,e,_⟩
    rw [same_left a t _ (by omega)]
    simpa using e
  | succ h ih =>
    rw [accept,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',output_state,state_push]
    have next (b : Bool) :
        accept h (state t x (d+1)) b = true ↔
        ∃ y, Agrees x y d ∧ y (d+1)=b ∧ segment y t (d+1) h := by
      have eq := ih (put x (d+1) b) (d+1)
      rw [state_put,put_at] at eq
      rw [eq]
      simp only [put_iff, Int.add_sub_cancel, and_assoc]
    constructor
    · rintro ⟨e,yes⟩
      have v : ∃ b, accept h (state t x (d+1)) b = true :=
        yes.elim (fun p => ⟨false,p⟩) (fun p => ⟨true,p⟩)
      obtain ⟨b,ok⟩ := v
      obtain ⟨y,a,_,q⟩ := (next b).mp ok
      exact ⟨y,a,(segment_next _ _ _ _).mpr ⟨(same_left a t _ (by omega)).symm.trans e,q⟩⟩
    rintro ⟨y,a,q⟩
    obtain ⟨e,w⟩ := (segment_next _ _ _ _).mp q
    have k := (next (y (d+1))).mpr ⟨y,a,rfl,w⟩
    refine ⟨(same_left a t _ (by omega)).trans e,?_⟩
    cases b : y (d+1) <;> rw [b] at k
    · exact Or.inl k
    · exact Or.inr k

/-- Exact positions for a fixed discarded completion and first changed site.
The finite test reads just 2t+1 bits of x. On acceptance a genuine
continuation exists. Every possible position is of this form, by same_left. -/
theorem place_iff {x : Row} {t : Nat} (z : ∀ i, evol x t i=false) (d : Int) (h : Nat) :
    accept h (state t x d) (!x d) = true ↔
      ∃ y, Cutoff y d x ∧ evol y t (d-t+h)=true ∧
        ∀ i, i < d-t+h → evol y t i=false := by
  have eq := accept_correct t h (put x d (!x d)) d
  rw [state_put,put_at] at eq
  rw [eq]
  constructor
  · rintro ⟨y,a,v,u⟩
    obtain ⟨w,e⟩ := (put_iff _ _ _ _).mp a
    refine ⟨y,(cutoff_iff _ _ _).mpr ⟨⟨t,z⟩,w,?_⟩,v,fun i l => ?_⟩
    · rw [e]
      exact fun q => (Bool.not_eq_self _).mp q
    by_cases b : d-t ≤ i
    · exact u i b l
    exact (same_left w t _ (by omega)).symm.trans (z i)
  rintro ⟨y,c,v,u⟩
  obtain ⟨_,w,e⟩ := (cutoff_iff _ _ _).mp c
  exact ⟨y,(put_iff _ _ _ _).mpr ⟨w,Bool.eq_not_of_ne e⟩,v,fun i _ l => u i l⟩


/-- Offsets from the first edit. Only the given 2t+1 bits are inspected. -/
def locations (t : Nat) (w : State t) (b : Bool) : List Int :=
  ((List.range (t + reach t + 1)).filter (fun h => accept h w (!b))).map
    (fun h : Nat => (h : Int) - t)

/-- The complete list of possible edge positions relative to the edit.
This includes later dates, even when the edge first appeared before t. -/
theorem locations_iff {x : Row} {t : Nat} (z : ∀ i, evol x t i=false) (d e : Int) :
    e-d ∈ locations t (state t x d) (x d) ↔
      ∃ y, Cutoff y d x ∧ evol y t e=true ∧ ∀ i, i < e → evol y t i=false := by
  simp only [locations,List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨h,⟨_,ok⟩,he⟩
    have w := (place_iff z d h).mp ok
    rwa [show d-t+(h:Int)=e by omega] at w
  rintro ⟨y,c,b,w⟩
  obtain ⟨l,r⟩ := edge_by_age c b w
  let h := (e-d+t).toNat
  have eq : d-t+(h:Int)=e := by unfold h; omega
  refine ⟨h,⟨by omega,(place_iff z d h).mpr ?_⟩,by omega⟩
  rw [eq]
  exact ⟨y,c,b,w⟩

end Ruliology.CellularAutomata.Rule30Settling

namespace Ruliology.CellularAutomata.Rule30Settling

open Rule30Realization (evol)
open Rule30AlternatingPreimageSync (scan carry)
open Rule30TraceEdge (HasLeftEdge hasLeftEdge_evol hasLeftEdge_unique)
open Rule30ZeroBoundaryBarriers (evol_restart)

/-- The entire initial row through c, read from c westwards. -/
def westRay (x : Row) (c : Int) (i : Nat) : Bool := x (c-i)

abbrev Ray := Nat → Bool

/-- A tick in coordinates moving west by one site. -/
def rayStep (r : Ray) : Ray := fun i => Rule30Jen.rule (r (i+2)) (r (i+1)) (r i)

/-- The two rightmost bits choose the parent, in east-to-west order. -/
def rayParent (y : Ray) (b : Bool × Bool) : Ray := fun i => (scan y b i).1

private theorem rayImage (y : Ray) (b : Bool × Bool) : rayStep (rayParent y b) = y := by
  funext i
  change ((y i ^^ ((scan y b i).1 || (scan y b i).2)) ^^
    ((scan y b i).2 || (scan y b i).1)) = y i
  cases h : scan y b i with
  | mk u v => cases u <;> cases v <;> cases y i <;> rfl

private theorem rayRecover (r : Ray) : rayParent (rayStep r) (r 0,r 1) = r := by
  have h (i : Nat) : scan (rayStep r) (r 0,r 1) i = (r i,r (i+1)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [scan, ih]
      simp only [carry,rayStep,Rule30Jen.rule]
      cases r (i+2) <;> cases r (i+1) <;> cases r i <;> rfl
  exact funext fun i => congrArg Prod.fst (h i)

private theorem rayDistinct (y : Ray) {xs : List (Bool × Bool)} (h : xs.Nodup) :
    (xs.map (rayParent y)).Nodup := by
  apply List.Pairwise.map _ _ h
  intro b c ne eq
  exact ne (congrArg (fun r : Ray => (r 0,r 1)) eq)

def parents (y : Ray) : List Ray :=
  [(false,false),(false,true),(true,false),(true,true)].map (rayParent y)

private theorem mem_parents (r y : Ray) : r ∈ parents y ↔ rayStep r = y := by
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact rayImage y b
  · rintro rfl
    exact List.mem_map.mpr ⟨(r 0,r 1),by cases r 0 <;> cases r 1 <;> decide,rayRecover r⟩

private theorem parents_nodup (ys : List Ray) (h : ys.Nodup) :
    (ys.flatMap parents).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun y _ => rayDistinct y (by decide),List.Pairwise.imp ?_ h⟩
  intro a b ne x hx y hy eq
  subst y
  exact ne (((mem_parents x a).mp hx).symm.trans ((mem_parents x b).mp hy))

private theorem parents_length (ys : List Ray) :
    (ys.flatMap parents).length = ys.length * 4 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

def edgeRay : Ray := fun i => decide (i=0)

/-- Initial rays for a new edge after n+1 ticks. The pair (true,false)
would give the already existing edge, so it is omitted at the final step. -/
def firstRays : Nat → List Ray
  | 0 => [(false,false),(false,true),(true,true)].map (rayParent edgeRay)
  | n+1 => (firstRays n).flatMap parents

private theorem firstRays_size (n : Nat) :
    (firstRays n).Nodup ∧ (firstRays n).length = 3*4^n := by
  induction n with
  | zero => exact ⟨rayDistinct edgeRay (by decide),rfl⟩
  | succ n ih =>
    rw [firstRays,parents_length,ih.2,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨parents_nodup _ ih.1,rfl⟩

private theorem fixed : rayStep edgeRay = edgeRay := by
  funext i
  cases i <;> rfl

private theorem mem_base (r : Ray) :
    r ∈ firstRays 0 ↔ rayStep r = edgeRay ∧ r ≠ edgeRay := by
  rw [firstRays,List.mem_map]
  constructor
  · rintro ⟨b,h,rfl⟩
    refine ⟨rayImage _ _,fun e => ?_⟩
    have eq : b = (true,false) := congrArg (fun z : Ray => (z 0,z 1)) e
    rw [eq] at h
    exact (by decide : (true,false) ∉ [(false,false),(false,true),(true,true)]) h
  · rintro ⟨h,ne⟩
    have v := rayRecover r
    rw [h] at v
    refine ⟨(r 0,r 1),?_,v⟩
    have impossible : (r 0,r 1) ≠ (true,false) := by
      intro b
      rw [b] at v
      have f := rayRecover edgeRay
      rw [fixed] at f
      exact ne (v.symm.trans f)
    cases e : r 0 <;> cases f : r 1 <;> simp_all

private theorem rayStep_west (x : Row) (c : Int) :
    rayStep (westRay x c) = westRay (evol x 1) (c-1) := by
  funext i
  simp only [rayStep, westRay, evol]
  congr 1 <;> congr 1 <;> omega

private theorem mem_firstRays (x : Row) (e : Int) (n : Nat) :
    westRay x (e + (n+1 : Nat)) ∈ firstRays n ↔
      westRay (evol x (n+1)) e = edgeRay ∧ westRay (evol x n) (e+1) ≠ edgeRay := by
  induction n generalizing x with
  | zero => rw [mem_base,rayStep_west,show e+((0+1:Nat):Int)-1=e by omega]; rfl
  | succ n ih =>
    rw [firstRays,List.mem_flatMap]
    simp only [mem_parents,rayStep_west,exists_eq_right']
    have f (k : Nat) : evol (evol x 1) k = evol x (k+1) := by
      funext i
      rw [evol_restart,Nat.add_comm]
    rw [show e+((n+1+1:Nat):Int)-1=e+((n+1:Nat):Int) by omega,ih,f,f]

private theorem rayEdge (x : Row) (t : Nat) (e : Int) :
    westRay (evol x t) e = edgeRay ↔ HasLeftEdge (evol x t) e := by
  constructor
  · intro h
    refine ⟨by simpa [westRay,edgeRay] using congrFun h 0,fun i l => ?_⟩
    have g := congrFun h (e-i).toNat
    simpa only [westRay,edgeRay,show e-((e-i).toNat:Int)=i by omega,
      decide_eq_false (by omega : (e-i).toNat ≠ 0)] using g
  · rintro ⟨b,w⟩
    funext i
    cases i with
    | zero => simpa [westRay,edgeRay] using b
    | succ i => exact w _ (by omega)

/-- The number of distinct initial left rays through e+n+1 giving a first
leftmost black cell at site e on tick n+1 is exactly 3·4^n. The list is
constructive. The eastern continuation past the cut may be arbitrary. -/
theorem first_edge_count (e : Int) (n : Nat) :
    (firstRays n).Nodup ∧ (firstRays n).length = 3*4^n ∧
    (∀ r ∈ firstRays n, ∃ x, westRay x (e + (n+1 : Nat)) = r) ∧
    ∀ x, westRay x (e + (n+1 : Nat)) ∈ firstRays n ↔
      HasLeftEdge (evol x (n+1)) e ∧ ∀ s, s < n+1 → ∀ i, ¬ HasLeftEdge (evol x s) i := by
  refine ⟨(firstRays_size n).1,(firstRays_size n).2,?_,fun x => ?_⟩
  · intro r _
    refine ⟨fun j => r ((e + (n+1 : Nat)) - j).toNat,?_⟩
    funext i
    simp only [westRay]
    congr 1 <;> omega
  rw [mem_firstRays,rayEdge,ne_eq,rayEdge]
  constructor
  · rintro ⟨b,f⟩
    refine ⟨b,fun s l i h => ?_⟩
    have r (a k : Nat) : evol (evol x a) k = evol x (a+k) := funext fun _ => evol_restart ..
    have p := hasLeftEdge_evol h (n-s)
    rw [r,show s+(n-s)=n by omega] at p
    have m := hasLeftEdge_evol p 1
    rw [r] at m
    have q := hasLeftEdge_unique m b
    rw [show i-((n-s:Nat):Int)=e+1 by omega] at p
    exact f p
  · exact fun ⟨a,b⟩ => ⟨a,b n (by omega) _⟩

end Ruliology.CellularAutomata.Rule30Settling
